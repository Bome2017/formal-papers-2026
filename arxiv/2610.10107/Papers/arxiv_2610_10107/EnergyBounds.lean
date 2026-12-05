module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Metrose Metsidik,
   "A Unified Spectral Framework for Weighted Adjacency-Degree Matrices of Dendrimer and Bethe
   Trees", arXiv:2610.10107 (v1), https://arxiv.org/abs/2610.10107. Original paper copyright (c)
   2026 Metrose Metsidik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2610_10107.Defs

import PaperLib.Analysis.Matrix.RayleighBound
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# McClelland and Koolen–Moulton Energy Bounds for Weighted Adjacency-Degree Matrices

This module formalizes Section 7 of `arXiv:2610.10107v1`, adapting the classical McClelland (1971)
and Koolen–Moulton (2001) graph energy upper bounds to the unified weighted adjacency-degree matrix
$A_{fg}(G)$ and instantiating the resulting spectral moment and entry-sum invariants on canonical
dendrimer trees $D_{n,k}$ and Bethe trees $B_{n,k}$:

1. **McClelland bound and second spectral moment**: the general Hermitian matrix energy inequality
   `Matrix.IsHermitian.energy_le_sqrt_card_mul_trace_sq`, its specialization to $A_{fg}(G)$
   (`SimpleGraph.energy_weightedAdjDegMatrix_le_mcclelland` and
   `SimpleGraph.charpolyEnergy_weightedAdjDegMatrix_le_mcclelland`), the general second spectral
   moment identity $\mathrm{tr}(A_{fg}(G)^2) = \sum_v g(d_v)^2 + 2 \sum_{uv \in E(G)} f(d_u, d_v)^2$
   (`SimpleGraph.trace_sq_weightedAdjDegMatrix`), and explicit closed forms on $D_{n,k}$ and
   $B_{n,k}$.
2. **Koolen–Moulton bound and threshold analysis**: the total entry sum
   $T = \mathrm{tr}(A_{fg}(G)) + 2 S$ (`SimpleGraph.weightedEntrySum`), the Cauchy–Schwarz bound
   $T^2 \le N^2 \mathrm{tr}(A_{fg}(G)^2)$, the weighted Koolen–Moulton upper bound
   `SimpleGraph.energy_weightedAdjDegMatrix_le_koolenMoulton` under $g \ge 0$, $f \ge 0$, and
   $N C \le T^2$, the classical adjacency Koolen–Moulton bound
   `SimpleGraph.energy_le_koolenMoulton`, the sharp star threshold
   $T^2 \ge N C \iff k^2 - 14 k + 16 \le 0 \iff k \le 12$ on $L^+(B_{1,k})$, and a concrete
   intended-domain witness on $L^+(D_{2,3})$.

## Main declarations

- **Hermitian McClelland bound (`Matrix`)**:
  `Matrix.IsSymm.trace_sq_eq_sum_sq`, `Matrix.IsHermitian.energy_le_sqrt_card_mul_trace_sq`.
- **Weighted McClelland bound and second spectral moments (`SimpleGraph`)**:
  `SimpleGraph.energy_weightedAdjDegMatrix_le_mcclelland`,
  `SimpleGraph.charpolyEnergy_weightedAdjDegMatrix_le_mcclelland`,
  `SimpleGraph.trace_sq_weightedAdjDegMatrix`,
  `SimpleGraph.trace_sq_weightedAdjDegMatrix_eq_sum_edgeFinset`,
  `SimpleGraph.trace_sq_weightedAdjDegMatrix_dendrimerTree`,
  `SimpleGraph.trace_sq_weightedAdjDegMatrix_dendrimerTree_of_three_le`,
  `SimpleGraph.trace_sq_weightedAdjDegMatrix_betheTree`,
  `SimpleGraph.trace_sq_weightedAdjDegMatrix_betheTree_of_three_le`.
- **Total entry sum and weighted Koolen–Moulton bound (`SimpleGraph`)**:
  `SimpleGraph.weightedEntrySum`, `SimpleGraph.weightedEntrySum_def`,
  `SimpleGraph.weightedEntrySum_eq_sum_entries`, `SimpleGraph.weightedEntrySum_nonneg`,
  `SimpleGraph.weightedEntrySum_bot`, `SimpleGraph.weightedEntrySum_adjWeight_zero`,
  `SimpleGraph.weightedEntrySum_dendrimerTree`, `SimpleGraph.weightedEntrySum_betheTree`,
  `SimpleGraph.sq_weightedEntrySum_le_card_sq_mul_trace_sq`,
  `SimpleGraph.energy_weightedAdjDegMatrix_le_koolenMoulton`,
  `SimpleGraph.charpolyEnergy_weightedAdjDegMatrix_le_koolenMoulton`,
  `SimpleGraph.energy_weightedAdjDegMatrix_le_koolenMoulton_of_nonneg`,
  `SimpleGraph.energy_le_koolenMoulton`.
- **Star threshold on $L^+(B_{1,k})$ and $L^+(D_{2,3})$ witness (`SimpleGraph`)**:
  `SimpleGraph.card_betheVertex_one`, `SimpleGraph.weightedEntrySum_signlessLap_betheTree_one`,
  `SimpleGraph.trace_sq_signlessLap_betheTree_one`,
  `SimpleGraph.koolenMoulton_cond_signlessLap_betheTree_one_iff_quad`,
  `SimpleGraph.koolenMoulton_cond_signlessLap_betheTree_one_iff`,
  `SimpleGraph.sq_weightedEntrySum_lt_card_mul_trace_sq_signlessLap_betheTree_one`,
  `SimpleGraph.koolenMoulton_signlessLap_dendrimerTree_two_three_params`,
  `SimpleGraph.energy_signlessLap_dendrimerTree_two_three_le_koolenMoulton`.

## Source correspondence

Corresponds to Section 7 of `arXiv:2610.10107v1`:
- Section 7.1 (`\label{thm:energy-bound}`): `Matrix.IsHermitian.energy_le_sqrt_card_mul_trace_sq`,
  `SimpleGraph.energy_weightedAdjDegMatrix_le_mcclelland`,
  `SimpleGraph.charpolyEnergy_weightedAdjDegMatrix_le_mcclelland`,
  `SimpleGraph.trace_sq_weightedAdjDegMatrix`,
  `SimpleGraph.trace_sq_weightedAdjDegMatrix_eq_sum_edgeFinset`,
  `SimpleGraph.trace_sq_weightedAdjDegMatrix_dendrimerTree`,
  `SimpleGraph.trace_sq_weightedAdjDegMatrix_dendrimerTree_of_three_le`,
  `SimpleGraph.trace_sq_weightedAdjDegMatrix_betheTree`,
  `SimpleGraph.trace_sq_weightedAdjDegMatrix_betheTree_of_three_le`.
- Section 7.2 (`\label{thm:koolen-moulton}`): `SimpleGraph.weightedEntrySum`,
  `SimpleGraph.weightedEntrySum_eq_sum_entries`,
  `SimpleGraph.sq_weightedEntrySum_le_card_sq_mul_trace_sq`,
  `SimpleGraph.energy_weightedAdjDegMatrix_le_koolenMoulton`,
  `SimpleGraph.charpolyEnergy_weightedAdjDegMatrix_le_koolenMoulton`,
  `SimpleGraph.energy_weightedAdjDegMatrix_le_koolenMoulton_of_nonneg`,
  `SimpleGraph.energy_le_koolenMoulton`, `SimpleGraph.card_betheVertex_one`,
  `SimpleGraph.weightedEntrySum_signlessLap_betheTree_one`,
  `SimpleGraph.trace_sq_signlessLap_betheTree_one`,
  `SimpleGraph.koolenMoulton_cond_signlessLap_betheTree_one_iff_quad`,
  `SimpleGraph.koolenMoulton_cond_signlessLap_betheTree_one_iff`,
  `SimpleGraph.sq_weightedEntrySum_lt_card_mul_trace_sq_signlessLap_betheTree_one`,
  `SimpleGraph.koolenMoulton_signlessLap_dendrimerTree_two_three_params`,
  `SimpleGraph.energy_signlessLap_dendrimerTree_two_three_le_koolenMoulton`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2610_10107

open _root_.Matrix _root_.SimpleGraph

/-! ### Section 7.1: McClelland Bound and Second Spectral Moment -/

namespace Matrix

section McClelland

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For a real symmetric matrix `A`, the trace of `A ^ 2` equals the sum of squares of all entries
`∑ i, ∑ j, A i j ^ 2`. -/
theorem IsSymm.trace_sq_eq_sum_sq {A : Matrix n n ℝ} (hA : A.IsSymm) :
    (A ^ 2).trace = ∑ i : n, ∑ j : n, A i j ^ 2 := by
  rw [sq, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hA.apply i j, sq]

/-- **McClelland bound for real Hermitian matrices**: for any real symmetric (`IsHermitian`) matrix
`A : Matrix n n ℝ`, its energy satisfies `hA.energy ≤ √(|n| * (A ^ 2).trace)`. -/
theorem IsHermitian.energy_le_sqrt_card_mul_trace_sq {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    hA.energy ≤ Real.sqrt ((Fintype.card n : ℝ) * (A ^ 2).trace) := by
  have htr : (A ^ 2).trace = ∑ i : n, |hA.eigenvalues i| ^ 2 := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq, sq_abs] using
      hA.trace_pow_eq_sum_eigenvalues_pow 2
  have hcs : hA.energy ^ 2 ≤ (Fintype.card n : ℝ) * (A ^ 2).trace := by
    rw [hA.energy_def, htr]
    simpa only [Finset.card_univ] using
      (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : n ↦ |hA.eigenvalues i|))
  exact Real.le_sqrt_of_sq_le hcs

end McClelland

end Matrix

namespace SimpleGraph

section McClellandAndSecondMoment

variable {V : Type*} [Fintype V]

/-- **McClelland energy bound for $A_{fg}(G)$**: for any finite simple graph `G`, symmetric edge
weight `f : ℝ → ℝ → ℝ`, and diagonal weight `g : ℝ → ℝ`,
`E(A_{fg}(G)) ≤ √(|V| * tr(A_{fg}(G) ^ 2))`. -/
theorem energy_weightedAdjDegMatrix_le_mcclelland [DecidableEq V] (G : SimpleGraph V)
    {f : ℝ → ℝ → ℝ} (hf : ∀ x y, f x y = f y x) (g : ℝ → ℝ) :
    (isHermitian_weightedAdjDegMatrix G g hf).energy ≤
      Real.sqrt ((Fintype.card V : ℝ) * ((weightedAdjDegMatrix G f g) ^ 2).trace) :=
  Matrix.IsHermitian.energy_le_sqrt_card_mul_trace_sq (isHermitian_weightedAdjDegMatrix G g hf)

/-- Characteristic-polynomial energy formulation of the McClelland bound for
`weightedAdjDegMatrix G f g` when `f` is symmetric. -/
theorem charpolyEnergy_weightedAdjDegMatrix_le_mcclelland [DecidableEq V] (G : SimpleGraph V)
    {f : ℝ → ℝ → ℝ} (hf : ∀ x y, f x y = f y x) (g : ℝ → ℝ) :
    (weightedAdjDegMatrix G f g).charpolyEnergy ≤
      Real.sqrt ((Fintype.card V : ℝ) * ((weightedAdjDegMatrix G f g) ^ 2).trace) := by
  rw [← (isHermitian_weightedAdjDegMatrix G g hf).energy_eq_charpolyEnergy]
  exact energy_weightedAdjDegMatrix_le_mcclelland G hf g

private lemma weightedAdjDegMatrix_apply_eq_add [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (i j : V) :
    weightedAdjDegMatrix G f g i j =
      (if i = j then g (G.degree i) else 0) +
        (if G.Adj i j then f (G.degree i) (G.degree j) else 0) := by
  rw [weightedAdjDegMatrix_def G f g, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

private lemma weightedAdjDegMatrix_sq_apply_eq_add [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (i j : V) :
    weightedAdjDegMatrix G f g i j ^ 2 =
      (if i = j then g (G.degree i) ^ 2 else 0) +
        (if G.Adj i j then f (G.degree i) (G.degree j) ^ 2 else 0) := by
  rw [weightedAdjDegMatrix_def G f g, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · by_cases hadj : G.Adj i j <;> simp [hij, hadj]

/-- **Second spectral moment of $A_{fg}(G)$**: for any finite simple graph `G` and symmetric edge
weight `f`, `((weightedAdjDegMatrix G f g) ^ 2).trace` equals the sum of squared diagonal weights
plus twice the degree-based topological index of `fun x y ↦ f x y ^ 2`. -/
theorem trace_sq_weightedAdjDegMatrix [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {f : ℝ → ℝ → ℝ} (hf : ∀ x y, f x y = f y x) (g : ℝ → ℝ) :
    ((weightedAdjDegMatrix G f g) ^ 2).trace =
      (∑ v : V, g (G.degree v) ^ 2) + 2 * G.degreeTopologicalIndex (fun x y ↦ f x y ^ 2) := by
  rw [Matrix.IsSymm.trace_sq_eq_sum_sq (isSymm_weightedAdjDegMatrix G g hf),
    G.degreeTopologicalIndex_def]
  simp_rw [weightedAdjDegMatrix_sq_apply_eq_add, Finset.sum_add_distrib]
  have hdiag : (∑ i : V, ∑ j : V, if i = j then g (G.degree i) ^ 2 else 0) =
      ∑ v : V, g (G.degree v) ^ 2 := Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [hdiag]; ring

/-- Unordered-edge formulation of the second spectral moment of `weightedAdjDegMatrix G f g` over
`G.edgeFinset` when `f` is symmetric. -/
theorem trace_sq_weightedAdjDegMatrix_eq_sum_edgeFinset [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {f : ℝ → ℝ → ℝ} (hf : ∀ x y, f x y = f y x) (g : ℝ → ℝ) :
    ((weightedAdjDegMatrix G f g) ^ 2).trace =
      (∑ v : V, g (G.degree v) ^ 2) +
        2 * ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ f (G.degree u) (G.degree v) ^ 2,
            fun u v ↦ congrArg (· ^ 2) (hf (G.degree u) (G.degree v))⟩ e := by
  rw [trace_sq_weightedAdjDegMatrix G hf g,
    G.degreeTopologicalIndex_eq_sum_edgeFinset (fun x y ↦ f x y ^ 2)
      (fun x y ↦ congrArg (· ^ 2) (hf x y))]

end McClellandAndSecondMoment

/-! #### Level-Sum Decomposition on Spherically Symmetric Finite Trees -/

section TreeLevelSums

private lemma sum_sphericallySymmetricVertex_eq_sum_level {deg : ℕ → ℕ}
    [Fintype (SphericallySymmetricVertex deg)] {n : ℕ}
    (hlen : ∀ v : SphericallySymmetricVertex deg, v.1.length ≤ n)
    {F : SphericallySymmetricVertex deg → ℝ} {fl : ℕ → ℝ}
    (hF : ∀ v : SphericallySymmetricVertex deg, F v = fl v.1.length) :
    ∑ v : SphericallySymmetricVertex deg, F v =
      ∑ j ∈ Finset.range (n + 1),
        (((isTree_sphericallySymmetricTree deg).levelFinset (.root deg) j).card : ℝ) * fl j := by
  set hT := isTree_sphericallySymmetricTree deg
  have huniv :
      (Finset.univ : Finset (SphericallySymmetricVertex deg)) =
        (Finset.range (n + 1)).biUnion (hT.levelFinset (SphericallySymmetricVertex.root deg)) := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, IsTree.mem_levelFinset_iff,
      dist_root_sphericallySymmetricTree, true_iff]
    exact ⟨v.1.length, Nat.lt_succ_of_le (hlen v), rfl⟩
  rw [huniv, Finset.sum_biUnion
    (fun _ _ _ _ hij ↦ hT.disjoint_levelFinset_of_ne (SphericallySymmetricVertex.root deg) hij)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst :
      ∑ v ∈ hT.levelFinset (SphericallySymmetricVertex.root deg) j, F v =
        ∑ _v ∈ hT.levelFinset (SphericallySymmetricVertex.root deg) j, fl j :=
    Finset.sum_congr rfl fun v hv ↦ by
      have hvj : v.1.length = j := by
        simpa [dist_root_sphericallySymmetricTree] using hT.mem_levelFinset_iff.mp hv
      rw [hF v, hvj]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]

private lemma degreeTopologicalIndex_sphericallySymmetricTree {deg : ℕ → ℕ}
    [Fintype (SphericallySymmetricVertex deg)]
    {G : SimpleGraph (SphericallySymmetricVertex deg)} [DecidableRel G.Adj]
    (hG : G = sphericallySymmetricTree deg) {n : ℕ}
    (hlen : ∀ v : SphericallySymmetricVertex deg, v.1.length ≤ n)
    {dl : ℕ → ℕ} (hdeg : ∀ v : SphericallySymmetricVertex deg, G.degree v = dl v.1.length)
    {φ : ℝ → ℝ → ℝ} (hφ : ∀ x y, φ x y = φ y x) :
    G.degreeTopologicalIndex φ =
      ∑ j ∈ Finset.range n,
        (((isTree_sphericallySymmetricTree deg).levelFinset (.root deg) (j + 1)).card : ℝ) *
          φ (dl j) (dl (j + 1)) := by
  set r := SphericallySymmetricVertex.root deg
  have hadj : ∀ u v : SphericallySymmetricVertex deg,
      G.Adj u v ↔ (v ≠ r ∧ v.parent = u) ∨ (u ≠ r ∧ u.parent = v) := fun u v ↦ by
    rw [hG, sphericallySymmetricTree_adj, SphericallySymmetricVertex.eq_snoc_parent_iff,
      SphericallySymmetricVertex.eq_snoc_parent_iff]
  have hdisj : ∀ u v : SphericallySymmetricVertex deg,
      ¬ ((v ≠ r ∧ v.parent = u) ∧ (u ≠ r ∧ u.parent = v)) := by
    rintro u v ⟨⟨hvr, rfl⟩, ⟨_, hup⟩⟩
    have hv_ne : v.1 ≠ [] := fun h ↦ hvr (Subtype.ext h)
    have hpos : 0 < v.1.length := List.length_pos_of_ne_nil hv_ne
    have hl := congrArg (fun x : SphericallySymmetricVertex deg ↦ x.1.length) hup
    simp only [SphericallySymmetricVertex.parent_val, List.length_dropLast] at hl
    omega
  have hterm : ∀ u v : SphericallySymmetricVertex deg,
      (if G.Adj u v then φ (G.degree u) (G.degree v) else 0) =
        (if v ≠ r ∧ v.parent = u then φ (G.degree u) (G.degree v) else 0) +
          (if u ≠ r ∧ u.parent = v then φ (G.degree u) (G.degree v) else 0) := fun u v ↦ by
    rw [if_congr (hadj u v) rfl rfl]
    by_cases h1 : v ≠ r ∧ v.parent = u
    · have h2 : ¬ (u ≠ r ∧ u.parent = v) := fun h ↦ hdisj u v ⟨h1, h⟩
      simp [h1, h2]
    · by_cases h2 : u ≠ r ∧ u.parent = v <;> simp [h1, h2]
  have hpar : G.degreeTopologicalIndex φ =
      ∑ v : SphericallySymmetricVertex deg,
        if v ≠ r then φ (G.degree v.parent) (G.degree v) else 0 := by
    rw [G.degreeTopologicalIndex_def]; simp_rw [hterm, Finset.sum_add_distrib]
    have hsum1 : (∑ u : SphericallySymmetricVertex deg, ∑ v : SphericallySymmetricVertex deg,
        if v ≠ r ∧ v.parent = u then φ (G.degree u) (G.degree v) else 0) =
        ∑ v : SphericallySymmetricVertex deg,
          if v ≠ r then φ (G.degree v.parent) (G.degree v) else 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ ↦ by by_cases hv : v ≠ r <;> simp [hv]
    have hsum2 : (∑ u : SphericallySymmetricVertex deg, ∑ v : SphericallySymmetricVertex deg,
        if u ≠ r ∧ u.parent = v then φ (G.degree u) (G.degree v) else 0) =
        ∑ u : SphericallySymmetricVertex deg,
          if u ≠ r then φ (G.degree u.parent) (G.degree u) else 0 :=
      Finset.sum_congr rfl fun u _ ↦ by by_cases hu : u ≠ r <;> simp [hu, hφ]
    rw [hsum1, hsum2]; ring
  rw [hpar, sum_sphericallySymmetricVertex_eq_sum_level hlen
    (fl := fun j ↦ if j = 0 then 0 else φ (dl (j - 1)) (dl j))]
  · rw [Finset.sum_range_succ']
    simp only [↓reduceIte, mul_zero, add_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.add_sub_cancel]; rfl
  · intro v
    by_cases hv0 : v.1.length = 0
    · rw [ite_eq_right (not_not.mpr (Subtype.ext (List.eq_nil_of_length_eq_zero hv0))),
        ite_eq_left hv0]
    · have hvr : v ≠ r := fun h ↦ hv0 (by simp [h, r])
      rw [ite_eq_left hvr, ite_eq_right hv0, hdeg v, hdeg v.parent,
        show v.parent.1.length = v.1.length - 1 by simp]

private lemma cast_sub_one_of_two_le {k : ℕ} (hk : 2 ≤ k) : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
  rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]

private lemma degree_dendrimerTree_eq_ite {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    (v : DendrimerVertex n k) :
    (dendrimerTree n k).degree v = if v.1.length < n then k else 1 := by
  by_cases hv : v.1.length < n
  · simp [hv, degree_dendrimerTree_of_lt hn hk hv]
  · simp [hv, degree_dendrimerTree_of_eq hn
      (le_antisymm (DendrimerVertex.length_le n k v) (by omega))]

private lemma degree_betheTree_eq_ite {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (v : BetheVertex n k) :
    (betheTree n k).degree v =
      if v.1.length = 0 then k - 1 else if v.1.length < n then k else 1 := by
  by_cases hv0 : v.1.length = 0
  · simp [hv0, degree_betheTree_of_eq_zero (by omega) hv0]
  · by_cases hvn : v.1.length < n
    · simp [hv0, hvn, degree_betheTree_of_pos_of_lt hk (by omega) hvn]
    · simp [hv0, hvn, degree_betheTree_of_eq (by omega)
        (le_antisymm (BetheVertex.length_le n k v) (by omega))]

private lemma sum_dendrimerTree_degree {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (ψ : ℝ → ℝ) :
    ∑ v : DendrimerVertex n k, ψ ((dendrimerTree n k).degree v) =
      (1 + ∑ i ∈ Finset.range (n - 1), (k : ℝ) * ((k : ℝ) - 1) ^ i) * ψ k +
        (k : ℝ) * ((k : ℝ) - 1) ^ (n - 1) * ψ 1 := by
  have hk1 := cast_sub_one_of_two_le hk
  rw [sum_sphericallySymmetricVertex_eq_sum_level (DendrimerVertex.length_le n k)
    (fl := fun j ↦ if j < n then ψ k else ψ 1)]
  · change ∑ j ∈ Finset.range (n + 1),
      (dendrimerLevelCard n k j : ℝ) * (if j < n then ψ k else ψ 1) = _
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [lt_self_iff_false, ↓reduceIte, dendrimerLevelCard_zero, Nat.cast_one,
      Nat.zero_lt_succ, one_mul]
    rw [show (∑ i ∈ Finset.range m, (dendrimerLevelCard (m + 1) k (i + 1) : ℝ) *
        (if i + 1 < m + 1 then ψ k else ψ 1)) =
        (∑ i ∈ Finset.range m, (k : ℝ) * ((k : ℝ) - 1) ^ i) * ψ k by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i < m := Finset.mem_range.mp hi
      rw [ite_eq_left (by omega), dendrimerLevelCard_eq_mul_pow (by omega) (by omega) (by omega),
        Nat.add_sub_cancel]; push_cast; rw [hk1],
      dendrimerLevelCard_eq_mul_pow (by omega) (by omega) le_rfl, Nat.add_sub_cancel]
    push_cast; rw [hk1]; ring
  · intro v; rw [degree_dendrimerTree_eq_ite hn hk v]; split_ifs <;> simp

private lemma degreeTopologicalIndex_dendrimerTree {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    {φ : ℝ → ℝ → ℝ} (hφ : ∀ x y, φ x y = φ y x) :
    (dendrimerTree n k).degreeTopologicalIndex φ =
      (∑ i ∈ Finset.range (n - 1), (k : ℝ) * ((k : ℝ) - 1) ^ i) * φ k k +
        (k : ℝ) * ((k : ℝ) - 1) ^ (n - 1) * φ 1 k := by
  have hk1 := cast_sub_one_of_two_le hk
  rw [degreeTopologicalIndex_sphericallySymmetricTree (dendrimerTree_def n k)
    (DendrimerVertex.length_le n k) (dl := fun j ↦ if j < n then k else 1)
    (degree_dendrimerTree_eq_ite hn hk) hφ]
  change ∑ j ∈ Finset.range n, (dendrimerLevelCard n k (j + 1) : ℝ) *
    φ ↑(if j < n then k else 1) ↑(if j + 1 < n then k else 1) = _
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, Finset.sum_range_succ]
  congr 1
  · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i < m := Finset.mem_range.mp hi
    rw [ite_eq_left (by omega), ite_eq_left (by omega),
      dendrimerLevelCard_eq_mul_pow (by omega) (by omega) (by omega), Nat.add_sub_cancel]
    push_cast; rw [hk1]
  · rw [ite_eq_left (by omega), ite_eq_right (by omega),
      dendrimerLevelCard_eq_mul_pow (by omega) (by omega) le_rfl, Nat.add_sub_cancel, Nat.cast_one,
      hφ k 1]; push_cast; rw [hk1]

private lemma sum_betheTree_degree {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (ψ : ℝ → ℝ) :
    ∑ v : BetheVertex n k, ψ ((betheTree n k).degree v) =
      ψ ((k : ℝ) - 1) +
        (∑ i ∈ Finset.range (n - 1), ((k : ℝ) - 1) ^ (i + 1)) * ψ k +
        ((k : ℝ) - 1) ^ n * ψ 1 := by
  have hk1 := cast_sub_one_of_two_le hk
  rw [sum_sphericallySymmetricVertex_eq_sum_level (BetheVertex.length_le n k)
    (fl := fun j ↦ if j = 0 then ψ ((k : ℝ) - 1) else if j < n then ψ k else ψ 1)]
  · change ∑ j ∈ Finset.range (n + 1), (betheLevelCard n k j : ℝ) *
      (if j = 0 then ψ ((k : ℝ) - 1) else if j < n then ψ k else ψ 1) = _
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [↓reduceIte, betheLevelCard_zero, Nat.cast_one, one_mul, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, lt_self_iff_false]
    rw [show (∑ i ∈ Finset.range m, (betheLevelCard (m + 1) k (i + 1) : ℝ) *
        (if i + 1 < m + 1 then ψ k else ψ 1)) =
        (∑ i ∈ Finset.range m, ((k : ℝ) - 1) ^ (i + 1)) * ψ k by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i < m := Finset.mem_range.mp hi
      rw [ite_eq_left (by omega), betheLevelCard_eq_pow (by omega)]; push_cast; rw [hk1],
      betheLevelCard_eq_pow le_rfl]
    push_cast; rw [hk1]; ring
  · intro v; rw [degree_betheTree_eq_ite hn hk v]; split_ifs <;> simp [hk1]

private lemma degreeTopologicalIndex_betheTree {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    {φ : ℝ → ℝ → ℝ} (hφ : ∀ x y, φ x y = φ y x) :
    (betheTree n k).degreeTopologicalIndex φ =
      ((k : ℝ) - 1) * φ ((k : ℝ) - 1) k +
        (∑ i ∈ Finset.range (n - 2), ((k : ℝ) - 1) ^ (i + 2)) * φ k k +
        ((k : ℝ) - 1) ^ n * φ 1 k := by
  have hk1 := cast_sub_one_of_two_le hk
  rw [degreeTopologicalIndex_sphericallySymmetricTree (betheTree_def n k)
    (BetheVertex.length_le n k)
    (dl := fun j ↦ if j = 0 then k - 1 else if j < n then k else 1)
    (degree_betheTree_eq_ite hn hk) hφ]
  change ∑ j ∈ Finset.range n, (betheLevelCard n k (j + 1) : ℝ) *
    φ ↑(if j = 0 then k - 1 else if j < n then k else 1)
      ↑(if j + 1 = 0 then k - 1 else if j + 1 < n then k else 1) = _
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel, Finset.sum_range_succ, Finset.sum_range_succ', add_comm (_ : ℝ)
    ((betheLevelCard (m + 2) k 1 : ℝ) * _)]
  congr 1
  · congr 1
    · rw [betheLevelCard_eq_pow (by omega), pow_one]; simp [show (1 : ℕ) < m + 2 by omega, hk1]
    · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i < m := Finset.mem_range.mp hi
      rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega), betheLevelCard_eq_pow (by omega)]; push_cast; rw [hk1]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), betheLevelCard_eq_pow le_rfl, Nat.cast_one, hφ k 1]
    push_cast; rw [hk1]

/-- **Explicit second spectral moment of $A_{fg}(D_{n,k})$**: for `1 ≤ n`, `2 ≤ k`, and symmetric
`f`, `((dendrimerTree n k).weightedAdjDegMatrix f g ^ 2).trace` splits into internal vertices of
degree `k`, pendant leaves of degree `1`, internal-internal edges of weight `f k k`, and
leaf-internal edges of weight `f 1 k`. -/
theorem trace_sq_weightedAdjDegMatrix_dendrimerTree {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    {f : ℝ → ℝ → ℝ} (hf : ∀ x y, f x y = f y x) (g : ℝ → ℝ) :
    ((weightedAdjDegMatrix (dendrimerTree n k) f g) ^ 2).trace =
      (1 + ∑ i ∈ Finset.range (n - 1), (k : ℝ) * ((k : ℝ) - 1) ^ i) * g k ^ 2 +
        (k : ℝ) * ((k : ℝ) - 1) ^ (n - 1) * g 1 ^ 2 +
        2 * ((∑ i ∈ Finset.range (n - 1), (k : ℝ) * ((k : ℝ) - 1) ^ i) * f k k ^ 2 +
          (k : ℝ) * ((k : ℝ) - 1) ^ (n - 1) * f 1 k ^ 2) := by
  rw [trace_sq_weightedAdjDegMatrix (dendrimerTree n k) hf g,
    sum_dendrimerTree_degree hn hk (fun x ↦ g x ^ 2),
    degreeTopologicalIndex_dendrimerTree hn hk (fun x y ↦ by rw [hf x y])]

/-- Geometric-series closed form of `trace_sq_weightedAdjDegMatrix_dendrimerTree` for `1 ≤ n` and
`3 ≤ k`. -/
theorem trace_sq_weightedAdjDegMatrix_dendrimerTree_of_three_le {n k : ℕ} (hn : 1 ≤ n)
    (hk : 3 ≤ k) {f : ℝ → ℝ → ℝ} (hf : ∀ x y, f x y = f y x) (g : ℝ → ℝ) :
    ((weightedAdjDegMatrix (dendrimerTree n k) f g) ^ 2).trace =
      (1 + (k : ℝ) * ((((k : ℝ) - 1) ^ (n - 1) - 1) / ((k : ℝ) - 2))) * g k ^ 2 +
        (k : ℝ) * ((k : ℝ) - 1) ^ (n - 1) * g 1 ^ 2 +
        2 * ((k : ℝ) * ((((k : ℝ) - 1) ^ (n - 1) - 1) / ((k : ℝ) - 2)) * f k k ^ 2 +
          (k : ℝ) * ((k : ℝ) - 1) ^ (n - 1) * f 1 k ^ 2) := by
  have hk2 : (k : ℝ) - 1 ≠ 1 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hgeom :
      ∑ i ∈ Finset.range (n - 1), (k : ℝ) * ((k : ℝ) - 1) ^ i =
        (k : ℝ) * ((((k : ℝ) - 1) ^ (n - 1) - 1) / ((k : ℝ) - 2)) := by
    rw [← Finset.mul_sum, geom_sum_eq hk2]
    congr 2; ring
  rw [trace_sq_weightedAdjDegMatrix_dendrimerTree hn (by omega) hf g, hgeom]

/-- **Explicit second spectral moment of $A_{fg}(B_{n,k})$**: for `2 ≤ n`, `2 ≤ k`, and symmetric
`f`, `((betheTree n k).weightedAdjDegMatrix f g ^ 2).trace` splits into the root of degree `k - 1`,
non-root internal vertices of degree `k`, leaves of degree `1`, root-internal edges of weight
`f (k - 1) k`, internal-internal edges of weight `f k k`, and leaf-internal edges of weight
`f 1 k`. -/
theorem trace_sq_weightedAdjDegMatrix_betheTree {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    {f : ℝ → ℝ → ℝ} (hf : ∀ x y, f x y = f y x) (g : ℝ → ℝ) :
    ((weightedAdjDegMatrix (betheTree n k) f g) ^ 2).trace =
      g ((k : ℝ) - 1) ^ 2 +
        (∑ i ∈ Finset.range (n - 1), ((k : ℝ) - 1) ^ (i + 1)) * g k ^ 2 +
        ((k : ℝ) - 1) ^ n * g 1 ^ 2 +
        2 * (((k : ℝ) - 1) * f ((k : ℝ) - 1) k ^ 2 +
          (∑ i ∈ Finset.range (n - 2), ((k : ℝ) - 1) ^ (i + 2)) * f k k ^ 2 +
          ((k : ℝ) - 1) ^ n * f 1 k ^ 2) := by
  rw [trace_sq_weightedAdjDegMatrix (betheTree n k) hf g,
    sum_betheTree_degree hn hk (fun x ↦ g x ^ 2),
    degreeTopologicalIndex_betheTree hn hk (fun x y ↦ by rw [hf x y])]

/-- Geometric-series closed form of `trace_sq_weightedAdjDegMatrix_betheTree` for `2 ≤ n` and
`3 ≤ k`. -/
theorem trace_sq_weightedAdjDegMatrix_betheTree_of_three_le {n k : ℕ} (hn : 2 ≤ n) (hk : 3 ≤ k)
    {f : ℝ → ℝ → ℝ} (hf : ∀ x y, f x y = f y x) (g : ℝ → ℝ) :
    ((weightedAdjDegMatrix (betheTree n k) f g) ^ 2).trace =
      g ((k : ℝ) - 1) ^ 2 +
        ((k : ℝ) - 1) * ((((k : ℝ) - 1) ^ (n - 1) - 1) / ((k : ℝ) - 2)) * g k ^ 2 +
        ((k : ℝ) - 1) ^ n * g 1 ^ 2 +
        2 * (((k : ℝ) - 1) * f ((k : ℝ) - 1) k ^ 2 +
          ((k : ℝ) - 1) ^ 2 * ((((k : ℝ) - 1) ^ (n - 2) - 1) / ((k : ℝ) - 2)) * f k k ^ 2 +
          ((k : ℝ) - 1) ^ n * f 1 k ^ 2) := by
  have hk2 : (k : ℝ) - 1 ≠ 1 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hgeom1 : ∑ i ∈ Finset.range (n - 1), ((k : ℝ) - 1) ^ (i + 1) =
      ((k : ℝ) - 1) * ((((k : ℝ) - 1) ^ (n - 1) - 1) / ((k : ℝ) - 2)) := by
    rw [show ∑ i ∈ Finset.range (n - 1), ((k : ℝ) - 1) ^ (i + 1) =
      ((k : ℝ) - 1) * ∑ i ∈ Finset.range (n - 1), ((k : ℝ) - 1) ^ i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ pow_succ' _ i,
      geom_sum_eq hk2]; congr 2; ring
  have hgeom2 : ∑ i ∈ Finset.range (n - 2), ((k : ℝ) - 1) ^ (i + 2) =
      ((k : ℝ) - 1) ^ 2 * ((((k : ℝ) - 1) ^ (n - 2) - 1) / ((k : ℝ) - 2)) := by
    rw [show ∑ i ∈ Finset.range (n - 2), ((k : ℝ) - 1) ^ (i + 2) =
      ((k : ℝ) - 1) ^ 2 * ∑ i ∈ Finset.range (n - 2), ((k : ℝ) - 1) ^ i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      geom_sum_eq hk2]; congr 2; ring
  rw [trace_sq_weightedAdjDegMatrix_betheTree hn (by omega) hf g, hgeom1, hgeom2]

end TreeLevelSums

/-! ### Section 7.2: Total Entry Sum and Koolen–Moulton Energy Bound -/

section KoolenMoulton

variable {V : Type*}

/-- The **total entry sum** $T = \mathrm{tr}(A_{fg}(G)) + 2 S$ of the weighted adjacency-degree
matrix `weightedAdjDegMatrix G f g`, where $S$ is `G.degreeTopologicalIndex f`. -/
noncomputable def weightedEntrySum [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) : ℝ :=
  (weightedAdjDegMatrix G f g).trace + 2 * G.degreeTopologicalIndex f

theorem weightedEntrySum_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) :
    weightedEntrySum G f g =
      (weightedAdjDegMatrix G f g).trace + 2 * G.degreeTopologicalIndex f := rfl

/-- `weightedEntrySum G f g` equals the sum of all matrix entries of `weightedAdjDegMatrix G f g`.
-/
theorem weightedEntrySum_eq_sum_entries [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) :
    weightedEntrySum G f g = ∑ i : V, ∑ j : V, weightedAdjDegMatrix G f g i j := by
  classical
  rw [weightedEntrySum_def, trace_weightedAdjDegMatrix G f g, G.degreeTopologicalIndex_def]
  simp_rw [weightedAdjDegMatrix_apply_eq_add, Finset.sum_add_distrib]
  have hdiag : (∑ i : V, ∑ j : V, if i = j then g (G.degree i) else 0) =
      ∑ i : V, g (G.degree i) := Finset.sum_congr rfl fun _ _ ↦ by simp
  rw [hdiag]; ring

/-- If `g` is nonnegative on all vertex degrees of `G` and `f` is nonnegative on all adjacent pairs
of vertex degrees of `G`, then `0 ≤ weightedEntrySum G f g`. -/
theorem weightedEntrySum_nonneg [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hg_nn : ∀ v : V, 0 ≤ g (G.degree v))
    (hf_nn : ∀ u v : V, G.Adj u v → 0 ≤ f (G.degree u) (G.degree v)) :
    0 ≤ weightedEntrySum G f g := by
  rw [weightedEntrySum_def, trace_weightedAdjDegMatrix G f g, G.degreeTopologicalIndex_def]
  refine add_nonneg (Finset.sum_nonneg fun v _ ↦ hg_nn v) ?_
  refine mul_nonneg (by positivity) (mul_nonneg (by positivity) ?_)
  refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
  split_ifs with huv
  · exact hf_nn u v huv
  · exact le_rfl

@[simp]
theorem weightedEntrySum_bot [Fintype V] [DecidableRel (⊥ : SimpleGraph V).Adj]
    (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) :
    weightedEntrySum (⊥ : SimpleGraph V) f g = (Fintype.card V : ℝ) * g 0 := by
  rw [weightedEntrySum_def, trace_weightedAdjDegMatrix, degreeTopologicalIndex_bot]
  simp [nsmul_eq_mul]

/-- For the adjacency parameters `f = adjWeight` and `g = 0`, `weightedEntrySum G adjWeight 0`
equals `2 * #G.edgeFinset`. -/
theorem weightedEntrySum_adjWeight_zero [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    weightedEntrySum G adjWeight 0 = 2 * (G.edgeFinset.card : ℝ) := by
  rw [weightedEntrySum_def, trace_weightedAdjDegMatrix G,
    G.degreeTopologicalIndex_adjWeight_eq_card_edgeFinset]
  simp

/-- Explicit total entry sum `weightedEntrySum` on `dendrimerTree n k` (`1 ≤ n`, `2 ≤ k`). -/
theorem weightedEntrySum_dendrimerTree {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    {f : ℝ → ℝ → ℝ} (hf : ∀ x y, f x y = f y x) (g : ℝ → ℝ) :
    weightedEntrySum (dendrimerTree n k) f g =
      (1 + ∑ i ∈ Finset.range (n - 1), (k : ℝ) * ((k : ℝ) - 1) ^ i) * g k +
        (k : ℝ) * ((k : ℝ) - 1) ^ (n - 1) * g 1 +
        2 * ((∑ i ∈ Finset.range (n - 1), (k : ℝ) * ((k : ℝ) - 1) ^ i) * f k k +
          (k : ℝ) * ((k : ℝ) - 1) ^ (n - 1) * f 1 k) := by
  rw [weightedEntrySum_def, trace_weightedAdjDegMatrix, sum_dendrimerTree_degree hn hk g,
    degreeTopologicalIndex_dendrimerTree hn hk hf]

/-- Explicit total entry sum `weightedEntrySum` on `betheTree n k` (`2 ≤ n`, `2 ≤ k`). -/
theorem weightedEntrySum_betheTree {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    {f : ℝ → ℝ → ℝ} (hf : ∀ x y, f x y = f y x) (g : ℝ → ℝ) :
    weightedEntrySum (betheTree n k) f g =
      g ((k : ℝ) - 1) +
        (∑ i ∈ Finset.range (n - 1), ((k : ℝ) - 1) ^ (i + 1)) * g k +
        ((k : ℝ) - 1) ^ n * g 1 +
        2 * (((k : ℝ) - 1) * f ((k : ℝ) - 1) k +
          (∑ i ∈ Finset.range (n - 2), ((k : ℝ) - 1) ^ (i + 2)) * f k k +
          ((k : ℝ) - 1) ^ n * f 1 k) := by
  rw [weightedEntrySum_def, trace_weightedAdjDegMatrix, sum_betheTree_degree hn hk g,
    degreeTopologicalIndex_betheTree hn hk hf]

/-- **Cauchy–Schwarz upper bound on the squared total entry sum**: for symmetric `f`,
`weightedEntrySum G f g ^ 2 ≤ |V| ^ 2 * ((weightedAdjDegMatrix G f g) ^ 2).trace`, ensuring
`0 ≤ C - (T / N) ^ 2` on every nonempty graph. -/
theorem sq_weightedEntrySum_le_card_sq_mul_trace_sq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {f : ℝ → ℝ → ℝ} (hf : ∀ x y, f x y = f y x)
    (g : ℝ → ℝ) :
    weightedEntrySum G f g ^ 2 ≤
      (Fintype.card V : ℝ) ^ 2 * ((weightedAdjDegMatrix G f g) ^ 2).trace := by
  have h1 : ∑ i : V, ∑ j : V, weightedAdjDegMatrix G f g i j =
      ∑ p : V × V, weightedAdjDegMatrix G f g p.1 p.2 :=
    (Fintype.sum_prod_type' fun i j ↦ weightedAdjDegMatrix G f g i j).symm
  have h2 : ∑ i : V, ∑ j : V, weightedAdjDegMatrix G f g i j ^ 2 =
      ∑ p : V × V, weightedAdjDegMatrix G f g p.1 p.2 ^ 2 :=
    (Fintype.sum_prod_type' fun i j ↦ weightedAdjDegMatrix G f g i j ^ 2).symm
  rw [weightedEntrySum_eq_sum_entries G f g, h1,
    Matrix.IsSymm.trace_sq_eq_sum_sq (isSymm_weightedAdjDegMatrix G g hf), h2]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (V × V)))
    (f := fun p : V × V ↦ weightedAdjDegMatrix G f g p.1 p.2)
  simpa only [Finset.card_univ, Fintype.card_prod, Nat.cast_mul, sq] using hcs

private lemma koolenMoulton_monotone_aux {nR C a b : ℝ} (hn : 1 ≤ nR) (ha : 0 ≤ a)
    (hab : a ≤ b) (hCa : C ≤ nR * a ^ 2) (hbC : b ^ 2 ≤ C) :
    b + Real.sqrt ((nR - 1) * (C - b ^ 2)) ≤ a + Real.sqrt ((nR - 1) * (C - a ^ 2)) := by
  have hn1 : 0 ≤ nR - 1 := by linarith
  have hab_sq : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha hab 2
  have haC : a ^ 2 ≤ C := hab_sq.trans hbC
  have hCb : C ≤ nR * b ^ 2 := hCa.trans (mul_le_mul_of_nonneg_left hab_sq (by linarith))
  set sa := Real.sqrt ((nR - 1) * (C - a ^ 2))
  set sb := Real.sqrt ((nR - 1) * (C - b ^ 2))
  have hsa_nn : 0 ≤ sa := Real.sqrt_nonneg _
  have hsb_nn : 0 ≤ sb := Real.sqrt_nonneg _
  have hsa_sq : sa ^ 2 = (nR - 1) * (C - a ^ 2) := Real.sq_sqrt (mul_nonneg hn1 (by linarith))
  have hsb_sq : sb ^ 2 = (nR - 1) * (C - b ^ 2) := Real.sq_sqrt (mul_nonneg hn1 (by linarith))
  have hsa_le : sa ≤ (nR - 1) * a := Real.sqrt_le_iff.mpr ⟨mul_nonneg hn1 ha, by nlinarith⟩
  have hsb_le : sb ≤ (nR - 1) * b :=
    Real.sqrt_le_iff.mpr ⟨mul_nonneg hn1 (ha.trans hab), by nlinarith⟩
  rcases eq_or_lt_of_le (add_nonneg hsa_nn hsb_nn) with hzero | hpos
  · have hsa0 : sa = 0 := by linarith
    have hprod0 : (nR - 1) * (C - a ^ 2) = 0 := by rw [← hsa_sq, hsa0, zero_pow two_ne_zero]
    have hCa_le : C ≤ a ^ 2 := by
      rcases mul_eq_zero.mp hprod0 with h1 | h2
      · linarith [(show nR = 1 by linarith) ▸ hCa]
      · linarith
    linarith [show b = a by nlinarith, hsa0]
  · have hmul : (b - a) * (sa + sb) ≤ (sa - sb) * (sa + sb) := calc
      (b - a) * (sa + sb) ≤ (b - a) * ((nR - 1) * (a + b)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = sa ^ 2 - sb ^ 2 := by linear_combination -hsa_sq + hsb_sq
      _ = (sa - sb) * (sa + sb) := by ring
    linarith [le_of_mul_le_mul_right hmul hpos]

private lemma sum_entries_div_card_le_eigenvalues₀_zero [Fintype V] [DecidableEq V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    (∑ i : V, ∑ j : V, A i j) / (Fintype.card V : ℝ) ≤
      hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by
  set u : EuclideanSpace ℝ V := WithLp.toLp 2 (fun _ : V ↦ (1 : ℝ))
  have hu_norm : ‖u‖ ^ 2 = (Fintype.card V : ℝ) := by rw [EuclideanSpace.norm_sq_eq]; simp [u]
  have hu_inner : ⟪u, A.toEuclideanLin u⟫_ℝ = ∑ i : V, ∑ j : V, A i j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp]; simp [u, dotProduct, Matrix.mulVec]
  have hray := hA.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq u
  rw [hu_inner, hu_norm] at hray
  exact (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr hray

/-- **Koolen–Moulton energy bound for $A_{fg}(G)$**: for any nonempty finite simple graph `G`,
symmetric edge weight `f` nonnegative on edges of `G`, diagonal weight `g` nonnegative on vertex
degrees of `G`, and total entry sum `T = weightedEntrySum G f g` satisfying
`|V| * tr(A_{fg}(G) ^ 2) ≤ T ^ 2`,
`E(A_{fg}(G)) ≤ T / |V| + √((|V| - 1) * (tr(A_{fg}(G) ^ 2) - (T / |V|) ^ 2))`. -/
theorem energy_weightedAdjDegMatrix_le_koolenMoulton [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {f : ℝ → ℝ → ℝ} (hf : ∀ x y, f x y = f y x)
    {g : ℝ → ℝ} (hg_nn : ∀ v : V, 0 ≤ g (G.degree v))
    (hf_nn : ∀ u v : V, G.Adj u v → 0 ≤ f (G.degree u) (G.degree v))
    (hT : (Fintype.card V : ℝ) * ((weightedAdjDegMatrix G f g) ^ 2).trace ≤
      weightedEntrySum G f g ^ 2) :
    (isHermitian_weightedAdjDegMatrix G g hf).energy ≤
      weightedEntrySum G f g / (Fintype.card V : ℝ) +
        Real.sqrt (((Fintype.card V : ℝ) - 1) *
          (((weightedAdjDegMatrix G f g) ^ 2).trace -
            (weightedEntrySum G f g / (Fintype.card V : ℝ)) ^ 2)) := by
  set A := weightedAdjDegMatrix G f g
  set hA := isHermitian_weightedAdjDegMatrix G g hf
  set N : ℕ := Fintype.card V
  set nR : ℝ := (N : ℝ)
  set T : ℝ := weightedEntrySum G f g
  set C : ℝ := (A ^ 2).trace
  set i₀ : Fin N := ⟨0, Fintype.card_pos⟩
  set lam₀ : ℝ := hA.eigenvalues₀ i₀
  have hN1 : 1 ≤ N := Fintype.card_pos
  have hn1 : 1 ≤ nR := Nat.one_le_cast.mpr hN1
  have hn_pos : 0 < nR := by linarith
  have hT_nn : 0 ≤ T := weightedEntrySum_nonneg G hg_nn hf_nn
  have ha_nn : 0 ≤ T / nR := div_nonneg hT_nn hn_pos.le
  have hray : T / nR ≤ lam₀ := by
    rw [show T = ∑ i : V, ∑ j : V, A i j from weightedEntrySum_eq_sum_entries G f g]
    exact sum_entries_div_card_le_eigenvalues₀_zero hA
  have hlam₀_nn : 0 ≤ lam₀ := ha_nn.trans hray
  have hsum_sq : ∑ i : Fin N, hA.eigenvalues₀ i ^ 2 = C := by
    have heq : ∑ i : Fin N, hA.eigenvalues₀ i ^ 2 = ∑ v : V, hA.eigenvalues v ^ 2 :=
      Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin N)) _ _ fun i ↦ by
        rw [hA.eigenvalues_apply_equivOfCardEq]
    have htr : C = ∑ v : V, hA.eigenvalues v ^ 2 := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using hA.trace_pow_eq_sum_eigenvalues_pow 2
    rw [heq, ← htr]
  have hsplit_sq : lam₀ ^ 2 + ∑ i ∈ Finset.univ.erase i₀, |hA.eigenvalues₀ i| ^ 2 = C := by
    rw [← hsum_sq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    exact congrArg (lam₀ ^ 2 + ·) (Finset.sum_congr rfl fun _ _ ↦ sq_abs _)
  have hlam₀_sq_le : lam₀ ^ 2 ≤ C := by
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ.erase i₀) ↦
      sq_nonneg |hA.eigenvalues₀ i|]
  have htail_cs :
      ∑ i ∈ Finset.univ.erase i₀, |hA.eigenvalues₀ i| ≤ Real.sqrt ((nR - 1) * (C - lam₀ ^ 2)) := by
    have hcard_erase : ((Finset.univ.erase i₀).card : ℝ) = nR - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub hN1, Nat.cast_one]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase i₀)
      (f := fun i : Fin N ↦ |hA.eigenvalues₀ i|)
    rw [hcard_erase, show (∑ i ∈ Finset.univ.erase i₀, |hA.eigenvalues₀ i| ^ 2) = C - lam₀ ^ 2
      by linarith] at hcs
    exact Real.le_sqrt_of_sq_le hcs
  have hE_le : hA.energy ≤ lam₀ + Real.sqrt ((nR - 1) * (C - lam₀ ^ 2)) := by
    rw [hA.energy_eq_sum_eigenvalues₀, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      abs_of_nonneg hlam₀_nn]; linarith
  have hCa : C ≤ nR * (T / nR) ^ 2 := by
    rw [show nR * (T / nR) ^ 2 = T ^ 2 / nR by field_simp, le_div_iff₀ hn_pos, mul_comm]; exact hT
  exact hE_le.trans (koolenMoulton_monotone_aux hn1 ha_nn hray hCa hlam₀_sq_le)

/-- Characteristic-polynomial energy formulation of the weighted Koolen–Moulton bound for
`weightedAdjDegMatrix G f g`. -/
theorem charpolyEnergy_weightedAdjDegMatrix_le_koolenMoulton [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {f : ℝ → ℝ → ℝ}
    (hf : ∀ x y, f x y = f y x) {g : ℝ → ℝ} (hg_nn : ∀ v : V, 0 ≤ g (G.degree v))
    (hf_nn : ∀ u v : V, G.Adj u v → 0 ≤ f (G.degree u) (G.degree v))
    (hT : (Fintype.card V : ℝ) * ((weightedAdjDegMatrix G f g) ^ 2).trace ≤
      weightedEntrySum G f g ^ 2) :
    (weightedAdjDegMatrix G f g).charpolyEnergy ≤
      weightedEntrySum G f g / (Fintype.card V : ℝ) +
        Real.sqrt (((Fintype.card V : ℝ) - 1) *
          (((weightedAdjDegMatrix G f g) ^ 2).trace -
            (weightedEntrySum G f g / (Fintype.card V : ℝ)) ^ 2)) := by
  rw [← (isHermitian_weightedAdjDegMatrix G g hf).energy_eq_charpolyEnergy]
  exact energy_weightedAdjDegMatrix_le_koolenMoulton G hf hg_nn hf_nn hT

/-- Pointwise nonnegativity corollary of `energy_weightedAdjDegMatrix_le_koolenMoulton` under
`0 ≤ f` and `0 ≤ g`. -/
theorem energy_weightedAdjDegMatrix_le_koolenMoulton_of_nonneg [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {f : ℝ → ℝ → ℝ}
    (hf_symm : ∀ x y, f x y = f y x) (hf : 0 ≤ f) {g : ℝ → ℝ} (hg : 0 ≤ g)
    (hT : (Fintype.card V : ℝ) * ((weightedAdjDegMatrix G f g) ^ 2).trace ≤
      weightedEntrySum G f g ^ 2) :
    (isHermitian_weightedAdjDegMatrix G g hf_symm).energy ≤
      weightedEntrySum G f g / (Fintype.card V : ℝ) +
        Real.sqrt (((Fintype.card V : ℝ) - 1) *
          (((weightedAdjDegMatrix G f g) ^ 2).trace -
            (weightedEntrySum G f g / (Fintype.card V : ℝ)) ^ 2)) :=
  energy_weightedAdjDegMatrix_le_koolenMoulton G hf_symm (fun v ↦ hg (G.degree v))
    (fun u v _ ↦ hf (G.degree u) (G.degree v)) hT

private lemma rank_adjMatrix_le_two_mul_card_edgeFinset [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).rank ≤ 2 * G.edgeFinset.card := by
  classical
  let S : Finset V := Finset.univ.filter fun v ↦ 1 ≤ G.degree v
  let res : LinearMap.range (G.adjMatrix ℝ).mulVecLin →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun y v ↦ y.1 v.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hres_inj : Function.Injective res := by
    intro y₁ y₂ hy
    apply Subtype.ext; funext v
    by_cases hv : 1 ≤ G.degree v
    · exact congrFun hy ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
    · have hdeg0 : G.degree v = 0 := by omega
      have hemp : G.neighborFinset v = ∅ :=
        Finset.card_eq_zero.mp ((G.card_neighborFinset_eq_degree v).trans hdeg0)
      have hzero_at_v : ∀ y : LinearMap.range (G.adjMatrix ℝ).mulVecLin, y.1 v = 0 := by
        rintro ⟨y, x, hyx⟩
        dsimp only
        rw [← hyx, Matrix.mulVecLin_apply, G.adjMatrix_mulVec_apply, hemp, Finset.sum_empty]
      rw [hzero_at_v y₁, hzero_at_v y₂]
  have hrank_S : (G.adjMatrix ℝ).rank ≤ S.card := by
    have hle := LinearMap.finrank_le_finrank_of_injective hres_inj
    simpa only [Matrix.rank, Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
      Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_one] using hle
  have hcard_S : S.card ≤ 2 * G.edgeFinset.card := calc
    S.card = ∑ _v ∈ S, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ v ∈ S, G.degree v := Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
    _ ≤ ∑ v : V, G.degree v := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  exact hrank_S.trans hcard_S

private lemma energy_le_two_mul_card_edgeFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.energy ≤ 2 * (G.edgeFinset.card : ℝ) := by
  have hrank : ((G.adjMatrix ℝ).rank : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast rank_adjMatrix_le_two_mul_card_edgeFinset G
  refine G.energy_le_sqrt_two_mul_card_edgeFinset_mul_rank.trans
    (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  rw [sq]; exact mul_le_mul_of_nonneg_left hrank (by positivity)

/-- **Classical Koolen–Moulton (2001) bound for graph energy**: for any finite simple graph `G` on
a nonempty vertex set `V` with `M = #G.edgeFinset` edges and `N = Fintype.card V` vertices,
`G.energy ≤ 2 * M / N + √((N - 1) * (2 * M - (2 * M / N) ^ 2))`. -/
theorem energy_le_koolenMoulton [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.energy ≤
      2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) +
        Real.sqrt (((Fintype.card V : ℝ) - 1) *
          (2 * (G.edgeFinset.card : ℝ) -
            (2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) ^ 2)) := by
  set nR : ℝ := (Fintype.card V : ℝ)
  set X : ℝ := 2 * (G.edgeFinset.card : ℝ)
  have hn1 : 1 ≤ nR := Nat.one_le_cast.mpr Fintype.card_pos
  have hn_pos : 0 < nR := by linarith
  have hX_nn : 0 ≤ X := by positivity
  by_cases hXN : nR ≤ X
  · have hT_eq : weightedEntrySum G adjWeight 0 = X := weightedEntrySum_adjWeight_zero G
    have hC_eq : ((weightedAdjDegMatrix G adjWeight 0) ^ 2).trace = X := by
      rw [weightedAdjDegMatrix_adjMatrix G, G.trace_adjMatrix_sq_eq_two_mul_card_edgeFinset ℝ]
    have hT_cond : nR * ((weightedAdjDegMatrix G adjWeight 0) ^ 2).trace ≤
        weightedEntrySum G adjWeight 0 ^ 2 := by
      rw [hC_eq, hT_eq, sq]; exact mul_le_mul_of_nonneg_right hXN hX_nn
    have hE_eq :
        (isHermitian_weightedAdjDegMatrix G (0 : ℝ → ℝ) adjWeight_comm).energy = G.energy := by
      rw [(isHermitian_weightedAdjDegMatrix G (0 : ℝ → ℝ) adjWeight_comm).energy_eq_charpolyEnergy,
        weightedAdjDegMatrix_adjMatrix G, G.energy_eq_charpolyEnergy]
    have hkm := energy_weightedAdjDegMatrix_le_koolenMoulton G adjWeight_comm
      (g := 0) (fun _ ↦ le_rfl) (fun _ _ _ ↦ zero_le_one) hT_cond
    rwa [hE_eq, hT_eq, hC_eq] at hkm
  · have hle : X ≤ nR := le_of_not_ge hXN
    refine (energy_le_two_mul_card_edgeFinset G).trans ?_
    suffices hsub : X - X / nR ≤ Real.sqrt ((nR - 1) * (X - (X / nR) ^ 2)) by linarith
    refine Real.le_sqrt_of_sq_le ?_
    have hdiff : (nR - 1) * (X - (X / nR) ^ 2) - (X - X / nR) ^ 2 =
        X * (nR - 1) * (nR - X) / nR := by field_simp; ring
    have hnn : 0 ≤ X * (nR - 1) * (nR - X) / nR :=
      div_nonneg (mul_nonneg (mul_nonneg hX_nn (by linarith)) (by linarith)) hn_pos.le
    linarith

end KoolenMoulton

/-! ### Star Threshold on $L^+(B_{1,k})$ and Non-Vacuity Witness on $L^+(D_{2,3})$ -/

section ThresholdAndWitness

/-- For `1 ≤ k`, the `1`-layer Bethe tree $B_{1,k} \cong K_{1,k-1}$ has `k` vertices. -/
theorem card_betheVertex_one {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (BetheVertex 1 k) = k := by
  rw [card_betheVertex, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]; omega

private lemma degree_betheTree_one_eq_ite (k : ℕ) (v : BetheVertex 1 k) :
    (betheTree 1 k).degree v = if v.1.length = 0 then k - 1 else 1 := by
  by_cases hv0 : v.1.length = 0
  · simp [hv0, degree_betheTree_of_eq_zero le_rfl hv0]
  · simp [hv0, degree_betheTree_of_eq le_rfl (le_antisymm (BetheVertex.length_le 1 k v) (by omega))]

private lemma sum_betheTree_one_degree {k : ℕ} (hk : 2 ≤ k) (ψ : ℝ → ℝ) :
    ∑ v : BetheVertex 1 k, ψ ((betheTree 1 k).degree v) =
      ψ ((k : ℝ) - 1) + ((k : ℝ) - 1) * ψ 1 := by
  have hk1 := cast_sub_one_of_two_le hk
  rw [sum_sphericallySymmetricVertex_eq_sum_level (BetheVertex.length_le 1 k)
    (fl := fun j ↦ if j = 0 then ψ ((k : ℝ) - 1) else ψ 1)]
  · change ∑ j ∈ Finset.range 2, (betheLevelCard 1 k j : ℝ) *
      (if j = 0 then ψ ((k : ℝ) - 1) else ψ 1) = _
    rw [Finset.sum_range_succ, Finset.sum_range_one, betheLevelCard_zero,
      betheLevelCard_eq_pow le_rfl, pow_one]
    simp only [↓reduceIte, Nat.cast_one, one_mul, one_ne_zero, hk1]
  · intro v; rw [degree_betheTree_one_eq_ite k v]; split_ifs <;> simp [hk1]

private lemma degreeTopologicalIndex_betheTree_one_const_one {k : ℕ} (hk : 2 ≤ k) :
    (betheTree 1 k).degreeTopologicalIndex (fun _ _ ↦ 1) = (k : ℝ) - 1 := by
  rw [degreeTopologicalIndex_sphericallySymmetricTree (betheTree_def 1 k)
    (BetheVertex.length_le 1 k) (dl := fun j ↦ if j = 0 then k - 1 else 1)
    (degree_betheTree_one_eq_ite k) (fun _ _ ↦ rfl)]
  change ∑ j ∈ Finset.range 1, (betheLevelCard 1 k (j + 1) : ℝ) * 1 = _
  rw [Finset.sum_range_one, betheLevelCard_eq_pow le_rfl, pow_one, mul_one,
    cast_sub_one_of_two_le hk]

/-- For `2 ≤ k`, the signless Laplacian total entry sum $T$ on `betheTree 1 k` equals
`4 * (k - 1)`. -/
theorem weightedEntrySum_signlessLap_betheTree_one {k : ℕ} (hk : 2 ≤ k) :
    weightedEntrySum (betheTree 1 k) (fun _ _ ↦ 1) id = 4 * ((k : ℝ) - 1) := by
  rw [weightedEntrySum_def, trace_weightedAdjDegMatrix, sum_betheTree_one_degree hk id,
    degreeTopologicalIndex_betheTree_one_const_one hk]
  simp only [id_eq]; ring

/-- For `2 ≤ k`, the signless Laplacian second spectral moment $C = \mathrm{tr}(L^+(B_{1,k})^2)$
on `betheTree 1 k` equals `(k - 1) * (k + 2)`. -/
theorem trace_sq_signlessLap_betheTree_one {k : ℕ} (hk : 2 ≤ k) :
    ((weightedAdjDegMatrix (betheTree 1 k) (fun _ _ ↦ 1) id) ^ 2).trace =
      ((k : ℝ) - 1) * ((k : ℝ) + 2) := by
  have h1 : (fun _ _ : ℝ ↦ (1 : ℝ) ^ 2) = fun _ _ ↦ (1 : ℝ) := by funext _ _; norm_num
  rw [trace_sq_weightedAdjDegMatrix (betheTree 1 k) (fun _ _ ↦ rfl) id,
    sum_betheTree_one_degree hk (fun x ↦ id x ^ 2), h1,
    degreeTopologicalIndex_betheTree_one_const_one hk]
  simp only [id_eq]; ring

/-- **Quadratic characterization of the Koolen–Moulton condition on $L^+(B_{1,k})$**: for `2 ≤ k`,
`N * C ≤ T ^ 2` holds if and only if `(k : ℝ) ^ 2 - 14 * (k : ℝ) + 16 ≤ 0`. -/
theorem koolenMoulton_cond_signlessLap_betheTree_one_iff_quad {k : ℕ} (hk : 2 ≤ k) :
    (Fintype.card (BetheVertex 1 k) : ℝ) *
        ((weightedAdjDegMatrix (betheTree 1 k) (fun _ _ ↦ 1) id) ^ 2).trace ≤
      weightedEntrySum (betheTree 1 k) (fun _ _ ↦ 1) id ^ 2 ↔
        (k : ℝ) ^ 2 - 14 * (k : ℝ) + 16 ≤ 0 := by
  rw [card_betheVertex_one (by omega), trace_sq_signlessLap_betheTree_one hk,
    weightedEntrySum_signlessLap_betheTree_one hk]
  have hk_pos : 0 < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hfac :
      (k : ℝ) * (((k : ℝ) - 1) * ((k : ℝ) + 2)) - (4 * ((k : ℝ) - 1)) ^ 2 =
        ((k : ℝ) - 1) * ((k : ℝ) ^ 2 - 14 * (k : ℝ) + 16) := by ring
  exact ⟨fun h ↦ by nlinarith,
    fun h ↦ by linarith [mul_nonpos_of_nonneg_of_nonpos hk_pos.le h]⟩

/-- **Exact integer threshold for the Koolen–Moulton condition on $L^+(B_{1,k})$**: for `2 ≤ k`,
`N * C ≤ T ^ 2` holds if and only if `k ≤ 12`. -/
theorem koolenMoulton_cond_signlessLap_betheTree_one_iff {k : ℕ} (hk : 2 ≤ k) :
    (Fintype.card (BetheVertex 1 k) : ℝ) *
        ((weightedAdjDegMatrix (betheTree 1 k) (fun _ _ ↦ 1) id) ^ 2).trace ≤
      weightedEntrySum (betheTree 1 k) (fun _ _ ↦ 1) id ^ 2 ↔ k ≤ 12 := by
  rw [koolenMoulton_cond_signlessLap_betheTree_one_iff_quad hk]
  constructor
  · intro h
    by_contra hgt
    have hk13 : (13 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 13 ≤ k by omega)
    nlinarith [show (k : ℝ) ^ 2 - 14 * (k : ℝ) + 16 = ((k : ℝ) - 13) * ((k : ℝ) - 1) + 3 by ring]
  · intro hle
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk12 : (k : ℝ) ≤ 12 := by exact_mod_cast hle
    nlinarith [show (k : ℝ) ^ 2 - 14 * (k : ℝ) + 16 = ((k : ℝ) - 2) * ((k : ℝ) - 12) - 8 by ring]

/-- **Failure of the Koolen–Moulton hypothesis on $L^+(B_{1,k})$ for `12 < k`**: for every integer
`k > 12`, `T ^ 2 < N * C` holds strictly on `betheTree 1 k` with signless Laplacian parameters. -/
theorem sq_weightedEntrySum_lt_card_mul_trace_sq_signlessLap_betheTree_one {k : ℕ} (hk : 12 < k) :
    weightedEntrySum (betheTree 1 k) (fun _ _ ↦ 1) id ^ 2 <
      (Fintype.card (BetheVertex 1 k) : ℝ) *
        ((weightedAdjDegMatrix (betheTree 1 k) (fun _ _ ↦ 1) id) ^ 2).trace := by
  rw [← not_le, koolenMoulton_cond_signlessLap_betheTree_one_iff (by omega)]
  omega

/-- **Intended-domain parameter evaluation on $L^+(D_{2,3})$**: the `2`-layer ternary dendrimer
tree `dendrimerTree 2 3` has `N = 10` vertices, signless Laplacian total entry sum `T = 36`,
second spectral moment `C = 60`, and satisfies the Koolen–Moulton condition `N * C ≤ T ^ 2`
(`600 ≤ 1296`). -/
theorem koolenMoulton_signlessLap_dendrimerTree_two_three_params :
    Fintype.card (DendrimerVertex 2 3) = 10 ∧
      weightedEntrySum (dendrimerTree 2 3) (fun _ _ ↦ 1) id = 36 ∧
      ((weightedAdjDegMatrix (dendrimerTree 2 3) (fun _ _ ↦ 1) id) ^ 2).trace = 60 ∧
      (Fintype.card (DendrimerVertex 2 3) : ℝ) *
          ((weightedAdjDegMatrix (dendrimerTree 2 3) (fun _ _ ↦ 1) id) ^ 2).trace ≤
        weightedEntrySum (dendrimerTree 2 3) (fun _ _ ↦ 1) id ^ 2 := by
  have hcard : Fintype.card (DendrimerVertex 2 3) = 10 := by
    rw [card_dendrimerVertex, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      dendrimerLevelCard_zero, dendrimerLevelCard_eq_mul_pow (by decide) (by decide) (by decide),
      dendrimerLevelCard_eq_mul_pow (by decide) (by decide) (by decide)]
    decide
  have hT : weightedEntrySum (dendrimerTree 2 3) (fun _ _ ↦ 1) id = 36 := by
    rw [weightedEntrySum_dendrimerTree (by decide) (by decide) (fun _ _ ↦ rfl) id]
    simp only [Nat.reduceSub, Finset.sum_range_one, pow_zero, pow_one, id_eq, Nat.cast_ofNat]
    norm_num
  have hC : ((weightedAdjDegMatrix (dendrimerTree 2 3) (fun _ _ ↦ 1) id) ^ 2).trace = 60 := by
    rw [trace_sq_weightedAdjDegMatrix_dendrimerTree (by decide) (by decide) (fun _ _ ↦ rfl) id]
    simp only [Nat.reduceSub, Finset.sum_range_one, pow_zero, pow_one, id_eq, Nat.cast_ofNat]
    norm_num
  exact ⟨hcard, hT, hC, by rw [hcard, hT, hC]; norm_num⟩

/-- **Joint non-vacuity instantiation of the weighted Koolen–Moulton bound on $L^+(D_{2,3})$**: all
hypotheses of `energy_weightedAdjDegMatrix_le_koolenMoulton` hold on `dendrimerTree 2 3` with
signless Laplacian parameters, yielding the concrete bound
`E(L^+(D_{2,3})) ≤ 36 / 10 + √(9 * (60 - (36 / 10) ^ 2))`. -/
theorem energy_signlessLap_dendrimerTree_two_three_le_koolenMoulton :
    (isHermitian_weightedAdjDegMatrix (dendrimerTree 2 3) (f := fun _ _ ↦ 1) id
          (fun _ _ ↦ rfl)).energy ≤
        weightedEntrySum (dendrimerTree 2 3) (fun _ _ ↦ 1) id /
            (Fintype.card (DendrimerVertex 2 3) : ℝ) +
          Real.sqrt (((Fintype.card (DendrimerVertex 2 3) : ℝ) - 1) *
            (((weightedAdjDegMatrix (dendrimerTree 2 3) (fun _ _ ↦ 1) id) ^ 2).trace -
              (weightedEntrySum (dendrimerTree 2 3) (fun _ _ ↦ 1) id /
                (Fintype.card (DendrimerVertex 2 3) : ℝ)) ^ 2)) ∧
      (isHermitian_weightedAdjDegMatrix (dendrimerTree 2 3) (f := fun _ _ ↦ 1) id
          (fun _ _ ↦ rfl)).energy ≤
        (36 : ℝ) / 10 + Real.sqrt (9 * (60 - ((36 : ℝ) / 10) ^ 2)) := by
  have : Nonempty (DendrimerVertex 2 3) := ⟨SphericallySymmetricVertex.root _⟩
  obtain ⟨hcard, hT, hC, hcond⟩ := koolenMoulton_signlessLap_dendrimerTree_two_three_params
  have hkm := energy_weightedAdjDegMatrix_le_koolenMoulton (dendrimerTree 2 3)
    (f := fun _ _ ↦ 1) (g := id) (fun _ _ ↦ rfl) (fun _ ↦ Nat.cast_nonneg _)
    (fun _ _ _ ↦ zero_le_one) hcond
  exact ⟨hkm, hkm.trans_eq (by rw [hcard, hT, hC]; norm_num)⟩

end ThresholdAndWitness

end SimpleGraph

end Papers.arxiv_2610_10107
