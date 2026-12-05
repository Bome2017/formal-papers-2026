module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Celine Prabha S, Dhivviyanandam I, "Degree
   Adjacency Diametrical Matrix of Graphs Spectral Properties and Energy Bounds",
   arXiv:2610.13114, https://arxiv.org/abs/2610.13114. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Degree–Adjacency–Diametrical Matrix: Core Definitions and Basic Spectral API

This module defines the Degree–Adjacency–Diametrical matrix `dadMatrix`, its ordered real
eigenvalues `dadEigenvalues`, the DAD energy `dadEnergy`, and the ordered diametrical vertex-pair
count `diamPairCount`, together with entrywise characterization, Hermitian symmetry, graph
isomorphism invariance, and fundamental spectral trace identities.

## Main declarations

- `Papers.arxiv_2610_13114.dadMatrix`: the Degree–Adjacency–Diametrical matrix $DAD(G)$.
- `Papers.arxiv_2610_13114.isSymm_dadMatrix` and
  `Papers.arxiv_2610_13114.isHermitian_dadMatrix_real`: symmetry and real Hermitianness of
  $DAD(G)$.
- `Papers.arxiv_2610_13114.dadEigenvalues`: the nonincreasing eigenvalues
  $\mu_1 \ge \mu_2 \ge \cdots \ge \mu_n$ of `dadMatrix G ℝ`.
- `Papers.arxiv_2610_13114.dadEnergy`: the DAD energy $E_{DAD}(G) = \sum_{i=1}^n |\mu_i|$.
- `Papers.arxiv_2610_13114.diamPairCount`: the ordered diametrical pair count
  $\hat{d}(G) = |\{(u, v) \in V(G)^2 : u \ne v,\, d(u, v) = \mathrm{diam}(G)\}|$.
- Isomorphism invariance (`reindex_dadMatrix_iso`, `charpoly_dadMatrix_eq_of_iso`,
  `dadEigenvalues_eq_of_iso`, `dadEnergy_eq_of_iso`, `diamPairCount_eq_of_iso`) and basic trace
  formulas.

## Source correspondence

Corresponds to Section 1 (`main.tex:153-207`) and the trace setup
in Section 2 (`main.tex:658-714`).

## Formalization Notes

None in the definitions; statement discrepancies in downstream theorems are handled in the
respective theorem modules and `README.md#formalization-notes`.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2610_13114

/-! ### 1. The Degree–Adjacency–Diametrical Matrix `dadMatrix` -/

private lemma diam_eq_of_iso_aux {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    G.diam = H.diam := by
  have hdiam : G.ediam = H.ediam := by
    refine le_antisymm (SimpleGraph.ediam_le_iff.mpr fun u v ↦ ?_)
      (SimpleGraph.ediam_le_iff.mpr fun a b ↦ ?_)
    · rw [← e.edist_eq u v]
      exact SimpleGraph.edist_le_ediam
    · calc
        H.edist a b = H.edist (e (e.symm a)) (e (e.symm b)) := by
          simp only [RelIso.apply_symm_apply]
        _ = G.edist (e.symm a) (e.symm b) := e.edist_eq (e.symm a) (e.symm b)
        _ ≤ G.ediam := SimpleGraph.edist_le_ediam
  exact congrArg ENat.toNat hdiam

section DadMatrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **Degree–Adjacency–Diametrical (DAD) matrix** $DAD(G)$ of a finite simple graph `G` with
entries in a ring/semiring `R`: diagonal entries equal the vertex degree `G.degree u`, adjacent
pairs have entry `1`, distinct non-adjacent pairs at distance `G.diam` have entry `G.diam`, and all
remaining pairs have entry `0`. -/
noncomputable def dadMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*)
    [AddMonoidWithOne R] : Matrix V V R :=
  Matrix.of fun u v ↦
    if u = v then (G.degree u : R)
    else if G.Adj u v then 1
    else if G.dist u v = G.diam then (G.diam : R)
    else 0

/-- Definitional expansion of `dadMatrix`. -/
theorem dadMatrix_def (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [AddMonoidWithOne R] :
    dadMatrix G R = Matrix.of fun u v ↦
      if u = v then (G.degree u : R)
      else if G.Adj u v then 1
      else if G.dist u v = G.diam then (G.diam : R)
      else 0 := by
  rfl

/-- Entrywise evaluation of `dadMatrix`. -/
@[simp, grind =]
theorem dadMatrix_apply (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [AddMonoidWithOne R]
    (u v : V) :
    dadMatrix G R u v =
      if u = v then (G.degree u : R)
      else if G.Adj u v then 1
      else if G.dist u v = G.diam then (G.diam : R)
      else 0 := by
  rfl

/-- Diagonal entries of `dadMatrix G R` equal the vertex degrees. -/
theorem dadMatrix_apply_self (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*)
    [AddMonoidWithOne R] (u : V) :
    dadMatrix G R u u = (G.degree u : R) := by
  simp

/-- Adjacent pairs have entry `1` in `dadMatrix G R`. -/
theorem dadMatrix_apply_of_adj {G : SimpleGraph V} [DecidableRel G.Adj] (R : Type*)
    [AddMonoidWithOne R] {u v : V} (h : G.Adj u v) :
    dadMatrix G R u v = 1 := by
  simp [G.ne_of_adj h, h]

/-- Non-adjacent distinct vertices at distance equal to `G.diam` have entry `G.diam` in
`dadMatrix G R`. -/
theorem dadMatrix_apply_of_dist_eq_diam {G : SimpleGraph V} [DecidableRel G.Adj] (R : Type*)
    [AddMonoidWithOne R] {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hdist : G.dist u v = G.diam) :
    dadMatrix G R u v = (G.diam : R) := by
  simp [hne, hnadj, hdist]

/-- Non-adjacent distinct vertices with distance different from `G.diam` have entry `0` in
`dadMatrix G R`. -/
theorem dadMatrix_apply_of_dist_ne_diam {G : SimpleGraph V} [DecidableRel G.Adj] (R : Type*)
    [AddMonoidWithOne R] {u v : V} (hne : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hdist : G.dist u v ≠ G.diam) :
    dadMatrix G R u v = 0 := by
  simp [hne, hnadj, hdist]

/-- Mapping a ring homomorphism `f : R →+* S` entrywise over `dadMatrix G R` yields `dadMatrix G S`.
-/
@[simp]
theorem map_dadMatrix (G : SimpleGraph V) [DecidableRel G.Adj] {R S : Type*} [Semiring R]
    [Semiring S] (f : R →+* S) :
    (dadMatrix G R).map f = dadMatrix G S := by
  ext u v
  simp only [Matrix.map_apply, dadMatrix_apply]
  split_ifs <;> simp

/-- `dadMatrix G R` is symmetric over any `AddMonoidWithOne` `R`. -/
theorem isSymm_dadMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*)
    [AddMonoidWithOne R] :
    (dadMatrix G R).IsSymm := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp
  · have hvu : v ≠ u := Ne.symm huv
    simp only [Matrix.transpose_apply, dadMatrix_apply, huv, hvu, ↓reduceIte, G.adj_comm,
      G.dist_comm]

/-- The real DAD matrix `dadMatrix G ℝ` is Hermitian. -/
theorem isHermitian_dadMatrix_real (G : SimpleGraph V) [DecidableRel G.Adj] :
    (dadMatrix G ℝ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_dadMatrix G ℝ)

/-- Trace of `dadMatrix G R` over any semiring `R` equals `2 * #G.edgeFinset`. -/
theorem trace_dadMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [Semiring R] :
    (dadMatrix G R).trace = 2 * (G.edgeFinset.card : R) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, dadMatrix_apply_self]
  rw [← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]

/-- Isomorphic finite simple graphs have conjugate DAD matrices. -/
theorem reindex_dadMatrix_iso {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (R : Type*) [AddMonoidWithOne R] :
    (dadMatrix G R).reindex e e = dadMatrix H R := by
  ext x y
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, dadMatrix_apply]
  change (if e.symm x = e.symm y then (G.degree (e.symm x) : R)
    else if G.Adj (e.symm x) (e.symm y) then 1
    else if G.dist (e.symm x) (e.symm y) = G.diam then (G.diam : R)
    else 0) = _
  have hdiam : G.diam = H.diam := diam_eq_of_iso_aux e
  by_cases hxy : x = y
  · subst hxy
    have hdeg : G.degree (e.symm x) = H.degree x := by simp
    simp [hdeg]
  · have hne : e.symm x ≠ e.symm y := e.symm.injective.ne hxy
    have hadj : G.Adj (e.symm x) (e.symm y) ↔ H.Adj x y := by
      have h := e.map_rel_iff (a := e.symm x) (b := e.symm y)
      simpa only [RelIso.apply_symm_apply] using h.symm
    have hdist : G.dist (e.symm x) (e.symm y) = H.dist x y := by
      have h := e.dist_eq (e.symm x) (e.symm y)
      simpa only [RelIso.apply_symm_apply] using h.symm
    by_cases hadjH : H.Adj x y
    · have hadjG : G.Adj (e.symm x) (e.symm y) := hadj.mpr hadjH
      simp [hne, hxy, hadjG, hadjH]
    · have hadjG : ¬ G.Adj (e.symm x) (e.symm y) := mt hadj.mp hadjH
      simp [hne, hxy, hadjG, hadjH, hdist, hdiam]

/-- Isomorphic finite simple graphs have equal DAD characteristic polynomials over any commutative
ring `R`. -/
theorem charpoly_dadMatrix_eq_of_iso {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) (R : Type*) [CommRing R] :
    (dadMatrix G R).charpoly = (dadMatrix H R).charpoly := by
  rw [← reindex_dadMatrix_iso e R, Matrix.charpoly_reindex]

end DadMatrix

/-! ### 2. Ordered Real DAD Eigenvalues and DAD Energy -/

section DadSpectrumAndEnergy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The real eigenvalues `μ₁ ≥ μ₂ ≥ ... ≥ μ_n` of `dadMatrix G ℝ`, indexed in nonincreasing order
by `Fin (Fintype.card V)`. -/
noncomputable def dadEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fin (Fintype.card V) → ℝ :=
  (isHermitian_dadMatrix_real G).eigenvalues₀

/-- Definitional expansion of `dadEigenvalues`. -/
theorem dadEigenvalues_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    dadEigenvalues G = (isHermitian_dadMatrix_real G).eigenvalues₀ := by
  rfl

/-- The ordered real DAD eigenvalues are antitone (nonincreasing). -/
theorem dadEigenvalues_antitone (G : SimpleGraph V) [DecidableRel G.Adj] :
    Antitone (dadEigenvalues G) :=
  (isHermitian_dadMatrix_real G).eigenvalues₀_antitone

/-- The multiset of real roots of `(dadMatrix G ℝ).charpoly` equals the multiset of
`dadEigenvalues G`. -/
theorem roots_charpoly_dadMatrix_real (G : SimpleGraph V) [DecidableRel G.Adj] :
    (dadMatrix G ℝ).charpoly.roots = Multiset.map (dadEigenvalues G) Finset.univ.val := by
  simpa [dadEigenvalues_def] using (isHermitian_dadMatrix_real G).roots_charpoly_eq_eigenvalues₀

/-- Linear factorization of `(dadMatrix G ℝ).charpoly` into `X - C (dadEigenvalues G i)`. -/
theorem charpoly_dadMatrix_real_eq_prod (G : SimpleGraph V) [DecidableRel G.Adj] :
    (dadMatrix G ℝ).charpoly =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (dadEigenvalues G i)) := by
  rw [(isHermitian_dadMatrix_real G).charpoly_eq]
  exact Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm
    _ _ fun _ ↦ rfl

/-- Every `dadEigenvalues G i` is a root of `(dadMatrix G ℝ).charpoly`. -/
@[simp, grind =]
theorem eval_charpoly_dadMatrix_dadEigenvalues (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    (dadMatrix G ℝ).charpoly.eval (dadEigenvalues G i) = 0 := by
  rw [charpoly_dadMatrix_real_eq_prod, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- The **DAD energy** $E_{DAD}(G) = \sum_{i=1}^n |\mu_i|$ of a finite simple graph `G`. -/
noncomputable def dadEnergy (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  ∑ i : Fin (Fintype.card V), |dadEigenvalues G i|

/-- Definitional expansion of `dadEnergy`. -/
theorem dadEnergy_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    dadEnergy G = ∑ i : Fin (Fintype.card V), |dadEigenvalues G i| := by
  rfl

/-- The DAD energy of any finite simple graph is nonnegative. -/
theorem dadEnergy_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] : 0 ≤ dadEnergy G :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The DAD energy equals the sum of absolute values of all roots of `(dadMatrix G ℝ).charpoly`. -/
theorem dadEnergy_eq_sum_abs_roots (G : SimpleGraph V) [DecidableRel G.Adj] :
    dadEnergy G = ((dadMatrix G ℝ).charpoly.roots.map abs).sum := by
  rw [dadEnergy_def, roots_charpoly_dadMatrix_real, Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl

/-- Isomorphic finite simple graphs have identical ordered real DAD eigenvalue tuples up to
`finCongr`. -/
theorem dadEigenvalues_eq_of_iso {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    dadEigenvalues G = dadEigenvalues H ∘ finCongr (Fintype.card_congr e.toEquiv) := by
  have hlist : List.ofFn (dadEigenvalues G) = List.ofFn (dadEigenvalues H) := by
    rw [dadEigenvalues_def, dadEigenvalues_def,
      ← (isHermitian_dadMatrix_real G).sort_roots_charpoly_eq_eigenvalues₀,
      ← (isHermitian_dadMatrix_real H).sort_roots_charpoly_eq_eigenvalues₀,
      charpoly_dadMatrix_eq_of_iso e ℝ]
  funext i
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  have hiW : i.val < Fintype.card W := Fintype.card_congr e.toEquiv ▸ i.isLt
  simp only [List.getElem?_ofFn, i.isLt, hiW, ↓reduceDIte, Option.some.injEq] at hget
  exact hget.trans (congrArg (dadEigenvalues H) (Fin.ext rfl))

/-- Isomorphic finite simple graphs have equal DAD energy. -/
theorem dadEnergy_eq_of_iso {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    dadEnergy G = dadEnergy H := by
  rw [dadEnergy_def, dadEnergy_def, dadEigenvalues_eq_of_iso e]
  exact Fintype.sum_equiv (finCongr (Fintype.card_congr e.toEquiv)) _ _ fun _ ↦ rfl

/-- Helper to identify `dadEigenvalues G` from an explicit antitone eigenvalue tuple matching the
characteristic polynomial roots. -/
theorem dadEigenvalues_eq_of_roots_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Fin (Fintype.card V) → ℝ) (hf : Antitone f)
    (hroots : (dadMatrix G ℝ).charpoly.roots = Multiset.map f Finset.univ.val) :
    dadEigenvalues G = f := by
  have hsort := (isHermitian_dadMatrix_real G).sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn,
    show (RCLike.re : ℝ → ℝ) ∘ f = f from rfl, Multiset.coe_sort,
    List.mergeSort_of_pairwise (by
      simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
      exact hf.sortedGE_ofFn)] at hsort
  exact List.ofFn_inj.mp hsort.symm

end DadSpectrumAndEnergy

/-! ### 3. Diametrical Pair Count and Spectral Moments -/

section DiamPairAndMoments

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number $\hat{d}(G) = |\{(u, v) \in V(G)^2 : u \ne v,\, d(u, v) = \mathrm{diam}(G)\}|$
of ordered pairs of distinct vertices at distance equal to the diameter of `G`. -/
noncomputable def diamPairCount (G : SimpleGraph V) : ℕ :=
  (Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ G.dist p.1 p.2 = G.diam).card

/-- Definitional expansion of `diamPairCount`. -/
theorem diamPairCount_def (G : SimpleGraph V) :
    diamPairCount G =
      (Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ G.dist p.1 p.2 = G.diam).card := by
  rfl

/-- Isomorphic finite simple graphs have equal ordered diametrical pair counts. -/
theorem diamPairCount_eq_of_iso {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    diamPairCount G = diamPairCount H := by
  rw [diamPairCount_def, diamPairCount_def]
  have hdiam_nat : G.diam = H.diam := diam_eq_of_iso_aux e
  refine Finset.card_bij (fun p _ ↦ (e p.1, e p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨e.injective.ne hp.1, by rw [e.dist_eq, hp.2, hdiam_nat]⟩
  · intro p q _ _ hpq
    ext <;> exact e.injective (by simp [Prod.ext_iff] at hpq; tauto)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(e.symm q.1, e.symm q.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨e.symm.injective.ne hq.1, ?_⟩
    have hdist : G.dist (e.symm q.1) (e.symm q.2) = H.dist q.1 q.2 := by
      have h := e.dist_eq (e.symm q.1) (e.symm q.2)
      simpa only [RelIso.apply_symm_apply] using h.symm
    rw [hdist, hdiam_nat, hq.2]

/-- The sum of the real DAD eigenvalues of any finite simple graph equals `2 * #G.edgeFinset`. -/
theorem sum_dadEigenvalues_eq_two_mul_card_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), dadEigenvalues G i = 2 * (G.edgeFinset.card : ℝ) := by
  have hsum : ∑ i : Fin (Fintype.card V), dadEigenvalues G i =
      ∑ v : V, (isHermitian_dadMatrix_real G).eigenvalues v :=
    (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)).symm _ _ fun _ ↦ rfl).symm
  rw [hsum]
  simpa only [RCLike.ofReal_real_eq_id, id_eq, trace_dadMatrix] using
    (isHermitian_dadMatrix_real G).trace_eq_sum_eigenvalues.symm

/-- For any real symmetric matrix `M`, `trace (M ^ 2) = ∑ u, ∑ v, (M u v) ^ 2`. -/
theorem trace_sq_eq_sum_sq_of_isSymm {M : Matrix V V ℝ} (hM : M.IsSymm) :
    (M ^ 2).trace = ∑ u : V, ∑ v : V, (M u v) ^ 2 := by
  rw [sq, Matrix.trace]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← hM.apply v u, sq]

/-- The sum of squares of the real DAD eigenvalues equals `trace ((dadMatrix G ℝ) ^ 2)`. -/
theorem sum_dadEigenvalues_sq_eq_trace_sq (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), dadEigenvalues G i ^ 2 = ((dadMatrix G ℝ) ^ 2).trace := by
  have hsum : ∑ i : Fin (Fintype.card V), dadEigenvalues G i ^ 2 =
      ∑ v : V, (isHermitian_dadMatrix_real G).eigenvalues v ^ 2 := by
    refine Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))) _ _
      fun i ↦ ?_
    rw [dadEigenvalues_def, (isHermitian_dadMatrix_real G).eigenvalues_apply_equivOfCardEq]
  rw [hsum]
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using
    ((isHermitian_dadMatrix_real G).trace_pow_eq_sum_eigenvalues_pow 2).symm

/-- The sum of squares of the real DAD eigenvalues equals the sum of squares of all entries of
`dadMatrix G ℝ`. -/
theorem sum_dadEigenvalues_sq_eq_sum_entries_sq (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), dadEigenvalues G i ^ 2 =
      ∑ u : V, ∑ v : V, (dadMatrix G ℝ u v) ^ 2 := by
  rw [sum_dadEigenvalues_sq_eq_trace_sq, trace_sq_eq_sum_sq_of_isSymm (isSymm_dadMatrix G ℝ)]

end DiamPairAndMoments

end Papers.arxiv_2610_13114
