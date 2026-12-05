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

public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2610_13114.Defs

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import PaperLib.Combinatorics.WeightedSpectrum.Equitable

/-!
# DAD Spectra of Complete, Complete Multipartite, Bipartite, and Star Graphs

This module computes the characteristic polynomials and real spectra of the
Degree–Adjacency–Diametrical (DAD) matrix for complete graphs $K_n$, complete multipartite graphs
$K_{n_1, \dots, n_m}$, complete bipartite graphs $K_{m, n}$, and star graphs $S_n = K_{1, n-1}$,
along with the ordered DAD eigenvalues and DAD energies of $K_n$ and $S_n$.

## Main declarations

- **Complete graphs $K_n$ ($n \ge 2$)**: `dadMatrix_completeGraph_apply`,
  `charpoly_dadMatrix_completeGraph`, `roots_charpoly_dadMatrix_completeGraph`,
  `dadEigenvalues_completeGraph`, `dadEnergy_completeGraph`.
- **Complete multipartite graphs $K_{n_1, \dots, n_m}$ ($m \ge 2$, $n_i \ge 1$)**:
  `dadMatrix_completeMultipartiteGraphFin_apply`,
  `charpoly_dadMatrix_completeMultipartiteGraphFin`,
  `roots_charpoly_dadMatrix_completeMultipartiteGraphFin`,
  `charpoly_dadMatrix_completeMultipartiteGraph`,
  `roots_charpoly_dadMatrix_completeMultipartiteGraph`.
- **Complete bipartite graphs $K_{m, n}$ ($m, n \ge 2$)**:
  `charpoly_dadMatrix_completeBipartiteGraph`,
  `roots_charpoly_dadMatrix_completeBipartiteGraph`.
- **Star graphs $S_n$ ($n \ge 2$)**:
  `charpoly_dadMatrix_starGraph_two`, `charpoly_dadMatrix_starGraph_of_three_le`,
  `charpoly_dadMatrix_starGraph`, `roots_charpoly_dadMatrix_starGraph_two`,
  `roots_charpoly_dadMatrix_starGraph_of_three_le`, `roots_charpoly_dadMatrix_starGraph`,
  `dadEigenvalues_starGraph`, `dadEnergy_starGraph`.

## Source correspondence

Corresponds to Section 2 (`main.tex:389-602`):
- Theorem 2.3 (`main.tex:389-460`): complete graphs $K_n$.
- Theorem 2.4 (`main.tex:474-559`): complete multipartite graphs $K_{n_1,\dots,n_m}$.
- Corollary 2.5 (`main.tex:561-582`): complete bipartite graphs $K_{m,n}$.
- Corollary 2.6 (`main.tex:584-602`): star graphs $S_n = K_{1,n-1}$.

## Formalization Notes

None in the theorem statements; the proof of Theorem 2.4 handles both diameter $2$ (when some part
has size at least $2$) and diameter $1$ (when all parts have size $1$, i.e., $K_m$).
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2610_13114

/-! ### 1. Polynomial and Summation Helpers -/

section Helpers

private lemma roots_X_sub_C_pow (a : ℝ) (k : ℕ) :
    ((Polynomial.X - Polynomial.C a) ^ k).roots = Multiset.replicate k a := by
  rw [Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

private lemma roots_prod_X_sub_C_pow {ι : Type*} (s : Finset ι) (a : ι → ℝ) (k : ι → ℕ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (a i)) ^ k i).roots =
      ∑ i ∈ s, Multiset.replicate (k i) (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hf : ((Polynomial.X - Polynomial.C (a i)) ^ k i).Monic :=
      (Polynomial.monic_X_sub_C (a i)).pow (k i)
    have hprod : (∏ j ∈ s, (Polynomial.X - Polynomial.C (a j)) ^ k j).Monic :=
      Polynomial.monic_prod_of_monic s _ fun j _ ↦ (Polynomial.monic_X_sub_C (a j)).pow (k j)
    rw [Finset.prod_insert hi, Polynomial.roots_mul (mul_ne_zero hf.ne_zero hprod.ne_zero),
      roots_X_sub_C_pow, ih, Finset.sum_insert hi]

private lemma sum_fin_eq_zero_add_succ {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ) :
    ∑ a : Fin n, f a = f ⟨0, hn⟩ + ∑ k : Fin (n - 1), f ⟨k.1 + 1, by omega⟩ := by
  rw [← (finCongr (Nat.sub_add_cancel hn)).sum_comp, Fin.sum_univ_succ]
  congr 1

end Helpers

/-! ### 2. Theorem 2.3: Complete Graphs $K_n$ -/

section CompleteGraph

/-- Entrywise evaluation of `dadMatrix (⊤ : SimpleGraph (Fin n)) ℝ` for `1 ≤ n`. -/
theorem dadMatrix_completeGraph_apply {n : ℕ} (hn : 1 ≤ n) (u v : Fin n) :
    dadMatrix (⊤ : SimpleGraph (Fin n)) ℝ u v =
      if u = v then (n : ℝ) - 1 else 1 := by
  by_cases huv : u = v
  · subst huv
    have hnf : (⊤ : SimpleGraph (Fin n)).neighborFinset u = Finset.univ.erase u := by
      ext w; simp [ne_comm]
    have hdeg : (⊤ : SimpleGraph (Fin n)).degree u = n - 1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf,
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    rw [dadMatrix_apply_self, hdeg, Nat.cast_sub hn, Nat.cast_one]
    simp
  · rw [dadMatrix_apply_of_adj ℝ (by simp [huv] : (⊤ : SimpleGraph (Fin n)).Adj u v)]
    simp [huv]

/-- Characteristic polynomial of the DAD matrix of the complete graph $K_n$ for $n \ge 2$:
$\Phi_{DAD(K_n)}(x) = (x - 2n + 2)(x - n + 2)^{n-1}$. -/
theorem charpoly_dadMatrix_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    (dadMatrix (⊤ : SimpleGraph (Fin n)) ℝ).charpoly =
      (Polynomial.X - Polynomial.C (2 * (n : ℝ) - 2)) *
        (Polynomial.X - Polynomial.C ((n : ℝ) - 2)) ^ (n - 1) := by
  let p : ℝ[X] := Polynomial.X - Polynomial.C ((n : ℝ) - 2)
  have hcm : (dadMatrix (⊤ : SimpleGraph (Fin n)) ℝ).charmatrix =
      Matrix.diagonal (fun _ : Fin n ↦ p) -
        Matrix.vecMulVec (fun _ : Fin n ↦ (1 : ℝ[X])) (fun _ ↦ 1) := by
    ext u v
    by_cases huv : u = v
    · subst huv
      have h1 : (1 : ℕ) ≤ n := by omega
      simp only [Matrix.charmatrix_apply_eq, dadMatrix_completeGraph_apply h1, ↓reduceIte,
        Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.vecMulVec_apply, mul_one, p]
      have hC : Polynomial.C ((n : ℝ) - 1) = Polynomial.C ((n : ℝ) - 2) + 1 := by
        rw [← Polynomial.C.map_one, ← map_add]; congr 1; ring
      rw [hC]; ring_nf
    · simp only [Matrix.charmatrix_apply_ne _ _ _ huv,
        dadMatrix_completeGraph_apply (by omega : 1 ≤ n), huv, ↓reduceIte, map_one,
        Matrix.sub_apply, Matrix.diagonal_apply_ne _ huv, Matrix.vecMulVec_apply, mul_one,
        zero_sub]
  have hpow : p ^ n = p * p ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  rw [Matrix.charpoly, hcm, Matrix.det_diagonal_sub_vecMulVec]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_mul,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.sum_const, nsmul_eq_mul, hpow]
  have hsub : p - (n : ℝ[X]) = Polynomial.X - Polynomial.C (2 * (n : ℝ) - 2) := by
    have hC : Polynomial.C (2 * (n : ℝ) - 2) = Polynomial.C ((n : ℝ) - 2) + (n : ℝ[X]) := by
      rw [← Polynomial.C_eq_natCast, ← map_add]; congr 1; ring
    simp only [p, hC]; ring
  calc
    p * p ^ (n - 1) - (n : ℝ[X]) * p ^ (n - 1)
        = (p - (n : ℝ[X])) * p ^ (n - 1) := by ring
    _ = (Polynomial.X - Polynomial.C (2 * (n : ℝ) - 2)) * p ^ (n - 1) := by rw [hsub]

/-- Eigenvalue multiset of the DAD matrix of the complete graph $K_n$ for $n \ge 2$:
$\{2n - 2,\, (n - 2)^{(n-1)}\}$. -/
theorem roots_charpoly_dadMatrix_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    (dadMatrix (⊤ : SimpleGraph (Fin n)) ℝ).charpoly.roots =
      {2 * (n : ℝ) - 2} + Multiset.replicate (n - 1) ((n : ℝ) - 2) := by
  have h1 : (Polynomial.X - Polynomial.C (2 * (n : ℝ) - 2) : ℝ[X]) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero _
  have h2 : ((Polynomial.X - Polynomial.C ((n : ℝ) - 2) : ℝ[X]) ^ (n - 1)) ≠ 0 :=
    ((Polynomial.monic_X_sub_C _).pow (n - 1)).ne_zero
  rw [charpoly_dadMatrix_completeGraph hn, Polynomial.roots_mul (mul_ne_zero h1 h2),
    Polynomial.roots_X_sub_C, roots_X_sub_C_pow]

/-- Ordered real DAD eigenvalues of $K_n$ for $n \ge 2$. -/
theorem dadEigenvalues_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    dadEigenvalues (⊤ : SimpleGraph (Fin n)) =
      fun i : Fin (Fintype.card (Fin n)) ↦
        if i.1 = 0 then 2 * (n : ℝ) - 2 else (n : ℝ) - 2 := by
  let f : Fin (Fintype.card (Fin n)) → ℝ :=
    fun i ↦ if i.1 = 0 then 2 * (n : ℝ) - 2 else (n : ℝ) - 2
  have hf : Antitone f := by
    intro i j hij; dsimp [f]
    split_ifs with hj hi
    · exact le_rfl
    · exfalso; exact hi (Nat.le_zero.mp ((Fin.le_iff_val_le_val.mp hij).trans hj.le))
    · have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith
    · exact le_rfl
  have hroots :
      (dadMatrix (⊤ : SimpleGraph (Fin n)) ℝ).charpoly.roots =
        Multiset.map f Finset.univ.val := by
    let z : Fin (Fintype.card (Fin n)) := ⟨0, by simp only [Fintype.card_fin]; omega⟩
    have hconst : Multiset.map f (Finset.univ.erase z).val =
        Multiset.map (fun _ ↦ (n : ℝ) - 2) (Finset.univ.erase z).val := by
      refine Multiset.map_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_val, Finset.mem_erase] at hi
      have hi0 : i.1 ≠ 0 := fun h0 ↦ hi.1 (Fin.ext h0)
      simp [f, hi0]
    have hcard : (Finset.univ.erase z).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ,
        Fintype.card_fin, Fintype.card_fin]
    rw [roots_charpoly_dadMatrix_completeGraph hn, ← Finset.insert_erase (Finset.mem_univ z),
      Finset.insert_val_of_notMem (Finset.notMem_erase z _), Multiset.map_cons,
      show f z = 2 * (n : ℝ) - 2 by simp [f, z], hconst, Multiset.map_const',
      Finset.card_val, hcard, Multiset.singleton_add]
  exact dadEigenvalues_eq_of_roots_eq (⊤ : SimpleGraph (Fin n)) f hf hroots

/-- DAD energy of the complete graph $K_n$ for $n \ge 2$: $E_{DAD}(K_n) = n(n - 1)$. -/
theorem dadEnergy_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    dadEnergy (⊤ : SimpleGraph (Fin n)) = (n : ℝ) * ((n : ℝ) - 1) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [dadEnergy_eq_sum_abs_roots, roots_charpoly_dadMatrix_completeGraph hn, Multiset.map_add,
    Multiset.sum_add, Multiset.map_singleton, Multiset.sum_singleton, Multiset.map_replicate,
    Multiset.sum_replicate, nsmul_eq_mul, abs_of_nonneg (by linarith),
    abs_of_nonneg (by linarith), hcast]
  ring

end CompleteGraph

/-! ### 3. Theorem 2.4: Complete Multipartite Graphs $K_{n_1, \dots, n_m}$ -/

section CompleteMultipartite

private lemma exists_ne_part {m : ℕ} (hm : 2 ≤ m) (i : Fin m) : ∃ j : Fin m, j ≠ i := by
  by_cases hi : i.1 = 0
  · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff, hi] at h⟩
  · exact ⟨⟨0, by omega⟩, fun h ↦ hi (congrArg Fin.val h).symm⟩

private lemma edist_completeMultipartiteGraphFin_le_two {m : ℕ} (hm : 2 ≤ m)
    {n : Fin m → ℕ} (hn : ∀ i, 1 ≤ n i) (u v : Σ i : Fin m, Fin (n i)) :
    (SimpleGraph.completeMultipartiteGraphFin n).edist u v ≤ 2 := by
  by_cases huv : u = v
  · subst huv; simp
  · by_cases hfst : u.1 = v.1
    · obtain ⟨j, hj⟩ := exists_ne_part hm u.1
      let w : Σ k : Fin m, Fin (n k) := ⟨j, ⟨0, hn j⟩⟩
      have huw : (SimpleGraph.completeMultipartiteGraphFin n).Adj u w :=
        SimpleGraph.completeMultipartiteGraphFin_adj.mpr hj.symm
      have hwv : (SimpleGraph.completeMultipartiteGraphFin n).Adj w v :=
        SimpleGraph.completeMultipartiteGraphFin_adj.mpr (hfst ▸ hj)
      calc
        (SimpleGraph.completeMultipartiteGraphFin n).edist u v
            ≤ (SimpleGraph.completeMultipartiteGraphFin n).edist u w +
              (SimpleGraph.completeMultipartiteGraphFin n).edist w v :=
            SimpleGraph.edist_triangle
        _ = 1 + 1 := by
            rw [SimpleGraph.edist_eq_one_iff_adj.mpr huw,
              SimpleGraph.edist_eq_one_iff_adj.mpr hwv]
        _ = 2 := by norm_num
    · exact (SimpleGraph.edist_eq_one_iff_adj.mpr
        (SimpleGraph.completeMultipartiteGraphFin_adj.mpr hfst)).le.trans (by norm_num)

private lemma dist_completeMultipartiteGraphFin_of_eq_fst {m : ℕ} (hm : 2 ≤ m)
    {n : Fin m → ℕ} (hn : ∀ i, 1 ≤ n i) {u v : Σ i : Fin m, Fin (n i)}
    (hne : u ≠ v) (hfst : u.1 = v.1) :
    (SimpleGraph.completeMultipartiteGraphFin n).dist u v = 2 ∧
      (SimpleGraph.completeMultipartiteGraphFin n).diam = 2 := by
  let G := SimpleGraph.completeMultipartiteGraphFin n
  obtain ⟨j, hj⟩ := exists_ne_part hm u.1
  let w : Σ k : Fin m, Fin (n k) := ⟨j, ⟨0, hn j⟩⟩
  have hnadj : ¬ G.Adj u v := by
    rw [SimpleGraph.completeMultipartiteGraphFin_adj]; exact not_not.mpr hfst
  have hcomm : w ∈ G.commonNeighbors u v := by
    rw [SimpleGraph.mem_commonNeighbors]
    exact ⟨SimpleGraph.completeMultipartiteGraphFin_adj.mpr hj.symm,
      SimpleGraph.completeMultipartiteGraphFin_adj.mpr (hfst ▸ hj).symm⟩
  have hedist : G.edist u v = 2 :=
    SimpleGraph.edist_eq_two_iff.mpr ⟨hne, hnadj, ⟨w, hcomm⟩⟩
  have hediam : G.ediam = 2 :=
    le_antisymm (SimpleGraph.ediam_le_iff.mpr (edist_completeMultipartiteGraphFin_le_two hm hn))
      (hedist ▸ SimpleGraph.edist_le_ediam)
  exact ⟨by rw [SimpleGraph.dist, hedist]; rfl, by rw [SimpleGraph.diam, hediam]; rfl⟩

/-- Entrywise characterization of `dadMatrix (SimpleGraph.completeMultipartiteGraphFin n) ℝ` for
`2 ≤ m` and `∀ i, 1 ≤ n i`, covering both diameter `2` and diameter `1` (when all `n i = 1`). -/
theorem dadMatrix_completeMultipartiteGraphFin_apply {m : ℕ} (hm : 2 ≤ m)
    {n : Fin m → ℕ} (hn : ∀ i, 1 ≤ n i) (u v : Σ i : Fin m, Fin (n i)) :
    dadMatrix (SimpleGraph.completeMultipartiteGraphFin n) ℝ u v =
      if u = v then ((∑ i : Fin m, n i : ℕ) : ℝ) - (n u.1 : ℝ)
      else if u.1 = v.1 then 2 else 1 := by
  by_cases huv : u = v
  · subst huv
    have hle : n u.1 ≤ ∑ i : Fin m, n i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u.1)
    rw [dadMatrix_apply_self, SimpleGraph.degree_completeMultipartiteGraphFin, Nat.cast_sub hle]
    simp
  · by_cases hfst : u.1 = v.1
    · obtain ⟨hdist, hdiam⟩ := dist_completeMultipartiteGraphFin_of_eq_fst hm hn huv hfst
      have hnadj : ¬ (SimpleGraph.completeMultipartiteGraphFin n).Adj u v := by
        rw [SimpleGraph.completeMultipartiteGraphFin_adj]; exact not_not.mpr hfst
      rw [dadMatrix_apply_of_dist_eq_diam ℝ huv hnadj (hdist.trans hdiam.symm), hdiam]
      simp [huv, hfst]
    · rw [dadMatrix_apply_of_adj ℝ (SimpleGraph.completeMultipartiteGraphFin_adj.mpr hfst)]
      simp [huv, hfst]

private noncomputable def completeMultipartiteQuotient {m : ℕ} (n : Fin m → ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if i = j then ((∑ k : Fin m, n k : ℕ) : ℝ) + (n i : ℝ) - 2 else (n j : ℝ)

@[simp]
private lemma completeMultipartiteQuotient_apply {m : ℕ} (n : Fin m → ℕ) (i j : Fin m) :
    completeMultipartiteQuotient n i j =
      if i = j then ((∑ k : Fin m, n k : ℕ) : ℝ) + (n i : ℝ) - 2 else (n j : ℝ) :=
  rfl

private lemma mulVec_dad_completeMultipartite_blockConst {m : ℕ} (hm : 2 ≤ m)
    {n : Fin m → ℕ} (hn : ∀ i, 1 ≤ n i) {x : (Σ i : Fin m, Fin (n i)) → ℝ}
    (hx : x ∈ Matrix.blockConstSubspace n) (i : Fin m) (a : Fin (n i)) :
    (dadMatrix (SimpleGraph.completeMultipartiteGraphFin n) ℝ *ᵥ x) ⟨i, a⟩ =
      (completeMultipartiteQuotient n *ᵥ fun j ↦ x ⟨j, ⟨0, hn j⟩⟩) i := by
  let M := dadMatrix (SimpleGraph.completeMultipartiteGraphFin n) ℝ
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    have hsplit := Finset.sum_erase_add (Finset.univ : Finset (Fin (n i)))
      (fun a' ↦ M ⟨i, a⟩ ⟨i, a'⟩ * x ⟨i, a'⟩) (Finset.mem_univ a)
    have hdiag : M ⟨i, a⟩ ⟨i, a⟩ * x ⟨i, a⟩ =
        (((∑ k : Fin m, n k : ℕ) : ℝ) - (n i : ℝ)) * x ⟨i, ⟨0, hn i⟩⟩ := by
      dsimp [M]; rw [dadMatrix_completeMultipartiteGraphFin_apply hm hn]
      simp [hx i a ⟨0, hn i⟩]
    have hcongr : ∑ a' ∈ Finset.univ.erase a, M ⟨i, a⟩ ⟨i, a'⟩ * x ⟨i, a'⟩ =
        ∑ _a' ∈ Finset.univ.erase a, 2 * x ⟨i, ⟨0, hn i⟩⟩ := by
      refine Finset.sum_congr rfl fun a' ha' ↦ ?_
      have haa' : a ≠ a' := Ne.symm (Finset.mem_erase.mp ha').1
      have hne : (⟨i, a⟩ : Σ k : Fin m, Fin (n k)) ≠ ⟨i, a'⟩ := fun h ↦
        haa' (eq_of_heq (Sigma.mk.inj h).2)
      dsimp [M]; rw [dadMatrix_completeMultipartiteGraphFin_apply hm hn]
      simp [hne, hx i a' ⟨0, hn i⟩]
    have hcast : ((n i - 1 : ℕ) : ℝ) = (n i : ℝ) - 1 := by
      rw [Nat.cast_sub (hn i), Nat.cast_one]
    rw [← hsplit, hdiag, hcongr, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hcast, completeMultipartiteQuotient_apply]
    simp only [↓reduceIte]; ring
  · have hcongr : ∑ a' : Fin (n j), M ⟨i, a⟩ ⟨j, a'⟩ * x ⟨j, a'⟩ =
        ∑ _a' : Fin (n j), x ⟨j, ⟨0, hn j⟩⟩ := by
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      have hne : (⟨i, a⟩ : Σ k : Fin m, Fin (n k)) ≠ ⟨j, a'⟩ := fun h ↦
        hij (congrArg Sigma.fst h)
      dsimp [M]; rw [dadMatrix_completeMultipartiteGraphFin_apply hm hn]
      simp [hne, hij, hx j a' ⟨0, hn j⟩]
    rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      completeMultipartiteQuotient_apply]
    simp only [hij, ↓reduceIte]

private lemma mulVec_dad_completeMultipartite_blockZeroSum {m : ℕ} (hm : 2 ≤ m)
    {n : Fin m → ℕ} (hn : ∀ i, 1 ≤ n i) {x : (Σ i : Fin m, Fin (n i)) → ℝ}
    (hx : x ∈ Matrix.blockZeroSumSubspace n) (i : Fin m) (a : Fin (n i)) :
    (dadMatrix (SimpleGraph.completeMultipartiteGraphFin n) ℝ *ᵥ x) ⟨i, a⟩ =
      (((∑ k : Fin m, n k : ℕ) : ℝ) - (n i : ℝ) - 2) * x ⟨i, a⟩ := by
  let M := dadMatrix (SimpleGraph.completeMultipartiteGraphFin n) ℝ
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  have hzero : ∀ j : Fin m, j ≠ i →
      ∑ a' : Fin (n j), M ⟨i, a⟩ ⟨j, a'⟩ * x ⟨j, a'⟩ = 0 := by
    intro j hj
    have hcongr : ∑ a' : Fin (n j), M ⟨i, a⟩ ⟨j, a'⟩ * x ⟨j, a'⟩ =
        ∑ a' : Fin (n j), x ⟨j, a'⟩ := by
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      have hne : (⟨i, a⟩ : Σ k : Fin m, Fin (n k)) ≠ ⟨j, a'⟩ := fun h ↦
        hj (congrArg Sigma.fst h).symm
      dsimp [M]; rw [dadMatrix_completeMultipartiteGraphFin_apply hm hn]
      simp [hne, hj.symm]
    rw [hcongr, hx j]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ hzero j hj) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  have hsplit := Finset.sum_erase_add (Finset.univ : Finset (Fin (n i)))
    (fun a' ↦ M ⟨i, a⟩ ⟨i, a'⟩ * x ⟨i, a'⟩) (Finset.mem_univ a)
  have hsplit_x := Finset.sum_erase_add
    (Finset.univ : Finset (Fin (n i))) (fun a' ↦ x ⟨i, a'⟩) (Finset.mem_univ a)
  have hxsum : ∑ a' ∈ Finset.univ.erase a, x ⟨i, a'⟩ = -x ⟨i, a⟩ := by linarith [hx i]
  have hcongr : ∑ a' ∈ Finset.univ.erase a, M ⟨i, a⟩ ⟨i, a'⟩ * x ⟨i, a'⟩ =
      ∑ a' ∈ Finset.univ.erase a, 2 * x ⟨i, a'⟩ := by
    refine Finset.sum_congr rfl fun a' ha' ↦ ?_
    have haa' : a ≠ a' := Ne.symm (Finset.mem_erase.mp ha').1
    have hne : (⟨i, a⟩ : Σ k : Fin m, Fin (n k)) ≠ ⟨i, a'⟩ := fun h ↦
      haa' (eq_of_heq (Sigma.mk.inj h).2)
    dsimp [M]; rw [dadMatrix_completeMultipartiteGraphFin_apply hm hn]
    simp [hne]
  have hdiag : M ⟨i, a⟩ ⟨i, a⟩ * x ⟨i, a⟩ =
      (((∑ k : Fin m, n k : ℕ) : ℝ) - (n i : ℝ)) * x ⟨i, a⟩ := by
    dsimp [M]; rw [dadMatrix_completeMultipartiteGraphFin_apply hm hn]; simp
  rw [← hsplit, hdiag, hcongr, ← Finset.mul_sum, hxsum]
  ring

private lemma charpoly_completeMultipartiteQuotient {m : ℕ} (hm : 2 ≤ m) (n : Fin m → ℕ) :
    (completeMultipartiteQuotient n).charpoly =
      (Polynomial.X - Polynomial.C (2 * ((∑ i : Fin m, n i : ℕ) : ℝ) - 2)) *
        (Polynomial.X - Polynomial.C (((∑ i : Fin m, n i : ℕ) : ℝ) - 2)) ^ (m - 1) := by
  let N : ℝ := ((∑ i : Fin m, n i : ℕ) : ℝ)
  let p : ℝ[X] := Polynomial.X - Polynomial.C (N - 2)
  have hcm : (completeMultipartiteQuotient n).charmatrix =
      Matrix.diagonal (fun _ : Fin m ↦ p) -
        Matrix.vecMulVec (fun _ : Fin m ↦ (1 : ℝ[X])) (fun j ↦ Polynomial.C (n j : ℝ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.charmatrix_apply_eq, completeMultipartiteQuotient_apply, ↓reduceIte,
        Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.vecMulVec_apply, one_mul, p, N]
      have hC : Polynomial.C (((∑ k : Fin m, n k : ℕ) : ℝ) + (n i : ℝ) - 2) =
          Polynomial.C (((∑ k : Fin m, n k : ℕ) : ℝ) - 2) + Polynomial.C (n i : ℝ) := by
        rw [← map_add]; congr 1; ring
      rw [hC]; ring_nf
    · simp only [Matrix.charmatrix_apply_ne _ _ _ hij, completeMultipartiteQuotient_apply,
        hij, ↓reduceIte, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij, Matrix.vecMulVec_apply,
        one_mul, zero_sub]
  have hpow : p ^ m = p * p ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have hsum : ∑ i : Fin m, Polynomial.C (n i : ℝ) * p ^ (m - 1) =
      Polynomial.C N * p ^ (m - 1) := by
    rw [← Finset.sum_mul, ← map_sum]; congr 2; simp [N]
  have hsub : p - Polynomial.C N = Polynomial.X - Polynomial.C (2 * N - 2) := by
    have hC : Polynomial.C (2 * N - 2) = Polynomial.C (N - 2) + Polynomial.C N := by
      rw [← map_add]; congr 1; ring
    simp only [p, hC]; ring
  rw [Matrix.charpoly, hcm, Matrix.det_diagonal_sub_vecMulVec]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_mul,
    Finset.card_erase_of_mem (Finset.mem_univ _)]
  rw [hsum, hpow]
  calc
    p * p ^ (m - 1) - Polynomial.C N * p ^ (m - 1)
        = (p - Polynomial.C N) * p ^ (m - 1) := by ring
    _ = (Polynomial.X - Polynomial.C (2 * N - 2)) * p ^ (m - 1) := by rw [hsub]

/-- Characteristic polynomial of the DAD matrix of the complete multipartite graph
$K_{n_1, \dots, n_m}$ for $m \ge 2$ and $n_i \ge 1$ with $N = \sum_{i=1}^m n_i$:
$\Phi_{DAD(K_{n_1,\dots,n_m})}(x) = (x - 2N + 2)(x - N + 2)^{m-1}
\prod_{i=1}^m (x - N + n_i + 2)^{n_i-1}$. -/
theorem charpoly_dadMatrix_completeMultipartiteGraphFin {m : ℕ} (hm : 2 ≤ m)
    {n : Fin m → ℕ} (hn : ∀ i, 1 ≤ n i) :
    (dadMatrix (SimpleGraph.completeMultipartiteGraphFin n) ℝ).charpoly =
      (Polynomial.X - Polynomial.C (2 * ((∑ i : Fin m, n i : ℕ) : ℝ) - 2)) *
        (Polynomial.X - Polynomial.C (((∑ i : Fin m, n i : ℕ) : ℝ) - 2)) ^ (m - 1) *
        ∏ i : Fin m,
          (Polynomial.X -
            Polynomial.C (((∑ j : Fin m, n j : ℕ) : ℝ) - (n i : ℝ) - 2)) ^ (n i - 1) := by
  let M := dadMatrix (SimpleGraph.completeMultipartiteGraphFin n) ℝ
  let Q := completeMultipartiteQuotient n
  let N : ℝ := ((∑ i : Fin m, n i : ℕ) : ℝ)
  have hConstInv :
      ∀ x ∈ Matrix.blockConstSubspace n, M.mulVecLin x ∈ Matrix.blockConstSubspace n := by
    intro x hx i a a'
    simp only [M, Matrix.mulVecLin_apply, mulVec_dad_completeMultipartite_blockConst hm hn hx]
  have hZeroInv :
      ∀ x ∈ Matrix.blockZeroSumSubspace n, M.mulVecLin x ∈ Matrix.blockZeroSumSubspace n := by
    intro x hx i
    have hcongr : ∑ a : Fin (n i), (M *ᵥ x) ⟨i, a⟩ =
        ∑ a : Fin (n i), (N - (n i : ℝ) - 2) * x ⟨i, a⟩ :=
      Finset.sum_congr rfl fun a _ ↦ mulVec_dad_completeMultipartite_blockZeroSum hm hn hx i a
    simp only [Matrix.mulVecLin_apply, hcongr, ← Finset.mul_sum, hx i, mul_zero]
  have hfactor : M.charpoly =
      (M.mulVecLin.restrict hConstInv).charpoly * (M.mulVecLin.restrict hZeroInv).charpoly := by
    rw [← Matrix.charpoly_mulVecLin M]
    exact LinearMap.charpoly_eq_mul_of_isCompl_invariant M.mulVecLin
      (Matrix.isCompl_blockConstSubspace_blockZeroSumSubspace n hn) hConstInv hZeroInv
  have hConstCharpoly : (M.mulVecLin.restrict hConstInv).charpoly = Q.charpoly := by
    have hconj :
        (Matrix.blockConstEquiv n hn).conj Q.mulVecLin = M.mulVecLin.restrict hConstInv := by
      apply LinearMap.ext; intro x; apply Subtype.ext; funext ⟨i, a⟩
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Matrix.blockConstEquiv_apply, Matrix.mulVecLin_apply, LinearMap.restrict_apply]
      exact (mulVec_dad_completeMultipartite_blockConst hm hn x.2 i a).symm
    rw [← hconj, LinearMap.charpoly_eq_of_conj, Matrix.charpoly_mulVecLin]
  let D : Matrix (Σ i : Fin m, Fin (n i - 1)) (Σ i : Fin m, Fin (n i - 1)) ℝ :=
    Matrix.diagonal fun u ↦ N - (n u.1 : ℝ) - 2
  have hZeroCharpoly : (M.mulVecLin.restrict hZeroInv).charpoly =
      ∏ i : Fin m, (Polynomial.X - Polynomial.C (N - (n i : ℝ) - 2)) ^ (n i - 1) := by
    have hconj :
        (Matrix.blockZeroSumEquiv n hn).conj D.mulVecLin = M.mulVecLin.restrict hZeroInv := by
      apply LinearMap.ext; intro x; apply Subtype.ext; funext ⟨i, a⟩
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearMap.restrict_apply, Matrix.mulVecLin_apply]
      rw [mulVec_dad_completeMultipartite_blockZeroSum hm hn x.2 i a]
      by_cases ha : a.1 = 0
      · rw [show a = ⟨0, hn i⟩ from Fin.ext ha, Matrix.blockZeroSumEquiv_apply_zero]
        have hx0 := x.2 i
        rw [sum_fin_eq_zero_add_succ (hn i)] at hx0
        have hdiag :
            ∑ k : Fin (n i - 1), (D *ᵥ (Matrix.blockZeroSumEquiv n hn).symm x) ⟨i, k⟩ =
              (N - (n i : ℝ) - 2) * ∑ k : Fin (n i - 1),
                (x : (Σ j : Fin m, Fin (n j)) → ℝ)
                  ⟨i, ⟨k.1 + 1, by have := k.2; have := hn i; omega⟩⟩ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [D, Matrix.mulVec_diagonal]
        have hneg : -(∑ k : Fin (n i - 1), (x : (Σ j : Fin m, Fin (n j)) → ℝ)
            ⟨i, ⟨k.1 + 1, by have := k.2; have := hn i; omega⟩⟩) =
            (x : (Σ j : Fin m, Fin (n j)) → ℝ) ⟨i, ⟨0, hn i⟩⟩ := by linarith
        rw [hdiag, ← mul_neg, hneg]
      · rw [Matrix.blockZeroSumEquiv_apply_of_ne_zero n hn _ i ha]
        simp only [D, Matrix.mulVec_diagonal, Matrix.blockZeroSumEquiv_symm_apply]
        have ha1 : (⟨a.1 - 1 + 1, by have := a.2; omega⟩ : Fin (n i)) = a :=
          Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero ha))
        rw [ha1]
    rw [← hconj, LinearMap.charpoly_eq_of_conj, Matrix.charpoly_mulVecLin,
      Matrix.charpoly_diagonal, Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hfactor, hConstCharpoly, hZeroCharpoly, charpoly_completeMultipartiteQuotient hm n]

/-- Eigenvalue multiset of the DAD matrix of the complete multipartite graph
$K_{n_1, \dots, n_m}$ for $m \ge 2$ and $n_i \ge 1$ with $N = \sum_{i=1}^m n_i$:
$\{2N - 2\} + (N - 2)^{(m-1)} + \sum_{i=1}^m (N - n_i - 2)^{(n_i-1)}$. -/
theorem roots_charpoly_dadMatrix_completeMultipartiteGraphFin {m : ℕ} (hm : 2 ≤ m)
    {n : Fin m → ℕ} (hn : ∀ i, 1 ≤ n i) :
    (dadMatrix (SimpleGraph.completeMultipartiteGraphFin n) ℝ).charpoly.roots =
      {2 * ((∑ i : Fin m, n i : ℕ) : ℝ) - 2} +
        Multiset.replicate (m - 1) (((∑ i : Fin m, n i : ℕ) : ℝ) - 2) +
        ∑ i : Fin m,
          Multiset.replicate (n i - 1)
            (((∑ j : Fin m, n j : ℕ) : ℝ) - (n i : ℝ) - 2) := by
  let N : ℝ := ((∑ i : Fin m, n i : ℕ) : ℝ)
  have h1 : (Polynomial.X - Polynomial.C (2 * N - 2) : ℝ[X]) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero _
  have h2 : ((Polynomial.X - Polynomial.C (N - 2) : ℝ[X]) ^ (m - 1)) ≠ 0 :=
    ((Polynomial.monic_X_sub_C _).pow (m - 1)).ne_zero
  have h3 :
      (∏ i : Fin m, (Polynomial.X - Polynomial.C (N - (n i : ℝ) - 2)) ^ (n i - 1)) ≠ 0 :=
    (Polynomial.monic_prod_of_monic Finset.univ _
      fun i _ ↦ (Polynomial.monic_X_sub_C _).pow (n i - 1)).ne_zero
  rw [charpoly_dadMatrix_completeMultipartiteGraphFin hm hn,
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
    Polynomial.roots_mul (mul_ne_zero h1 h2),
    Polynomial.roots_X_sub_C, roots_X_sub_C_pow, roots_prod_X_sub_C_pow]

private noncomputable def completeMultipartiteIsoFin {ι : Type*} [Fintype ι]
    (V : ι → Type*) [∀ i, Fintype (V i)] :
    SimpleGraph.completeMultipartiteGraph V ≃g
      SimpleGraph.completeMultipartiteGraphFin
        (fun k : Fin (Fintype.card ι) ↦ Fintype.card (V ((Fintype.equivFin ι).symm k))) where
  toEquiv :=
    (Equiv.sigmaCongrRight fun i ↦ Fintype.equivFin (V i)).trans
      (Equiv.sigmaCongrLeft (Fintype.equivFin ι).symm).symm
  map_rel_iff' := by
    rintro ⟨i, u⟩ ⟨j, v⟩
    simp [Equiv.sigmaCongrLeft]

/-- Characteristic polynomial of the DAD matrix of `SimpleGraph.completeMultipartiteGraph V` for
`2 ≤ Fintype.card ι` and nonempty finite parts `V i`, with $N = \sum_{i \in \iota} |V_i|$:
$\Phi_{DAD(K_V)}(x) = (x - 2N + 2)(x - N + 2)^{|\iota|-1}
\prod_{i \in \iota} (x - N + |V_i| + 2)^{|V_i|-1}$. -/
theorem charpoly_dadMatrix_completeMultipartiteGraph {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]
    (hι : 2 ≤ Fintype.card ι) :
    (dadMatrix (SimpleGraph.completeMultipartiteGraph V) ℝ).charpoly =
      (Polynomial.X - Polynomial.C (2 * ((∑ i : ι, Fintype.card (V i) : ℕ) : ℝ) - 2)) *
        (Polynomial.X -
          Polynomial.C (((∑ i : ι, Fintype.card (V i) : ℕ) : ℝ) - 2)) ^ (Fintype.card ι - 1) *
        ∏ i : ι,
          (Polynomial.X -
            Polynomial.C
              (((∑ j : ι, Fintype.card (V j) : ℕ) : ℝ) -
                (Fintype.card (V i) : ℝ) - 2)) ^ (Fintype.card (V i) - 1) := by
  let n : Fin (Fintype.card ι) → ℕ := fun k ↦ Fintype.card (V ((Fintype.equivFin ι).symm k))
  have hn : ∀ k, 1 ≤ n k := fun _ ↦ Fintype.card_pos
  have hsum : ∑ k : Fin (Fintype.card ι), n k = ∑ i : ι, Fintype.card (V i) :=
    Fintype.sum_equiv (Fintype.equivFin ι).symm n (fun i ↦ Fintype.card (V i)) fun _ ↦ rfl
  rw [charpoly_dadMatrix_eq_of_iso (completeMultipartiteIsoFin V) ℝ,
    charpoly_dadMatrix_completeMultipartiteGraphFin hι hn, hsum]
  congr 1
  exact Fintype.prod_equiv (Fintype.equivFin ι).symm _ _ fun _ ↦ rfl

/-- Eigenvalue multiset of the DAD matrix of `SimpleGraph.completeMultipartiteGraph V` for
`2 ≤ Fintype.card ι` and nonempty finite parts `V i`, with $N = \sum_{i \in \iota} |V_i|$:
$\{2N - 2\} + (N - 2)^{(|\iota|-1)} + \sum_{i \in \iota} (N - |V_i| - 2)^{(|V_i|-1)}$. -/
theorem roots_charpoly_dadMatrix_completeMultipartiteGraph {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]
    (hι : 2 ≤ Fintype.card ι) :
    (dadMatrix (SimpleGraph.completeMultipartiteGraph V) ℝ).charpoly.roots =
      {2 * ((∑ i : ι, Fintype.card (V i) : ℕ) : ℝ) - 2} +
        Multiset.replicate (Fintype.card ι - 1)
          (((∑ i : ι, Fintype.card (V i) : ℕ) : ℝ) - 2) +
        ∑ i : ι,
          Multiset.replicate (Fintype.card (V i) - 1)
            (((∑ j : ι, Fintype.card (V j) : ℕ) : ℝ) - (Fintype.card (V i) : ℝ) - 2) := by
  let n : Fin (Fintype.card ι) → ℕ := fun k ↦ Fintype.card (V ((Fintype.equivFin ι).symm k))
  have hn : ∀ k, 1 ≤ n k := fun _ ↦ Fintype.card_pos
  have hsum : ∑ k : Fin (Fintype.card ι), n k = ∑ i : ι, Fintype.card (V i) :=
    Fintype.sum_equiv (Fintype.equivFin ι).symm n (fun i ↦ Fintype.card (V i)) fun _ ↦ rfl
  rw [congrArg Polynomial.roots (charpoly_dadMatrix_eq_of_iso (completeMultipartiteIsoFin V) ℝ),
    roots_charpoly_dadMatrix_completeMultipartiteGraphFin hι hn, hsum]
  congr 1
  exact Fintype.sum_equiv (Fintype.equivFin ι).symm _ _ fun _ ↦ rfl

end CompleteMultipartite

/-! ### 4. Corollary 2.5: Complete Bipartite Graphs $K_{m, n}$ -/

section CompleteBipartite

private def completeBipartiteIsoMultipartite (m n : ℕ) :
    completeBipartiteGraph (Fin m) (Fin n) ≃g
      SimpleGraph.completeMultipartiteGraphFin ![m, n] where
  toFun := Sum.elim (fun a ↦ ⟨0, a⟩) (fun b ↦ ⟨1, b⟩)
  invFun := fun ⟨i, a⟩ ↦
    match i with
    | ⟨0, _⟩ => Sum.inl a
    | ⟨1, _⟩ => Sum.inr a
  left_inv x := by cases x <;> rfl
  right_inv := fun ⟨i, a⟩ ↦ by fin_cases i <;> rfl
  map_rel_iff' := by intro x y; cases x <;> cases y <;> simp

/-- Characteristic polynomial of the DAD matrix of the complete bipartite graph $K_{m, n}$ for
$m, n \ge 2$:
$\Phi_{DAD(K_{m,n})}(x) = (x - 2m - 2n + 2)(x - m - n + 2)(x - n + 2)^{m-1}(x - m + 2)^{n-1}$. -/
theorem charpoly_dadMatrix_completeBipartiteGraph (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (dadMatrix (completeBipartiteGraph (Fin m) (Fin n)) ℝ).charpoly =
      (Polynomial.X - Polynomial.C (2 * (m : ℝ) + 2 * (n : ℝ) - 2)) *
        (Polynomial.X - Polynomial.C ((m : ℝ) + (n : ℝ) - 2)) *
        (Polynomial.X - Polynomial.C ((n : ℝ) - 2)) ^ (m - 1) *
        (Polynomial.X - Polynomial.C ((m : ℝ) - 2)) ^ (n - 1) := by
  have hp : ∀ i : Fin 2, 1 ≤ ![m, n] i := fun i ↦ by fin_cases i <;> simp <;> omega
  rw [charpoly_dadMatrix_eq_of_iso (completeBipartiteIsoMultipartite m n) ℝ,
    charpoly_dadMatrix_completeMultipartiteGraphFin (by omega : 2 ≤ 2) hp,
    Fin.sum_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_add]
  have h1 : 2 * ((m : ℝ) + (n : ℝ)) - 2 = 2 * (m : ℝ) + 2 * (n : ℝ) - 2 := by ring
  have h2 : (m : ℝ) + (n : ℝ) - (m : ℝ) - 2 = (n : ℝ) - 2 := by ring
  have h3 : (m : ℝ) + (n : ℝ) - (n : ℝ) - 2 = (m : ℝ) - 2 := by ring
  rw [h1, h2, h3]
  ring

/-- Eigenvalue multiset of the DAD matrix of the complete bipartite graph $K_{m, n}$ for
$m, n \ge 2$:
$\{2m + 2n - 2,\, m + n - 2,\, (n - 2)^{(m-1)},\, (m - 2)^{(n-1)}\}$. -/
theorem roots_charpoly_dadMatrix_completeBipartiteGraph (m n : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin m) (Fin n)).Adj] (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (dadMatrix (completeBipartiteGraph (Fin m) (Fin n)) ℝ).charpoly.roots =
      {2 * (m : ℝ) + 2 * (n : ℝ) - 2, (m : ℝ) + (n : ℝ) - 2} +
        Multiset.replicate (m - 1) ((n : ℝ) - 2) +
        Multiset.replicate (n - 1) ((m : ℝ) - 2) := by
  have h1 : (Polynomial.X - Polynomial.C (2 * (m : ℝ) + 2 * (n : ℝ) - 2) : ℝ[X]) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero _
  have h2 : (Polynomial.X - Polynomial.C ((m : ℝ) + (n : ℝ) - 2) : ℝ[X]) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero _
  have h3 : ((Polynomial.X - Polynomial.C ((n : ℝ) - 2) : ℝ[X]) ^ (m - 1)) ≠ 0 :=
    ((Polynomial.monic_X_sub_C _).pow (m - 1)).ne_zero
  have h4 : ((Polynomial.X - Polynomial.C ((m : ℝ) - 2) : ℝ[X]) ^ (n - 1)) ≠ 0 :=
    ((Polynomial.monic_X_sub_C _).pow (n - 1)).ne_zero
  rw [charpoly_dadMatrix_completeBipartiteGraph m n hm hn,
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4),
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
    Polynomial.roots_mul (mul_ne_zero h1 h2),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, roots_X_sub_C_pow, roots_X_sub_C_pow]
  rfl

end CompleteBipartite

/-! ### 5. Corollary 2.6: Star Graphs $S_n = K_{1, n-1}$ -/

section StarGraph

private def starGraphIsoCenterZero {n : ℕ} (hn : 1 ≤ n) (c : Fin n) :
    SimpleGraph.starGraph c ≃g SimpleGraph.starGraph (⟨0, hn⟩ : Fin n) where
  toEquiv := Equiv.swap c ⟨0, hn⟩
  map_rel_iff' := by
    intro u v
    simp only [SimpleGraph.starGraph_adj, (Equiv.swap c ⟨0, hn⟩).injective.ne_iff,
      Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]

private def starGraphZeroIsoMultipartite {n : ℕ} (hn : 1 ≤ n) :
    SimpleGraph.starGraph (⟨0, hn⟩ : Fin n) ≃g
      SimpleGraph.completeMultipartiteGraphFin ![1, n - 1] where
  toFun := fun ⟨u, hu⟩ ↦
    match u with
    | 0 => ⟨0, ⟨0, by simp⟩⟩
    | k + 1 => ⟨1, ⟨k, by simp; omega⟩⟩
  invFun := fun ⟨i, a⟩ ↦
    ⟨if i = 0 then 0 else a.1 + 1, by
      fin_cases i
      · simp; omega
      · have ha := a.2; simp at ha; simp; omega⟩
  left_inv := fun ⟨u, hu⟩ ↦ by
    cases u with
    | zero => rfl
    | succ k => simp
  right_inv := fun ⟨i, a⟩ ↦ by
    fin_cases i
    · have ha : a = ⟨0, by simp⟩ := Fin.ext (by have := a.2; simp at this; omega)
      subst ha; rfl
    · exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp)))
  map_rel_iff' := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    simp only [SimpleGraph.completeMultipartiteGraphFin_adj, SimpleGraph.starGraph_adj,
      Fin.ext_iff]
    cases u <;> cases v <;> simp

private lemma charpoly_dadMatrix_starGraph_unified {n : ℕ} (hn : 2 ≤ n) (c : Fin n) :
    (dadMatrix (SimpleGraph.starGraph c) ℝ).charpoly =
      (Polynomial.X + 1) ^ (n - 2) *
        (Polynomial.X - Polynomial.C (2 * (n : ℝ) - 2)) *
        (Polynomial.X - Polynomial.C ((n : ℝ) - 2)) := by
  have hn1 : 1 ≤ n := by omega
  have hp : ∀ i : Fin 2, 1 ≤ ![1, n - 1] i := fun i ↦ by fin_cases i <;> simp; omega
  have e := (starGraphIsoCenterZero hn1 c).trans (starGraphZeroIsoMultipartite hn1)
  rw [charpoly_dadMatrix_eq_of_iso e ℝ,
    charpoly_dadMatrix_completeMultipartiteGraphFin (by omega : 2 ≤ 2) hp,
    Fin.sum_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, Nat.sub_self, pow_zero,
    one_mul]
  have hsum : 1 + (n - 1) = n := Nat.add_sub_cancel' hn1
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
  have hneg : Polynomial.X - Polynomial.C ((n : ℝ) - ((n : ℝ) - 1) - 2) = Polynomial.X + 1 := by
    have h1 : (n : ℝ) - ((n : ℝ) - 1) - 2 = -1 := by ring
    rw [h1, map_neg, map_one, sub_neg_eq_add]
  rw [hsum, hcast, hneg, show n - 1 - 1 = n - 2 by omega]
  ring

/-- Characteristic polynomial of the DAD matrix of the two-vertex star graph $S_2$:
$\Phi_{DAD(S_2)}(x) = x(x - 2)$. -/
theorem charpoly_dadMatrix_starGraph_two (c : Fin 2) :
    (dadMatrix (SimpleGraph.starGraph c) ℝ).charpoly = Polynomial.X * (Polynomial.X - 2) := by
  rw [charpoly_dadMatrix_starGraph_unified (by omega : 2 ≤ 2) c]
  norm_num
  simp only [map_ofNat]
  ring

/-- Characteristic polynomial of the DAD matrix of the star graph $S_n$ for $n \ge 3$:
$\Phi_{DAD(S_n)}(x) = (x + 1)^{n - 2}(x - (2n - 2))(x - (n - 2))$. -/
theorem charpoly_dadMatrix_starGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) (c : Fin n) :
    (dadMatrix (SimpleGraph.starGraph c) ℝ).charpoly =
      (Polynomial.X + 1) ^ (n - 2) *
        (Polynomial.X - Polynomial.C (2 * (n : ℝ) - 2)) *
        (Polynomial.X - Polynomial.C ((n : ℝ) - 2)) :=
  charpoly_dadMatrix_starGraph_unified (by omega) c

/-- Piecewise characteristic polynomial of the DAD matrix of the star graph $S_n$ for
$n \ge 2$. -/
theorem charpoly_dadMatrix_starGraph {n : ℕ} (hn : 2 ≤ n) (c : Fin n) :
    (dadMatrix (SimpleGraph.starGraph c) ℝ).charpoly =
      if n = 2 then Polynomial.X * (Polynomial.X - 2)
      else (Polynomial.X + 1) ^ (n - 2) *
        (Polynomial.X - Polynomial.C (2 * (n : ℝ) - 2)) *
        (Polynomial.X - Polynomial.C ((n : ℝ) - 2)) := by
  split_ifs with h
  · subst h; exact charpoly_dadMatrix_starGraph_two c
  · exact charpoly_dadMatrix_starGraph_of_three_le (by omega) c

/-- Eigenvalue multiset of the DAD matrix of the two-vertex star graph $S_2$: $\{2, 0\}$. -/
theorem roots_charpoly_dadMatrix_starGraph_two (c : Fin 2) :
    (dadMatrix (SimpleGraph.starGraph c) ℝ).charpoly.roots = {2, 0} := by
  have hX : (Polynomial.X : ℝ[X]) ≠ 0 := Polynomial.X_ne_zero
  have hX2 : (Polynomial.X - 2 : ℝ[X]) ≠ 0 := by
    simpa only [map_ofNat] using Polynomial.X_sub_C_ne_zero (2 : ℝ)
  have h2 : (Polynomial.X - 2 : ℝ[X]).roots = {2} := by
    simpa only [map_ofNat] using Polynomial.roots_X_sub_C (2 : ℝ)
  rw [charpoly_dadMatrix_starGraph_two c, Polynomial.roots_mul (mul_ne_zero hX hX2),
    Polynomial.roots_X, h2, add_comm]
  rfl

/-- Eigenvalue multiset of the DAD matrix of the star graph $S_n$ for $n \ge 3$:
$\{2n - 2,\, n - 2\} + (-1)^{(n - 2)}$. -/
theorem roots_charpoly_dadMatrix_starGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) (c : Fin n) :
    (dadMatrix (SimpleGraph.starGraph c) ℝ).charpoly.roots =
      {2 * (n : ℝ) - 2, (n : ℝ) - 2} + Multiset.replicate (n - 2) (-1) := by
  have h1 : ((Polynomial.X + 1 : ℝ[X]) ^ (n - 2)) ≠ 0 :=
    ((Polynomial.monic_X_add_C (1 : ℝ)).pow (n - 2)).ne_zero
  have h2 : (Polynomial.X - Polynomial.C (2 * (n : ℝ) - 2) : ℝ[X]) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero _
  have h3 : (Polynomial.X - Polynomial.C ((n : ℝ) - 2) : ℝ[X]) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero _
  have hadd : (Polynomial.X + 1 : ℝ[X]) ^ (n - 2) =
      (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ (n - 2) := by
    congr 1; simp only [map_neg, map_one, sub_neg_eq_add]
  rw [charpoly_dadMatrix_starGraph_of_three_le hn c,
    Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
    Polynomial.roots_mul (mul_ne_zero h1 h2), hadd, roots_X_sub_C_pow,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Multiset.insert_eq_cons,
    ← Multiset.singleton_add, add_assoc, add_comm (Multiset.replicate (n - 2) (-1))]

/-- Piecewise eigenvalue multiset of the DAD matrix of the star graph $S_n$ for $n \ge 2$. -/
theorem roots_charpoly_dadMatrix_starGraph {n : ℕ} (hn : 2 ≤ n) (c : Fin n) :
    (dadMatrix (SimpleGraph.starGraph c) ℝ).charpoly.roots =
      if n = 2 then {2, 0}
      else {2 * (n : ℝ) - 2, (n : ℝ) - 2} + Multiset.replicate (n - 2) (-1) := by
  split_ifs with h
  · subst h; exact roots_charpoly_dadMatrix_starGraph_two c
  · exact roots_charpoly_dadMatrix_starGraph_of_three_le (by omega) c

/-- Ordered real DAD eigenvalues of the star graph $S_n$ for $n \ge 2$. -/
theorem dadEigenvalues_starGraph {n : ℕ} (hn : 2 ≤ n) (c : Fin n) :
    dadEigenvalues (SimpleGraph.starGraph c) =
      fun i : Fin (Fintype.card (Fin n)) ↦
        if i.1 = 0 then 2 * (n : ℝ) - 2 else if i.1 = 1 then (n : ℝ) - 2 else -1 := by
  let f : Fin (Fintype.card (Fin n)) → ℝ :=
    fun i ↦ if i.1 = 0 then 2 * (n : ℝ) - 2 else if i.1 = 1 then (n : ℝ) - 2 else -1
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hf : Antitone f := by
    intro i j hij
    have hval : i.1 ≤ j.1 := Fin.le_iff_val_le_val.mp hij
    dsimp [f]
    split_ifs with hj0 hi0 hi1 hi0 hi1
    · exact le_rfl
    · exfalso; omega
    · exfalso; omega
    · linarith
    · exact le_rfl
    · exfalso; omega
    · linarith
    · linarith
    · exact le_rfl
  have hroots :
      (dadMatrix (SimpleGraph.starGraph c) ℝ).charpoly.roots =
        Multiset.map f Finset.univ.val := by
    have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
    let z0 : Fin (Fintype.card (Fin n)) := ⟨0, by omega⟩
    let z1 : Fin (Fintype.card (Fin n)) := ⟨1, by omega⟩
    have h01 : z0 ≠ z1 := by simp [z0, z1, Fin.ext_iff]
    have hz1_mem : z1 ∈ ((Finset.univ : Finset (Fin (Fintype.card (Fin n)))).erase z0) :=
      Finset.mem_erase.mpr ⟨h01.symm, Finset.mem_univ z1⟩
    have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin n)))) =
        insert z0 (insert z1 ((Finset.univ.erase z0).erase z1)) := by
      rw [Finset.insert_erase hz1_mem, Finset.insert_erase (Finset.mem_univ z0)]
    have hconst : Multiset.map f ((Finset.univ.erase z0).erase z1).val =
        Multiset.map (fun _ ↦ (-1 : ℝ)) ((Finset.univ.erase z0).erase z1).val := by
      refine Multiset.map_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_val, Finset.mem_erase, Finset.mem_erase] at hi
      have hne0 : i.1 ≠ 0 := fun h ↦ hi.2.1 (Fin.ext h)
      have hne1 : i.1 ≠ 1 := fun h ↦ hi.1 (Fin.ext h)
      simp [f, hne0, hne1]
    have hmap : Multiset.map f Finset.univ.val =
        {2 * (n : ℝ) - 2, (n : ℝ) - 2} + Multiset.replicate (n - 2) (-1) := by
      rw [huniv, Finset.insert_val_of_notMem (by simp [h01]),
        Finset.insert_val_of_notMem (Finset.notMem_erase z1 _),
        Multiset.map_cons, Multiset.map_cons, show f z0 = 2 * (n : ℝ) - 2 by simp [f, z0],
        show f z1 = (n : ℝ) - 2 by simp [f, z1], hconst, Multiset.map_const', Finset.card_val,
        Finset.card_erase_of_mem hz1_mem, Finset.card_erase_of_mem (Finset.mem_univ z0),
        Finset.card_univ, Fintype.card_fin, hcard, show n - 1 - 1 = n - 2 by omega,
        ← Multiset.singleton_add ((n : ℝ) - 2), ← Multiset.singleton_add (2 * (n : ℝ) - 2),
        Multiset.insert_eq_cons, ← Multiset.singleton_add (2 * (n : ℝ) - 2), add_assoc]
    rw [hmap, roots_charpoly_dadMatrix_starGraph hn c]
    split_ifs with h
    · subst h; simp only [Nat.sub_self, Multiset.replicate_zero, add_zero]; norm_num
    · rfl
  exact dadEigenvalues_eq_of_roots_eq (SimpleGraph.starGraph c) f hf hroots

/-- DAD energy of the star graph $S_n$ for $n \ge 2$: $E_{DAD}(S_n) = 4n - 6$. -/
theorem dadEnergy_starGraph {n : ℕ} (hn : 2 ≤ n) (c : Fin n) :
    dadEnergy (SimpleGraph.starGraph c) = 4 * (n : ℝ) - 6 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [dadEnergy_eq_sum_abs_roots, roots_charpoly_dadMatrix_starGraph hn c]
  split_ifs with h
  · subst h; norm_num
  · have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub hn, Nat.cast_ofNat]
    have hp : ({2 * (n : ℝ) - 2, (n : ℝ) - 2} : Multiset ℝ) =
        {2 * (n : ℝ) - 2} + {(n : ℝ) - 2} := by
      rw [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    rw [hp, Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add,
      Multiset.map_singleton, Multiset.map_singleton, Multiset.sum_singleton,
      Multiset.sum_singleton, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul,
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
      show |(-1 : ℝ)| = 1 by norm_num, hcast]
    ring

end StarGraph

/-! ### 6. Non-Vacuity Witnesses -/

/-- Non-vacuity witness on concrete complete, complete multipartite, and star graphs
($K_3$, $K_{1,2,3}$, and $S_4$). -/
theorem completeMultipartite_dad_witnesses :
    dadEnergy (⊤ : SimpleGraph (Fin 3)) = 6 ∧
      (dadMatrix (SimpleGraph.completeMultipartiteGraphFin ![1, 2, 3]) ℝ).charpoly.roots =
        {10, 4, 4, 2, 1, 1} ∧
      dadEnergy (SimpleGraph.starGraph (0 : Fin 4)) = 10 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [dadEnergy_completeGraph (n := 3) (by decide)]
    norm_num
  · have hp : ∀ i : Fin 3, 1 ≤ ![1, 2, 3] i := fun i ↦ by fin_cases i <;> decide
    have hr := roots_charpoly_dadMatrix_completeMultipartiteGraphFin (by decide : 2 ≤ 3) hp
    have hN : ∑ i : Fin 3, ![1, 2, 3] i = 6 := by decide
    have h0 : ![1, 2, 3] 0 = 1 := rfl
    have h1 : ![1, 2, 3] 1 = 2 := rfl
    have h2 : ![1, 2, 3] 2 = 3 := rfl
    rw [hN, Fin.sum_univ_three, h0, h1, h2] at hr
    norm_num [Multiset.replicate_succ] at hr
    rw [hr]
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    ac_rfl
  · rw [dadEnergy_starGraph (n := 4) (by decide) (0 : Fin 4)]
    norm_num

end Papers.arxiv_2610_13114
