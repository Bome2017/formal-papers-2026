/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando De Terán, Froilán M. Dopico,
   "Generic real Jordan canonical forms", arXiv:2601.15033, https://arxiv.org/abs/2601.15033.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_15033.Bundles

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Topology.Algebra.UnitaryGroup
import TauCeti.Topology.Instances.Matrix

/-!
# Real Eigenvalue Counts on Closures of Generic Bundles (Lemma 3.1)

Formalizes Lemma `\ref{nrealevals.lemma}` of De Terán and Dopico, *Generic real Jordan canonical
forms* (`arXiv:2601.15033`):

If $M \in \overline{\mathcal{B}_{\mathbb{R}}}\!\left(\bigoplus_{i=1}^t C(a_i, b_i) \oplus
\bigoplus_{i=1}^{n-2t} [c_i]\right)$ for $0 \le t \le \lfloor n / 2 \rfloor$ with
$a_i, b_i, c_i \in \mathbb{R}$ and $b_i > 0$ (without requiring distinct eigenvalues), then:
- **(a)** `card_roots_charpoly_ge_of_mem_closure_generic`: $M$ has at least $n - 2t$ real
  eigenvalues, counted with algebraic multiplicity (`n - 2 * t ≤ M.charpoly.roots.card`).
- **(b)** `exists_rootMultiplicity_ge_two_of_lt_mem_closure_generic` and
  `not_nodup_roots_charpoly_map_complex_of_lt_mem_closure_generic`: if $M$ has strictly more than
  $n - 2t$ real eigenvalues, then at least one real eigenvalue of $M$ has multiplicity at least
  $2$ (and in particular the complexified spectrum is not simple).
- Combined statement: `lemma_nrealevals`.

The proof follows Section 3 of the paper via sequential limits on `Matrix (Fin n) (Fin n) ℝ`, the
real Schur block-triangular reduction (`Matrix.exists_mem_orthogonalGroup_realSchur`), compactness
of the real orthogonal group (`TauCeti.Matrix.isCompact_unitaryGroup`), and non-positivity of the
limit $2 \times 2$ block discriminants.

## Main declarations

* `Papers.arxiv_2601_15033.card_roots_charpoly_ge_of_mem_closure_generic`
* `Papers.arxiv_2601_15033.exists_rootMultiplicity_ge_two_of_lt_mem_closure_generic`
* `Papers.arxiv_2601_15033.not_nodup_roots_charpoly_map_complex_of_lt_mem_closure_generic`
* `Papers.arxiv_2601_15033.lemma_nrealevals`
-/

public section

noncomputable section

open Filter Finset Polynomial Topology

namespace Papers.arxiv_2601_15033

private lemma roots_charpoly_genericRJCFMatrix_map_complex_eq_lists {n t : ℕ} (ht : 2 * t ≤ n)
    (a b : Fin t → ℝ) (c : Fin (n - 2 * t) → ℝ) :
    ((genericRJCFMatrix ht a b c).map (algebraMap ℝ ℂ)).charpoly.roots =
      ((List.ofFn fun i : Fin t ↦ (a i, b i)).flatMap
        (fun p ↦ [(p.1 : ℂ) + (p.2 : ℂ) * Complex.I,
          (p.1 : ℂ) - (p.2 : ℂ) * Complex.I]) : Multiset ℂ) +
      (((List.ofFn c).map (algebraMap ℝ ℂ)) : Multiset ℂ) := by
  have hmonic : ((genericRJCFMatrix ht a b c).map (algebraMap ℝ ℂ)).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  rw [charpoly_genericRJCFMatrix_map_complex ht a b c] at hmonic ⊢
  have hne := mul_ne_zero_iff.mp hmonic
  have hsplit : ∀ i : Fin t,
      ((X - C ((a i : ℂ) + (b i : ℂ) * Complex.I)) *
        (X - C ((a i : ℂ) - (b i : ℂ) * Complex.I))).roots =
      ({(a i : ℂ) + (b i : ℂ) * Complex.I} : Multiset ℂ) +
        {(a i : ℂ) - (b i : ℂ) * Complex.I} := fun i ↦ by
    have hp := mul_ne_zero (Polynomial.X_sub_C_ne_zero ((a i : ℂ) + (b i : ℂ) * Complex.I))
      (Polynomial.X_sub_C_ne_zero ((a i : ℂ) - (b i : ℂ) * Complex.I))
    rw [Polynomial.roots_mul hp, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rw [Polynomial.roots_mul hmonic, Polynomial.roots_prod _ _ hne.1,
    Polynomial.roots_prod _ _ hne.2,
    congrArg (Multiset.bind Finset.univ.val) (funext hsplit),
    congrArg (Multiset.bind Finset.univ.val) (funext fun j ↦ Polynomial.roots_X_sub_C (c j : ℂ)),
    Multiset.bind_singleton]
  have hLC : ((List.ofFn fun i : Fin t ↦ (a i, b i)).flatMap
      (fun p ↦ [(p.1 : ℂ) + (p.2 : ℂ) * Complex.I,
        (p.1 : ℂ) - (p.2 : ℂ) * Complex.I]) : Multiset ℂ) =
      Finset.univ.val.bind (fun i : Fin t ↦
        ({(a i : ℂ) + (b i : ℂ) * Complex.I} : Multiset ℂ) +
          {(a i : ℂ) - (b i : ℂ) * Complex.I}) := by
    rw [List.ofFn_eq_map, List.flatMap_map]
    change ((((List.finRange t).flatMap (fun i : Fin t ↦
        [(a i : ℂ) + (b i : ℂ) * Complex.I,
         (a i : ℂ) - (b i : ℂ) * Complex.I])) : List ℂ) : Multiset ℂ) = _
    rw [← Multiset.coe_bind]
    rfl
  have hLR : (((List.ofFn c).map (algebraMap ℝ ℂ)) : Multiset ℂ) =
      Finset.univ.val.map (fun j : Fin (n - 2 * t) ↦ (c j : ℂ)) := by
    rw [List.ofFn_eq_map, List.map_map]
    rfl
  rw [hLC, hLR]

private lemma exists_mem_orthogonalGroup_realSchur_of_genericRJCFMatrix {n t : ℕ}
    (ht : 2 * t ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) (a b : Fin t → ℝ) (hb : ∀ i, 0 < b i)
    (c : Fin (n - 2 * t) → ℝ) (hM : M ∈ realOrbit (genericRJCFMatrix ht a b c)) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      let B := Q.transpose * M * Q
      B.BlockTriangular (Matrix.realSchurBlockIndex n t (n - 2 * t) (by omega)) ∧
      (∀ i : Fin t,
        (Matrix.realSchurDiagBlock2 B t (n - 2 * t) (by omega) i).charpoly =
          (X - C (a i)) ^ 2 + C (b i ^ 2)) ∧
      (∀ j : Fin (n - 2 * t),
        Matrix.realSchurDiagEntry1 B t (n - 2 * t) (by omega) j = c j) := by
  let LC : List (ℝ × ℝ) := List.ofFn (fun i : Fin t ↦ (a i, b i))
  let LR : List ℝ := List.ofFn c
  have hLC : ∀ p ∈ LC, 0 < p.2 := by
    intro p hp
    rw [List.mem_ofFn] at hp
    rcases hp with ⟨i, rfl⟩
    exact hb i
  have hroots : (M.map (algebraMap ℝ ℂ)).charpoly.roots =
      (LC.flatMap (fun p ↦ [(p.1 : ℂ) + (p.2 : ℂ) * Complex.I,
        (p.1 : ℂ) - (p.2 : ℂ) * Complex.I]) : Multiset ℂ) +
      (LR.map (algebraMap ℝ ℂ) : Multiset ℂ) := by
    have hchar : (M.map (algebraMap ℝ ℂ)).charpoly =
        ((genericRJCFMatrix ht a b c).map (algebraMap ℝ ℂ)).charpoly := by
      rw [Matrix.charpoly_map, Matrix.charpoly_map, mem_realOrbit_charpoly_eq hM]
    rw [hchar]
    exact roots_charpoly_genericRJCFMatrix_map_complex_eq_lists ht a b c
  obtain ⟨Q, hQ, htri, _, hchar_blk, hdiag_ent⟩ :=
    Matrix.exists_mem_orthogonalGroup_realSchur M LC hLC LR hroots
  have htL : LC.length = t := List.length_ofFn
  have hmL : LR.length = n - 2 * t := List.length_ofFn
  refine ⟨Q, hQ, ?_, ?_, ?_⟩
  · intro p q hpq
    apply htri
    rw [Fin.lt_def] at hpq ⊢
    simp only [Matrix.realSchurBlockIndex_def] at hpq ⊢
    split_ifs at hpq ⊢ <;> dsimp at hpq ⊢ <;> omega
  · intro i
    let i' : Fin LC.length := ⟨i.1, by omega⟩
    have hi := hchar_blk i'
    have hblk_eq :
        Matrix.realSchurDiagBlock2 (Q.transpose * M * Q) t (n - 2 * t) (by omega) i =
        Matrix.realSchurDiagBlock2 (Q.transpose * M * Q) LC.length LR.length
          (Matrix.two_mul_length_add_length_eq_of_roots_charpoly_eq hroots) i' := by
      ext u v
      simp [Matrix.realSchurDiagBlock2_apply, i']
    rw [hblk_eq, hi]
    have hget : LC[i'.1] = (a i, b i) := by
      simp [LC, i']
    rw [hget]
  · intro j
    let j' : Fin LR.length := ⟨j.1, by omega⟩
    have hj := hdiag_ent j'
    have hent_eq :
        Matrix.realSchurDiagEntry1 (Q.transpose * M * Q) t (n - 2 * t) (by omega) j =
        Matrix.realSchurDiagEntry1 (Q.transpose * M * Q) LC.length LR.length
          (Matrix.two_mul_length_add_length_eq_of_roots_charpoly_eq hroots) j' := by
      simp [Matrix.realSchurDiagEntry1_def, htL, j']
    rw [hent_eq, hj]
    simp [LR, j']

private lemma mem_orthogonalGroup_iff_mem_unitaryGroup {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ↔ Q ∈ Matrix.unitaryGroup (Fin n) ℝ :=
  Iff.rfl

private lemma isCompact_orthogonalGroup_real (n : ℕ) :
    IsCompact (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  have heq : (Matrix.orthogonalGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) =
      (Matrix.unitaryGroup (Fin n) ℝ : Set (Matrix (Fin n) (Fin n) ℝ)) := by
    ext Q
    exact mem_orthogonalGroup_iff_mem_unitaryGroup Q
  rw [heq]
  exact TauCeti.Matrix.isCompact_unitaryGroup

private lemma tendsto_matrix_transpose {n : ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℝ}
    {A₀ : Matrix (Fin n) (Fin n) ℝ} (hA : Tendsto A atTop (𝓝 A₀)) :
    Tendsto (fun m ↦ (A m).transpose) atTop (𝓝 A₀.transpose) :=
  ((Continuous.matrix_transpose continuous_id).tendsto A₀).comp hA

private lemma tendsto_realSchurDiagBlock2 {n t m : ℕ} (hn : 2 * t + m = n)
    {B : ℕ → Matrix (Fin n) (Fin n) ℝ} {B₀ : Matrix (Fin n) (Fin n) ℝ}
    (hB : Tendsto B atTop (𝓝 B₀)) (i : Fin t) :
    Tendsto (fun k ↦ Matrix.realSchurDiagBlock2 (B k) t m hn i) atTop
      (𝓝 (Matrix.realSchurDiagBlock2 B₀ t m hn i)) := by
  have hcont : Continuous (fun B : Matrix (Fin n) (Fin n) ℝ ↦
      Matrix.realSchurDiagBlock2 B t m hn i) :=
    continuous_matrix fun u v ↦ by
      simp only [Matrix.realSchurDiagBlock2_apply]
      exact Continuous.matrix_elem continuous_id _ _
  exact (hcont.tendsto B₀).comp hB

private lemma charpoly_fin_two_eq (T : Matrix (Fin 2) (Fin 2) ℝ) :
    T.charpoly = X ^ 2 + C (T.charpoly.coeff 1) * X + C (T.charpoly.coeff 0) := by
  have hdeg : T.charpoly.natDegree = 2 := by
    simp [Fintype.card_fin]
  have hmonic : T.charpoly.Monic := Matrix.charpoly_monic T
  ext m
  rcases m with _ | _ | _ | m
  · simp
  · simp
  · have hlead : T.charpoly.coeff T.charpoly.natDegree = 1 := hmonic.leadingCoeff
    rw [hdeg] at hlead
    simp [hlead]
  · have hlt : T.charpoly.natDegree < m + 3 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    simp [Polynomial.coeff_X_pow]

private lemma exists_limit_realSchur_of_mem_closure_generic {n t : ℕ} (ht : t ≤ n / 2)
    {a₀ b₀ : Fin t → ℝ} (hb₀ : ∀ i, 0 < b₀ i) (c₀ : Fin (n - 2 * t) → ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ closure (realBundle (genericRJCFMatrix (by omega : 2 * t ≤ n) a₀ b₀ c₀))) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ,
      Matrix.IsSimilar B M ∧
      B.BlockTriangular (Matrix.realSchurBlockIndex n t (n - 2 * t) (by omega)) ∧
      ∀ i : Fin t,
        let T := Matrix.realSchurDiagBlock2 B t (n - 2 * t) (by omega) i
        (T.charpoly.coeff 1) ^ 2 - 4 * T.charpoly.coeff 0 ≤ 0 := by
  have ht2 : 2 * t ≤ n := by omega
  obtain ⟨M_seq, hM_mem, hM_tendsto⟩ := mem_closure_iff_seq_limit.mp hM
  have hparam : ∀ m : ℕ, ∃ (a b : Fin t → ℝ) (c : Fin (n - 2 * t) → ℝ),
      (∀ i, 0 < b i) ∧ M_seq m ∈ realOrbit (genericRJCFMatrix ht2 a b c) :=
    fun m ↦ mem_realBundle_of_mem_genericRJCFMatrix ht2 hb₀ (hM_mem m)
  choose a b c hb horb using hparam
  have hschur : ∀ m : ℕ, ∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ,
      let B := Q.transpose * M_seq m * Q
      B.BlockTriangular (Matrix.realSchurBlockIndex n t (n - 2 * t) (by omega)) ∧
      (∀ i : Fin t,
        (Matrix.realSchurDiagBlock2 B t (n - 2 * t) (by omega) i).charpoly =
          (X - C (a m i)) ^ 2 + C ((b m i) ^ 2)) ∧
      (∀ j : Fin (n - 2 * t),
        Matrix.realSchurDiagEntry1 B t (n - 2 * t) (by omega) j = c m j) :=
    fun m ↦ exists_mem_orthogonalGroup_realSchur_of_genericRJCFMatrix ht2 (M_seq m)
      (a m) (b m) (hb m) (c m) (horb m)
  choose Q hQ_mem hB_tri hB_char _ using hschur
  obtain ⟨Q_lim, hQ_lim_mem, φ, hφ_mono, hQ_tendsto⟩ :=
    (isCompact_orthogonalGroup_real n).isSeqCompact hQ_mem
  have hM_sub : Tendsto (fun k ↦ M_seq (φ k)) atTop (𝓝 M) :=
    hM_tendsto.comp hφ_mono.tendsto_atTop
  have hB_tendsto :
      Tendsto (fun k ↦ (Q (φ k)).transpose * M_seq (φ k) * Q (φ k)) atTop
        (𝓝 (Q_lim.transpose * M * Q_lim)) :=
    ((tendsto_matrix_transpose hQ_tendsto).mul hM_sub).mul hQ_tendsto
  have hQQ_t : Q_lim * Q_lim.transpose = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ_lim_mem
  have hQt_Q : Q_lim.transpose * Q_lim = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ_lim_mem
  refine ⟨Q_lim.transpose * M * Q_lim, ?_, ?_, ?_⟩
  · refine ⟨⟨Q_lim, Q_lim.transpose, hQQ_t, hQt_Q⟩, ?_⟩
    calc Q_lim * (Q_lim.transpose * M * Q_lim) * Q_lim.transpose
        = (Q_lim * Q_lim.transpose) * M * (Q_lim * Q_lim.transpose) := by
          simp only [Matrix.mul_assoc]
      _ = M := by rw [hQQ_t, Matrix.one_mul, Matrix.mul_one]
  · intro p q hpq
    have hev : ∀ k : ℕ, ((Q (φ k)).transpose * M_seq (φ k) * Q (φ k)) p q = 0 :=
      fun k ↦ hB_tri (φ k) hpq
    have hlim : Tendsto (fun k ↦ ((Q (φ k)).transpose * M_seq (φ k) * Q (φ k)) p q) atTop
        (𝓝 ((Q_lim.transpose * M * Q_lim) p q)) :=
      ((Continuous.matrix_elem continuous_id p q).tendsto _).comp hB_tendsto
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr (fun k ↦ (hev k).symm))
  · intro i
    let T_k : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦
      Matrix.realSchurDiagBlock2 ((Q (φ k)).transpose * M_seq (φ k) * Q (φ k))
        t (n - 2 * t) (by omega) i
    let T : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.realSchurDiagBlock2 (Q_lim.transpose * M * Q_lim) t (n - 2 * t) (by omega) i
    have hT_tendsto : Tendsto T_k atTop (𝓝 T) :=
      tendsto_realSchurDiagBlock2 (by omega) hB_tendsto i
    have hdisc_tendsto :
        Tendsto (fun k ↦ ((T_k k).charpoly.coeff 1) ^ 2 - 4 * (T_k k).charpoly.coeff 0) atTop
          (𝓝 ((T.charpoly.coeff 1) ^ 2 - 4 * T.charpoly.coeff 0)) := by
      have hc1 : Tendsto (fun k ↦ (T_k k).charpoly.coeff 1) atTop (𝓝 (T.charpoly.coeff 1)) :=
        ((Matrix.continuous_charpoly_coeff (n := Fin 2) (R := ℝ) 1).tendsto T).comp hT_tendsto
      have hc0 : Tendsto (fun k ↦ (T_k k).charpoly.coeff 0) atTop (𝓝 (T.charpoly.coeff 0)) :=
        ((Matrix.continuous_charpoly_coeff (n := Fin 2) (R := ℝ) 0).tendsto T).comp hT_tendsto
      exact (hc1.pow 2).sub (tendsto_const_nhds.mul hc0)
    have hdisc_le :
        ∀ k : ℕ, ((T_k k).charpoly.coeff 1) ^ 2 - 4 * (T_k k).charpoly.coeff 0 ≤ 0 := by
      intro k
      have hch := hB_char (φ k) i
      have hexp : (X - C (a (φ k) i)) ^ 2 + C ((b (φ k) i) ^ 2) =
          X ^ 2 + C (-2 * a (φ k) i) * X + C ((a (φ k) i) ^ 2 + (b (φ k) i) ^ 2) := by
        simp only [map_add, map_mul, map_neg, map_ofNat, map_pow]
        ring
      have hc1 : (T_k k).charpoly.coeff 1 = -2 * a (φ k) i := by
        rw [hch, hexp]
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C]
        norm_num
      have hc0 : (T_k k).charpoly.coeff 0 = (a (φ k) i) ^ 2 + (b (φ k) i) ^ 2 := by
        rw [hch, hexp]
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X,
          Polynomial.coeff_C]
        norm_num
      rw [hc1, hc0]
      nlinarith [sq_nonneg (b (φ k) i)]
    exact le_of_tendsto hdisc_tendsto (Eventually.of_forall hdisc_le)

/-- Part (a) of Lemma `\ref{nrealevals.lemma}`: any real matrix in the closure of a `t`-th generic
real similarity bundle has at least `n - 2 * t` real eigenvalues, counting algebraic
multiplicity. -/
theorem card_roots_charpoly_ge_of_mem_closure_generic {n t : ℕ} (ht : t ≤ n / 2)
    {a₀ b₀ : Fin t → ℝ} (hb₀ : ∀ i, 0 < b₀ i) (c₀ : Fin (n - 2 * t) → ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ closure (realBundle (genericRJCFMatrix (by omega : 2 * t ≤ n) a₀ b₀ c₀))) :
    n - 2 * t ≤ M.charpoly.roots.card := by
  obtain ⟨B, hsim, htri, _⟩ := exists_limit_realSchur_of_mem_closure_generic ht hb₀ c₀ hM
  have hchar : M.charpoly =
      (∏ i : Fin t, (Matrix.realSchurDiagBlock2 B t (n - 2 * t) (by omega) i).charpoly) *
        (∏ j : Fin (n - 2 * t),
          (X - C (Matrix.realSchurDiagEntry1 B t (n - 2 * t) (by omega) j))) := by
    rw [← hsim.charpoly_eq, htri.charpoly_realSchur]
  have hmonic : M.charpoly ≠ 0 := (Matrix.charpoly_monic M).ne_zero
  rw [hchar] at hmonic ⊢
  have hne := mul_ne_zero_iff.mp hmonic
  rw [Polynomial.roots_mul hmonic, Polynomial.roots_prod _ _ hne.2,
    congrArg (Multiset.bind Finset.univ.val)
      (funext fun j ↦ Polynomial.roots_X_sub_C
        (Matrix.realSchurDiagEntry1 B t (n - 2 * t) (by omega) j)),
    Multiset.bind_singleton, Multiset.card_add, Multiset.card_map, Finset.card_val,
    Finset.card_univ, Fintype.card_fin]
  omega

/-- Part (b) of Lemma `\ref{nrealevals.lemma}` (real multiplicity form): if a matrix in the
closure of a `t`-th generic real similarity bundle has strictly more than `n - 2 * t` real
eigenvalues, counting multiplicity, then at least one real eigenvalue has multiplicity `≥ 2`. -/
theorem exists_rootMultiplicity_ge_two_of_lt_mem_closure_generic {n t : ℕ} (ht : t ≤ n / 2)
    {a₀ b₀ : Fin t → ℝ} (hb₀ : ∀ i, 0 < b₀ i) (c₀ : Fin (n - 2 * t) → ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ closure (realBundle (genericRJCFMatrix (by omega : 2 * t ≤ n) a₀ b₀ c₀)))
    (hlt : n - 2 * t < M.charpoly.roots.card) :
    ∃ μ : ℝ, 2 ≤ M.charpoly.rootMultiplicity μ := by
  obtain ⟨B, hsim, htri, hdisc⟩ := exists_limit_realSchur_of_mem_closure_generic ht hb₀ c₀ hM
  have hchar : M.charpoly =
      (∏ i : Fin t, (Matrix.realSchurDiagBlock2 B t (n - 2 * t) (by omega) i).charpoly) *
        (∏ j : Fin (n - 2 * t),
          (X - C (Matrix.realSchurDiagEntry1 B t (n - 2 * t) (by omega) j))) := by
    rw [← hsim.charpoly_eq, htri.charpoly_realSchur]
  have hmonic : M.charpoly ≠ 0 := (Matrix.charpoly_monic M).ne_zero
  have hprod_ne : (∏ i : Fin t,
      (Matrix.realSchurDiagBlock2 B t (n - 2 * t) (by omega) i).charpoly) *
      (∏ j : Fin (n - 2 * t),
        (X - C (Matrix.realSchurDiagEntry1 B t (n - 2 * t) (by omega) j))) ≠ 0 := by
    rwa [← hchar]
  have hne := mul_ne_zero_iff.mp hprod_ne
  have hroots : M.charpoly.roots =
      Finset.univ.val.bind (fun i : Fin t ↦
        (Matrix.realSchurDiagBlock2 B t (n - 2 * t) (by omega) i).charpoly.roots) +
      Finset.univ.val.map
        (fun j : Fin (n - 2 * t) ↦ Matrix.realSchurDiagEntry1 B t (n - 2 * t) (by omega) j) := by
    rw [hchar, Polynomial.roots_mul hprod_ne, Polynomial.roots_prod _ _ hne.1,
      Polynomial.roots_prod _ _ hne.2,
      congrArg (Multiset.bind Finset.univ.val)
        (funext fun j ↦ Polynomial.roots_X_sub_C
          (Matrix.realSchurDiagEntry1 B t (n - 2 * t) (by omega) j)),
      Multiset.bind_singleton]
  have hcard : M.charpoly.roots.card =
      (∑ i : Fin t,
        (Matrix.realSchurDiagBlock2 B t (n - 2 * t) (by omega) i).charpoly.roots.card) +
      (n - 2 * t) := by
    rw [hroots, Multiset.card_add, Multiset.card_map, Finset.card_val, Finset.card_univ,
      Fintype.card_fin, Multiset.card_bind]
    simp only [Function.comp_apply]
    rfl
  have hsum_pos : 0 < ∑ i : Fin t,
      (Matrix.realSchurDiagBlock2 B t (n - 2 * t) (by omega) i).charpoly.roots.card := by
    omega
  have ⟨i, hi⟩ : ∃ i : Fin t,
      0 < (Matrix.realSchurDiagBlock2 B t (n - 2 * t) (by omega) i).charpoly.roots.card := by
    by_contra! hall
    have hzero : (∑ i : Fin t,
        (Matrix.realSchurDiagBlock2 B t (n - 2 * t) (by omega) i).charpoly.roots.card) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
    omega
  obtain ⟨μ, hμ⟩ := Multiset.card_pos_iff_exists_mem.mp hi
  let T := Matrix.realSchurDiagBlock2 B t (n - 2 * t) (by omega) i
  have hT_ne : T.charpoly ≠ 0 := (Matrix.charpoly_monic T).ne_zero
  have heval : T.charpoly.eval μ = 0 := (Polynomial.mem_roots hT_ne).mp hμ
  rw [charpoly_fin_two_eq T] at heval
  simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C] at heval
  have hdisci : (T.charpoly.coeff 1) ^ 2 - 4 * T.charpoly.coeff 0 ≤ 0 := hdisc i
  have hsq_le : (T.charpoly.coeff 1 + 2 * μ) ^ 2 ≤ 0 := by nlinarith
  have hc1_eq : T.charpoly.coeff 1 = -2 * μ := by
    nlinarith [sq_nonneg (T.charpoly.coeff 1 + 2 * μ)]
  have hc0_eq : T.charpoly.coeff 0 = μ ^ 2 := by nlinarith
  have hT_sq : T.charpoly = (X - C μ) ^ 2 := by
    rw [charpoly_fin_two_eq T, hc1_eq, hc0_eq]
    simp only [map_mul, map_neg, map_ofNat, map_pow]
    ring
  have hdvd : (X - C μ) ^ 2 ∣ M.charpoly := by
    rw [← hT_sq, hchar]
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) _
  exact ⟨μ, (Polynomial.le_rootMultiplicity_iff hmonic).mpr hdvd⟩

/-- Part (b) of Lemma `\ref{nrealevals.lemma}` (complexified simple-spectrum form): if a matrix in
the closure of a `t`-th generic real similarity bundle has strictly more than `n - 2 * t` real
eigenvalues, then its complexified characteristic polynomial does not have duplicate-free roots. -/
theorem not_nodup_roots_charpoly_map_complex_of_lt_mem_closure_generic {n t : ℕ}
    (ht : t ≤ n / 2) {a₀ b₀ : Fin t → ℝ} (hb₀ : ∀ i, 0 < b₀ i)
    (c₀ : Fin (n - 2 * t) → ℝ) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ closure (realBundle (genericRJCFMatrix (by omega : 2 * t ≤ n) a₀ b₀ c₀)))
    (hlt : n - 2 * t < M.charpoly.roots.card) :
    ¬ (M.map (algebraMap ℝ ℂ)).charpoly.roots.Nodup := by
  obtain ⟨μ, hmult⟩ := exists_rootMultiplicity_ge_two_of_lt_mem_closure_generic ht hb₀ c₀ hM hlt
  have hmonicR : M.charpoly ≠ 0 := (Matrix.charpoly_monic M).ne_zero
  have hmonicC : (M.map (algebraMap ℝ ℂ)).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  have hdvdR : (X - C μ) ^ 2 ∣ M.charpoly := (Polynomial.le_rootMultiplicity_iff hmonicR).mp hmult
  have hdvdC : (X - C (μ : ℂ)) ^ 2 ∣ (M.map (algebraMap ℝ ℂ)).charpoly := by
    rw [Matrix.charpoly_map]
    simpa [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using
      Polynomial.map_dvd (algebraMap ℝ ℂ) hdvdR
  have hmultC : 2 ≤ (M.map (algebraMap ℝ ℂ)).charpoly.rootMultiplicity (μ : ℂ) :=
    (Polynomial.le_rootMultiplicity_iff hmonicC).mpr hdvdC
  intro hnodup
  have hle1 : ((M.map (algebraMap ℝ ℂ)).charpoly.roots.count (μ : ℂ)) ≤ 1 :=
    Multiset.nodup_iff_count_le_one.mp hnodup (μ : ℂ)
  rw [Polynomial.count_roots] at hle1
  omega

/-- **Lemma `\ref{nrealevals.lemma}`**: for any matrix $M$ in the closure of a `t`-th generic real
similarity bundle ($0 \le t \le \lfloor n / 2 \rfloor$, $b_i > 0$), (a) $M$ has at least $n - 2t$
real eigenvalues counted with multiplicity, and (b) if $M$ has strictly more than $n - 2t$ real
eigenvalues counted with multiplicity, then $M$ has a multiple eigenvalue (with real root
multiplicity `≥ 2`, so its complexified characteristic roots are not duplicate-free). -/
theorem lemma_nrealevals {n t : ℕ} (ht : t ≤ n / 2)
    {a₀ b₀ : Fin t → ℝ} (hb₀ : ∀ i, 0 < b₀ i) (c₀ : Fin (n - 2 * t) → ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ closure (realBundle (genericRJCFMatrix (by omega : 2 * t ≤ n) a₀ b₀ c₀))) :
    n - 2 * t ≤ M.charpoly.roots.card ∧
      (n - 2 * t < M.charpoly.roots.card →
        (∃ μ : ℝ, 2 ≤ M.charpoly.rootMultiplicity μ) ∧
        ¬ (M.map (algebraMap ℝ ℂ)).charpoly.roots.Nodup) :=
  ⟨card_roots_charpoly_ge_of_mem_closure_generic ht hb₀ c₀ hM,
   fun hlt ↦
     ⟨exists_rootMultiplicity_ge_two_of_lt_mem_closure_generic ht hb₀ c₀ hM hlt,
      not_nodup_roots_charpoly_map_complex_of_lt_mem_closure_generic ht hb₀ c₀ hM hlt⟩⟩

end Papers.arxiv_2601_15033
