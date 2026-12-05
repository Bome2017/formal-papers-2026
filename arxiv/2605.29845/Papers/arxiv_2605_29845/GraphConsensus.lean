module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiguo Zhang, Cheng Kui, Qian Ma, Dongrui
   Wu, "Local Differential Privacy via Dynamic Quantization in Distributed Online Stochastic
   Optimization", arXiv:2605.29845, https://arxiv.org/abs/2605.29845. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29845.Defs
public import PaperLib.Analysis.Matrix.WeightedNorm
public import PaperLib.Analysis.Matrix.MetricEquivalence
public import PaperLib.Probability.MarkovChain.OcinneidePerturbation
public import PaperLib.LinearAlgebra.Matrix.PerronFrobeniusLimit
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius

/-!
# Graph Consensus, Perron Eigenvectors, Lyapunov Contraction Norms, and Eigenvector Tracker

Formalization of Lemma 3 (unique normalized Perron eigenvectors of `I + R` and `I + C`, deflated
spectral radius `< 1`, and induced discrete Lyapunov contraction norms), Lemma 4 (geometric
convergence of `(m [z_t^i]_i)⁻¹` to `u_i⁻¹` under `HasPositiveLeftEigenvector`), and the `3 × 3`
Erratum 1 counterexample showing that Assumption 4 (`HasSpanningTreeWeights`) alone does not
prevent `u_i = 0` and exponential divergence of `(m [z_t^i]_i)⁻¹`.

## Main declarations

- `existsUnique_leftEigenvector_of_spanningTree`, `existsUnique_rightEigenvector_of_spanningTree`,
  `leftPerronVec`, `rightPerronVec`, `exists_commonRoot_pos_perronVec`,
  `leftPerronVec_dotProduct_rightPerronVec_pos`: Lemma 3 Part 1.
- `deflatedR`, `deflatedC`, `gelfandRadius_deflatedR_lt_one`, `gelfandRadius_deflatedC_lt_one`:
  spectral deflation and Gelfand radius bounds `< 1`.
- `lyapMatrix`, `lyapMatrix_posDef_of_gelfandRadius_lt_one`, `lyapR`, `lyapC`, `rhoR`, `rhoC`,
  `weightedNorm_deflatedR_le`, `weightedNorm_deflatedC_le`, `deltaR2`, `delta2R`, `deltaC2`,
  `delta2C`, `deltaRC`, and `matrixVecNorm` equivalence lemmas: Lemma 3 Part 2.
- `eigenvectorTracker_diag_pos`, `lemma4_eigenvectorTracker_inv_bound`: Lemma 4.
- `exists_hasSpanningTreeWeights_not_lemma4`: `3 × 3` Erratum 1 counterexample.

## Source correspondence

- `...tex`: Lemma 3 (`lemma 3`), Lemma 4 (`lemma 4`),
  Assumption 4 (`assumption 4`). Verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_29845

open Matrix ProbabilityTheory Filter
open scoped Matrix MatrixOrder InnerProductSpace RealInnerProductSpace Topology NNReal

noncomputable section

section SpanningTreeLemma3

private lemma map_ofReal_pow_eq {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) (k : ℕ) :
    (B.map Complex.ofReal) ^ k = (B ^ k).map Complex.ofReal := by
  induction k with
  | zero => ext i j; by_cases h : i = j <;> simp [h]
  | succ k ih => rw [pow_succ, pow_succ, ih]; ext i j; simp [Matrix.mul_apply]

private lemma linfty_opNorm_real_eq_map_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) :
    let _ : NormedRing (Matrix n n ℝ) := Matrix.linftyOpNormedRing
    let _ : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
    ‖B‖ = ‖B.map Complex.ofReal‖ := by
  let _ : NormedRing (Matrix n n ℝ) := Matrix.linftyOpNormedRing
  let _ : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  dsimp only
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  congr 1
  refine Finset.sup_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ext; simp [coe_nnNorm]

private lemma gelfandRadius_transpose_map_ofReal {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    let _ : NormedRing (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedRing
    gelfandRadius (Bᵀ.map Complex.ofReal) = gelfandRadius (B.map Complex.ofReal) := by
  let _ : NormedRing (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedRing
  dsimp only
  have hnormT : ∀ A : Matrix (Fin m) (Fin m) ℂ, ‖Aᵀ‖ ≤ (m : ℝ) * ‖A‖ := fun A ↦ by
    conv_lhs => rw [Matrix.linfty_opNorm_def]
    simp only [Matrix.transpose_apply]
    have hsup : (Finset.univ.sup fun i : Fin m ↦ ∑ j : Fin m, ‖A j i‖₊) ≤
        ⟨(m : ℝ) * ‖A‖, by positivity⟩ := by
      refine Finset.sup_le fun i _ ↦ ?_
      change ((∑ j : Fin m, ‖A j i‖₊ : ℝ≥0) : ℝ) ≤ (m : ℝ) * ‖A‖
      rw [NNReal.coe_sum]
      calc ∑ j : Fin m, (‖A j i‖₊ : ℝ)
          ≤ ∑ _j : Fin m, ‖A‖ := Finset.sum_le_sum fun j _ ↦ by
            simpa [coe_nnNorm] using Matrix.norm_apply_le_linfty_opNorm A j i
        _ = (m : ℝ) * ‖A‖ := by simp
    exact NNReal.coe_le_coe.mpr hsup
  have hle_dir : ∀ M : Matrix (Fin m) (Fin m) ℝ,
      gelfandRadius (Mᵀ.map Complex.ofReal) ≤ gelfandRadius (M.map Complex.ofReal) := fun M ↦ by
    refine gelfandRadius_le_of_norm_pow_le (m : ℝ) fun k ↦ ?_
    have hmap : (Mᵀ.map Complex.ofReal) ^ k = ((M.map Complex.ofReal) ^ k)ᵀ := by
      rw [map_ofReal_pow_eq, map_ofReal_pow_eq]
      ext i j; simp only [Matrix.map_apply]; rw [← Matrix.transpose_pow]; rfl
    rw [hmap]; exact hnormT _
  exact le_antisymm (hle_dir B) (by simpa using hle_dir Bᵀ)

private lemma pow_sub_vecMulVec_eq {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : IsStochasticMatrix P) {π : Fin m → ℝ} (hπ_sum : ∑ i : Fin m, π i = 1)
    (hπ_stat : π ᵥ* P = π) {n : ℕ} (hn : 1 ≤ n) :
    (P - Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) π) ^ n =
      P ^ n - Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) π := by
  let Q : Matrix (Fin m) (Fin m) ℝ := Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) π
  have hPQ : P * Q = Q := by
    ext i j
    simp only [Q, Matrix.mul_apply, Matrix.vecMulVec_apply, one_mul, ← Finset.sum_mul, hP.row_sum i]
  have hQP : Q * P = Q := by
    ext i j
    simp only [Q, Matrix.mul_apply, Matrix.vecMulVec_apply, one_mul]
    simpa [Matrix.vecMul, dotProduct] using congrFun hπ_stat j
  have hQQ : Q * Q = Q := by
    ext i j
    simp only [Q, Matrix.mul_apply, Matrix.vecMulVec_apply, one_mul, ← Finset.sum_mul, hπ_sum]
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ih]
    have hPtQ : P ^ (t + 1) * Q = Q := by
      clear ih
      induction t with
      | zero => simpa using hPQ
      | succ t ih' => rw [pow_succ, Matrix.mul_assoc, hPQ, ih']
    calc (P ^ (t + 1) - Q) * (P - Q)
        = P ^ (t + 1) * P - P ^ (t + 1) * Q - Q * P + Q * Q := by
            rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]; abel
      _ = P ^ (t + 1 + 1) - Q := by rw [← pow_succ, hPtQ, hQP, hQQ]; abel

lemma HasSpanningTreeWeights.pos_card {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) : 0 < m := by
  rw [hasSpanningTreeWeights_iff] at hRC
  obtain ⟨r, _⟩ := hRC.2.2.2.2.2.2
  exact Fin.pos r

private lemma isStochasticMatrix_one_add_of_laplacian {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hoff : ∀ i j, i ≠ j → 0 ≤ A i j) (hdiag : ∀ i, 0 < 1 + A i i)
    (hrow : ∀ i, ∑ j : Fin m, A i j = 0) :
    IsStochasticMatrix (1 + A) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; simpa using (hdiag i).le
    · simpa [Matrix.one_apply, hij] using hoff i j hij
  · simp [Matrix.add_apply, Matrix.one_apply, Finset.sum_add_distrib, hrow i]

lemma HasSpanningTreeWeights.isStochasticMatrix_one_add_R {m : ℕ}
    {R C : Matrix (Fin m) (Fin m) ℝ} (hRC : HasSpanningTreeWeights R C) :
    IsStochasticMatrix (1 + R) := by
  rw [hasSpanningTreeWeights_iff] at hRC
  exact isStochasticMatrix_one_add_of_laplacian hRC.1 (fun i ↦ (hRC.2.2.1 i).2) hRC.2.2.2.2.1

lemma HasSpanningTreeWeights.isStochasticMatrix_one_add_C_transpose {m : ℕ}
    {R C : Matrix (Fin m) (Fin m) ℝ} (hRC : HasSpanningTreeWeights R C) :
    IsStochasticMatrix (1 + Cᵀ) := by
  rw [hasSpanningTreeWeights_iff] at hRC
  exact isStochasticMatrix_one_add_of_laplacian (fun i j hij ↦ hRC.2.1 j i hij.symm)
    (fun i ↦ (hRC.2.2.2.1 i).2) (fun i ↦ by simpa [Matrix.transpose_apply] using hRC.2.2.2.2.2.1 i)

lemma HasSpanningTreeWeights.one_add_R_diag_pos {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) (i : Fin m) :
    0 < (1 + R) i i := by
  rw [hasSpanningTreeWeights_iff] at hRC
  simpa using (hRC.2.2.1 i).2

lemma HasSpanningTreeWeights.one_add_C_transpose_diag_pos {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) (i : Fin m) :
    0 < (1 + Cᵀ) i i := by
  rw [hasSpanningTreeWeights_iff] at hRC
  simpa [Matrix.transpose_apply] using (hRC.2.2.2.1 i).2

private lemma pow_apply_pos_of_spanningTree {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hoff : ∀ i j, i ≠ j → 0 ≤ A i j) (hdiag : ∀ i, A i i < 0 ∧ 0 < 1 + A i i)
    {r : Fin m} (htree : HasDirectedSpanningTree A r) :
    ∃ δ > 0, ∀ i : Fin m, δ ≤ ((1 + A) ^ m) i r := by
  rw [hasDirectedSpanningTree_iff] at htree
  have hnn : ∀ i j, 0 ≤ (1 + A) i j := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simpa using (hdiag i).2.le
    · simpa [Matrix.one_apply, hij] using hoff i j hij
  have hdiag_pos : ∀ i, 0 < (1 + A) i i := fun i ↦ by simpa using (hdiag i).2
  have hpow_diag : ∀ t : ℕ, ∀ x : Fin m, 0 < ((1 + A) ^ t) x x := fun t x ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hnn x j) (pow_apply_nonneg hnn t j x))
        ⟨x, Finset.mem_univ x, mul_pos (hdiag_pos x) ih⟩
  have hcol_pos : ∀ i : Fin m, 0 < ((1 + A) ^ m) i r := fun i ↦ by
    obtain ⟨k, γ, hk_lt, hγ0, hγk, hstep⟩ := htree i
    have hwalk : ∀ t : ℕ, (ht : t ≤ k) →
        0 < ((1 + A) ^ t) (γ ⟨t, Nat.lt_succ_of_le ht⟩) r := by
      intro t
      induction t with
      | zero => intro _; simp [hγ0]
      | succ t ih =>
        intro ht
        let s : Fin k := ⟨t, ht⟩
        have hstep_pos : 0 < A (γ s.succ) (γ s.castSucc) := hstep s
        have hne : γ s.succ ≠ γ s.castSucc := fun heq ↦ by
          rw [heq] at hstep_pos; exact lt_asymm hstep_pos (hdiag _).1
        have hP_pos : 0 < (1 + A) (γ s.succ) (γ s.castSucc) := by
          simpa [Matrix.one_apply, hne] using hstep_pos
        rw [pow_succ', Matrix.mul_apply]
        exact Finset.sum_pos'
          (fun j _ ↦ mul_nonneg (hnn _ j) (pow_apply_nonneg hnn t j r))
          ⟨γ s.castSucc, Finset.mem_univ _, mul_pos hP_pos (ih (Nat.le_of_lt ht))⟩
    have hk_pos : 0 < ((1 + A) ^ k) i r := by simpa [hγk] using hwalk k le_rfl
    have hm_eq : (1 + A) ^ m = (1 + A) ^ (k + (m - k)) :=
      congrArg ((1 + A) ^ ·) (Nat.add_sub_cancel' hk_lt.le).symm
    rw [hm_eq, pow_add, Matrix.mul_apply]
    exact Finset.sum_pos'
      (fun j _ ↦ mul_nonneg (pow_apply_nonneg hnn k i j) (pow_apply_nonneg hnn (m - k) j r))
      ⟨r, Finset.mem_univ r, mul_pos hk_pos (hpow_diag (m - k) r)⟩
  have : Nonempty (Fin m) := ⟨r⟩
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ((1 + A) ^ m) i r)
  exact ⟨δ, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hcol_pos i,
    fun i ↦ Finset.inf'_le (fun j ↦ ((1 + A) ^ m) j r) (Finset.mem_univ i)⟩

lemma HasSpanningTreeWeights.exists_pow_col_pos_one_add_R {m : ℕ}
    {R C : Matrix (Fin m) (Fin m) ℝ} (hRC : HasSpanningTreeWeights R C) :
    ∃ (r : Fin m) (δ : ℝ), 0 < δ ∧ ∀ i : Fin m, δ ≤ ((1 + R) ^ m) i r := by
  rw [hasSpanningTreeWeights_iff] at hRC
  obtain ⟨r, htreeR, _⟩ := hRC.2.2.2.2.2.2
  obtain ⟨δ, hδ, hle⟩ := pow_apply_pos_of_spanningTree hRC.1 hRC.2.2.1 htreeR
  exact ⟨r, δ, hδ, hle⟩

private lemma exists_pow_col_pos_one_add_C_transpose {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) :
    ∃ (r : Fin m) (δ : ℝ), 0 < δ ∧ ∀ i : Fin m, δ ≤ ((1 + Cᵀ) ^ m) i r := by
  rw [hasSpanningTreeWeights_iff] at hRC
  obtain ⟨r, _, htreeC⟩ := hRC.2.2.2.2.2.2
  obtain ⟨δ, hδ, hle⟩ := pow_apply_pos_of_spanningTree
    (fun i j hij ↦ hRC.2.1 j i hij.symm)
    (fun i ↦ by simpa [Matrix.transpose_apply] using hRC.2.2.2.1 i) htreeC
  exact ⟨r, δ, hδ, hle⟩

private lemma treeWeightSum_pos_of_forall_exists_pow_pos {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : ∀ i j, 0 ≤ P i j) (r : S)
    (hreach : ∀ x : S, ∃ k : ℕ, 0 < (P ^ k) x r) :
    0 < Matrix.treeWeightSum P r := by
  classical
  let dist : S → ℕ := fun x ↦ Nat.find (hreach x)
  have hdist_spec (x : S) : 0 < (P ^ (dist x)) x r := Nat.find_spec (hreach x)
  have hstep : ∀ x : S, x ≠ r → ∃ y : S, 0 < P x y ∧ dist y < dist x := by
    intro x hxr
    have hdpos : 0 < dist x := by
      by_contra h0
      have hd0 : dist x = 0 := by omega
      have hpos0 := hdist_spec x
      rw [hd0, pow_zero, Matrix.one_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hxr] at hpos0
      exact lt_irrefl 0 hpos0
    set k := dist x - 1
    have hmul : 0 < (P ^ (k + 1)) x r := (show dist x = k + 1 by omega) ▸ hdist_spec x
    rw [pow_succ', Matrix.mul_apply] at hmul
    obtain ⟨y, _, hypos⟩ := (Finset.sum_pos_iff_of_nonneg fun z _ ↦
      mul_nonneg (hP x z) (pow_apply_nonneg hP k z r)).mp hmul
    have hPxy : 0 < P x y := lt_of_le_of_ne (hP x y) fun h0 ↦ by simp [← h0] at hypos
    have hPky : 0 < (P ^ k) y r :=
      lt_of_le_of_ne (pow_apply_nonneg hP k y r) fun h0 ↦ by simp [← h0] at hypos
    have hdy : dist y ≤ k := Nat.find_min' (hreach y) hPky
    exact ⟨y, hPxy, by omega⟩
  let f : S → S := fun x ↦ if h : x = r then r else (hstep x h).choose
  have hf_step {x : S} (hxr : x ≠ r) : 0 < P x (f x) ∧ dist (f x) < dist x := by
    simpa [f, hxr] using (hstep x hxr).choose_spec
  have hf_reach : ∀ n : ℕ, ∀ x : S, dist x ≤ n → ∃ k : ℕ, f^[k] x = r := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have hpos0 := hdist_spec x
      rw [Nat.eq_zero_of_le_zero hx, pow_zero, Matrix.one_apply] at hpos0
      by_cases hxr : x = r
      · exact ⟨0, hxr⟩
      · simp [hxr] at hpos0
    | succ n ih =>
      intro x hx
      by_cases hxr : x = r
      · exact ⟨0, hxr⟩
      · obtain ⟨k, hk⟩ := ih (f x) (by have := (hf_step hxr).2; omega)
        exact ⟨k + 1, by rw [Function.iterate_succ_apply, hk]⟩
  have hf_arb : Matrix.IsInArborescence r f := ⟨by simp [f], fun x ↦ hf_reach (dist x) x le_rfl⟩
  rw [Matrix.treeWeightSum_def]
  exact Finset.sum_pos' (fun g _ ↦ Matrix.arborescenceWeight_nonneg hP r g.1)
    ⟨⟨f, hf_arb⟩, Finset.mem_univ _,
      Finset.prod_pos fun x hx ↦ (hf_step (Finset.ne_of_mem_erase hx)).1⟩

private lemma dobrushin_l1_contraction {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : IsStochasticMatrix Q) {r : Fin m} {δ : ℝ} (hcol : ∀ i : Fin m, δ ≤ Q i r)
    {d : Fin m → ℝ} (hd : ∑ i : Fin m, d i = 0) :
    ∑ j : Fin m, |(d ᵥ* Q) j| ≤ (1 - δ) * ∑ i : Fin m, |d i| := by
  let Q' : Matrix (Fin m) (Fin m) ℝ := fun i j ↦ if j = r then Q i j - δ else Q i j
  have hQ'_nn : ∀ i j, 0 ≤ Q' i j := fun i j ↦ by
    dsimp [Q']; split_ifs with hj
    · subst hj; linarith [hcol i]
    · exact hQ.nonneg i j
  have hQ'_row : ∀ i, ∑ j : Fin m, Q' i j = 1 - δ := fun i ↦ by
    have hsum : ∑ j : Fin m, Q' i j = (∑ j : Fin m, Q i j) - δ := by
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ Q' i j) (Finset.mem_univ r),
        ← Finset.add_sum_erase Finset.univ (fun j ↦ Q i j) (Finset.mem_univ r)]
      have h2 : ∑ j ∈ Finset.univ.erase r, Q' i j = ∑ j ∈ Finset.univ.erase r, Q i j :=
        Finset.sum_congr rfl fun j hj ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hj)
      simp only [Q', ↓reduceIte, h2]; ring
    rw [hsum, hQ.row_sum i]
  have hvec (j : Fin m) : (d ᵥ* Q) j = ∑ i : Fin m, d i * Q' i j := by
    simp only [Matrix.vecMul, dotProduct]
    by_cases hj : j = r
    · subst hj
      simp only [Q', ↓reduceIte, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hd, zero_mul,
        sub_zero]
    · exact Finset.sum_congr rfl fun i _ ↦ by simp [Q', hj]
  calc ∑ j : Fin m, |(d ᵥ* Q) j|
      = ∑ j : Fin m, |∑ i : Fin m, d i * Q' i j| := Finset.sum_congr rfl fun j _ ↦ by rw [hvec j]
    _ ≤ ∑ j : Fin m, ∑ i : Fin m, |d i * Q' i j| :=
        Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : Fin m, ∑ j : Fin m, |d i| * Q' i j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (hQ'_nn i j)]
    _ = (1 - δ) * ∑ i : Fin m, |d i| := by
        simp_rw [← Finset.mul_sum, hQ'_row, ← Finset.sum_mul, mul_comm]

private lemma dobrushin_l1_contraction_pow {m : ℕ} {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : IsStochasticMatrix Q) {r : Fin m} {δ : ℝ} (hcol : ∀ i : Fin m, δ ≤ Q i r)
    {d : Fin m → ℝ} (hd : ∑ i : Fin m, d i = 0) (k : ℕ) :
    ∑ j : Fin m, |(d ᵥ* Q ^ k) j| ≤ (1 - δ) ^ k * ∑ i : Fin m, |d i| := by
  have hQpow_sum : ∀ t : ℕ, ∑ i : Fin m, (d ᵥ* Q ^ t) i = 0 := fun t ↦ by
    have hQt := hQ.pow t
    calc ∑ j : Fin m, (d ᵥ* Q ^ t) j
        = ∑ i : Fin m, d i * ∑ j : Fin m, (Q ^ t) i j := by
          simp only [Matrix.vecMul, dotProduct]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = 0 := by simp [hQt.row_sum, hd]
  induction k with
  | zero => simp
  | succ k ih =>
    have h1sub_nn : 0 ≤ 1 - δ := by
      have hle : Q r r ≤ 1 :=
        (Finset.single_le_sum (fun j _ ↦ hQ.nonneg r j) (Finset.mem_univ r)).trans_eq (hQ.row_sum r)
      linarith [hcol r]
    rw [pow_succ, ← Matrix.vecMul_vecMul, pow_succ', mul_assoc]
    exact (dobrushin_l1_contraction hQ hcol (hQpow_sum k)).trans
      (mul_le_mul_of_nonneg_left ih h1sub_nn)

private lemma existsUnique_stationary_of_pow_col_pos {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : IsStochasticMatrix P) {r : Fin m} {δ : ℝ} (hδ : 0 < δ)
    (hcol : ∀ i : Fin m, δ ≤ (P ^ m) i r) :
    let Z : ℝ := ∑ j : Fin m, Matrix.treeWeightSum P j
    let u : Fin m → ℝ := fun i ↦ (m : ℝ) * Matrix.treeWeightSum P i / Z
    0 < Z ∧ (∀ i, 0 ≤ u i) ∧ ∑ i : Fin m, u i = (m : ℝ) ∧ u ᵥ* P = u ∧ 0 < u r ∧
      ∀ u' : Fin m → ℝ, (∀ i, 0 ≤ u' i) → ∑ i : Fin m, u' i = (m : ℝ) → u' ᵥ* P = u' → u' = u := by
  intro Z u
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Fin.pos r)
  have htree_pos : 0 < Matrix.treeWeightSum P r :=
    treeWeightSum_pos_of_forall_exists_pow_pos hP.nonneg r fun x ↦ ⟨m, hδ.trans_le (hcol x)⟩
  have hZ_pos : 0 < Z := lt_of_lt_of_le htree_pos
    (Finset.single_le_sum (fun j _ ↦ Matrix.treeWeightSum_nonneg hP.nonneg j) (Finset.mem_univ r))
  have hu_nn : ∀ i, 0 ≤ u i := fun i ↦
    div_nonneg (mul_nonneg hm_pos.le (Matrix.treeWeightSum_nonneg hP.nonneg i)) hZ_pos.le
  have hu_sum : ∑ i : Fin m, u i = (m : ℝ) := by
    simp only [u, ← Finset.sum_div, ← Finset.mul_sum]; change (m : ℝ) * Z / Z = m
    field_simp [hZ_pos.ne']
  have hu_stat : u ᵥ* P = u := by
    have hst := (isStationaryMeasure_iff P (Matrix.treeWeightSum P)).mp
      (Matrix.isStationaryMeasure_treeWeightSum hP)
    have hsmul : u = ((m : ℝ) / Z) • Matrix.treeWeightSum P := by
      ext i; simp only [u, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsmul, Matrix.smul_vecMul, hst]
  refine ⟨hZ_pos, hu_nn, hu_sum, hu_stat, div_pos (mul_pos hm_pos htree_pos) hZ_pos,
    fun u' hu'_nn hu'_sum hu'_stat ↦ ?_⟩
  have hd_sum : ∑ i : Fin m, (u' - u) i = 0 := by simp [Finset.sum_sub_distrib, hu'_sum, hu_sum]
  have hd_stat : ∀ t : ℕ, (u' - u) ᵥ* P ^ t = u' - u := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.sub_vecMul, hu'_stat, hu_stat]
  have hcontr := dobrushin_l1_contraction (hP.pow m) hcol hd_sum
  rw [hd_stat m] at hcontr
  have hmul0 : δ * ∑ i : Fin m, |(u' - u) i| = 0 := le_antisymm (by linarith)
    (mul_nonneg hδ.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hnorm_zero := (mul_eq_zero.mp hmul0).resolve_left hδ.ne'
  ext i
  exact sub_eq_zero.mp (abs_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hnorm_zero i (Finset.mem_univ i)))

private lemma gelfandRadius_deflated_lt_one_of_pow_col_pos {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ}
    (hP : IsStochasticMatrix P) {r : Fin m} {δ : ℝ} (hδ : 0 < δ)
    (hcol : ∀ i : Fin m, δ ≤ (P ^ m) i r)
    {u : Fin m → ℝ} (hu_nn : ∀ i, 0 ≤ u i) (hu_sum : ∑ i : Fin m, u i = (m : ℝ))
    (hu_stat : u ᵥ* P = u) :
    let _ : NormedRing (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedRing
    let B : Matrix (Fin m) (Fin m) ℝ := P - Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) ((m : ℝ)⁻¹ • u)
    gelfandRadius (B.map Complex.ofReal) < 1 := by
  let _ : NormedRing (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedRing
  have hm : 0 < m := Fin.pos r
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  let π : Fin m → ℝ := (m : ℝ)⁻¹ • u
  have hπ_nn : ∀ i, 0 ≤ π i := fun i ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)) (hu_nn i)
  have hπ_sum : ∑ i : Fin m, π i = 1 := by
    simp only [π, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hu_sum, inv_mul_cancel₀ hm_ne]
  have hπ_stat : π ᵥ* P = π := by simp only [π, Matrix.smul_vecMul, hu_stat]
  let B : Matrix (Fin m) (Fin m) ℝ := P - Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) π
  have hQm : IsStochasticMatrix (P ^ m) := hP.pow m
  have hδ_le_one : δ ≤ 1 := (hcol r).trans
    ((Finset.single_le_sum (fun j _ ↦ hQm.nonneg r j) (Finset.mem_univ r)).trans_eq (hQm.row_sum r))
  have h1sub_nn : 0 ≤ 1 - δ := sub_nonneg.mpr hδ_le_one
  obtain ⟨k, hk_ge1, hk_lt⟩ : ∃ k : ℕ, 1 ≤ k ∧ 2 * (1 - δ) ^ k < 1 := by
    have hlim : Tendsto (fun k : ℕ ↦ 2 * (1 - δ) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h1sub_nn (sub_lt_self 1 hδ)).const_mul 2
    obtain ⟨k, hk⟩ :=
      (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists_forall_of_atTop
    exact ⟨max k 1, le_max_right _ _, (hk (max k 1) (le_max_left _ _)).trans (by norm_num)⟩
  have hk_m_ne : k * m ≠ 0 := Nat.mul_ne_zero (by omega) hm.ne'
  have hnorm_lt : ‖(B.map Complex.ofReal) ^ (k * m)‖ < 1 := by
    let _ : NormedRing (Matrix (Fin m) (Fin m) ℝ) := Matrix.linftyOpNormedRing
    have hreal : ‖(B.map Complex.ofReal) ^ (k * m)‖ = ‖B ^ (k * m)‖ := by
      rw [map_ofReal_pow_eq]
      exact (linfty_opNorm_real_eq_map_ofReal (B ^ (k * m))).symm
    rw [hreal, Matrix.linfty_opNorm_def]
    have hrow_le (i : Fin m) : ∑ j : Fin m, (‖(B ^ (k * m)) i j‖₊ : ℝ) ≤ 2 * (1 - δ) ^ k := by
      rw [pow_sub_vecMulVec_eq hP hπ_sum hπ_stat (Nat.one_le_iff_ne_zero.mpr hk_m_ne)]
      let eᵢ : Fin m → ℝ := Pi.single i (1 : ℝ)
      let d₀ : Fin m → ℝ := eᵢ - π
      have hd₀_sum : ∑ x : Fin m, d₀ x = 0 := by simp [d₀, eᵢ, Finset.sum_sub_distrib, hπ_sum]
      have hd₀_l1 : ∑ x : Fin m, |d₀ x| ≤ 2 := by
        calc ∑ x : Fin m, |d₀ x|
            ≤ ∑ x : Fin m, (|eᵢ x| + |π x|) := Finset.sum_le_sum fun x _ ↦ by
              simpa [d₀, Pi.sub_apply] using abs_sub (eᵢ x) (π x)
          _ = 1 + 1 := by
              rw [Finset.sum_add_distrib]; congr 1
              · simp [eᵢ, Pi.single_apply, apply_ite abs]
              · rw [Finset.sum_congr rfl fun x _ ↦ abs_of_nonneg (hπ_nn x), hπ_sum]
          _ = 2 := by norm_num
      have hπ_pow : ∀ t : ℕ, π ᵥ* (P ^ m) ^ t = π := fun t ↦ by
        have hπ_Ppow : ∀ s : ℕ, π ᵥ* P ^ s = π := fun s ↦ by
          induction s with
          | zero => simp
          | succ s ihs => rw [pow_succ, ← Matrix.vecMul_vecMul, ihs, hπ_stat]
        induction t with
        | zero => simp
        | succ t ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hπ_Ppow m]
      have hrow_vec (j : Fin m) :
          (P ^ (k * m) - Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) π : Matrix (Fin m) (Fin m) ℝ) i j =
            (d₀ ᵥ* (P ^ m) ^ k) j := by
        rw [Matrix.sub_apply, show P ^ (k * m) = (P ^ m) ^ k by rw [mul_comm, pow_mul],
          Matrix.sub_vecMul, hπ_pow k]
        simp [eᵢ, Matrix.vecMulVec_apply]
      calc ∑ j : Fin m,
            (‖(P ^ (k * m) - Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) π :
              Matrix (Fin m) (Fin m) ℝ) i j‖₊ : ℝ)
          = ∑ j : Fin m, |(d₀ ᵥ* (P ^ m) ^ k) j| := Finset.sum_congr rfl fun j _ ↦ by
            rw [coe_nnNorm, hrow_vec j, Real.norm_eq_abs]
        _ ≤ (1 - δ) ^ k * ∑ x : Fin m, |d₀ x| :=
            dobrushin_l1_contraction_pow hQm hcol hd₀_sum k
        _ ≤ 2 * (1 - δ) ^ k := by
            linarith [mul_le_mul_of_nonneg_left hd₀_l1 (pow_nonneg h1sub_nn k)]
    have hsup_lt : (Finset.univ.sup fun i : Fin m ↦ ∑ j : Fin m, ‖(B ^ (k * m)) i j‖₊) <
        (1 : ℝ≥0) := by
      rw [Finset.sup_lt_iff (zero_lt_one : (0 : ℝ≥0) < 1)]
      intro i _
      rw [← NNReal.coe_lt_coe, NNReal.coe_sum]
      exact (hrow_le i).trans_lt hk_lt
    exact NNReal.coe_lt_coe.mpr hsup_lt
  have hpos : (0 : ℝ) < ((k * m : ℕ) : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk_m_ne))
  exact (gelfandRadius_le_norm_pow (B.map Complex.ofReal) hk_m_ne).trans_lt
    ((Real.rpow_lt_rpow (norm_nonneg _) hnorm_lt hpos).trans_eq (Real.one_rpow _))

/-- Canonical normalized nonnegative left $1$-eigenvector $u$ of $I + R$ ($\sum_i u_i = m$). -/
def leftPerronVec {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (_hRC : HasSpanningTreeWeights R C) : Fin m → ℝ :=
  fun i ↦ (m : ℝ) * Matrix.treeWeightSum (1 + R) i / ∑ j : Fin m, Matrix.treeWeightSum (1 + R) j

lemma leftPerronVec_def {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) :
    leftPerronVec R C hRC =
      fun i ↦ (m : ℝ) * Matrix.treeWeightSum (1 + R) i /
        ∑ j : Fin m, Matrix.treeWeightSum (1 + R) j :=
  by rfl

lemma leftPerronVec_nonneg {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) (i : Fin m) : 0 ≤ leftPerronVec R C hRC i := by
  obtain ⟨_, δ, hδ, hcol⟩ := hRC.exists_pow_col_pos_one_add_R
  exact (existsUnique_stationary_of_pow_col_pos hRC.isStochasticMatrix_one_add_R hδ hcol).2.1 i

lemma sum_leftPerronVec {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) : ∑ i : Fin m, leftPerronVec R C hRC i = (m : ℝ) := by
  obtain ⟨_, δ, hδ, hcol⟩ := hRC.exists_pow_col_pos_one_add_R
  exact (existsUnique_stationary_of_pow_col_pos hRC.isStochasticMatrix_one_add_R hδ hcol).2.2.1

lemma leftPerronVec_vecMul {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) :
    leftPerronVec R C hRC ᵥ* (1 + R) = leftPerronVec R C hRC := by
  obtain ⟨_, δ, hδ, hcol⟩ := hRC.exists_pow_col_pos_one_add_R
  exact (existsUnique_stationary_of_pow_col_pos hRC.isStochasticMatrix_one_add_R hδ hcol).2.2.2.1

lemma leftPerronVec_eq_of_eigenvector {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) {u' : Fin m → ℝ}
    (hnn : ∀ i, 0 ≤ u' i) (hsum : ∑ i : Fin m, u' i = (m : ℝ)) (hstat : u' ᵥ* (1 + R) = u') :
    u' = leftPerronVec R C hRC := by
  obtain ⟨_, δ, hδ, hcol⟩ := hRC.exists_pow_col_pos_one_add_R
  exact (existsUnique_stationary_of_pow_col_pos
    hRC.isStochasticMatrix_one_add_R hδ hcol).2.2.2.2.2 u' hnn hsum hstat

/-- **Lemma 3 (Left Perron eigenvector)**: Under Assumption 4 (`HasSpanningTreeWeights R C`),
$I + R$ admits a unique nonnegative left $1$-eigenvector $u$ satisfying $\sum_i u_i = m$. -/
theorem existsUnique_leftEigenvector_of_spanningTree {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) :
    ∃! u : Fin m → ℝ, (∀ i, 0 ≤ u i) ∧ ∑ i : Fin m, u i = (m : ℝ) ∧ u ᵥ* (1 + R) = u :=
  ⟨leftPerronVec R C hRC,
    ⟨leftPerronVec_nonneg hRC, sum_leftPerronVec hRC, leftPerronVec_vecMul hRC⟩,
    fun _u' ⟨h1, h2, h3⟩ ↦ leftPerronVec_eq_of_eigenvector hRC h1 h2 h3⟩

lemma leftPerronVec_pos_of_hasPositiveLeftEigenvector {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) (hPos : HasPositiveLeftEigenvector R) (i : Fin m) :
    0 < leftPerronVec R C hRC i := by
  rw [hasPositiveLeftEigenvector_iff] at hPos
  obtain ⟨u', hu'_pos, hu'_sum, hu'_stat⟩ := hPos
  rw [← leftPerronVec_eq_of_eigenvector hRC (fun j ↦ (hu'_pos j).le) hu'_sum (funext hu'_stat)]
  exact hu'_pos i

/-- Canonical normalized nonnegative right $1$-eigenvector $v$ of $I + C$ ($\sum_i v_i = m$). -/
def rightPerronVec {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (_hRC : HasSpanningTreeWeights R C) : Fin m → ℝ :=
  fun i ↦ (m : ℝ) * Matrix.treeWeightSum (1 + Cᵀ) i / ∑ j : Fin m, Matrix.treeWeightSum (1 + Cᵀ) j

lemma rightPerronVec_def {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) :
    rightPerronVec R C hRC =
      fun i ↦ (m : ℝ) * Matrix.treeWeightSum (1 + Cᵀ) i /
        ∑ j : Fin m, Matrix.treeWeightSum (1 + Cᵀ) j :=
  by rfl

lemma rightPerronVec_nonneg {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) (i : Fin m) : 0 ≤ rightPerronVec R C hRC i := by
  obtain ⟨_, δ, hδ, hcol⟩ := exists_pow_col_pos_one_add_C_transpose hRC
  exact (existsUnique_stationary_of_pow_col_pos
    hRC.isStochasticMatrix_one_add_C_transpose hδ hcol).2.1 i

lemma sum_rightPerronVec {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) : ∑ i : Fin m, rightPerronVec R C hRC i = (m : ℝ) := by
  obtain ⟨_, δ, hδ, hcol⟩ := exists_pow_col_pos_one_add_C_transpose hRC
  exact (existsUnique_stationary_of_pow_col_pos
    hRC.isStochasticMatrix_one_add_C_transpose hδ hcol).2.2.1

lemma mulVec_rightPerronVec {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) :
    (1 + C) *ᵥ rightPerronVec R C hRC = rightPerronVec R C hRC := by
  obtain ⟨_, δ, hδ, hcol⟩ := exists_pow_col_pos_one_add_C_transpose hRC
  have hstat : rightPerronVec R C hRC ᵥ* (1 + Cᵀ) = rightPerronVec R C hRC :=
    (existsUnique_stationary_of_pow_col_pos
      hRC.isStochasticMatrix_one_add_C_transpose hδ hcol).2.2.2.1
  have hT_eq : (1 + Cᵀ : Matrix (Fin m) (Fin m) ℝ) = (1 + C)ᵀ := by
    ext i j; simp [Matrix.one_apply, eq_comm]
  rwa [hT_eq, Matrix.vecMul_transpose] at hstat

lemma rightPerronVec_eq_of_eigenvector {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) {v' : Fin m → ℝ}
    (hnn : ∀ i, 0 ≤ v' i) (hsum : ∑ i : Fin m, v' i = (m : ℝ)) (hstat : (1 + C) *ᵥ v' = v') :
    v' = rightPerronVec R C hRC := by
  obtain ⟨_, δ, hδ, hcol⟩ := exists_pow_col_pos_one_add_C_transpose hRC
  have hT_eq : (1 + Cᵀ : Matrix (Fin m) (Fin m) ℝ) = (1 + C)ᵀ := by
    ext i j; simp [Matrix.one_apply, eq_comm]
  have hstat' : v' ᵥ* (1 + Cᵀ) = v' := by rwa [hT_eq, Matrix.vecMul_transpose]
  exact (existsUnique_stationary_of_pow_col_pos
    hRC.isStochasticMatrix_one_add_C_transpose hδ hcol).2.2.2.2.2 v' hnn hsum hstat'

/-- **Lemma 3 (Right Perron eigenvector)**: Under Assumption 4 (`HasSpanningTreeWeights R C`),
$I + C$ admits a unique nonnegative right $1$-eigenvector $v$ satisfying $\sum_i v_i = m$. -/
theorem existsUnique_rightEigenvector_of_spanningTree {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) :
    ∃! v : Fin m → ℝ, (∀ i, 0 ≤ v i) ∧ ∑ i : Fin m, v i = (m : ℝ) ∧ (1 + C) *ᵥ v = v :=
  ⟨rightPerronVec R C hRC,
    ⟨rightPerronVec_nonneg hRC, sum_rightPerronVec hRC, mulVec_rightPerronVec hRC⟩,
    fun _v' ⟨h1, h2, h3⟩ ↦ rightPerronVec_eq_of_eigenvector hRC h1 h2 h3⟩

/-- Both `leftPerronVec` and `rightPerronVec` are strictly positive at any common root `r`. -/
theorem exists_commonRoot_pos_perronVec {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) :
    ∃ r : Fin m, HasDirectedSpanningTree R r ∧ HasDirectedSpanningTree C.transpose r ∧
      0 < leftPerronVec R C hRC r ∧ 0 < rightPerronVec R C hRC r := by
  have hRC' := hasSpanningTreeWeights_iff.mp hRC
  obtain ⟨r, htreeR, htreeC⟩ := hRC'.2.2.2.2.2.2
  obtain ⟨δR, hδR, hcolR⟩ := pow_apply_pos_of_spanningTree hRC'.1 hRC'.2.2.1 htreeR
  obtain ⟨δC, hδC, hcolC⟩ := pow_apply_pos_of_spanningTree
    (fun i j hij ↦ hRC'.2.1 j i hij.symm)
    (fun i ↦ by simpa [Matrix.transpose_apply] using hRC'.2.2.2.1 i) htreeC
  exact ⟨r, htreeR, htreeC,
    (existsUnique_stationary_of_pow_col_pos hRC.isStochasticMatrix_one_add_R hδR hcolR).2.2.2.2.1,
    (existsUnique_stationary_of_pow_col_pos
      hRC.isStochasticMatrix_one_add_C_transpose hδC hcolC).2.2.2.2.1⟩

/-- Strict positivity of the inner product $u^\top v$ via the common spanning-tree root. -/
theorem leftPerronVec_dotProduct_rightPerronVec_pos {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) :
    0 < leftPerronVec R C hRC ⬝ᵥ rightPerronVec R C hRC := by
  obtain ⟨r, _, _, hur, hvr⟩ := exists_commonRoot_pos_perronVec hRC
  exact Finset.sum_pos'
    (fun i _ ↦ mul_nonneg (leftPerronVec_nonneg hRC i) (rightPerronVec_nonneg hRC i))
    ⟨r, Finset.mem_univ r, mul_pos hur hvr⟩

/-- Deflated consensus matrix $\bar{R} = I + R - \frac{\mathbf{1} u^\top}{m}$. -/
def deflatedR {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) : Matrix (Fin m) (Fin m) ℝ :=
  (1 + R) - Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) ((m : ℝ)⁻¹ • leftPerronVec R C hRC)

lemma deflatedR_def {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) :
    deflatedR R C hRC =
      (1 + R) - Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) ((m : ℝ)⁻¹ • leftPerronVec R C hRC) :=
  by rfl

@[simp]
lemma deflatedR_apply {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (i j : Fin m) :
    deflatedR R C hRC i j = (1 + R) i j - (m : ℝ)⁻¹ * leftPerronVec R C hRC j := by
  simp [deflatedR_def, Matrix.vecMulVec_apply]

/-- Deflated gradient-tracking matrix $\bar{C} = I + C - \frac{v \mathbf{1}^\top}{m}$. -/
def deflatedC {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) : Matrix (Fin m) (Fin m) ℝ :=
  (1 + C) - Matrix.vecMulVec (rightPerronVec R C hRC) (fun _ ↦ (m : ℝ)⁻¹)

lemma deflatedC_def {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) :
    deflatedC R C hRC =
      (1 + C) - Matrix.vecMulVec (rightPerronVec R C hRC) (fun _ ↦ (m : ℝ)⁻¹) :=
  by rfl

@[simp]
lemma deflatedC_apply {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) (i j : Fin m) :
    deflatedC R C hRC i j = (1 + C) i j - rightPerronVec R C hRC i * (m : ℝ)⁻¹ := by
  simp [deflatedC_def, Matrix.vecMulVec_apply]

lemma deflatedR_mulVec_one {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) :
    deflatedR R C hRC *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hRC.pos_card.ne'
  ext i
  simp only [mulVec, dotProduct, deflatedR_apply, mul_one, Finset.sum_sub_distrib,
    Pi.zero_apply, ← Finset.mul_sum, sum_leftPerronVec hRC, inv_mul_cancel₀ hm_ne]
  linarith [hRC.isStochasticMatrix_one_add_R.row_sum i]

lemma leftPerronVec_vecMul_deflatedR {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) :
    leftPerronVec R C hRC ᵥ* deflatedR R C hRC = 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hRC.pos_card.ne'
  ext j
  have hstat := congrFun (leftPerronVec_vecMul hRC) j
  simp only [Matrix.vecMul, dotProduct, deflatedR_apply, mul_sub, Finset.sum_sub_distrib,
    Pi.zero_apply]
  have heq : ∑ i : Fin m, leftPerronVec R C hRC i * ((m : ℝ)⁻¹ * leftPerronVec R C hRC j) =
      leftPerronVec R C hRC j := by
    rw [← Finset.sum_mul, sum_leftPerronVec hRC, ← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul]
  rw [heq]
  simpa [Matrix.vecMul, dotProduct] using sub_eq_zero.mpr hstat

lemma deflatedC_mulVec_rightPerronVec {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) :
    deflatedC R C hRC *ᵥ rightPerronVec R C hRC = 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hRC.pos_card.ne'
  ext i
  have hstat := congrFun (mulVec_rightPerronVec hRC) i
  simp only [mulVec, dotProduct, deflatedC_apply, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply]
  have heq : ∑ j : Fin m, rightPerronVec R C hRC i * (m : ℝ)⁻¹ * rightPerronVec R C hRC j =
      rightPerronVec R C hRC i := by
    simp only [mul_assoc, ← Finset.mul_sum, sum_rightPerronVec hRC, inv_mul_cancel₀ hm_ne, mul_one]
  rw [heq]
  simpa [mulVec, dotProduct] using sub_eq_zero.mpr hstat

lemma one_vecMul_deflatedC {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) :
    (fun _ ↦ (1 : ℝ)) ᵥ* deflatedC R C hRC = 0 := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hRC.pos_card.ne'
  ext j
  have hcol : ∑ i : Fin m, (1 + C) i j = 1 := by
    have hrow := hRC.isStochasticMatrix_one_add_C_transpose.row_sum j
    have hcongr : ∑ y : Fin m, (1 + Cᵀ) j y = ∑ i : Fin m, (1 + C) i j :=
      Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.one_apply, eq_comm]
    linarith
  simp only [Matrix.vecMul, dotProduct, deflatedC_apply, one_mul, Finset.sum_sub_distrib,
    Pi.zero_apply, ← Finset.sum_mul, sum_rightPerronVec hRC, mul_inv_cancel₀ hm_ne]
  linarith

/-- Spectral radius (Gelfand radius) of $\bar{R}$ is strictly less than $1$. -/
theorem gelfandRadius_deflatedR_lt_one {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) :
    let _ : NormedRing (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedRing
    gelfandRadius ((deflatedR R C hRC).map Complex.ofReal) < 1 := by
  obtain ⟨_, δ, hδ, hcol⟩ := hRC.exists_pow_col_pos_one_add_R
  exact gelfandRadius_deflated_lt_one_of_pow_col_pos hRC.isStochasticMatrix_one_add_R hδ hcol
    (leftPerronVec_nonneg hRC) (sum_leftPerronVec hRC) (leftPerronVec_vecMul hRC)

/-- Spectral radius (Gelfand radius) of $\bar{C}$ is strictly less than $1$. -/
theorem gelfandRadius_deflatedC_lt_one {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) :
    let _ : NormedRing (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedRing
    gelfandRadius ((deflatedC R C hRC).map Complex.ofReal) < 1 := by
  let _ : NormedRing (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedRing
  change gelfandRadius ((deflatedC R C hRC).map Complex.ofReal) < 1
  obtain ⟨_, δ, hδ, hcol⟩ := exists_pow_col_pos_one_add_C_transpose hRC
  have hT_eq : (deflatedC R C hRC)ᵀ =
      (1 + Cᵀ) - Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) ((m : ℝ)⁻¹ • rightPerronVec R C hRC) := by
    ext i j; simp [deflatedC_apply, Matrix.vecMulVec_apply, Matrix.one_apply, eq_comm]; ring
  have hT_stat : rightPerronVec R C hRC ᵥ* (1 + Cᵀ) = rightPerronVec R C hRC := by
    have hT1C : (1 + Cᵀ : Matrix (Fin m) (Fin m) ℝ) = (1 + C)ᵀ := by
      ext i j; simp [Matrix.one_apply, eq_comm]
    rw [hT1C, Matrix.vecMul_transpose]
    exact mulVec_rightPerronVec hRC
  rw [← gelfandRadius_transpose_map_ofReal (deflatedC R C hRC), hT_eq]
  exact gelfandRadius_deflated_lt_one_of_pow_col_pos hRC.isStochasticMatrix_one_add_C_transpose
    hδ hcol (rightPerronVec_nonneg hRC) (sum_rightPerronVec hRC) hT_stat

end SpanningTreeLemma3

section LyapunovContraction

open scoped Matrix.Norms.L2Operator

/-- Discrete Lyapunov Gram matrix $\sum_{k=0}^\infty (B^\top)^k B^k$. -/
def lyapMatrix {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  ∑' k : ℕ, (Bᵀ) ^ k * B ^ k

lemma lyapMatrix_def {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    lyapMatrix B = ∑' k : ℕ, (Bᵀ) ^ k * B ^ k := by rfl

lemma summable_transpose_pow_mul_pow_of_gelfandRadius_lt_one {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (hB : let _ : NormedRing (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedRing
      gelfandRadius (B.map Complex.ofReal) < 1) :
    Summable fun k : ℕ ↦ (Bᵀ) ^ k * B ^ k := by
  let _ : NormedRing (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedRing
  have hg_lt1 : gelfandRadius (B.map Complex.ofReal) < 1 := hB
  have hg_nn : 0 ≤ gelfandRadius (B.map Complex.ofReal) := gelfandRadius_nonneg _
  set r : ℝ := (gelfandRadius (B.map Complex.ofReal) + 1) / 2
  have hr_def : r = (gelfandRadius (B.map Complex.ofReal) + 1) / 2 := rfl
  have hr_pos : 0 < r := by linarith
  have hr_lt : r < 1 := by linarith
  obtain ⟨K, hK_pos, hK⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (B.map Complex.ofReal)
    (by linarith : gelfandRadius (B.map Complex.ofReal) < r)
  refine Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦ ?_
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)).mul_left ((m : ℝ) * K ^ 2))
    fun k ↦ ?_
  have hentry (a b : Fin m) : |(B ^ k) a b| ≤ K * r ^ k := by
    calc |(B ^ k) a b| = ‖(((B ^ k) a b : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖((B.map Complex.ofReal) ^ k) a b‖ := by rw [map_ofReal_pow_eq, Matrix.map_apply]
      _ ≤ ‖(B.map Complex.ofReal) ^ k‖ := Matrix.norm_apply_le_linfty_opNorm _ a b
      _ ≤ K * r ^ k := hK k
  rw [← Matrix.transpose_pow, Matrix.mul_apply, Real.norm_eq_abs]
  calc |∑ l : Fin m, (B ^ k) l i * (B ^ k) l j|
      ≤ ∑ l : Fin m, |(B ^ k) l i| * |(B ^ k) l j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun l _ ↦ (abs_mul _ _).le)
    _ ≤ ∑ _l : Fin m, (K * r ^ k) * (K * r ^ k) :=
        Finset.sum_le_sum fun l _ ↦
          mul_le_mul (hentry l i) (hentry l j) (abs_nonneg _) (by positivity)
    _ = ((m : ℝ) * K ^ 2) * (r ^ 2) ^ k := by
        rw [← pow_mul, mul_comm 2 k, pow_mul]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma hasSum_inner_lyapMatrix {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hsum : Summable fun k : ℕ ↦ (Bᵀ) ^ k * B ^ k) (x : EuclideanSpace ℝ (Fin m)) :
    HasSum (fun k : ℕ ↦ ‖(B ^ k).toEuclideanLin x‖ ^ 2)
      ⟪x, (lyapMatrix B).toEuclideanLin x⟫_ℝ := by
  have hentry (i j : Fin m) :
      HasSum (fun k : ℕ ↦ ((Bᵀ) ^ k * B ^ k) i j) (lyapMatrix B i j) :=
    Pi.hasSum.mp (Pi.hasSum.mp hsum.hasSum i) j
  have hterm (k : ℕ) :
      ‖(B ^ k).toEuclideanLin x‖ ^ 2 =
        ∑ i : Fin m, ∑ j : Fin m, (x.ofLp i * x.ofLp j) * ((Bᵀ) ^ k * B ^ k) i j := by
    rw [← Matrix.inner_transpose_mul_self_toEuclideanLin (B ^ k) x, Matrix.transpose_pow]
    simp only [toEuclideanLin, toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have htarget :
      ⟪x, (lyapMatrix B).toEuclideanLin x⟫_ℝ =
        ∑ i : Fin m, ∑ j : Fin m, (x.ofLp i * x.ofLp j) * lyapMatrix B i j := by
    simp only [toEuclideanLin, toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hterm]
  rw [htarget]
  exact hasSum_sum fun i _ ↦ hasSum_sum fun j _ ↦ (hentry i j).mul_left (x.ofLp i * x.ofLp j)

lemma lyapMatrix_isHermitian {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hsum : Summable fun k : ℕ ↦ (Bᵀ) ^ k * B ^ k) : (lyapMatrix B).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext i j
  have hij := Pi.hasSum.mp (Pi.hasSum.mp hsum.hasSum i) j
  have hji := Pi.hasSum.mp (Pi.hasSum.mp hsum.hasSum j) i
  have heq (k : ℕ) : ((Bᵀ) ^ k * B ^ k) j i = ((Bᵀ) ^ k * B ^ k) i j := by
    have hsym : ((Bᵀ) ^ k * B ^ k)ᵀ = (Bᵀ) ^ k * B ^ k := by
      rw [Matrix.transpose_mul, Matrix.transpose_pow, Matrix.transpose_pow,
        Matrix.transpose_transpose]
    exact congrFun (congrFun hsym i) j
  simp_rw [heq] at hji
  exact hji.unique hij

lemma one_le_lyapMatrix_of_gelfandRadius_lt_one {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : let _ : NormedRing (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedRing
      gelfandRadius (B.map Complex.ofReal) < 1) :
    (1 : Matrix (Fin m) (Fin m) ℝ) ≤ lyapMatrix B := by
  have hsum := summable_transpose_pow_mul_pow_of_gelfandRadius_lt_one B hB
  rw [Matrix.le_iff_forall_inner_toEuclideanLin_le isHermitian_one (lyapMatrix_isHermitian hsum)]
  intro x
  have h0 : ⟪x, (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin x⟫_ℝ =
      ‖(B ^ 0).toEuclideanLin x‖ ^ 2 := by
    simp [toEuclideanLin, toLpLin_one]
  rw [h0]
  exact ((hasSum_inner_lyapMatrix hsum x).summable.le_tsum 0 (fun _ _ ↦ sq_nonneg _)).trans_eq
    (hasSum_inner_lyapMatrix hsum x).tsum_eq

lemma lyapMatrix_posDef_of_gelfandRadius_lt_one {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : let _ : NormedRing (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedRing
      gelfandRadius (B.map Complex.ofReal) < 1) :
    (lyapMatrix B).PosDef := by
  simpa only [add_sub_cancel] using Matrix.PosDef.one.add_posSemidef
    (Matrix.le_iff.mp (one_le_lyapMatrix_of_gelfandRadius_lt_one hB))

lemma weightedNorm_lyapMatrix_toEuclideanLin_sq {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : let _ : NormedRing (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedRing
      gelfandRadius (B.map Complex.ofReal) < 1)
    (x : EuclideanSpace ℝ (Fin m)) :
    Matrix.weightedNorm (lyapMatrix B) (B.toEuclideanLin x) ^ 2 =
      Matrix.weightedNorm (lyapMatrix B) x ^ 2 - ‖x‖ ^ 2 := by
  have hsum := summable_transpose_pow_mul_pow_of_gelfandRadius_lt_one B hB
  have hpd := lyapMatrix_posDef_of_gelfandRadius_lt_one hB
  rw [Matrix.weightedNorm_sq_of_posSemidef hpd.posSemidef,
    Matrix.weightedNorm_sq_of_posSemidef hpd.posSemidef]
  have h1 := hasSum_inner_lyapMatrix hsum x
  have h2 := hasSum_inner_lyapMatrix hsum (B.toEuclideanLin x)
  have hshift : (fun k : ℕ ↦ ‖(B ^ k).toEuclideanLin (B.toEuclideanLin x)‖ ^ 2) =
      fun k : ℕ ↦ ‖(B ^ (k + 1)).toEuclideanLin x‖ ^ 2 := by
    ext k; rw [← Matrix.mul_toEuclideanLin_apply, ← pow_succ]
  rw [hshift] at h2
  have hsplit := h1.summable.tsum_eq_zero_add
  have h0 : ‖(B ^ 0).toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by simp [toEuclideanLin, toLpLin_one]
  rw [h1.tsum_eq, h0] at hsplit
  rw [← h2.tsum_eq]; linarith

/-- Contraction rate $\rho(B) = 1 - \max(1/2, \sqrt{1 - 1/\|M\|_2})$ for `M = lyapMatrix B`. -/
def lyapContractRate {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  1 - max (1 / 2) (Real.sqrt (1 - 1 / ‖lyapMatrix B‖))

lemma lyapContractRate_def {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    lyapContractRate B = 1 - max (1 / 2) (Real.sqrt (1 - 1 / ‖lyapMatrix B‖)) := by rfl

lemma one_le_l2_opNorm_lyapMatrix {m : ℕ} [NeZero m] {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : let _ : NormedRing (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedRing
      gelfandRadius (B.map Complex.ofReal) < 1) :
    1 ≤ ‖lyapMatrix B‖ := by
  have h1 := Matrix.l2_opNorm_le_of_le Matrix.PosDef.one.posSemidef
    (one_le_lyapMatrix_of_gelfandRadius_lt_one hB)
  have hone : ‖(1 : Matrix (Fin m) (Fin m) ℝ)‖ = 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal_pos (fun _ ↦ zero_le_one)]; simp
  linarith

lemma lyapContractRate_mem_Ioo {m : ℕ} [NeZero m] {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : let _ : NormedRing (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedRing
      gelfandRadius (B.map Complex.ofReal) < 1) :
    lyapContractRate B ∈ Set.Ioo (0 : ℝ) 1 := by
  have hM : 1 ≤ ‖lyapMatrix B‖ := one_le_l2_opNorm_lyapMatrix hB
  have hinv_pos : 0 < 1 / ‖lyapMatrix B‖ := div_pos zero_lt_one (zero_lt_one.trans_le hM)
  have hinv_le : 1 / ‖lyapMatrix B‖ ≤ 1 := div_le_one_of_le₀ hM (zero_le_one.trans hM)
  have hsqrt_lt : Real.sqrt (1 - 1 / ‖lyapMatrix B‖) < 1 := by
    rw [Real.sqrt_lt' zero_lt_one, one_pow]; linarith
  have hmax_ge : 1 / 2 ≤ max (1 / 2) (Real.sqrt (1 - 1 / ‖lyapMatrix B‖)) := le_max_left _ _
  have hmax_lt : max (1 / 2) (Real.sqrt (1 - 1 / ‖lyapMatrix B‖)) < 1 :=
    max_lt (by norm_num) hsqrt_lt
  rw [lyapContractRate_def]
  exact ⟨by linarith, by linarith⟩

lemma weightedNorm_lyapMatrix_toEuclideanLin_le {m : ℕ} [NeZero m] {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : let _ : NormedRing (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedRing
      gelfandRadius (B.map Complex.ofReal) < 1)
    (x : EuclideanSpace ℝ (Fin m)) :
    Matrix.weightedNorm (lyapMatrix B) (B.toEuclideanLin x) ≤
      (1 - lyapContractRate B) * Matrix.weightedNorm (lyapMatrix B) x := by
  have hpd := lyapMatrix_posDef_of_gelfandRadius_lt_one hB
  have hM : 1 ≤ ‖lyapMatrix B‖ := one_le_l2_opNorm_lyapMatrix hB
  have hM_pos : 0 < ‖lyapMatrix B‖ := zero_lt_one.trans_le hM
  have hup := Matrix.weightedNorm_sq_le_l2_opNorm_mul_norm_sq hpd.posSemidef x
  have hlow : (1 / ‖lyapMatrix B‖) * Matrix.weightedNorm (lyapMatrix B) x ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [one_div, mul_comm, ← div_eq_mul_inv, div_le_iff₀ hM_pos]; linarith
  have hsq : Matrix.weightedNorm (lyapMatrix B) (B.toEuclideanLin x) ^ 2 ≤
      (1 - 1 / ‖lyapMatrix B‖) * Matrix.weightedNorm (lyapMatrix B) x ^ 2 := by
    rw [weightedNorm_lyapMatrix_toEuclideanLin_sq hB x]; linarith
  have h1sub_nn : 0 ≤ 1 - 1 / ‖lyapMatrix B‖ := by
    have : 1 / ‖lyapMatrix B‖ ≤ 1 := div_le_one_of_le₀ hM hM_pos.le
    linarith
  have hrate_eq : 1 - lyapContractRate B = max (1 / 2) (Real.sqrt (1 - 1 / ‖lyapMatrix B‖)) := by
    rw [lyapContractRate_def]; ring
  have hrate_le : 1 - 1 / ‖lyapMatrix B‖ ≤ (1 - lyapContractRate B) ^ 2 := by
    conv_lhs => rw [← Real.sq_sqrt h1sub_nn]
    rw [hrate_eq]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
  have hsq2 : Matrix.weightedNorm (lyapMatrix B) (B.toEuclideanLin x) ^ 2 ≤
      ((1 - lyapContractRate B) * Matrix.weightedNorm (lyapMatrix B) x) ^ 2 := by
    rw [mul_pow]; exact hsq.trans (mul_le_mul_of_nonneg_right hrate_le (sq_nonneg _))
  have h1r_nn : 0 ≤ 1 - lyapContractRate B := sub_nonneg.mpr (lyapContractRate_mem_Ioo hB).2.le
  exact (sq_le_sq₀ (Matrix.weightedNorm_nonneg _ _)
    (mul_nonneg h1r_nn (Matrix.weightedNorm_nonneg _ _))).mp hsq2

/-- Discrete Lyapunov Gram matrix $P_R = \sum_{k \ge 0} (\bar{R}^\top)^k \bar{R}^k$. -/
def lyapR {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) : Matrix (Fin m) (Fin m) ℝ :=
  lyapMatrix (deflatedR R C hRC)

lemma lyapR_def {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ) (hRC : HasSpanningTreeWeights R C) :
    lyapR R C hRC = lyapMatrix (deflatedR R C hRC) := by rfl

/-- Discrete Lyapunov Gram matrix $P_C = \sum_{k \ge 0} (\bar{C}^\top)^k \bar{C}^k$. -/
def lyapC {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) : Matrix (Fin m) (Fin m) ℝ :=
  lyapMatrix (deflatedC R C hRC)

lemma lyapC_def {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ) (hRC : HasSpanningTreeWeights R C) :
    lyapC R C hRC = lyapMatrix (deflatedC R C hRC) := by rfl

lemma one_le_lyapR {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) : (1 : Matrix (Fin m) (Fin m) ℝ) ≤ lyapR R C hRC :=
  one_le_lyapMatrix_of_gelfandRadius_lt_one (gelfandRadius_deflatedR_lt_one hRC)

lemma one_le_lyapC {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) : (1 : Matrix (Fin m) (Fin m) ℝ) ≤ lyapC R C hRC :=
  one_le_lyapMatrix_of_gelfandRadius_lt_one (gelfandRadius_deflatedC_lt_one hRC)

lemma lyapR_posDef {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) : (lyapR R C hRC).PosDef :=
  lyapMatrix_posDef_of_gelfandRadius_lt_one (gelfandRadius_deflatedR_lt_one hRC)

lemma lyapC_posDef {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) : (lyapC R C hRC).PosDef :=
  lyapMatrix_posDef_of_gelfandRadius_lt_one (gelfandRadius_deflatedC_lt_one hRC)

/-- Contraction gap $\rho_R \in (0, 1)$ satisfying $\|\bar{R}\|_R \le 1 - \rho_R$. -/
def rhoR {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) : ℝ :=
  lyapContractRate (deflatedR R C hRC)

lemma rhoR_def {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ) (hRC : HasSpanningTreeWeights R C) :
    rhoR R C hRC = lyapContractRate (deflatedR R C hRC) := by rfl

/-- Contraction gap $\rho_C \in (0, 1)$ satisfying $\|\bar{C}\|_C \le 1 - \rho_C$. -/
def rhoC {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) : ℝ :=
  lyapContractRate (deflatedC R C hRC)

lemma rhoC_def {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ) (hRC : HasSpanningTreeWeights R C) :
    rhoC R C hRC = lyapContractRate (deflatedC R C hRC) := by rfl

lemma rhoR_mem_Ioo {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) : rhoR R C hRC ∈ Set.Ioo (0 : ℝ) 1 := by
  have : NeZero m := ⟨hRC.pos_card.ne'⟩
  exact lyapContractRate_mem_Ioo (gelfandRadius_deflatedR_lt_one hRC)

lemma rhoC_mem_Ioo {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) : rhoC R C hRC ∈ Set.Ioo (0 : ℝ) 1 := by
  have : NeZero m := ⟨hRC.pos_card.ne'⟩
  exact lyapContractRate_mem_Ioo (gelfandRadius_deflatedC_lt_one hRC)

theorem weightedNorm_deflatedR_le {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) (x : EuclideanSpace ℝ (Fin m)) :
    Matrix.weightedNorm (lyapR R C hRC) ((deflatedR R C hRC).toEuclideanLin x) ≤
      (1 - rhoR R C hRC) * Matrix.weightedNorm (lyapR R C hRC) x := by
  have : NeZero m := ⟨hRC.pos_card.ne'⟩
  exact weightedNorm_lyapMatrix_toEuclideanLin_le (gelfandRadius_deflatedR_lt_one hRC) x

theorem weightedNorm_deflatedC_le {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) (x : EuclideanSpace ℝ (Fin m)) :
    Matrix.weightedNorm (lyapC R C hRC) ((deflatedC R C hRC).toEuclideanLin x) ≤
      (1 - rhoC R C hRC) * Matrix.weightedNorm (lyapC R C hRC) x := by
  have : NeZero m := ⟨hRC.pos_card.ne'⟩
  exact weightedNorm_lyapMatrix_toEuclideanLin_le (gelfandRadius_deflatedC_lt_one hRC) x

/-- Norm-equivalence constant $\delta_{R,2} = \sqrt{\|P_R\|_2} \ge 1$. -/
def deltaR2 {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) : ℝ := Real.sqrt ‖lyapR R C hRC‖

lemma deltaR2_def {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ) (hRC : HasSpanningTreeWeights R C) :
    deltaR2 R C hRC = Real.sqrt ‖lyapR R C hRC‖ := by rfl

/-- Norm-equivalence constant $\delta_{2,R} = \sqrt{\Delta(P_R, I)} \ge 1$. -/
def delta2R {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) : ℝ := Real.sqrt (Matrix.metricDist (lyapR R C hRC) 1)

lemma delta2R_def {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ) (hRC : HasSpanningTreeWeights R C) :
    delta2R R C hRC = Real.sqrt (Matrix.metricDist (lyapR R C hRC) 1) := by rfl

/-- Norm-equivalence constant $\delta_{C,2} = \sqrt{\|P_C\|_2} \ge 1$. -/
def deltaC2 {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) : ℝ := Real.sqrt ‖lyapC R C hRC‖

lemma deltaC2_def {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ) (hRC : HasSpanningTreeWeights R C) :
    deltaC2 R C hRC = Real.sqrt ‖lyapC R C hRC‖ := by rfl

/-- Norm-equivalence constant $\delta_{2,C} = \sqrt{\Delta(P_C, I)} \ge 1$. -/
def delta2C {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) : ℝ := Real.sqrt (Matrix.metricDist (lyapC R C hRC) 1)

lemma delta2C_def {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ) (hRC : HasSpanningTreeWeights R C) :
    delta2C R C hRC = Real.sqrt (Matrix.metricDist (lyapC R C hRC) 1) := by rfl

/-- Norm-equivalence constant $\delta_{R,C} = \sqrt{\Delta(P_C, P_R)} \ge 1$. -/
def deltaRC {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ)
    (hRC : HasSpanningTreeWeights R C) : ℝ :=
  Real.sqrt (Matrix.metricDist (lyapC R C hRC) (lyapR R C hRC))

lemma deltaRC_def {m : ℕ} (R C : Matrix (Fin m) (Fin m) ℝ) (hRC : HasSpanningTreeWeights R C) :
    deltaRC R C hRC = Real.sqrt (Matrix.metricDist (lyapC R C hRC) (lyapR R C hRC)) := by rfl

lemma deltaR2_pos {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) : 0 < deltaR2 R C hRC := by
  have : NeZero m := ⟨hRC.pos_card.ne'⟩
  exact Real.sqrt_pos.mpr
    (zero_lt_one.trans_le (one_le_l2_opNorm_lyapMatrix (gelfandRadius_deflatedR_lt_one hRC)))

lemma delta2R_pos {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) : 0 < delta2R R C hRC :=
  Real.sqrt_pos.mpr (Matrix.metricDist_pos (lyapR_posDef hRC) Matrix.PosDef.one)

lemma deltaC2_pos {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) : 0 < deltaC2 R C hRC := by
  have : NeZero m := ⟨hRC.pos_card.ne'⟩
  exact Real.sqrt_pos.mpr
    (zero_lt_one.trans_le (one_le_l2_opNorm_lyapMatrix (gelfandRadius_deflatedC_lt_one hRC)))

lemma delta2C_pos {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) : 0 < delta2C R C hRC :=
  Real.sqrt_pos.mpr (Matrix.metricDist_pos (lyapC_posDef hRC) Matrix.PosDef.one)

lemma deltaRC_pos {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) : 0 < deltaRC R C hRC :=
  Real.sqrt_pos.mpr (Matrix.metricDist_pos (lyapC_posDef hRC) (lyapR_posDef hRC))

lemma weightedNorm_lyapR_le {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) (x : EuclideanSpace ℝ (Fin m)) :
    Matrix.weightedNorm (lyapR R C hRC) x ≤ deltaR2 R C hRC * ‖x‖ := by
  have hsq := Matrix.weightedNorm_sq_le_l2_opNorm_mul_norm_sq (lyapR_posDef hRC).posSemidef x
  rw [deltaR2_def]
  rw [← Real.sq_sqrt (norm_nonneg _), ← mul_pow] at hsq
  exact (sq_le_sq₀ (Matrix.weightedNorm_nonneg _ _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mp hsq

lemma norm_le_weightedNorm_lyapR {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) (x : EuclideanSpace ℝ (Fin m)) :
    ‖x‖ ≤ delta2R R C hRC * Matrix.weightedNorm (lyapR R C hRC) x := by
  have hsq := Matrix.weightedNorm_sq_le_metricDist_mul (lyapR_posDef hRC) Matrix.PosDef.one x
  rw [Matrix.weightedNorm_one] at hsq
  rw [delta2R_def]
  rw [← Real.sq_sqrt (Matrix.metricDist_pos (lyapR_posDef hRC) Matrix.PosDef.one).le,
    ← mul_pow] at hsq
  exact (sq_le_sq₀ (norm_nonneg x)
    (mul_nonneg (Real.sqrt_nonneg _) (Matrix.weightedNorm_nonneg _ _))).mp hsq

lemma weightedNorm_lyapC_le {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) (x : EuclideanSpace ℝ (Fin m)) :
    Matrix.weightedNorm (lyapC R C hRC) x ≤ deltaC2 R C hRC * ‖x‖ := by
  have hsq := Matrix.weightedNorm_sq_le_l2_opNorm_mul_norm_sq (lyapC_posDef hRC).posSemidef x
  rw [deltaC2_def]
  rw [← Real.sq_sqrt (norm_nonneg _), ← mul_pow] at hsq
  exact (sq_le_sq₀ (Matrix.weightedNorm_nonneg _ _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mp hsq

lemma norm_le_weightedNorm_lyapC {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) (x : EuclideanSpace ℝ (Fin m)) :
    ‖x‖ ≤ delta2C R C hRC * Matrix.weightedNorm (lyapC R C hRC) x := by
  have hsq := Matrix.weightedNorm_sq_le_metricDist_mul (lyapC_posDef hRC) Matrix.PosDef.one x
  rw [Matrix.weightedNorm_one] at hsq
  rw [delta2C_def]
  rw [← Real.sq_sqrt (Matrix.metricDist_pos (lyapC_posDef hRC) Matrix.PosDef.one).le,
    ← mul_pow] at hsq
  exact (sq_le_sq₀ (norm_nonneg x)
    (mul_nonneg (Real.sqrt_nonneg _) (Matrix.weightedNorm_nonneg _ _))).mp hsq

lemma weightedNorm_lyapR_le_lyapC {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) (x : EuclideanSpace ℝ (Fin m)) :
    Matrix.weightedNorm (lyapR R C hRC) x ≤
      deltaRC R C hRC * Matrix.weightedNorm (lyapC R C hRC) x := by
  have hsq := Matrix.weightedNorm_sq_le_metricDist_mul (lyapC_posDef hRC) (lyapR_posDef hRC) x
  rw [deltaRC_def]
  rw [← Real.sq_sqrt (Matrix.metricDist_pos (lyapC_posDef hRC) (lyapR_posDef hRC)).le,
    ← mul_pow] at hsq
  exact (sq_le_sq₀ (Matrix.weightedNorm_nonneg _ _)
    (mul_nonneg (Real.sqrt_nonneg _) (Matrix.weightedNorm_nonneg _ _))).mp hsq

lemma matrixVecNorm_weightedNorm_add_le {m d : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) (W₁ W₂ : Matrix (Fin m) (Fin d) ℝ) :
    matrixVecNorm (fun v ↦ Matrix.weightedNorm M (WithLp.toLp 2 v)) (W₁ + W₂) ≤
      matrixVecNorm (fun v ↦ Matrix.weightedNorm M (WithLp.toLp 2 v)) W₁ +
        matrixVecNorm (fun v ↦ Matrix.weightedNorm M (WithLp.toLp 2 v)) W₂ := by
  let a : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun ℓ ↦
    Matrix.weightedNorm M (WithLp.toLp 2 fun i ↦ W₁ i ℓ)
  let b : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun ℓ ↦
    Matrix.weightedNorm M (WithLp.toLp 2 fun i ↦ W₂ i ℓ)
  have hsq_le :
      ∑ ℓ : Fin d, (Matrix.weightedNorm M (WithLp.toLp 2 fun i ↦ (W₁ + W₂) i ℓ)) ^ 2 ≤
        ‖a + b‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    have hadd : (WithLp.toLp 2 fun i ↦ (W₁ + W₂) i ℓ) =
        (WithLp.toLp 2 fun i ↦ W₁ i ℓ) + (WithLp.toLp 2 fun i ↦ W₂ i ℓ) := by ext i; simp
    have htri := hadd ▸ Matrix.weightedNorm_add_le_of_posSemidef hM
      (WithLp.toLp 2 fun i ↦ W₁ i ℓ) (WithLp.toLp 2 fun i ↦ W₂ i ℓ)
    have hrhs : ‖(a + b).ofLp ℓ‖ = Matrix.weightedNorm M (WithLp.toLp 2 fun i ↦ W₁ i ℓ) +
        Matrix.weightedNorm M (WithLp.toLp 2 fun i ↦ W₂ i ℓ) := by
      simp [a, b, Real.norm_of_nonneg (add_nonneg (Matrix.weightedNorm_nonneg _ _)
        (Matrix.weightedNorm_nonneg _ _))]
    rw [hrhs]
    exact pow_le_pow_left₀ (Matrix.weightedNorm_nonneg _ _) htri 2
  have ha : ‖a‖ = matrixVecNorm (fun v ↦ Matrix.weightedNorm M (WithLp.toLp 2 v)) W₁ := by
    rw [matrixVecNorm_def, EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp [a, Real.norm_of_nonneg (Matrix.weightedNorm_nonneg _ _)]
  have hb : ‖b‖ = matrixVecNorm (fun v ↦ Matrix.weightedNorm M (WithLp.toLp 2 v)) W₂ := by
    rw [matrixVecNorm_def, EuclideanSpace.norm_eq]
    congr 1; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    simp [b, Real.norm_of_nonneg (Matrix.weightedNorm_nonneg _ _)]
  rw [matrixVecNorm_def]
  exact (Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hsq_le⟩).trans
    ((norm_add_le a b).trans_eq (by rw [ha, hb]))

lemma matrixVecNorm_weightedNorm_smul {m d : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (c : ℝ) (W : Matrix (Fin m) (Fin d) ℝ) :
    matrixVecNorm (fun v ↦ Matrix.weightedNorm M (WithLp.toLp 2 v)) (c • W) =
      |c| * matrixVecNorm (fun v ↦ Matrix.weightedNorm M (WithLp.toLp 2 v)) W := by
  rw [matrixVecNorm_def, matrixVecNorm_def]
  have hcol (ℓ : Fin d) :
      Matrix.weightedNorm M (WithLp.toLp 2 fun i ↦ (c • W) i ℓ) =
        |c| * Matrix.weightedNorm M (WithLp.toLp 2 fun i ↦ W i ℓ) := by
    have hsm : (WithLp.toLp 2 fun i ↦ (c • W) i ℓ) = c • WithLp.toLp 2 fun i ↦ W i ℓ := by
      ext i; simp
    rw [hsm, Matrix.weightedNorm_smul]
  simp_rw [hcol, mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    abs_abs]

lemma matrixVecNorm_weightedNorm_mul_le {m d : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) (A : Matrix (Fin m) (Fin m) ℝ) (W : Matrix (Fin m) (Fin d) ℝ) :
    matrixVecNorm (fun v ↦ Matrix.weightedNorm M (WithLp.toLp 2 v)) (A * W) ≤
      Matrix.singleMetricStretching hM.posSemidef.choleskyLower A *
        matrixVecNorm (fun v ↦ Matrix.weightedNorm M (WithLp.toLp 2 v)) W := by
  set L := hM.posSemidef.choleskyLower
  have hLT : Lᵀ * L = M := hM.posSemidef.transpose_choleskyLower_mul_self
  have hLu : IsUnit L := Matrix.isUnit_choleskyLower_of_posDef hM
  have hcol (ℓ : Fin d) :
      Matrix.weightedNorm M (WithLp.toLp 2 fun i ↦ (A * W) i ℓ) ≤
        Matrix.stretchingFactor L L A * Matrix.weightedNorm M (WithLp.toLp 2 fun i ↦ W i ℓ) := by
    have hlin : (WithLp.toLp 2 fun i ↦ (A * W) i ℓ) =
        A.toEuclideanLin (WithLp.toLp 2 fun i ↦ W i ℓ) := by
      ext i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mul_apply, mulVec, dotProduct]
    rw [hlin]
    exact Matrix.weightedNorm_toEuclideanLin_le_stretchingFactor_mul hLT hLT hLu A _
  rw [← Matrix.stretchingFactor_self, matrixVecNorm_def, matrixVecNorm_def,
    ← Real.sqrt_sq (Matrix.stretchingFactor_nonneg L L A), ← Real.sqrt_mul (sq_nonneg _),
    Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun ℓ _ ↦ ?_)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (Matrix.weightedNorm_nonneg _ _) (hcol ℓ) 2

private lemma sum_euclidean_norm_sq_swap {m d : ℕ} (θ : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin m, ‖θ i‖ ^ 2 =
      ∑ ℓ : Fin d, ‖(WithLp.toLp 2 fun i ↦ (θ i).ofLp ℓ : EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_comm

lemma matrixVecNorm_weightedNorm_sq_le_sq_mul_sum_sq {m d : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    {c : ℝ} (hle : ∀ x : EuclideanSpace ℝ (Fin m), Matrix.weightedNorm M x ≤ c * ‖x‖)
    (θ : Fin m → EuclideanSpace ℝ (Fin d)) :
    matrixVecNorm (fun v ↦ Matrix.weightedNorm M (WithLp.toLp 2 v))
        (Matrix.of fun i ℓ ↦ (θ i).ofLp ℓ) ^ 2 ≤
      c ^ 2 * ∑ i : Fin m, ‖θ i‖ ^ 2 := by
  rw [matrixVecNorm_sq, sum_euclidean_norm_sq_swap, Finset.mul_sum]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (Matrix.weightedNorm_nonneg _ _) (hle _) 2

lemma sum_sq_le_sq_mul_matrixVecNorm_weightedNorm_sq {m d : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    {c : ℝ} (hle : ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ c * Matrix.weightedNorm M x)
    (θ : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin m, ‖θ i‖ ^ 2 ≤
      c ^ 2 * matrixVecNorm (fun v ↦ Matrix.weightedNorm M (WithLp.toLp 2 v))
        (Matrix.of fun i ℓ ↦ (θ i).ofLp ℓ) ^ 2 := by
  rw [matrixVecNorm_sq, sum_euclidean_norm_sq_swap, Finset.mul_sum]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hle _) 2

lemma matrixVecNorm_lyapR_le_deltaRC_mul_lyapC {m d : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) (W : Matrix (Fin m) (Fin d) ℝ) :
    matrixVecNorm (fun v ↦ Matrix.weightedNorm (lyapR R C hRC) (WithLp.toLp 2 v)) W ≤
      deltaRC R C hRC *
        matrixVecNorm (fun v ↦ Matrix.weightedNorm (lyapC R C hRC) (WithLp.toLp 2 v)) W := by
  rw [matrixVecNorm_def, matrixVecNorm_def,
    ← Real.sqrt_sq (deltaRC_pos hRC).le, ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun ℓ _ ↦ ?_)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (Matrix.weightedNorm_nonneg _ _) (weightedNorm_lyapR_le_lyapC hRC _) 2

end LyapunovContraction

section EigenvectorTrackerLemma4

/-- Positivity of diagonal entries $[z_t^i]_i > 0$ of the eigenvector tracker for all $t, i$. -/
theorem eigenvectorTracker_diag_pos {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) (t : ℕ) (i : Fin m) :
    0 < eigenvectorTracker R t i i := by
  rw [eigenvectorTracker_eq_pow]
  have hnn := hRC.isStochasticMatrix_one_add_R.nonneg
  have hdiag := hRC.one_add_R_diag_pos i
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (hnn i k) (pow_apply_nonneg hnn t k i))
      ⟨i, Finset.mem_univ i, mul_pos hdiag ih⟩

/-- **Lemma 4**: Under Assumption 4 (`HasSpanningTreeWeights R C`) and positivity of the normalized
left Perron eigenvector (`HasPositiveLeftEigenvector R`), $(m [z_t^i]_i)^{-1}$ converges
geometrically to $u_i^{-1}$. -/
theorem lemma4_eigenvectorTracker_inv_bound {m : ℕ} {R C : Matrix (Fin m) (Fin m) ℝ}
    (hRC : HasSpanningTreeWeights R C) (hPos : HasPositiveLeftEigenvector R) :
    (∀ i : Fin m, 0 < leftPerronVec R C hRC i) ∧
      ∃ C_z > 0, ∃ P_z ∈ Set.Ioo (0 : ℝ) 1, ∀ (i : Fin m) (t : ℕ),
        |((m : ℝ) * eigenvectorTracker R t i i)⁻¹ - (leftPerronVec R C hRC i)⁻¹| ≤
          C_z * P_z ^ t := by
  let _ : NormedRing (Matrix (Fin m) (Fin m) ℂ) := Matrix.linftyOpNormedRing
  have hm : 0 < m := hRC.pos_card
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set u := leftPerronVec R C hRC
  have hu_pos : ∀ i : Fin m, 0 < u i := leftPerronVec_pos_of_hasPositiveLeftEigenvector hRC hPos
  have hu_sum : ∑ i : Fin m, u i = (m : ℝ) := sum_leftPerronVec hRC
  have hu_stat : u ᵥ* (1 + R) = u := leftPerronVec_vecMul hRC
  set B := deflatedR R C hRC
  have hg_lt1 : gelfandRadius (B.map Complex.ofReal) < 1 := gelfandRadius_deflatedR_lt_one hRC
  have hg_nn : 0 ≤ gelfandRadius (B.map Complex.ofReal) := gelfandRadius_nonneg _
  set P_z : ℝ := (gelfandRadius (B.map Complex.ofReal) + 1) / 2
  have hP_def : P_z = (gelfandRadius (B.map Complex.ofReal) + 1) / 2 := rfl
  have hP_pos : 0 < P_z := by linarith
  have hP_lt : P_z < 1 := by linarith
  obtain ⟨K, hK_pos, hK⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (B.map Complex.ofReal)
    (by linarith : gelfandRadius (B.map Complex.ofReal) < P_z)
  have hπ_sum : ∑ i : Fin m, ((m : ℝ)⁻¹ • u) i = 1 := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hu_sum, inv_mul_cancel₀ hm_pos.ne']
  have hπ_stat : ((m : ℝ)⁻¹ • u) ᵥ* (1 + R) = (m : ℝ)⁻¹ • u := by
    simp only [Matrix.smul_vecMul, hu_stat]
  have hdiff_pow (i : Fin m) (t : ℕ) (ht : 1 ≤ t) :
      |(m : ℝ) * eigenvectorTracker R t i i - u i| ≤ ((m : ℝ) * K) * P_z ^ t := by
    rw [eigenvectorTracker_eq_pow]
    have hpow := pow_sub_vecMulVec_eq hRC.isStochasticMatrix_one_add_R hπ_sum hπ_stat ht
    have hsub : (m : ℝ) * ((1 + R) ^ t) i i - u i = (m : ℝ) * (B ^ t) i i := by
      have hB_eq : B ^ t = ((1 + R) ^ t - Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) ((m : ℝ)⁻¹ • u)) := by
        simpa [B, deflatedR_def] using hpow
      rw [hB_eq, Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        one_mul, mul_sub, mul_inv_cancel_left₀ hm_pos.ne']
    have hBi : |(B ^ t) i i| ≤ K * P_z ^ t := by
      calc |(B ^ t) i i| = ‖(((B ^ t) i i : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
        _ = ‖((B.map Complex.ofReal) ^ t) i i‖ := by rw [map_ofReal_pow_eq, Matrix.map_apply]
        _ ≤ ‖(B.map Complex.ofReal) ^ t‖ := Matrix.norm_apply_le_linfty_opNorm _ i i
        _ ≤ K * P_z ^ t := hK t
    rw [hsub, abs_mul, abs_of_nonneg hm_pos.le]
    exact (mul_le_mul_of_nonneg_left hBi hm_pos.le).trans_eq (by ring)
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let u_min : ℝ := Finset.univ.inf' Finset.univ_nonempty u
  have hu_min_pos : 0 < u_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hu_pos i
  have hu_min_le : ∀ i : Fin m, u_min ≤ u i := fun i ↦ Finset.inf'_le u (Finset.mem_univ i)
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ t ≥ T₀, ((m : ℝ) * K) * P_z ^ t ≤ u_min / 2 := by
    have hlim : Tendsto (fun t : ℕ ↦ ((m : ℝ) * K) * P_z ^ t) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hP_pos.le hP_lt).const_mul ((m : ℝ) * K)
    obtain ⟨T, hT⟩ := (hlim.eventually (gt_mem_nhds (half_pos hu_min_pos))).exists_forall_of_atTop
    exact ⟨max T 1, le_max_right _ _, fun t ht ↦ (hT t ((le_max_left _ _).trans ht)).le⟩
  let C_tail : ℝ := 2 * ((m : ℝ) * K) / u_min ^ 2
  let C_init : ℝ := ∑ t ∈ Finset.range T₀, ∑ i : Fin m,
    |((m : ℝ) * eigenvectorTracker R t i i)⁻¹ - (u i)⁻¹| / P_z ^ t
  let C_z : ℝ := max C_tail (C_init + 1)
  have hC_init_nn : 0 ≤ C_init := Finset.sum_nonneg fun t _ ↦
    Finset.sum_nonneg fun i _ ↦ div_nonneg (abs_nonneg _) (pow_nonneg hP_pos.le t)
  refine ⟨hu_pos, C_z, lt_of_lt_of_le (by linarith) (le_max_right _ _), P_z, ⟨hP_pos, hP_lt⟩,
    fun i t ↦ ?_⟩
  by_cases ht : T₀ ≤ t
  · have hdiff := hdiff_pow i t (hT₀.1.trans ht)
    have hm_z_ge : u_min / 2 ≤ (m : ℝ) * eigenvectorTracker R t i i := by
      linarith [(abs_le.mp (hdiff.trans (hT₀.2 t ht))).1, hu_min_le i]
    have hm_z_pos : 0 < (m : ℝ) * eigenvectorTracker R t i i :=
      mul_pos hm_pos (eigenvectorTracker_diag_pos hRC t i)
    have hinv_eq :
        |((m : ℝ) * eigenvectorTracker R t i i)⁻¹ - (u i)⁻¹| =
          |(m : ℝ) * eigenvectorTracker R t i i - u i| /
            ((m : ℝ) * eigenvectorTracker R t i i * u i) := by
      rw [inv_sub_inv hm_z_pos.ne' (hu_pos i).ne', abs_div, abs_sub_comm,
        abs_of_pos (mul_pos hm_z_pos (hu_pos i))]
    have hden_ge : u_min ^ 2 / 2 ≤ (m : ℝ) * eigenvectorTracker R t i i * u i := by
      linarith [mul_le_mul hm_z_ge (hu_min_le i) hu_min_pos.le hm_z_pos.le]
    rw [hinv_eq]
    calc |(m : ℝ) * eigenvectorTracker R t i i - u i| / ((m : ℝ) * eigenvectorTracker R t i i * u i)
        ≤ (((m : ℝ) * K) * P_z ^ t) / (u_min ^ 2 / 2) :=
          div_le_div₀ (by positivity) hdiff (by positivity) hden_ge
      _ = C_tail * P_z ^ t := by simp only [C_tail]; ring
      _ ≤ C_z * P_z ^ t := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hP_pos.le t)
  · have hinner_le :
        |((m : ℝ) * eigenvectorTracker R t i i)⁻¹ - (u i)⁻¹| / P_z ^ t ≤
          ∑ j : Fin m, |((m : ℝ) * eigenvectorTracker R t j j)⁻¹ - (u j)⁻¹| / P_z ^ t :=
      Finset.single_le_sum
        (f := fun j : Fin m ↦ |((m : ℝ) * eigenvectorTracker R t j j)⁻¹ - (u j)⁻¹| / P_z ^ t)
        (fun j _ ↦ div_nonneg (abs_nonneg _) (pow_nonneg hP_pos.le t))
        (Finset.mem_univ i)
    have houter_le :
        ∑ j : Fin m, |((m : ℝ) * eigenvectorTracker R t j j)⁻¹ - (u j)⁻¹| / P_z ^ t ≤ C_init :=
      Finset.single_le_sum
        (f := fun s : ℕ ↦ ∑ j : Fin m,
          |((m : ℝ) * eigenvectorTracker R s j j)⁻¹ - (u j)⁻¹| / P_z ^ s)
        (fun s _ ↦ Finset.sum_nonneg fun j _ ↦ div_nonneg (abs_nonneg _) (pow_nonneg hP_pos.le s))
        (Finset.mem_range.mpr (not_le.mp ht))
    exact (div_le_iff₀ (pow_pos hP_pos t)).mp
      ((hinner_le.trans houter_le).trans (by linarith [le_max_right C_tail (C_init + 1)]))

end EigenvectorTrackerLemma4

section Erratum1Counterexample

private def erratum1R : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![(-1 / 2 : ℝ), 1 / 2, 0], ![1 / 2, -1 / 2, 0], ![1 / 4, 1 / 4, -1 / 2]]

private lemma erratum1_hasSpanningTreeWeights :
    HasSpanningTreeWeights erratum1R erratum1Rᵀ := by
  rw [hasSpanningTreeWeights_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨0, ?_, ?_⟩⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [erratum1R]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [erratum1R]
  · intro i; fin_cases i <;> simp [erratum1R] <;> norm_num
  · intro i; fin_cases i <;> simp [erratum1R] <;> norm_num
  · intro i; (fin_cases i <;> simp [erratum1R, Fin.sum_univ_three]) <;> norm_num
  · intro i; (fin_cases i <;> simp [erratum1R, Fin.sum_univ_three]) <;> norm_num
  · rw [hasDirectedSpanningTree_iff]; intro i; fin_cases i
    · exact ⟨0, fun _ ↦ 0, by omega, rfl, rfl, fun s ↦ Fin.elim0 s⟩
    · exact ⟨1, ![0, 1], by omega, rfl, rfl, fun s ↦ by fin_cases s; norm_num [erratum1R]⟩
    · exact ⟨1, ![0, 2], by omega, rfl, rfl, fun s ↦ by fin_cases s; norm_num [erratum1R]⟩
  · rw [hasDirectedSpanningTree_iff]; intro i; rw [Matrix.transpose_transpose]; fin_cases i
    · exact ⟨0, fun _ ↦ 0, by omega, rfl, rfl, fun s ↦ Fin.elim0 s⟩
    · exact ⟨1, ![0, 1], by omega, rfl, rfl, fun s ↦ by fin_cases s; norm_num [erratum1R]⟩
    · exact ⟨1, ![0, 2], by omega, rfl, rfl, fun s ↦ by fin_cases s; norm_num [erratum1R]⟩

private lemma erratum1_tracker_col2 (t : ℕ) :
    eigenvectorTracker erratum1R t 0 2 = 0 ∧
      eigenvectorTracker erratum1R t 1 2 = 0 ∧
      eigenvectorTracker erratum1R t 2 2 = (1 / 2 : ℝ) ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [eigenvectorTracker_succ, Fin.sum_univ_three, Matrix.add_apply, Matrix.one_apply]
    obtain ⟨h0, h1, h2⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · rw [h0, h1, h2]; norm_num [erratum1R]
    · rw [h0, h1, h2]; norm_num [erratum1R]
    · rw [h0, h1, h2]; norm_num [erratum1R]; ring

/-- **Erratum 1 counterexample**: Assumption 4 (`HasSpanningTreeWeights R C`) alone permits a
non-root vertex $i = 2$ with $u_2 = 0$ and $m [z_t^2]_2 = 3 \cdot 2^{-t} \to 0$, so
`HasPositiveLeftEigenvector R` fails and $(m [z_t^2]_2)^{-1} - u_2^{-1}$ diverges exponentially. -/
theorem exists_hasSpanningTreeWeights_not_lemma4 :
    ∃ (R C : Matrix (Fin 3) (Fin 3) ℝ) (hRC : HasSpanningTreeWeights R C),
      ¬ HasPositiveLeftEigenvector R ∧
      leftPerronVec R C hRC = ![3 / 2, 3 / 2, 0] ∧
      leftPerronVec R C hRC 2 = 0 ∧
      (∀ t : ℕ, eigenvectorTracker R t 2 2 = (1 / 2 : ℝ) ^ t) ∧
      ¬ ∃ C_z > 0, ∃ P_z ∈ Set.Ioo (0 : ℝ) 1, ∀ (i : Fin 3) (t : ℕ),
        |((3 : ℝ) * eigenvectorTracker R t i i)⁻¹ - (leftPerronVec R C hRC i)⁻¹| ≤
          C_z * P_z ^ t := by
  let hRC := erratum1_hasSpanningTreeWeights
  let u₀ : Fin 3 → ℝ := ![3 / 2, 3 / 2, 0]
  have hu₀_nn : ∀ i : Fin 3, 0 ≤ u₀ i := fun i ↦ by fin_cases i <;> norm_num [u₀]
  have hu₀_sum : ∑ i : Fin 3, u₀ i = (3 : ℝ) := by simp [u₀, Fin.sum_univ_three]
  have hu₀_stat : u₀ ᵥ* (1 + erratum1R) = u₀ := by
    ext j
    fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, u₀, erratum1R] <;> norm_num
  have hu_eq : leftPerronVec erratum1R erratum1Rᵀ hRC = u₀ :=
    (leftPerronVec_eq_of_eigenvector hRC hu₀_nn hu₀_sum hu₀_stat).symm
  have hnotPos : ¬ HasPositiveLeftEigenvector erratum1R := by
    rw [hasPositiveLeftEigenvector_iff]
    rintro ⟨u', hu'_pos, hu'_sum, hu'_stat⟩
    have heq := leftPerronVec_eq_of_eigenvector hRC (fun j ↦ (hu'_pos j).le) hu'_sum
      (funext hu'_stat)
    rw [hu_eq] at heq
    exact (hu'_pos 2).ne' (congrFun heq 2)
  refine ⟨erratum1R, erratum1Rᵀ, hRC, hnotPos, hu_eq, by simp [hu_eq, u₀],
    fun t ↦ (erratum1_tracker_col2 t).2.2, ?_⟩
  rintro ⟨C_z, hCz, P_z, ⟨hP0, hP1⟩, hbound⟩
  obtain ⟨t, ht⟩ := exists_nat_gt (3 * C_z)
  have h2 := hbound 2 t
  rw [hu_eq, (erratum1_tracker_col2 t).2.2] at h2
  have hu0 : u₀ 2 = 0 := rfl
  rw [hu0, _root_.inv_zero, sub_zero] at h2
  have hpow_ge : (t : ℝ) < (2 : ℝ) ^ t := by exact_mod_cast Nat.lt_two_pow_self
  have hval : |((3 : ℝ) * (1 / 2 : ℝ) ^ t)⁻¹| = (2 : ℝ) ^ t / 3 := by
    rw [abs_of_pos (inv_pos.mpr (by positivity)), one_div, inv_pow, mul_inv, inv_inv]
    ring
  have hP_le : C_z * P_z ^ t ≤ C_z := by
    simpa using mul_le_mul_of_nonneg_left (pow_le_one₀ hP0.le hP1.le) hCz.le
  rw [hval] at h2
  linarith

end Erratum1Counterexample

end

end Papers.arxiv_2605_29845
