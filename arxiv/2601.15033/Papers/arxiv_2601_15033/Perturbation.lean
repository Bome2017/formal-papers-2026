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
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Topology.Instances.Matrix

/-!
# Closure Decomposition via Perturbation of the RJCF (`\eqref{mainid}`)

Formalizes the perturbation construction and proof of the closure identity `\eqref{mainid}` in
Theorem `\ref{main.th}` of De Terán and Dopico, *Generic real Jordan canonical forms*
(`arXiv:2601.15033`):

For every $A \in \mathbb{R}^{n \times n}$ with grouped real Jordan canonical form
$P^{-1} A P = \bigoplus_{i=1}^r \bigoplus_{j=1}^{d_i} C_{\ell_{j,i}}(\tilde a_i, \tilde b_i)
\oplus \bigoplus_{i=1}^s \bigoplus_{j=1}^{e_i} J_{k_{j,i}}(\tilde c_i)$, adding the
block-diagonal perturbations $C(1 / (\ell m + j), 1 / (\ell m + j))$ and $1 / (k m + j)$ produces a
sequence $A_m \to A$ which for all sufficiently large $m$ has $n$ distinct complex eigenvalues and
$n - 2t$ distinct real eigenvalues (where $t = \sum_{i,j} \ell_{j,i}$), hence lies in the $t$-th
generic real similarity bundle.

## Main declarations

* `Papers.arxiv_2601_15033.real_matrix_eq_iUnion_closure_genericRJCF`
-/

public section

noncomputable section

open Filter Finset Polynomial Topology

namespace Papers.arxiv_2601_15033

private lemma charpoly_sigmaBlockDiag {p n : ℕ} {R : Type*} [CommRing R]
    (r : Fin p → ℕ) (hsum : ∑ i, r i = n) (B : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R) :
    (Matrix.sigmaBlockDiag r hsum B).charpoly = ∏ i, (B i).charpoly := by
  let eσ := finSigmaFinEquiv.trans (finCongr hsum)
  rw [Matrix.sigmaBlockDiag_def, Matrix.charpoly_reindex eσ]
  have htri : (Matrix.blockDiagonal' B).BlockTriangular Sigma.fst :=
    Matrix.blockTriangular_blockDiagonal' B
  rw [htri.charpoly]
  have himg : (Finset.univ : Finset (Σ i : Fin p, Fin (r i))).image Sigma.fst =
      Finset.univ.filter (fun i : Fin p ↦ 0 < r i) := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨⟨j, a⟩, rfl⟩
      exact Fin.pos a
    · intro hr
      exact ⟨⟨i, ⟨0, hr⟩⟩, rfl⟩
  rw [himg, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin p ↦ 0 < r i)
    (fun i ↦ (B i).charpoly)]
  have h0 : ∏ i ∈ Finset.univ.filter (fun i : Fin p ↦ ¬ (0 < r i)), (B i).charpoly = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hr0 : r i = 0 := Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hi).2
    have : IsEmpty (Fin (r i)) := ⟨fun x ↦ by have := x.isLt; omega⟩
    rw [Matrix.charpoly]
    exact Matrix.det_isEmpty
  rw [h0, mul_one]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  let e_i : Fin (r i) ≃ {a : Σ j : Fin p, Fin (r j) // a.1 = i} :=
    { toFun := fun a ↦ ⟨⟨i, a⟩, rfl⟩
      invFun := fun a ↦ Fin.cast (congrArg r a.2) a.1.2
      left_inv := fun a ↦ by simp
      right_inv := fun ⟨⟨j, b⟩, hj⟩ ↦ by
        dsimp at hj
        subst hj
        rfl }
  have hsub : ((Matrix.blockDiagonal' B).toSquareBlock Sigma.fst i).reindex e_i.symm e_i.symm =
      B i := by
    ext a b
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    change Matrix.blockDiagonal' B ⟨i, a⟩ ⟨i, b⟩ = B i a b
    simp
  rw [← Matrix.charpoly_reindex e_i.symm, hsub]

private def diagBlock2Perturb (ℓ : ℕ) (δ : Fin ℓ → ℝ) :
    Matrix (Fin (2 * ℓ)) (Fin (2 * ℓ)) ℝ :=
  Matrix.of fun x y ↦
    if _ : (y : ℕ) / 2 = (x : ℕ) / 2 then
      Matrix.realModalBlock (δ ⟨(x : ℕ) / 2, by omega⟩) (δ ⟨(x : ℕ) / 2, by omega⟩)
        ⟨(x : ℕ) % 2, Nat.mod_lt _ (by decide)⟩
        ⟨(y : ℕ) % 2, Nat.mod_lt _ (by decide)⟩
    else 0

private lemma charpoly_pertRealJordanBlock (ℓ : ℕ) (a b : ℝ) (δ : Fin ℓ → ℝ) :
    (realJordanBlock ℓ a b + diagBlock2Perturb ℓ δ).charpoly =
      ∏ l : Fin ℓ, ((X - C (a + δ l)) ^ 2 + C ((b + δ l) ^ 2)) := by
  cases ℓ with
  | zero =>
    have : IsEmpty (Fin (2 * 0)) := ⟨fun x ↦ by have := x.isLt; omega⟩
    rw [Matrix.charpoly, Matrix.det_isEmpty]
    simp
  | succ m =>
    let ℓ' := m + 1
    let B := realJordanBlock ℓ' a b + diagBlock2Perturb ℓ' δ
    let idx : Fin (2 * ℓ') → Fin ℓ' := fun i ↦ ⟨(i : ℕ) / 2, by omega⟩
    have htri : B.BlockTriangular idx := by
      intro x y hxy
      have hlt : (y : ℕ) / 2 < (x : ℕ) / 2 := hxy
      have hne1 : (y : ℕ) / 2 ≠ (x : ℕ) / 2 := by omega
      have hne2 : ¬ ((y : ℕ) / 2 = (x : ℕ) / 2 + 1 ∧ (y : ℕ) % 2 = (x : ℕ) % 2) := by omega
      simp [B, diagBlock2Perturb, hne1, hne2]
    have himg : Finset.univ.image idx = Finset.univ := by
      ext k
      simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      exact ⟨⟨2 * k.1, by omega⟩, Fin.ext (by dsimp [idx]; omega)⟩
    rw [htri.charpoly, himg]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hfib : ∀ x : {x : Fin (2 * ℓ') // idx x = k},
        2 * k.1 ≤ x.1.1 ∧ x.1.1 < 2 * k.1 + 2 := by
      intro x
      have hx : (x.1 : ℕ) / 2 = k.1 := congrArg Fin.val x.2
      omega
    let e : Fin 2 ≃ {x : Fin (2 * ℓ') // idx x = k} :=
      { toFun := fun u ↦ ⟨⟨2 * k.1 + u.1, by omega⟩, Fin.ext (by dsimp [idx]; omega)⟩
        invFun := fun x ↦ ⟨x.1.1 - 2 * k.1, by have := (hfib x).2; omega⟩
        left_inv := fun u ↦ by ext; dsimp; omega
        right_inv := fun x ↦ by ext; dsimp; have := (hfib x).1; omega }
    have hsub : (B.toSquareBlock idx k).reindex e.symm e.symm =
        Matrix.realModalBlock (a + δ k) (b + δ k) := by
      ext u v
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
      change (realJordanBlock ℓ' a b ⟨2 * k.1 + u.1, by omega⟩ ⟨2 * k.1 + v.1, by omega⟩) +
        (diagBlock2Perturb ℓ' δ ⟨2 * k.1 + u.1, by omega⟩ ⟨2 * k.1 + v.1, by omega⟩) =
        Matrix.realModalBlock (a + δ k) (b + δ k) u v
      have hdiv : (2 * k.1 + v.1) / 2 = (2 * k.1 + u.1) / 2 := by
        have := u.isLt; have := v.isLt; omega
      have hk_eq : ∀ h, (⟨(2 * k.1 + u.1) / 2, h⟩ : Fin ℓ') = k := fun _ ↦ by
        ext; dsimp; have := u.isLt; omega
      have hmu : (⟨(2 * k.1 + u.1) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = u := by
        ext; dsimp; have := u.isLt; omega
      have hmv : (⟨(2 * k.1 + v.1) % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = v := by
        ext; dsimp; have := v.isLt; omega
      simp only [realJordanBlock_apply, diagBlock2Perturb, Matrix.of_apply,
        hdiv, dite_eq_ite, ↓reduceIte]
      rw [hk_eq, hmu, hmv]
      fin_cases u <;> fin_cases v <;> simp
      ring
    rw [← Matrix.charpoly_reindex e.symm, hsub, Matrix.charpoly_realModalBlock]

private lemma charpoly_pertUpperJordanBlock (k : ℕ) (c : ℝ) (δ : Fin k → ℝ) :
    (Matrix.upperJordanBlock k c + Matrix.diagonal δ).charpoly =
      ∏ l : Fin k, (X - C (c + δ l)) := by
  have htri : (Matrix.upperJordanBlock k c + Matrix.diagonal δ).IsUpperTriangular := by
    intro i j hij
    have hij' : j < i := hij
    rw [Matrix.add_apply, Matrix.upperJordanBlock_isUpperTriangular k c hij',
      Matrix.diagonal_apply_ne δ hij'.ne', add_zero]
  rw [Matrix.charpoly_of_isUpperTriangular _ htri]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  simp

private def δStep (m step idx : ℕ) : ℝ :=
  1 / (((step + 1) * m + (idx + 1) : ℕ) : ℝ)

private lemma δStep_pos (m step idx : ℕ) : 0 < δStep m step idx := by
  dsimp only [δStep]
  positivity

private lemma tendsto_δStep_zero (step idx : ℕ) :
    Tendsto (fun m ↦ δStep m step idx) atTop (𝓝 0) := by
  dsimp only [δStep]
  refine tendsto_const_nhds.div_atTop ?_
  have hlin : Tendsto (fun m : ℕ ↦ ((step + 1 : ℕ) : ℝ) * (m : ℝ) + ((idx + 1 : ℕ) : ℝ))
      atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop
      (by positivity : (0 : ℝ) < (step + 1 : ℕ))).atTop_add tendsto_const_nhds
  simpa [Nat.cast_add, Nat.cast_mul] using hlin

private def pertGroupedRJCF {r s n : ℕ} (d : Fin r → ℕ) (ℓ : ∀ i, Fin (d i) → ℕ)
    (a b : Fin r → ℝ) (e : Fin s → ℕ) (k : ∀ i, Fin (e i) → ℕ) (c : Fin s → ℝ)
    (hsum : (∑ i, ∑ j, 2 * ℓ i j) + (∑ i, ∑ j, k i j) = n) (m : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  let J_c : Matrix (Fin (∑ i, ∑ j, 2 * ℓ i j)) (Fin (∑ i, ∑ j, 2 * ℓ i j)) ℝ :=
    Matrix.sigmaBlockDiag (fun i ↦ ∑ j, 2 * ℓ i j) rfl fun i ↦
      Matrix.sigmaBlockDiag (fun j ↦ 2 * ℓ i j) rfl fun j ↦
        realJordanBlock (ℓ i j) (a i) (b i) +
          diagBlock2Perturb (ℓ i j) (fun l ↦ δStep m l.1 j.1)
  let J_r : Matrix (Fin (∑ i, ∑ j, k i j)) (Fin (∑ i, ∑ j, k i j)) ℝ :=
    Matrix.sigmaBlockDiag (fun i ↦ ∑ j, k i j) rfl fun i ↦
      Matrix.sigmaBlockDiag (fun j ↦ k i j) rfl fun j ↦
        Matrix.upperJordanBlock (k i j) (c i) + Matrix.diagonal (fun u ↦ δStep m u.1 j.1)
  (Matrix.fromBlocks J_c 0 0 J_r).reindex
    (finSumFinEquiv.trans (finCongr hsum)) (finSumFinEquiv.trans (finCongr hsum))

private lemma tendsto_matrix_of_entry {m₁ m₂ : ℕ} {A : ℕ → Matrix (Fin m₁) (Fin m₂) ℝ}
    {A₀ : Matrix (Fin m₁) (Fin m₂) ℝ}
    (h : ∀ x y, Tendsto (fun k ↦ A k x y) atTop (𝓝 (A₀ x y))) :
    Tendsto A atTop (𝓝 A₀) := by
  change Tendsto (fun k x y ↦ A k x y) atTop (@nhds (Fin m₁ → Fin m₂ → ℝ) Pi.topologicalSpace
    fun x y ↦ A₀ x y)
  rw [tendsto_pi_nhds]
  intro x
  rw [tendsto_pi_nhds]
  intro y
  exact h x y

private lemma tendsto_sigmaBlockDiag {p n : ℕ} (r : Fin p → ℕ) (hsum : ∑ i, r i = n)
    {B : ℕ → ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℝ}
    {B₀ : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℝ}
    (hB : ∀ i, Tendsto (fun m ↦ B m i) atTop (𝓝 (B₀ i))) :
    Tendsto (fun m ↦ Matrix.sigmaBlockDiag r hsum (B m)) atTop
      (𝓝 (Matrix.sigmaBlockDiag r hsum B₀)) := by
  refine tendsto_matrix_of_entry fun x y ↦ ?_
  let eσ : (Σ i : Fin p, Fin (r i)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  obtain ⟨⟨i₁, u₁⟩, rfl⟩ := eσ.surjective x
  obtain ⟨⟨i₂, u₂⟩, rfl⟩ := eσ.surjective y
  change Tendsto (fun m ↦ Matrix.sigmaBlockDiag r hsum (B m)
      (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, u₁⟩)) (Fin.cast hsum (finSigmaFinEquiv ⟨i₂, u₂⟩)))
    atTop (𝓝 (Matrix.sigmaBlockDiag r hsum B₀
      (Fin.cast hsum (finSigmaFinEquiv ⟨i₁, u₁⟩)) (Fin.cast hsum (finSigmaFinEquiv ⟨i₂, u₂⟩))))
  by_cases hi : i₁ = i₂
  · subst hi
    simp only [Matrix.sigmaBlockDiag_apply_same]
    exact ((Continuous.matrix_elem continuous_id u₁ u₂).tendsto _).comp (hB i₁)
  · simp only [Matrix.sigmaBlockDiag_apply_ne _ _ _ hi, tendsto_const_nhds]

private lemma tendsto_pertGroupedRJCF {r s n : ℕ} (d : Fin r → ℕ) (ℓ : ∀ i, Fin (d i) → ℕ)
    (a b : Fin r → ℝ) (e : Fin s → ℕ) (k : ∀ i, Fin (e i) → ℕ) (c : Fin s → ℝ)
    (hsum : (∑ i, ∑ j, 2 * ℓ i j) + (∑ i, ∑ j, k i j) = n) :
    Tendsto (pertGroupedRJCF d ℓ a b e k c hsum) atTop
      (𝓝 (groupedRJCFMatrix d ℓ a b e k c hsum)) := by
  have hc_blk : ∀ (i : Fin r) (j : Fin (d i)),
      Tendsto (fun m ↦ realJordanBlock (ℓ i j) (a i) (b i) +
        diagBlock2Perturb (ℓ i j) (fun l ↦ δStep m l.1 j.1)) atTop
        (𝓝 (realJordanBlock (ℓ i j) (a i) (b i))) := fun i j ↦ by
    refine tendsto_matrix_of_entry fun x y ↦ ?_
    simp only [Matrix.add_apply, diagBlock2Perturb, Matrix.of_apply]
    split_ifs
    · have ht_entry : ∀ u v : Fin 2,
          Tendsto (fun m ↦ Matrix.realModalBlock (δStep m (x.1 / 2) j.1)
            (δStep m (x.1 / 2) j.1) u v) atTop (𝓝 0) := fun u v ↦ by
        fin_cases u <;> fin_cases v
        · simpa [Matrix.realModalBlock_apply] using tendsto_δStep_zero (x.1 / 2) j.1
        · simpa [Matrix.realModalBlock_apply] using tendsto_δStep_zero (x.1 / 2) j.1
        · simpa [Matrix.realModalBlock_apply] using (tendsto_δStep_zero (x.1 / 2) j.1).neg
        · simpa [Matrix.realModalBlock_apply] using tendsto_δStep_zero (x.1 / 2) j.1
      simpa using tendsto_const_nhds.add (ht_entry _ _)
    · simp
  have hr_blk : ∀ (i : Fin s) (j : Fin (e i)),
      Tendsto (fun m ↦ Matrix.upperJordanBlock (k i j) (c i) +
        Matrix.diagonal (fun u ↦ δStep m u.1 j.1)) atTop
        (𝓝 (Matrix.upperJordanBlock (k i j) (c i))) := fun i j ↦ by
    refine tendsto_matrix_of_entry fun x y ↦ ?_
    simp only [Matrix.add_apply]
    by_cases hxy : x = y
    · subst hxy
      simp only [Matrix.diagonal_apply_eq]
      simpa using tendsto_const_nhds.add (tendsto_δStep_zero x.1 j.1)
    · simp [Matrix.diagonal_apply_ne _ hxy]
  have hc_tend := tendsto_sigmaBlockDiag (fun i ↦ ∑ j, 2 * ℓ i j) rfl fun i ↦
    tendsto_sigmaBlockDiag (fun j ↦ 2 * ℓ i j) rfl fun j ↦ hc_blk i j
  have hr_tend := tendsto_sigmaBlockDiag (fun i ↦ ∑ j, k i j) rfl fun i ↦
    tendsto_sigmaBlockDiag (fun j ↦ k i j) rfl fun j ↦ hr_blk i j
  refine tendsto_matrix_of_entry fun x y ↦ ?_
  let σ : Fin (∑ i, ∑ j, 2 * ℓ i j) ⊕ Fin (∑ i, ∑ j, k i j) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr hsum)
  dsimp only [pertGroupedRJCF]
  rw [groupedRJCFMatrix_def]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases σ.symm x with x₁ | x₂ <;> rcases σ.symm y with y₁ | y₂
  · exact ((Continuous.matrix_elem continuous_id x₁ y₁).tendsto _).comp hc_tend
  · simp
  · simp
  · exact ((Continuous.matrix_elem continuous_id x₂ y₂).tendsto _).comp hr_tend

private lemma charpoly_pertGroupedRJCF {r s n : ℕ} (d : Fin r → ℕ) (ℓ : ∀ i, Fin (d i) → ℕ)
    (a b : Fin r → ℝ) (e : Fin s → ℕ) (k : ∀ i, Fin (e i) → ℕ) (c : Fin s → ℝ)
    (hsum : (∑ i, ∑ j, 2 * ℓ i j) + (∑ i, ∑ j, k i j) = n) (m : ℕ) :
    (pertGroupedRJCF d ℓ a b e k c hsum m).charpoly =
      (∏ i : Fin r, ∏ j : Fin (d i), ∏ l : Fin (ℓ i j),
        ((X - C (a i + δStep m l.1 j.1)) ^ 2 + C ((b i + δStep m l.1 j.1) ^ 2))) *
      (∏ i : Fin s, ∏ j : Fin (e i), ∏ u : Fin (k i j),
        (X - C (c i + δStep m u.1 j.1))) := by
  dsimp only [pertGroupedRJCF]
  rw [Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂,
    charpoly_sigmaBlockDiag, charpoly_sigmaBlockDiag]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [charpoly_sigmaBlockDiag]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact charpoly_pertRealJordanBlock (ℓ i j) (a i) (b i) _
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [charpoly_sigmaBlockDiag]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact charpoly_pertUpperJordanBlock (k i j) (c i) _

private lemma charpoly_pertGroupedRJCF_map_complex {r s n : ℕ}
    (d : Fin r → ℕ) (ℓ : ∀ i, Fin (d i) → ℕ) (a b : Fin r → ℝ)
    (e : Fin s → ℕ) (k : ∀ i, Fin (e i) → ℕ) (c : Fin s → ℝ)
    (hsum : (∑ i, ∑ j, 2 * ℓ i j) + (∑ i, ∑ j, k i j) = n) (m : ℕ) :
    ((pertGroupedRJCF d ℓ a b e k c hsum m).map (algebraMap ℝ ℂ)).charpoly =
      (∏ p : (Σ i : Fin r, Σ j : Fin (d i), Fin (ℓ i j)),
        (X - C (((a p.1 + δStep m p.2.2.1 p.2.1.1 : ℝ) : ℂ) +
          ((b p.1 + δStep m p.2.2.1 p.2.1.1 : ℝ) : ℂ) * Complex.I)) *
        (X - C (((a p.1 + δStep m p.2.2.1 p.2.1.1 : ℝ) : ℂ) -
          ((b p.1 + δStep m p.2.2.1 p.2.1.1 : ℝ) : ℂ) * Complex.I))) *
      (∏ q : (Σ i : Fin s, Σ j : Fin (e i), Fin (k i j)),
        (X - C ((c q.1 + δStep m q.2.2.1 q.2.1.1 : ℝ) : ℂ))) := by
  rw [Matrix.charpoly_map, charpoly_pertGroupedRJCF, Polynomial.map_mul]
  congr 1
  · simp only [Polynomial.map_prod]
    rw [Fintype.prod_sigma]
    simp_rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦
      Finset.prod_congr rfl fun l _ ↦ ?_
    simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, Complex.coe_algebraMap]
    push_cast
    simp only [map_add, map_sub, map_mul, map_pow]
    have hI : C (Complex.I : ℂ) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    have h2 : (X - (C (a i : ℂ) + C (δStep m l.1 j.1 : ℂ) +
          (C (b i : ℂ) + C (δStep m l.1 j.1 : ℂ)) * C Complex.I)) *
        (X - (C (a i : ℂ) + C (δStep m l.1 j.1 : ℂ) -
          (C (b i : ℂ) + C (δStep m l.1 j.1 : ℂ)) * C Complex.I)) =
        (X - (C (a i : ℂ) + C (δStep m l.1 j.1 : ℂ))) ^ 2 -
          (C (b i : ℂ) + C (δStep m l.1 j.1 : ℂ)) ^ 2 * C Complex.I ^ 2 := by ring
    rw [h2, hI]
    ring
  · simp only [Polynomial.map_prod]
    rw [Fintype.prod_sigma]
    simp_rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦
      Finset.prod_congr rfl fun u _ ↦ ?_
    simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]

private lemma δStep_injective_of_gt {m bd : ℕ} (hm : bd < m)
    {s₁ j₁ s₂ j₂ : ℕ} (hj₁ : j₁ < bd) (hj₂ : j₂ < bd)
    (heq : δStep m s₁ j₁ = δStep m s₂ j₂) : s₁ = s₂ ∧ j₁ = j₂ := by
  dsimp only [δStep] at heq
  have hinv := inv_injective (by simpa only [one_div] using heq)
  have h1 : (s₁ + 1) * m + (j₁ + 1) = (s₂ + 1) * m + (j₂ + 1) := by exact_mod_cast hinv
  have hs : s₁ = s₂ := by nlinarith
  subst hs
  exact ⟨rfl, by omega⟩

private lemma eventually_nodup_pertGroupedRJCF {r s n : ℕ} (d : Fin r → ℕ)
    (ℓ : ∀ i, Fin (d i) → ℕ) (a b : Fin r → ℝ) (e : Fin s → ℕ) (k : ∀ i, Fin (e i) → ℕ)
    (c : Fin s → ℝ) (hsum : (∑ i, ∑ j, 2 * ℓ i j) + (∑ i, ∑ j, k i j) = n)
    (hb : ∀ i, 0 < b i) (hab : Function.Injective (fun i ↦ (a i, b i)))
    (hc : Function.Injective c) :
    ∀ᶠ m in atTop,
      ((pertGroupedRJCF d ℓ a b e k c hsum m).map (algebraMap ℝ ℂ)).charpoly.roots.Nodup := by
  let P_c := Σ i : Fin r, Σ j : Fin (d i), Fin (ℓ i j)
  let P_r := Σ i : Fin s, Σ j : Fin (e i), Fin (k i j)
  let zPlus : ℕ → P_c → ℂ := fun m p ↦
    ((a p.1 + δStep m p.2.2.1 p.2.1.1 : ℝ) : ℂ) +
      ((b p.1 + δStep m p.2.2.1 p.2.1.1 : ℝ) : ℂ) * Complex.I
  let zMinus : ℕ → P_c → ℂ := fun m p ↦
    ((a p.1 + δStep m p.2.2.1 p.2.1.1 : ℝ) : ℂ) -
      ((b p.1 + δStep m p.2.2.1 p.2.1.1 : ℝ) : ℂ) * Complex.I
  let zReal : ℕ → P_r → ℂ := fun m q ↦ ((c q.1 + δStep m q.2.2.1 q.2.1.1 : ℝ) : ℂ)
  have h_inj_c : ∀ᶠ m in atTop, Function.Injective (zPlus m) := by
    change ∀ᶠ m in atTop, ∀ p₁ p₂ : P_c, zPlus m p₁ = zPlus m p₂ → p₁ = p₂
    rw [Filter.eventually_all]
    intro p₁
    rw [Filter.eventually_all]
    intro p₂
    by_cases hp : p₁ = p₂
    · exact Eventually.of_forall fun m _ ↦ hp
    · by_cases hi : p₁.1 = p₂.1
      · rcases p₁ with ⟨i₁, j₁, l₁⟩
        rcases p₂ with ⟨i₂, j₂, l₂⟩
        dsimp only at hi
        subst hi
        refine eventually_atTop.mpr ⟨d i₁ + 1, fun m hm heq ↦ False.elim <| hp ?_⟩
        have him := congrArg Complex.im heq
        simp only [zPlus, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at him
        have hδ : δStep m l₁.1 j₁.1 = δStep m l₂.1 j₂.1 := by linarith
        have ⟨hl, hj⟩ := δStep_injective_of_gt (by omega) j₁.isLt j₂.isLt hδ
        have hj' : j₁ = j₂ := Fin.ext hj
        subst hj'
        exact congrArg (fun x ↦ (⟨i₁, ⟨j₁, x⟩⟩ : P_c)) (Fin.ext hl)
      · have hne : (a p₁.1 : ℂ) + (b p₁.1 : ℂ) * Complex.I ≠
            (a p₂.1 : ℂ) + (b p₂.1 : ℂ) * Complex.I := fun h ↦ hi (hab (Prod.ext
          (by simpa using congrArg Complex.re h) (by simpa using congrArg Complex.im h)))
        have ht₁ : Tendsto (fun m ↦ zPlus m p₁) atTop
            (𝓝 ((a p₁.1 : ℂ) + (b p₁.1 : ℂ) * Complex.I)) := by
          have ha := (tendsto_const_nhds (x := a p₁.1)).add (tendsto_δStep_zero p₁.2.2.1 p₁.2.1.1)
          have hbc := (tendsto_const_nhds (x := b p₁.1)).add (tendsto_δStep_zero p₁.2.2.1 p₁.2.1.1)
          simpa [zPlus] using (Complex.continuous_ofReal.continuousAt.tendsto.comp ha).add
            ((Complex.continuous_ofReal.continuousAt.tendsto.comp hbc).mul tendsto_const_nhds)
        have ht₂ : Tendsto (fun m ↦ zPlus m p₂) atTop
            (𝓝 ((a p₂.1 : ℂ) + (b p₂.1 : ℂ) * Complex.I)) := by
          have ha := (tendsto_const_nhds (x := a p₂.1)).add (tendsto_δStep_zero p₂.2.2.1 p₂.2.1.1)
          have hbc := (tendsto_const_nhds (x := b p₂.1)).add (tendsto_δStep_zero p₂.2.2.1 p₂.2.1.1)
          simpa [zPlus] using (Complex.continuous_ofReal.continuousAt.tendsto.comp ha).add
            ((Complex.continuous_ofReal.continuousAt.tendsto.comp hbc).mul tendsto_const_nhds)
        filter_upwards [(ht₁.sub ht₂).eventually_ne (sub_ne_zero.mpr hne)] with m hm heq
        exact False.elim (hm (sub_eq_zero.mpr heq))
  have h_inj_r : ∀ᶠ m in atTop, Function.Injective (zReal m) := by
    change ∀ᶠ m in atTop, ∀ q₁ q₂ : P_r, zReal m q₁ = zReal m q₂ → q₁ = q₂
    rw [Filter.eventually_all]
    intro q₁
    rw [Filter.eventually_all]
    intro q₂
    by_cases hq : q₁ = q₂
    · exact Eventually.of_forall fun m _ ↦ hq
    · by_cases hi : q₁.1 = q₂.1
      · rcases q₁ with ⟨i₁, j₁, u₁⟩
        rcases q₂ with ⟨i₂, j₂, u₂⟩
        dsimp only at hi
        subst hi
        refine eventually_atTop.mpr ⟨e i₁ + 1, fun m hm heq ↦ False.elim <| hq ?_⟩
        have hre := congrArg Complex.re heq
        simp only [zReal, Complex.ofReal_re] at hre
        have hδ : δStep m u₁.1 j₁.1 = δStep m u₂.1 j₂.1 := by linarith
        have ⟨hu, hj⟩ := δStep_injective_of_gt (by omega) j₁.isLt j₂.isLt hδ
        have hj' : j₁ = j₂ := Fin.ext hj
        subst hj'
        exact congrArg (fun x ↦ (⟨i₁, ⟨j₁, x⟩⟩ : P_r)) (Fin.ext hu)
      · have hne : (c q₁.1 : ℂ) ≠ (c q₂.1 : ℂ) := fun h ↦
          hi (hc (by simpa using congrArg Complex.re h))
        have ht₁ : Tendsto (fun m ↦ zReal m q₁) atTop (𝓝 (c q₁.1 : ℂ)) := by
          have hc₁ := (tendsto_const_nhds (x := c q₁.1)).add
            (tendsto_δStep_zero q₁.2.2.1 q₁.2.1.1)
          simpa [zReal, Function.comp_def] using
            Complex.continuous_ofReal.continuousAt.tendsto.comp hc₁
        have ht₂ : Tendsto (fun m ↦ zReal m q₂) atTop (𝓝 (c q₂.1 : ℂ)) := by
          have hc₂ := (tendsto_const_nhds (x := c q₂.1)).add
            (tendsto_δStep_zero q₂.2.2.1 q₂.2.1.1)
          simpa [zReal, Function.comp_def] using
            Complex.continuous_ofReal.continuousAt.tendsto.comp hc₂
        filter_upwards [(ht₁.sub ht₂).eventually_ne (sub_ne_zero.mpr hne)] with m hm heq
        exact False.elim (hm (sub_eq_zero.mpr heq))
  filter_upwards [h_inj_c, h_inj_r] with m hinjc hinjr
  have hmonic : ((pertGroupedRJCF d ℓ a b e k c hsum m).map (algebraMap ℝ ℂ)).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  rw [charpoly_pertGroupedRJCF_map_complex] at hmonic ⊢
  have hne := mul_ne_zero_iff.mp hmonic
  have hsplit : ∀ p : P_c,
      ((X - C (zPlus m p)) * (X - C (zMinus m p))).roots =
      ({zPlus m p} : Multiset ℂ) + {zMinus m p} := fun p ↦ by
    have hp := mul_ne_zero (Polynomial.X_sub_C_ne_zero (zPlus m p))
      (Polynomial.X_sub_C_ne_zero (zMinus m p))
    rw [Polynomial.roots_mul hp, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rw [Polynomial.roots_mul hmonic, Polynomial.roots_prod _ _ hne.1,
    Polynomial.roots_prod _ _ hne.2,
    congrArg (Multiset.bind Finset.univ.val) (funext hsplit), Multiset.bind_add,
    Multiset.bind_singleton, Multiset.bind_singleton,
    congrArg (Multiset.bind Finset.univ.val) (funext fun q ↦ Polynomial.roots_X_sub_C (zReal m q)),
    Multiset.bind_singleton]
  have him_pos : ∀ p : P_c, 0 < (zPlus m p).im := fun p ↦ by
    simp only [zPlus, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    linarith [hb p.1, δStep_pos m p.2.2.1 p.2.1.1]
  have him_neg : ∀ p : P_c, (zMinus m p).im < 0 := fun p ↦ by
    simp only [zMinus, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_sub]
    linarith [hb p.1, δStep_pos m p.2.2.1 p.2.1.1]
  have hinj_minus : Function.Injective (zMinus m) := fun p₁ p₂ h ↦ by
    apply hinjc
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [zMinus, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, mul_zero] at hre
    simp only [zMinus, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_sub] at him
    apply Complex.ext
    · simpa [zPlus] using hre
    · simpa [zPlus] using neg_inj.mp him
  have h12 : Disjoint (Finset.univ.val.map (zPlus m)) (Finset.univ.val.map (zMinus m)) :=
    Multiset.disjoint_left.mpr fun {z} h1 h2 ↦ by
      obtain ⟨p₁, _, rfl⟩ := Multiset.mem_map.mp h1
      obtain ⟨p₂, _, h2'⟩ := Multiset.mem_map.mp h2
      have hlt := h2' ▸ him_pos p₁
      linarith [him_neg p₂]
  have h123 : Disjoint (Finset.univ.val.map (zPlus m) + Finset.univ.val.map (zMinus m))
      (Finset.univ.val.map (zReal m)) :=
    Multiset.disjoint_left.mpr fun {z} h12' h3 ↦ by
      obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp h3
      have him0 : (zReal m q).im = 0 := by simp [zReal]
      rcases Multiset.mem_add.mp h12' with h1 | h2
      · obtain ⟨p, _, h1'⟩ := Multiset.mem_map.mp h1
        have := h1' ▸ him_pos p
        linarith
      · obtain ⟨p, _, h2'⟩ := Multiset.mem_map.mp h2
        have := h2' ▸ him_neg p
        linarith
  exact Multiset.nodup_add.mpr ⟨Multiset.nodup_add.mpr
    ⟨Finset.univ.nodup.map hinjc, Finset.univ.nodup.map hinj_minus, h12⟩,
    Finset.univ.nodup.map hinjr, h123⟩

private lemma card_roots_pertGroupedRJCF {r s n : ℕ} (d : Fin r → ℕ) (ℓ : ∀ i, Fin (d i) → ℕ)
    (a b : Fin r → ℝ) (e : Fin s → ℕ) (k : ∀ i, Fin (e i) → ℕ) (c : Fin s → ℝ)
    (hsum : (∑ i, ∑ j, 2 * ℓ i j) + (∑ i, ∑ j, k i j) = n) (hb : ∀ i, 0 < b i) (m : ℕ) :
    (pertGroupedRJCF d ℓ a b e k c hsum m).charpoly.roots.card = ∑ i, ∑ j, k i j := by
  have hmonic : (pertGroupedRJCF d ℓ a b e k c hsum m).charpoly ≠ 0 :=
    (Matrix.charpoly_monic _).ne_zero
  rw [charpoly_pertGroupedRJCF] at hmonic ⊢
  have hne := mul_ne_zero_iff.mp hmonic
  have hno : ∀ (i : Fin r) (j : Fin (d i)) (l : Fin (ℓ i j)),
      ((X - C (a i + δStep m l.1 j.1)) ^ 2 + C ((b i + δStep m l.1 j.1) ^ 2)).roots = 0 :=
    fun i j l ↦ by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro x hx
      have hp : (X - C (a i + δStep m l.1 j.1)) ^ 2 +
          C ((b i + δStep m l.1 j.1) ^ 2) ≠ 0 := fun h0 ↦ by
        have hpos : 0 < (b i + δStep m l.1 j.1) ^ 2 := by
          have := hb i; have := δStep_pos m l.1 j.1; positivity
        exact hpos.ne' (by simpa using congrArg (fun p : ℝ[X] ↦ p.eval (a i + δStep m l.1 j.1)) h0)
      have hev : ((X - C (a i + δStep m l.1 j.1)) ^ 2 +
          C ((b i + δStep m l.1 j.1) ^ 2)).eval x = 0 := (Polynomial.mem_roots hp).mp hx
      simp only [eval_add, eval_pow, eval_sub, eval_X, eval_C] at hev
      have hpos : 0 < (b i + δStep m l.1 j.1) ^ 2 := by
        have := hb i; have := δStep_pos m l.1 j.1; positivity
      nlinarith [sq_nonneg (x - (a i + δStep m l.1 j.1))]
  have hzero : (∏ i : Fin r, ∏ j : Fin (d i), ∏ l : Fin (ℓ i j),
      ((X - C (a i + δStep m l.1 j.1)) ^ 2 + C ((b i + δStep m l.1 j.1) ^ 2))).roots = 0 := by
    have hne_c1 : ∀ i : Fin r, (∏ j : Fin (d i), ∏ l : Fin (ℓ i j),
        ((X - C (a i + δStep m l.1 j.1)) ^ 2 + C ((b i + δStep m l.1 j.1) ^ 2))) ≠ 0 :=
      fun i ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ Finset.prod_ne_zero_iff.mpr fun l _ h0 ↦ by
        have hpos : 0 < (b i + δStep m l.1 j.1) ^ 2 := by
          have := hb i; have := δStep_pos m l.1 j.1; positivity
        exact hpos.ne' (by simpa using congrArg (fun q : ℝ[X] ↦ q.eval (a i + δStep m l.1 j.1)) h0)
    have hne_c2 : ∀ (i : Fin r) (j : Fin (d i)), (∏ l : Fin (ℓ i j),
        ((X - C (a i + δStep m l.1 j.1)) ^ 2 + C ((b i + δStep m l.1 j.1) ^ 2))) ≠ 0 :=
      fun i j ↦ Finset.prod_ne_zero_iff.mp (hne_c1 i) j (Finset.mem_univ j)
    rw [Polynomial.roots_prod _ _ hne.1, Multiset.eq_zero_iff_forall_notMem]
    intro x hx
    obtain ⟨i, _, hi⟩ := Multiset.mem_bind.mp hx
    rw [Polynomial.roots_prod _ _ (hne_c1 i)] at hi
    obtain ⟨j, _, hj⟩ := Multiset.mem_bind.mp hi
    rw [Polynomial.roots_prod _ _ (hne_c2 i j)] at hj
    obtain ⟨l, _, hl⟩ := Multiset.mem_bind.mp hj
    rw [hno i j l] at hl
    exact Multiset.notMem_zero x hl
  rw [Polynomial.roots_mul hmonic, hzero, zero_add]
  let P_r := Σ i : Fin s, Σ j : Fin (e i), Fin (k i j)
  have hf_eq : (∏ i : Fin s, ∏ j : Fin (e i), ∏ u : Fin (k i j),
      (X - C (c i + δStep m u.1 j.1))) =
      ∏ q : P_r, (X - C (c q.1 + δStep m q.2.2.1 q.2.1.1)) :=
    (by rw [Fintype.prod_sigma]; simp_rw [Fintype.prod_sigma] :
      (∏ q : P_r, (X - C (c q.1 + δStep m q.2.2.1 q.2.1.1))) = _).symm
  have hne_r : (∏ q : P_r, (X - C (c q.1 + δStep m q.2.2.1 q.2.1.1))) ≠ 0 := by
    rw [← hf_eq]
    exact hne.2
  have hprod_r : (∏ q : P_r, (X - C (c q.1 + δStep m q.2.2.1 q.2.1.1))).roots =
      Finset.univ.val.map (fun q : P_r ↦ c q.1 + δStep m q.2.2.1 q.2.1.1) := by
    rw [Polynomial.roots_prod _ _ hne_r]
    simp_rw [Polynomial.roots_X_sub_C]
    rw [Multiset.bind_singleton]
  rw [hf_eq, hprod_r, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_sigma]
  simp only [Fintype.card_sigma, Fintype.card_fin]

/-- Equation `\eqref{mainid}` of Theorem `\ref{main.th}`: $\mathbb{R}^{n \times n}$ is the finite
union of the closures of the $\lfloor n / 2 \rfloor + 1$ generic real similarity bundles. -/
theorem real_matrix_eq_iUnion_closure_genericRJCF {n : ℕ}
    (a b : ∀ t : ℕ, Fin t → ℝ) (c : ∀ t : ℕ, Fin (n - 2 * t) → ℝ)
    (hb : ∀ t, 2 * t ≤ n → ∀ i, 0 < b t i)
    (hab : ∀ t, 2 * t ≤ n → Function.Injective (fun i ↦ (a t i, b t i)))
    (hc : ∀ t, 2 * t ≤ n → Function.Injective (c t)) :
    (Set.univ : Set (Matrix (Fin n) (Fin n) ℝ)) =
      ⋃ (t : ℕ) (_ : t ≤ n / 2),
        closure (realBundle (genericRJCFMatrix (by omega : 2 * t ≤ n) (a t) (b t) (c t))) := by
  ext A
  simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
  obtain ⟨r, s, d, ℓ, e, k, hsum, a_t, b_t, c_t, _, _, _, _, hb_t, hab_t, hc_t, hA⟩ :=
    exists_groupedRJCFMatrix A
  obtain ⟨P, hP⟩ := (mem_realOrbit_iff _ _).mp hA
  let t : ℕ := ∑ i : Fin r, ∑ j : Fin (d i), ℓ i j
  have ht2_eq : 2 * t = ∑ i : Fin r, ∑ j : Fin (d i), 2 * ℓ i j := by
    simp only [t, Finset.mul_sum]
  have ht2 : 2 * t ≤ n := by omega
  have ht : t ≤ n / 2 := by omega
  have hreal_eq : ∑ i : Fin s, ∑ j : Fin (e i), k i j = n - 2 * t := by omega
  let A_seq : ℕ → Matrix (Fin n) (Fin n) ℝ :=
    fun m ↦ P.val * pertGroupedRJCF d ℓ a_t b_t e k c_t hsum m * P.inv
  have hA_tendsto : Tendsto A_seq atTop (𝓝 A) := by
    have hG := tendsto_pertGroupedRJCF d ℓ a_t b_t e k c_t hsum
    have hmul := ((tendsto_const_nhds (x := P.val)).mul hG).mul (tendsto_const_nhds (x := P.inv))
    change Tendsto A_seq atTop (𝓝 (P.val * groupedRJCFMatrix d ℓ a_t b_t e k c_t hsum * P.inv))
      at hmul
    rwa [hP] at hmul
  have hA_mem : ∀ᶠ m in atTop,
      A_seq m ∈ realBundle (genericRJCFMatrix ht2 (a t) (b t) (c t)) := by
    filter_upwards [eventually_nodup_pertGroupedRJCF d ℓ a_t b_t e k c_t hsum hb_t hab_t hc_t]
      with m hnodup
    have hsim : Matrix.IsSimilar (pertGroupedRJCF d ℓ a_t b_t e k c_t hsum m) (A_seq m) :=
      ⟨P, rfl⟩
    have hnodup_A : ((A_seq m).map (algebraMap ℝ ℂ)).charpoly.roots.Nodup := by
      have hmap : ((A_seq m).map (algebraMap ℝ ℂ)).charpoly =
          ((pertGroupedRJCF d ℓ a_t b_t e k c_t hsum m).map (algebraMap ℝ ℂ)).charpoly := by
        rw [Matrix.charpoly_map, Matrix.charpoly_map, hsim.charpoly_eq]
      rwa [hmap]
    obtain ⟨t', ht', hmem'⟩ := exists_genericRJCFMatrix_of_nodup hnodup_A
    have hcard_gen := charpoly_roots_card_of_mem_realBundle_generic ht'
      (canonicalGenericB_pos t') (injective_canonicalGenericAB t')
      (injective_canonicalGenericC n t') hmem'
    have hcard_A : (A_seq m).charpoly.roots.card = n - 2 * t := by
      rw [← hsim.charpoly_eq, card_roots_pertGroupedRJCF d ℓ a_t b_t e k c_t hsum hb_t m,
        hreal_eq]
    have ht'_eq : t' = t := by omega
    subst ht'_eq
    rwa [realBundle_genericRJCFMatrix_eq ht2 (canonicalGenericB_pos t)
      (injective_canonicalGenericAB t) (injective_canonicalGenericC n t)
      (hb t ht2) (hab t ht2) (hc t ht2)] at hmem'
  exact ⟨t, ht, mem_closure_of_tendsto hA_tendsto hA_mem⟩

end Papers.arxiv_2601_15033
