module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangzhao Zhang, Sungyoon Kim, Erica Zhang,
   Yiqi Jiang, Mert Pilanci, "Optimizer-Induced Mode Connectivity: From AdamW to Muon",
   arXiv:2605.09991 (v1), https://arxiv.org/abs/2605.09991. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09991.Defs

import Mathlib.Topology.Connected.PathConnected

/-!
# Intra-Optimizer Connectivity for Frobenius and Spectral Norms (`arXiv:2605.09991v1`)

Sparse permutation-and-blending connectivity, neuron-merging reduction to non-mergeable
solutions, and intra-optimizer connectivity for Normalized GD with Momentum (`frobRegNorm`)
and Muon (`opRegNorm`) when `m ≥ 4 P`, for Fangzhao Zhang, Sungyoon Kim, Erica Zhang, Yiqi
Jiang, and Mert Pilanci, *Optimizer-Induced Mode Connectivity: From AdamW to Muon*
(`arXiv:2605.09991v1`), formalized under standard Lean axioms.

## Main declarations

- `activeNeuronCard`, `joinedIn_zero_inactive`: active-column count and continuous shrinkage
  of inactive neurons inside `twoLayerRegSolSet`.
- `lemma1_smaller`: continuous path connectivity inside `twoLayerRegSolSet` between any two
  points of a sparse subset `S` with `(activeNeuronCard p.1 : ℝ) ≤ m_star / 2`.
- `prop3_reduction`: continuous reduction path inside `twoLayerRegSolSet` from any solution to
  `nonMergeableSolSet` for `frobRegNorm` and `opRegNorm`.
- `joinedIn_twoLayerRegSolSet_of_ge`, `isPreconnected_twoLayerRegSolSet_of_ge`,
  `isPreconnected_regSolSet_of_ge`, `thm1_intra_rot`: intra-optimizer connectivity when
  `4 * patternCount X ≤ m`.

## Source correspondence

- `neurips_2026.tex`, `\label{Lemma1:smaller}` (lines 497–500)
  and `\label{AppxLemma1:smaller}` (lines 1152–1202), `\label{prop3:reduction}` (lines 514–517)
  and `\label{Appxprop3:reduction}` (lines 1204–1252), `\label{t1:intramode_rot_31}`
  (lines 521–524) and `\label{t1:intramode_rot}` (lines 1254–1260).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_09991

open Set
open scoped Matrix

/-! ### 1. Active Neuron Cardinality, Norm Bounds, and Path Helpers -/

section NormAndCardHelpers

/-- Number of active (nonzero-column) neurons in weight matrix `W`. -/
noncomputable def activeNeuronCard {ιD : Type*} {m : ℕ} (W : Matrix ιD (Fin m) ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i : Fin m ↦ weightCol W i ≠ 0).card

/-- Definitional characterization of `activeNeuronCard` as `Set.ncard`. -/
theorem activeNeuronCard_def {ιD : Type*} {m : ℕ} (W : Matrix ιD (Fin m) ℝ) :
    activeNeuronCard W = Set.ncard {i : Fin m | weightCol W i ≠ 0} := by
  classical
  rw [activeNeuronCard, Set.ncard_eq_toFinset_card']; congr 1; ext i; simp

theorem activeNeuronCard_le_card {ιD : Type*} {m : ℕ} (W : Matrix ιD (Fin m) ℝ) :
    activeNeuronCard W ≤ m := by
  classical
  simpa [activeNeuronCard] using Finset.card_filter_le (Finset.univ : Finset (Fin m)) _

theorem activeNeuronCard_le_of_imp {ιD : Type*} {m : ℕ} {W W' : Matrix ιD (Fin m) ℝ}
    (h : ∀ i, weightCol W' i ≠ 0 → weightCol W i ≠ 0) :
    activeNeuronCard W' ≤ activeNeuronCard W := by
  classical
  exact Finset.card_le_card fun i hi ↦ by simpa using h i (by simpa using hi)

theorem activeNeuronCard_lt_of_imp_of_exists {ιD : Type*} {m : ℕ} {W W' : Matrix ιD (Fin m) ℝ}
    (h : ∀ i, weightCol W' i ≠ 0 → weightCol W i ≠ 0)
    (hex : ∃ i, weightCol W i ≠ 0 ∧ weightCol W' i = 0) :
    activeNeuronCard W' < activeNeuronCard W := by
  classical
  rcases hex with ⟨i, hwi, hw'i⟩
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun j hj ↦ by
    simpa using h j (by simpa using hj)).mpr ⟨i, by simp [hwi], by simp [hw'i]⟩)

theorem activeNeuronCard_le_of_inj {ιD α : Type*} [Fintype α] {m : ℕ}
    {W : Matrix ιD (Fin m) ℝ} (f : Fin m → α)
    (hf : ∀ i j, weightCol W i ≠ 0 → weightCol W j ≠ 0 → f i = f j → i = j) :
    activeNeuronCard W ≤ Fintype.card α := by
  classical
  exact (Finset.card_le_card_of_injOn f (fun _ _ ↦ Finset.mem_univ _) fun i hi j hj hij ↦
    hf i j (by simpa using hi) (by simpa using hj) hij).trans (by rw [Finset.card_univ])

private lemma vecTwoNorm_transpose_mulVec_sq {ιD ιM : Type*} [Fintype ιD] [Fintype ιM]
    (W : Matrix ιD ιM ℝ) (x : ιD → ℝ) :
    vecTwoNorm (Wᵀ *ᵥ x) ^ 2 = ∑ k : ιM, (x ⬝ᵥ weightCol W k) ^ 2 := by
  rw [vecTwoNorm_sq_eq_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp [Matrix.mulVec, dotProduct, weightCol_apply, mul_comm]

theorem matOpNorm_le_of_colDot_sq_convex {ιD ιM : Type*} [Fintype ιD] [Fintype ιM]
    [DecidableEq ιM] {W W₁ W₂ : Matrix ιD ιM ℝ} {c₁ c₂ r : ℝ}
    (hc1 : 0 ≤ c₁) (hc2 : 0 ≤ c₂) (hsum : c₁ + c₂ = 1) (hr : 0 ≤ r)
    (h1 : matOpNorm W₁ ≤ r) (h2 : matOpNorm W₂ ≤ r)
    (hbound : ∀ x : ιD → ℝ, ∑ k : ιM, (x ⬝ᵥ weightCol W k) ^ 2 ≤
      c₁ * ∑ k : ιM, (x ⬝ᵥ weightCol W₁ k) ^ 2 +
        c₂ * ∑ k : ιM, (x ⬝ᵥ weightCol W₂ k) ^ 2) : matOpNorm W ≤ r := by
  let _ : DecidableEq ιD := Classical.decEq ιD; rw [← matOpNorm_transpose W]
  refine matOpNorm_le_of_mulVec_bound hr fun x ↦
    le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hr (vecTwoNorm_nonneg x)) ?_
  have hWi (U : Matrix ιD ιM ℝ) (hU : matOpNorm U ≤ r) :
      ∑ k : ιM, (x ⬝ᵥ weightCol U k) ^ 2 ≤ r ^ 2 * vecTwoNorm x ^ 2 := by
    rw [← vecTwoNorm_transpose_mulVec_sq, ← mul_pow]
    exact pow_le_pow_left₀ (vecTwoNorm_nonneg _) ((matOpNorm_mulVec_le Uᵀ x).trans
      (mul_le_mul_of_nonneg_right ((matOpNorm_transpose U).trans_le hU) (vecTwoNorm_nonneg x))) 2
  rw [vecTwoNorm_transpose_mulVec_sq, mul_pow]
  have hfin := add_le_add (mul_le_mul_of_nonneg_left (hWi W₁ h1) hc1)
    (mul_le_mul_of_nonneg_left (hWi W₂ h2) hc2)
  rw [← add_mul, hsum, one_mul] at hfin; exact (hbound x).trans hfin

theorem matOpNorm_le_of_colDot_sq_le {ιD ιM : Type*} [Fintype ιD] [Fintype ιM]
    [DecidableEq ιM] {W' W : Matrix ιD ιM ℝ}
    (hbound : ∀ x : ιD → ℝ,
      ∑ k : ιM, (x ⬝ᵥ weightCol W' k) ^ 2 ≤ ∑ k : ιM, (x ⬝ᵥ weightCol W k) ^ 2) :
    matOpNorm W' ≤ matOpNorm W :=
  matOpNorm_le_of_colDot_sq_convex zero_le_one le_rfl (add_zero 1) (matOpNorm_nonneg W)
    le_rfl le_rfl fun x ↦ by simpa only [one_mul, zero_mul, add_zero] using hbound x

theorem matOpNorm_colScale_le {ιD ιM : Type*} [Fintype ιD] [Fintype ιM] [DecidableEq ιM]
    (W : Matrix ιD ιM ℝ) (c : ιM → ℝ) (hc : ∀ j, |c j| ≤ 1) :
    matOpNorm (W * Matrix.diagonal c) ≤ matOpNorm W := by
  refine matOpNorm_le_of_colDot_sq_le fun x ↦ Finset.sum_le_sum fun k _ ↦ ?_
  rw [show weightCol (W * Matrix.diagonal c) k = c k • weightCol W k by
    ext i; simp [weightCol_apply, Matrix.mul_diagonal, mul_comm], dotProduct_smul, smul_eq_mul,
    mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [abs_le.mp (hc k)])

theorem matOpNorm_colPerm_eq {ιD ιM : Type*} [Fintype ιD] [Fintype ιM] [DecidableEq ιM]
    (W : Matrix ιD ιM ℝ) (σ : Equiv.Perm ιM) : matOpNorm (W.submatrix id σ) = matOpNorm W :=
  have h (x : ιD → ℝ) : ∑ k : ιM, (x ⬝ᵥ weightCol (W.submatrix id σ) k) ^ 2 =
      ∑ k : ιM, (x ⬝ᵥ weightCol W k) ^ 2 := Equiv.sum_comp σ fun k ↦ (x ⬝ᵥ weightCol W k) ^ 2
  le_antisymm (matOpNorm_le_of_colDot_sq_le fun x ↦ (h x).le)
    (matOpNorm_le_of_colDot_sq_le fun x ↦ (h x).ge)

theorem matFrobNorm_colPerm_eq {ιD ιM : Type*} [Fintype ιD] [Fintype ιM]
    (W : Matrix ιD ιM ℝ) (σ : Equiv.Perm ιM) : matFrobNorm (W.submatrix id σ) = matFrobNorm W := by
  rw [← Real.sqrt_sq (matFrobNorm_nonneg _), ← Real.sqrt_sq (matFrobNorm_nonneg W),
    matFrobNorm_sq_eq_sum_col, matFrobNorm_sq_eq_sum_col]
  exact congrArg Real.sqrt (Equiv.sum_comp σ fun j ↦ vecTwoNorm (fun i : ιD ↦ W i j) ^ 2)

theorem matMaxNorm_colPerm_eq {ιD ιM : Type*} [Fintype ιD] [Fintype ιM]
    (W : Matrix ιD ιM ℝ) (σ : Equiv.Perm ιM) : matMaxNorm (W.submatrix id σ) = matMaxNorm W :=
  le_antisymm
    ((matMaxNorm_le_iff (matMaxNorm_nonneg W)).2 fun i j ↦ abs_apply_le_matMaxNorm W i (σ j))
    ((matMaxNorm_le_iff (matMaxNorm_nonneg _)).2 fun i j ↦ by
      simpa [Matrix.submatrix_apply] using abs_apply_le_matMaxNorm (W.submatrix id σ) i (σ.symm j))

theorem vecTwoNorm_comp_equiv {ιM : Type*} [Fintype ιM] (v : ιM → ℝ) (σ : Equiv.Perm ιM) :
    vecTwoNorm (v ∘ σ) = vecTwoNorm v := by
  rw [← Real.sqrt_sq (vecTwoNorm_nonneg _), ← Real.sqrt_sq (vecTwoNorm_nonneg v),
    vecTwoNorm_sq_eq_sum, vecTwoNorm_sq_eq_sum]
  exact congrArg Real.sqrt (Equiv.sum_comp σ fun j ↦ v j ^ 2)

theorem vecInfNorm_comp_equiv {ιM : Type*} [Fintype ιM] (v : ιM → ℝ) (σ : Equiv.Perm ιM) :
    vecInfNorm (v ∘ σ) = vecInfNorm v :=
  le_antisymm
    ((vecInfNorm_le_iff (vecInfNorm_nonneg v)).2 fun i ↦ abs_apply_le_vecInfNorm v (σ i))
    ((vecInfNorm_le_iff (vecInfNorm_nonneg _)).2 fun i ↦ by
      simpa only [Function.comp_apply, σ.apply_symm_apply] using
        abs_apply_le_vecInfNorm (v ∘ σ) (σ.symm i))

theorem twoLayerReLU_colPerm_eq {ιN ιD ιM : Type*} [Fintype ιD] [Fintype ιM]
    (X : Matrix ιN ιD ℝ) (W : Matrix ιD ιM ℝ) (α : ιM → ℝ) (σ : Equiv.Perm ιM) :
    twoLayerReLU X (W.submatrix id σ) (α ∘ σ) = twoLayerReLU X W α := by
  ext r; simp only [twoLayerReLU_eq_sum_col]
  exact Equiv.sum_comp σ fun k ↦ relu ((X *ᵥ weightCol W k) r) * α k

private lemma mem_twoLayerRegSolSet_colPerm {ιN ιD : Type*} [Fintype ιD] {m : ℕ}
    {X : Matrix ιN ιD ℝ} {y : ιN → ℝ} {R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ}
    (hR : R = frobRegNorm ∨ R = maxRegNorm ∨ R = opRegNorm) {lam : ℝ}
    {A : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)} (hA : A ∈ twoLayerRegSolSet X y R lam)
    (σ : Equiv.Perm (Fin m)) : (A.1.submatrix id σ, A.2 ∘ σ) ∈ twoLayerRegSolSet X y R lam := by
  rw [mem_twoLayerRegSolSet_iff] at hA ⊢
  refine ⟨(twoLayerReLU_colPerm_eq X A.1 A.2 σ).trans hA.1, ?_⟩
  rcases hR with rfl | rfl | rfl <;>
    simpa [frobRegNorm_def, maxRegNorm_def, opRegNorm_def, matFrobNorm_colPerm_eq,
      matMaxNorm_colPerm_eq, matOpNorm_colPerm_eq, vecTwoNorm_comp_equiv, vecInfNorm_comp_equiv]
      using hA.2

private lemma joinedIn_of_curve {E : Type*} [TopologicalSpace E] {F : Set E} {a b : E}
    (γ : ℝ → E) (hcont : ContinuousOn γ (Icc 0 1)) (h0 : γ 0 = a) (h1 : γ 1 = b)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ F) : JoinedIn F a b :=
  ⟨⟨⟨fun t ↦ γ t, continuousOn_iff_continuous_domRestrict.mp hcont⟩,
    by simpa using h0, by simpa using h1⟩, fun t ↦ hmem t t.2⟩

private lemma sum_le_of_pair_le {m : ℕ} {i j : Fin m} (hij : i ≠ j) (f g : Fin m → ℝ)
    (hpair : f i + f j ≤ g i + g j) (hrest : ∀ k, k ≠ i → k ≠ j → f k = g k) :
    ∑ k : Fin m, f k ≤ ∑ k : Fin m, g k := by
  have hsub : ({i, j} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub, Finset.sum_pair hij, Finset.sum_pair hij,
    Finset.sum_congr rfl fun k hk ↦
      have ⟨hki, hkj⟩ : k ≠ i ∧ k ≠ j := by simpa using hk
      hrest k hki hkj]
  linarith

private lemma sum_eq_of_pair_eq {m : ℕ} {i j : Fin m} (hij : i ≠ j) (f g : Fin m → ℝ)
    (hpair : f i + f j = g i + g j) (hrest : ∀ k, k ≠ i → k ≠ j → f k = g k) :
    ∑ k : Fin m, f k = ∑ k : Fin m, g k :=
  le_antisymm (sum_le_of_pair_le hij f g hpair.le hrest)
    (sum_le_of_pair_le hij g f hpair.symm.le fun k hki hkj ↦ (hrest k hki hkj).symm)

private lemma regNorm_colScale_le {ιD : Type*} [Fintype ιD] {m : ℕ}
    {R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ}
    (hR : R = frobRegNorm ∨ R = maxRegNorm ∨ R = opRegNorm) (W : Matrix ιD (Fin m) ℝ)
    (α c d : Fin m → ℝ) (hc : ∀ k, |c k| ≤ 1) (hd : ∀ k, |d k| ≤ 1) :
    R (Matrix.of fun r k ↦ W r k * c k, fun k ↦ d k * α k) ≤ R (W, α) := by
  have hW r k : |W r k * c k| ≤ |W r k| := by
    simpa [abs_mul] using mul_le_of_le_one_right (abs_nonneg _) (hc k)
  have ha k : |d k * α k| ≤ |α k| := by
    simpa [abs_mul] using mul_le_of_le_one_left (abs_nonneg _) (hd k)
  have hvec2 : vecTwoNorm (fun k ↦ d k * α k) ≤ vecTwoNorm α := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (vecTwoNorm_nonneg α) ?_
    rw [vecTwoNorm_sq_eq_sum, vecTwoNorm_sq_eq_sum]
    exact Finset.sum_le_sum fun k _ ↦ by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (ha k) 2
  rcases hR with rfl | rfl | rfl
  · rw [frobRegNorm_def]
    refine max_le_max (le_of_pow_le_pow_left₀ two_ne_zero (matFrobNorm_nonneg W) ?_) hvec2
    rw [matFrobNorm_sq_eq_sum, matFrobNorm_sq_eq_sum]
    exact Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun k _ ↦ by
      simpa only [Matrix.of_apply, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hW r k) 2
  · rw [maxRegNorm_def]
    exact max_le_max ((matMaxNorm_le_iff (matMaxNorm_nonneg W)).2 fun r k ↦
      (hW r k).trans (abs_apply_le_matMaxNorm W r k)) ((vecInfNorm_le_iff (vecInfNorm_nonneg α)).2
      fun k ↦ (ha k).trans (abs_apply_le_vecInfNorm α k))
  · rw [opRegNorm_def, show Matrix.of (fun r k ↦ W r k * c k) = W * Matrix.diagonal c from
      Matrix.ext fun r k ↦ by simp [Matrix.mul_diagonal]]
    exact max_le_max (matOpNorm_colScale_le W c hc) hvec2

/-- Shrink inactive weights and second-layer scalars to zero along a continuous path in
`twoLayerRegSolSet X y R lam`. -/
theorem joinedIn_zero_inactive {ιN ιD : Type*} [Fintype ιD] {m : ℕ}
    {X : Matrix ιN ιD ℝ} {y : ιN → ℝ} {R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ}
    (hR : R = frobRegNorm ∨ R = maxRegNorm ∨ R = opRegNorm) {lam : ℝ}
    {A : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)} (hA : A ∈ twoLayerRegSolSet X y R lam) :
    ∃ A' ∈ twoLayerRegSolSet X y R lam, HasInactiveRemoved A'.1 A'.2 ∧
      activeNeuronCard A'.1 ≤ activeNeuronCard A.1 ∧
      JoinedIn (twoLayerRegSolSet X y R lam) A A' := by
  classical
  let W := A.1; let α := A.2
  let γ : ℝ → Matrix ιD (Fin m) ℝ × (Fin m → ℝ) := fun t ↦
    (Matrix.of fun r k ↦ W r k * (if α k = 0 then 1 - t else 1),
     fun k ↦ (if weightCol W k = 0 then 1 - t else 1) * α k)
  have hcont : Continuous γ := Continuous.prodMk (continuous_pi fun _ ↦ continuous_pi fun _ ↦ by
    simp only [Matrix.of_apply]; split_ifs <;> fun_prop)
    (continuous_pi fun _ ↦ by split_ifs <;> fun_prop)
  have hmem t (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ twoLayerRegSolSet X y R lam := by
    rw [mem_twoLayerRegSolSet_iff] at hA ⊢; refine ⟨?_, ?_⟩
    · rw [← hA.1]; ext r; simp only [twoLayerReLU_eq_sum_col]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hw : weightCol W k = 0
      · have hW0 : weightCol (γ t).1 k = 0 := by
          ext i; simp [γ, weightCol_apply, show W i k = 0 from congrFun hw i]
        rw [hW0, show weightCol A.1 k = 0 from hw]; simp
      · by_cases ha : α k = 0
        · simp [γ, hw, ha, show A.2 k = 0 from ha]
        · rw [show weightCol (γ t).1 k = weightCol W k by ext i; simp [γ, weightCol_apply, ha],
            show (γ t).2 k = α k by simp [γ, hw]]
    · have hc1 : |1 - t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      exact (regNorm_colScale_le hR W α _ _ (fun k ↦ by split_ifs <;> simp [hc1])
        (fun k ↦ by split_ifs <;> simp [hc1])).trans hA.2
  refine ⟨γ 1, hmem 1 ⟨zero_le_one, le_rfl⟩, ?_, activeNeuronCard_le_of_imp fun k hk hw0 ↦
    hk (by ext r; simp [γ, weightCol_apply, show W r k = 0 from congrFun hw0 r]),
    joinedIn_of_curve γ hcont.continuousOn (by ext r k <;> simp [γ, W, α]) rfl hmem⟩
  rw [hasInactiveRemoved_iff_iff]; intro k
  have hW1 : weightCol (γ 1).1 k = if α k = 0 then 0 else weightCol W k := by
    ext r; simp [γ, weightCol_apply]; split_ifs <;> simp
  have ha1 : (γ 1).2 k = if weightCol W k = 0 then 0 else α k := by
    dsimp only [γ]; split_ifs <;> simp
  by_cases hw0 : weightCol W k = 0 <;> by_cases ha0 : α k = 0 <;> simp [hW1, ha1, hw0, ha0]

end NormAndCardHelpers

/-! ### 2. Sparse Solution Connectivity -/

section SparseConnectivity

private lemma relu_sqrt_mul_sqrt {c x y : ℝ} (hc : 0 ≤ c) :
    relu (Real.sqrt c * x) * (Real.sqrt c * y) = c * (relu x * y) := by
  rw [relu_pos_smul (Real.sqrt_nonneg _),
    show Real.sqrt c * relu x * (Real.sqrt c * y) = Real.sqrt c ^ 2 * (relu x * y) by ring,
    Real.sq_sqrt hc]

private lemma sum_sq_blend_eq {m : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (f g h : Fin m → ℝ)
    (hfg : ∀ k, (f k = g k ∧ g k = h k) ∨ (h k = 0 ∧ f k = Real.sqrt (1 - t) * g k) ∨
      (g k = 0 ∧ f k = Real.sqrt t * h k)) :
    ∑ k : Fin m, f k ^ 2 = (1 - t) * ∑ k : Fin m, g k ^ 2 + t * ∑ k : Fin m, h k ^ 2 := by
  have hterm (k : Fin m) : f k ^ 2 = (1 - t) * g k ^ 2 + t * h k ^ 2 := by
    rcases hfg k with ⟨h1, h2⟩ | ⟨h0, hf⟩ | ⟨h0, hf⟩
    · rw [h1, h2]; ring
    · rw [hf, h0, mul_pow, Real.sq_sqrt (sub_nonneg.mpr ht1)]; ring
    · rw [hf, h0, mul_pow, Real.sq_sqrt ht0]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]

private lemma joinedIn_sqrt_blend {ιN ιD : Type*} [Fintype ιD] {m : ℕ}
    {X : Matrix ιN ιD ℝ} {y : ιN → ℝ} {R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ}
    (hR : R = frobRegNorm ∨ R = maxRegNorm ∨ R = opRegNorm) {lam : ℝ}
    {A B : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)}
    (hA : A ∈ twoLayerRegSolSet X y R lam) (hB : B ∈ twoLayerRegSolSet X y R lam)
    (hcompat : ∀ k : Fin m, (weightCol A.1 k = weightCol B.1 k ∧ A.2 k = B.2 k) ∨
      (weightCol B.1 k = 0 ∧ B.2 k = 0) ∨ (weightCol A.1 k = 0 ∧ A.2 k = 0)) :
    JoinedIn (twoLayerRegSolSet X y R lam) A B := by
  classical
  let same (k : Fin m) : Prop := weightCol A.1 k = weightCol B.1 k ∧ A.2 k = B.2 k
  let γ : ℝ → Matrix ιD (Fin m) ℝ × (Fin m → ℝ) := fun t ↦
    (Matrix.of fun r k ↦ if same k then A.1 r k else
        Real.sqrt (1 - t) * A.1 r k + Real.sqrt t * B.1 r k,
     fun k ↦ if same k then A.2 k else Real.sqrt (1 - t) * A.2 k + Real.sqrt t * B.2 k)
  have hcont : Continuous γ := Continuous.prodMk (continuous_pi fun _ ↦ continuous_pi fun _ ↦ by
    simp only [Matrix.of_apply]; split_ifs <;> fun_prop)
    (continuous_pi fun _ ↦ by split_ifs <;> fun_prop)
  have h0 : γ 0 = A := Prod.ext (Matrix.ext fun r k ↦ by
    dsimp only [γ, Matrix.of_apply]; split_ifs <;> simp)
    (funext fun k ↦ by dsimp only [γ]; split_ifs <;> simp)
  have h1 : γ 1 = B := Prod.ext (Matrix.ext fun r k ↦ by
    dsimp only [γ, Matrix.of_apply]; split_ifs with hs <;> [exact congrFun hs.1 r; simp])
    (funext fun k ↦ by dsimp only [γ]; split_ifs with hs <;> [exact hs.2; simp])
  have hmem t (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ twoLayerRegSolSet X y R lam := by
    rw [mem_twoLayerRegSolSet_iff] at hA hB ⊢; have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hcase k : (weightCol (γ t).1 k = weightCol A.1 k ∧ weightCol A.1 k = weightCol B.1 k ∧
          (γ t).2 k = A.2 k ∧ A.2 k = B.2 k) ∨
        (weightCol B.1 k = 0 ∧ B.2 k = 0 ∧ weightCol (γ t).1 k = Real.sqrt (1 - t) •
          weightCol A.1 k ∧ (γ t).2 k = Real.sqrt (1 - t) * A.2 k) ∨
        (weightCol A.1 k = 0 ∧ A.2 k = 0 ∧ weightCol (γ t).1 k = Real.sqrt t •
          weightCol B.1 k ∧ (γ t).2 k = Real.sqrt t * B.2 k) := by
      by_cases hs : same k
      · exact Or.inl ⟨by ext r; simp [γ, weightCol_apply, hs], hs.1, by simp [γ, hs], hs.2⟩
      · rcases hcompat k with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact absurd h hs
        · exact Or.inr (Or.inl ⟨h1, h2, by ext r; simp [γ, weightCol_apply, hs,
            show B.1 r k = 0 from congrFun h1 r], by simp [γ, hs, h2]⟩)
        · exact Or.inr (Or.inr ⟨h1, h2, by ext r; simp [γ, weightCol_apply, hs,
            show A.1 r k = 0 from congrFun h1 r], by simp [γ, hs, h2]⟩)
    refine ⟨?_, ?_⟩
    · ext r; simp only [twoLayerReLU_eq_sum_col]
      have hterm k : relu ((X *ᵥ weightCol (γ t).1 k) r) * (γ t).2 k =
          (1 - t) * (relu ((X *ᵥ weightCol A.1 k) r) * A.2 k) +
            t * (relu ((X *ᵥ weightCol B.1 k) r) * B.2 k) := by
        rcases hcase k with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
        · rw [h1, h3, h2, h4]; ring
        · simp [h1, h2, h3, h4, Matrix.mulVec_smul, relu_sqrt_mul_sqrt h1mt]
        · simp [h1, h2, h3, h4, Matrix.mulVec_smul, relu_sqrt_mul_sqrt ht.1]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← twoLayerReLU_eq_sum_col,
        hA.1, hB.1]; ring
    · have hlam : 0 ≤ 1 / lam := by
        rcases hR with rfl | rfl | rfl; exacts [(frobRegNorm_nonneg A).trans hA.2,
          (maxRegNorm_nonneg A).trans hA.2, (opRegNorm_nonneg A).trans hA.2]
      have hblend {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ 1 / lam) (hb : b ≤ 1 / lam) :
          (1 - t) * a ^ 2 + t * b ^ 2 ≤ (1 / lam) ^ 2 := by
        nlinarith [ht.1, h1mt, pow_le_pow_left₀ ha0 ha 2, pow_le_pow_left₀ hb0 hb 2]
      have hvec2 (hA2 : vecTwoNorm A.2 ≤ 1 / lam) (hB2 : vecTwoNorm B.2 ≤ 1 / lam) :
          vecTwoNorm (γ t).2 ≤ 1 / lam := by
        refine le_of_pow_le_pow_left₀ two_ne_zero hlam ?_
        rw [vecTwoNorm_sq_eq_sum, sum_sq_blend_eq ht.1 ht.2 (γ t).2 A.2 B.2 fun k ↦ by
          rcases hcase k with ⟨_, _, h3, h4⟩ | ⟨_, h2, _, h4⟩ | ⟨_, h2, _, h4⟩
          exacts [Or.inl ⟨h3, h4⟩, Or.inr (Or.inl ⟨h2, h4⟩), Or.inr (Or.inr ⟨h2, h4⟩)],
          ← vecTwoNorm_sq_eq_sum, ← vecTwoNorm_sq_eq_sum]
        exact hblend (vecTwoNorm_nonneg _) (vecTwoNorm_nonneg _) hA2 hB2
      rcases hR with rfl | rfl | rfl
      · rw [frobRegNorm_def] at hA hB ⊢
        refine max_le (le_of_pow_le_pow_left₀ two_ne_zero hlam ?_)
          (hvec2 ((le_max_right _ _).trans hA.2) ((le_max_right _ _).trans hB.2))
        have hsum := sum_sq_blend_eq ht.1 ht.2 (fun k ↦ vecTwoNorm (weightCol (γ t).1 k))
          (fun k ↦ vecTwoNorm (weightCol A.1 k)) (fun k ↦ vecTwoNorm (weightCol B.1 k)) fun k ↦ by
            rcases hcase k with ⟨h1, h2, _, _⟩ | ⟨h1, _, h3, _⟩ | ⟨h1, _, h3, _⟩
            exacts [Or.inl ⟨congrArg vecTwoNorm h1, congrArg vecTwoNorm h2⟩,
              Or.inr (Or.inl ⟨by rw [h1, vecTwoNorm_zero], by rw [h3, vecTwoNorm_smul,
                abs_of_nonneg (Real.sqrt_nonneg _)]⟩), Or.inr (Or.inr
              ⟨by rw [h1, vecTwoNorm_zero], by rw [h3, vecTwoNorm_smul,
                abs_of_nonneg (Real.sqrt_nonneg _)]⟩)]
        simp only [weightCol_def] at hsum
        rw [matFrobNorm_sq_eq_sum_col, hsum, ← matFrobNorm_sq_eq_sum_col,
          ← matFrobNorm_sq_eq_sum_col]
        exact hblend (matFrobNorm_nonneg _) (matFrobNorm_nonneg _)
          ((le_max_left _ _).trans hA.2) ((le_max_left _ _).trans hB.2)
      · rw [maxRegNorm_def] at hA hB ⊢
        have hmx (k : Fin m) {x y : ℝ} (h0 : ¬ same k → y = 0 ∨ x = 0)
            (hx : |x| ≤ 1 / lam) (hy : |y| ≤ 1 / lam) :
            |(if same k then x else Real.sqrt (1 - t) * x + Real.sqrt t * y)| ≤ 1 / lam := by
          split_ifs with h
          · exact hx
          · rcases h0 h with rfl | rfl <;> simp only [mul_zero, add_zero, zero_add, abs_mul,
              abs_of_nonneg (Real.sqrt_nonneg _)]
            exacts [(mul_le_of_le_one_left (abs_nonneg _)
              (Real.sqrt_le_one.mpr (by linarith [ht.1]))).trans hx,
              (mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.mpr ht.2)).trans hy]
        refine max_le ((matMaxNorm_le_iff hlam).2 fun r k ↦ hmx k (fun hs ↦ (hcompat k).elim
          (fun h ↦ absurd h hs) (Or.imp (congrFun ·.1 r) (congrFun ·.1 r)))
          ((abs_apply_le_matMaxNorm A.1 r k).trans ((le_max_left _ _).trans hA.2))
          ((abs_apply_le_matMaxNorm B.1 r k).trans ((le_max_left _ _).trans hB.2)))
          ((vecInfNorm_le_iff hlam).2 fun k ↦ hmx k (fun hs ↦ (hcompat k).elim
            (fun h ↦ absurd h hs) (Or.imp And.right And.right))
            ((abs_apply_le_vecInfNorm A.2 k).trans ((le_max_right _ _).trans hA.2))
            ((abs_apply_le_vecInfNorm B.2 k).trans ((le_max_right _ _).trans hB.2)))
      · rw [opRegNorm_def] at hA hB ⊢
        refine max_le (matOpNorm_le_of_colDot_sq_convex h1mt ht.1 (by ring) hlam
          ((le_max_left _ _).trans hA.2) ((le_max_left _ _).trans hB.2) fun x ↦ ?_)
          (hvec2 ((le_max_right _ _).trans hA.2) ((le_max_right _ _).trans hB.2))
        refine (sum_sq_blend_eq ht.1 ht.2 (fun k ↦ x ⬝ᵥ weightCol (γ t).1 k)
          (fun k ↦ x ⬝ᵥ weightCol A.1 k) (fun k ↦ x ⬝ᵥ weightCol B.1 k) fun k ↦ ?_).le
        rcases hcase k with ⟨h1, h2, _, _⟩ | ⟨h1, _, h3, _⟩ | ⟨h1, _, h3, _⟩
        exacts [Or.inl ⟨by rw [h1], by rw [h2]⟩, Or.inr (Or.inl ⟨by rw [h1, dotProduct_zero],
          by rw [h3, dotProduct_smul, smul_eq_mul]⟩), Or.inr (Or.inr
          ⟨by rw [h1, dotProduct_zero], by rw [h3, dotProduct_smul, smul_eq_mul]⟩)]
  exact joinedIn_of_curve γ hcont.continuousOn h0 h1 hmem

private lemma joinedIn_swap {ιN ιD : Type*} [Fintype ιD] {m : ℕ}
    {X : Matrix ιN ιD ℝ} {y : ιN → ℝ} {R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ}
    (hR : R = frobRegNorm ∨ R = maxRegNorm ∨ R = opRegNorm) {lam : ℝ}
    {A : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)} (hA : A ∈ twoLayerRegSolSet X y R lam)
    {i j : Fin m} (hwj : weightCol A.1 j = 0) (haj : A.2 j = 0) :
    JoinedIn (twoLayerRegSolSet X y R lam) A
      (A.1.submatrix id (Equiv.swap i j), A.2 ∘ Equiv.swap i j) := by
  let σ := Equiv.swap i j
  refine joinedIn_sqrt_blend hR hA (mem_twoLayerRegSolSet_colPerm hR hA σ) fun k ↦ ?_
  by_cases hki : k = i
  · subst hki; exact Or.inr (Or.inl ⟨by simpa [weightCol_def, σ] using hwj, by simpa [σ] using haj⟩)
  · by_cases hkj : k = j
    · subst hkj; exact Or.inr (Or.inr ⟨hwj, haj⟩)
    · exact Or.inl ⟨by simp [weightCol_def, Equiv.swap_apply_of_ne_of_ne hki hkj],
        by simp [Equiv.swap_apply_of_ne_of_ne hki hkj]⟩

private lemma hasInactiveRemoved_colPerm {ιD : Type*} {m : ℕ}
    {W : Matrix ιD (Fin m) ℝ} {α : Fin m → ℝ} (h : HasInactiveRemoved W α)
    (σ : Equiv.Perm (Fin m)) : HasInactiveRemoved (W.submatrix id σ) (α ∘ σ) := by
  rw [hasInactiveRemoved_def] at h ⊢
  intro k hk; simpa [weightCol_def] using h (σ k) (by simpa [weightCol_def] using hk)

private lemma activeNeuronCard_colPerm {ιD : Type*} {m : ℕ}
    (W : Matrix ιD (Fin m) ℝ) (σ : Equiv.Perm (Fin m)) :
    activeNeuronCard (W.submatrix id σ) = activeNeuronCard W := by
  classical
  refine Finset.card_equiv σ fun k ↦ ?_; simp [weightCol_def, funext_iff]

private lemma card_filter_lt_eq {m cap : ℕ} (hcap : cap ≤ m) :
    (Finset.univ.filter fun i : Fin m ↦ i.1 < cap).card = cap := by
  rw [show (Finset.univ.filter fun i : Fin m ↦ i.1 < cap) = Finset.univ.image (Fin.castLE hcap) by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩,
    Finset.card_image_of_injective _ (Fin.castLE_injective hcap), Finset.card_fin]

private lemma joinedIn_clear_pred {ιN ιD : Type*} [Fintype ιD] {m : ℕ}
    {X : Matrix ιN ιD ℝ} {y : ιN → ℝ} {R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ}
    (hR : R = frobRegNorm ∨ R = maxRegNorm ∨ R = opRegNorm) (lam : ℝ) (c : ℕ)
    (P : Fin m → Prop) [DecidablePred P]
    (hP : c ≤ (Finset.univ.filter fun i : Fin m ↦ ¬ P i).card) :
    ∀ n : ℕ, ∀ A ∈ twoLayerRegSolSet X y R lam,
      HasInactiveRemoved A.1 A.2 → activeNeuronCard A.1 ≤ c →
      (Finset.univ.filter fun j : Fin m ↦ P j ∧ weightCol A.1 j ≠ 0).card = n →
      ∃ A' ∈ twoLayerRegSolSet X y R lam,
        JoinedIn (twoLayerRegSolSet X y R lam) A A' ∧ HasInactiveRemoved A'.1 A'.2 ∧
          ∀ j : Fin m, P j → weightCol A'.1 j = 0 ∧ A'.2 j = 0 := by
  classical
  intro n; induction n with
  | zero =>
    intro A hA hrem _ hcard
    refine ⟨A, hA, JoinedIn.refl hA, hrem, fun j hj ↦ (hasInactiveRemoved_def A.1 A.2).mp hrem j
      (Or.inl (by_contra fun hne ↦ Finset.notMem_empty j (Finset.card_eq_zero.mp hcard ▸
        by simp [hj, hne])))⟩
  | succ n ih =>
    intro A hA hrem hact hcard
    rcases Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun j : Fin m ↦ P j ∧
      weightCol A.1 j ≠ 0).card) with ⟨j, hj⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    let U := Finset.univ.filter fun i : Fin m ↦ ¬ P i
    let Act := Finset.univ.filter fun i : Fin m ↦ weightCol A.1 i ≠ 0
    have hlt : (U ∩ Act).card < U.card := (Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset Finset.inter_subset_right).mpr
        ⟨j, by simp [Act, hj.2], by simp [U, hj.1]⟩)).trans_le
      ((by simpa [Act, activeNeuronCard] using hact : Act.card ≤ c).trans hP)
    have hUAct := Finset.card_inter_add_card_sdiff U Act
    rcases Finset.card_pos.mp (by omega : 0 < (U \ Act).card) with ⟨i, hi⟩
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, not_not, U, Act]
      at hi
    have hai : A.2 i = 0 := ((hasInactiveRemoved_def A.1 A.2).mp hrem i (Or.inl hi.2)).2
    let σ := Equiv.swap j i; let A₁ := (A.1.submatrix id σ, A.2 ∘ σ)
    have hcard₁ : (Finset.univ.filter fun r : Fin m ↦ P r ∧ weightCol A₁.1 r ≠ 0).card = n := by
      rw [show (Finset.univ.filter fun r : Fin m ↦ P r ∧ weightCol A₁.1 r ≠ 0) =
          (Finset.univ.filter fun r : Fin m ↦ P r ∧ weightCol A.1 r ≠ 0).erase j by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        change P r ∧ weightCol A.1 (σ r) ≠ 0 ↔ r ≠ j ∧ P r ∧ weightCol A.1 r ≠ 0
        by_cases hrj : r = j
        · subst hrj; simp [σ, hi.2]
        · by_cases hri : r = i
          · subst hri; simp [σ, hi.1]
          · simp [σ, Equiv.swap_apply_of_ne_of_ne hrj hri, hrj],
        Finset.card_erase_of_mem (by simp [hj.1, hj.2]), hcard, Nat.add_sub_cancel]
    rcases ih A₁ (mem_twoLayerRegSolSet_colPerm hR hA σ) (hasInactiveRemoved_colPerm hrem σ)
      ((activeNeuronCard_colPerm A.1 σ).symm ▸ hact) hcard₁ with ⟨A', hA', hA₁A', hrem', hsupp⟩
    exact ⟨A', hA', (joinedIn_swap hR hA hi.2 hai (i := j)).trans hA₁A', hrem', hsupp⟩

/-- Any two points in a sparse subset `S ⊆ twoLayerRegSolSet X y R lam` whose active neuron
count satisfies `(activeNeuronCard p.1 : ℝ) ≤ (m_star : ℝ) / 2` (with `m_star ≤ m` and
`R ∈ {frobRegNorm, maxRegNorm, opRegNorm}`) are joined by a continuous path inside
`twoLayerRegSolSet X y R lam`. -/
theorem lemma1_smaller {ιN ιD : Type*} [Fintype ιD] {m m_star : ℕ}
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ)
    {R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ}
    (hR : R = frobRegNorm ∨ R = maxRegNorm ∨ R = opRegNorm) (lam : ℝ)
    (hm : m_star ≤ m) {S : Set (Matrix ιD (Fin m) ℝ × (Fin m → ℝ))}
    (hS : S ⊆ twoLayerRegSolSet X y R lam)
    (hsparse : ∀ p ∈ S, (activeNeuronCard p.1 : ℝ) ≤ (m_star : ℝ) / 2)
    {A B : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)} (hA : A ∈ S) (hB : B ∈ S) :
    JoinedIn (twoLayerRegSolSet X y R lam) A B := by
  classical
  have hsp_nat (p : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)) (hp : p ∈ S) :
      activeNeuronCard p.1 ≤ m_star / 2 := by
    have h2 : ((2 * activeNeuronCard p.1 : ℕ) : ℝ) ≤ (m_star : ℝ) := by
      push_cast; linarith [hsparse p hp]
    have h2n : 2 * activeNeuronCard p.1 ≤ m_star := by exact_mod_cast h2
    omega
  have hc1 : m_star / 2 ≤ (Finset.univ.filter fun i : Fin m ↦ ¬ m_star / 2 ≤ i.1).card := by
    rw [show (Finset.univ.filter fun i : Fin m ↦ ¬ m_star / 2 ≤ i.1) =
        Finset.univ.filter fun i : Fin m ↦ i.1 < m_star / 2 by ext i; simp,
      card_filter_lt_eq (by omega)]
  have hc2 : m_star / 2 ≤ (Finset.univ.filter fun i : Fin m ↦ ¬ i.1 < m_star / 2).card := by
    rw [show (Finset.univ.filter fun i : Fin m ↦ ¬ i.1 < m_star / 2) =
        (Finset.univ.filter fun i : Fin m ↦ i.1 < m_star / 2)ᶜ by ext i; simp,
      Finset.card_compl, Fintype.card_fin, card_filter_lt_eq (by omega)]; omega
  rcases joinedIn_zero_inactive hR (hS hA) with ⟨A₀, hA₀, hremA, hactA, hAA₀⟩
  rcases joinedIn_zero_inactive hR (hS hB) with ⟨B₀, hB₀, hremB, hactB, hBB₀⟩
  rcases joinedIn_clear_pred hR lam (m_star / 2) (fun j ↦ m_star / 2 ≤ j.1) hc1 _ A₀ hA₀ hremA
    (hactA.trans (hsp_nat A hA)) rfl with ⟨A₁, hA₁, hA₀A₁, _, hsuppA⟩
  rcases joinedIn_clear_pred hR lam (m_star / 2) (fun j ↦ j.1 < m_star / 2) hc2 _ B₀ hB₀ hremB
    (hactB.trans (hsp_nat B hB)) rfl with ⟨B₁, hB₁, hB₀B₁, _, hsuppB⟩
  refine (hAA₀.trans hA₀A₁).trans ((joinedIn_sqrt_blend hR hA₁ hB₁ fun k ↦ ?_).trans
    (hBB₀.trans hB₀B₁).symm)
  by_cases hk : k.1 < m_star / 2
  · exact Or.inr (Or.inl (hsuppB k hk))
  · exact Or.inr (Or.inr (hsuppA k (not_lt.mp hk)))

end SparseConnectivity

/-! ### 3. Reduction to Non-Mergeable Solutions and Intra-Optimizer Connectivity -/

section IntraRotMain

private lemma relu_add_same_sign {u v a b : ℝ}
    (hsgn : 0 ≤ u ↔ 0 ≤ v) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    relu (a * u + b * v) = a * relu u + b * relu v := by
  by_cases hu : 0 ≤ u
  · have hv := hsgn.mp hu
    rw [relu_of_nonneg hu, relu_of_nonneg hv, relu_of_nonneg (by positivity)]
  · have hv' : v ≤ 0 := le_of_not_ge (mt hsgn.mpr hu)
    rw [relu_of_nonpos (le_of_not_ge hu), relu_of_nonpos hv', relu_of_nonpos
      (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_ge hu))
        (mul_nonpos_of_nonneg_of_nonpos hb hv')), mul_zero, mul_zero, add_zero]

private lemma merge_cs_ineq {t a b u v : ℝ} (ht0 : 0 ≤ t) (hb : b ≠ 0) :
    (1 - t) * u ^ 2 + ((t * |a| * u + |b| * v) / Real.sqrt (b ^ 2 + t * a ^ 2)) ^ 2 ≤
      u ^ 2 + v ^ 2 := by
  have hd2 : 0 < b ^ 2 + t * a ^ 2 := by positivity
  have hcs : (t * |a| * u + |b| * v) ^ 2 ≤ (t * u ^ 2 + v ^ 2) * (b ^ 2 + t * a ^ 2) := by
    have hdiff : (t * u ^ 2 + v ^ 2) * (b ^ 2 + t * a ^ 2) - (t * |a| * u + |b| * v) ^ 2 =
        t * (|a| * v - |b| * u) ^ 2 := by rw [← sq_abs a, ← sq_abs b]; ring
    nlinarith [mul_nonneg ht0 (sq_nonneg (|a| * v - |b| * u))]
  rw [div_pow, Real.sq_sqrt hd2.le]; linarith [(div_le_iff₀ hd2).mpr hcs]

private lemma joinedIn_merge_step {ιN ιD : Type*} [Fintype ιD] {m : ℕ}
    {X : Matrix ιN ιD ℝ} {y : ιN → ℝ} {R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ}
    (hR : R = frobRegNorm ∨ R = opRegNorm) {lam : ℝ}
    {A : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)} (hA : A ∈ twoLayerRegSolSet X y R lam)
    {i j : Fin m} (hij : i ≠ j) (hwi : weightCol A.1 i ≠ 0)
    (hwj : weightCol A.1 j ≠ 0) (haj : A.2 j ≠ 0)
    (hpat : actPattern X (weightCol A.1 i) = actPattern X (weightCol A.1 j))
    (hsgn : (0 ≤ A.2 i) = (0 ≤ A.2 j)) :
    ∃ A' ∈ twoLayerRegSolSet X y R lam, JoinedIn (twoLayerRegSolSet X y R lam) A A' ∧
      activeNeuronCard A'.1 < activeNeuronCard A.1 := by
  let W := A.1; let α := A.2; let s : ℝ := if 0 ≤ α i then 1 else -1
  have hs_sq : s ^ 2 = 1 := by by_cases h : 0 ≤ α i <;> simp [s, h]
  have hs_ai : |α i| * s = α i := by
    by_cases h : 0 ≤ α i <;> simp [s, h, abs_of_nonneg, abs_of_neg, lt_of_not_ge]
  have hs_aj : |α j| * s = α j := by
    have haj_s : 0 ≤ α i ↔ 0 ≤ α j := eq_iff_iff.mp hsgn
    by_cases h : 0 ≤ α i
    · simp [s, h, abs_of_nonneg (haj_s.mp h)]
    · simp [s, h, abs_of_neg (lt_of_not_ge (mt haj_s.mpr h))]
  let d : ℝ → ℝ := fun t ↦ Real.sqrt (α j ^ 2 + t * α i ^ 2)
  have hd_pos t (ht : t ∈ Icc (0 : ℝ) 1) : 0 < d t :=
    Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_ne_zero haj, ht.1, sq_nonneg (α i)])
  classical
  let γ : ℝ → Matrix ιD (Fin m) ℝ × (Fin m → ℝ) := fun t ↦
    (Matrix.of fun r k ↦ if k = i then Real.sqrt (1 - t) * W r i else
        if k = j then (t * |α i| * W r i + |α j| * W r j) / d t else W r k,
     fun k ↦ if k = i then Real.sqrt (1 - t) * α i else if k = j then d t * s else α k)
  have hcont : ContinuousOn γ (Icc 0 1) := ContinuousOn.prodMk
    (continuousOn_pi.2 fun _ ↦ continuousOn_pi.2 fun _ ↦ by
      simp only [Matrix.of_apply]; split_ifs
      exacts [by fun_prop, ContinuousOn.div (by fun_prop)
        (Continuous.sqrt (by fun_prop)).continuousOn fun t ht ↦ (hd_pos t ht).ne',
        continuousOn_const])
    (continuousOn_pi.2 fun _ ↦ by
      split_ifs
      exacts [by fun_prop, (Continuous.sqrt (by fun_prop)).continuousOn.mul continuousOn_const,
        continuousOn_const])
  have hd0 : d 0 = |α j| := by simp [d, Real.sqrt_sq_eq_abs]
  have h0 : γ 0 = A := Prod.ext (Matrix.ext fun r k ↦ by
    dsimp only [γ, Matrix.of_apply]; split_ifs with h1 h2
    · simp [h1, W]
    · simp only [h2, W, zero_mul, zero_add, hd0]
      exact mul_div_cancel_left₀ (A.1 r j) (abs_ne_zero.mpr haj)
    · rfl) (funext fun k ↦ by
    dsimp only [γ]; split_ifs with h1 h2
    · simp [h1, α]
    · simp [h2, α, hd0, hs_aj]
    · rfl)
  have hmem t (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ twoLayerRegSolSet X y R lam := by
    rw [mem_twoLayerRegSolSet_iff] at hA ⊢
    have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht.2; have hdt_pos : 0 < d t := hd_pos t ht
    have hwi_t : weightCol (γ t).1 i = Real.sqrt (1 - t) • weightCol W i := by
      ext r; simp [γ, weightCol_apply]
    have hwj_t : weightCol (γ t).1 j =
        (d t)⁻¹ • ((t * |α i|) • weightCol W i + |α j| • weightCol W j) := by
      ext r; simp [γ, weightCol_apply, Ne.symm hij, div_eq_inv_mul, mul_assoc]
    have hwk k (hki : k ≠ i) (hkj : k ≠ j) : weightCol (γ t).1 k = weightCol W k := by
      ext r; simp [γ, weightCol_apply, hki, hkj]
    refine ⟨?_, ?_⟩
    · rw [← hA.1]; ext r; simp only [twoLayerReLU_eq_sum_col]
      refine sum_eq_of_pair_eq hij _ _ ?_ fun k hki hkj ↦ by
        rw [hwk k hki hkj]; simp [γ, hki, hkj]; rfl
      have hti : relu ((X *ᵥ weightCol (γ t).1 i) r) * (γ t).2 i =
          (1 - t) * (relu ((X *ᵥ weightCol W i) r) * α i) := by
        rw [hwi_t, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
          show (γ t).2 i = Real.sqrt (1 - t) * α i from by simp [γ]]
        exact relu_sqrt_mul_sqrt h1mt
      have htj : relu ((X *ᵥ weightCol (γ t).1 j) r) * (γ t).2 j =
          t * (relu ((X *ᵥ weightCol W i) r) * α i) + relu ((X *ᵥ weightCol W j) r) * α j := by
        rw [hwj_t, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
        simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, γ, Ne.symm hij, ↓reduceIte]
        rw [relu_pos_smul (inv_nonneg.mpr hdt_pos.le),
          relu_add_same_sign (by rw [← actPattern_def X (weightCol W i) r, hpat, actPattern_def])
            (mul_nonneg ht.1 (abs_nonneg _)) (abs_nonneg _),
          show (d t)⁻¹ * (t * |α i| * relu ((X *ᵥ weightCol W i) r) +
              |α j| * relu ((X *ᵥ weightCol W j) r)) * (d t * s) =
            ((d t)⁻¹ * d t) * (t * relu ((X *ᵥ weightCol W i) r) * (|α i| * s) +
              relu ((X *ᵥ weightCol W j) r) * (|α j| * s)) by ring,
          inv_mul_cancel₀ hdt_pos.ne', one_mul, hs_ai, hs_aj]; ring
      linarith
    · have hvec2 : vecTwoNorm (γ t).2 = vecTwoNorm α := by
        rw [← Real.sqrt_sq (vecTwoNorm_nonneg _), ← Real.sqrt_sq (vecTwoNorm_nonneg α),
          vecTwoNorm_sq_eq_sum, vecTwoNorm_sq_eq_sum]
        congr 1; refine sum_eq_of_pair_eq hij _ _ ?_ fun k hki hkj ↦ by simp [γ, hki, hkj]
        simp only [γ, ↓reduceIte, Ne.symm hij]
        have hd2 : d t ^ 2 = α j ^ 2 + t * α i ^ 2 :=
          Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg ht.1 (sq_nonneg _)))
        rw [mul_pow, mul_pow, Real.sq_sqrt h1mt, hd2, hs_sq]; ring
      rcases hR with rfl | rfl
      · rw [frobRegNorm_def] at hA ⊢
        have hW : matFrobNorm (γ t).1 ≤ matFrobNorm W := by
          refine le_of_pow_le_pow_left₀ two_ne_zero (matFrobNorm_nonneg W) ?_
          rw [matFrobNorm_sq_eq_sum_col, matFrobNorm_sq_eq_sum_col]
          refine sum_le_of_pair_le hij _ _ ?_ fun k hki hkj ↦ by
            change vecTwoNorm (weightCol (γ t).1 k) ^ 2 = vecTwoNorm (weightCol W k) ^ 2
            rw [hwk k hki hkj]
          simp_rw [vecTwoNorm_sq_eq_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun r _ ↦ by
            simp only [γ, Matrix.of_apply, ↓reduceIte, Ne.symm hij, mul_pow, Real.sq_sqrt h1mt]
            exact merge_cs_ineq ht.1 haj
        simpa [hvec2] using (max_le_max hW le_rfl).trans hA.2
      · rw [opRegNorm_def] at hA ⊢
        have hW : matOpNorm (γ t).1 ≤ matOpNorm W := by
          refine matOpNorm_le_of_colDot_sq_le fun x ↦
            sum_le_of_pair_le hij _ _ ?_ fun k hki hkj ↦ by rw [hwk k hki hkj]
          rw [show x ⬝ᵥ weightCol (γ t).1 i = Real.sqrt (1 - t) * (x ⬝ᵥ weightCol W i) by
              rw [hwi_t, dotProduct_smul, smul_eq_mul],
            show x ⬝ᵥ weightCol (γ t).1 j = (t * |α i| * (x ⬝ᵥ weightCol W i) +
              |α j| * (x ⬝ᵥ weightCol W j)) / d t by
              rw [hwj_t, dotProduct_smul, dotProduct_add, dotProduct_smul, dotProduct_smul]
              simp [smul_eq_mul, inv_mul_eq_div],
            mul_pow, Real.sq_sqrt h1mt]; exact merge_cs_ineq ht.1 haj
        simpa [hvec2] using (max_le_max hW le_rfl).trans hA.2
  refine ⟨γ 1, hmem 1 ⟨zero_le_one, le_rfl⟩, joinedIn_of_curve γ hcont h0 rfl hmem,
    activeNeuronCard_lt_of_imp_of_exists (fun k hk ↦ ?_)
      ⟨i, hwi, by ext r; simp [γ, weightCol_apply]⟩⟩
  by_cases hki : k = i
  · subst hki; exact absurd (by ext r; simp [γ, weightCol_apply]) hk
  · by_cases hkj : k = j
    · subst hkj; exact hwj
    · rwa [show weightCol (γ 1).1 k = weightCol W k by
        ext r; simp [γ, weightCol_apply, hki, hkj]] at hk

/-- For `R = frobRegNorm` or `R = opRegNorm`, every solution in `twoLayerRegSolSet X y R lam` is
joined by a continuous path inside `twoLayerRegSolSet X y R lam` to `nonMergeableSolSet X y R lam`.
-/
theorem prop3_reduction {ιN ιD : Type*} [Fintype ιD] {m : ℕ}
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ)
    {R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ}
    (hR : R = frobRegNorm ∨ R = opRegNorm) (lam : ℝ)
    {A : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)} (hA : A ∈ twoLayerRegSolSet X y R lam) :
    ∃ B ∈ nonMergeableSolSet X y R lam, JoinedIn (twoLayerRegSolSet X y R lam) A B := by
  suffices ∀ n : ℕ, ∀ P ∈ twoLayerRegSolSet X y R lam, activeNeuronCard P.1 ≤ n →
      ∃ B ∈ nonMergeableSolSet X y R lam, JoinedIn (twoLayerRegSolSet X y R lam) P B from
    this (activeNeuronCard A.1) A hA le_rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P hP hcard
    rcases joinedIn_zero_inactive (hR.elim Or.inl (Or.inr ∘ Or.inr)) hP with
      ⟨P₀, hP₀, hrem, hact₀, hPP₀⟩
    by_cases hnm : P₀ ∈ nonMergeableSolSet X y R lam
    · exact ⟨P₀, hnm, hPP₀⟩
    · rw [mem_nonMergeableSolSet_iff] at hnm; push Not at hnm
      rcases hnm hP₀ hrem with ⟨i, j, hij, hwi, _, hwj, haj, hpat, hsgn⟩
      rcases joinedIn_merge_step hR hP₀ hij hwi hwj haj hpat hsgn with ⟨P₁, hP₁, hP₀P₁, hlt⟩
      rcases ih (activeNeuronCard P₁.1) (lt_of_lt_of_le (hlt.trans_le hact₀) hcard)
        P₁ hP₁ le_rfl with ⟨B, hB, hP₁B⟩
      exact ⟨B, hB, (hPP₀.trans hP₀P₁).trans hP₁B⟩

private lemma nonMergeableSolSet_activeNeuronCard_le {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    {m : ℕ} {X : Matrix ιN ιD ℝ} {y : ιN → ℝ}
    {R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ} {lam : ℝ}
    {p : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)} (hp : p ∈ nonMergeableSolSet X y R lam) :
    activeNeuronCard p.1 ≤ 2 * patternCount X := by
  classical
  rw [mem_nonMergeableSolSet_iff] at hp; rcases hp with ⟨_, hrem, hpair⟩
  let f : Fin m → Fin (patternCount X) × Bool := fun i ↦
    (Classical.choose (exists_patternVec_eq X (weightCol p.1 i)).exists, decide (0 ≤ p.2 i))
  refine (activeNeuronCard_le_of_inj f fun i j hwi hwj hfeq ↦ by_contra fun hij ↦ ?_).trans_eq
    (by simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm])
  have hai : p.2 i ≠ 0 := fun ha ↦ hwi ((hasInactiveRemoved_def p.1 p.2).mp hrem i (Or.inr ha)).1
  have haj : p.2 j ≠ 0 := fun ha ↦ hwj ((hasInactiveRemoved_def p.1 p.2).mp hrem j (Or.inr ha)).1
  have hpat : actPattern X (weightCol p.1 i) = actPattern X (weightCol p.1 j) := by
    rw [← Classical.choose_spec (exists_patternVec_eq X (weightCol p.1 i)).exists,
      ← Classical.choose_spec (exists_patternVec_eq X (weightCol p.1 j)).exists]
    exact congrArg (fun q ↦ patternVec X q.1) hfeq
  exact (hpair i j hij hwi hai hwj haj).elim (fun h ↦ h hpat)
    (fun h ↦ h (by simpa [f] using congrArg Prod.snd hfeq))

/-- Any two solutions in `twoLayerRegSolSet X y R lam` (`R = frobRegNorm` or `R = opRegNorm`)
are joined by a continuous path inside `twoLayerRegSolSet X y R lam` when
`4 * patternCount X ≤ m`. -/
theorem joinedIn_twoLayerRegSolSet_of_ge {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] {m : ℕ}
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ)
    (hR : R = frobRegNorm ∨ R = opRegNorm) (lam : ℝ) (hm : 4 * patternCount X ≤ m)
    {A B : Matrix ιD (Fin m) ℝ × (Fin m → ℝ)}
    (hA : A ∈ twoLayerRegSolSet X y R lam) (hB : B ∈ twoLayerRegSolSet X y R lam) :
    JoinedIn (twoLayerRegSolSet X y R lam) A B := by
  rcases prop3_reduction X y hR lam hA with ⟨A', hA', hAA'⟩
  rcases prop3_reduction X y hR lam hB with ⟨B', hB', hBB'⟩
  refine hAA'.trans ((lemma1_smaller X y (hR.elim Or.inl (Or.inr ∘ Or.inr)) lam hm
    (fun p hp ↦ ((mem_nonMergeableSolSet_iff).mp hp).1) (fun p hp ↦ ?_) hA' hB').trans
    hBB'.symm)
  have hle : (activeNeuronCard p.1 : ℝ) ≤ (2 * patternCount X : ℕ) := by
    exact_mod_cast nonMergeableSolSet_activeNeuronCard_le hp
  push_cast at hle ⊢; linarith

/-- `twoLayerRegSolSet X y R lam` is preconnected for `R ∈ {frobRegNorm, opRegNorm}` whenever
`4 * patternCount X ≤ m`. -/
theorem isPreconnected_twoLayerRegSolSet_of_ge {ιN ιD : Type*} [Fintype ιN] [Fintype ιD] {m : ℕ}
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) (R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ)
    (hR : R = frobRegNorm ∨ R = opRegNorm) (lam : ℝ) (hm : 4 * patternCount X ≤ m) :
    IsPreconnected (twoLayerRegSolSet X y R lam) := by
  by_cases hne : (twoLayerRegSolSet X y R lam).Nonempty
  · rcases hne with ⟨A, hA⟩
    exact (IsPathConnected.isConnected
      ⟨A, hA, fun B hB ↦ joinedIn_twoLayerRegSolSet_of_ge X y R hR lam hm hA hB⟩).isPreconnected
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact isPreconnected_empty

/-- Under `TwoLayerRealizable X y m` and a faithful loss `L`, the regularized solution set
`regSolSet (fun p ↦ L (twoLayerReLU X p.1 p.2) y) R lam` is preconnected for all `lam : ℝ`
whenever `R ∈ {frobRegNorm, opRegNorm}` and `4 * patternCount X ≤ m`. -/
theorem isPreconnected_regSolSet_of_ge {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) {m : ℕ}
    (hreal : TwoLayerRealizable X y m) (L : (ιN → ℝ) → (ιN → ℝ) → ℝ)
    (hL_nonneg : ∀ a b, 0 ≤ L a b) (hL_zero : ∀ a b, L a b = 0 ↔ a = b)
    {R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ}
    (hR : R = frobRegNorm ∨ R = opRegNorm) (lam : ℝ) (hm : 4 * patternCount X ≤ m) :
    IsPreconnected (regSolSet (fun p ↦ L (twoLayerReLU X p.1 p.2) y) R lam) := by
  rw [regSolSet_twoLayer_eq hreal L hL_nonneg hL_zero R lam]
  exact isPreconnected_twoLayerRegSolSet_of_ge X y R hR lam hm

/-- Intra-optimizer connectivity holds for Normalized GD with Momentum (`frobRegNorm`) and Muon
(`opRegNorm`) whenever `4 * patternCount X ≤ m` and `twoLayerRegSolSet X y R lam` is nonempty. -/
theorem thm1_intra_rot {ιN ιD : Type*} [Fintype ιN] [Fintype ιD]
    (X : Matrix ιN ιD ℝ) (y : ιN → ℝ) {m : ℕ}
    (hreal : TwoLayerRealizable X y m) (L : (ιN → ℝ) → (ιN → ℝ) → ℝ)
    (hL_nonneg : ∀ a b, 0 ≤ L a b) (hL_zero : ∀ a b, L a b = 0 ↔ a = b)
    {R : Matrix ιD (Fin m) ℝ × (Fin m → ℝ) → ℝ}
    (hR : R = frobRegNorm ∨ R = opRegNorm) (lam : ℝ) (hm : 4 * patternCount X ≤ m)
    (hne : (twoLayerRegSolSet X y R lam).Nonempty) :
    IsIntraConnected (fun p ↦ L (twoLayerReLU X p.1 p.2) y) R lam := by
  rw [isIntraConnected_iff, regSolSet_twoLayer_eq hreal L hL_nonneg hL_zero R lam]
  exact ⟨hne, isPreconnected_twoLayerRegSolSet_of_ge X y R hR lam hm⟩

end IntraRotMain

end Papers.arxiv_2605_09991
