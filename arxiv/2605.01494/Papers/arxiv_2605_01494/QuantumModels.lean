module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter DelMastro, Daniel Appelö, Yingda
   Cheng, "Completely Positive and Trace Preserving Schemes with Tensor Train Compression for
   the Lindblad Equation", arXiv:2605.01494 (v1), https://arxiv.org/abs/2605.01494v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.QuantumInformation.BosonicLadder
public import Papers.arxiv_2605_01494.TensorTrainMPO
public import Papers.arxiv_2605_01494.OperatorSplitting
public import Papers.arxiv_2605_01494.RankTruncation

/-!
# TEBD MPO Factorizations, Dissipative Heisenberg Chain, and Heavy-Hex Circuit

This module formalizes the nearest-neighbor time-evolving block decimation (TEBD) matrix-product
operator (MPO) factorizations, the dissipative spin-1/2 XX Heisenberg chain, and the 25-qubit
heavy-hex Jaynes–Cummings + SWAP cancellation circuit from DelMastro, Appelö, and Cheng,
*Completely Positive and Trace Preserving Schemes with Tensor Train Compression for the Lindblad
Equation* (`arXiv:2605.01494v1`), in Lean with standard axioms.

## Main declarations

* Nearest-neighbor TEBD locality and two-site MPOs: `adjPairMatrix`,
  `schrodingerFlow_adjPairMatrix`, `commute_adjPairMatrix_of_disjoint`, `nnOddBondHamiltonian`,
  `nnEvenBondHamiltonian`, `nnHamiltonian_eq_odd_add_even`, `schrodingerFlow_nnOddBondHamiltonian`,
  `schrodingerFlow_nnEvenBondHamiltonian`, `TwoSiteGateFactor`, `twoSiteGateMPO`,
  `eval_twoSiteGateMPO`.
* Dissipative spin-1/2 XX Heisenberg chain: `qubitRaise`, `qubitLower`, `spinRaise`,
  `spinLower`, `spinFlipX`, `heisenbergXXHamiltonian`, `isHermitian_heisenbergXXHamiltonian`,
  `heisenbergJumpOp`, `allSpinDownTT`, `allSpinDownFactor`, `allSpinDownFactor_cols`,
  `isDensityMatrix_allSpinDownFactor`, `gklsGenerator_heisenbergXX_allSpinDownFactor`,
  `reducedDensitySite`, `isDensityMatrix_reducedDensitySite`, `spinDownProb`,
  `spinDownProb_bounds`, `heisenberg64_storageCount_bound`.
* Heavy-hex Jaynes–Cummings mock quantum circuit and SWAP cancellation: `jaynesCummingsPair`,
  `jaynesCummingsHamiltonian`, `twoSiteSwapMatrix`, `twoSiteSwapMatrix_col`,
  `twoSiteSwapMatrix_mulVec_single`, `twoSiteSwapMatrix_sq_eq_one`, `swapLogGenerator`,
  `swapControlHamiltonian`, `schrodingerFlow_swapControl_add_jaynesCummingsPair`,
  `statePopulation`, `statePopulation_toDensityMatrix_eq_sum_norm_sq`,
  `statePopulation_toDensityMatrix_eq_sum_ttInnerSeq`, `qubitExcitedProb`,
  `qubitExcitedProb_bounds`, `heavyHexGateLayer`, `heavyHexPhi`, `heavyHexLayerOp_step`,
  `heavyHexCircuit_five_layers`, `heavyHexPhi_overlap_sq`.

## Source correspondence

* Appendix B (`supplement.tex`, Eqs. (B.4)–(B.9)): `adjPairMatrix`,
  `schrodingerFlow_adjPairMatrix`, `commute_adjPairMatrix_of_disjoint`,
  `nnHamiltonian_eq_odd_add_even`, `schrodingerFlow_nnOddBondHamiltonian`,
  `schrodingerFlow_nnEvenBondHamiltonian`, `TwoSiteGateFactor`, `twoSiteGateMPO`.
* Section 6.1 (`main.tex`, Eqs. (6.1)–(6.2)): `heisenbergXXHamiltonian`, `heisenbergJumpOp`,
  `isDensityMatrix_allSpinDownFactor`, `gklsGenerator_heisenbergXX_allSpinDownFactor`,
  `reducedDensitySite`, `spinDownProb`, `heisenberg64_storageCount_bound`.
* Section 6.2 (`main.tex`, Eqs. (6.3)–(6.11)):
  `jaynesCummingsPair`, `twoSiteSwapMatrix`, `swapControlHamiltonian`,
  `schrodingerFlow_swapControl_add_jaynesCummingsPair`,
  `statePopulation_toDensityMatrix_eq_sum_norm_sq`,
  `statePopulation_toDensityMatrix_eq_sum_ttInnerSeq`, `qubitExcitedProb`,
  `heavyHexCircuit_five_layers`, `heavyHexPhi_overlap_sq`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open scoped Matrix ComplexConjugate ComplexOrder
open TensorTrain (TTDecomposition TTOperator storageCount storageCount_le_mul_sq)

namespace Papers.arxiv_2605_01494

/-! ### 1. Nearest-Neighbor TEBD Exponential Locality and Two-Site Bond MPOs -/

section NearestNeighborTEBD

/-- Composite operator acting as the two-site matrix `C` on adjacent subsystems `k` and `k + 1`
and as the identity on all other sites `q ∉ {k, k + 1}`. -/
def adjPairMatrix {d : ℕ} (n : Fin d → ℕ) (k : ℕ) (hk : k + 1 < d)
    (C : Matrix (Fin (n ⟨k, by omega⟩) × Fin (n ⟨k + 1, hk⟩))
      (Fin (n ⟨k, by omega⟩) × Fin (n ⟨k + 1, hk⟩)) ℂ) : Matrix (MultiIndex n) (MultiIndex n) ℂ :=
  Matrix.of fun i j ↦ if ∀ q : Fin d, q.1 ≠ k → q.1 ≠ k + 1 → i q = j q then
    C (i ⟨k, by omega⟩, i ⟨k + 1, hk⟩) (j ⟨k, by omega⟩, j ⟨k + 1, hk⟩) else 0

/-- Definitional expansion of `adjPairMatrix`. -/
theorem adjPairMatrix_def {d : ℕ} (n : Fin d → ℕ) (k : ℕ) (hk : k + 1 < d)
    (C : Matrix (Fin (n ⟨k, by omega⟩) × Fin (n ⟨k + 1, hk⟩))
      (Fin (n ⟨k, by omega⟩) × Fin (n ⟨k + 1, hk⟩)) ℂ) :
    adjPairMatrix n k hk C = Matrix.of fun i j ↦
      if ∀ q : Fin d, q.1 ≠ k → q.1 ≠ k + 1 → i q = j q then
        C (i ⟨k, by omega⟩, i ⟨k + 1, hk⟩) (j ⟨k, by omega⟩, j ⟨k + 1, hk⟩) else 0 := rfl

/-- Entrywise evaluation of `adjPairMatrix`. -/
@[simp, grind =] theorem adjPairMatrix_apply {d : ℕ} (n : Fin d → ℕ) (k : ℕ) (hk : k + 1 < d)
    (C : Matrix (Fin (n ⟨k, by omega⟩) × Fin (n ⟨k + 1, hk⟩))
      (Fin (n ⟨k, by omega⟩) × Fin (n ⟨k + 1, hk⟩)) ℂ) (i j : MultiIndex n) :
    adjPairMatrix n k hk C i j = if ∀ q : Fin d, q.1 ≠ k → q.1 ≠ k + 1 → i q = j q then
      C (i ⟨k, by omega⟩, i ⟨k + 1, hk⟩) (j ⟨k, by omega⟩, j ⟨k + 1, hk⟩) else 0 := rfl

/-- Zero two-site matrix embeds to the zero composite matrix under `adjPairMatrix`. -/
@[simp, grind =] theorem adjPairMatrix_zero {d : ℕ} (n : Fin d → ℕ) (k : ℕ) (hk : k + 1 < d) :
    adjPairMatrix n k hk 0 = 0 := by ext i j; simp [adjPairMatrix_apply]

/-- Linearity (addition) of `adjPairMatrix` in the local two-site matrix. -/
theorem adjPairMatrix_add {d : ℕ} (n : Fin d → ℕ) (k : ℕ) (hk : k + 1 < d)
    (C₁ C₂ : Matrix (Fin (n ⟨k, by omega⟩) × Fin (n ⟨k + 1, hk⟩))
      (Fin (n ⟨k, by omega⟩) × Fin (n ⟨k + 1, hk⟩)) ℂ) :
    adjPairMatrix n k hk (C₁ + C₂) = adjPairMatrix n k hk C₁ + adjPairMatrix n k hk C₂ := by
  ext i j; simp only [adjPairMatrix_apply, Matrix.add_apply]; split_ifs <;> ring

/-- Linearity (scalar multiplication) of `adjPairMatrix` in the local two-site matrix. -/
theorem adjPairMatrix_smul {d : ℕ} (n : Fin d → ℕ) (k : ℕ) (hk : k + 1 < d) (c : ℂ)
    (C : Matrix (Fin (n ⟨k, by omega⟩) × Fin (n ⟨k + 1, hk⟩))
      (Fin (n ⟨k, by omega⟩) × Fin (n ⟨k + 1, hk⟩)) ℂ) :
    adjPairMatrix n k hk (c • C) = c • adjPairMatrix n k hk C := by
  ext i j; simp only [adjPairMatrix_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- Identity preservation `adjPairMatrix n k hk 1 = 1`. -/
@[simp, grind =] theorem adjPairMatrix_one {d : ℕ} (n : Fin d → ℕ) (k : ℕ) (hk : k + 1 < d) :
    adjPairMatrix n k hk 1 = 1 := by
  ext i j; simp only [adjPairMatrix_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte]; split_ifs with hrest hpair
    · refine False.elim (hij (funext fun q ↦ ?_))
      by_cases hqk : q.1 = k
      · rw [show q = ⟨k, by omega⟩ from Fin.ext hqk]; exact hpair.1
      · by_cases hqk1 : q.1 = k + 1
        · rw [show q = ⟨k + 1, hk⟩ from Fin.ext hqk1]; exact hpair.2
        · exact hrest q hqk hqk1
    · rfl
    · rfl

/-- Conjugate-transpose equivariance `(adjPairMatrix n k hk C)ᴴ = adjPairMatrix n k hk Cᴴ`. -/
@[simp, grind =] theorem adjPairMatrix_conjTranspose {d : ℕ} (n : Fin d → ℕ) (k : ℕ)
    (hk : k + 1 < d) (C : Matrix (Fin (n ⟨k, by omega⟩) × Fin (n ⟨k + 1, hk⟩))
      (Fin (n ⟨k, by omega⟩) × Fin (n ⟨k + 1, hk⟩)) ℂ) :
    (adjPairMatrix n k hk C)ᴴ = adjPairMatrix n k hk Cᴴ := by
  ext i j; simp only [Matrix.conjTranspose_apply, adjPairMatrix_apply]
  have hiff : (∀ q : Fin d, q.1 ≠ k → q.1 ≠ k + 1 → j q = i q) ↔
      (∀ q : Fin d, q.1 ≠ k → q.1 ≠ k + 1 → i q = j q) :=
    ⟨fun h q hk0 hk1 ↦ (h q hk0 hk1).symm, fun h q hk0 hk1 ↦ (h q hk0 hk1).symm⟩
  by_cases h : ∀ q : Fin d, q.1 ≠ k → q.1 ≠ k + 1 → i q = j q
  · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn (hiff.mpr h)),
      ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)]
  · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (h (hiff.mp hp)),
      ite_eq_right_iff.mpr fun hp ↦ False.elim (h hp), star_zero]

private def adjPairSplitEquiv {d : ℕ} (n : Fin d → ℕ) (k : ℕ) (hk : k + 1 < d) :
    ((Fin (n ⟨k, by omega⟩) × Fin (n ⟨k + 1, hk⟩)) ×
      ((q : {q : Fin d // q.1 ≠ k ∧ q.1 ≠ k + 1}) → Fin (n q.1))) ≃ MultiIndex n where
  toFun p q :=
    if h0 : q.1 = k then Fin.cast (congr_arg n (Fin.ext h0.symm)) p.1.1
    else if h1 : q.1 = k + 1 then Fin.cast (congr_arg n (Fin.ext h1.symm)) p.1.2
    else p.2 ⟨q, ⟨h0, h1⟩⟩
  invFun m := ((m ⟨k, by omega⟩, m ⟨k + 1, hk⟩), fun q ↦ m q.1)
  left_inv p := by
    ext1
    · ext1
      · dsimp only; rw [dite_eq_left (rfl : k = k)]; rfl
      · dsimp only; rw [dite_eq_right (by omega : k + 1 ≠ k), dite_eq_left (rfl : k + 1 = k + 1)]
        rfl
    · ext ⟨q, hq⟩; dsimp only; rw [dite_eq_right hq.1, dite_eq_right hq.2]
  right_inv m := funext fun q ↦ by
    dsimp only; split_ifs with h0 h1
    · apply Fin.ext; rw [Fin.val_cast, show (⟨k, by omega⟩ : Fin d) = q from Fin.ext h0.symm]
    · apply Fin.ext; rw [Fin.val_cast, show (⟨k + 1, hk⟩ : Fin d) = q from Fin.ext h1.symm]
    · rfl

/-- Multiplicativity of `adjPairMatrix` at the same bond `(k, k + 1)`. -/
theorem adjPairMatrix_mul {d : ℕ} (n : Fin d → ℕ) (k : ℕ) (hk : k + 1 < d)
    (C₁ C₂ : Matrix (Fin (n ⟨k, by omega⟩) × Fin (n ⟨k + 1, hk⟩))
      (Fin (n ⟨k, by omega⟩) × Fin (n ⟨k + 1, hk⟩)) ℂ) :
    adjPairMatrix n k hk (C₁ * C₂) = adjPairMatrix n k hk C₁ * adjPairMatrix n k hk C₂ := by
  ext i j; rw [Matrix.mul_apply, ← (adjPairSplitEquiv n k hk).sum_comp, Fintype.sum_prod_type]
  simp only [adjPairMatrix_apply, Matrix.mul_apply]
  let rest_i : (q : {q : Fin d // q.1 ≠ k ∧ q.1 ≠ k + 1}) → Fin (n q.1) := fun q ↦ i q.1
  by_cases hij : ∀ q : Fin d, q.1 ≠ k → q.1 ≠ k + 1 → i q = j q
  · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hij)]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_; rw [Finset.sum_eq_single rest_i]
    · have linv := (adjPairSplitEquiv n k hk).left_inv (ab, rest_i)
      have hk0 : adjPairSplitEquiv n k hk (ab, rest_i) ⟨k, by omega⟩ = ab.1 :=
        congr_arg (fun p ↦ p.1.1) linv
      have hk1 : adjPairSplitEquiv n k hk (ab, rest_i) ⟨k + 1, hk⟩ = ab.2 :=
        congr_arg (fun p ↦ p.1.2) linv
      have hcond1 : ∀ q : Fin d, q.1 ≠ k → q.1 ≠ k + 1 →
          i q = adjPairSplitEquiv n k hk (ab, rest_i) q :=
        fun q h0 h1 ↦ (congr_fun (congr_arg Prod.snd linv) ⟨q, ⟨h0, h1⟩⟩).symm
      have hcond2 : ∀ q : Fin d, q.1 ≠ k → q.1 ≠ k + 1 →
          adjPairSplitEquiv n k hk (ab, rest_i) q = j q :=
        fun q h0 h1 ↦ (hcond1 q h0 h1).symm.trans (hij q h0 h1)
      rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hcond1),
        ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hcond2), hk0, hk1]
    · intro rest _ hne; obtain ⟨⟨q, hq⟩, hqi⟩ := Function.ne_iff.mp hne
      have hnot : ¬ (∀ r : Fin d, r.1 ≠ k → r.1 ≠ k + 1 →
          i r = adjPairSplitEquiv n k hk (ab, rest) r) := fun hall ↦
        hqi ((congr_fun (congr_arg Prod.snd
          ((adjPairSplitEquiv n k hk).left_inv (ab, rest))) ⟨q, hq⟩).symm.trans
          (hall q hq.1 hq.2).symm)
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h), zero_mul]
    · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hij h)]; symm
    refine Finset.sum_eq_zero fun ab _ ↦ Finset.sum_eq_zero fun rest _ ↦ ?_
    by_cases h1 : ∀ q : Fin d, q.1 ≠ k → q.1 ≠ k + 1 → i q = adjPairSplitEquiv n k hk (ab, rest) q
    · have hnot2 : ¬ (∀ q : Fin d, q.1 ≠ k → q.1 ≠ k + 1 →
          adjPairSplitEquiv n k hk (ab, rest) q = j q) :=
        fun h2 ↦ hij fun q hk0 hk1 ↦ (h1 q hk0 hk1).trans (h2 q hk0 hk1)
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot2 h), mul_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h1 h), zero_mul]

/-- Power equivariance `(adjPairMatrix n k hk C) ^ m = adjPairMatrix n k hk (C ^ m)`. -/
theorem adjPairMatrix_pow {d : ℕ} (n : Fin d → ℕ) (k : ℕ) (hk : k + 1 < d)
    (C : Matrix (Fin (n ⟨k, by omega⟩) × Fin (n ⟨k + 1, hk⟩))
      (Fin (n ⟨k, by omega⟩) × Fin (n ⟨k + 1, hk⟩)) ℂ) (m : ℕ) :
    adjPairMatrix n k hk C ^ m = adjPairMatrix n k hk (C ^ m) := by
  induction m with | zero => simp | succ m ih => rw [pow_succ, ih, pow_succ, adjPairMatrix_mul]

/-- Exact matrix-exponential locality for nearest-neighbor two-site generators. -/
theorem schrodingerFlow_adjPairMatrix {d : ℕ} (n : Fin d → ℕ) (k : ℕ) (hk : k + 1 < d) (h : ℝ)
    (C : Matrix (Fin (n ⟨k, by omega⟩) × Fin (n ⟨k + 1, hk⟩))
      (Fin (n ⟨k, by omega⟩) × Fin (n ⟨k + 1, hk⟩)) ℂ) :
    schrodingerFlow h (adjPairMatrix n k hk C) = adjPairMatrix n k hk (schrodingerFlow h C) := by
  open scoped Matrix.Norms.Operator in
  let Φ : Matrix (Fin (n ⟨k, by omega⟩) × Fin (n ⟨k + 1, hk⟩))
      (Fin (n ⟨k, by omega⟩) × Fin (n ⟨k + 1, hk⟩)) ℂ →ₗ[ℂ]
      Matrix (MultiIndex n) (MultiIndex n) ℂ :=
    { toFun := adjPairMatrix n k hk, map_add' := adjPairMatrix_add n k hk,
      map_smul' := adjPairMatrix_smul n k hk }
  have hcont : Continuous Φ := continuous_pi fun i ↦ continuous_pi fun j ↦ by
    by_cases hcond : ∀ q : Fin d, q.1 ≠ k → q.1 ≠ k + 1 → i q = j q
    · exact (continuous_apply_apply (i ⟨k, by omega⟩, i ⟨k + 1, hk⟩)
        (j ⟨k, by omega⟩, j ⟨k + 1, hk⟩)).congr fun X ↦
          (ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hcond)).symm
    · exact continuous_const.congr fun X ↦
        (ite_eq_right_iff.mpr fun hp ↦ False.elim (hcond hp)).symm
  let S := (-Complex.I * (h : ℂ)) • C; let L := ContinuousLinearMap.mk Φ hcont
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (Φ S)
  have h2 : HasSum (fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹) • (Φ S ^ m)) (Φ (NormedSpace.exp S)) :=
    ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) S).mapL L).congr_fun fun m ↦ by
      change ((m.factorial : ℂ)⁻¹) • (Φ S ^ m) = Φ (((m.factorial : ℂ)⁻¹) • S ^ m)
      rw [Φ.map_smul ((m.factorial : ℂ)⁻¹) (S ^ m)]
      exact congr_arg (((m.factorial : ℂ)⁻¹) • ·) (adjPairMatrix_pow n k hk S m)
  change NormedSpace.exp ((-Complex.I * (h : ℂ)) • Φ C) = Φ (NormedSpace.exp S)
  rw [← Φ.map_smul]; exact h1.unique h2

/-- Two nearest-neighbor operators acting on disjoint adjacent pairs (`k + 2 ≤ l`) commute. -/
theorem commute_adjPairMatrix_of_disjoint {d : ℕ} (n : Fin d → ℕ) {k l : ℕ} (hk : k + 1 < d)
    (hl : l + 1 < d) (hdisj : k + 2 ≤ l)
    (C₁ : Matrix (Fin (n ⟨k, by omega⟩) × Fin (n ⟨k + 1, hk⟩))
      (Fin (n ⟨k, by omega⟩) × Fin (n ⟨k + 1, hk⟩)) ℂ)
    (C₂ : Matrix (Fin (n ⟨l, by omega⟩) × Fin (n ⟨l + 1, hl⟩))
      (Fin (n ⟨l, by omega⟩) × Fin (n ⟨l + 1, hl⟩)) ℂ) :
    Commute (adjPairMatrix n k hk C₁) (adjPairMatrix n l hl C₂) := by
  rw [commute_iff_eq]; ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
  let qk : Fin d := ⟨k, by omega⟩; let qk1 : Fin d := ⟨k + 1, hk⟩
  let ql : Fin d := ⟨l, by omega⟩; let ql1 : Fin d := ⟨l + 1, hl⟩
  have hne_kk1 : qk ≠ qk1 := fun h ↦ by have : k = k + 1 := congr_arg Fin.val h; omega
  let midL : MultiIndex n := Function.update (Function.update j qk (i qk)) qk1 (i qk1)
  let midR : MultiIndex n := Function.update (Function.update i qk (j qk)) qk1 (j qk1)
  have hmidL_k : midL qk = i qk := by simp [midL, Function.update, hne_kk1]
  have hmidL_k1 : midL qk1 = i qk1 := by simp [midL]
  have hmidL_other : ∀ q : Fin d, q.1 ≠ k → q.1 ≠ k + 1 → midL q = j q := fun q h0 h1 ↦ by
    simp [midL, Function.update, show q ≠ qk1 from fun h ↦ h1 (congr_arg Fin.val h),
      show q ≠ qk from fun h ↦ h0 (congr_arg Fin.val h)]
  have hmidR_k : midR qk = j qk := by simp [midR, Function.update, hne_kk1]
  have hmidR_k1 : midR qk1 = j qk1 := by simp [midR]
  have hmidR_other : ∀ q : Fin d, q.1 ≠ k → q.1 ≠ k + 1 → midR q = i q := fun q h0 h1 ↦ by
    simp [midR, Function.update, show q ≠ qk1 from fun h ↦ h1 (congr_arg Fin.val h),
      show q ≠ qk from fun h ↦ h0 (congr_arg Fin.val h)]
  by_cases hout : ∀ q : Fin d, q.1 ≠ k → q.1 ≠ k + 1 → q.1 ≠ l → q.1 ≠ l + 1 → i q = j q
  · rw [Finset.sum_eq_single midR, Finset.sum_eq_single midL]
    · have hcR1 : ∀ q : Fin d, q.1 ≠ k → q.1 ≠ k + 1 → i q = midR q :=
        fun q h0 h1 ↦ (hmidR_other q h0 h1).symm
      have hcR2 : ∀ q : Fin d, q.1 ≠ l → q.1 ≠ l + 1 → midR q = j q := fun q hl0 hl1 ↦
        if hk0 : q.1 = k then by rw [show q = qk from Fin.ext hk0, hmidR_k]
        else if hk1 : q.1 = k + 1 then by rw [show q = qk1 from Fin.ext hk1, hmidR_k1]
        else (hmidR_other q hk0 hk1).trans (hout q hk0 hk1 hl0 hl1)
      have hcL1 : ∀ q : Fin d, q.1 ≠ l → q.1 ≠ l + 1 → i q = midL q := fun q hl0 hl1 ↦
        if hk0 : q.1 = k then by rw [show q = qk from Fin.ext hk0, hmidL_k]
        else if hk1 : q.1 = k + 1 then by rw [show q = qk1 from Fin.ext hk1, hmidL_k1]
        else (hout q hk0 hk1 hl0 hl1).trans (hmidL_other q hk0 hk1).symm
      have hmidR_l : midR ql = i ql :=
        hmidR_other ql (show l ≠ k by omega) (show l ≠ k + 1 by omega)
      have hmidR_l1 : midR ql1 = i ql1 :=
        hmidR_other ql1 (show l + 1 ≠ k by omega) (show l + 1 ≠ k + 1 by omega)
      have hmidL_l : midL ql = j ql :=
        hmidL_other ql (show l ≠ k by omega) (show l ≠ k + 1 by omega)
      have hmidL_l1 : midL ql1 = j ql1 :=
        hmidL_other ql1 (show l + 1 ≠ k by omega) (show l + 1 ≠ k + 1 by omega)
      rw [adjPairMatrix_apply, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hcR1),
        adjPairMatrix_apply, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hcR2),
        adjPairMatrix_apply, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hcL1),
        adjPairMatrix_apply, ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hmidL_other)]
      change C₁ (i qk, i qk1) (midR qk, midR qk1) * C₂ (midR ql, midR ql1) (j ql, j ql1) =
        C₂ (i ql, i ql1) (midL ql, midL ql1) * C₁ (midL qk, midL qk1) (j qk, j qk1)
      rw [hmidR_k, hmidR_k1, hmidR_l, hmidR_l1, hmidL_k, hmidL_k1, hmidL_l, hmidL_l1]; ring
    · intro m _ hm; simp only [adjPairMatrix_apply]
      by_cases h1 : ∀ q : Fin d, q.1 ≠ l → q.1 ≠ l + 1 → i q = m q
      · by_cases h2 : ∀ q : Fin d, q.1 ≠ k → q.1 ≠ k + 1 → m q = j q
        · refine False.elim (hm (funext fun q ↦ ?_))
          by_cases hk0 : q.1 = k
          · rw [show q = qk from Fin.ext hk0]
            exact (h1 qk (show k ≠ l by omega) (show k ≠ l + 1 by omega)).symm.trans hmidL_k.symm
          · by_cases hk1 : q.1 = k + 1
            · rw [show q = qk1 from Fin.ext hk1]
              exact (h1 qk1 (show k + 1 ≠ l by omega) (show k + 1 ≠ l + 1 by omega)).symm.trans
                hmidL_k1.symm
            · exact (h2 q hk0 hk1).trans (hmidL_other q hk0 hk1).symm
        · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (h2 hp), mul_zero]
      · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (h1 hp), zero_mul]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
    · intro m _ hm; simp only [adjPairMatrix_apply]
      by_cases h1 : ∀ q : Fin d, q.1 ≠ k → q.1 ≠ k + 1 → i q = m q
      · by_cases h2 : ∀ q : Fin d, q.1 ≠ l → q.1 ≠ l + 1 → m q = j q
        · refine False.elim (hm (funext fun q ↦ ?_))
          by_cases hk0 : q.1 = k
          · rw [show q = qk from Fin.ext hk0]
            exact (h2 qk (show k ≠ l by omega) (show k ≠ l + 1 by omega)).trans hmidR_k.symm
          · by_cases hk1 : q.1 = k + 1
            · rw [show q = qk1 from Fin.ext hk1]
              exact (h2 qk1 (show k + 1 ≠ l by omega) (show k + 1 ≠ l + 1 by omega)).trans
                hmidR_k1.symm
            · exact (h1 q hk0 hk1).symm.trans (hmidR_other q hk0 hk1).symm
        · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (h2 hp), mul_zero]
      · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (h1 hp), zero_mul]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  · push Not at hout; obtain ⟨q, hk0, hk1, hl0, hl1, hijq⟩ := hout
    have hL0 : ∑ m : MultiIndex n, adjPairMatrix n k hk C₁ i m * adjPairMatrix n l hl C₂ m j = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by
        simp only [adjPairMatrix_apply]
        by_cases h1 : ∀ r : Fin d, r.1 ≠ k → r.1 ≠ k + 1 → i r = m r
        · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h1),
            ite_eq_right_iff.mpr fun hp ↦
              False.elim (hijq ((h1 q hk0 hk1).trans (hp q hl0 hl1))), mul_zero]
        · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (h1 hp), zero_mul]
    have hR0 : ∑ m : MultiIndex n, adjPairMatrix n l hl C₂ i m * adjPairMatrix n k hk C₁ m j = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by
        simp only [adjPairMatrix_apply]
        by_cases h1 : ∀ r : Fin d, r.1 ≠ l → r.1 ≠ l + 1 → i r = m r
        · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h1),
            ite_eq_right_iff.mpr fun hp ↦
              False.elim (hijq ((h1 q hl0 hl1).trans (hp q hk0 hk1))), mul_zero]
        · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (h1 hp), zero_mul]
    rw [hL0, hR0]

/-- Nearest-neighbor two-site local matrix family indexed by bonds `k : Fin (d - 1)`. -/
abbrev NNBondFamily {d : ℕ} (n : Fin d → ℕ) : Type :=
  (k : Fin (d - 1)) → Matrix (Fin (n ⟨k.1, by omega⟩) × Fin (n ⟨k.1 + 1, by omega⟩))
    (Fin (n ⟨k.1, by omega⟩) × Fin (n ⟨k.1 + 1, by omega⟩)) ℂ

/-- Total nearest-neighbor Hamiltonian `∑_{k=0}^{d-2} c_{k, k+1}` on `d` sites. -/
def nnHamiltonian {d : ℕ} (n : Fin d → ℕ) (C : NNBondFamily n) :
    Matrix (MultiIndex n) (MultiIndex n) ℂ :=
  ∑ k : Fin (d - 1), adjPairMatrix n k.1 (by omega) (C k)

/-- Odd-bond nearest-neighbor Hamiltonian (0-based `k % 2 = 0`). -/
def nnOddBondHamiltonian {d : ℕ} (n : Fin d → ℕ) (C : NNBondFamily n) :
    Matrix (MultiIndex n) (MultiIndex n) ℂ :=
  ∑ k : Fin (d - 1), if k.1 % 2 = 0 then adjPairMatrix n k.1 (by omega) (C k) else 0

/-- Even-bond nearest-neighbor Hamiltonian (0-based `k % 2 = 1`). -/
def nnEvenBondHamiltonian {d : ℕ} (n : Fin d → ℕ) (C : NNBondFamily n) :
    Matrix (MultiIndex n) (MultiIndex n) ℂ :=
  ∑ k : Fin (d - 1), if k.1 % 2 = 1 then adjPairMatrix n k.1 (by omega) (C k) else 0

/-- Odd-even bond partition `H = H_{\mathrm{odd}} + H_{\mathrm{even}}` of any nearest-neighbor
Hamiltonian. -/
theorem nnHamiltonian_eq_odd_add_even {d : ℕ} (n : Fin d → ℕ) (C : NNBondFamily n) :
    nnHamiltonian n C = nnOddBondHamiltonian n C + nnEvenBondHamiltonian n C := by
  rw [nnHamiltonian, nnOddBondHamiltonian, nnEvenBondHamiltonian, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rcases (show k.1 % 2 = 0 ∨ k.1 % 2 = 1 by omega) with h | h <;> simp [h]

/-- Pairwise commutativity of the summands in the odd-bond nearest-neighbor sector. -/
theorem commute_nnOddBondTerm {d : ℕ} (n : Fin d → ℕ) (C : NNBondFamily n) (k l : Fin (d - 1)) :
    Commute (if k.1 % 2 = 0 then adjPairMatrix n k.1 (by omega) (C k) else 0)
      (if l.1 % 2 = 0 then adjPairMatrix n l.1 (by omega) (C l) else 0) := by
  split_ifs with hk hl
  · rcases lt_trichotomy k.1 l.1 with hlt | heq | hgt
    · exact commute_adjPairMatrix_of_disjoint n (by omega) (by omega) (by omega) (C k) (C l)
    · rw [Fin.ext heq]
    · exact (commute_adjPairMatrix_of_disjoint n (by omega) (by omega) (by omega) (C l) (C k)).symm
  · exact Commute.zero_right _
  · exact Commute.zero_left _
  · exact Commute.zero_left _

/-- Pairwise commutativity of the summands in the even-bond nearest-neighbor sector. -/
theorem commute_nnEvenBondTerm {d : ℕ} (n : Fin d → ℕ) (C : NNBondFamily n) (k l : Fin (d - 1)) :
    Commute (if k.1 % 2 = 1 then adjPairMatrix n k.1 (by omega) (C k) else 0)
      (if l.1 % 2 = 1 then adjPairMatrix n l.1 (by omega) (C l) else 0) := by
  split_ifs with hk hl
  · rcases lt_trichotomy k.1 l.1 with hlt | heq | hgt
    · exact commute_adjPairMatrix_of_disjoint n (by omega) (by omega) (by omega) (C k) (C l)
    · rw [Fin.ext heq]
    · exact (commute_adjPairMatrix_of_disjoint n (by omega) (by omega) (by omega) (C l) (C k)).symm
  · exact Commute.zero_right _
  · exact Commute.zero_left _
  · exact Commute.zero_left _

/-- Exact product factorization of the odd-bond TEBD flow operator into local two-site
propagators. -/
theorem schrodingerFlow_nnOddBondHamiltonian {d : ℕ} (n : Fin d → ℕ) (h : ℝ) (C : NNBondFamily n) :
    schrodingerFlow h (nnOddBondHamiltonian n C) =
      (List.ofFn fun k : Fin (d - 1) ↦
        if k.1 % 2 = 0 then adjPairMatrix n k.1 (by omega) (schrodingerFlow h (C k)) else 1).prod :=
  by
  let Hsub : Fin (d - 1) → Matrix (MultiIndex n) (MultiIndex n) ℂ :=
    fun k ↦ if k.1 % 2 = 0 then adjPairMatrix n k.1 (by omega) (C k) else 0
  change schrodingerFlow h (∑ k : Fin (d - 1), Hsub k) = _
  rw [matrix_schrodingerFlow_sum_fin_of_commute h Hsub (commute_nnOddBondTerm n C)]
  congr 2; funext k; dsimp only [Hsub]; split_ifs
  · exact schrodingerFlow_adjPairMatrix n k.1 (by omega) h (C k)
  · exact schrodingerFlow_zero_right h

/-- Exact product factorization of the even-bond TEBD flow operator into local two-site
propagators. -/
theorem schrodingerFlow_nnEvenBondHamiltonian {d : ℕ} (n : Fin d → ℕ) (h : ℝ) (C : NNBondFamily n) :
    schrodingerFlow h (nnEvenBondHamiltonian n C) =
      (List.ofFn fun k : Fin (d - 1) ↦
        if k.1 % 2 = 1 then adjPairMatrix n k.1 (by omega) (schrodingerFlow h (C k)) else 1).prod :=
  by
  let Hsub : Fin (d - 1) → Matrix (MultiIndex n) (MultiIndex n) ℂ :=
    fun k ↦ if k.1 % 2 = 1 then adjPairMatrix n k.1 (by omega) (C k) else 0
  change schrodingerFlow h (∑ k : Fin (d - 1), Hsub k) = _
  rw [matrix_schrodingerFlow_sum_fin_of_commute h Hsub (commute_nnEvenBondTerm n C)]
  congr 2; funext k; dsimp only [Hsub]; split_ifs
  · exact schrodingerFlow_adjPairMatrix n k.1 (by omega) h (C k)
  · exact schrodingerFlow_zero_right h

/-- Order-2 MPO factorization `U((i_k, i_{k+1}), (j_k, j_{k+1})) = ∑_σ L(i_k, j_k, σ)
R(σ, i_{k+1}, j_{k+1})` of a two-site gate `U` across bond rank `b`. -/
structure TwoSiteGateFactor (nL nR b : ℕ) (U : Matrix (Fin nL × Fin nR) (Fin nL × Fin nR) ℂ) where
  /-- Left three-way core `L(i_k, j_k, σ)` at site `k`. -/
  leftCore : Fin nL → Fin nL → Fin b → ℂ
  /-- Right three-way core `R(σ, i_{k+1}, j_{k+1})` at site `k + 1`. -/
  rightCore : Fin b → Fin nR → Fin nR → ℂ
  /-- Contraction over the shared bond index `σ : Fin b` recovers `U`. -/
  factor_eq : ∀ (ik jk : Fin nL) (ik1 jk1 : Fin nR),
    (∑ σ : Fin b, leftCore ik jk σ * rightCore σ ik1 jk1) = U (ik, ik1) (jk, jk1)

/-- Canonical exact order-2 MPO factorization of an arbitrary two-site matrix `U` with bond rank
`nL * nL`. -/
def TwoSiteGateFactor.ofMatrix {nL nR : ℕ} (U : Matrix (Fin nL × Fin nR) (Fin nL × Fin nR) ℂ) :
    TwoSiteGateFactor nL nR (nL * nL) U where
  leftCore ik jk σ := if σ = finProdFinEquiv (ik, jk) then 1 else 0
  rightCore σ ik1 jk1 := U ((finProdFinEquiv.symm σ).1, ik1) ((finProdFinEquiv.symm σ).2, jk1)
  factor_eq ik jk ik1 jk1 := by
    rw [Finset.sum_eq_single (finProdFinEquiv (ik, jk))]
    · simp
    · intro σ _ hne; simp [hne]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))

/-- Bond-dimension profile for a two-site gate MPO at sites `(k, k + 1)`: bond rank `b` at interior
bond `k + 1` and rank `1` at all other bonds. -/
def twoSiteBondProfile (d k b : ℕ) (m : Fin (d + 1)) : ℕ :=
  if m.1 = k + 1 ∧ k + 1 < d then b else 1

@[simp, grind =] theorem twoSiteBondProfile_zero (d k b : ℕ) : twoSiteBondProfile d k b 0 = 1 := by
  simp [twoSiteBondProfile]

@[simp, grind =] theorem twoSiteBondProfile_last (d k b : ℕ) :
    twoSiteBondProfile d k b (Fin.last d) = 1 := by simp [twoSiteBondProfile]; omega

instance instNeZeroTwoSiteBondProfileZero (d k b : ℕ) : NeZero (twoSiteBondProfile d k b 0) := by
  rw [twoSiteBondProfile_zero]; infer_instance

instance instNeZeroTwoSiteBondProfileLast (d k b : ℕ) :
    NeZero (twoSiteBondProfile d k b (Fin.last d)) := by
  rw [twoSiteBondProfile_last]; infer_instance

/-- MPO embedding a two-site core pair `(L, R)` at adjacent sites `(k, k + 1)` with identity
cores on all other subsystems. -/
def twoSiteGateMPO {d : ℕ} (n : Fin d → ℕ) (k : ℕ) (hk : k + 1 < d) {b : ℕ}
    (L : Fin (n ⟨k, by omega⟩) → Fin (n ⟨k, by omega⟩) → Fin b → ℂ)
    (R : Fin b → Fin (n ⟨k + 1, hk⟩) → Fin (n ⟨k + 1, hk⟩) → ℂ) :
    TTOperator d n n (twoSiteBondProfile d k b) ℂ where
  cores q α iq jq β :=
    if h0 : q.1 = k then
      L (Fin.cast (congr_arg n (Fin.ext h0)) iq) (Fin.cast (congr_arg n (Fin.ext h0)) jq)
        (Fin.cast (by simp [twoSiteBondProfile, h0, hk]) β)
    else if h1 : q.1 = k + 1 then
      R (Fin.cast (by simp [twoSiteBondProfile, h1, hk]) α)
        (Fin.cast (congr_arg n (Fin.ext h1)) iq) (Fin.cast (congr_arg n (Fin.ext h1)) jq)
    else if iq = jq then 1 else 0

private def twoSiteBondChainEquiv (d k : ℕ) (hk : k + 1 < d) (b : ℕ) :
    Fin b ≃ ((m : Fin (d + 1)) → Fin (twoSiteBondProfile d k b m)) where
  toFun σ m :=
    if hm : m.1 = k + 1 then Fin.cast (by simp [twoSiteBondProfile, hm, hk]) σ
    else Fin.cast (by simp [twoSiteBondProfile, hm]) (0 : Fin 1)
  invFun γ := Fin.cast (by simp [twoSiteBondProfile, hk]) (γ ⟨k + 1, Nat.lt_succ_of_lt hk⟩)
  left_inv σ := by apply Fin.ext; simp
  right_inv γ := funext fun m ↦ by
    by_cases hm : m.1 = k + 1
    · rw [show m = ⟨k + 1, Nat.lt_succ_of_lt hk⟩ from Fin.ext hm]; apply Fin.ext; simp
    · have h1 : twoSiteBondProfile d k b m = 1 := by simp [twoSiteBondProfile, hm]
      apply Fin.ext; dsimp only; rw [dite_eq_right hm]
      have hlt : (γ m).1 < twoSiteBondProfile d k b m := (γ m).2
      have hzero : (Fin.cast h1.symm (0 : Fin 1)).1 = 0 := rfl; omega

/-- Evaluating `twoSiteGateMPO` for any `TwoSiteGateFactor` of `U` recovers `adjPairMatrix n k hk U`
exactly. -/
theorem eval_twoSiteGateMPO {d : ℕ} (n : Fin d → ℕ) (k : ℕ) (hk : k + 1 < d) {b : ℕ}
    {U : Matrix (Fin (n ⟨k, by omega⟩) × Fin (n ⟨k + 1, hk⟩))
      (Fin (n ⟨k, by omega⟩) × Fin (n ⟨k + 1, hk⟩)) ℂ}
    (F : TwoSiteGateFactor (n ⟨k, by omega⟩) (n ⟨k + 1, hk⟩) b U) :
    (twoSiteGateMPO n k hk F.leftCore F.rightCore).eval = adjPairMatrix n k hk U := by
  ext i j
  rw [ttOperator_eval_eq_sum_bondChain _ (twoSiteBondProfile_zero d k b)
      (twoSiteBondProfile_last d k b) i j,
    ← (twoSiteBondChainEquiv d k hk b).sum_comp, adjPairMatrix_apply]
  by_cases hcond : ∀ q : Fin d, q.1 ≠ k → q.1 ≠ k + 1 → i q = j q
  · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hcond), ← F.factor_eq]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    let q0 : Fin d := ⟨k, by omega⟩; let q1 : Fin d := ⟨k + 1, hk⟩
    have hq01 : q0 ≠ q1 := fun h ↦ by have : k = k + 1 := congr_arg Fin.val h; omega
    rw [← Finset.prod_subset (s₁ := {q0, q1}) (Finset.subset_univ _)]
    · rw [Finset.prod_pair hq01]; congr 1
      · simp [twoSiteGateMPO, q0, twoSiteBondChainEquiv]
      · simp [twoSiteGateMPO, q1, twoSiteBondChainEquiv]
    · intro q _ hqnot
      have hqk : q.1 ≠ k := fun h ↦ hqnot (Finset.mem_insert.mpr (Or.inl (Fin.ext h)))
      have hqk1 : q.1 ≠ k + 1 := fun h ↦
        hqnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext h))))
      simp [twoSiteGateMPO, hqk, hqk1, hcond q hqk hqk1]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hcond h)]
    push Not at hcond; obtain ⟨q, hqk, hqk1, hijq⟩ := hcond
    refine Finset.sum_eq_zero fun σ _ ↦ Finset.prod_eq_zero (Finset.mem_univ q) ?_
    simp [twoSiteGateMPO, hqk, hqk1, hijq]

end NearestNeighborTEBD

/-! ### 2. Dissipative Spin-1/2 XX Heisenberg Chain and Pure Dark Stationary State -/

section DissipativeHeisenbergXX

/-- Single-qubit raising operator `σ⁺ = |↑⟩⟨↓| = |0⟩⟨1|` in `{|↑⟩, |↓⟩}` (reusing
`QuantumInformation.bosonAnnihilate 2`). -/
def qubitRaise : Matrix (Fin 2) (Fin 2) ℂ := QuantumInformation.bosonAnnihilate 2

/-- Single-qubit lowering operator `σ⁻ = |↓⟩⟨↑| = |1⟩⟨0|` in `{|↑⟩, |↓⟩}` (reusing
`QuantumInformation.bosonCreate 2`). -/
def qubitLower : Matrix (Fin 2) (Fin 2) ℂ := QuantumInformation.bosonCreate 2

@[simp, grind =] theorem qubitRaise_conjTranspose : qubitRaiseᴴ = qubitLower :=
  QuantumInformation.conjTranspose_bosonAnnihilate 2

@[simp, grind =] theorem qubitLower_conjTranspose : qubitLowerᴴ = qubitRaise :=
  QuantumInformation.conjTranspose_bosonCreate 2

/-- Composite `d`-qubit raising operator `σ_j⁺` acting on site `j`. -/
def spinRaise (d : ℕ) (j : Fin d) :
    Matrix (MultiIndex (fun _ : Fin d ↦ 2)) (MultiIndex (fun _ : Fin d ↦ 2)) ℂ :=
  singleSiteMatrix (fun _ : Fin d ↦ 2) j qubitRaise

/-- Composite `d`-qubit lowering operator `σ_j⁻` acting on site `j`. -/
def spinLower (d : ℕ) (j : Fin d) :
    Matrix (MultiIndex (fun _ : Fin d ↦ 2)) (MultiIndex (fun _ : Fin d ↦ 2)) ℂ :=
  singleSiteMatrix (fun _ : Fin d ↦ 2) j qubitLower

/-- Composite `d`-qubit Pauli-X spin-flip operator `σ_jˣ` acting on site `j`. -/
def spinFlipX (d : ℕ) (j : Fin d) :
    Matrix (MultiIndex (fun _ : Fin d ↦ 2)) (MultiIndex (fun _ : Fin d ↦ 2)) ℂ :=
  singleSiteMatrix (fun _ : Fin d ↦ 2) j QuantumInformation.pauliXMatC

@[simp, grind =] theorem spinRaise_conjTranspose (d : ℕ) (j : Fin d) :
    (spinRaise d j)ᴴ = spinLower d j := by simp [spinRaise, spinLower]

@[simp, grind =] theorem spinLower_conjTranspose (d : ℕ) (j : Fin d) :
    (spinLower d j)ᴴ = spinRaise d j := by simp [spinRaise, spinLower]

/-- Nearest-neighbor spin-1/2 XX Heisenberg chain Hamiltonian
`∑_{j=0}^{d-2} (σ_j⁺ σ_{j+1}⁻ + σ_j⁻ σ_{j+1}⁺)`. -/
def heisenbergXXHamiltonian (d : ℕ) :
    Matrix (MultiIndex (fun _ : Fin d ↦ 2)) (MultiIndex (fun _ : Fin d ↦ 2)) ℂ :=
  ∑ j : Fin (d - 1), (spinRaise d ⟨j.1, by omega⟩ * spinLower d ⟨j.1 + 1, by omega⟩ +
    spinLower d ⟨j.1, by omega⟩ * spinRaise d ⟨j.1 + 1, by omega⟩)

/-- Hermiticity of the XX Heisenberg chain Hamiltonian `heisenbergXXHamiltonian d`. -/
theorem isHermitian_heisenbergXXHamiltonian (d : ℕ) : (heisenbergXXHamiltonian d).IsHermitian := by
  rw [Matrix.IsHermitian, heisenbergXXHamiltonian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let p : Fin d := ⟨j.1, by omega⟩; let q : Fin d := ⟨j.1 + 1, by omega⟩
  have hpq : p ≠ q := fun h ↦ by have : j.1 = j.1 + 1 := congr_arg Fin.val h; omega
  have hc1 : spinRaise d q * spinLower d p = spinLower d p * spinRaise d q :=
    (commute_singleSiteMatrix_of_ne (fun _ : Fin d ↦ 2) hpq qubitLower qubitRaise).symm.eq
  have hc2 : spinLower d q * spinRaise d p = spinRaise d p * spinLower d q :=
    (commute_singleSiteMatrix_of_ne (fun _ : Fin d ↦ 2) hpq qubitRaise qubitLower).symm.eq
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, spinRaise_conjTranspose,
    spinLower_conjTranspose]
  change spinRaise d q * spinLower d p + spinLower d q * spinRaise d p =
    spinRaise d p * spinLower d q + spinLower d p * spinRaise d q
  rw [hc1, hc2, add_comm]

/-- Single-site Lindblad relaxation jump operator `L_j = σ_j⁻ / √T_{\mathrm{decay}}`. -/
def heisenbergJumpOp (d : ℕ) (T_decay : ℝ) (j : Fin d) :
    Matrix (MultiIndex (fun _ : Fin d ↦ 2)) (MultiIndex (fun _ : Fin d ↦ 2)) ℂ :=
  (((Real.sqrt T_decay)⁻¹ : ℝ) : ℂ) • spinLower d j

/-- Bond-dimension-1 tensor-train state representing the all-spin-down product state `|↓⟩^{⊗ d}`. -/
def allSpinDownTT (d : ℕ) : TTDecomposition d (fun _ ↦ 2) (fun _ ↦ 1) ℂ :=
  TTDecomposition.ofOuterProd (fun _ s ↦ if s = 1 then 1 else 0)

/-- Evaluating `allSpinDownTT d` yields the basis ket `Pi.single (fun _ ↦ 1) 1`. -/
theorem eval_allSpinDownTT (d : ℕ) :
    (allSpinDownTT d).eval = Pi.single (fun _ : Fin d ↦ (1 : Fin 2)) (1 : ℂ) := by
  ext i; rw [allSpinDownTT, TTDecomposition.eval_ofOuterProd, Matrix.outerProd_apply]
  by_cases hi : i = fun _ : Fin d ↦ (1 : Fin 2)
  · subst hi; simp
  · have ⟨k, hk⟩ : ∃ k : Fin d, i k ≠ 1 := by
      by_contra hall; push Not at hall; exact hi (funext hall)
    rw [Pi.single_eq_of_ne hi]; exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

/-- Rank-1 two-level TT factor matrix representing the pure dark state `|↓⋯↓⟩⟨↓⋯↓|`. -/
def allSpinDownFactor (d : ℕ) : TTFactorMatrix d (fun _ ↦ 2) 1 (fun _ _ ↦ 1) where
  cols _ := allSpinDownTT d

/-- Every column of `allSpinDownFactor d` equals `allSpinDownTT d`. -/
@[simp, grind =] theorem allSpinDownFactor_cols (d : ℕ) (j : Fin 1) :
    (allSpinDownFactor d).cols j = allSpinDownTT d := rfl

/-- The all-spin-down density matrix `(allSpinDownFactor d).toDensityMatrix` is positive
semidefinite, Hermitian, and has unit trace `1`. -/
theorem allSpinDownFactor_state_props (d : ℕ) :
    (allSpinDownFactor d).toDensityMatrix.PosSemidef ∧
      (allSpinDownFactor d).toDensityMatrix.IsHermitian ∧
      (allSpinDownFactor d).toDensityMatrix.trace = 1 := by
  refine ⟨(allSpinDownFactor d).posSemidef_toDensityMatrix,
    (allSpinDownFactor d).isHermitian_toDensityMatrix, ?_⟩
  rw [(allSpinDownFactor d).trace_toDensityMatrix, Finset.univ_unique, Finset.sum_singleton]
  simp only [allSpinDownFactor_cols, eval_allSpinDownTT]
  rw [Finset.sum_eq_single (fun _ : Fin d ↦ (1 : Fin 2))]
  · simp
  · intro i _ hne; simp [Pi.single_eq_of_ne hne]
  · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))

/-- The all-spin-down density matrix `(allSpinDownFactor d).toDensityMatrix` satisfies the
canonical `Matrix.IsDensityMatrix` predicate. -/
theorem isDensityMatrix_allSpinDownFactor (d : ℕ) :
    (allSpinDownFactor d).toDensityMatrix.IsDensityMatrix :=
  let h := allSpinDownFactor_state_props d
  Matrix.isDensityMatrix_iff.mpr ⟨h.1, h.2.2⟩

/-- Every lowering operator `spinLower d j` annihilates the all-spin-down ket. -/
@[simp, grind =] theorem spinLower_mulVec_allSpinDown (d : ℕ) (j : Fin d) :
    spinLower d j *ᵥ (allSpinDownTT d).eval = 0 := by
  rw [eval_allSpinDownTT]; ext i
  have h0 : ∀ s : Fin 2, qubitLower s 1 = 0 := fun s ↦ by
    rw [qubitLower, QuantumInformation.bosonCreate_apply]
    split_ifs with h
    · omega
    · rfl
  simp [Matrix.mulVec_single, spinLower, singleSiteMatrix_apply, h0 (i j)]

/-- Every relaxation jump operator `heisenbergJumpOp d T_decay j` annihilates the all-spin-down
ket. -/
@[simp, grind =] theorem heisenbergJumpOp_mulVec_allSpinDown (d : ℕ) (T_decay : ℝ) (j : Fin d) :
    heisenbergJumpOp d T_decay j *ᵥ (allSpinDownTT d).eval = 0 := by
  rw [heisenbergJumpOp, Matrix.smul_mulVec, spinLower_mulVec_allSpinDown, smul_zero]

/-- The XX Heisenberg Hamiltonian annihilates the all-spin-down ket (`0`-eigenstate). -/
@[simp, grind =] theorem heisenbergXXHamiltonian_mulVec_allSpinDown (d : ℕ) :
    heisenbergXXHamiltonian d *ᵥ (allSpinDownTT d).eval = 0 := by
  ext i; rw [heisenbergXXHamiltonian, Matrix.sum_mulVec, Finset.sum_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  let p : Fin d := ⟨j.1, by omega⟩; let q : Fin d := ⟨j.1 + 1, by omega⟩
  have hpq : p ≠ q := fun h ↦ by have : j.1 = j.1 + 1 := congr_arg Fin.val h; omega
  have hcomm : spinLower d p * spinRaise d q = spinRaise d q * spinLower d p :=
    (commute_singleSiteMatrix_of_ne (fun _ : Fin d ↦ 2) hpq qubitLower qubitRaise).eq
  have hterm : (spinRaise d p * spinLower d q + spinLower d p * spinRaise d q) *ᵥ
      (allSpinDownTT d).eval = 0 := by
    rw [Matrix.add_mulVec, hcomm, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      spinLower_mulVec_allSpinDown, spinLower_mulVec_allSpinDown, Matrix.mulVec_zero,
      Matrix.mulVec_zero, add_zero]
  exact congr_fun hterm i

private lemma mul_toDensityMatrix_eq_zero_of_mulVec_eq_zero {ι : Type*}
    {d : ℕ} {n : Fin d → ℕ} {b : Fin 1 → Fin (d + 1) → ℕ}
    [∀ j, NeZero (b j 0)] [∀ j, NeZero (b j (Fin.last d))]
    (F : TTFactorMatrix d n 1 b) (M : Matrix ι (MultiIndex n) ℂ) (hM : M *ᵥ (F.cols 0).eval = 0) :
    M * F.toDensityMatrix = 0 := by
  ext i k; rw [Matrix.mul_apply]
  simp only [TTFactorMatrix.toDensityMatrix_apply, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, ← mul_assoc, ← Finset.sum_mul]
  have hrow : (∑ m : MultiIndex n, M i m * (F.cols 0).eval m) = (M *ᵥ (F.cols 0).eval) i := rfl
  rw [hrow, hM, Pi.zero_apply, zero_mul, Matrix.zero_apply]

/-- The pure all-spin-down product state `(allSpinDownFactor d).toDensityMatrix` is an exact dark
stationary state (`ℒ(ρ) = 0`) of the dissipative XX Heisenberg Lindblad generator. -/
theorem gklsGenerator_heisenbergXX_allSpinDownFactor (d : ℕ) (T_decay : ℝ) :
    Matrix.gklsGenerator (heisenbergXXHamiltonian d) (heisenbergJumpOp d T_decay)
      (allSpinDownFactor d).toDensityMatrix = 0 := by
  let ρ := (allSpinDownFactor d).toDensityMatrix
  have hρH : ρᴴ = ρ := (allSpinDownFactor d).isHermitian_toDensityMatrix.eq
  have hHρ : heisenbergXXHamiltonian d * ρ = 0 :=
    mul_toDensityMatrix_eq_zero_of_mulVec_eq_zero (allSpinDownFactor d)
      (heisenbergXXHamiltonian d) (heisenbergXXHamiltonian_mulVec_allSpinDown d)
  have hρH_mul : ρ * heisenbergXXHamiltonian d = 0 := by
    calc ρ * heisenbergXXHamiltonian d = ((heisenbergXXHamiltonian d)ᴴ * ρᴴ)ᴴ := by simp
      _ = (heisenbergXXHamiltonian d * ρ)ᴴ := by
          rw [(isHermitian_heisenbergXXHamiltonian d).eq, hρH]
      _ = 0 := by rw [hHρ, Matrix.conjTranspose_zero]
  rw [Matrix.gklsGenerator_apply]
  change (-Complex.I) • (heisenbergXXHamiltonian d * ρ - ρ * heisenbergXXHamiltonian d) +
      ∑ k : Fin d, (heisenbergJumpOp d T_decay k * ρ * (heisenbergJumpOp d T_decay k)ᴴ -
        (1 / 2 : ℂ) • ((heisenbergJumpOp d T_decay k)ᴴ * heisenbergJumpOp d T_decay k * ρ +
          ρ * (heisenbergJumpOp d T_decay k)ᴴ * heisenbergJumpOp d T_decay k)) = 0
  rw [hHρ, hρH_mul, sub_self, smul_zero, zero_add]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hLρ : heisenbergJumpOp d T_decay k * ρ = 0 :=
    mul_toDensityMatrix_eq_zero_of_mulVec_eq_zero (allSpinDownFactor d)
      (heisenbergJumpOp d T_decay k) (heisenbergJumpOp_mulVec_allSpinDown d T_decay k)
  have hρLH : ρ * (heisenbergJumpOp d T_decay k)ᴴ = 0 := by
    calc ρ * (heisenbergJumpOp d T_decay k)ᴴ = (heisenbergJumpOp d T_decay k * ρᴴ)ᴴ := by simp
      _ = (heisenbergJumpOp d T_decay k * ρ)ᴴ := by rw [hρH]
      _ = 0 := by rw [hLρ, Matrix.conjTranspose_zero]
  rw [hLρ, Matrix.zero_mul, Matrix.mul_assoc (heisenbergJumpOp d T_decay k)ᴴ, hLρ,
    Matrix.mul_zero, hρLH, Matrix.zero_mul, add_zero, smul_zero, sub_self]

/-- Single-site reduced density matrix `ρ^{(j)} = \mathrm{Tr}_{k ≠ j}(ρ)`. -/
def reducedDensitySite {d : ℕ} {n : Fin d → ℕ} (ρ : Matrix (MultiIndex n) (MultiIndex n) ℂ)
    (j : Fin d) : Matrix (Fin (n j)) (Fin (n j)) ℂ :=
  Matrix.of fun s t ↦ ∑ rest : (k : {k : Fin d // k ≠ j}) → Fin (n k.1),
    ρ ((Equiv.piSplitAt j (fun k ↦ Fin (n k))).symm (s, rest))
      ((Equiv.piSplitAt j (fun k ↦ Fin (n k))).symm (t, rest))

@[simp, grind =] theorem reducedDensitySite_apply {d : ℕ} {n : Fin d → ℕ}
    (ρ : Matrix (MultiIndex n) (MultiIndex n) ℂ) (j : Fin d) (s t : Fin (n j)) :
    reducedDensitySite ρ j s t = ∑ rest : (k : {k : Fin d // k ≠ j}) → Fin (n k.1),
      ρ ((Equiv.piSplitAt j (fun k ↦ Fin (n k))).symm (s, rest))
        ((Equiv.piSplitAt j (fun k ↦ Fin (n k))).symm (t, rest)) := rfl

/-- Partial trace preserves Hermiticity. -/
theorem isHermitian_reducedDensitySite {d : ℕ} {n : Fin d → ℕ}
    {ρ : Matrix (MultiIndex n) (MultiIndex n) ℂ} (hρ : ρ.IsHermitian) (j : Fin d) :
    (reducedDensitySite ρ j).IsHermitian := by
  ext s t; simp only [Matrix.conjTranspose_apply, reducedDensitySite_apply, star_sum]
  exact Finset.sum_congr rfl fun rest _ ↦ by
    simpa only [Matrix.conjTranspose_apply] using congr_fun (congr_fun hρ.eq _) _

/-- Partial trace preserves total matrix trace: `(reducedDensitySite ρ j).trace = ρ.trace`. -/
@[simp, grind =] theorem trace_reducedDensitySite {d : ℕ} {n : Fin d → ℕ}
    (ρ : Matrix (MultiIndex n) (MultiIndex n) ℂ) (j : Fin d) :
    (reducedDensitySite ρ j).trace = ρ.trace := by
  change (∑ s : Fin (n j), reducedDensitySite ρ j s s) = ∑ i : MultiIndex n, ρ i i
  simp_rw [reducedDensitySite_apply]; let e := (Equiv.piSplitAt j (fun k ↦ Fin (n k))).symm
  exact (Fintype.sum_prod_type fun p ↦ ρ (e p) (e p)).symm.trans (e.sum_comp fun i ↦ ρ i i)

/-- Partial trace preserves positive semidefiniteness. -/
theorem posSemidef_reducedDensitySite {d : ℕ} {n : Fin d → ℕ}
    {ρ : Matrix (MultiIndex n) (MultiIndex n) ℂ} (hρ : ρ.PosSemidef) (j : Fin d) :
    (reducedDensitySite ρ j).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_reducedDensitySite hρ.isHermitian j) fun v ↦ ?_
  let e := Equiv.piSplitAt j (fun k ↦ Fin (n k))
  let w : ((k : {k : Fin d // k ≠ j}) → Fin (n k.1)) → MultiIndex n → ℂ :=
    fun rest i ↦ if (e i).2 = rest then v (e i).1 else 0
  have heq : star v ⬝ᵥ (reducedDensitySite ρ j *ᵥ v) =
      ∑ rest : (k : {k : Fin d // k ≠ j}) → Fin (n k.1), star (w rest) ⬝ᵥ (ρ *ᵥ w rest) := by
    have hterm : ∀ rest : (k : {k : Fin d // k ≠ j}) → Fin (n k.1),
        star (w rest) ⬝ᵥ (ρ *ᵥ w rest) = ∑ s : Fin (n j), star (v s) * ∑ t : Fin (n j),
          ρ (e.symm (s, rest)) (e.symm (t, rest)) * v t := fun rest ↦ by
      rw [dotProduct, ← e.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.sum_eq_single rest]
      · simp only [w, Pi.star_apply, Equiv.apply_symm_apply, ↓reduceIte]; congr 1
        rw [Matrix.mulVec, dotProduct, ← e.symm.sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [Finset.sum_eq_single rest]
        · simp
        · intro r' _ hr'; simp [hr']
        · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
      · intro r' _ hr'; simp [w, hr']
      · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
    simp_rw [hterm]; rw [Finset.sum_comm, dotProduct]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.mul_sum, Matrix.mulVec, dotProduct]; congr 1
    simp_rw [reducedDensitySite_apply, Finset.sum_mul]; exact Finset.sum_comm
  rw [heq]; exact Finset.sum_nonneg fun rest _ ↦ hρ.dotProduct_mulVec_nonneg (w rest)

/-- Partial trace preserves `Matrix.IsDensityMatrix`. -/
theorem isDensityMatrix_reducedDensitySite {d : ℕ} {n : Fin d → ℕ}
    {ρ : Matrix (MultiIndex n) (MultiIndex n) ℂ} (hρ : ρ.IsDensityMatrix) (j : Fin d) :
    (reducedDensitySite ρ j).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr
    ⟨posSemidef_reducedDensitySite hρ.posSemidef j, (trace_reducedDensitySite ρ j).trans hρ.trace⟩

/-- Probability `p^↓(j) = ⟨↓| ρ^{(j)} |↓⟩` of measuring spin `j` in state `|↓⟩ = |1⟩`. -/
def spinDownProb {d : ℕ}
    (ρ : Matrix (MultiIndex (fun _ : Fin d ↦ 2)) (MultiIndex (fun _ : Fin d ↦ 2)) ℂ) (j : Fin d) :
    ℝ := (reducedDensitySite ρ j 1 1).re

/-- For every positive-semidefinite density matrix `ρ` of unit trace, `0 ≤ spinDownProb ρ j ≤ 1`. -/
theorem spinDownProb_bounds {d : ℕ}
    {ρ : Matrix (MultiIndex (fun _ : Fin d ↦ 2)) (MultiIndex (fun _ : Fin d ↦ 2)) ℂ}
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (j : Fin d) :
    0 ≤ spinDownProb ρ j ∧ spinDownProb ρ j ≤ 1 := by
  let σ := reducedDensitySite ρ j; have hσ := posSemidef_reducedDensitySite hρ j
  have hσtr : (σ 0 0).re + (σ 1 1).re = 1 := by
    have htr' : ∑ s : Fin 2, σ s s = 1 := (trace_reducedDensitySite ρ j).trans htr
    rw [Fin.sum_univ_two] at htr'; simpa [Complex.add_re] using congr_arg Complex.re htr'
  have hdiag (s : Fin 2) : 0 ≤ (σ s s).re := by
    have hd := hσ.dotProduct_mulVec_nonneg (Pi.single s 1)
    have hval : star (Pi.single s (1 : ℂ)) ⬝ᵥ (σ *ᵥ Pi.single s 1) = σ s s := by
      simp [Matrix.mulVec_single]
    exact (Complex.nonneg_iff.mp (hval ▸ hd)).1
  exact ⟨hdiag 1, by have := hdiag 0; change (σ 1 1).re ≤ 1; linarith⟩

/-- Compression bound for a 64-spin MPS column of bond dimension `≤ 5`: `≤ 3200 < 2^64`. -/
theorem heisenberg64_storageCount_bound {b : Fin 1 → Fin 65 → ℕ}
    (F : TTFactorMatrix 64 (fun _ ↦ 2) 1 b) (hb : ∀ k : Fin 65, b 0 k ≤ 5) :
    F.totalStorageCount ≤ 3200 ∧ 3200 < 2 ^ 64 := by
  refine ⟨?_, by norm_num⟩
  calc F.totalStorageCount ≤ 1 * (64 * 2 * 5 ^ 2) :=
        F.totalStorageCount_le_mul_sq (fun _ ↦ le_rfl) fun j k ↦ by
          rw [Subsingleton.elim j 0]; exact hb k
    _ = 3200 := by norm_num

end DissipativeHeisenbergXX

/-! ### 3. 25-Qubit Heavy-Hex Jaynes–Cummings + SWAP Cancellation and Circuit Propagation -/

section HeavyHexMockCircuit

/-- Two-qubit Jaynes–Cummings coupling `J (a_p a_q† + a_p† a_q)` in `{|0⟩, |1⟩}`. -/
def jaynesCummingsPair (d : ℕ) (p q : Fin d) (J : ℝ) :
    Matrix (MultiIndex (fun _ : Fin d ↦ 2)) (MultiIndex (fun _ : Fin d ↦ 2)) ℂ :=
  (J : ℂ) • (spinRaise d p * spinLower d q + spinLower d p * spinRaise d q)

/-- Hermiticity of `jaynesCummingsPair d p q J` for every pair `(p, q)` and real coupling `J`. -/
theorem isHermitian_jaynesCummingsPair (d : ℕ) (p q : Fin d) (J : ℝ) :
    (jaynesCummingsPair d p q J).IsHermitian := by
  rw [Matrix.IsHermitian, jaynesCummingsPair]
  simp only [Matrix.conjTranspose_smul, RCLike.star_def, Complex.conj_ofReal,
    Matrix.conjTranspose_add, Matrix.conjTranspose_mul, spinRaise_conjTranspose,
    spinLower_conjTranspose]
  congr 1; by_cases hpq : p = q
  · subst hpq; rw [add_comm]
  · have hc1 : spinRaise d q * spinLower d p = spinLower d p * spinRaise d q :=
      (commute_singleSiteMatrix_of_ne (fun _ : Fin d ↦ 2) hpq qubitLower qubitRaise).symm.eq
    have hc2 : spinLower d q * spinRaise d p = spinRaise d p * spinLower d q :=
      (commute_singleSiteMatrix_of_ne (fun _ : Fin d ↦ 2) hpq qubitRaise qubitLower).symm.eq
    rw [hc1, hc2, add_comm]

/-- Lattice Jaynes–Cummings Hamiltonian summed over coupling edges. -/
def jaynesCummingsHamiltonian (d : ℕ) (edges : List (Fin d × Fin d)) (J : Fin d → Fin d → ℝ) :
    Matrix (MultiIndex (fun _ : Fin d ↦ 2)) (MultiIndex (fun _ : Fin d ↦ 2)) ℂ :=
  (edges.map fun e ↦ jaynesCummingsPair d e.1 e.2 (J e.1 e.2)).sum

/-- Hermiticity of `jaynesCummingsHamiltonian`. -/
theorem isHermitian_jaynesCummingsHamiltonian (d : ℕ) (edges : List (Fin d × Fin d))
    (J : Fin d → Fin d → ℝ) : (jaynesCummingsHamiltonian d edges J).IsHermitian := by
  rw [jaynesCummingsHamiltonian]; induction edges with
  | nil => simp [Matrix.isHermitian_zero]
  | cons e rest ih => exact (isHermitian_jaynesCummingsPair d e.1 e.2 (J e.1 e.2)).add ih

/-- Single-qubit amplitude-damping jump operator `a_p / √T_p^{\mathrm{decay}}` in `{|0⟩, |1⟩}`. -/
def jaynesCummingsDecayJumpOp (d : ℕ) (T_decay : Fin d → ℝ) (p : Fin d) :
    Matrix (MultiIndex (fun _ : Fin d ↦ 2)) (MultiIndex (fun _ : Fin d ↦ 2)) ℂ :=
  (((Real.sqrt (T_decay p))⁻¹ : ℝ) : ℂ) • spinRaise d p

/-- Single-qubit dephasing jump operator `a_p† a_p / √T_p^{\mathrm{dephase}}` in `{|0⟩, |1⟩}`. -/
def jaynesCummingsDephaseJumpOp (d : ℕ) (T_dephase : Fin d → ℝ) (p : Fin d) :
    Matrix (MultiIndex (fun _ : Fin d ↦ 2)) (MultiIndex (fun _ : Fin d ↦ 2)) ℂ :=
  (((Real.sqrt (T_dephase p))⁻¹ : ℝ) : ℂ) • (spinLower d p * spinRaise d p)

/-- Unitary two-qubit SWAP operator `U_{\mathrm{SWAP}}^{pq}` permuting sites `p` and `q`. -/
def twoSiteSwapMatrix (d : ℕ) (p q : Fin d) :
    Matrix (MultiIndex (fun _ : Fin d ↦ 2)) (MultiIndex (fun _ : Fin d ↦ 2)) ℂ :=
  Matrix.of fun i j ↦ if i = j ∘ Equiv.swap p q then 1 else 0

@[simp, grind =] theorem twoSiteSwapMatrix_apply (d : ℕ) (p q : Fin d)
    (i j : MultiIndex (fun _ : Fin d ↦ 2)) :
    twoSiteSwapMatrix d p q i j = if i = j ∘ Equiv.swap p q then 1 else 0 := rfl

private lemma comp_swap_involutive {d : ℕ} (p q : Fin d) (b : MultiIndex (fun _ : Fin d ↦ 2)) :
    (b ∘ Equiv.swap p q) ∘ Equiv.swap p q = b :=
  funext fun r ↦ congr_arg b (Equiv.swap_apply_self p q r)

/-- Column `b` of `twoSiteSwapMatrix d p q` equals `Pi.single (b ∘ Equiv.swap p q) 1`. -/
@[simp, grind =] theorem twoSiteSwapMatrix_col (d : ℕ) (p q : Fin d)
    (b : MultiIndex (fun _ : Fin d ↦ 2)) :
    (twoSiteSwapMatrix d p q).col b = Pi.single (b ∘ Equiv.swap p q) 1 := by
  ext i; simp [twoSiteSwapMatrix_apply, Pi.single_apply]

/-- Action of `twoSiteSwapMatrix d p q` on any computational basis state `Pi.single b 1`. -/
@[grind =] theorem twoSiteSwapMatrix_mulVec_single (d : ℕ) (p q : Fin d)
    (b : MultiIndex (fun _ : Fin d ↦ 2)) :
    twoSiteSwapMatrix d p q *ᵥ Pi.single b (1 : ℂ) = Pi.single (b ∘ Equiv.swap p q) 1 := by
  simp [Matrix.mulVec_single]

/-- `twoSiteSwapMatrix d p q` is Hermitian. -/
theorem twoSiteSwapMatrix_isHermitian (d : ℕ) (p q : Fin d) :
    (twoSiteSwapMatrix d p q).IsHermitian := by
  ext i j
  have hiff : (j = i ∘ Equiv.swap p q) ↔ (i = j ∘ Equiv.swap p q) :=
    ⟨fun h ↦ by rw [h, comp_swap_involutive], fun h ↦ by rw [h, comp_swap_involutive]⟩
  simp only [Matrix.conjTranspose_apply, twoSiteSwapMatrix_apply, hiff]; split_ifs <;> simp

/-- Involutive identity `(U_{\mathrm{SWAP}}^{pq})^2 = 1`. -/
@[simp, grind =] theorem twoSiteSwapMatrix_sq_eq_one (d : ℕ) (p q : Fin d) :
    twoSiteSwapMatrix d p q ^ 2 = 1 := by
  rw [sq]; ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single (j ∘ Equiv.swap p q)]
  · simp only [twoSiteSwapMatrix_apply, ↓reduceIte, mul_one, comp_swap_involutive,
      Matrix.one_apply]
  · intro m _ hm; simp [twoSiteSwapMatrix_apply, hm]
  · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))

/-- `twoSiteSwapMatrix d p q` is unitary (`∈ Matrix.unitaryGroup`). -/
theorem twoSiteSwapMatrix_mem_unitaryGroup (d : ℕ) (p q : Fin d) :
    twoSiteSwapMatrix d p q ∈ Matrix.unitaryGroup (MultiIndex (fun _ : Fin d ↦ 2)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    (twoSiteSwapMatrix_isHermitian d p q).eq, ← sq, twoSiteSwapMatrix_sq_eq_one]

/-- Principal Hermitian SWAP logarithm generator `(π / (2 T_{\mathrm{gate}})) (I - U)`,
selecting the `-iπ` branch of `log(U_{\mathrm{SWAP}})` on the antisymmetric subspace
(Eq. (6.6), `main.tex` line 894). -/
def swapLogGenerator (d : ℕ) (p q : Fin d) (T_gate : ℝ) :
    Matrix (MultiIndex (fun _ : Fin d ↦ 2)) (MultiIndex (fun _ : Fin d ↦ 2)) ℂ :=
  ((Real.pi / (2 * T_gate) : ℝ) : ℂ) • (1 - twoSiteSwapMatrix d p q)

/-- Two-qubit SWAP control generator `H_{\mathrm{SWAP}}^{pq} = H_{\log}^{pq} - H_{\mathrm{JC}}`. -/
def swapControlHamiltonian (d : ℕ) (p q : Fin d) (T_gate J : ℝ) :
    Matrix (MultiIndex (fun _ : Fin d ↦ 2)) (MultiIndex (fun _ : Fin d ↦ 2)) ℂ :=
  swapLogGenerator d p q T_gate - jaynesCummingsPair d p q J

/-- Hermiticity of `swapControlHamiltonian d p q T_gate J`. -/
theorem isHermitian_swapControlHamiltonian (d : ℕ) (p q : Fin d) (T_gate J : ℝ) :
    (swapControlHamiltonian d p q T_gate J).IsHermitian := by
  have hlog : (swapLogGenerator d p q T_gate).IsHermitian := by
    rw [Matrix.IsHermitian, swapLogGenerator, Matrix.conjTranspose_smul, RCLike.star_def,
      Complex.conj_ofReal, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      (twoSiteSwapMatrix_isHermitian d p q).eq]
  exact hlog.sub (isHermitian_jaynesCummingsPair d p q J)

/-- Exact cancellation of the Jaynes–Cummings coupling by `swapControlHamiltonian`. -/
@[simp, grind =] theorem swapControlHamiltonian_add_jaynesCummingsPair (d : ℕ) (p q : Fin d)
    (T_gate J : ℝ) :
    swapControlHamiltonian d p q T_gate J + jaynesCummingsPair d p q J =
      swapLogGenerator d p q T_gate := sub_add_cancel _ _

/-- Exact gate synthesis: for `0 < T_gate`, evolving for duration `T_gate` under
`swapControlHamiltonian + jaynesCummingsPair` implements `twoSiteSwapMatrix d p q`. -/
theorem schrodingerFlow_swapControl_add_jaynesCummingsPair (d : ℕ) (p q : Fin d)
    {T_gate : ℝ} (hT : 0 < T_gate) (J : ℝ) :
    schrodingerFlow T_gate (swapControlHamiltonian d p q T_gate J + jaynesCummingsPair d p q J) =
      twoSiteSwapMatrix d p q := by
  let IdMat : Matrix (MultiIndex (fun _ : Fin d ↦ 2)) (MultiIndex (fun _ : Fin d ↦ 2)) ℂ := 1
  let U := twoSiteSwapMatrix d p q; rw [swapControlHamiltonian_add_jaynesCummingsPair]
  have hscale : schrodingerFlow T_gate (swapLogGenerator d p q T_gate) =
      schrodingerFlow (Real.pi / 2) (IdMat + (-U)) := by
    rw [schrodingerFlow_def, schrodingerFlow_def, swapLogGenerator, smul_smul, sub_eq_add_neg]
    congr 2
    have hT_ne : (T_gate : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    push_cast; field_simp [hT_ne]
  have h1sq : IdMat ^ 2 = 1 := one_pow 2
  have hUsq : (-U) ^ 2 = 1 := by rw [neg_sq]; exact twoSiteSwapMatrix_sq_eq_one d p q
  have hadd : schrodingerFlow (Real.pi / 2) (IdMat + (-U)) =
      schrodingerFlow (Real.pi / 2) IdMat * schrodingerFlow (Real.pi / 2) (-U) :=
    open scoped Matrix.Norms.Operator in
      schrodingerFlow_add_of_commute (Real.pi / 2) (Commute.one_left (-U))
  have he1 : schrodingerFlow (Real.pi / 2) IdMat =
      (Real.cos (Real.pi / 2) : ℂ) • 1 - (Complex.I * (Real.sin (Real.pi / 2) : ℂ)) • IdMat :=
    open scoped Matrix.Norms.Operator in
      schrodingerFlow_eq_cos_sub_I_sin_of_sq_eq_one h1sq (Real.pi / 2)
  have heU : schrodingerFlow (Real.pi / 2) (-U) =
      (Real.cos (Real.pi / 2) : ℂ) • 1 - (Complex.I * (Real.sin (Real.pi / 2) : ℂ)) • (-U) :=
    open scoped Matrix.Norms.Operator in
      schrodingerFlow_eq_cos_sub_I_sin_of_sq_eq_one hUsq (Real.pi / 2)
  rw [hscale, hadd, he1, heU, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp only [Complex.ofReal_zero, zero_smul, Complex.ofReal_one, mul_one, zero_sub, smul_neg,
    sub_neg_eq_add, zero_add, IdMat, U]
  rw [neg_mul, smul_mul_smul_comm, one_mul, Complex.I_mul_I, neg_smul, one_smul, neg_neg]

/-- State population `α_φ(ρ) = ⟨φ| ρ |φ⟩` of a reference state vector `φ` (`Eq. (6.10)`). -/
def statePopulation {d : ℕ} {n : Fin d → ℕ}
    (ρ : Matrix (MultiIndex n) (MultiIndex n) ℂ) (φ : MultiIndex n → ℂ) : ℝ :=
  (star φ ⬝ᵥ (ρ *ᵥ φ)).re

/-- Definitional expansion of `statePopulation`. -/
theorem statePopulation_def {d : ℕ} {n : Fin d → ℕ}
    (ρ : Matrix (MultiIndex n) (MultiIndex n) ℂ) (φ : MultiIndex n → ℂ) :
    statePopulation ρ φ = (star φ ⬝ᵥ (ρ *ᵥ φ)).re := rfl

/-- Low-rank factor overlap identity (`Eq. (6.10)`): for any TT factor matrix `F` with density
matrix `ρ = F.toDensityMatrix`, `⟨φ| ρ |φ⟩ = ∑_{j=0}^{r-1} ‖⟨v_j, φ⟩‖²`. -/
theorem statePopulation_toDensityMatrix_eq_sum_norm_sq {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
    {b : Fin r → Fin (d + 1) → ℕ} [∀ j, NeZero (b j 0)] [∀ j, NeZero (b j (Fin.last d))]
    (F : TTFactorMatrix d n r b) (φ : MultiIndex n → ℂ) :
    statePopulation F.toDensityMatrix φ =
      ∑ j : Fin r, ‖star (F.cols j).eval ⬝ᵥ φ‖ ^ 2 := by
  have hinner : star φ ⬝ᵥ (F.toDensityMatrix *ᵥ φ) =
      ∑ j : Fin r, (star φ ⬝ᵥ (F.cols j).eval) * (star (F.cols j).eval ⬝ᵥ φ) := by
    symm
    simp only [dotProduct, Matrix.mulVec, TTFactorMatrix.toDensityMatrix_apply, Pi.star_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun y _ ↦
      Finset.sum_congr rfl fun x _ ↦ by ring
  rw [statePopulation_def, hinner, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconj : star φ ⬝ᵥ (F.cols j).eval = star (star (F.cols j).eval ⬝ᵥ φ) := by
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hconj, RCLike.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

/-- Tensor-train contraction form of `Eq. (6.10)`: when the target state `φ = Φ.eval` is itself in
TT/MPS format (`bΦ 0 = 1`), `⟨Φ| F.toDensityMatrix |Φ⟩ = ∑_j ‖ttInnerSeq (F.cols j) Φ‖²`. -/
theorem statePopulation_toDensityMatrix_eq_sum_ttInnerSeq {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
    {b : Fin r → Fin (d + 1) → ℕ} {bΦ : Fin (d + 1) → ℕ}
    [∀ j, NeZero (b j 0)] [∀ j, NeZero (b j (Fin.last d))]
    [NeZero (bΦ 0)] [NeZero (bΦ (Fin.last d))]
    (F : TTFactorMatrix d n r b) (Φ : TTDecomposition d n bΦ ℂ)
    (hb0 : ∀ j : Fin r, b j 0 = 1) (hbΦ0 : bΦ 0 = 1) :
    statePopulation F.toDensityMatrix Φ.eval =
      ∑ j : Fin r, ‖ttInnerSeq (F.cols j) Φ‖ ^ 2 := by
  rw [statePopulation_toDensityMatrix_eq_sum_norm_sq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ttInnerSeq_eq_sum_conj_mul (F.cols j) Φ (hb0 j) hbΦ0]
  have hconj : (∑ i : MultiIndex n, star (Φ.eval i) * (F.cols j).eval i) =
      star (star (F.cols j).eval ⬝ᵥ Φ.eval) := by
    simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hconj, norm_star]

/-- Excited-state probability `p^{|1⟩}(j) = ⟨1| ρ_j |1⟩` of qubit `j` via single-site partial trace
(`Eq. (6.11)`). -/
def qubitExcitedProb {d : ℕ}
    (ρ : Matrix (MultiIndex (fun _ : Fin d ↦ 2)) (MultiIndex (fun _ : Fin d ↦ 2)) ℂ) (j : Fin d) :
    ℝ := (reducedDensitySite ρ j 1 1).re

/-- Definitional expansion of `qubitExcitedProb`. -/
theorem qubitExcitedProb_def {d : ℕ}
    (ρ : Matrix (MultiIndex (fun _ : Fin d ↦ 2)) (MultiIndex (fun _ : Fin d ↦ 2)) ℂ) (j : Fin d) :
    qubitExcitedProb ρ j = (reducedDensitySite ρ j 1 1).re := rfl

/-- For every density matrix `ρ`, `0 ≤ qubitExcitedProb ρ j ≤ 1`. -/
theorem qubitExcitedProb_bounds {d : ℕ}
    {ρ : Matrix (MultiIndex (fun _ : Fin d ↦ 2)) (MultiIndex (fun _ : Fin d ↦ 2)) ℂ}
    (hρ : ρ.IsDensityMatrix) (j : Fin d) :
    0 ≤ qubitExcitedProb ρ j ∧ qubitExcitedProb ρ j ≤ 1 :=
  spinDownProb_bounds hρ.posSemidef hρ.trace j

/-- Five piecewise-constant SWAP gate layers on the 25-qubit heavy-hex lattice (`Fin 25`). -/
def heavyHexGateLayer : Fin 5 → List (Fin 25 × Fin 25)
  | 0 => [(0, 1), (9, 10), (12, 13), (22, 23)] | 1 => [(1, 2), (8, 9), (13, 14), (21, 22)]
  | 2 => [(2, 3), (7, 8), (14, 15), (20, 21)] | 3 => [(3, 4), (6, 7), (15, 16), (19, 20)]
  | 4 => [(4, 5), (16, 17)]

/-- Unitary circuit layer product for step `l : Fin 5` on the 25-qubit heavy-hex lattice. -/
def heavyHexLayerOp (l : Fin 5) :
    Matrix (MultiIndex (fun _ : Fin 25 ↦ 2)) (MultiIndex (fun _ : Fin 25 ↦ 2)) ℂ :=
  ((heavyHexGateLayer l).map fun pq ↦ twoSiteSwapMatrix 25 pq.1 pq.2).prod

/-- Ideal uncoupled reference bitstrings `φ_0, …, φ_5` (`MultiIndex (fun _ : Fin 25 ↦ 2)`). -/
def heavyHexPhi : Fin 6 → MultiIndex (fun _ : Fin 25 ↦ 2)
  | 0 => fun q ↦ if q.1 = 0 ∨ q.1 = 10 ∨ q.1 = 12 ∨ q.1 = 23 then 1 else 0
  | 1 => fun q ↦ if q.1 = 1 ∨ q.1 = 9 ∨ q.1 = 13 ∨ q.1 = 22 then 1 else 0
  | 2 => fun q ↦ if q.1 = 2 ∨ q.1 = 8 ∨ q.1 = 14 ∨ q.1 = 21 then 1 else 0
  | 3 => fun q ↦ if q.1 = 3 ∨ q.1 = 7 ∨ q.1 = 15 ∨ q.1 = 20 then 1 else 0
  | 4 => fun q ↦ if q.1 = 4 ∨ q.1 = 6 ∨ q.1 = 16 ∨ q.1 = 19 then 1 else 0
  | 5 => fun q ↦ if q.1 = 5 ∨ q.1 = 6 ∨ q.1 = 17 ∨ q.1 = 19 then 1 else 0

private lemma swapList_mulVec_single {d : ℕ} (pairs : List (Fin d × Fin d))
    (b : MultiIndex (fun _ : Fin d ↦ 2)) :
    ((pairs.map fun pq ↦ twoSiteSwapMatrix d pq.1 pq.2).prod) *ᵥ Pi.single b (1 : ℂ) =
      Pi.single (pairs.foldr (fun pq acc ↦ acc ∘ Equiv.swap pq.1 pq.2) b) 1 := by
  induction pairs with
  | nil => simp only [List.map_nil, List.prod_nil, List.foldr_nil, Matrix.one_mulVec]
  | cons pq rest ih =>
    rw [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, ih, twoSiteSwapMatrix_mulVec_single,
      List.foldr_cons]

private lemma heavyHexGateLayer_foldr_eq (l : Fin 5) (q : Fin 25) :
    (heavyHexGateLayer l).foldr (fun pq acc ↦ acc ∘ Equiv.swap pq.1 pq.2)
      (heavyHexPhi l.castSucc) q = heavyHexPhi l.succ q := by revert l q; decide

/-- Each SWAP layer `heavyHexLayerOp l` maps `|φ_l⟩` to `|φ_{l+1}⟩`. -/
theorem heavyHexLayerOp_step (l : Fin 5) :
    heavyHexLayerOp l *ᵥ Pi.single (heavyHexPhi l.castSucc) (1 : ℂ) =
      Pi.single (heavyHexPhi l.succ) 1 := by
  rw [heavyHexLayerOp, swapList_mulVec_single]
  exact congr_arg (fun b ↦ Pi.single b (1 : ℂ)) (funext (heavyHexGateLayer_foldr_eq l))

/-- Applying all five heavy-hex SWAP layers sequentially transfers `|φ_0⟩` to `|φ_5⟩`. -/
theorem heavyHexCircuit_five_layers :
    heavyHexLayerOp 4 *ᵥ (heavyHexLayerOp 3 *ᵥ (heavyHexLayerOp 2 *ᵥ
      (heavyHexLayerOp 1 *ᵥ (heavyHexLayerOp 0 *ᵥ Pi.single (heavyHexPhi 0) (1 : ℂ))))) =
      Pi.single (heavyHexPhi 5) 1 := by
  have h0 := heavyHexLayerOp_step 0; have h1 := heavyHexLayerOp_step 1
  have h2 := heavyHexLayerOp_step 2; have h3 := heavyHexLayerOp_step 3
  have h4 := heavyHexLayerOp_step 4; dsimp at h0 h1 h2 h3 h4; rw [h0, h1, h2, h3, h4]

/-- The six intermediate bitstrings `heavyHexPhi 0, …, heavyHexPhi 5` are pairwise distinct. -/
theorem heavyHexPhi_injective : Function.Injective heavyHexPhi := by
  intro i j hij; have hall : ∀ q : Fin 25, heavyHexPhi i q = heavyHexPhi j q := congr_fun hij
  revert i j hall; decide

/-- Orthonormality `|⟨φ_j | φ_i⟩|² = δ_{i, j}` of the six heavy-hex circuit target states. -/
theorem heavyHexPhi_overlap_sq (i j : Fin 6) :
    ‖star (Pi.single (heavyHexPhi j) (1 : ℂ)) ⬝ᵥ Pi.single (heavyHexPhi i) (1 : ℂ)‖ ^ 2 =
      if i = j then 1 else 0 := by
  have hdot : star (Pi.single (heavyHexPhi j) (1 : ℂ)) ⬝ᵥ Pi.single (heavyHexPhi i) (1 : ℂ) =
      if heavyHexPhi i = heavyHexPhi j then 1 else 0 := by
    rw [dotProduct, Finset.sum_eq_single (heavyHexPhi i)]
    · by_cases h : heavyHexPhi i = heavyHexPhi j <;> simp [h]
    · intro b _ hb; simp [Pi.single_eq_of_ne hb]
    · exact fun hm ↦ False.elim (hm (Finset.mem_univ _))
  simp only [hdot, heavyHexPhi_injective.eq_iff]; split_ifs <;> simp

end HeavyHexMockCircuit

end Papers.arxiv_2605_01494

end
