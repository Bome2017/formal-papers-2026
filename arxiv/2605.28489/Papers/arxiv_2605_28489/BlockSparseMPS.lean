module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Rupprecht, Sabine Wölk, "Faster
   matrix product state preparation by exploiting symmetry-induced block-sparsity",
   arXiv:2605.28489, https://arxiv.org/abs/2605.28489. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_28489.BerryDecomposition
public import Papers.arxiv_2605_28489.UnitarySynthesis
import Mathlib.Data.List.Sort
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.Linarith

/-!
# MPS Preparation and Symmetry-Induced Block-Diagonalization (`arXiv:2605.28489`, Sections 1 & 3)

This module formalizes Section 1 (`main.tex:80-165`) and the structural block-diagonalization
results of Section 3 (`main.tex:392-443`) of Felix Rupprecht and Sabine Wölk, *"Faster matrix
product state preparation by exploiting symmetry-induced block-sparsity"* (`arXiv:2605.28489`).

## Main results

- `mps_gauge_invariance`: gauge transformation `M_i ↦ M_i X`, `M_{i+1} ↦ X⁻¹ M_{i+1}` preserves
  all MPS amplitudes (`main.tex:91`).
- `siteIsometry_hasOrthonormalCols_iff_rightCanonicalAt`,
  `siteIsometry_hasOrthonormalCols_of_rightCanonical`: eq. (1) (`\label{eq:site_unitary}`,
  `main.tex:92-97`).
- `exists_unitary_extension_fin`: every `N × K` isometry (`HasOrthonormalCols`) extends to a
  unitary (or orthogonal) `N × N` matrix (`main.tex:97-100`).
- `sequential_mps_preparation_correct`: sequential circuit `U_n ⋯ U_1` on `|0⋯0⟩|0⟩_anc` prepares
  `|Φ⟩ ⊗ |0⟩_anc` and uncomputes the ancilla register (`main.tex:102-158`, `fig:linear_mps_prep`).
- `charge_conserving_implies_eigenstate`, `charge_conserving_iff_eigenstate`,
  `charge_conserving_site_one_iff`, `mps_charge_conserving_global_eigenstate`: eq. (5)
  (`\label{eq:charge_cons}`, `main.tex:408-425`) for arbitrary global abelian symmetries.
- `siteIsometry_isBlockSparse_of_chargeConserving`, `blockSparse_sector_height_ge_width`:
  symmetry-induced block-sparsity and per-sector inequality `k_c ≤ m_c` (`main.tex:428-436`).
- `contigEquiv`, `blockDiagFromSizes_one`, `blockDiagFromSizes_mul`,
  `blockDiagFromSizes_mem_unitaryGroup`: contiguous block indexing and algebra of block-diagonal
  matrices.
- `blockSparse_isometry_blockDiag_factorization`, `_complex`, `_real`: main structural theorem
  `[U' *] = W V Qᴴ` with `W = P_r P_o`, `Q = P_c P_o`, and size-ordered unitary/orthogonal
  block-diagonal `V` (`main.tex:435-443`, `fig:transform_to_block_diagonal`).
-/

public section

namespace Papers.arxiv_2605_28489

open Matrix

/-! ### Section 1: MPS Gauge Invariance, Site Isometries, and Sequential Preparation -/

private def castRows {a b c : ℕ} {α : Type*} (h : a = b) (A : Matrix (Fin a) (Fin c) α) :
    Matrix (Fin b) (Fin c) α :=
  Matrix.of fun i j ↦ A (Fin.cast h.symm i) j

private def castCols {a b c : ℕ} {α : Type*} (h : b = c) (A : Matrix (Fin a) (Fin b) α) :
    Matrix (Fin a) (Fin c) α :=
  Matrix.of fun i j ↦ A i (Fin.cast h.symm j)

/-- Apply an invertible gauge transformation `(X, Xinv)` at the bond between site `i` and site
`i + 1` of an MPS (`main.tex:91`). -/
def gaugeTransformMPS {𝕜 : Type*} [Semiring 𝕜] {n D : ℕ} (M : MPS 𝕜 n D)
    (i : Fin n) (_hi : i.val + 1 < n)
    (X Xinv : Matrix (Fin (M.bondDim i.succ)) (Fin (M.bondDim i.succ)) 𝕜) : MPS 𝕜 n D where
  bondDim := M.bondDim
  left_boundary := M.left_boundary
  right_boundary := M.right_boundary
  tensor j d :=
    if hj : j = i then
      castCols (by rw [hj]) (castRows (by rw [hj]) (M.tensor i d * X))
    else if hj' : j.val = i.val + 1 then
      have hcast : M.bondDim j.castSucc = M.bondDim i.succ :=
        congrArg M.bondDim (Fin.ext (by simp [hj']))
      castRows hcast.symm (Xinv * castRows hcast (M.tensor j d))
    else
      M.tensor j d

/-- **MPS gauge invariance (`main.tex:91`)**: replacing `M_i^d ↦ M_i^d X` and
`M_{i+1}^d ↦ X⁻¹ M_{i+1}^d` for an invertible bond matrix `X` (`X * Xinv = 1`) leaves every MPS
amplitude `mpsAmplitude M d` invariant. -/
theorem mps_gauge_invariance {𝕜 : Type*} [Semiring 𝕜] {n D : ℕ} (M : MPS 𝕜 n D)
    (i : Fin n) (hi : i.val + 1 < n)
    (X Xinv : Matrix (Fin (M.bondDim i.succ)) (Fin (M.bondDim i.succ)) 𝕜)
    (hX : X * Xinv = 1) (d : Fin n → Fin D) :
    mpsAmplitude (gaugeTransformMPS M i hi X Xinv) d = mpsAmplitude M d := by
  let M' := gaugeTransformMPS M i hi X Xinv
  have hprefix : ∀ (k : ℕ) (hk : k ≤ n) (a : Fin (M.bondDim 0))
      (b : Fin (M.bondDim ⟨k, Nat.lt_succ_of_le hk⟩)),
      if hki : k = i.val + 1 then
        have hdim : M.bondDim ⟨k, Nat.lt_succ_of_le hk⟩ = M.bondDim i.succ :=
          congrArg M.bondDim (Fin.ext (by simp [hki]))
        mpsPrefixProd M' k hk d a b =
          (mpsPrefixProd M k hk d * castCols hdim.symm (castRows hdim.symm X)) a b
      else
        mpsPrefixProd M' k hk d a b = mpsPrefixProd M k hk d a b := by
    intro k
    induction k with
    | zero =>
      intro hk a b
      have hne : (0 : ℕ) ≠ i.val + 1 := by omega
      simp only [hne, ↓reduceDIte, mpsPrefixProd_zero]
      rfl
    | succ k ih =>
      intro hk a b
      let j : Fin n := ⟨k, hk⟩
      by_cases hki : k + 1 = i.val + 1
      · simp only [hki, ↓reduceDIte]
        have hkne : k ≠ i.val + 1 := by omega
        have hjeq : j = i := Fin.ext (by dsimp only [j]; omega)
        have hL : mpsPrefixProd M' (k + 1) hk d a b =
            ∑ c : Fin (M.bondDim j.castSucc),
              mpsPrefixProd M' k (Nat.le_of_succ_le hk) d a c * M'.tensor j (d j) c b :=
          mpsPrefixProd_succ_apply M' hk d a b
        rw [hL, Matrix.mul_apply]
        have hdim : M.bondDim ⟨k + 1, Nat.lt_succ_of_le hk⟩ = M.bondDim i.succ :=
          congrArg M.bondDim (Fin.ext (by simp [hki]))
        have hsum1 :
            ∑ c : Fin (M.bondDim j.castSucc),
              mpsPrefixProd M' k (Nat.le_of_succ_le hk) d a c * M'.tensor j (d j) c b =
            ∑ c : Fin (M.bondDim j.castSucc),
              mpsPrefixProd M k (Nat.le_of_succ_le hk) d a c *
                ∑ r : Fin (M.bondDim ⟨k + 1, Nat.lt_succ_of_le hk⟩),
                  M.tensor j (d j) c r * castCols hdim.symm (castRows hdim.symm X) r b := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have hih := ih (Nat.le_of_succ_le hk) a c
          simp only [hkne, ↓reduceDIte] at hih
          rw [hih]
          congr 1
          have hMj : M'.tensor j (d j) c b =
              (M.tensor i (d i) * X) (Fin.cast (by rw [hjeq]) c) (Fin.cast hdim b) := by
            simp [M', gaugeTransformMPS, hjeq, castRows, castCols]
          rw [hMj, Matrix.mul_apply]
          refine Finset.sum_bij'
            (fun r _ ↦ Fin.cast hdim.symm r)
            (fun r _ ↦ Fin.cast hdim r)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ ↦ Fin.ext rfl)
            (fun _ _ ↦ Fin.ext rfl)
            (fun r _ ↦ ?_)
          have hT : M.tensor i (d i) (Fin.cast (by rw [hjeq]) c) r =
              M.tensor j (d j) c (Fin.cast hdim.symm r) := by
            subst hjeq; rfl
          rw [hT]
          simp [castRows, castCols]
        rw [hsum1]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [mpsPrefixProd_succ_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ ↦ (mul_assoc _ _ _).symm
      · simp only [hki, ↓reduceDIte]
        have hL : mpsPrefixProd M' (k + 1) hk d a b =
            ∑ c : Fin (M.bondDim j.castSucc),
              mpsPrefixProd M' k (Nat.le_of_succ_le hk) d a c * M'.tensor j (d j) c b :=
          mpsPrefixProd_succ_apply M' hk d a b
        rw [hL, mpsPrefixProd_succ_apply]
        by_cases hk1 : k = i.val + 1
        · have hne_ji : j ≠ i := fun h ↦ hki (by
            have := congrArg Fin.val h; dsimp only [j] at this; omega)
          have hdim : M.bondDim j.castSucc = M.bondDim i.succ :=
            congrArg M.bondDim (Fin.ext (by simp [j, hk1]))
          have hMj : ∀ c : Fin (M.bondDim j.castSucc),
              M'.tensor j (d j) c b =
                ∑ t : Fin (M.bondDim j.castSucc),
                  Xinv (Fin.cast hdim c) (Fin.cast hdim t) * M.tensor j (d j) t b := by
            intro c
            simp only [M', gaugeTransformMPS, hne_ji, ↓reduceDIte]
            simp only [j, hk1, ↓reduceDIte, castRows, Matrix.of_apply, Matrix.mul_apply]
            refine Finset.sum_bij'
              (fun t _ ↦ Fin.cast hdim.symm t)
              (fun t _ ↦ Fin.cast hdim t)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ ↦ Fin.ext rfl)
              (fun _ _ ↦ Fin.ext rfl)
              (fun t _ ↦ rfl)
          have hih_eq : ∀ c : Fin (M.bondDim j.castSucc),
              mpsPrefixProd M' k (Nat.le_of_succ_le hk) d a c =
                ∑ s : Fin (M.bondDim j.castSucc),
                  mpsPrefixProd M k (Nat.le_of_succ_le hk) d a s *
                    X (Fin.cast hdim s) (Fin.cast hdim c) := by
            intro c
            have h := ih (Nat.le_of_succ_le hk) a c
            simp only [hk1, ↓reduceDIte, Matrix.mul_apply, castCols, castRows,
              Matrix.of_apply] at h
            exact h
          simp_rw [hih_eq, hMj, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_comm]
          have hinner :
              (∑ t : Fin (M.bondDim j.castSucc),
                ∑ c : Fin (M.bondDim j.castSucc),
                  mpsPrefixProd M k (Nat.le_of_succ_le hk) d a s *
                    X (Fin.cast hdim s) (Fin.cast hdim c) *
                    (Xinv (Fin.cast hdim c) (Fin.cast hdim t) * M.tensor j (d j) t b)) =
              ∑ t : Fin (M.bondDim j.castSucc),
                mpsPrefixProd M k (Nat.le_of_succ_le hk) d a s *
                  ((X * Xinv) (Fin.cast hdim s) (Fin.cast hdim t) * M.tensor j (d j) t b) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            have hrw : ∀ c : Fin (M.bondDim j.castSucc),
                mpsPrefixProd M k (Nat.le_of_succ_le hk) d a s *
                  X (Fin.cast hdim s) (Fin.cast hdim c) *
                  (Xinv (Fin.cast hdim c) (Fin.cast hdim t) * M.tensor j (d j) t b) =
                mpsPrefixProd M k (Nat.le_of_succ_le hk) d a s *
                  ((X (Fin.cast hdim s) (Fin.cast hdim c) *
                    Xinv (Fin.cast hdim c) (Fin.cast hdim t)) * M.tensor j (d j) t b) :=
              fun _ ↦ by simp only [mul_assoc]
            simp_rw [hrw, ← Finset.mul_sum, ← Finset.sum_mul]
            congr 2
            rw [Matrix.mul_apply]
            refine Finset.sum_bij'
              (fun c _ ↦ Fin.cast hdim c)
              (fun c _ ↦ Fin.cast hdim.symm c)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ ↦ Fin.ext rfl)
              (fun _ _ ↦ Fin.ext rfl)
              (fun _ _ ↦ rfl)
          rw [hinner, hX]
          rw [Finset.sum_eq_single s]
          · simp; rfl
          · intro t _ hts
            have hne : Fin.cast hdim s ≠ Fin.cast hdim t := fun e ↦
              hts (Fin.ext (congrArg Fin.val e).symm)
            simp [Matrix.one_apply_ne hne]
          · intro hm; exact absurd (Finset.mem_univ s) hm
        · have hne_ji : j ≠ i := fun h ↦ hki (by
            have := congrArg Fin.val h; dsimp only [j] at this; omega)
          have hMj : M'.tensor j (d j) = M.tensor j (d j) := by
            simp [M', gaugeTransformMPS, hne_ji, j, hk1]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have hih := ih (Nat.le_of_succ_le hk) a c
          simp only [hk1, ↓reduceDIte] at hih
          rw [hih, hMj]
  have hn := hprefix n le_rfl ⟨0, by rw [M.left_boundary]; omega⟩
    ⟨0, by rw [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from rfl,
      M.right_boundary]; omega⟩
  have hne : n ≠ i.val + 1 := by omega
  simp only [hne, ↓reduceDIte] at hn
  rw [mpsAmplitude_eq, mpsAmplitude_eq]
  exact hn

/-- **Equation (1) (`\label{eq:site_unitary}`, `main.tex:92-97`)**: the site matrix
`U_i' = [M_i^1 ⋯ M_i^D]ᵀ` has orthonormal columns if and only if site `i` is in right-canonical
form `∑_d M_i^d (M_i^d)ᴴ = I`. Holds over any commutative star-ring (in particular `ℂ` and `ℝ`). -/
theorem siteIsometry_hasOrthonormalCols_iff_rightCanonicalAt {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    {n D : ℕ} (M : MPS 𝕜 n D) (i : Fin n) :
    HasOrthonormalCols (siteIsometry M i) ↔ IsRightCanonicalAt M i := by
  rw [hasOrthonormalCols_iff, isRightCanonicalAt_iff, ← Matrix.ext_iff, ← Matrix.ext_iff]
  constructor
  · intro h u₂ u₁
    have hu := h u₁ u₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, siteIsometry_apply,
      Fintype.sum_prod_type, Matrix.sum_apply, Matrix.one_apply] at hu ⊢
    have hite : (if u₂ = u₁ then (1 : 𝕜) else 0) = if u₁ = u₂ then 1 else 0 := by
      by_cases h12 : u₁ = u₂ <;> simp [h12, Ne.symm]
    rw [hite, ← hu]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun v _ ↦ mul_comm _ _
  · intro h u₁ u₂
    have hu := h u₂ u₁
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, siteIsometry_apply,
      Fintype.sum_prod_type, Matrix.sum_apply, Matrix.one_apply] at hu ⊢
    have hite : (if u₁ = u₂ then (1 : 𝕜) else 0) = if u₂ = u₁ then 1 else 0 := by
      by_cases h12 : u₁ = u₂ <;> simp [h12, Ne.symm]
    rw [hite, ← hu]
    refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun v _ ↦ mul_comm _ _

/-- Right-canonical MPS implies every site isometry `U_i'` has orthonormal columns
(`main.tex:92-97`). -/
theorem siteIsometry_hasOrthonormalCols_of_rightCanonical {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    {n D : ℕ} {M : MPS 𝕜 n D} (hrc : IsRightCanonical M) (i : Fin n) :
    HasOrthonormalCols (siteIsometry M i) :=
  (siteIsometry_hasOrthonormalCols_iff_rightCanonicalAt M i).mpr
    ((isRightCanonical_iff M).mp hrc i)

/-- **Unitary/orthogonal extension of a rectangular isometry (`main.tex:97-100`)**:
any `N × K` matrix `A` over `[RCLike 𝕜]` with orthonormal columns (`HasOrthonormalCols A`)
satisfies `K ≤ N` and extends to a square unitary (or orthogonal when `𝕜 = ℝ`) matrix
`U ∈ unitaryGroup (Fin N) 𝕜` whose first `K` columns equal `A`. -/
theorem exists_unitary_extension_fin {N K : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin N) (Fin K) 𝕜} (hA : HasOrthonormalCols A) :
    ∃ (hKN : K ≤ N) (U : Matrix (Fin N) (Fin N) 𝕜),
      U ∈ Matrix.unitaryGroup (Fin N) 𝕜 ∧
      ∀ (i : Fin N) (j : Fin K), U i ⟨j.val, lt_of_lt_of_le j.isLt hKN⟩ = A i j := by
  have hKN : K ≤ N := by simpa using card_le_of_hasOrthonormalCols hA
  let E : Matrix (Fin N) (Fin K) 𝕜 := rectDiagonal (fun _ ↦ (1 : 𝕜))
  have hgram : Eᴴ * E = Aᴴ * A := by
    rw [conjTranspose_rectDiagonal_mul_rectDiagonal hKN, (hasOrthonormalCols_iff A).mp hA]
    ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]
  obtain ⟨U, hU, hUE⟩ := exists_unitary_mul_eq_of_conjTranspose_mul_eq_rclike E A hgram
  refine ⟨hKN, U, hU, fun i j ↦ ?_⟩
  have h := congrFun (congrFun hUE i) j
  rw [← h, Matrix.mul_apply]
  let j' : Fin N := ⟨j.val, lt_of_lt_of_le j.isLt hKN⟩
  rw [Finset.sum_eq_single j']
  · simp [E, j']
  · intro x _ hx
    have hne : x.val ≠ j.val := fun e ↦ hx (Fin.ext e)
    simp [E, hne]
  · intro hm; exact absurd (Finset.mem_univ j') hm

/-- State after applying the first `k` site unitaries `U_0, ..., U_{k-1}` sequentially on
`(site_i, anc)` starting from `|0, ..., 0⟩ ⊗ |0⟩_anc` (`main.tex:102-158`,
`fig:linear_mps_prep`). -/
def seqPrepState {𝕜 : Type*} [Semiring 𝕜] {n D χ : ℕ} (hD : 0 < D) (hχ : 0 < χ)
    (U : (i : Fin n) → Matrix (Fin D × Fin χ) (Fin D × Fin χ) 𝕜) :
    (k : ℕ) → (k ≤ n) → (Fin n → Fin D) × Fin χ → 𝕜
  | 0, _, p => if p.1 = (fun _ ↦ ⟨0, hD⟩) ∧ p.2 = ⟨0, hχ⟩ then 1 else 0
  | k + 1, hk, p =>
      let i : Fin n := ⟨k, hk⟩
      ∑ d0 : Fin D, ∑ u : Fin χ,
        U i (p.1 i, p.2) (d0, u) *
          seqPrepState hD hχ U k (Nat.le_of_succ_le hk) (Function.update p.1 i d0, u)

/-- **Correctness of sequential MPS preparation (`main.tex:102-158`, `fig:linear_mps_prep`)**:
if each unitary `U i` acts on incoming `|0⟩_site |u⟩_anc` (`u < B_{i-1}`) as the site isometry
`siteIsometry M i`, then applying `U_0, ..., U_{n-1}` sequentially to `|0⋯0⟩ ⊗ |0⟩_anc` prepares
the exact MPS `|Φ⟩ ⊗ |0⟩_anc`, automatically returning the ancilla register to `|0⟩`. -/
theorem sequential_mps_preparation_correct {𝕜 : Type*} [CommSemiring 𝕜] {n D χ : ℕ}
    (hD : 0 < D) (hχ : 0 < χ) (M : MPS 𝕜 n D)
    (hB : ∀ k : Fin (n + 1), M.bondDim k ≤ χ)
    (U : (i : Fin n) → Matrix (Fin D × Fin χ) (Fin D × Fin χ) 𝕜)
    (hU : ∀ (i : Fin n) (d : Fin D) (v : Fin χ) (u : Fin χ)
        (hu : u.val < M.bondDim i.castSucc),
        U i (d, v) (⟨0, hD⟩, u) =
          if hv : v.val < M.bondDim i.succ then M.tensor i d ⟨u.val, hu⟩ ⟨v.val, hv⟩ else 0) :
    ∀ (d : Fin n → Fin D) (v : Fin χ),
      seqPrepState hD hχ U n le_rfl (d, v) =
        if v = ⟨0, hχ⟩ then mpsAmplitude M d else 0 := by
  have hinv : ∀ (k : ℕ) (hk : k ≤ n) (d : Fin n → Fin D) (v : Fin χ),
      seqPrepState hD hχ U k hk (d, v) =
        if ∀ j : Fin n, k ≤ j.val → d j = ⟨0, hD⟩ then
          if hv : v.val < M.bondDim ⟨k, Nat.lt_succ_of_le hk⟩ then
            mpsPrefixProd M k hk d ⟨0, by rw [M.left_boundary]; omega⟩ ⟨v.val, hv⟩
          else 0
        else 0 := by
    intro k
    induction k with
    | zero =>
      intro hk d v
      simp only [seqPrepState, Nat.zero_le, forall_true_left]
      by_cases hd : d = fun _ ↦ ⟨0, hD⟩
      · subst hd
        simp only [implies_true, ↓reduceIte, true_and]
        by_cases hv : v = ⟨0, hχ⟩
        · subst hv
          have hvlt : (0 : ℕ) < M.bondDim 0 := by rw [M.left_boundary]; omega
          simp [hvlt, mpsPrefixProd_zero]
        · have hvnot : ¬v.val < M.bondDim 0 := by
            rw [M.left_boundary]
            intro hlt
            exact hv (Fin.ext (by dsimp only; omega))
          simp [hv, hvnot]
      · have hnot : ¬∀ j : Fin n, d j = ⟨0, hD⟩ := fun h ↦ hd (funext h)
        simp [hd, hnot]
    | succ k ih =>
      intro hk d v
      let i : Fin n := ⟨k, hk⟩
      simp only [seqPrepState]
      rw [Finset.sum_eq_single (⟨0, hD⟩ : Fin D)]
      · simp_rw [ih (Nat.le_of_succ_le hk)]
        by_cases htail : ∀ j : Fin n, k + 1 ≤ j.val → d j = ⟨0, hD⟩
        · have hupd : ∀ j : Fin n, k ≤ j.val → Function.update d ⟨k, hk⟩ ⟨0, hD⟩ j = ⟨0, hD⟩ := by
            intro j hj
            by_cases hji : j = i
            · subst hji; simp [i]
            · rw [Function.update_of_ne hji]
              exact htail j (by have : j.val ≠ k := fun e ↦ hji (Fin.ext e); omega)
          simp only [iff_true_intro htail, iff_true_intro hupd, ↓reduceIte]
          by_cases hv : v.val < M.bondDim ⟨k + 1, Nat.lt_succ_of_le hk⟩
          · simp only [hv, ↓reduceDIte]
            rw [mpsPrefixProd_succ_apply]
            have hprefix_upd :
                ∀ c : Fin (M.bondDim i.castSucc),
                  mpsPrefixProd M k (Nat.le_of_succ_le hk) (Function.update d i ⟨0, hD⟩)
                    ⟨0, by rw [M.left_boundary]; omega⟩ c =
                  mpsPrefixProd M k (Nat.le_of_succ_le hk) d
                    ⟨0, by rw [M.left_boundary]; omega⟩ c := by
              have hdep : ∀ (r : ℕ) (hr : r ≤ k) (d₁ d₂ : Fin n → Fin D),
                  (∀ j : Fin n, j.val < r → d₁ j = d₂ j) →
                  mpsPrefixProd M r (le_trans hr (Nat.le_of_succ_le hk)) d₁ =
                    mpsPrefixProd M r (le_trans hr (Nat.le_of_succ_le hk)) d₂ := by
                intro r
                induction r with
                | zero => intro _ _ _ _; simp [mpsPrefixProd_zero]
                | succ r ihr =>
                  intro hr d₁ d₂ hd12
                  have h1 := ihr (Nat.le_of_succ_le hr) d₁ d₂ (fun j hj ↦ hd12 j (by omega))
                  have h2 : d₁ ⟨r, by omega⟩ = d₂ ⟨r, by omega⟩ := hd12 ⟨r, by omega⟩ (by simp)
                  ext a b
                  rw [mpsPrefixProd_succ_apply, mpsPrefixProd_succ_apply]
                  refine Finset.sum_congr rfl fun c _ ↦ ?_
                  rw [h1, h2]
              intro c
              have heq := hdep k le_rfl (Function.update d i ⟨0, hD⟩) d fun j hj ↦ by
                have hji : j ≠ i := fun h ↦ by
                  have := congrArg Fin.val h; dsimp only [i] at this; omega
                exact Function.update_of_ne hji _ _
              exact congrFun (congrFun heq _) c
            have hBki : M.bondDim i.castSucc ≤ χ := hB i.castSucc
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun u : Fin χ ↦ u.val < M.bondDim i.castSucc)]
            have hrest : (∑ u ∈ Finset.univ.filter (fun u : Fin χ ↦ ¬u.val < M.bondDim i.castSucc),
                U i (d i, v) (⟨0, hD⟩, u) *
                  if hu : u.val < M.bondDim ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ then
                    mpsPrefixProd M k (Nat.le_of_succ_le hk) (Function.update d i ⟨0, hD⟩)
                      ⟨0, by rw [M.left_boundary]; omega⟩ ⟨u.val, hu⟩
                  else 0) = 0 := by
              refine Finset.sum_eq_zero fun u hu ↦ ?_
              have hnot : ¬u.val < M.bondDim ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ :=
                (Finset.mem_filter.mp hu).2
              simp [hnot]
            rw [hrest, add_zero]
            refine Finset.sum_bij'
              (fun u hu ↦ ⟨u.val, (Finset.mem_filter.mp hu).2⟩)
              (fun c _ ↦ ⟨c.val, lt_of_lt_of_le c.isLt hBki⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun c _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.isLt⟩)
              (fun _ _ ↦ Fin.ext rfl)
              (fun _ _ ↦ Fin.ext rfl)
              (fun u hu ↦ ?_)
            have hlt : u.val < M.bondDim i.castSucc := (Finset.mem_filter.mp hu).2
            rw [hU i (d i) v u hlt]
            have hv' : v.val < M.bondDim i.succ := hv
            have hlt' : u.val < M.bondDim ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ := hlt
            simp only [hv', hlt', ↓reduceDIte]
            dsimp only [i]
            rw [show mpsPrefixProd M k (Nat.le_of_succ_le hk) (Function.update d ⟨k, hk⟩ ⟨0, hD⟩)
                ⟨0, by rw [M.left_boundary]; omega⟩ ⟨u.val, hlt'⟩ =
              mpsPrefixProd M k (Nat.le_of_succ_le hk) d
                ⟨0, by rw [M.left_boundary]; omega⟩ ⟨u.val, hlt'⟩ from hprefix_upd ⟨u.val, hlt⟩]
            rw [mul_comm]
          · simp only [hv, ↓reduceDIte]
            refine Finset.sum_eq_zero fun u _ ↦ ?_
            by_cases hu : u.val < M.bondDim i.castSucc
            · rw [hU i (d i) v u hu]
              have hv' : ¬v.val < M.bondDim i.succ := hv
              simp [hv']
            · have hu' : ¬u.val < M.bondDim ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ := hu
              simp [hu']
        · simp only [htail, ↓reduceIte]
          have hnot_upd : ¬∀ j : Fin n, k ≤ j.val → Function.update d i ⟨0, hD⟩ j = ⟨0, hD⟩ := by
            intro hall
            apply htail
            intro j hj
            have hji : j ≠ i := fun h ↦ by
              have := congrArg Fin.val h; dsimp only [i] at this; omega
            have h := hall j (by omega)
            rwa [Function.update_of_ne hji] at h
          simp [i, hnot_upd]
      · intro d0 _ hd0
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        rw [ih (Nat.le_of_succ_le hk)]
        have hnot : ¬∀ j : Fin n, k ≤ j.val → Function.update d i d0 j = ⟨0, hD⟩ := by
          intro hall
          have h := hall i (by simp [i])
          simp only [Function.update_self] at h
          exact hd0 h
        simp [i, hnot]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  intro d v
  rw [hinv n le_rfl d v]
  have hall : ∀ j : Fin n, n ≤ j.val → d j = ⟨0, hD⟩ := fun j hj ↦ absurd j.isLt (by omega)
  simp only [iff_true_intro hall, ↓reduceIte]
  have hlast : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
  by_cases hv : v = ⟨0, hχ⟩
  · subst hv
    have hvlt : (0 : ℕ) < M.bondDim ⟨n, Nat.lt_succ_self n⟩ := by
      rw [hlast, M.right_boundary]; omega
    simp only [↓reduceIte, hvlt, ↓reduceDIte]
    rw [mpsAmplitude_eq]
  · have hvnot : ¬v.val < M.bondDim ⟨n, Nat.lt_succ_self n⟩ := by
      rw [hlast, M.right_boundary]
      intro hlt; exact hv (Fin.ext (by dsimp only; omega))
    simp [hv, hvnot]

/-! ### Section 3: Charge Conservation, Block-Sparsity, and Sector Bounds (`main.tex:398-436`) -/

/-- **Equation (5) forward direction (`\label{eq:charge_cons}`, `main.tex:412-420`)**:
if left bond states `leftState u` carry well-defined charges `qIn u` and the site tensor `T` obeys
charge conservation `qIn u + qSite d = qOut v`, then the next bond states
`rightState v (c, d) = ∑_u leftState u c * T d u v` are eigenstates of total charge
`qConf c + qSite d` with eigenvalue `qOut v`. -/
theorem charge_conserving_implies_eigenstate {Q 𝕜 Conf : Type*} [AddCommGroup Q] [Semiring 𝕜]
    {bIn bOut D : ℕ} (qConf : Conf → Q) (qIn : Fin bIn → Q) (qSite : Fin D → Q)
    (qOut : Fin bOut → Q) (leftState : Fin bIn → Conf → 𝕜)
    (hleft : ∀ (u : Fin bIn) (c : Conf), qConf c ≠ qIn u → leftState u c = 0)
    (T : Fin D → Matrix (Fin bIn) (Fin bOut) 𝕜)
    (hT : ChargeConservingSite qIn qSite qOut T) :
    ∀ (v : Fin bOut) (c : Conf) (d : Fin D),
      qConf c + qSite d ≠ qOut v → (∑ u : Fin bIn, leftState u c * T d u v) = 0 := by
  intro v c d hne
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  by_cases hcu : qConf c = qIn u
  · rw [(chargeConservingSite_iff ..).mp hT d u v (hcu ▸ hne), mul_zero]
  · rw [hleft u c hcu, zero_mul]

/-- **Equation (5) full equivalence (`\label{eq:charge_cons}`, `main.tex:412-420`)**:
assuming the left bond states `leftState u` are linearly independent eigenstates of `Q^{<i}` with
charges `qIn u`, the right bond states `∑_u leftState u c * T d u v` are eigenstates of `Q^{<i+1}`
with charges `qOut v` **if and only if** `(M_i^d)_{u, v} = 0` whenever
`qIn u + qSite d ≠ qOut v`. -/
theorem charge_conserving_iff_eigenstate {Q 𝕜 Conf : Type*} [AddCommGroup Q] [CommRing 𝕜]
    {bIn bOut D : ℕ} (qConf : Conf → Q) (qIn : Fin bIn → Q) (qSite : Fin D → Q)
    (qOut : Fin bOut → Q) (leftState : Fin bIn → Conf → 𝕜)
    (hleft : ∀ (u : Fin bIn) (c : Conf), qConf c ≠ qIn u → leftState u c = 0)
    (hli : LinearIndependent 𝕜 leftState)
    (T : Fin D → Matrix (Fin bIn) (Fin bOut) 𝕜) :
    (∀ (v : Fin bOut) (c : Conf) (d : Fin D),
      qConf c + qSite d ≠ qOut v → (∑ u : Fin bIn, leftState u c * T d u v) = 0) ↔
    ChargeConservingSite qIn qSite qOut T := by
  classical
  constructor
  · intro heig
    rw [chargeConservingSite_iff]
    intro d u v huv
    let coeff : Fin bIn → 𝕜 := fun u' ↦ if qIn u' + qSite d ≠ qOut v then T d u' v else 0
    have hlin : ∑ u' : Fin bIn, coeff u' • leftState u' = 0 := by
      funext c
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      by_cases hc : qConf c + qSite d = qOut v
      · refine Finset.sum_eq_zero fun u' _ ↦ ?_
        by_cases hq : qIn u' + qSite d ≠ qOut v
        · have hcu : qConf c ≠ qIn u' := fun h ↦ hq (h ▸ hc)
          rw [hleft u' c hcu, mul_zero]
        · simp [coeff, hq]
      · have htot := heig v c d hc
        rw [← htot]
        refine Finset.sum_congr rfl fun u' _ ↦ ?_
        by_cases hq : qIn u' + qSite d ≠ qOut v
        · simp [coeff, hq, mul_comm]
        · push Not at hq
          have hcu : qConf c ≠ qIn u' := fun h ↦ hc (h.symm ▸ hq)
          simp [coeff, hq, hleft u' c hcu]
    have hcoeff0 := Fintype.linearIndependent_iff.mp hli coeff hlin u
    simpa [coeff, huv] using hcoeff0
  · exact charge_conserving_implies_eigenstate qConf qIn qSite qOut leftState hleft T

/-- **Site-1 specialization (`main.tex:421`)**: at the first site (`bIn = 1`, `qIn 0 = 0`), the
states `|v⟩ = ∑_d (M_1^d)_{0, v} |d⟩` are eigenstates of `Q_1` with charge `qOut v` iff
`(M_1^d)_{0, v} = 0` whenever `qSite d ≠ qOut v` (unconditionally, with no extra hypotheses). -/
theorem charge_conserving_site_one_iff {Q 𝕜 : Type*} [AddCommGroup Q] [Zero 𝕜] {bOut D : ℕ}
    (qSite : Fin D → Q) (qOut : Fin bOut → Q) (T : Fin D → Matrix (Fin 1) (Fin bOut) 𝕜) :
    (∀ (v : Fin bOut) (d : Fin D), qSite d ≠ qOut v → T d 0 v = 0) ↔
      ChargeConservingSite (fun _ : Fin 1 ↦ (0 : Q)) qSite qOut T := by
  rw [chargeConservingSite_iff]
  constructor
  · intro h d u v huv
    rw [Fin.eq_zero u]
    exact h v d (by simpa using huv)
  · intro h v d hne
    exact h d 0 v (by simpa using hne)

/-- **Global symmetry eigenstate (`main.tex:422-425`)**: if every site of an MPS satisfies the
local charge conservation rule with `qBond 0 0 = 0` and final total charge `Q_tot`, then every
configuration `d : Fin n → Fin D` with `∑_i qSite (d i) ≠ Q_tot` has zero MPS amplitude. -/
theorem mps_charge_conserving_global_eigenstate {Q 𝕜 : Type*} [AddCommGroup Q] [Semiring 𝕜]
    {n D : ℕ} (M : MPS 𝕜 n D) (qSite : Fin D → Q)
    (qBond : (k : Fin (n + 1)) → Fin (M.bondDim k) → Q)
    (h0 : qBond 0 ⟨0, by rw [M.left_boundary]; omega⟩ = 0)
    (hcons : ∀ i : Fin n,
      ChargeConservingSite (qBond i.castSucc) qSite (qBond i.succ) (M.tensor i)) :
    ∀ d : Fin n → Fin D,
      (∑ i : Fin n, qSite (d i)) ≠
        qBond (Fin.last n) ⟨0, by rw [M.right_boundary]; omega⟩ →
      mpsAmplitude M d = 0 := by
  have hpref : ∀ (k : ℕ) (hk : k ≤ n) (d : Fin n → Fin D)
      (v : Fin (M.bondDim ⟨k, Nat.lt_succ_of_le hk⟩)),
      (∑ i : Fin n with i.val < k, qSite (d i)) ≠ qBond ⟨k, Nat.lt_succ_of_le hk⟩ v →
      mpsPrefixProd M k hk d ⟨0, by rw [M.left_boundary]; omega⟩ v = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk d v hne
      have hzero : (∑ i : Fin n with i.val < 0, qSite (d i)) = 0 := by simp
      have hdim0 : M.bondDim ⟨0, Nat.lt_succ_of_le hk⟩ = 1 := M.left_boundary
      have hv0 : v = ⟨0, by omega⟩ := by
        have hlt : v.val < 1 := lt_of_lt_of_eq v.isLt hdim0
        apply Fin.ext; dsimp only; omega
      subst hv0
      exact absurd (hzero.trans h0.symm) hne
    | succ k ih =>
      intro hk d v hne
      rw [mpsPrefixProd_succ_apply]
      have hsum_split : (∑ i : Fin n with i.val < k + 1, qSite (d i)) =
          (∑ i : Fin n with i.val < k, qSite (d i)) + qSite (d ⟨k, hk⟩) := by
        have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.val < k + 1) =
            insert (⟨k, hk⟩ : Fin n) (Finset.univ.filter (fun i : Fin n ↦ i.val < k)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_insert (by simp), add_comm]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hc : (∑ i : Fin n with i.val < k, qSite (d i)) = qBond (⟨k, hk⟩ : Fin n).castSucc c
      · have hne' : qBond (⟨k, hk⟩ : Fin n).castSucc c + qSite (d ⟨k, hk⟩) ≠
            qBond (⟨k, hk⟩ : Fin n).succ v := by
          rw [← hc, ← hsum_split]; exact hne
        rw [(chargeConservingSite_iff ..).mp (hcons ⟨k, hk⟩) (d ⟨k, hk⟩) c v hne', mul_zero]
      · rw [ih (Nat.le_of_succ_le hk) d c hc, zero_mul]
  intro d hne
  rw [mpsAmplitude_eq]
  apply hpref n le_rfl d
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.val < n) = Finset.univ := by ext i; simp
  have hnfin : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
  rw [hfilt]
  exact hne

/-- **Block-sparsity of the site isometry (`main.tex:428-434`)**: charge conservation at site `i`
implies `siteIsometry M i` is block-sparse with row charges `qRow (d, v) = qOut v - qSite d` and
column charges `qCol u = qIn u`. -/
theorem siteIsometry_isBlockSparse_of_chargeConserving {Q 𝕜 : Type*} [AddCommGroup Q] [Zero 𝕜]
    {n D : ℕ} (M : MPS 𝕜 n D) (i : Fin n)
    (qIn : Fin (M.bondDim i.castSucc) → Q) (qSite : Fin D → Q)
    (qOut : Fin (M.bondDim i.succ) → Q)
    (hcons : ChargeConservingSite qIn qSite qOut (M.tensor i)) :
    IsBlockSparse (fun p : Fin D × Fin (M.bondDim i.succ) ↦ qOut p.2 - qSite p.1) qIn
      (siteIsometry M i) := by
  rw [isBlockSparse_iff]
  rintro ⟨d, v⟩ u hne
  rw [siteIsometry_apply]
  apply (chargeConservingSite_iff ..).mp hcons d u v
  intro heq
  exact hne (eq_sub_of_add_eq heq).symm

/-- **Per-sector height ≥ width (`main.tex:436`)**: in every charge sector `q : Q` of a
block-sparse isometry (`HasOrthonormalCols`), the number of rows `m_q` with charge `q` is at least
the number of columns `k_q` with charge `q`. -/
theorem blockSparse_sector_height_ge_width {Row Col Q 𝕜 : Type*}
    [Fintype Row] [Fintype Col] [DecidableEq Col] [DecidableEq Q] [RCLike 𝕜]
    (qRow : Row → Q) (qCol : Col → Q) {A : Matrix Row Col 𝕜}
    (hA : HasOrthonormalCols A) (hsp : IsBlockSparse qRow qCol A) (q : Q) :
    Fintype.card {c : Col // qCol c = q} ≤ Fintype.card {r : Row // qRow r = q} := by
  let Aq : Matrix {r : Row // qRow r = q} {c : Col // qCol c = q} 𝕜 :=
    Matrix.of fun r c ↦ A r.1 c.1
  have hAq : HasOrthonormalCols Aq := by
    rw [hasOrthonormalCols_iff] at hA ⊢
    ext c₁ c₂
    have h := congrFun (congrFun hA c₁.1) c₂.1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Aq, Matrix.of_apply,
      Matrix.one_apply, Subtype.ext_iff] at h ⊢
    rw [← h]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Row ↦ qRow r = q)]
    have hrest : (∑ r ∈ Finset.univ.filter (fun r : Row ↦ ¬qRow r = q),
        star (A r c₁.1) * A r c₂.1) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hne : qRow r ≠ qCol c₁.1 := by rw [c₁.2]; exact (Finset.mem_filter.mp hr).2
      rw [(isBlockSparse_iff ..).mp hsp r c₁.1 hne, star_zero, zero_mul]
    rw [hrest, add_zero]
    refine Finset.sum_bij'
      (fun r hr ↦ ⟨r, (Finset.mem_filter.mp hr).2⟩)
      (fun r _ ↦ r.1)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩)
      (fun _ _ ↦ rfl)
      (fun _ _ ↦ Subtype.ext rfl)
      (fun _ _ ↦ rfl)
  exact card_le_of_hasOrthonormalCols hAq

/-! ### Section 3: Contiguous Block Indexing & Block-Diagonal Algebra -/

theorem blockOffset_add_lt {s : ℕ} (sizes : Fin s → ℕ) (j : Fin s) (t : Fin (sizes j)) :
    blockOffset sizes j + t.val < ∑ r : Fin s, sizes r := by
  rw [blockOffset_eq]
  have hle : (∑ r : Fin s with r.val < j.val, sizes r) + sizes j ≤ ∑ r : Fin s, sizes r := by
    have hmem : j ∉ Finset.univ.filter (fun r : Fin s ↦ r.val < j.val) := by simp
    have hsub : insert j (Finset.univ.filter (fun r : Fin s ↦ r.val < j.val)) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := sizes) hsub (fun _ _ _ ↦ Nat.zero_le _)
    rwa [Finset.sum_insert hmem, add_comm] at hsum
  omega

theorem blockOffset_add_le_of_lt {s : ℕ} (sizes : Fin s → ℕ) {j₁ j₂ : Fin s} (h : j₁.val < j₂.val) :
    blockOffset sizes j₁ + sizes j₁ ≤ blockOffset sizes j₂ := by
  rw [blockOffset_eq, blockOffset_eq]
  have hmem : j₁ ∉ Finset.univ.filter (fun r : Fin s ↦ r.val < j₁.val) := by simp
  have hsub : insert j₁ (Finset.univ.filter (fun r : Fin s ↦ r.val < j₁.val)) ⊆
      Finset.univ.filter (fun r : Fin s ↦ r.val < j₂.val) := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rcases hr with rfl | hlt
    · exact h
    · exact lt_trans hlt h
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := sizes) hsub (fun _ _ _ ↦ Nat.zero_le _)
  rwa [Finset.sum_insert hmem, add_comm] at hsum

/-- Canonical contiguous block-index equivalence `(Σ j : Fin s, Fin (sizes j)) ≃ Fin N` mapping
`⟨j, t⟩` to `blockOffset sizes j + t.val`. -/
noncomputable def contigEquiv {s N : ℕ} (sizes : Fin s → ℕ) (hsum : ∑ j : Fin s, sizes j = N) :
    (Σ j : Fin s, Fin (sizes j)) ≃ Fin N :=
  Equiv.ofBijective
    (fun p ↦ ⟨blockOffset sizes p.1 + p.2.val, hsum ▸ blockOffset_add_lt sizes p.1 p.2⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro ⟨j₁, t₁⟩ ⟨j₂, t₂⟩ heq
      have hval := congrArg Fin.val heq
      dsimp only at hval
      rcases lt_trichotomy j₁.val j₂.val with hlt | heqj | hgt
      · have hle := blockOffset_add_le_of_lt sizes hlt
        have := t₁.isLt; omega
      · have hj : j₁ = j₂ := Fin.ext heqj
        subst hj
        congr 1; exact Fin.ext (by omega)
      · have hle := blockOffset_add_le_of_lt sizes hgt
        have := t₂.isLt; omega,
      by simp [hsum]⟩)

theorem contigEquiv_val {s N : ℕ} (sizes : Fin s → ℕ) (hsum : ∑ j : Fin s, sizes j = N)
    (j : Fin s) (t : Fin (sizes j)) :
    (contigEquiv sizes hsum ⟨j, t⟩).val = blockOffset sizes j + t.val := by
  rfl

theorem contigEquiv_symm_val {s N : ℕ} (sizes : Fin s → ℕ) (hsum : ∑ j : Fin s, sizes j = N)
    (x : Fin N) :
    blockOffset sizes ((contigEquiv sizes hsum).symm x).1 +
      ((contigEquiv sizes hsum).symm x).2.val = x.val := by
  have h := congrArg Fin.val ((contigEquiv sizes hsum).apply_symm_apply x)
  rwa [contigEquiv_val] at h

theorem blockDiagFromSizes_one {s N : ℕ} {𝕜 : Type*} [Zero 𝕜] [One 𝕜]
    (sizes : Fin s → ℕ) (e : (Σ j : Fin s, Fin (sizes j)) ≃ Fin N) :
    blockDiagFromSizes sizes e (fun _ ↦ (1 : Matrix _ _ 𝕜)) = 1 := by
  rw [blockDiagFromSizes_eq]
  change (Matrix.blockDiagonal' (1 : ∀ j : Fin s, Matrix (Fin (sizes j)) (Fin (sizes j)) 𝕜)).reindex
    e e = 1
  rw [Matrix.blockDiagonal'_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

theorem blockDiagFromSizes_mul {s N : ℕ} {𝕜 : Type*} [Semiring 𝕜]
    (sizes : Fin s → ℕ) (e : (Σ j : Fin s, Fin (sizes j)) ≃ Fin N)
    (A B : (j : Fin s) → Matrix (Fin (sizes j)) (Fin (sizes j)) 𝕜) :
    blockDiagFromSizes sizes e A * blockDiagFromSizes sizes e B =
      blockDiagFromSizes sizes e (fun j ↦ A j * B j) := by
  ext x y
  simp only [blockDiagFromSizes_eq, Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [← Equiv.sum_comp e]
  simp_rw [Equiv.symm_apply_apply]
  rw [← Matrix.mul_apply, Matrix.blockDiagonal'_mul]

theorem blockDiagFromSizes_mem_unitaryGroup {s N : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (sizes : Fin s → ℕ) (e : (Σ j : Fin s, Fin (sizes j)) ≃ Fin N)
    {V : (j : Fin s) → Matrix (Fin (sizes j)) (Fin (sizes j)) 𝕜}
    (hV : ∀ j : Fin s, V j ∈ Matrix.unitaryGroup (Fin (sizes j)) 𝕜) :
    blockDiagFromSizes sizes e V ∈ Matrix.unitaryGroup (Fin N) 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose]
  have hconj : (blockDiagFromSizes sizes e V)ᴴ = blockDiagFromSizes sizes e (fun j ↦ (V j)ᴴ) := by
    rw [blockDiagFromSizes_eq, blockDiagFromSizes_eq, Matrix.conjTranspose_reindex,
      Matrix.blockDiagonal'_conjTranspose]
  rw [hconj, blockDiagFromSizes_mul]
  have h1 : (fun j : Fin s ↦ (V j)ᴴ * V j) = fun _ ↦ 1 := by
    funext j; exact (hasOrthonormalCols_iff _).mp (hasOrthonormalCols_of_mem_unitaryGroup (hV j))
  rw [h1, blockDiagFromSizes_one]

/-- Helper: `(σ.permMatrix 𝕜 * M * (τ.permMatrix 𝕜)ᴴ) i j = M (σ i) (τ j)`. -/
theorem permMatrix_mul_mul_conjTranspose_apply {α 𝕜 : Type*} [Fintype α] [DecidableEq α]
    [CommRing 𝕜] [StarRing 𝕜] (σ τ : Equiv.Perm α) (M : Matrix α α 𝕜) (i j : α) :
    (σ.permMatrix 𝕜 * M * (τ.permMatrix 𝕜)ᴴ) i j = M (σ i) (τ j) := by
  rw [Matrix.conjTranspose_permMatrix, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Equiv.Perm.permMatrix, Equiv.toPEquiv_apply,
    PEquiv.toMatrix_apply, Option.mem_def, Option.some.injEq]
  rw [Finset.sum_eq_single (σ i)]
  · simp only [↓reduceIte, one_mul]
    rw [Finset.sum_eq_single (τ j)]
    · simp
    · intro b _ hb
      have hne : τ.symm b ≠ j := fun h ↦ hb (by simpa using congrArg τ h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper: `σ.permMatrix 𝕜 * τ.permMatrix 𝕜 = (τ * σ).permMatrix 𝕜`. -/
theorem permMatrix_mul_permMatrix {α 𝕜 : Type*} [Fintype α] [DecidableEq α] [Semiring 𝕜]
    (σ τ : Equiv.Perm α) :
    σ.permMatrix 𝕜 * τ.permMatrix 𝕜 = (τ * σ).permMatrix 𝕜 := by
  ext i j
  simp only [Matrix.mul_apply, Equiv.Perm.permMatrix, Equiv.toPEquiv_apply,
    PEquiv.toMatrix_apply, Option.mem_def, Option.some.injEq, Equiv.Perm.coe_mul,
    Function.comp_apply]
  rw [Finset.sum_eq_single (σ i)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Section 3: Main Block-Diagonal Factorization `[U' *] = W V Qᴴ` (`main.tex:435-443`) -/

/-- **Main Structural Theorem of Section 3 (`main.tex:435-443`,
`fig:transform_to_block_diagonal`)**:
for any block-sparse `N × K` isometry `U'` over `[RCLike 𝕜]` with row charges `qRow : Fin N → Q`
and column charges `qCol : Fin K → Q`, there exist:
- charge sectors `0, ..., s - 1` with **non-increasing** block sizes `sizes : Fin s → ℕ`
  (`Antitone sizes`, `∑ j, sizes j = N`),
- unitary (orthogonal when `𝕜 = ℝ`) blocks `Vblocks j ∈ U(sizes j)`, forming the contiguous
  block-diagonal unitary `V = blockDiagFromSizes sizes (contigEquiv sizes hsum) Vblocks`,
- row-grouping, column-grouping, and block-reordering permutations `P_r, P_c, P_o : Equiv.Perm
  (Fin N)` with `W = P_r.permMatrix 𝕜 * P_o.permMatrix 𝕜` and
  `Q_mat = P_c.permMatrix 𝕜 * P_o.permMatrix 𝕜`,
such that `U_full = W * V * Q_matᴴ` is unitary (or orthogonal) and its first `K` columns agree
identically with `U'`. -/
theorem blockSparse_isometry_blockDiag_factorization {N K : ℕ} {Q 𝕜 : Type*}
    [RCLike 𝕜] (qRow : Fin N → Q) (qCol : Fin K → Q)
    {U' : Matrix (Fin N) (Fin K) 𝕜}
    (hU' : HasOrthonormalCols U') (hsp : IsBlockSparse qRow qCol U') :
    ∃ (hKN : K ≤ N) (s : ℕ) (sizes : Fin s → ℕ) (hsum : ∑ j : Fin s, sizes j = N)
      (Vblocks : (j : Fin s) → Matrix (Fin (sizes j)) (Fin (sizes j)) 𝕜)
      (P_r P_c P_o : Equiv.Perm (Fin N)),
      Antitone sizes ∧
      (∀ j : Fin s, Vblocks j ∈ Matrix.unitaryGroup (Fin (sizes j)) 𝕜) ∧
      let V := blockDiagFromSizes sizes (contigEquiv sizes hsum) Vblocks
      let W := P_r.permMatrix 𝕜 * P_o.permMatrix 𝕜
      let Q_mat := P_c.permMatrix 𝕜 * P_o.permMatrix 𝕜
      V ∈ Matrix.unitaryGroup (Fin N) 𝕜 ∧
      W * V * Q_matᴴ ∈ Matrix.unitaryGroup (Fin N) 𝕜 ∧
      ∀ (i : Fin N) (j : Fin K),
        (W * V * Q_matᴴ) i ⟨j.val, lt_of_lt_of_le j.isLt hKN⟩ = U' i j := by
  classical
  have hKN : K ≤ N := by simpa using card_le_of_hasOrthonormalCols hU'
  let rowSet : Finset Q := Finset.univ.image qRow
  let sectors₀ : List Q := rowSet.toList
  have hnodup₀ : sectors₀.Nodup := Finset.nodup_toList rowSet
  let mQ : Q → ℕ := fun q ↦ (Finset.univ.filter (fun r : Fin N ↦ qRow r = q)).card
  let leSize : Q → Q → Bool := fun q₁ q₂ ↦ decide (mQ q₂ ≤ mQ q₁)
  let sectors : List Q := sectors₀.mergeSort leSize
  have hperm : sectors.Perm sectors₀ := List.mergeSort_perm sectors₀ leSize
  have hnodup : sectors.Nodup := hperm.nodup_iff.mpr hnodup₀
  have hlen : sectors.length = sectors₀.length := hperm.length_eq
  let s : ℕ := sectors.length
  let sec : Fin s → Q := fun j ↦ sectors[j.val]'(j.isLt)
  let sec₀ : Fin s → Q := fun j ↦ sectors₀[j.val]'(by omega)
  let sizes : Fin s → ℕ := fun j ↦ mQ (sec j)
  let sizes₀ : Fin s → ℕ := fun j ↦ mQ (sec₀ j)
  have hsec_inj : Function.Injective sec := fun _ _ heq ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp heq)
  have hsec₀_inj : Function.Injective sec₀ := fun _ _ heq ↦
    Fin.ext ((List.Nodup.getElem_inj_iff hnodup₀).mp heq)
  have hsec_mem : ∀ q : Q, q ∈ rowSet → ∃ j : Fin s, sec j = q := by
    intro q hq
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (hperm.mem_iff.mpr (Finset.mem_toList.mpr hq))
    exact ⟨⟨idx, hidx⟩, rfl⟩
  have hsec₀_mem : ∀ q : Q, q ∈ rowSet → ∃ j : Fin s, sec₀ j = q := by
    intro q hq
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hq)
    exact ⟨⟨idx, by dsimp only [s]; rw [hlen]; exact hidx⟩, rfl⟩
  have hanti : Antitone sizes := by
    have hpair : sectors.Pairwise (fun q₁ q₂ ↦ leSize q₁ q₂ = true) :=
      List.pairwise_mergeSort (le := leSize)
        (by intro a b c hab hbc; simp only [leSize, decide_eq_true_eq] at hab hbc ⊢; omega)
        (by intro a b; simp only [leSize]; by_cases h : mQ b ≤ mQ a <;> simp [h]; omega) sectors₀
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have h := (List.pairwise_iff_getElem.mp hpair) a.val b.val a.isLt b.isLt hlt
      simpa only [leSize, decide_eq_true_eq, sizes, sec] using h
  have hsum_card : ∀ (f : Fin s → Q), Function.Injective f →
      (∀ r : Fin N, ∃ j : Fin s, f j = qRow r) → ∑ j : Fin s, mQ (f j) = N := by
    intro f hfinj hsurj
    have hpart : (Finset.univ : Finset (Fin N)) =
        Finset.univ.biUnion
          (fun j : Fin s ↦ Finset.univ.filter (fun r : Fin N ↦ qRow r = f j)) := by
      ext r
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      obtain ⟨j, hj⟩ := hsurj r
      exact ⟨j, hj.symm⟩
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin s))
        (fun j ↦ Finset.univ.filter (fun r : Fin N ↦ qRow r = f j)) := by
      intro j₁ _ j₂ _ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro r hr₁ hr₂
      exact hne (hfinj ((Finset.mem_filter.mp hr₁).2.symm.trans (Finset.mem_filter.mp hr₂).2))
    have hcard := congrArg Finset.card hpart
    rw [Finset.card_fin, Finset.card_biUnion hdisj] at hcard
    exact hcard.symm
  have hsum : ∑ j : Fin s, sizes j = N :=
    hsum_card sec hsec_inj
      (fun r ↦ hsec_mem (qRow r) (Finset.mem_image_of_mem qRow (Finset.mem_univ r)))
  have hsum₀ : ∑ j : Fin s, sizes₀ j = N :=
    hsum_card sec₀ hsec₀_inj
      (fun r ↦ hsec₀_mem (qRow r) (Finset.mem_image_of_mem qRow (Finset.mem_univ r)))
  let πFun : Fin s → Fin s := fun a ↦
    (hsec_mem (sec₀ a) (Finset.mem_toList.mp (List.getElem_mem _))).choose
  have hπ_spec : ∀ a : Fin s, sec (πFun a) = sec₀ a := fun a ↦
    (hsec_mem (sec₀ a) (Finset.mem_toList.mp (List.getElem_mem _))).choose_spec
  let π : Equiv.Perm (Fin s) := Equiv.ofBijective πFun
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h ↦ by
      apply hsec₀_inj; rw [← hπ_spec a, ← hπ_spec b, h], rfl⟩)
  have hcol_in_row : ∀ j : Fin K, qCol j ∈ rowSet := by
    intro j
    have hle := blockSparse_sector_height_ge_width qRow qCol hU' hsp (qCol j)
    have hpos : 0 < Fintype.card {c : Fin K // qCol c = qCol j} :=
      Fintype.card_pos_iff.mpr ⟨⟨j, rfl⟩⟩
    obtain ⟨⟨r, hr⟩⟩ := Fintype.card_pos_iff.mp (lt_of_lt_of_le hpos hle)
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩
  let eRow₀ : (a : Fin s) → {r : Fin N // qRow r = sec₀ a} ≃ Fin (sizes₀ a) := fun a ↦
    Fintype.equivFinOfCardEq (by simp [sizes₀, mQ, Fintype.card_subtype])
  let k₀ : Fin s → ℕ := fun a ↦ (Finset.univ.filter (fun c : Fin K ↦ qCol c = sec₀ a)).card
  have hk₀_le : ∀ a : Fin s, k₀ a ≤ sizes₀ a := fun a ↦ by
    have h := blockSparse_sector_height_ge_width qRow qCol hU' hsp (sec₀ a)
    simpa [k₀, sizes₀, mQ, Fintype.card_subtype] using h
  let eCol₀ : (a : Fin s) → {c : Fin K // qCol c = sec₀ a} ≃ Fin (k₀ a) := fun a ↦
    Fintype.equivFinOfCardEq (by simp [k₀, Fintype.card_subtype])
  let e₀ := contigEquiv sizes₀ hsum₀
  let e := contigEquiv sizes hsum
  let rowSec₀ : Fin N → Fin s := fun r ↦
    (hsec₀_mem (qRow r) (Finset.mem_image_of_mem qRow (Finset.mem_univ r))).choose
  have hrowSec₀ : ∀ r : Fin N, sec₀ (rowSec₀ r) = qRow r := fun r ↦
    (hsec₀_mem (qRow r) (Finset.mem_image_of_mem qRow (Finset.mem_univ r))).choose_spec
  let PrFun : Fin N → Fin N := fun r ↦ e₀ ⟨rowSec₀ r, eRow₀ (rowSec₀ r) ⟨r, (hrowSec₀ r).symm⟩⟩
  let PrInv : Fin N → Fin N := fun x ↦ ((eRow₀ (e₀.symm x).1).symm (e₀.symm x).2).1
  have hPr_left : Function.LeftInverse PrInv PrFun := fun r ↦ by
    dsimp only [PrInv, PrFun]
    rw [show e₀.symm (e₀ ⟨rowSec₀ r, eRow₀ (rowSec₀ r) ⟨r, (hrowSec₀ r).symm⟩⟩) =
        ⟨rowSec₀ r, eRow₀ (rowSec₀ r) ⟨r, (hrowSec₀ r).symm⟩⟩ from e₀.symm_apply_apply _]
    simp
  let P_r : Equiv.Perm (Fin N) := Equiv.ofBijective PrFun
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hPr_left.injective, rfl⟩)
  have hsz_π : ∀ a : Fin s, sizes₀ a = sizes (π a) := fun a ↦ by
    simp only [sizes₀, sizes, π, Equiv.ofBijective_apply, hπ_spec]
  have hsz_π_symm : ∀ j : Fin s, sizes j = sizes₀ (π.symm j) := fun j ↦ by
    rw [hsz_π (π.symm j), Equiv.apply_symm_apply]
  have hk_le_sz : ∀ j : Fin s, k₀ (π.symm j) ≤ sizes j := fun j ↦ by
    rw [hsz_π_symm j]; exact hk₀_le (π.symm j)
  let sigmaReorder : (Σ a : Fin s, Fin (sizes₀ a)) ≃ (Σ j : Fin s, Fin (sizes j)) :=
    { toFun := fun p ↦ ⟨π p.1, Fin.cast (hsz_π p.1) p.2⟩
      invFun := fun p ↦ ⟨π.symm p.1, Fin.cast (hsz_π_symm p.1) p.2⟩
      left_inv := fun ⟨a, t⟩ ↦ by
        refine Sigma.ext (π.symm_apply_apply a) ?_
        exact (Fin.heq_ext_iff (by dsimp only; rw [π.symm_apply_apply])).mpr rfl
      right_inv := fun ⟨j, t⟩ ↦ by
        refine Sigma.ext (π.apply_symm_apply j) ?_
        exact (Fin.heq_ext_iff (by dsimp only; rw [π.apply_symm_apply])).mpr rfl }
  let P_o : Equiv.Perm (Fin N) := (e₀.symm.trans sigmaReorder).trans e
  let colSec₀ : Fin K → Fin s := fun c ↦ (hsec₀_mem (qCol c) (hcol_in_row c)).choose
  have hcolSec₀ : ∀ c : Fin K, sec₀ (colSec₀ c) = qCol c := fun c ↦
    (hsec₀_mem (qCol c) (hcol_in_row c)).choose_spec
  let colMap : Fin K → Fin N := fun c ↦
    e₀ ⟨colSec₀ c, ⟨(eCol₀ (colSec₀ c) ⟨c, (hcolSec₀ c).symm⟩).val,
      lt_of_lt_of_le (eCol₀ (colSec₀ c) ⟨c, (hcolSec₀ c).symm⟩).isLt (hk₀_le (colSec₀ c))⟩⟩
  have hcolMap_inj : Function.Injective colMap := by
    intro c₁ c₂ h
    have heq := e₀.injective h
    have h1 : ∀ (a₁ a₂ : Fin s) (t₁ : Fin (k₀ a₁)) (t₂ : Fin (k₀ a₂))
        (hc₁ : qCol c₁ = sec₀ a₁) (hc₂ : qCol c₂ = sec₀ a₂),
        (⟨a₁, ⟨t₁.val, lt_of_lt_of_le t₁.isLt (hk₀_le a₁)⟩⟩ : Σ a, Fin (sizes₀ a)) =
        ⟨a₂, ⟨t₂.val, lt_of_lt_of_le t₂.isLt (hk₀_le a₂)⟩⟩ →
        eCol₀ a₁ ⟨c₁, hc₁⟩ = t₁ → eCol₀ a₂ ⟨c₂, hc₂⟩ = t₂ → c₁ = c₂ := by
      intro a₁ a₂ t₁ t₂ hc₁ hc₂ hsig ht₁ ht₂
      have ha : a₁ = a₂ := congrArg Sigma.fst hsig
      subst ha
      have hval : t₁ = t₂ :=
        Fin.ext (congrArg (Fin.val : Fin (sizes₀ a₁) → ℕ) (eq_of_heq (Sigma.ext_iff.mp hsig).2))
      subst hval
      have hsub : (⟨c₁, hc₁⟩ : {c : Fin K // qCol c = sec₀ a₁}) = ⟨c₂, hc₂⟩ :=
        (eCol₀ a₁).injective (ht₁.trans ht₂.symm)
      exact congrArg Subtype.val hsub
    exact h1 (colSec₀ c₁) (colSec₀ c₂) _ _ (hcolSec₀ c₁).symm (hcolSec₀ c₂).symm heq rfl rfl
  let embK : Fin K ↪ Fin N := ⟨fun c ↦ ⟨c.val, lt_of_lt_of_le c.isLt hKN⟩,
    fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin N → ℕ) h)⟩
  let S_dom : Finset (Fin N) := Finset.univ.map embK
  let S_img : Finset (Fin N) := Finset.univ.map ⟨colMap, hcolMap_inj⟩
  have hcard_compl : Fintype.card {x : Fin N // x ∉ S_dom} =
      Fintype.card {y : Fin N // y ∉ S_img} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, S_dom, S_img, Finset.card_map,
      Finset.card_fin]
  let eCompl : {x : Fin N // x ∉ S_dom} ≃ {y : Fin N // y ∉ S_img} :=
    Fintype.equivOfCardEq hcard_compl
  let PcFun : Fin N → Fin N := fun x ↦
    if hx : x.val < K then colMap ⟨x.val, hx⟩
    else (eCompl ⟨x, by
      simp only [S_dom, Finset.mem_map, Finset.mem_univ, true_and, not_exists, embK]
      intro c hc; exact hx (by rw [← hc]; exact c.isLt)⟩).1
  let P_c : Equiv.Perm (Fin N) := Equiv.ofBijective PcFun
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x₁ x₂ h ↦ by
      by_cases h1 : x₁.val < K <;> by_cases h2 : x₂.val < K
      · simp only [PcFun, h1, h2, ↓reduceDIte] at h
        exact Fin.ext (congrArg (Fin.val : Fin K → ℕ) (hcolMap_inj h))
      · simp only [PcFun, h1, h2, ↓reduceDIte] at h
        have hmem : colMap ⟨x₁.val, h1⟩ ∈ S_img :=
          Finset.mem_map.mpr ⟨⟨x₁.val, h1⟩, Finset.mem_univ _, rfl⟩
        rw [h] at hmem; exact absurd hmem (eCompl _).2
      · simp only [PcFun, h1, h2, ↓reduceDIte] at h
        have hmem : colMap ⟨x₂.val, h2⟩ ∈ S_img :=
          Finset.mem_map.mpr ⟨⟨x₂.val, h2⟩, Finset.mem_univ _, rfl⟩
        rw [← h] at hmem; exact absurd hmem (eCompl _).2
      · simp only [PcFun, h1, h2, ↓reduceDIte] at h
        exact congrArg Subtype.val (eCompl.injective (Subtype.ext h)), rfl⟩)
  have hblock : ∀ j : Fin s,
      ∃ Vj ∈ Matrix.unitaryGroup (Fin (sizes j)) 𝕜,
        ∀ (r : Fin (sizes j)) (c : Fin (k₀ (π.symm j))),
          Vj r ⟨c.val, lt_of_lt_of_le c.isLt (hk_le_sz j)⟩ =
            U' ((eRow₀ (π.symm j)).symm (Fin.cast (hsz_π_symm j) r)).1
              ((eCol₀ (π.symm j)).symm c).1 := by
    intro j
    let a := π.symm j
    let Aj : Matrix (Fin (sizes j)) (Fin (k₀ a)) 𝕜 := Matrix.of fun r c ↦
      U' ((eRow₀ a).symm (Fin.cast (hsz_π_symm j) r)).1 ((eCol₀ a).symm c).1
    have hAj : HasOrthonormalCols Aj := by
      rw [hasOrthonormalCols_iff] at hU' ⊢
      ext c₁ c₂
      have hc1 := ((eCol₀ a).symm c₁).2
      have h := congrFun (congrFun hU' ((eCol₀ a).symm c₁).1) ((eCol₀ a).symm c₂).1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Aj, Matrix.of_apply,
        Matrix.one_apply] at h ⊢
      have hsub_eq : (((eCol₀ a).symm c₁).1 = ((eCol₀ a).symm c₂).1) ↔ c₁ = c₂ :=
        ⟨fun he ↦ (eCol₀ a).symm.injective (Subtype.ext he), fun he ↦ by subst he; rfl⟩
      simp only [hsub_eq] at h
      rw [← h]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin N ↦ qRow r = sec₀ a)]
      have hrest : (∑ r ∈ Finset.univ.filter (fun r : Fin N ↦ ¬qRow r = sec₀ a),
          star (U' r ((eCol₀ a).symm c₁).1) * U' r ((eCol₀ a).symm c₂).1) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hne : qRow r ≠ qCol ((eCol₀ a).symm c₁).1 := by
          rw [hc1]; exact (Finset.mem_filter.mp hr).2
        rw [(isBlockSparse_iff ..).mp hsp r _ hne, star_zero, zero_mul]
      rw [hrest, add_zero]
      refine Finset.sum_bij'
        (fun r hr ↦ Fin.cast (hsz_π_symm j).symm (eRow₀ a ⟨r, (Finset.mem_filter.mp hr).2⟩))
        (fun r _ ↦ ((eRow₀ a).symm (Fin.cast (hsz_π_symm j) r)).1)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((eRow₀ a).symm _).2⟩)
        (fun r hr ↦ by simp)
        (fun r _ ↦ by simp)
        (fun r hr ↦ by simp)
    obtain ⟨_, Vj, hVj, hVj_eq⟩ := exists_unitary_extension_fin hAj
    exact ⟨Vj, hVj, fun r c ↦ hVj_eq r c⟩
  let Vblocks : (j : Fin s) → Matrix (Fin (sizes j)) (Fin (sizes j)) 𝕜 :=
    fun j ↦ (hblock j).choose
  have hVblocks : ∀ j : Fin s, Vblocks j ∈ Matrix.unitaryGroup (Fin (sizes j)) 𝕜 :=
    fun j ↦ (hblock j).choose_spec.1
  have hVblocks_eq : ∀ (j : Fin s) (r : Fin (sizes j)) (c : Fin (k₀ (π.symm j))),
      Vblocks j r ⟨c.val, lt_of_lt_of_le c.isLt (hk_le_sz j)⟩ =
      U' ((eRow₀ (π.symm j)).symm (Fin.cast (hsz_π_symm j) r)).1
        ((eCol₀ (π.symm j)).symm c).1 :=
    fun j ↦ (hblock j).choose_spec.2
  have hV_unit : blockDiagFromSizes sizes e Vblocks ∈ Matrix.unitaryGroup (Fin N) 𝕜 :=
    blockDiagFromSizes_mem_unitaryGroup sizes e hVblocks
  have hW_unit : P_r.permMatrix 𝕜 * P_o.permMatrix 𝕜 ∈ Matrix.unitaryGroup (Fin N) 𝕜 := by
    rw [permMatrix_mul_permMatrix]; exact Matrix.permMatrix_mem_unitary (P_o * P_r)
  have hQ_unit : (P_c.permMatrix 𝕜 * P_o.permMatrix 𝕜)ᴴ ∈ Matrix.unitaryGroup (Fin N) 𝕜 := by
    rw [permMatrix_mul_permMatrix, Matrix.conjTranspose_permMatrix]
    exact Matrix.permMatrix_mem_unitary (P_o * P_c)⁻¹
  refine ⟨hKN, s, sizes, hsum, Vblocks, P_r, P_c, P_o, hanti, hVblocks, hV_unit,
    (Matrix.unitaryGroup (Fin N) 𝕜).mul_mem
      ((Matrix.unitaryGroup (Fin N) 𝕜).mul_mem hW_unit hV_unit) hQ_unit, ?_⟩
  intro i j
  rw [permMatrix_mul_permMatrix, permMatrix_mul_permMatrix,
    permMatrix_mul_mul_conjTranspose_apply, blockDiagFromSizes_eq, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  have hrow_idx : e.symm ((P_o * P_r) i) =
      ⟨π (rowSec₀ i), Fin.cast (hsz_π (rowSec₀ i)) (eRow₀ (rowSec₀ i) ⟨i, (hrowSec₀ i).symm⟩)⟩ := by
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, P_o, Equiv.trans_apply,
      Equiv.symm_apply_apply, P_r, Equiv.ofBijective_apply, PrFun, sigmaReorder, Equiv.coe_fn_mk]
  have hcol_idx : e.symm ((P_o * P_c) ⟨j.val, lt_of_lt_of_le j.isLt hKN⟩) =
      ⟨π (colSec₀ j), Fin.cast (hsz_π (colSec₀ j))
        ⟨(eCol₀ (colSec₀ j) ⟨j, (hcolSec₀ j).symm⟩).val,
          lt_of_lt_of_le (eCol₀ (colSec₀ j) ⟨j, (hcolSec₀ j).symm⟩).isLt
            (hk₀_le (colSec₀ j))⟩⟩ := by
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, P_o, Equiv.trans_apply,
      Equiv.symm_apply_apply, P_c, Equiv.ofBijective_apply, PcFun, j.isLt, ↓reduceDIte,
      Fin.eta, colMap, sigmaReorder, Equiv.coe_fn_mk]
  rw [hrow_idx, hcol_idx, Matrix.blockDiagonal'_apply]
  by_cases hsec : π (rowSec₀ i) = π (colSec₀ j)
  · have ha : rowSec₀ i = colSec₀ j := π.injective hsec
    simp only [hsec, ↓reduceDIte]
    -- Evaluate via clean generalization over `a₁ = rowSec₀ i` and `a₂ = colSec₀ j`.
    have heval : ∀ (a₁ a₂ : Fin s) (ha : a₁ = a₂)
        (hi' : qRow i = sec₀ a₁) (hj' : qCol j = sec₀ a₂),
        Vblocks (π a₁) (Fin.cast (hsz_π a₁) (eRow₀ a₁ ⟨i, hi'⟩))
          (cast (congrArg (fun x ↦ Fin (sizes x)) (congrArg π ha.symm))
            (Fin.cast (hsz_π a₂)
              ⟨(eCol₀ a₂ ⟨j, hj'⟩).val,
                lt_of_lt_of_le (eCol₀ a₂ ⟨j, hj'⟩).isLt (hk₀_le a₂)⟩)) =
        U' i j := by
      intro a₁ a₂ ha hi' hj'
      subst ha
      have hjb : π.symm (π a₁) = a₁ := π.symm_apply_apply a₁
      let r_loc : Fin (sizes (π a₁)) := Fin.cast (hsz_π a₁) (eRow₀ a₁ ⟨i, hi'⟩)
      let c_loc : Fin (k₀ (π.symm (π a₁))) := cast (by rw [hjb]) (eCol₀ a₁ ⟨j, hj'⟩)
      have hc_eq : (cast rfl (Fin.cast (hsz_π a₁)
          ⟨(eCol₀ a₁ ⟨j, hj'⟩).val, lt_of_lt_of_le (eCol₀ a₁ ⟨j, hj'⟩).isLt (hk₀_le a₁)⟩) :
          Fin (sizes (π a₁))) = ⟨c_loc.val, lt_of_lt_of_le c_loc.isLt (hk_le_sz (π a₁))⟩ := by
        apply Fin.ext
        simp only [cast_eq, Fin.val_cast, c_loc]
        revert hjb; generalize π.symm (π a₁) = a₂; intro hjb; subst hjb; rfl
      have hr_val :
          ((eRow₀ (π.symm (π a₁))).symm (Fin.cast (hsz_π_symm (π a₁)) r_loc)).1 = i := by
        have h : ∀ (a₂ : Fin s) (hjb : a₂ = a₁) (hsz : sizes (π a₁) = sizes₀ a₂),
            ((eRow₀ a₂).symm (Fin.cast hsz r_loc)).1 = i := by
          intro a₂ hjb hsz; subst hjb; simp [r_loc]
        exact h (π.symm (π a₁)) hjb (hsz_π_symm (π a₁))
      have hc_val : ((eCol₀ (π.symm (π a₁))).symm c_loc).1 = j := by
        have h : ∀ (a₂ : Fin s) (hjb : a₂ = a₁),
            ((eCol₀ a₂).symm (cast (by rw [hjb]) (eCol₀ a₁ ⟨j, hj'⟩))).1 = j := by
          intro a₂ hjb; subst hjb; simp
        exact h (π.symm (π a₁)) hjb
      rw [hc_eq, hVblocks_eq (π a₁) r_loc c_loc, hr_val, hc_val]
    exact heval (rowSec₀ i) (colSec₀ j) ha (hrowSec₀ i).symm (hcolSec₀ j).symm
  · simp only [hsec, ↓reduceDIte]
    have hqne : qRow i ≠ qCol j := by
      intro hq
      apply hsec
      congr 1
      apply hsec₀_inj
      rw [hrowSec₀, hcolSec₀, hq]
    exact ((isBlockSparse_iff ..).mp hsp i j hqne).symm

/-- Complex specialization of the Section 3 block-diagonal factorization (`main.tex:435-443`). -/
theorem blockSparse_isometry_blockDiag_factorization_complex {N K : ℕ} {Q : Type*}
    (qRow : Fin N → Q) (qCol : Fin K → Q) {U' : Matrix (Fin N) (Fin K) ℂ}
    (hU' : HasOrthonormalCols U') (hsp : IsBlockSparse qRow qCol U') :
    ∃ (hKN : K ≤ N) (s : ℕ) (sizes : Fin s → ℕ) (hsum : ∑ j : Fin s, sizes j = N)
      (Vblocks : (j : Fin s) → Matrix (Fin (sizes j)) (Fin (sizes j)) ℂ)
      (P_r P_c P_o : Equiv.Perm (Fin N)),
      Antitone sizes ∧
      (∀ j : Fin s, Vblocks j ∈ Matrix.unitaryGroup (Fin (sizes j)) ℂ) ∧
      let V := blockDiagFromSizes sizes (contigEquiv sizes hsum) Vblocks
      let W := P_r.permMatrix ℂ * P_o.permMatrix ℂ
      let Q_mat := P_c.permMatrix ℂ * P_o.permMatrix ℂ
      V ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
      W * V * Q_matᴴ ∈ Matrix.unitaryGroup (Fin N) ℂ ∧
      ∀ (i : Fin N) (j : Fin K),
        (W * V * Q_matᴴ) i ⟨j.val, lt_of_lt_of_le j.isLt hKN⟩ = U' i j :=
  blockSparse_isometry_blockDiag_factorization qRow qCol hU' hsp

/-- Real orthogonal specialization of the Section 3 block-diagonal factorization
(`main.tex:435-443, 467`): all blocks `Vblocks j` and `W * V * Q_matᴴ` are real orthogonal. -/
theorem blockSparse_isometry_blockDiag_factorization_real {N K : ℕ} {Q : Type*}
    (qRow : Fin N → Q) (qCol : Fin K → Q) {U' : Matrix (Fin N) (Fin K) ℝ}
    (hU' : HasOrthonormalCols U') (hsp : IsBlockSparse qRow qCol U') :
    ∃ (hKN : K ≤ N) (s : ℕ) (sizes : Fin s → ℕ) (hsum : ∑ j : Fin s, sizes j = N)
      (Vblocks : (j : Fin s) → Matrix (Fin (sizes j)) (Fin (sizes j)) ℝ)
      (P_r P_c P_o : Equiv.Perm (Fin N)),
      Antitone sizes ∧
      (∀ j : Fin s, Vblocks j ∈ Matrix.orthogonalGroup (Fin (sizes j)) ℝ) ∧
      let V := blockDiagFromSizes sizes (contigEquiv sizes hsum) Vblocks
      let W := P_r.permMatrix ℝ * P_o.permMatrix ℝ
      let Q_mat := P_c.permMatrix ℝ * P_o.permMatrix ℝ
      V ∈ Matrix.orthogonalGroup (Fin N) ℝ ∧
      W * V * Q_matᴴ ∈ Matrix.orthogonalGroup (Fin N) ℝ ∧
      ∀ (i : Fin N) (j : Fin K),
        (W * V * Q_matᴴ) i ⟨j.val, lt_of_lt_of_le j.isLt hKN⟩ = U' i j := by
  simpa [Matrix.orthogonalGroup] using
    blockSparse_isometry_blockDiag_factorization (𝕜 := ℝ) qRow qCol hU' hsp

end Papers.arxiv_2605_28489
