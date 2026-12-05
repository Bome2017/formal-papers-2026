module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jie Wang, David Jansen, Irénée Frerot,
   Marc-Olivier Renou, Victor Magron, Antonio Acín, "Scalable Ground-State Certification of
   Quantum Spin Systems via Structured Noncommutative Polynomial Optimization", arXiv:2604.01555
   (v2), https://arxiv.org/abs/2604.01555v2, DOI: https://doi.org/10.21468/SciPostPhys.21.3.074.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2604_01555.PauliAlgebra
public import PaperLib.LinearAlgebra.Matrix.Spark
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Tactic.FinCases

/-!
# Matrix Symmetries and 1D/2D DFT Block-Diagonalization

Formalizes the matrix-level SDP reductions from Sections 4.2.2–4.2.4 of
Wang–Jansen–Frerot–Renou–Magron–Acín (`arXiv:2604.01555v2`) under standard Lean axioms:
1. Block-diagonal PSD equivalence, Lemma 4.3 (`lm1`, valid real and complex-cast forms),
   Lemma 4.4 (`lm2`, corrected `n × m` off-diagonal block form), and real-part averaging
   (`posSemidef_map_re_ofReal`, `posSemidef_map_re`).
2. 1D and 2D discrete Fourier transform (DFT) block-diagonalization of bordered and unbordered
   block-circulant matrices together with conjugate-symmetry halving.
-/

public section

namespace Papers.arxiv_2604_01555

open Complex Matrix
open scoped ComplexOrder MatrixOrder Kronecker

/-! ### 1. Block-Diagonal PSD Equivalence, Lemmas 4.3–4.4, and Real-Part Averaging -/

section BlockDiagAndRealForms

/-- A partitioned matrix with vanishing off-diagonal blocks is positive semidefinite iff every
diagonal block indexed by `k : κ` is positive semidefinite. -/
theorem posSemidef_iff_forall_submatrix_of_blockDiag {ι κ R : Type*} [Finite ι]
    [Ring R] [PartialOrder R] [StarRing R] [AddLeftMono R]
    (f : ι → κ) {M : Matrix ι ι R} (hzero : ∀ i j, f i ≠ f j → M i j = 0) :
    M.PosSemidef ↔
      ∀ k : κ, (M.submatrix (Subtype.val : {i // f i = k} → ι) Subtype.val).PosSemidef := by
  classical
  let _ := Fintype.ofFinite ι
  refine ⟨fun hM k ↦ hM.submatrix Subtype.val, fun hblk ↦
    Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩⟩
  · ext i j; by_cases hij : f i = f j
    · simpa using congrArg (fun A : Matrix {u // f u = f i} {u // f u = f i} R ↦
        A ⟨i, rfl⟩ ⟨j, hij.symm⟩) (hblk (f i)).isHermitian
    · simp [Matrix.conjTranspose_apply, hzero i j hij, hzero j i (Ne.symm hij)]
  · have hm : ∀ u ∈ (Finset.univ : Finset ι), f u ∈ Finset.univ.image f :=
      fun u _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ u)
    have hs (k : κ) (g : ι → R) :
        ∑ u ∈ Finset.univ.filter (fun u ↦ f u = k), g u = ∑ u : {u // f u = k}, g u.1 :=
      (Finset.sum_coe_sort _ g).symm.trans
        (Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp) _ _ fun _ ↦ rfl)
    rw [show star x ⬝ᵥ (M *ᵥ x) = ∑ k ∈ Finset.univ.image f,
        ∑ i ∈ Finset.univ.filter (fun u ↦ f u = k),
          star (x i) * ∑ j ∈ Finset.univ.filter (fun v ↦ f v = k), M i j * x j by
      simp only [dotProduct, mulVec, Pi.star_apply]; rw [← Finset.sum_fiberwise_of_maps_to hm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i hi ↦ congrArg _ ?_
      rw [← Finset.sum_fiberwise_of_maps_to hm, Finset.sum_eq_single (f i)
        (fun k' _ hne ↦ Finset.sum_eq_zero fun j hj ↦ by
          simp [hzero i j (by rw [(Finset.mem_filter.mp hj).2]; exact hne.symm)])
        (fun h ↦ absurd (hm i (Finset.mem_univ i)) h), (Finset.mem_filter.mp hi).2]]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [hs k (fun i ↦ star (x i) *
      ∑ j ∈ Finset.univ.filter (fun v ↦ f v = k), M i j * x j)]
    simp_rw [hs k (fun j ↦ M _ j * x j)]
    simpa [dotProduct, mulVec, Matrix.submatrix_apply] using
      (hblk k).dotProduct_mulVec_nonneg (fun u : {u // f u = k} ↦ x u.1)

private lemma ofReal_quad {n : Type*} [Fintype n] (A : Matrix n n ℝ) (u v : n → ℝ) :
    (fun i ↦ (u i : ℂ)) ⬝ᵥ (A.map ((↑) : ℝ → ℂ) *ᵥ fun i ↦ (v i : ℂ)) =
      ((u ⬝ᵥ (A *ᵥ v) : ℝ) : ℂ) := by simp [dotProduct, mulVec, Matrix.map_apply]

/-- A real matrix `M` is positive semidefinite iff its complex entrywise cast is positive
semidefinite. -/
theorem posSemidef_map_ofReal_iff {n : Type*} [Finite n] (M : Matrix n n ℝ) :
    (M.map ((↑) : ℝ → ℂ)).PosSemidef ↔ M.PosSemidef := by
  let _ := Fintype.ofFinite n; constructor
  · intro hM; refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
    · ext i j; simpa [Matrix.conjTranspose_apply, Matrix.map_apply] using
        congrArg (fun A : Matrix n n ℂ ↦ (A i j).re) hM.isHermitian
    · have h0 := hM.dotProduct_mulVec_nonneg (fun i ↦ (x i : ℂ))
      rw [show star (fun i ↦ (x i : ℂ)) = fun i ↦ (x i : ℂ) from by ext; simp, ofReal_quad] at h0
      exact Complex.zero_le_real.mp h0
  · intro hM; have hsymm : M.IsSymm := hM.isHermitian
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun z ↦ ?_⟩
    · ext i j; simp [Matrix.conjTranspose_apply, Matrix.map_apply, hsymm.apply j i]
    · let u : n → ℝ := fun i ↦ (z i).re; let v : n → ℝ := fun i ↦ (z i).im
      have hz : z = (fun i ↦ (u i : ℂ)) + Complex.I • fun i ↦ (v i : ℂ) :=
        funext fun i ↦ Complex.ext (by simp [u]) (by simp [v])
      have hsz : star z = (fun i ↦ (u i : ℂ)) - Complex.I • fun i ↦ (v i : ℂ) :=
        funext fun i ↦ Complex.ext (by simp [u]) (by simp [v])
      have hcross : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, dotProduct_comm]
      rw [hsz, hz]; simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
        sub_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, ofReal_quad, hcross]
      refine le_trans (Complex.zero_le_real.mpr (add_nonneg
        (by simpa using hM.dotProduct_mulVec_nonneg u)
        (by simpa using hM.dotProduct_mulVec_nonneg v))) (le_of_eq ?_)
      push_cast; linear_combination Complex.I_sq * ((v ⬝ᵥ (M *ᵥ v) : ℝ) : ℂ)

/-- **Lemma 4.3 (`lm1`, valid real version):** for real symmetric `A` and real skew-symmetric `B`,
`A + i B ⪰ 0` iff the real `2n × 2n` block matrix `[[A, B], [-B, A]]` is positive semidefinite. -/
theorem posSemidef_add_I_smul_iff_fromBlocks_real {n : Type*} [Finite n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : Bᵀ = -B) :
    (A.map ((↑) : ℝ → ℂ) + Complex.I • B.map ((↑) : ℝ → ℂ)).PosSemidef ↔
      (Matrix.fromBlocks A B (-B) A).PosSemidef := by
  let _ := Fintype.ofFinite n
  have hB_skew (i j : n) : B j i = -B i j := congrArg (fun M : Matrix n n ℝ ↦ M i j) hB
  have hquad_Bu (u : n → ℝ) : u ⬝ᵥ (B *ᵥ u) = 0 := by
    have h1 : u ⬝ᵥ (B *ᵥ u) = -(u ⬝ᵥ (B *ᵥ u)) := by
      conv_lhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hB, Matrix.neg_mulVec,
        neg_dotProduct, dotProduct_comm]
    linarith
  have hcross_A (u v : n → ℝ) : v ⬝ᵥ (A *ᵥ u) = u ⬝ᵥ (A *ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, dotProduct_comm]
  have hid (u v : n → ℝ) :
      star (fun i ↦ (u i : ℂ) - Complex.I * (v i : ℂ)) ⬝ᵥ
          ((A.map ((↑) : ℝ → ℂ) + Complex.I • B.map ((↑) : ℝ → ℂ)) *ᵥ
            fun i ↦ (u i : ℂ) - Complex.I * (v i : ℂ)) =
        ((star (Sum.elim u v) ⬝ᵥ (Matrix.fromBlocks A B (-B) A *ᵥ Sum.elim u v) : ℝ) : ℂ) := by
    rw [show (fun i ↦ (u i : ℂ) - Complex.I * (v i : ℂ)) =
        (fun i ↦ (u i : ℂ)) - Complex.I • fun i ↦ (v i : ℂ) from rfl,
      show star ((fun i ↦ (u i : ℂ)) - Complex.I • fun i ↦ (v i : ℂ)) =
        (fun i ↦ (u i : ℂ)) + Complex.I • fun i ↦ (v i : ℂ) from
        funext fun i ↦ Complex.ext (by simp) (by simp)]
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul,
      add_dotProduct, dotProduct_add, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      ofReal_quad, hquad_Bu, hcross_A]
    rw [show star (Sum.elim u v) ⬝ᵥ (Matrix.fromBlocks A B (-B) A *ᵥ Sum.elim u v) =
        u ⬝ᵥ (A *ᵥ u) + v ⬝ᵥ (A *ᵥ v) + u ⬝ᵥ (B *ᵥ v) - v ⬝ᵥ (B *ᵥ u) by
      simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, Pi.neg_apply, Pi.add_apply, Pi.star_apply,
        star_trivial, Function.comp_def]
      simp_rw [mul_add, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib]; ring]
    push_cast; linear_combination Complex.I_sq * (-((v ⬝ᵥ (A *ᵥ v) : ℝ) : ℂ) -
      ((u ⬝ᵥ (B *ᵥ v) : ℝ) : ℂ) + ((v ⬝ᵥ (B *ᵥ u) : ℝ) : ℂ))
  refine ⟨fun hC ↦ Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun w ↦ ?_⟩,
      fun hR ↦ Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun z ↦ ?_⟩⟩
  · rw [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose]; simp [hA.eq, hB]
  · rw [show w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) from by ext x; rcases x with _ | _ <;> rfl]
    exact Complex.zero_le_real.mp <| (hid _ _) ▸ hC.dotProduct_mulVec_nonneg _
  · ext i j; simp [Matrix.conjTranspose_apply, Matrix.map_apply, hA.apply i j, hB_skew i j]
  · rw [show z = fun i ↦ ((z i).re : ℂ) - Complex.I * (((-(z i).im : ℝ) : ℂ)) from
      funext fun i ↦ Complex.ext (by simp) (by simp),
      hid (fun i ↦ (z i).re) (fun i ↦ -(z i).im)]
    exact Complex.zero_le_real.mpr (hR.dotProduct_mulVec_nonneg (Sum.elim _ _))

/-- **Lemma 4.3 (`lm1`, complex-cast version):** for real symmetric `A` and real skew-symmetric
`B`, `A + i B ⪰ 0` iff the complex-cast block matrix `[[A, B], [-B, A]]` is positive semidefinite.
-/
theorem posSemidef_add_I_smul_iff_fromBlocks_ofReal {n : Type*} [Finite n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : Bᵀ = -B) :
    (A.map ((↑) : ℝ → ℂ) + Complex.I • B.map ((↑) : ℝ → ℂ)).PosSemidef ↔
      (Matrix.fromBlocks (A.map ((↑) : ℝ → ℂ)) (B.map ((↑) : ℝ → ℂ))
        (-(B.map ((↑) : ℝ → ℂ))) (A.map ((↑) : ℝ → ℂ))).PosSemidef := by
  have hmap : (Matrix.fromBlocks A B (-B) A).map ((↑) : ℝ → ℂ) =
      Matrix.fromBlocks (A.map ((↑) : ℝ → ℂ)) (B.map ((↑) : ℝ → ℂ))
        (-(B.map ((↑) : ℝ → ℂ))) (A.map ((↑) : ℝ → ℂ)) := by
    ext x y; rcases x with _ | _ <;> rcases y with _ | _ <;> simp [Matrix.map_apply]
  rw [← hmap, posSemidef_map_ofReal_iff]; exact posSemidef_add_I_smul_iff_fromBlocks_real hA hB

/-- **Lemma 4.4 (`lm2`, corrected `n × m` dimension):** conjugating by the unitary block matrix
`diag(I_n, i I_m)` removes the `i` phase from the off-diagonal blocks over `ℂ`. -/
theorem posSemidef_fromBlocks_I_smul_iff {n m : Type*} [Finite n] [Finite m]
    (A : Matrix n n ℂ) (B : Matrix m m ℂ) (C : Matrix n m ℂ) :
    (Matrix.fromBlocks A (Complex.I • C) (-Complex.I • Cᴴ) B).PosSemidef ↔
      (Matrix.fromBlocks A C Cᴴ B).PosSemidef := by
  classical
  let _ := Fintype.ofFinite n; let _ := Fintype.ofFinite m
  let U : Matrix (n ⊕ m) (n ⊕ m) ℂ :=
    Matrix.fromBlocks (1 : Matrix n n ℂ) 0 0 (Complex.I • (1 : Matrix m m ℂ))
  have hUc : Uᴴ = Matrix.fromBlocks (1 : Matrix n n ℂ) 0 0 ((-Complex.I) • 1) := by
    simp [U, Matrix.fromBlocks_conjTranspose]
  have hU : IsUnit U := ⟨⟨U, Uᴴ,
    by rw [hUc, Matrix.fromBlocks_multiply]; simp [smul_smul, ← Matrix.fromBlocks_one],
    by rw [hUc, Matrix.fromBlocks_multiply]; simp [smul_smul, ← Matrix.fromBlocks_one]⟩, rfl⟩
  rw [show Matrix.fromBlocks A (Complex.I • C) (-Complex.I • Cᴴ) B =
      star U * Matrix.fromBlocks A C Cᴴ B * U by
    rw [Matrix.star_eq_conjTranspose, hUc, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [smul_smul]]
  exact hU.posSemidef_star_left_conjugate_iff

/-- Entrywise complex conjugation preserves positive semidefiniteness of complex matrices. -/
theorem posSemidef_map_star_iff {n : Type*} (M : Matrix n n ℂ) :
    (M.map star).PosSemidef ↔ M.PosSemidef := by
  have hswap {A : Matrix n n ℂ} (hA : A.PosSemidef) : (A.map star).PosSemidef := by
    have hT : A.map star = Aᵀ := by
      ext i j; simpa [Matrix.conjTranspose_apply] using congrArg (fun X ↦ X j i) hA.isHermitian
    exact hT ▸ Matrix.posSemidef_transpose_iff.mpr hA
  exact ⟨fun h ↦ by simpa [Matrix.map_map, Function.comp_def] using hswap h, hswap⟩

/-- Conjugation averaging `1/2 • (M + M.map star)` preserves positive semidefiniteness. -/
theorem posSemidef_half_add_map_star {n : Type*} {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    ((1 / 2 : ℂ) • (M + M.map star)).PosSemidef :=
  (hM.add ((posSemidef_map_star_iff M).mpr hM)).smul
    ((show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num) ▸ Complex.zero_le_real.mpr (by norm_num))

/-- For any complex matrix `M`, `1/2 • (M + M.map star)` equals the entrywise real-part matrix. -/
theorem half_add_map_star_eq_map_re {n : Type*} (M : Matrix n n ℂ) :
    (1 / 2 : ℂ) • (M + M.map star) = M.map (fun z : ℂ ↦ (z.re : ℂ)) := by
  ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul,
    Complex.star_def]
  exact Complex.ext (by simp; ring) (by simp)

/-- Entrywise real-part projection preserves positive semidefiniteness of complex matrices. -/
theorem posSemidef_map_re_ofReal {n : Type*} {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    (M.map (fun z : ℂ ↦ (z.re : ℂ))).PosSemidef := by
  rw [← half_add_map_star_eq_map_re M]; exact posSemidef_half_add_map_star hM

/-- The real matrix `M.map Complex.re` is positive semidefinite whenever `M : Matrix n n ℂ` is
positive semidefinite (used in Proposition 4.6). -/
theorem posSemidef_map_re {n : Type*} [Finite n] {M : Matrix n n ℂ} (hM : M.PosSemidef) :
    (M.map Complex.re).PosSemidef := by
  rw [← posSemidef_map_ofReal_iff]
  exact (show (M.map Complex.re).map ((↑) : ℝ → ℂ) = M.map (fun z : ℂ ↦ (z.re : ℂ)) by
    ext; simp) ▸ posSemidef_map_re_ofReal hM

end BlockDiagAndRealForms

/-! ### 2. 1D and 2D DFT Block-Diagonalization and Conjugate Symmetry -/

section DFTBlockDiagonalization

/-- DFT eigenvalue `λ_k(c) = ∑_{r=0}^{L-1} c_r exp(-2πi r k / L)` of a row-circulant matrix
(eq. `(4.29)` / `(sec4:eq7)`). -/
noncomputable def dftEigenvalue {L : ℕ} (c : Fin L → ℂ) (k : Fin L) : ℂ :=
  ∑ r : Fin L, c r * Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (L : ℂ))
theorem dftEigenvalue_def {L : ℕ} (c : Fin L → ℂ) (k : Fin L) : dftEigenvalue c k = ∑ r : Fin L,
    c r * Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (L : ℂ)) := (rfl)
@[simp] theorem dftEigenvalue_zero {L : ℕ} (c : Fin L → ℂ) [NeZero L] :
    dftEigenvalue c 0 = ∑ r : Fin L, c r := by simp [dftEigenvalue_def]

/-- The DFT matrix is symmetric (`(dftMatrix L)ᵀ = dftMatrix L`). -/
theorem dftMatrix_transpose (L : ℕ) : (Matrix.dftMatrix L)ᵀ = Matrix.dftMatrix L := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.dftMatrix_apply]; congr 2; ring

/-- Right unitarity of `dftMatrix L`: `dftMatrix L * (dftMatrix L)ᴴ = 1`. -/
theorem dftMatrix_mul_conjTranspose (L : ℕ) [NeZero L] :
    Matrix.dftMatrix L * (Matrix.dftMatrix L)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (Matrix.dftMatrix_mem_unitaryGroup L)

/-- Unitarity implies `IsUnit (Matrix.dftMatrix L)` for `L ≠ 0`. -/
theorem isUnit_dftMatrix (L : ℕ) [NeZero L] : IsUnit (Matrix.dftMatrix L) :=
  ⟨⟨Matrix.dftMatrix L, (Matrix.dftMatrix L)ᴴ,
    dftMatrix_mul_conjTranspose L, Matrix.dftMatrix_conjTranspose_mul_self L⟩, rfl⟩

private lemma exp_fin_add_mul {L : ℕ} [NeZero L] (r d k : Fin L) :
    Complex.exp (-2 * Real.pi * Complex.I * ((r + d : Fin L) : ℂ) * (k : ℂ) / (L : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (L : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * (k : ℂ) / (L : ℂ)) := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  let q : ℕ := (r.1 + d.1) / L
  have hmod : ((r.1 + d.1 : ℕ) : ℂ) = ((r + d : Fin L).1 : ℂ) + (L : ℂ) * (q : ℂ) := by
    exact_mod_cast (Fin.val_add r d).symm ▸ (Nat.mod_add_div (r.1 + d.1) L).symm
  have hcast : ((r + d : Fin L) : ℂ) = (r : ℂ) + (d : ℂ) - (q : ℂ) * (L : ℂ) :=
    by push_cast at hmod; linear_combination -hmod
  rw [show -2 * Real.pi * Complex.I * ((r + d : Fin L) : ℂ) * (k : ℂ) / (L : ℂ) =
      (-2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (L : ℂ) +
        -2 * Real.pi * Complex.I * (d : ℂ) * (k : ℂ) / (L : ℂ)) +
        (((q * k.1 : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      rw [hcast]; push_cast; field_simp [hL]; ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma exp_fin_neg {L : ℕ} [NeZero L] (r k : Fin L) :
    Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * ((-k : Fin L) : ℂ) / (L : ℂ)) =
      star (Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (L : ℂ))) := by
  have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  rw [Complex.star_def, ← Complex.exp_conj]
  by_cases hk : k = 0; · subst hk; simp
  · have hk1 : k.1 ≠ 0 := Fin.val_ne_of_ne hk
    have hcast : ((-k : Fin L) : ℂ) = (L : ℂ) - (k : ℂ) := by
      rw [Fin.val_neg', Nat.mod_eq_of_lt (by have := k.2; omega), Nat.cast_sub k.2.le]
    rw [show -2 * Real.pi * Complex.I * (r : ℂ) * ((-k : Fin L) : ℂ) / (L : ℂ) =
        (starRingEnd ℂ) (-2 * Real.pi * Complex.I * (r : ℂ) * (k : ℂ) / (L : ℂ)) +
          ((-(r.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        rw [hcast]; simp only [map_div₀, map_mul, map_neg, map_ofNat, map_natCast,
          Complex.conj_ofReal, Complex.conj_I]; push_cast; field_simp [hL]; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Conjugating a row-circulant matrix by `dftMatrix L` diagonalizes it with eigenvalues
`dftEigenvalue c`. -/
theorem dftMatrix_conjTranspose_mul_rowCirculant_mul_dftMatrix {L : ℕ} [NeZero L]
    (c : Fin L → ℂ) :
    (Matrix.dftMatrix L)ᴴ * (Matrix.circulant c)ᵀ * Matrix.dftMatrix L =
      Matrix.diagonal (dftEigenvalue c) := by
  ext j k; rw [Matrix.mul_apply, Matrix.diagonal_apply]
  have hrow : (∑ s : Fin L, ((Matrix.dftMatrix L)ᴴ * (Matrix.circulant c)ᵀ) j s *
      Matrix.dftMatrix L s k) = ∑ r : Fin L, ∑ s : Fin L,
        (Matrix.dftMatrix L)ᴴ j r * c (s - r) * Matrix.dftMatrix L s k := by
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Matrix.circulant_apply, Finset.sum_mul]
    exact Finset.sum_comm
  have hshift (r : Fin L) :
      (∑ s : Fin L, (Matrix.dftMatrix L)ᴴ j r * c (s - r) * Matrix.dftMatrix L s k) =
        ∑ d : Fin L, (Matrix.dftMatrix L)ᴴ j r * c d * Matrix.dftMatrix L (r + d) k :=
    Fintype.sum_equiv (Equiv.addLeft r).symm _ _ fun s ↦ by simp [sub_eq_neg_add]
  have hfac (d : Fin L) :
      (∑ r : Fin L, (Matrix.dftMatrix L)ᴴ j r * c d * Matrix.dftMatrix L (r + d) k) =
        (c d * Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * (k : ℂ) / (L : ℂ))) *
          ((Matrix.dftMatrix L)ᴴ * Matrix.dftMatrix L) j k := by
    rw [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by
      simp only [Matrix.dftMatrix_apply, exp_fin_add_mul]; ring
  rw [hrow]; simp_rw [hshift]; rw [Finset.sum_comm]
  simp_rw [hfac, ← Finset.sum_mul, Matrix.dftMatrix_conjTranspose_mul_self L, Matrix.one_apply]
  split_ifs with hjk <;> simp [*, dftEigenvalue_def]

/-- DFT of a constant column vector concentrates all weight at mode `0` (`ex_article.tex:661`,
eq. `(4.31)`). -/
theorem dftMatrix_conjTranspose_mulVec_const {L : ℕ} [NeZero L] (c₀ : ℂ) :
    (Matrix.dftMatrix L)ᴴ *ᵥ (fun _ ↦ c₀) =
      fun k ↦ if k = 0 then c₀ * (Real.sqrt L : ℂ) else 0 := by
  have hsqrt : (Real.sqrt L : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos L)))
  ext k; simp only [mulVec, dotProduct]
  have hterm (r : Fin L) : (Matrix.dftMatrix L)ᴴ k r * c₀ =
      c₀ * (Real.sqrt L : ℂ) * ((Matrix.dftMatrix L)ᴴ k r * Matrix.dftMatrix L r 0) := by
    have h0 : (Real.sqrt L : ℂ) * Matrix.dftMatrix L r 0 = 1 := by
      simp [Matrix.dftMatrix_apply, mul_inv_cancel₀ hsqrt]
    rw [← mul_one ((Matrix.dftMatrix L)ᴴ k r * c₀), ← h0]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  change c₀ * (Real.sqrt L : ℂ) * ((Matrix.dftMatrix L)ᴴ * Matrix.dftMatrix L) k 0 = _
  rw [Matrix.dftMatrix_conjTranspose_mul_self L, Matrix.one_apply]; split_ifs <;> simp

/-- Transpose DFT of a constant vector also concentrates all weight at mode `0`. -/
theorem dftMatrix_mulVec_const {L : ℕ} [NeZero L] (c₀ : ℂ) :
    Matrix.dftMatrix L *ᵥ (fun _ ↦ c₀) =
      fun k ↦ if k = 0 then c₀ * (Real.sqrt L : ℂ) else 0 := by
  ext k; rw [show (Matrix.dftMatrix L *ᵥ fun _ ↦ c₀) k =
      c₀ * star (((Matrix.dftMatrix L)ᴴ *ᵥ (fun _ ↦ (1 : ℂ))) k) by
    simp only [mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_star, mul_one,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [show Matrix.dftMatrix L k r = Matrix.dftMatrix L r k from
        congrArg (fun M : Matrix (Fin L) (Fin L) ℂ ↦ M k r) (dftMatrix_transpose L).symm,
        mul_comm], dftMatrix_conjTranspose_mulVec_const (L := L) 1]
  by_cases hk : k = 0 <;> simp [hk]

private lemma kronecker_one_left_conj_eq_zero {t : ℕ} {α : Type*}
    (U : Matrix α α ℂ) {a b : Fin t} (hab : a ≠ b) (r m : α) :
    ((1 : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ U) (a, r) (b, m) = 0 := by
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply_ne hab]

private lemma kronecker_one_left_unit_pair {t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1) :
    ((1 : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ U) * ((1 : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ U)ᴴ = 1 ∧
      ((1 : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ U)ᴴ * ((1 : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ U) = 1 :=
  ⟨by simp [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU1],
   by simp [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU2]⟩

private lemma conj_kronecker_id_block {t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (B : Fin t → Fin t → Matrix α α ℂ) (lam : Fin t → Fin t → α → ℂ)
    (hdiag : ∀ j l, Uᴴ * B j l * U = Matrix.diagonal (lam j l)) :
    ((1 : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ U)ᴴ *
        (Matrix.of fun (j, r) (l, m) ↦ B j l r m) * ((1 : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ U) =
      Matrix.of fun (j, k₁) (l, k₂) ↦ if k₁ = k₂ then lam j l k₁ else 0 := by
  ext ⟨j, k₁⟩ ⟨l, k₂⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hleft (a : Fin t) (m : α) : (((1 : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ U)ᴴ *
        Matrix.of fun (j, r) (l, m) ↦ B j l r m) (j, k₁) (a, m) = (Uᴴ * B j a) k₁ m := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j (fun b _ hbj ↦
      Finset.sum_eq_zero fun r _ ↦ by
        rw [Matrix.conjTranspose_apply, kronecker_one_left_conj_eq_zero U hbj, star_zero,
          zero_mul]) (fun h ↦ absurd (Finset.mem_univ j) h)]
    simp [Matrix.conjTranspose_apply, Matrix.mul_apply]
  simp_rw [hleft]; rw [Finset.sum_eq_single l (fun a _ hal ↦ Finset.sum_eq_zero fun m _ ↦ by
      rw [kronecker_one_left_conj_eq_zero U hal, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ l) h)]
  rw [show (∑ m : α, (Uᴴ * B j l) k₁ m * ((1 : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ U) (l, m) (l, k₂)) =
      (Uᴴ * B j l * U) k₁ k₂ from by simp [Matrix.mul_apply], hdiag j l, Matrix.diagonal_apply]
  simp

private lemma posSemidef_kronecker_block_iff {t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (B : Fin t → Fin t → Matrix α α ℂ) (lam : Fin t → Fin t → α → ℂ)
    (hdiag : ∀ j l, Uᴴ * B j l * U = Matrix.diagonal (lam j l)) :
    (Matrix.of fun (j, r) (l, m) ↦ B j l r m).PosSemidef ↔
      ∀ k : α, (Matrix.of fun j l ↦ lam j l k).PosSemidef := by
  have h0 := kronecker_one_left_unit_pair (t := t) U hU1 hU2
  have hW : IsUnit ((1 : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ U) := ⟨⟨_, _, h0.1, h0.2⟩, rfl⟩
  rw [← hW.posSemidef_star_left_conjugate_iff, Matrix.star_eq_conjTranspose,
    conj_kronecker_id_block U B lam hdiag,
    posSemidef_iff_forall_submatrix_of_blockDiag (fun p : Fin t × α ↦ p.2)
      (fun ⟨_, k₁⟩ ⟨_, k₂⟩ hk ↦ by simp [hk])]
  refine forall_congr' fun k ↦ ?_
  let ek : Fin t ≃ {p : Fin t × α // p.2 = k} := ⟨fun j ↦ ⟨(j, k), rfl⟩, fun p ↦ p.1.1,
    fun _ ↦ rfl, fun ⟨⟨_, _⟩, hk⟩ ↦ Subtype.ext (Prod.ext rfl hk.symm)⟩
  rw [← Matrix.posSemidef_submatrix_equiv ek, show ((Matrix.of fun (j, k₁) (l, k₂) ↦
      if k₁ = k₂ then lam j l k₁ else 0).submatrix Subtype.val Subtype.val).submatrix ek ek =
      Matrix.of fun j l ↦ lam j l k from by ext; simp [ek]]

private lemma conj_bordered_kronecker_id_block {t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix α α ℂ) (a₀ : α) (c₀ : ℂ)
    (hUT_col : Uᵀ *ᵥ (fun _ ↦ 1) = fun k ↦ if k = a₀ then c₀ else 0)
    (hUh_col : Uᴴ *ᵥ (fun _ ↦ 1) = fun k ↦ if k = a₀ then c₀ else 0)
    (b : Fin t → ℂ) (B : Fin t → Fin t → Matrix α α ℂ) (lam : Fin t → Fin t → α → ℂ)
    (hdiag : ∀ j l, Uᴴ * B j l * U = Matrix.diagonal (lam j l)) :
    let W := Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 0
      ((1 : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ U)
    Wᴴ * Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) (Matrix.of fun _ (j, _) ↦ b j)
        (Matrix.of fun (j, _) _ ↦ b j) (Matrix.of fun (j, r) (l, m) ↦ B j l r m) * W =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℂ)
        (Matrix.of fun _ (j, k) ↦ if k = a₀ then b j * c₀ else 0)
        (Matrix.of fun (j, k) _ ↦ if k = a₀ then b j * c₀ else 0)
        (Matrix.of fun (j, k₁) (l, k₂) ↦ if k₁ = k₂ then lam j l k₁ else 0) := by
  intro W; rw [show Wᴴ = Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 0
      ((1 : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ U)ᴴ by simp [W, Matrix.fromBlocks_conjTranspose]]
  dsimp only [W]; rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, Matrix.mul_zero, zero_add, Matrix.mul_one,
    conj_kronecker_id_block U B lam hdiag]
  congr 1
  · ext u ⟨j, k⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j
      (fun l _ hlj ↦ Finset.sum_eq_zero fun r _ ↦ by
        rw [kronecker_one_left_conj_eq_zero U hlj, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
    rw [show (∑ r : α, (Matrix.of fun _ (p : Fin t × α) ↦ b p.1) u (j, r) *
        ((1 : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ U) (j, r) (j, k)) = b j * (Uᵀ *ᵥ (fun _ ↦ 1)) k from by
      simp [mulVec, dotProduct, Finset.mul_sum], hUT_col]; simp [mul_ite]
  · ext ⟨j, k⟩ u; rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single j
      (fun l _ hlj ↦ Finset.sum_eq_zero fun r _ ↦ by
        rw [Matrix.conjTranspose_apply, kronecker_one_left_conj_eq_zero U hlj, star_zero, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
    rw [show (∑ r : α, ((1 : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ U)ᴴ (j, k) (j, r) *
        (Matrix.of fun (p : Fin t × α) _ ↦ b p.1) (j, r) u) = b j * (Uᴴ *ᵥ (fun _ ↦ 1)) k from by
      simp [Matrix.conjTranspose_apply, mulVec, dotProduct, Finset.mul_sum, mul_comm], hUh_col]
    simp [mul_ite]

private lemma posSemidef_bordered_kronecker_block_iff {t : ℕ} {α : Type*} [Fintype α]
    [DecidableEq α] (U : Matrix α α ℂ) (hU1 : U * Uᴴ = 1) (hU2 : Uᴴ * U = 1)
    (a₀ : α) (c₀ : ℂ) (hUT_col : Uᵀ *ᵥ (fun _ ↦ 1) = fun k ↦ if k = a₀ then c₀ else 0)
    (hUh_col : Uᴴ *ᵥ (fun _ ↦ 1) = fun k ↦ if k = a₀ then c₀ else 0)
    (b : Fin t → ℂ) (B : Fin t → Fin t → Matrix α α ℂ) (lam : Fin t → Fin t → α → ℂ)
    (hdiag : ∀ j l, Uᴴ * B j l * U = Matrix.diagonal (lam j l)) :
    (Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) (Matrix.of fun _ (j, _) ↦ b j)
        (Matrix.of fun (j, _) _ ↦ b j) (Matrix.of fun (j, r) (l, m) ↦ B j l r m)).PosSemidef ↔
      (Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) (Matrix.of fun _ j ↦ b j * c₀)
          (Matrix.of fun j _ ↦ b j * c₀) (Matrix.of fun j l ↦ lam j l a₀)).PosSemidef ∧
        ∀ k : α, k ≠ a₀ → (Matrix.of fun j l ↦ lam j l k).PosSemidef := by
  let W := Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 ((1 : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ U)
  have h0 := kronecker_one_left_unit_pair (t := t) U hU1 hU2
  have hW : IsUnit W := ⟨⟨W, Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 0
      ((1 : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ U)ᴴ,
    by dsimp only [W]; rw [Matrix.fromBlocks_multiply]; simp [h0.1, ← Matrix.fromBlocks_one],
    by dsimp only [W]; rw [Matrix.fromBlocks_multiply]; simp [h0.2, ← Matrix.fromBlocks_one]⟩, rfl⟩
  rw [← hW.posSemidef_star_left_conjugate_iff, Matrix.star_eq_conjTranspose,
    conj_bordered_kronecker_id_block U a₀ c₀ hUT_col hUh_col b B lam hdiag]
  let D := Matrix.fromBlocks (1 : Matrix Unit Unit ℂ)
    (Matrix.of fun _ (j, k) ↦ if k = a₀ then b j * c₀ else 0)
    (Matrix.of fun (j, k) _ ↦ if k = a₀ then b j * c₀ else 0)
    (Matrix.of fun (j, k₁) (l, k₂) ↦ if k₁ = k₂ then lam j l k₁ else 0)
  let part : Unit ⊕ (Fin t × α) → α := Sum.elim (fun _ ↦ a₀) (fun p ↦ p.2)
  have hzero : ∀ x y, part x ≠ part y → D x y = 0 := by
    rintro (⟨⟩ | ⟨j, k₁⟩) (⟨⟩ | ⟨l, k₂⟩) hxy
    · exact absurd rfl hxy
    · simp [D, show k₂ ≠ a₀ from fun h ↦ hxy (by simp [part, h])]
    · simp [D, show k₁ ≠ a₀ from fun h ↦ hxy (by simp [part, h])]
    · simp [D, show k₁ ≠ k₂ from fun h ↦ hxy (by simp [part, h])]
  change D.PosSemidef ↔ _; rw [posSemidef_iff_forall_submatrix_of_blockDiag part hzero]
  let e0 : Unit ⊕ Fin t ≃ {x : Unit ⊕ (Fin t × α) // part x = a₀} :=
    ⟨Sum.elim (fun _ ↦ ⟨Sum.inl (), rfl⟩) (fun j ↦ ⟨Sum.inr (j, a₀), rfl⟩),
     fun x ↦ Sum.elim (fun _ ↦ Sum.inl ()) (fun p ↦ Sum.inr p.1) x.1,
     fun x ↦ by cases x <;> rfl, fun ⟨x, hx⟩ ↦ by cases x with
       | inl _ => rfl | inr _ => simp only [part, Sum.elim_inr] at hx; subst hx; rfl⟩
  have hsub0 : (D.submatrix Subtype.val Subtype.val).submatrix e0 e0 =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) (Matrix.of fun _ j ↦ b j * c₀)
        (Matrix.of fun j _ ↦ b j * c₀) (Matrix.of fun j l ↦ lam j l a₀) := by
    ext x y; rcases x with ⟨⟩ | j <;> rcases y with ⟨⟩ | l <;> simp [e0, D]
  let ek (k : α) (hk : k ≠ a₀) : Fin t ≃ {x : Unit ⊕ (Fin t × α) // part x = k} :=
    ⟨fun j ↦ ⟨Sum.inr (j, k), rfl⟩, fun x ↦ match h : x.1 with
      | Sum.inl _ => False.elim (hk (by simpa [part, h] using x.2.symm)) | Sum.inr p => p.1,
     fun _ ↦ rfl, fun ⟨x, hx⟩ ↦ by cases x with
       | inl _ => exact absurd (by simpa [part] using hx.symm) hk
       | inr _ => simp only [part, Sum.elim_inr] at hx; subst hx; rfl⟩
  have hsubk (k : α) (hk : k ≠ a₀) : (D.submatrix Subtype.val Subtype.val).submatrix (ek k hk)
      (ek k hk) = Matrix.of fun j l ↦ lam j l k := by ext; simp [ek, D]
  refine ⟨fun hblk ↦ ⟨?_, fun k hk ↦ ?_⟩, fun ⟨h0, hnz⟩ k ↦ ?_⟩
  · rw [← hsub0, Matrix.posSemidef_submatrix_equiv e0]; exact hblk a₀
  · rw [← hsubk k hk, Matrix.posSemidef_submatrix_equiv (ek k hk)]; exact hblk k
  · by_cases hk : k = a₀
    · subst hk; rw [← Matrix.posSemidef_submatrix_equiv e0, hsub0]; exact h0
    · rw [← Matrix.posSemidef_submatrix_equiv (ek k hk), hsubk k hk]; exact hnz k hk

/-- Unbordered `s × s` block-circulant matrix `H` on `Fin s × Fin L` (`ex_article.tex:664`,
eq. `(4.32)`). -/
def blockCirculant {s L : ℕ} (h : Fin s → Fin s → Fin L → ℂ) :
    Matrix (Fin s × Fin L) (Fin s × Fin L) ℂ :=
  Matrix.of fun (j, r) (l, m) ↦ (Matrix.circulant (h j l))ᵀ r m
theorem blockCirculant_def {s L : ℕ} (h : Fin s → Fin s → Fin L → ℂ) :
    blockCirculant h = Matrix.of fun (j, r) (l, m) ↦ (Matrix.circulant (h j l))ᵀ r m := (rfl)
@[grind =] theorem blockCirculant_apply {s L : ℕ} (h : Fin s → Fin s → Fin L → ℂ)
    (j l : Fin s) (r m : Fin L) :
    blockCirculant h (j, r) (l, m) = (Matrix.circulant (h j l))ᵀ r m := (rfl)

/-- Unitary block-DFT matrix `U_H = I_s ⊗ P` on `Fin s × Fin L`. -/
noncomputable def blockDftUnitary (s L : ℕ) : Matrix (Fin s × Fin L) (Fin s × Fin L) ℂ :=
  (1 : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ Matrix.dftMatrix L
theorem blockDftUnitary_def (s L : ℕ) :
    blockDftUnitary s L = (1 : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ Matrix.dftMatrix L := (rfl)
@[grind =] theorem blockDftUnitary_apply (s L : ℕ) (j l : Fin s) (r m : Fin L) :
    blockDftUnitary s L (j, r) (l, m) = (if j = l then 1 else 0) * Matrix.dftMatrix L r m := by
  simp [blockDftUnitary_def, Matrix.kroneckerMap_apply, Matrix.one_apply]

/-- The `k`-th frequency block of size `s × s` obtained from DFT block-diagonalization. -/
noncomputable def dftFreqBlock {s L : ℕ} (h : Fin s → Fin s → Fin L → ℂ) (k : Fin L) :
    Matrix (Fin s) (Fin s) ℂ := Matrix.of fun j l ↦ dftEigenvalue (h j l) k
theorem dftFreqBlock_def {s L : ℕ} (h : Fin s → Fin s → Fin L → ℂ) (k : Fin L) :
    dftFreqBlock h k = Matrix.of fun j l ↦ dftEigenvalue (h j l) k := (rfl)
@[simp, grind =] theorem dftFreqBlock_apply {s L : ℕ} (h : Fin s → Fin s → Fin L → ℂ)
    (k : Fin L) (j l : Fin s) : dftFreqBlock h k j l = dftEigenvalue (h j l) k := (rfl)

/-- Diagonalized form `D_H` of `blockCirculant h` (`ex_article.tex:673`, eq. `(4.33)`). -/
noncomputable def blockDftDiag {s L : ℕ} (h : Fin s → Fin s → Fin L → ℂ) :
    Matrix (Fin s × Fin L) (Fin s × Fin L) ℂ :=
  Matrix.of fun (j, k₁) (l, k₂) ↦ if k₁ = k₂ then dftEigenvalue (h j l) k₁ else 0
theorem blockDftDiag_def {s L : ℕ} (h : Fin s → Fin s → Fin L → ℂ) : blockDftDiag h =
    Matrix.of fun (j, k₁) (l, k₂) ↦ if k₁ = k₂ then dftEigenvalue (h j l) k₁ else 0 := (rfl)
@[simp, grind =] theorem blockDftDiag_apply {s L : ℕ} (h : Fin s → Fin s → Fin L → ℂ)
    (j l : Fin s) (k₁ k₂ : Fin L) :
    blockDftDiag h (j, k₁) (l, k₂) = if k₁ = k₂ then dftEigenvalue (h j l) k₁ else 0 := (rfl)

/-- Unitary block-DFT diagonalization `U_Hᴴ * H * U_H = D_H` for unbordered block-circulant
matrices. -/
theorem blockDftUnitary_conjTranspose_mul_blockCirculant_mul {s L : ℕ} [NeZero L]
    (h : Fin s → Fin s → Fin L → ℂ) :
    (blockDftUnitary s L)ᴴ * blockCirculant h * blockDftUnitary s L = blockDftDiag h :=
  conj_kronecker_id_block (Matrix.dftMatrix L) (fun j l ↦ (Matrix.circulant (h j l))ᵀ)
    (fun j l k ↦ dftEigenvalue (h j l) k)
    (fun j l ↦ dftMatrix_conjTranspose_mul_rowCirculant_mul_dftMatrix (h j l))

/-- An unbordered block-circulant matrix `H` is positive semidefinite iff every frequency block
`dftFreqBlock h k` (`k : Fin L`) is positive semidefinite. -/
theorem posSemidef_blockCirculant_iff {s L : ℕ} [NeZero L] (h : Fin s → Fin s → Fin L → ℂ) :
    (blockCirculant h).PosSemidef ↔ ∀ k : Fin L, (dftFreqBlock h k).PosSemidef :=
  posSemidef_kronecker_block_iff (Matrix.dftMatrix L) (dftMatrix_mul_conjTranspose L)
    (Matrix.dftMatrix_conjTranspose_mul_self L) (fun j l ↦ (Matrix.circulant (h j l))ᵀ)
    (fun j l k ↦ dftEigenvalue (h j l) k)
    (fun j l ↦ dftMatrix_conjTranspose_mul_rowCirculant_mul_dftMatrix (h j l))

/-- Bordered block-circulant matrix `G` on `Unit ⊕ (Fin t × Fin L)` (`ex_article.tex:643`,
eq. `(4.30)`). -/
def borderedBlockCirculant {t L : ℕ} (b : Fin t → ℂ) (g : Fin t → Fin t → Fin L → ℂ) :
    Matrix (Unit ⊕ (Fin t × Fin L)) (Unit ⊕ (Fin t × Fin L)) ℂ :=
  Matrix.fromBlocks (1 : Matrix Unit Unit ℂ)
    (Matrix.of fun _ (j, _) ↦ b j) (Matrix.of fun (j, _) _ ↦ b j) (blockCirculant g)
theorem borderedBlockCirculant_def {t L : ℕ} (b : Fin t → ℂ) (g : Fin t → Fin t → Fin L → ℂ) :
    borderedBlockCirculant b g = Matrix.fromBlocks (1 : Matrix Unit Unit ℂ)
      (Matrix.of fun _ (j, _) ↦ b j) (Matrix.of fun (j, _) _ ↦ b j) (blockCirculant g) := (rfl)

/-- Unitary matrix `U_G = diag(1, I_t ⊗ P)` on `Unit ⊕ (Fin t × Fin L)`. -/
noncomputable def borderedDftUnitary (t L : ℕ) :
    Matrix (Unit ⊕ (Fin t × Fin L)) (Unit ⊕ (Fin t × Fin L)) ℂ :=
  Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 (blockDftUnitary t L)
theorem borderedDftUnitary_def (t L : ℕ) : borderedDftUnitary t L =
    Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 (blockDftUnitary t L) := (rfl)

/-- Diagonalized bordered block-circulant matrix `D_G` (`ex_article.tex:653`, eq. `(4.31)`). -/
noncomputable def borderedDftDiag {t L : ℕ} [NeZero L] (b : Fin t → ℂ)
    (g : Fin t → Fin t → Fin L → ℂ) :
    Matrix (Unit ⊕ (Fin t × Fin L)) (Unit ⊕ (Fin t × Fin L)) ℂ :=
  Matrix.fromBlocks (1 : Matrix Unit Unit ℂ)
    (Matrix.of fun _ (j, k) ↦ if k = 0 then b j * (Real.sqrt L : ℂ) else 0)
    (Matrix.of fun (j, k) _ ↦ if k = 0 then b j * (Real.sqrt L : ℂ) else 0) (blockDftDiag g)
theorem borderedDftDiag_def {t L : ℕ} [NeZero L] (b : Fin t → ℂ) (g : Fin t → Fin t → Fin L → ℂ) :
    borderedDftDiag b g = Matrix.fromBlocks (1 : Matrix Unit Unit ℂ)
      (Matrix.of fun _ (j, k) ↦ if k = 0 then b j * (Real.sqrt L : ℂ) else 0)
      (Matrix.of fun (j, k) _ ↦ if k = 0 then b j * (Real.sqrt L : ℂ) else 0)
      (blockDftDiag g) := (rfl)

/-- The `k = 0` bordered frequency block of size `(1 + t) × (1 + t)`. -/
noncomputable def borderedDftZeroBlock {t L : ℕ} [NeZero L] (b : Fin t → ℂ)
    (g : Fin t → Fin t → Fin L → ℂ) : Matrix (Unit ⊕ Fin t) (Unit ⊕ Fin t) ℂ :=
  Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) (Matrix.of fun _ j ↦ b j * (Real.sqrt L : ℂ))
    (Matrix.of fun j _ ↦ b j * (Real.sqrt L : ℂ)) (dftFreqBlock g 0)
theorem borderedDftZeroBlock_def {t L : ℕ} [NeZero L] (b : Fin t → ℂ)
    (g : Fin t → Fin t → Fin L → ℂ) : borderedDftZeroBlock b g = Matrix.fromBlocks
      (1 : Matrix Unit Unit ℂ) (Matrix.of fun _ j ↦ b j * (Real.sqrt L : ℂ))
      (Matrix.of fun j _ ↦ b j * (Real.sqrt L : ℂ)) (dftFreqBlock g 0) := (rfl)

/-- Unitary block-DFT diagonalization `U_Gᴴ * G * U_G = D_G` for bordered block-circulant
matrices. -/
theorem borderedDftUnitary_conjTranspose_mul_borderedBlockCirculant_mul {t L : ℕ} [NeZero L]
    (b : Fin t → ℂ) (g : Fin t → Fin t → Fin L → ℂ) :
    (borderedDftUnitary t L)ᴴ * borderedBlockCirculant b g * borderedDftUnitary t L =
      borderedDftDiag b g :=
  conj_bordered_kronecker_id_block (Matrix.dftMatrix L) 0 (Real.sqrt L : ℂ)
    (by rw [dftMatrix_transpose]; simpa using dftMatrix_mulVec_const (L := L) 1)
    (by simpa using dftMatrix_conjTranspose_mulVec_const (L := L) 1)
    b (fun j l ↦ (Matrix.circulant (g j l))ᵀ) (fun j l k ↦ dftEigenvalue (g j l) k)
    (fun j l ↦ dftMatrix_conjTranspose_mul_rowCirculant_mul_dftMatrix (g j l))

/-- A bordered block-circulant matrix `G` is positive semidefinite iff `borderedDftZeroBlock b g`
and all `t × t` blocks `dftFreqBlock g k` (`k ≠ 0`) are positive semidefinite. -/
theorem posSemidef_borderedBlockCirculant_iff {t L : ℕ} [NeZero L]
    (b : Fin t → ℂ) (g : Fin t → Fin t → Fin L → ℂ) :
    (borderedBlockCirculant b g).PosSemidef ↔
      (borderedDftZeroBlock b g).PosSemidef ∧
        ∀ k : Fin L, k ≠ 0 → (dftFreqBlock g k).PosSemidef :=
  posSemidef_bordered_kronecker_block_iff (Matrix.dftMatrix L) (dftMatrix_mul_conjTranspose L)
    (Matrix.dftMatrix_conjTranspose_mul_self L) 0 (Real.sqrt L : ℂ)
    (by rw [dftMatrix_transpose]; simpa using dftMatrix_mulVec_const (L := L) 1)
    (by simpa using dftMatrix_conjTranspose_mulVec_const (L := L) 1)
    b (fun j l ↦ (Matrix.circulant (g j l))ᵀ) (fun j l k ↦ dftEigenvalue (g j l) k)
    (fun j l ↦ dftMatrix_conjTranspose_mul_rowCirculant_mul_dftMatrix (g j l))

/-- **Conjugate symmetry (eq. `(4.34)`):** for real generator `c : Fin L → ℝ`, the DFT
eigenvalue at frequency `-k` is the complex conjugate of the eigenvalue at frequency `k`. -/
theorem dftEigenvalue_neg_of_real {L : ℕ} [NeZero L] (c : Fin L → ℝ) (k : Fin L) :
    dftEigenvalue (fun r ↦ (c r : ℂ)) (-k) = star (dftEigenvalue (fun r ↦ (c r : ℂ)) k) := by
  simp only [dftEigenvalue_def, map_sum, map_mul, Complex.star_def, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun r _ ↦ congrArg _ (exp_fin_neg r k)

/-- For real block-circulant data `g`, frequency block `-k` is the entrywise conjugate of
frequency block `k`. -/
theorem dftFreqBlock_neg_of_real {s L : ℕ} [NeZero L] (g : Fin s → Fin s → Fin L → ℝ)
    (k : Fin L) : dftFreqBlock (fun j l r ↦ (g j l r : ℂ)) (-k) =
      (dftFreqBlock (fun j l r ↦ (g j l r : ℂ)) k).map star := by
  ext j l; simp [dftEigenvalue_neg_of_real]

private lemma halving_fin {L : ℕ} (k : Fin L) : 2 * k.1 ≤ L ∨ 2 * (-k).1 ≤ L := by
  by_cases hk : 2 * k.1 ≤ L
  · exact Or.inl hk
  · refine Or.inr ?_; have hk0 : k.1 ≠ 0 := fun h ↦ hk (by omega)
    rw [Fin.val_neg', Nat.mod_eq_of_lt (by have := k.2; omega)]; omega

/-- **Conjugate-symmetry halving (unbordered):** for real block-circulant data, positive
semidefiniteness reduces to checking frequencies `k` with `2 * k.1 ≤ L`. -/
theorem posSemidef_blockCirculant_ofReal_iff_half {s L : ℕ} [NeZero L]
    (g : Fin s → Fin s → Fin L → ℝ) :
    (blockCirculant (fun j l r ↦ (g j l r : ℂ))).PosSemidef ↔
      ∀ k : Fin L, 2 * k.1 ≤ L → (dftFreqBlock (fun j l r ↦ (g j l r : ℂ)) k).PosSemidef := by
  rw [posSemidef_blockCirculant_iff]; refine ⟨fun h k _ ↦ h k, fun h k ↦ ?_⟩
  rcases halving_fin k with hk | hk
  · exact h k hk
  · have hkneg := h (-k) hk; rwa [dftFreqBlock_neg_of_real, posSemidef_map_star_iff] at hkneg

/-- **Conjugate-symmetry halving (bordered):** for real bordered block-circulant data, positive
semidefiniteness reduces to the zero block and nonzero frequencies `k` with `2 * k.1 ≤ L`. -/
theorem posSemidef_borderedBlockCirculant_ofReal_iff_half {t L : ℕ} [NeZero L]
    (b : Fin t → ℝ) (g : Fin t → Fin t → Fin L → ℝ) :
    (borderedBlockCirculant (fun j ↦ (b j : ℂ)) (fun j l r ↦ (g j l r : ℂ))).PosSemidef ↔
      (borderedDftZeroBlock (fun j ↦ (b j : ℂ)) (fun j l r ↦ (g j l r : ℂ))).PosSemidef ∧
        ∀ k : Fin L, k ≠ 0 → 2 * k.1 ≤ L →
          (dftFreqBlock (fun j l r ↦ (g j l r : ℂ)) k).PosSemidef := by
  rw [posSemidef_borderedBlockCirculant_iff]
  refine ⟨fun ⟨h0, hnz⟩ ↦ ⟨h0, fun k hk _ ↦ hnz k hk⟩, fun ⟨h0, hnz⟩ ↦ ⟨h0, fun k hk ↦ ?_⟩⟩
  rcases halving_fin k with hle | hle
  · exact hnz k hk hle
  · have hpsd := hnz (-k) (by simpa using hk) hle
    rwa [dftFreqBlock_neg_of_real, posSemidef_map_star_iff] at hpsd

/-- 2D row-circulant (BCCB) matrix on `Fin L × Fin L` with entry `a (s₁ - r₁) (s₂ - r₂)`. -/
def rowCirculant2D {L : ℕ} (a : Fin L → Fin L → ℂ) : Matrix (Fin L × Fin L) (Fin L × Fin L) ℂ :=
  Matrix.of fun (r₁, r₂) (s₁, s₂) ↦ a (s₁ - r₁) (s₂ - r₂)
theorem rowCirculant2D_def {L : ℕ} (a : Fin L → Fin L → ℂ) :
    rowCirculant2D a = Matrix.of fun (r₁, r₂) (s₁, s₂) ↦ a (s₁ - r₁) (s₂ - r₂) := (rfl)
@[simp, grind =] theorem rowCirculant2D_apply {L : ℕ} (a : Fin L → Fin L → ℂ)
    (r₁ r₂ s₁ s₂ : Fin L) : rowCirculant2D a (r₁, r₂) (s₁, s₂) = a (s₁ - r₁) (s₂ - r₂) := (rfl)

/-- 2D DFT eigenvalue `∑ d₁ d₂, a d₁ d₂ exp(-2πi(d₁ k₁ + d₂ k₂)/L)`. -/
noncomputable def dftEigenvalue2D {L : ℕ} (a : Fin L → Fin L → ℂ) (k₁ k₂ : Fin L) : ℂ :=
  dftEigenvalue (fun d₁ ↦ dftEigenvalue (a d₁) k₂) k₁
theorem dftEigenvalue2D_def {L : ℕ} (a : Fin L → Fin L → ℂ) (k₁ k₂ : Fin L) :
    dftEigenvalue2D a k₁ k₂ = dftEigenvalue (fun d₁ ↦ dftEigenvalue (a d₁) k₂) k₁ := (rfl)

/-- Two-round 2D DFT diagonalization `(P ⊗ P)ᴴ * rowCirculant2D a * (P ⊗ P)` (Section 4.2.4,
L688). -/
theorem dftMatrix2D_conjTranspose_mul_rowCirculant2D_mul {L : ℕ} [NeZero L]
    (a : Fin L → Fin L → ℂ) :
    (Matrix.dftMatrix L ⊗ₖ Matrix.dftMatrix L)ᴴ * rowCirculant2D a *
        (Matrix.dftMatrix L ⊗ₖ Matrix.dftMatrix L) =
      Matrix.diagonal (fun p : Fin L × Fin L ↦ dftEigenvalue2D a p.1 p.2) := by
  ext ⟨j₁, j₂⟩ ⟨k₁, k₂⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [show (∑ s₁ : Fin L, ∑ s₂ : Fin L,
      ((Matrix.dftMatrix L ⊗ₖ Matrix.dftMatrix L)ᴴ * rowCirculant2D a) (j₁, j₂) (s₁, s₂) *
        (Matrix.dftMatrix L ⊗ₖ Matrix.dftMatrix L) (s₁, s₂) (k₁, k₂)) =
      ∑ s₁ : Fin L, ∑ r₁ : Fin L, (Matrix.dftMatrix L)ᴴ j₁ r₁ *
        ((Matrix.dftMatrix L)ᴴ * (Matrix.circulant (a (s₁ - r₁)))ᵀ *
          Matrix.dftMatrix L) j₂ k₂ * Matrix.dftMatrix L s₁ k₁ by
    refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
    simp_rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, rowCirculant2D_apply, Matrix.transpose_apply,
      Matrix.circulant_apply, star_mul', Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun r₂ _ ↦ by ring]
  simp_rw [dftMatrix_conjTranspose_mul_rowCirculant_mul_dftMatrix, Matrix.diagonal_apply]
  by_cases hjk₂ : j₂ = k₂
  · subst hjk₂; simp only [↓reduceIte]
    rw [show (∑ s₁ : Fin L, ∑ r₁ : Fin L, (Matrix.dftMatrix L)ᴴ j₁ r₁ *
          dftEigenvalue (a (s₁ - r₁)) j₂ * Matrix.dftMatrix L s₁ k₁) =
        ((Matrix.dftMatrix L)ᴴ * (Matrix.circulant fun d₁ ↦ dftEigenvalue (a d₁) j₂)ᵀ *
          Matrix.dftMatrix L) j₁ k₁ by
        rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
        rw [Matrix.mul_apply, Finset.sum_mul]
        simp [Matrix.transpose_apply, Matrix.circulant_apply],
      dftMatrix_conjTranspose_mul_rowCirculant_mul_dftMatrix, Matrix.diagonal_apply]
    by_cases hjk₁ : j₁ = k₁ <;> simp [hjk₁, dftEigenvalue2D_def]
  · simp [hjk₂]

private lemma dft2D_unitary_mul (L : ℕ) [NeZero L] : (Matrix.dftMatrix L ⊗ₖ Matrix.dftMatrix L) *
    (Matrix.dftMatrix L ⊗ₖ Matrix.dftMatrix L)ᴴ = 1 := by
  simp [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, dftMatrix_mul_conjTranspose]

private lemma dft2D_conj_unitary_mul (L : ℕ) [NeZero L] :
    (Matrix.dftMatrix L ⊗ₖ Matrix.dftMatrix L)ᴴ *
      (Matrix.dftMatrix L ⊗ₖ Matrix.dftMatrix L) = 1 := by
  simp [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.dftMatrix_conjTranspose_mul_self]

private lemma dft2D_transpose (L : ℕ) :
    (Matrix.dftMatrix L ⊗ₖ Matrix.dftMatrix L)ᵀ = Matrix.dftMatrix L ⊗ₖ Matrix.dftMatrix L := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp only [Matrix.transpose_apply, Matrix.kroneckerMap_apply]
  rw [← Matrix.transpose_apply (Matrix.dftMatrix L) i₁ j₁,
    ← Matrix.transpose_apply (Matrix.dftMatrix L) i₂ j₂, dftMatrix_transpose]

private lemma kronecker_mulVec_const {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    (A ⊗ₖ B) *ᵥ (fun _ ↦ 1) = fun (k₁, k₂) ↦ (A *ᵥ fun _ ↦ 1) k₁ * (B *ᵥ fun _ ↦ 1) k₂ := by
  ext ⟨k₁, k₂⟩; simp [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_mul_sum]

private lemma dft2D_mulVec_const (L : ℕ) [NeZero L] :
    (Matrix.dftMatrix L ⊗ₖ Matrix.dftMatrix L) *ᵥ (fun _ ↦ 1) =
      fun p : Fin L × Fin L ↦ if p = (0, 0) then (L : ℂ) else 0 := by
  ext ⟨k₁, k₂⟩; rw [kronecker_mulVec_const, dftMatrix_mulVec_const]
  by_cases h1 : k₁ = 0 <;> by_cases h2 : k₂ = 0 <;>
    simp [h1, h2, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg L)]

private lemma dft2D_conj_mulVec_const (L : ℕ) [NeZero L] :
    (Matrix.dftMatrix L ⊗ₖ Matrix.dftMatrix L)ᴴ *ᵥ (fun _ ↦ 1) =
      fun p : Fin L × Fin L ↦ if p = (0, 0) then (L : ℂ) else 0 := by
  ext ⟨k₁, k₂⟩; rw [Matrix.conjTranspose_kronecker, kronecker_mulVec_const,
    dftMatrix_conjTranspose_mulVec_const]
  by_cases h1 : k₁ = 0 <;> by_cases h2 : k₂ = 0 <;>
    simp [h1, h2, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg L)]

/-- 2D block-circulant matrix on `Fin t × Fin L × Fin L` with 2D row-circulant blocks. -/
def blockCirculant2D {t L : ℕ} (c : Fin t → Fin t → Fin L → Fin L → ℂ) :
    Matrix (Fin t × Fin L × Fin L) (Fin t × Fin L × Fin L) ℂ :=
  Matrix.of fun (a, r₁, r₂) (b, s₁, s₂) ↦ rowCirculant2D (c a b) (r₁, r₂) (s₁, s₂)
theorem blockCirculant2D_def {t L : ℕ} (c : Fin t → Fin t → Fin L → Fin L → ℂ) :
    blockCirculant2D c =
      Matrix.of fun (a, r₁, r₂) (b, s₁, s₂) ↦ rowCirculant2D (c a b) (r₁, r₂) (s₁, s₂) := (rfl)
@[simp, grind =] theorem blockCirculant2D_apply {t L : ℕ}
    (c : Fin t → Fin t → Fin L → Fin L → ℂ) (a b : Fin t) (r₁ r₂ s₁ s₂ : Fin L) :
    blockCirculant2D c (a, r₁, r₂) (b, s₁, s₂) = c a b (s₁ - r₁) (s₂ - r₂) := (rfl)

/-- Unitary 2D block-DFT matrix `I_t ⊗ (P ⊗ P)` on `Fin t × Fin L × Fin L`. -/
noncomputable def blockDftUnitary2D (t L : ℕ) :
    Matrix (Fin t × Fin L × Fin L) (Fin t × Fin L × Fin L) ℂ :=
  (1 : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ (Matrix.dftMatrix L ⊗ₖ Matrix.dftMatrix L)
theorem blockDftUnitary2D_def (t L : ℕ) : blockDftUnitary2D t L =
    (1 : Matrix (Fin t) (Fin t) ℂ) ⊗ₖ (Matrix.dftMatrix L ⊗ₖ Matrix.dftMatrix L) := (rfl)

/-- The `(k₁, k₂)` frequency block of size `t × t` in 2D DFT block-diagonalization. -/
noncomputable def dftFreqBlock2D {t L : ℕ} (c : Fin t → Fin t → Fin L → Fin L → ℂ)
    (k₁ k₂ : Fin L) : Matrix (Fin t) (Fin t) ℂ :=
  Matrix.of fun a b ↦ dftEigenvalue2D (c a b) k₁ k₂
theorem dftFreqBlock2D_def {t L : ℕ} (c : Fin t → Fin t → Fin L → Fin L → ℂ) (k₁ k₂ : Fin L) :
    dftFreqBlock2D c k₁ k₂ = Matrix.of fun a b ↦ dftEigenvalue2D (c a b) k₁ k₂ := (rfl)
@[simp, grind =] theorem dftFreqBlock2D_apply {t L : ℕ}
    (c : Fin t → Fin t → Fin L → Fin L → ℂ) (k₁ k₂ : Fin L) (a b : Fin t) :
    dftFreqBlock2D c k₁ k₂ a b = dftEigenvalue2D (c a b) k₁ k₂ := (rfl)

/-- Diagonalized 2D block-circulant matrix `D_{2D}` on `Fin t × Fin L × Fin L`. -/
noncomputable def blockDftDiag2D {t L : ℕ} (c : Fin t → Fin t → Fin L → Fin L → ℂ) :
    Matrix (Fin t × Fin L × Fin L) (Fin t × Fin L × Fin L) ℂ :=
  Matrix.of fun (a, k₁, k₂) (b, l₁, l₂) ↦
    if (k₁, k₂) = (l₁, l₂) then dftEigenvalue2D (c a b) k₁ k₂ else 0
theorem blockDftDiag2D_def {t L : ℕ} (c : Fin t → Fin t → Fin L → Fin L → ℂ) : blockDftDiag2D c =
    Matrix.of fun (a, k₁, k₂) (b, l₁, l₂) ↦
      if (k₁, k₂) = (l₁, l₂) then dftEigenvalue2D (c a b) k₁ k₂ else 0 := (rfl)
@[grind =] theorem blockDftDiag2D_apply {t L : ℕ} (c : Fin t → Fin t → Fin L → Fin L → ℂ)
    (a b : Fin t) (k₁ k₂ l₁ l₂ : Fin L) : blockDftDiag2D c (a, k₁, k₂) (b, l₁, l₂) =
      if (k₁, k₂) = (l₁, l₂) then dftEigenvalue2D (c a b) k₁ k₂ else 0 := (rfl)

/-- Two-round 2D block-DFT diagonalization `(I_t ⊗ P ⊗ P)ᴴ * T * (I_t ⊗ P ⊗ P) = D_{2D}`. -/
theorem blockDftUnitary2D_conjTranspose_mul_blockCirculant2D_mul {t L : ℕ} [NeZero L]
    (c : Fin t → Fin t → Fin L → Fin L → ℂ) :
    (blockDftUnitary2D t L)ᴴ * blockCirculant2D c * blockDftUnitary2D t L = blockDftDiag2D c :=
  conj_kronecker_id_block (Matrix.dftMatrix L ⊗ₖ Matrix.dftMatrix L)
    (fun a b ↦ rowCirculant2D (c a b)) (fun a b p ↦ dftEigenvalue2D (c a b) p.1 p.2)
    (fun a b ↦ dftMatrix2D_conjTranspose_mul_rowCirculant2D_mul (c a b))

/-- An unbordered 2D block-circulant matrix is positive semidefinite iff all `(k₁, k₂)` frequency
blocks `dftFreqBlock2D c k₁ k₂` are positive semidefinite. -/
theorem posSemidef_blockCirculant2D_iff {t L : ℕ} [NeZero L]
    (c : Fin t → Fin t → Fin L → Fin L → ℂ) :
    (blockCirculant2D c).PosSemidef ↔ ∀ k₁ k₂ : Fin L, (dftFreqBlock2D c k₁ k₂).PosSemidef := by
  rw [blockCirculant2D_def, posSemidef_kronecker_block_iff
      (Matrix.dftMatrix L ⊗ₖ Matrix.dftMatrix L) (dft2D_unitary_mul L) (dft2D_conj_unitary_mul L)
      (fun a b ↦ rowCirculant2D (c a b)) (fun a b p ↦ dftEigenvalue2D (c a b) p.1 p.2)
      (fun a b ↦ dftMatrix2D_conjTranspose_mul_rowCirculant2D_mul (c a b))]
  exact Prod.forall

/-- Bordered 2D block-circulant matrix on `Unit ⊕ (Fin t × Fin L × Fin L)`. -/
def borderedBlockCirculant2D {t L : ℕ} (b : Fin t → ℂ)
    (c : Fin t → Fin t → Fin L → Fin L → ℂ) :
    Matrix (Unit ⊕ (Fin t × Fin L × Fin L)) (Unit ⊕ (Fin t × Fin L × Fin L)) ℂ :=
  Matrix.fromBlocks (1 : Matrix Unit Unit ℂ)
    (Matrix.of fun _ (j, _, _) ↦ b j) (Matrix.of fun (j, _, _) _ ↦ b j) (blockCirculant2D c)
theorem borderedBlockCirculant2D_def {t L : ℕ} (b : Fin t → ℂ)
    (c : Fin t → Fin t → Fin L → Fin L → ℂ) : borderedBlockCirculant2D b c =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) (Matrix.of fun _ (j, _, _) ↦ b j)
        (Matrix.of fun (j, _, _) _ ↦ b j) (blockCirculant2D c) := (rfl)

/-- Unitary 2D bordered DFT matrix `diag(1, I_t ⊗ P ⊗ P)`. -/
noncomputable def borderedDftUnitary2D (t L : ℕ) :
    Matrix (Unit ⊕ (Fin t × Fin L × Fin L)) (Unit ⊕ (Fin t × Fin L × Fin L)) ℂ :=
  Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 (blockDftUnitary2D t L)
theorem borderedDftUnitary2D_def (t L : ℕ) : borderedDftUnitary2D t L =
    Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 (blockDftUnitary2D t L) := (rfl)

/-- Diagonalized 2D bordered block-circulant matrix. -/
noncomputable def borderedDftDiag2D {t L : ℕ} [NeZero L] (b : Fin t → ℂ)
    (c : Fin t → Fin t → Fin L → Fin L → ℂ) :
    Matrix (Unit ⊕ (Fin t × Fin L × Fin L)) (Unit ⊕ (Fin t × Fin L × Fin L)) ℂ :=
  Matrix.fromBlocks (1 : Matrix Unit Unit ℂ)
    (Matrix.of fun _ (j, k₁, k₂) ↦ if (k₁, k₂) = (0, 0) then b j * (L : ℂ) else 0)
    (Matrix.of fun (j, k₁, k₂) _ ↦ if (k₁, k₂) = (0, 0) then b j * (L : ℂ) else 0)
    (blockDftDiag2D c)
theorem borderedDftDiag2D_def {t L : ℕ} [NeZero L] (b : Fin t → ℂ)
    (c : Fin t → Fin t → Fin L → Fin L → ℂ) : borderedDftDiag2D b c =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℂ)
        (Matrix.of fun _ (j, k₁, k₂) ↦ if (k₁, k₂) = (0, 0) then b j * (L : ℂ) else 0)
        (Matrix.of fun (j, k₁, k₂) _ ↦ if (k₁, k₂) = (0, 0) then b j * (L : ℂ) else 0)
        (blockDftDiag2D c) := (rfl)

/-- The `(0, 0)` bordered 2D frequency block of size `(1 + t) × (1 + t)`. -/
noncomputable def borderedDftZeroBlock2D {t L : ℕ} [NeZero L] (b : Fin t → ℂ)
    (c : Fin t → Fin t → Fin L → Fin L → ℂ) : Matrix (Unit ⊕ Fin t) (Unit ⊕ Fin t) ℂ :=
  Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) (Matrix.of fun _ j ↦ b j * (L : ℂ))
    (Matrix.of fun j _ ↦ b j * (L : ℂ)) (dftFreqBlock2D c 0 0)
theorem borderedDftZeroBlock2D_def {t L : ℕ} [NeZero L] (b : Fin t → ℂ)
    (c : Fin t → Fin t → Fin L → Fin L → ℂ) : borderedDftZeroBlock2D b c =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) (Matrix.of fun _ j ↦ b j * (L : ℂ))
        (Matrix.of fun j _ ↦ b j * (L : ℂ)) (dftFreqBlock2D c 0 0) := (rfl)

/-- Two-round 2D bordered DFT diagonalization `U_{2D}ᴴ * G_{2D} * U_{2D} = D_{2D}`. -/
theorem borderedDftUnitary2D_conjTranspose_mul_borderedBlockCirculant2D_mul {t L : ℕ} [NeZero L]
    (b : Fin t → ℂ) (c : Fin t → Fin t → Fin L → Fin L → ℂ) :
    (borderedDftUnitary2D t L)ᴴ * borderedBlockCirculant2D b c * borderedDftUnitary2D t L =
      borderedDftDiag2D b c :=
  conj_bordered_kronecker_id_block (Matrix.dftMatrix L ⊗ₖ Matrix.dftMatrix L) (0, 0) (L : ℂ)
    (by rw [dft2D_transpose]; exact dft2D_mulVec_const L) (dft2D_conj_mulVec_const L)
    b (fun a d ↦ rowCirculant2D (c a d)) (fun a d p ↦ dftEigenvalue2D (c a d) p.1 p.2)
    (fun a d ↦ dftMatrix2D_conjTranspose_mul_rowCirculant2D_mul (c a d))

/-- A bordered 2D block-circulant matrix is positive semidefinite iff the `(0, 0)` bordered block
and all `(k₁, k₂) ≠ (0, 0)` frequency blocks are positive semidefinite. -/
theorem posSemidef_borderedBlockCirculant2D_iff {t L : ℕ} [NeZero L]
    (b : Fin t → ℂ) (c : Fin t → Fin t → Fin L → Fin L → ℂ) :
    (borderedBlockCirculant2D b c).PosSemidef ↔
      (borderedDftZeroBlock2D b c).PosSemidef ∧
        ∀ k₁ k₂ : Fin L, (k₁, k₂) ≠ (0, 0) → (dftFreqBlock2D c k₁ k₂).PosSemidef := by
  rw [borderedBlockCirculant2D_def, blockCirculant2D_def, borderedDftZeroBlock2D_def,
    posSemidef_bordered_kronecker_block_iff
      (Matrix.dftMatrix L ⊗ₖ Matrix.dftMatrix L) (dft2D_unitary_mul L) (dft2D_conj_unitary_mul L)
      (0, 0) (L : ℂ) (by rw [dft2D_transpose]; exact dft2D_mulVec_const L)
      (dft2D_conj_mulVec_const L) b (fun a d ↦ rowCirculant2D (c a d))
      (fun a d p ↦ dftEigenvalue2D (c a d) p.1 p.2)
      (fun a d ↦ dftMatrix2D_conjTranspose_mul_rowCirculant2D_mul (c a d))]
  exact and_congr_right fun _ ↦ Prod.forall

/-- Conjugate symmetry in 2D: for real `a`, `dftEigenvalue2D a (-k₁) (-k₂)` is the complex
conjugate of `dftEigenvalue2D a k₁ k₂`. -/
theorem dftEigenvalue2D_neg_of_real {L : ℕ} [NeZero L] (a : Fin L → Fin L → ℝ) (k₁ k₂ : Fin L) :
    dftEigenvalue2D (fun r₁ r₂ ↦ (a r₁ r₂ : ℂ)) (-k₁) (-k₂) =
      star (dftEigenvalue2D (fun r₁ r₂ ↦ (a r₁ r₂ : ℂ)) k₁ k₂) := by
  rw [dftEigenvalue2D_def, dftEigenvalue_def, dftEigenvalue2D_def, dftEigenvalue_def, star_sum]
  exact Finset.sum_congr rfl fun r₁ _ ↦ by
    rw [star_mul', dftEigenvalue_neg_of_real (a r₁) k₂, exp_fin_neg r₁ k₁]

/-- Conjugate-symmetry halving in 2D (unbordered): for real 2D BCCB data, positive
semidefiniteness reduces to checking frequencies `(k₁, k₂)` with `2 * k₁.1 ≤ L`. -/
theorem posSemidef_blockCirculant2D_ofReal_iff_half {t L : ℕ} [NeZero L]
    (c : Fin t → Fin t → Fin L → Fin L → ℝ) :
    (blockCirculant2D (fun a b r₁ r₂ ↦ (c a b r₁ r₂ : ℂ))).PosSemidef ↔
      ∀ k₁ k₂ : Fin L, 2 * k₁.1 ≤ L →
        (dftFreqBlock2D (fun a b r₁ r₂ ↦ (c a b r₁ r₂ : ℂ)) k₁ k₂).PosSemidef := by
  rw [posSemidef_blockCirculant2D_iff]; refine ⟨fun h k₁ k₂ _ ↦ h k₁ k₂, fun h k₁ k₂ ↦ ?_⟩
  rcases halving_fin k₁ with hk₁ | hk₁
  · exact h k₁ k₂ hk₁
  · have hneg : dftFreqBlock2D (fun a b r₁ r₂ ↦ (c a b r₁ r₂ : ℂ)) (-k₁) (-k₂) =
        (dftFreqBlock2D (fun a b r₁ r₂ ↦ (c a b r₁ r₂ : ℂ)) k₁ k₂).map star := by
      ext a b; simp [dftEigenvalue2D_neg_of_real]
    have hpsd := h (-k₁) (-k₂) hk₁; rwa [hneg, posSemidef_map_star_iff] at hpsd

end DFTBlockDiagonalization

end Papers.arxiv_2604_01555
