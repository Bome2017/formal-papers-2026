module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunta Takahashi, Zhi Li, Beni Yoshida, "A
   No-Go Theorem for Order-Two Clifford Electric-Magnetic Duality", arXiv:2610.02097 (v2),
   https://arxiv.org/abs/2610.02097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_02097.ExplicitExchangeOrder

/-!
# Non-Clifford $\mathbb{Z}_2$ Realization of the $e$-$m$ Exchange (Proposition 2)

Constructs the spectral-projector phase operator `stabilizerPhaseOp` and the non-Clifford dressing
`nonCliffordDressing` (Sec. 3.4, L1434–1513, and `N = 2` L374), establishing:
- `stabilizerPhaseOp_eq_cssPermMat`: `∑_{a,b} ω^{-ab} Π_v(a) Π_p(b) = cssPermMat (1 - b_p a_vᵀ)`.
- `starProj_two_one`, `plaqProj_two_one`, `nonCliffordSiteMat_two_eq`, and
  `nonCliffordSiteMat_two_eq_stabilizers`: at `N = 2`, `\Pi_v(1) = (1 - A_v) / 2`,
  `\Pi_p(1) = (1 - B_p) / 2`, and the local dressing reduces to L374
  (`eq:z2-non-clifford-dressing`).
- `dressedUem_conj_starOp` / `dressedUem_conj_plaqOp`: `\widetilde{U}_{em} = U_{em} D_N` exchanges
  vertex and plaquette stabilizers identically to `explicitUem`.
- **Proposition 2** (`proposition_2_dressed_order_two`): `\widetilde{U}_{em}^2 \propto I` for all
  `Lx, Ly, N ≥ 1` (and `\widetilde{U}_{em} \not\propto I` for `Lx, N ≥ 2`, `Ly ≥ 1`).
-/

public section

namespace Papers.arxiv_2610_02097

open Matrix WeylHeisenberg

/-! ## 1. Common Spectral-Projector Identity: `stabilizerPhaseOp` as a CSS Permutation -/

section StabilizerPhaseOp

variable (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] [NeZero N]

/-- Transpose of an outer product `vecMulVec a b`. -/
theorem vecMulVec_transpose_eq {ι R : Type*} [CommRing R] (a b : ι → R) :
    (Matrix.vecMulVec a b)ᵀ = Matrix.vecMulVec b a := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

/-- Product of two outer products `vecMulVec a b * vecMulVec c d`. -/
theorem vecMulVec_mul_vecMulVec {ι R : Type*} [Fintype ι] [CommRing R] (a b c d : ι → R) :
    Matrix.vecMulVec a b * Matrix.vecMulVec c d = (b ⬝ᵥ c) • Matrix.vecMulVec a d := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Spectral-projector phase operator `∑_{a,b} ω^{-a b} Π_v(a) Π_p(b)` for a vertex `v` and
plaquette `p` (single-site factor of `K` at L1480–1482). -/
noncomputable def stabilizerPhaseOp (v p : Coord Lx Ly) :
    Matrix (Edge Lx Ly → ZMod N) (Edge Lx Ly → ZMod N) ℂ :=
  ∑ a : ZMod N, ∑ b : ZMod N,
    rootOfUnity (-(a * b)) • (starProj Lx Ly N v a * plaqProj Lx Ly N p b)

/-- Definitional formula for `stabilizerPhaseOp`. -/
theorem stabilizerPhaseOp_def (v p : Coord Lx Ly) :
    stabilizerPhaseOp Lx Ly N v p =
      ∑ a : ZMod N, ∑ b : ZMod N,
        rootOfUnity (-(a * b)) • (starProj Lx Ly N v a * plaqProj Lx Ly N p b) := by rfl

/-- Any two `stabilizerPhaseOp` matrices commute. -/
theorem commute_stabilizerPhaseOp (v₁ p₁ v₂ p₂ : Coord Lx Ly) :
    Commute (stabilizerPhaseOp Lx Ly N v₁ p₁) (stabilizerPhaseOp Lx Ly N v₂ p₂) := by
  rw [stabilizerPhaseOp_def, stabilizerPhaseOp_def]
  refine Commute.sum_left _ _ _ fun a₁ _ ↦ Commute.sum_left _ _ _ fun b₁ _ ↦
    Commute.sum_right _ _ _ fun a₂ _ ↦ Commute.sum_right _ _ _ fun b₂ _ ↦
      (((((commute_starProj_starProj Lx Ly N v₁ v₂ a₁ a₂).mul_right
          (commute_starProj_plaqProj Lx Ly N v₁ p₂ a₁ b₂)).mul_left
        (((commute_starProj_plaqProj Lx Ly N v₂ p₁ a₂ b₁).symm).mul_right
          (commute_plaqProj_plaqProj Lx Ly N p₁ p₂ b₁ b₂)))).smul_left _).smul_right _

/-- Exact computational-basis representation of `stabilizerPhaseOp v p`: it equals the CSS
permutation matrix `cssPermMat (1 - vecMulVec (plaqVec p) (starVec v))` sending
`|q⟩ ↦ |q - (b_pᵀ q) a_v⟩`. -/
theorem stabilizerPhaseOp_eq_cssPermMat (v p : Coord Lx Ly) :
    stabilizerPhaseOp Lx Ly N v p =
      cssPermMat (1 - Matrix.vecMulVec (plaqVec Lx Ly N p) (starVec Lx Ly N v)) := by
  have hsum : stabilizerPhaseOp Lx Ly N v p =
      ∑ b : ZMod N, starOp Lx Ly N v (-b) * plaqProj Lx Ly N p b := by
    rw [stabilizerPhaseOp_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← sum_rootOfUnity_smul_starProj, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [smul_mul_assoc, show -(a * b) = -b * a by ring]
  rw [hsum]
  ext q' q
  rw [Matrix.sum_apply, cssPermMat_apply]
  have hterm (b : ZMod N) : (starOp Lx Ly N v (-b) * plaqProj Lx Ly N p b) q' q =
      if ((G2 Lx Ly N)ᵀ *ᵥ q) p = b then
        (if q' = q + (-b) • starVec Lx Ly N v then (1 : ℂ) else 0)
      else 0 := by
    rw [Matrix.mul_apply]
    simp only [plaqProj_apply, mul_ite, mul_one, mul_zero]
    by_cases hb : ((G2 Lx Ly N)ᵀ *ᵥ q) p = b
    · simp only [hb, and_true, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, starOp_def,
        pauliZX_zero_left, quditX_apply]
    · simp only [hb, and_false, ↓reduceIte, Finset.sum_const_zero]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hvec : (1 - Matrix.vecMulVec (plaqVec Lx Ly N p) (starVec Lx Ly N v))ᵀ *ᵥ q =
      q + (-((G2 Lx Ly N)ᵀ *ᵥ q) p) • starVec Lx Ly N v := by
    ext e
    rw [Matrix.transpose_sub, Matrix.transpose_one, vecMulVec_transpose_eq, Matrix.sub_mulVec,
      Matrix.one_mulVec]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.vecMulVec_apply, neg_mul, sub_eq_add_neg, Matrix.transpose_apply, plaqVec_def,
      Finset.sum_mul]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hvec]

/-- General product of `stabilizerPhaseOp (f v) (g v)` over any `Finset S` is the CSS permutation
matrix `cssPermMat (1 - ∑ v ∈ S, vecMulVec (plaqVec (g v)) (starVec (f v)))`. -/
theorem noncommProd_stabilizerPhaseOp_pair (S : Finset (Coord Lx Ly))
    (f g : Coord Lx Ly → Coord Lx Ly) :
    S.noncommProd (fun v ↦ stabilizerPhaseOp Lx Ly N (f v) (g v))
        (fun u _ w _ _ ↦ commute_stabilizerPhaseOp Lx Ly N (f u) (g u) (f w) (g w)) =
      cssPermMat (1 - ∑ v ∈ S,
        Matrix.vecMulVec (plaqVec Lx Ly N (g v)) (starVec Lx Ly N (f v))) := by
  classical
  have horth (p₁ v₁ p₂ v₂ : Coord Lx Ly) :
      Matrix.vecMulVec (plaqVec Lx Ly N p₁) (starVec Lx Ly N v₁) *
        Matrix.vecMulVec (plaqVec Lx Ly N p₂) (starVec Lx Ly N v₂) = 0 := by
    rw [vecMulVec_mul_vecMulVec, dotProduct_comm, plaqVec_dotProduct_starVec Lx Ly N, zero_smul]
  induction S using Finset.induction_on with
  | empty =>
    have hemp : (∅ : Finset (Coord Lx Ly)).noncommProd
        (fun v ↦ stabilizerPhaseOp Lx Ly N (f v) (g v))
        (fun u _ w _ _ ↦ commute_stabilizerPhaseOp Lx Ly N (f u) (g u) (f w) (g w)) = 1 :=
      Finset.noncommProd_empty _ _
    rw [hemp]; simp
  | insert v S hv ih =>
    rw [Finset.noncommProd_insert_of_notMem S v _
        (fun u _ w _ _ ↦ commute_stabilizerPhaseOp Lx Ly N (f u) (g u) (f w) (g w)) hv,
      ih, stabilizerPhaseOp_eq_cssPermMat, cssPermMat_mul, Finset.sum_insert hv]
    congr 1
    set A := ∑ u ∈ S, Matrix.vecMulVec (plaqVec Lx Ly N (g u)) (starVec Lx Ly N (f u))
    set B := Matrix.vecMulVec (plaqVec Lx Ly N (g v)) (starVec Lx Ly N (f v))
    have hAB : A * B = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun u _ ↦ horth (g u) (f u) (g v) (f v)
    calc (1 - A) * (1 - B)
        = (1 - B) - (A - A * B) := by rw [sub_mul, one_mul, mul_sub, mul_one]
      _ = 1 - (B + A) := by rw [hAB, sub_zero, sub_sub, add_comm]

end StabilizerPhaseOp

/-! ## 2. Non-Clifford $\mathbb{Z}_2$ Realization (Proposition 2, Sec. 3.4, L1434–1513) -/

section NonCliffordDressing

/-- Dressing phase `φ(a, b) := exp(π i [-a b] / N)` (L1442). -/
noncomputable def nonCliffordPhi (N : ℕ) (a b : ZMod N) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (((-(a * b) : ZMod N).val : ℕ) : ℂ) / (N : ℂ))

/-- Definitional formula for `nonCliffordPhi`. -/
theorem nonCliffordPhi_def (N : ℕ) (a b : ZMod N) :
    nonCliffordPhi N a b =
      Complex.exp (Real.pi * Complex.I * (((-(a * b) : ZMod N).val : ℕ) : ℂ) / (N : ℂ)) := by rfl

/-- Unit modulus of `nonCliffordPhi`. -/
theorem norm_nonCliffordPhi (N : ℕ) (a b : ZMod N) : ‖nonCliffordPhi N a b‖ = 1 := by
  rw [nonCliffordPhi_def,
    show Real.pi * Complex.I * (((-(a * b) : ZMod N).val : ℕ) : ℂ) / (N : ℂ) =
      ((Real.pi * (((-(a * b) : ZMod N).val : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Conjugate product `star (nonCliffordPhi N a b) * nonCliffordPhi N a b = 1`. -/
theorem star_mul_nonCliffordPhi (N : ℕ) (a b : ZMod N) :
    star (nonCliffordPhi N a b) * nonCliffordPhi N a b = 1 := by
  rw [nonCliffordPhi_def, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have h0 : (starRingEnd ℂ) (Real.pi * Complex.I * (((-(a * b) : ZMod N).val : ℕ) : ℂ) / (N : ℂ)) +
      Real.pi * Complex.I * (((-(a * b) : ZMod N).val : ℕ) : ℂ) / (N : ℂ) = 0 := by
    simp; ring
  rw [h0, Complex.exp_zero]

/-- Key functional identity `φ(a, b) φ(-b, -a) = ω^{-a b}` (L1454). -/
theorem nonCliffordPhi_mul_swap (N : ℕ) (a b : ZMod N) :
    nonCliffordPhi N a b * nonCliffordPhi N (-b) (-a) = rootOfUnity (-(a * b)) := by
  rw [nonCliffordPhi_def, nonCliffordPhi_def, rootOfUnity_def, ← Complex.exp_add,
    show -(-b * -a) = -(a * b) by ring]
  congr 1; ring

variable (Lx Ly N : ℕ) [NeZero Lx] [NeZero Ly] [NeZero N]

/-- Local non-Clifford dressing matrix at site `v`: `∑_{a,b} φ(a,b) Π_v(a) Π_{p(v)}(b)`
(L1436–1438). -/
noncomputable def nonCliffordSiteMat (v : Coord Lx Ly) :
    Matrix (Edge Lx Ly → ZMod N) (Edge Lx Ly → ZMod N) ℂ :=
  ∑ a : ZMod N, ∑ b : ZMod N,
    nonCliffordPhi N a b • (starProj Lx Ly N v a * plaqProj Lx Ly N v b)

/-- Definitional formula for `nonCliffordSiteMat`. -/
theorem nonCliffordSiteMat_def (v : Coord Lx Ly) :
    nonCliffordSiteMat Lx Ly N v =
      ∑ a : ZMod N, ∑ b : ZMod N,
        nonCliffordPhi N a b • (starProj Lx Ly N v a * plaqProj Lx Ly N v b) := by rfl

/-- `nonCliffordSiteMat` is unitary. -/
theorem nonCliffordSiteMat_mem_unitaryGroup (v : Coord Lx Ly) :
    nonCliffordSiteMat Lx Ly N v ∈ Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose, nonCliffordSiteMat_def,
    conjTranspose_sum]
  simp_rw [conjTranspose_sum, conjTranspose_smul, conjTranspose_mul, starProj_conjTranspose,
    plaqProj_conjTranspose, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    smul_smul]
  have hterm (a₁ b₁ a₂ b₂ : ZMod N) :
      (plaqProj Lx Ly N v b₁ * starProj Lx Ly N v a₁) *
        (starProj Lx Ly N v a₂ * plaqProj Lx Ly N v b₂) =
      if a₁ = a₂ ∧ b₁ = b₂ then starProj Lx Ly N v a₁ * plaqProj Lx Ly N v b₁ else 0 := by
    have hmul : (plaqProj Lx Ly N v b₁ * starProj Lx Ly N v a₁) *
        (starProj Lx Ly N v a₂ * plaqProj Lx Ly N v b₂) =
        (starProj Lx Ly N v a₁ * starProj Lx Ly N v a₂) *
          (plaqProj Lx Ly N v b₁ * plaqProj Lx Ly N v b₂) := by
      calc (plaqProj Lx Ly N v b₁ * starProj Lx Ly N v a₁) *
              (starProj Lx Ly N v a₂ * plaqProj Lx Ly N v b₂)
          = (starProj Lx Ly N v a₁ * plaqProj Lx Ly N v b₁) *
              (starProj Lx Ly N v a₂ * plaqProj Lx Ly N v b₂) := by
            rw [(commute_starProj_plaqProj Lx Ly N v v a₁ b₁).eq]
        _ = starProj Lx Ly N v a₁ * (plaqProj Lx Ly N v b₁ * starProj Lx Ly N v a₂) *
              plaqProj Lx Ly N v b₂ := by simp only [Matrix.mul_assoc]
        _ = starProj Lx Ly N v a₁ * (starProj Lx Ly N v a₂ * plaqProj Lx Ly N v b₁) *
              plaqProj Lx Ly N v b₂ := by
            rw [(commute_starProj_plaqProj Lx Ly N v v a₂ b₁).eq.symm]
        _ = (starProj Lx Ly N v a₁ * starProj Lx Ly N v a₂) *
              (plaqProj Lx Ly N v b₁ * plaqProj Lx Ly N v b₂) := by simp only [Matrix.mul_assoc]
    rw [hmul, starProj_mul_starProj, plaqProj_mul_plaqProj]
    split_ifs <;> simp_all
  simp_rw [hterm]
  have hcollapse (a₁ b₁ : ZMod N) :
      (∑ a₂ : ZMod N, ∑ b₂ : ZMod N,
        (star (nonCliffordPhi N a₁ b₁) * nonCliffordPhi N a₂ b₂) •
          if a₁ = a₂ ∧ b₁ = b₂ then starProj Lx Ly N v a₁ * plaqProj Lx Ly N v b₁ else 0) =
      starProj Lx Ly N v a₁ * plaqProj Lx Ly N v b₁ := by
    rw [Finset.sum_eq_single a₁]
    · rw [Finset.sum_eq_single b₁]
      · simp only [and_self, ↓reduceIte]
        rw [star_mul_nonCliffordPhi, one_smul]
      · intro b₂ _ hb; simp [hb.symm]
      · simp
    · intro a₂ _ ha; exact Finset.sum_eq_zero fun b₂ _ ↦ by simp [ha.symm]
    · simp
  simp_rw [hcollapse, ← Finset.mul_sum, sum_plaqProj_eq_one, Matrix.mul_one, sum_starProj_eq_one]

/-- Unitary local non-Clifford dressing at site `v`. -/
noncomputable def nonCliffordSiteUnitary (v : Coord Lx Ly) :
    Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ :=
  ⟨nonCliffordSiteMat Lx Ly N v, nonCliffordSiteMat_mem_unitaryGroup Lx Ly N v⟩

/-- Pairwise commutativity of `nonCliffordSiteUnitary`. -/
theorem commute_nonCliffordSiteUnitary (v₁ v₂ : Coord Lx Ly) :
    Commute (nonCliffordSiteUnitary Lx Ly N v₁) (nonCliffordSiteUnitary Lx Ly N v₂) := by
  apply Subtype.ext
  change nonCliffordSiteMat Lx Ly N v₁ * nonCliffordSiteMat Lx Ly N v₂ =
    nonCliffordSiteMat Lx Ly N v₂ * nonCliffordSiteMat Lx Ly N v₁
  rw [nonCliffordSiteMat_def, nonCliffordSiteMat_def]
  exact Commute.sum_left _ _ _ fun a₁ _ ↦ Commute.sum_left _ _ _ fun b₁ _ ↦
    Commute.sum_right _ _ _ fun a₂ _ ↦ Commute.sum_right _ _ _ fun b₂ _ ↦
      (((((commute_starProj_starProj Lx Ly N v₁ v₂ a₁ a₂).mul_right
          (commute_starProj_plaqProj Lx Ly N v₁ v₂ a₁ b₂)).mul_left
        (((commute_starProj_plaqProj Lx Ly N v₂ v₁ a₂ b₁).symm).mul_right
          (commute_plaqProj_plaqProj Lx Ly N v₁ v₂ b₁ b₂)))).smul_left _).smul_right _

/-- Global non-Clifford dressing `D_N := ∏_v ∑_{a,b} φ(a,b) Π_v(a) Π_{p(v)}(b)` (L1436–1438). -/
noncomputable def nonCliffordDressing :
    Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ :=
  Finset.univ.noncommProd (nonCliffordSiteUnitary Lx Ly N)
    fun u _ w _ _ ↦ commute_nonCliffordSiteUnitary Lx Ly N u w

/-- Definitional formula for `nonCliffordDressing`. -/
theorem nonCliffordDressing_def :
    nonCliffordDressing Lx Ly N =
      Finset.univ.noncommProd (nonCliffordSiteUnitary Lx Ly N)
        (fun u _ w _ _ ↦ commute_nonCliffordSiteUnitary Lx Ly N u w) := by rfl

/-- Non-Clifford dressed $e$-$m$ exchange unitary `\widetilde{U}_{em} := U_{em} D_N` (L1434). -/
noncomputable def dressedUem :
    Matrix.unitaryGroup (Edge Lx Ly → ZMod N) ℂ :=
  explicitUem Lx Ly N * nonCliffordDressing Lx Ly N

/-- Definitional formula for `dressedUem`. -/
theorem dressedUem_def :
    dressedUem Lx Ly N = explicitUem Lx Ly N * nonCliffordDressing Lx Ly N := by rfl

private lemma rootOfUnity_two_one : rootOfUnity (1 : ZMod 2) = -1 := by
  rw [rootOfUnity_def, show ((1 : ZMod 2).val : ℕ) = 1 from rfl,
    show 2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ) = Real.pi * Complex.I by
      push_cast; ring,
    Complex.exp_pi_mul_I]

/-- At `N = 2`, the vertex spectral projector `\Pi_v(1)` (L1444) equals `(1 - A_v) / 2`
matching Eq. `eq:z2-non-clifford-dressing` (L374). -/
theorem starProj_two_one (v : Coord Lx Ly) :
    starProj Lx Ly 2 v 1 = (2 : ℂ)⁻¹ • (1 - starOp Lx Ly 2 v 1) := by
  have hsum2 (f : ZMod 2 → Matrix (Edge Lx Ly → ZMod 2) (Edge Lx Ly → ZMod 2) ℂ) :
      ∑ x : ZMod 2, f x = f 0 + f 1 := Fin.sum_univ_two f
  have h0 : (-1 : ZMod 2) * 0 = 0 := mul_zero _
  have h1 : (-1 : ZMod 2) * 1 = 1 := rfl
  rw [starProj_def, hsum2, h0, h1, rootOfUnity_zero, rootOfUnity_two_one, starOp_zero,
    one_smul, neg_one_smul, sub_eq_add_neg, show ((2 : ℕ) : ℂ) = 2 by norm_num]

/-- At `N = 2`, the plaquette spectral projector `\Pi_p(1)` (L1447) equals `(1 - B_p) / 2`
matching Eq. `eq:z2-non-clifford-dressing` (L374). -/
theorem plaqProj_two_one (p : Coord Lx Ly) :
    plaqProj Lx Ly 2 p 1 = (2 : ℂ)⁻¹ • (1 - plaqOp Lx Ly 2 p 1) := by
  have hsum2 (f : ZMod 2 → Matrix (Edge Lx Ly → ZMod 2) (Edge Lx Ly → ZMod 2) ℂ) :
      ∑ x : ZMod 2, f x = f 0 + f 1 := Fin.sum_univ_two f
  have h0 : (-1 : ZMod 2) * 0 = 0 := mul_zero _
  have h1 : (-1 : ZMod 2) * 1 = 1 := rfl
  rw [plaqProj_def, hsum2, h0, h1, rootOfUnity_zero, rootOfUnity_two_one, plaqOp_zero,
    one_smul, neg_one_smul, sub_eq_add_neg, show ((2 : ℕ) : ℂ) = 2 by norm_num]

/-- At `N = 2`, the local dressing reduces to `1 + (i - 1) Π_v(1) Π_{p(v)}(1)`, matching
`i^{((1 - A_v)/2)((1 - B_{p(v)})/2)}` (L374, `eq:z2-non-clifford-dressing`; L1456–1457). -/
theorem nonCliffordSiteMat_two_eq (v : Coord Lx Ly) :
    nonCliffordSiteMat Lx Ly 2 v =
      1 + (Complex.I - 1) • (starProj Lx Ly 2 v 1 * plaqProj Lx Ly 2 v 1) := by
  have hphi00 : nonCliffordPhi 2 0 0 = 1 := by simp [nonCliffordPhi_def]
  have hphi01 : nonCliffordPhi 2 0 1 = 1 := by simp [nonCliffordPhi_def]
  have hphi10 : nonCliffordPhi 2 1 0 = 1 := by simp [nonCliffordPhi_def]
  have hphi11 : nonCliffordPhi 2 1 1 = Complex.I := by
    rw [nonCliffordPhi_def, show (-(1 * 1) : ZMod 2).val = 1 from rfl,
      show Real.pi * Complex.I * ((1 : ℕ) : ℂ) / ((2 : ℕ) : ℂ) = Real.pi / 2 * Complex.I by
        push_cast; ring,
      Complex.exp_pi_div_two_mul_I]
  have hsum2 (f : ZMod 2 → Matrix (Edge Lx Ly → ZMod 2) (Edge Lx Ly → ZMod 2) ℂ) :
      ∑ x : ZMod 2, f x = f 0 + f 1 := Fin.sum_univ_two f
  have hA : starProj Lx Ly 2 v 0 + starProj Lx Ly 2 v 1 = 1 := by
    rw [← hsum2 (fun a ↦ starProj Lx Ly 2 v a)]; exact sum_starProj_eq_one Lx Ly 2 v
  have hB : plaqProj Lx Ly 2 v 0 + plaqProj Lx Ly 2 v 1 = 1 := by
    rw [← hsum2 (fun b ↦ plaqProj Lx Ly 2 v b)]; exact sum_plaqProj_eq_one Lx Ly 2 v
  have h1 : (1 : Matrix (Edge Lx Ly → ZMod 2) (Edge Lx Ly → ZMod 2) ℂ) =
      starProj Lx Ly 2 v 0 * plaqProj Lx Ly 2 v 0 +
      starProj Lx Ly 2 v 0 * plaqProj Lx Ly 2 v 1 +
      starProj Lx Ly 2 v 1 * plaqProj Lx Ly 2 v 0 +
      starProj Lx Ly 2 v 1 * plaqProj Lx Ly 2 v 1 := by
    calc (1 : Matrix _ _ ℂ) = (starProj Lx Ly 2 v 0 + starProj Lx Ly 2 v 1) *
            (plaqProj Lx Ly 2 v 0 + plaqProj Lx Ly 2 v 1) := by rw [hA, hB, Matrix.one_mul]
      _ = _ := by rw [add_mul, mul_add, mul_add]; abel
  rw [nonCliffordSiteMat_def, hsum2, hsum2, hsum2, hphi00, hphi01, hphi10, hphi11, h1,
    one_smul, one_smul, one_smul, sub_smul, one_smul]
  abel

/-- At `N = 2`, the local dressing equals `1 + (i - 1) ((1 - A_v) / 2) ((1 - B_{p(v)}) / 2)`,
realizing `i^{((1 - A_v)/2)((1 - B_{p(v)})/2)}` directly in terms of the stabilizers `starOp`
and `plaqOp` (L374, `eq:z2-non-clifford-dressing`; L1456–1457). -/
theorem nonCliffordSiteMat_two_eq_stabilizers (v : Coord Lx Ly) :
    nonCliffordSiteMat Lx Ly 2 v =
      1 + (Complex.I - 1) •
        (((2 : ℂ)⁻¹ • (1 - starOp Lx Ly 2 v 1)) *
          ((2 : ℂ)⁻¹ • (1 - plaqOp Lx Ly 2 v 1))) := by
  rw [nonCliffordSiteMat_two_eq, starProj_two_one, plaqProj_two_one]

private lemma commute_starOp_starProj (v w : Coord Lx Ly) (k a : ZMod N) :
    Commute (starOp Lx Ly N v k) (starProj Lx Ly N w a) := by
  rw [starProj_def]
  exact (Commute.sum_right _ _ _ fun r _ ↦
    (commute_starOp_starOp Lx Ly N v w k r).smul_right _).smul_right _

private lemma commute_starOp_plaqProj (v p : Coord Lx Ly) (k b : ZMod N) :
    Commute (starOp Lx Ly N v k) (plaqProj Lx Ly N p b) := by
  rw [plaqProj_def]
  exact (Commute.sum_right _ _ _ fun s _ ↦
    (commute_starOp_plaqOp Lx Ly N v p k s).smul_right _).smul_right _

private lemma commute_plaqOp_starProj (p v : Coord Lx Ly) (k a : ZMod N) :
    Commute (plaqOp Lx Ly N p k) (starProj Lx Ly N v a) := by
  rw [starProj_def]
  exact (Commute.sum_right _ _ _ fun r _ ↦
    ((commute_starOp_plaqOp Lx Ly N v p r k).symm).smul_right _).smul_right _

private lemma commute_plaqOp_plaqProj (p q : Coord Lx Ly) (k b : ZMod N) :
    Commute (plaqOp Lx Ly N p k) (plaqProj Lx Ly N q b) := by
  rw [plaqProj_def]
  exact (Commute.sum_right _ _ _ fun s _ ↦
    (commute_plaqOp_plaqOp Lx Ly N p q k s).smul_right _).smul_right _

/-- `nonCliffordDressing` commutes with every vertex stabilizer `starOp w k`. -/
theorem commute_nonCliffordDressing_starOp (w : Coord Lx Ly) (k : ZMod N) :
    Commute (nonCliffordDressing Lx Ly N).1 (starOp Lx Ly N w k) := by
  rw [nonCliffordDressing_def]
  have hsite (v : Coord Lx Ly) : Commute (nonCliffordSiteMat Lx Ly N v) (starOp Lx Ly N w k) := by
    rw [nonCliffordSiteMat_def]
    exact Commute.sum_left _ _ _ fun a _ ↦ Commute.sum_left _ _ _ fun b _ ↦
      (((commute_starOp_starProj Lx Ly N w v k a).symm).mul_left
        ((commute_starOp_plaqProj Lx Ly N w v k b).symm)).smul_left _
  classical
  have hgen (S : Finset (Coord Lx Ly)) :
      Commute (S.noncommProd (nonCliffordSiteUnitary Lx Ly N)
        fun u _ v _ _ ↦ commute_nonCliffordSiteUnitary Lx Ly N u v).1 (starOp Lx Ly N w k) := by
    induction S using Finset.induction_on with
    | empty =>
      have hemp : (∅ : Finset (Coord Lx Ly)).noncommProd (nonCliffordSiteUnitary Lx Ly N)
          (fun u _ v _ _ ↦ commute_nonCliffordSiteUnitary Lx Ly N u v) = 1 :=
        Finset.noncommProd_empty _ _
      rw [hemp]; simp [Commute.one_left]
    | insert v S hv ih =>
      rw [Finset.noncommProd_insert_of_notMem S v _
        (fun u _ w _ _ ↦ commute_nonCliffordSiteUnitary Lx Ly N u w) hv, Submonoid.coe_mul]
      exact (hsite v).mul_left ih
  exact hgen Finset.univ

/-- `nonCliffordDressing` commutes with every plaquette stabilizer `plaqOp p k`. -/
theorem commute_nonCliffordDressing_plaqOp (p : Coord Lx Ly) (k : ZMod N) :
    Commute (nonCliffordDressing Lx Ly N).1 (plaqOp Lx Ly N p k) := by
  rw [nonCliffordDressing_def]
  have hsite (v : Coord Lx Ly) : Commute (nonCliffordSiteMat Lx Ly N v) (plaqOp Lx Ly N p k) := by
    rw [nonCliffordSiteMat_def]
    exact Commute.sum_left _ _ _ fun a _ ↦ Commute.sum_left _ _ _ fun b _ ↦
      (((commute_plaqOp_starProj Lx Ly N p v k a).symm).mul_left
        ((commute_plaqOp_plaqProj Lx Ly N p v k b).symm)).smul_left _
  classical
  have hgen (S : Finset (Coord Lx Ly)) :
      Commute (S.noncommProd (nonCliffordSiteUnitary Lx Ly N)
        fun u _ v _ _ ↦ commute_nonCliffordSiteUnitary Lx Ly N u v).1 (plaqOp Lx Ly N p k) := by
    induction S using Finset.induction_on with
    | empty =>
      have hemp : (∅ : Finset (Coord Lx Ly)).noncommProd (nonCliffordSiteUnitary Lx Ly N)
          (fun u _ v _ _ ↦ commute_nonCliffordSiteUnitary Lx Ly N u v) = 1 :=
        Finset.noncommProd_empty _ _
      rw [hemp]; simp [Commute.one_left]
    | insert v S hv ih =>
      rw [Finset.noncommProd_insert_of_notMem S v _
        (fun u _ w _ _ ↦ commute_nonCliffordSiteUnitary Lx Ly N u w) hv, Submonoid.coe_mul]
      exact (hsite v).mul_left ih
  exact hgen Finset.univ

/-- `dressedUem` exchanges vertex and plaquette stabilizers identically to `explicitUem`. -/
theorem dressedUem_conj_starOp (v : Coord Lx Ly) :
    (dressedUem Lx Ly N).1 * starOp Lx Ly N v 1 * (dressedUem Lx Ly N).1ᴴ =
      plaqOp Lx Ly N v (-1) := by
  rw [dressedUem_def, Submonoid.coe_mul, conjTranspose_mul]
  have hD : (nonCliffordDressing Lx Ly N).1 * starOp Lx Ly N v 1 *
      (nonCliffordDressing Lx Ly N).1ᴴ = starOp Lx Ly N v 1 := by
    rw [(commute_nonCliffordDressing_starOp Lx Ly N v 1).eq, Matrix.mul_assoc]
    have hu : (nonCliffordDressing Lx Ly N).1 * (nonCliffordDressing Lx Ly N).1ᴴ = 1 := by
      rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.mp (nonCliffordDressing Lx Ly N).2
    rw [hu, Matrix.mul_one]
  calc ((explicitUem Lx Ly N).1 * (nonCliffordDressing Lx Ly N).1) * starOp Lx Ly N v 1 *
          ((nonCliffordDressing Lx Ly N).1ᴴ * (explicitUem Lx Ly N).1ᴴ)
      = (explicitUem Lx Ly N).1 * ((nonCliffordDressing Lx Ly N).1 * starOp Lx Ly N v 1 *
          (nonCliffordDressing Lx Ly N).1ᴴ) * (explicitUem Lx Ly N).1ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = plaqOp Lx Ly N v (-1) := by rw [hD, explicitUem_conj_starOp]

/-- `dressedUem` exchanges plaquette and vertex stabilizers identically to `explicitUem`. -/
theorem dressedUem_conj_plaqOp (v : Coord Lx Ly) :
    (dressedUem Lx Ly N).1 * plaqOp Lx Ly N v (-1) * (dressedUem Lx Ly N).1ᴴ =
      starOp Lx Ly N v 1 := by
  rw [dressedUem_def, Submonoid.coe_mul, conjTranspose_mul]
  have hD : (nonCliffordDressing Lx Ly N).1 * plaqOp Lx Ly N v (-1) *
      (nonCliffordDressing Lx Ly N).1ᴴ = plaqOp Lx Ly N v (-1) := by
    rw [(commute_nonCliffordDressing_plaqOp Lx Ly N v (-1)).eq, Matrix.mul_assoc]
    have hu : (nonCliffordDressing Lx Ly N).1 * (nonCliffordDressing Lx Ly N).1ᴴ = 1 := by
      rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.mp (nonCliffordDressing Lx Ly N).2
    rw [hu, Matrix.mul_one]
  calc ((explicitUem Lx Ly N).1 * (nonCliffordDressing Lx Ly N).1) * plaqOp Lx Ly N v (-1) *
          ((nonCliffordDressing Lx Ly N).1ᴴ * (explicitUem Lx Ly N).1ᴴ)
      = (explicitUem Lx Ly N).1 * ((nonCliffordDressing Lx Ly N).1 * plaqOp Lx Ly N v (-1) *
          (nonCliffordDressing Lx Ly N).1ᴴ) * (explicitUem Lx Ly N).1ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = starOp Lx Ly N v 1 := by rw [hD, explicitUem_conj_plaqOp]

private lemma explicitUem_conj_starProj (v : Coord Lx Ly) (a : ZMod N) :
    (explicitUem Lx Ly N).1 * starProj Lx Ly N v a * (explicitUem Lx Ly N).1ᴴ =
      plaqProj Lx Ly N v (-a) := by
  rw [starProj_def, plaqProj_def, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun r ↦ ?_
  rw [mul_smul_comm, smul_mul_assoc, ← starFamily_single, explicitUem_conj_starFamily,
    plaqFamily_single]
  simp only [Equiv.neg_apply]
  congr 2; ring

private lemma explicitUem_conj_plaqProj (v : Coord Lx Ly) (b : ZMod N) :
    (explicitUem Lx Ly N).1 * plaqProj Lx Ly N v b * (explicitUem Lx Ly N).1ᴴ =
      starProj Lx Ly N v (-b) := by
  rw [plaqProj_def, starProj_def, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun s ↦ ?_
  have hps : plaqOp Lx Ly N v s = plaqFamily Lx Ly N (Pi.single v (-s)) := by
    rw [plaqFamily_single, neg_neg]
  rw [mul_smul_comm, smul_mul_assoc, hps, explicitUem_conj_plaqFamily, starFamily_single]
  simp only [Equiv.neg_apply]
  congr 2; ring

private lemma explicitUem_conj_nonCliffordSiteMat (v : Coord Lx Ly) :
    (explicitUem Lx Ly N).1 * nonCliffordSiteMat Lx Ly N v * (explicitUem Lx Ly N).1ᴴ =
      ∑ a : ZMod N, ∑ b : ZMod N,
        nonCliffordPhi N (-b) (-a) • (starProj Lx Ly N v a * plaqProj Lx Ly N v b) := by
  have hu : (explicitUem Lx Ly N).1ᴴ * (explicitUem Lx Ly N).1 = 1 := by
    rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp (explicitUem Lx Ly N).2
  rw [nonCliffordSiteMat_def, Finset.mul_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  have hmul (a b : ZMod N) :
      (explicitUem Lx Ly N).1 * (starProj Lx Ly N v a * plaqProj Lx Ly N v b) *
        (explicitUem Lx Ly N).1ᴴ =
      starProj Lx Ly N v (-b) * plaqProj Lx Ly N v (-a) := by
    calc (explicitUem Lx Ly N).1 * (starProj Lx Ly N v a * plaqProj Lx Ly N v b) *
            (explicitUem Lx Ly N).1ᴴ
        = ((explicitUem Lx Ly N).1 * starProj Lx Ly N v a * (explicitUem Lx Ly N).1ᴴ) *
          ((explicitUem Lx Ly N).1 * plaqProj Lx Ly N v b * (explicitUem Lx Ly N).1ᴴ) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (explicitUem Lx Ly N).1ᴴ (explicitUem Lx Ly N).1, hu,
            Matrix.one_mul]
      _ = plaqProj Lx Ly N v (-a) * starProj Lx Ly N v (-b) := by
          rw [explicitUem_conj_starProj, explicitUem_conj_plaqProj]
      _ = starProj Lx Ly N v (-b) * plaqProj Lx Ly N v (-a) :=
          (commute_starProj_plaqProj Lx Ly N v v (-b) (-a)).eq.symm
  simp_rw [hmul]
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun b ↦ ?_
  refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun a ↦ ?_
  simp

private lemma conj_nonCliffordSiteMat_mul_self (v : Coord Lx Ly) :
    ((explicitUem Lx Ly N).1 * nonCliffordSiteMat Lx Ly N v * (explicitUem Lx Ly N).1ᴴ) *
      nonCliffordSiteMat Lx Ly N v = stabilizerPhaseOp Lx Ly N v v := by
  rw [explicitUem_conj_nonCliffordSiteMat, nonCliffordSiteMat_def, stabilizerPhaseOp_def,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single a₁]
  · rw [Finset.mul_sum, Finset.sum_eq_single b₁]
    · rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (nonCliffordPhi N (-b₁) (-a₁)),
        nonCliffordPhi_mul_swap]
      congr 1
      calc (starProj Lx Ly N v a₁ * plaqProj Lx Ly N v b₁) *
              (starProj Lx Ly N v a₁ * plaqProj Lx Ly N v b₁)
          = (starProj Lx Ly N v a₁ * starProj Lx Ly N v a₁) *
              (plaqProj Lx Ly N v b₁ * plaqProj Lx Ly N v b₁) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (plaqProj Lx Ly N v b₁) (starProj Lx Ly N v a₁),
              (commute_starProj_plaqProj Lx Ly N v v a₁ b₁).eq.symm, Matrix.mul_assoc]
        _ = starProj Lx Ly N v a₁ * plaqProj Lx Ly N v b₁ := by
            rw [starProj_mul_starProj, plaqProj_mul_plaqProj]; simp
    · intro b₂ _ hb
      rw [smul_mul_assoc, mul_smul_comm]
      have h0 : (starProj Lx Ly N v a₁ * plaqProj Lx Ly N v b₁) *
          (starProj Lx Ly N v a₁ * plaqProj Lx Ly N v b₂) = 0 := by
        calc (starProj Lx Ly N v a₁ * plaqProj Lx Ly N v b₁) *
                (starProj Lx Ly N v a₁ * plaqProj Lx Ly N v b₂)
            = (starProj Lx Ly N v a₁ * starProj Lx Ly N v a₁) *
                (plaqProj Lx Ly N v b₁ * plaqProj Lx Ly N v b₂) := by
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (plaqProj Lx Ly N v b₁) (starProj Lx Ly N v a₁),
                (commute_starProj_plaqProj Lx Ly N v v a₁ b₁).eq.symm, Matrix.mul_assoc]
          _ = 0 := by rw [plaqProj_mul_plaqProj]; simp [hb.symm]
      rw [h0, smul_zero, smul_zero]
    · simp
  · intro a₂ _ ha
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun b₂ _ ↦ ?_
    rw [smul_mul_assoc, mul_smul_comm]
    have h0 : (starProj Lx Ly N v a₁ * plaqProj Lx Ly N v b₁) *
        (starProj Lx Ly N v a₂ * plaqProj Lx Ly N v b₂) = 0 := by
      calc (starProj Lx Ly N v a₁ * plaqProj Lx Ly N v b₁) *
              (starProj Lx Ly N v a₂ * plaqProj Lx Ly N v b₂)
          = (starProj Lx Ly N v a₁ * starProj Lx Ly N v a₂) *
              (plaqProj Lx Ly N v b₁ * plaqProj Lx Ly N v b₂) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (plaqProj Lx Ly N v b₁) (starProj Lx Ly N v a₂),
              (commute_starProj_plaqProj Lx Ly N v v a₂ b₁).eq.symm, Matrix.mul_assoc]
        _ = 0 := by rw [starProj_mul_starProj]; simp [ha.symm]
    rw [h0, smul_zero, smul_zero]
  · simp

/-- Exact identity `(U_{em} D_N U_{em}^\dagger) D_N = cssPermMat (1 - G2 G1ᵀ)` (L1476). -/
theorem explicitUem_conj_nonCliffordDressing_mul_self :
    ((explicitUem Lx Ly N).1 * (nonCliffordDressing Lx Ly N).1 * (explicitUem Lx Ly N).1ᴴ) *
      (nonCliffordDressing Lx Ly N).1 =
      cssPermMat (1 - G2 Lx Ly N * (G1 Lx Ly N)ᵀ) := by
  have hu : (explicitUem Lx Ly N).1ᴴ * (explicitUem Lx Ly N).1 = 1 := by
    rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp (explicitUem Lx Ly N).2
  have hu' : (explicitUem Lx Ly N).1 * (explicitUem Lx Ly N).1ᴴ = 1 := by
    rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.mp (explicitUem Lx Ly N).2
  have hcomm_conj (u v : Coord Lx Ly) :
      Commute ((explicitUem Lx Ly N).1 * nonCliffordSiteMat Lx Ly N u * (explicitUem Lx Ly N).1ᴴ)
        (nonCliffordSiteMat Lx Ly N v) := by
    rw [explicitUem_conj_nonCliffordSiteMat, nonCliffordSiteMat_def]
    exact Commute.sum_left _ _ _ fun a₁ _ ↦ Commute.sum_left _ _ _ fun b₁ _ ↦
      Commute.sum_right _ _ _ fun a₂ _ ↦ Commute.sum_right _ _ _ fun b₂ _ ↦
        (((((commute_starProj_starProj Lx Ly N u v a₁ a₂).mul_right
            (commute_starProj_plaqProj Lx Ly N u v a₁ b₂)).mul_left
          (((commute_starProj_plaqProj Lx Ly N v u a₂ b₁).symm).mul_right
            (commute_plaqProj_plaqProj Lx Ly N u v b₁ b₂)))).smul_left _).smul_right _
  classical
  have hcommS (T : Finset (Coord Lx Ly)) (v : Coord Lx Ly) : Commute
      ((explicitUem Lx Ly N).1 *
        (T.noncommProd (nonCliffordSiteUnitary Lx Ly N)
          fun u _ w _ _ ↦ commute_nonCliffordSiteUnitary Lx Ly N u w).1 *
        (explicitUem Lx Ly N).1ᴴ)
      (nonCliffordSiteMat Lx Ly N v) := by
    induction T using Finset.induction_on with
    | empty =>
      have hemp : (∅ : Finset (Coord Lx Ly)).noncommProd (nonCliffordSiteUnitary Lx Ly N)
          (fun u _ w _ _ ↦ commute_nonCliffordSiteUnitary Lx Ly N u w) = 1 :=
        Finset.noncommProd_empty _ _
      rw [hemp]; simp [hu', Commute.one_left]
    | insert u T huT ihT =>
      rw [Finset.noncommProd_insert_of_notMem T u _
        (fun a _ b _ _ ↦ commute_nonCliffordSiteUnitary Lx Ly N a b) huT, Submonoid.coe_mul]
      change Commute ((explicitUem Lx Ly N).1 * (nonCliffordSiteMat Lx Ly N u *
          (T.noncommProd (nonCliffordSiteUnitary Lx Ly N)
            fun a _ b _ _ ↦ commute_nonCliffordSiteUnitary Lx Ly N a b).1) *
          (explicitUem Lx Ly N).1ᴴ) (nonCliffordSiteMat Lx Ly N v)
      have hsplit : (explicitUem Lx Ly N).1 * (nonCliffordSiteMat Lx Ly N u *
          (T.noncommProd (nonCliffordSiteUnitary Lx Ly N)
            fun a _ b _ _ ↦ commute_nonCliffordSiteUnitary Lx Ly N a b).1) *
          (explicitUem Lx Ly N).1ᴴ =
        ((explicitUem Lx Ly N).1 * nonCliffordSiteMat Lx Ly N u * (explicitUem Lx Ly N).1ᴴ) *
        ((explicitUem Lx Ly N).1 *
          (T.noncommProd (nonCliffordSiteUnitary Lx Ly N)
            fun a _ b _ _ ↦ commute_nonCliffordSiteUnitary Lx Ly N a b).1 *
          (explicitUem Lx Ly N).1ᴴ) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (explicitUem Lx Ly N).1ᴴ (explicitUem Lx Ly N).1, hu,
          Matrix.one_mul]
      rw [hsplit]
      exact (hcomm_conj u v).mul_left ihT
  have hprod (S : Finset (Coord Lx Ly)) :
      ((explicitUem Lx Ly N).1 *
        (S.noncommProd (nonCliffordSiteUnitary Lx Ly N)
          fun u _ w _ _ ↦ commute_nonCliffordSiteUnitary Lx Ly N u w).1 *
        (explicitUem Lx Ly N).1ᴴ) *
      (S.noncommProd (nonCliffordSiteUnitary Lx Ly N)
        fun u _ w _ _ ↦ commute_nonCliffordSiteUnitary Lx Ly N u w).1 =
      S.noncommProd (fun v ↦ stabilizerPhaseOp Lx Ly N v v)
        fun u _ w _ _ ↦ commute_stabilizerPhaseOp Lx Ly N u u w w := by
    induction S using Finset.induction_on with
    | empty =>
      have hemp1 : (∅ : Finset (Coord Lx Ly)).noncommProd (nonCliffordSiteUnitary Lx Ly N)
          (fun u _ w _ _ ↦ commute_nonCliffordSiteUnitary Lx Ly N u w) = 1 :=
        Finset.noncommProd_empty _ _
      have hemp2 : (∅ : Finset (Coord Lx Ly)).noncommProd (fun v ↦ stabilizerPhaseOp Lx Ly N v v)
          (fun u _ w _ _ ↦ commute_stabilizerPhaseOp Lx Ly N u u w w) = 1 :=
        Finset.noncommProd_empty _ _
      rw [hemp1, hemp2]; simp [hu']
    | insert v S hv ih =>
      rw [Finset.noncommProd_insert_of_notMem S v _
        (fun u _ w _ _ ↦ commute_nonCliffordSiteUnitary Lx Ly N u w) hv,
        Finset.noncommProd_insert_of_notMem S v _
          (fun u _ w _ _ ↦ commute_stabilizerPhaseOp Lx Ly N u u w w) hv,
        Submonoid.coe_mul]
      set DS := (S.noncommProd (nonCliffordSiteUnitary Lx Ly N)
        fun u _ w _ _ ↦ commute_nonCliffordSiteUnitary Lx Ly N u w).1
      set Dv := nonCliffordSiteMat Lx Ly N v
      have hsplit : (explicitUem Lx Ly N).1 * (Dv * DS) * (explicitUem Lx Ly N).1ᴴ =
          ((explicitUem Lx Ly N).1 * Dv * (explicitUem Lx Ly N).1ᴴ) *
            ((explicitUem Lx Ly N).1 * DS * (explicitUem Lx Ly N).1ᴴ) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (explicitUem Lx Ly N).1ᴴ (explicitUem Lx Ly N).1, hu, Matrix.one_mul]
      calc ((explicitUem Lx Ly N).1 * (Dv * DS) * (explicitUem Lx Ly N).1ᴴ) * (Dv * DS)
          = ((explicitUem Lx Ly N).1 * Dv * (explicitUem Lx Ly N).1ᴴ) *
              (((explicitUem Lx Ly N).1 * DS * (explicitUem Lx Ly N).1ᴴ) * Dv) * DS := by
            rw [hsplit]; simp only [Matrix.mul_assoc]
        _ = (((explicitUem Lx Ly N).1 * Dv * (explicitUem Lx Ly N).1ᴴ) * Dv) *
              (((explicitUem Lx Ly N).1 * DS * (explicitUem Lx Ly N).1ᴴ) * DS) := by
            rw [(hcommS S v).eq]; simp only [Matrix.mul_assoc]; rfl
        _ = stabilizerPhaseOp Lx Ly N v v *
              S.noncommProd (fun v ↦ stabilizerPhaseOp Lx Ly N v v)
                (fun u _ w _ _ ↦ commute_stabilizerPhaseOp Lx Ly N u u w w) := by
            rw [conj_nonCliffordSiteMat_mul_self, ih]
  have hK := noncommProd_stabilizerPhaseOp_pair Lx Ly N Finset.univ (fun v ↦ v) (fun v ↦ v)
  rw [nonCliffordDressing_def, hprod Finset.univ, hK]
  congr 2
  ext e₁ e₂
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply,
    plaqVec_def, starVec_def]

/-- **Proposition 2** (Sec. 3.4, L1459–1513): the non-Clifford dressed unitary
`\widetilde{U}_{em} = U_{em} D_N` satisfies `\widetilde{U}_{em}^2 \propto I` for all
`Lx, Ly, N ≥ 1`. -/
theorem proposition_2_dressed_order_two :
    IsProportionalToId ((dressedUem Lx Ly N).1 ^ 2) := by
  have hcomm_U2_D : Commute ((explicitUem Lx Ly N).1 ^ 2) (nonCliffordDressing Lx Ly N).1 := by
    have hsite (v : Coord Lx Ly) :
        Commute ((explicitUem Lx Ly N).1 ^ 2) (nonCliffordSiteMat Lx Ly N v) := by
      have hu2 : ((explicitUem Lx Ly N).1 ^ 2)ᴴ * ((explicitUem Lx Ly N).1 ^ 2) = 1 := by
        have hcoe : (explicitUem Lx Ly N ^ 2).1 = (explicitUem Lx Ly N).1 ^ 2 := by simp
        rw [← hcoe, ← star_eq_conjTranspose]
        exact mem_unitaryGroup_iff'.mp (explicitUem Lx Ly N ^ 2).2
      have hconj : (explicitUem Lx Ly N).1 ^ 2 * nonCliffordSiteMat Lx Ly N v *
          ((explicitUem Lx Ly N).1 ^ 2)ᴴ = nonCliffordSiteMat Lx Ly N v := by
        rw [sq, conjTranspose_mul]
        have hassoc :
            ((explicitUem Lx Ly N).1 * (explicitUem Lx Ly N).1) * nonCliffordSiteMat Lx Ly N v *
              ((explicitUem Lx Ly N).1ᴴ * (explicitUem Lx Ly N).1ᴴ) =
            (explicitUem Lx Ly N).1 *
              ((explicitUem Lx Ly N).1 * nonCliffordSiteMat Lx Ly N v * (explicitUem Lx Ly N).1ᴴ) *
              (explicitUem Lx Ly N).1ᴴ := by simp only [Matrix.mul_assoc]
        rw [hassoc, explicitUem_conj_nonCliffordSiteMat, nonCliffordSiteMat_def,
          Finset.mul_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
        have hu1 : (explicitUem Lx Ly N).1ᴴ * (explicitUem Lx Ly N).1 = 1 := by
          rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp (explicitUem Lx Ly N).2
        have hmul (a b : ZMod N) :
            (explicitUem Lx Ly N).1 * (starProj Lx Ly N v a * plaqProj Lx Ly N v b) *
              (explicitUem Lx Ly N).1ᴴ =
            starProj Lx Ly N v (-b) * plaqProj Lx Ly N v (-a) := by
          calc (explicitUem Lx Ly N).1 * (starProj Lx Ly N v a * plaqProj Lx Ly N v b) *
                  (explicitUem Lx Ly N).1ᴴ
              = ((explicitUem Lx Ly N).1 * starProj Lx Ly N v a * (explicitUem Lx Ly N).1ᴴ) *
                ((explicitUem Lx Ly N).1 * plaqProj Lx Ly N v b * (explicitUem Lx Ly N).1ᴴ) := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc (explicitUem Lx Ly N).1ᴴ (explicitUem Lx Ly N).1, hu1,
                  Matrix.one_mul]
            _ = plaqProj Lx Ly N v (-a) * starProj Lx Ly N v (-b) := by
                rw [explicitUem_conj_starProj, explicitUem_conj_plaqProj]
            _ = starProj Lx Ly N v (-b) * plaqProj Lx Ly N v (-a) :=
                (commute_starProj_plaqProj Lx Ly N v v (-b) (-a)).eq.symm
        simp_rw [hmul]
        rw [Finset.sum_comm]
        refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun b ↦ ?_
        refine Fintype.sum_equiv (Equiv.neg (ZMod N)) _ _ fun a ↦ ?_
        simp
      calc (explicitUem Lx Ly N).1 ^ 2 * nonCliffordSiteMat Lx Ly N v
          = ((explicitUem Lx Ly N).1 ^ 2 * nonCliffordSiteMat Lx Ly N v *
              ((explicitUem Lx Ly N).1 ^ 2)ᴴ) * (explicitUem Lx Ly N).1 ^ 2 := by
            simp only [Matrix.mul_assoc, hu2, Matrix.mul_one]
        _ = nonCliffordSiteMat Lx Ly N v * (explicitUem Lx Ly N).1 ^ 2 := by rw [hconj]
    classical
    rw [nonCliffordDressing_def]
    have hgen (S : Finset (Coord Lx Ly)) :
        Commute ((explicitUem Lx Ly N).1 ^ 2)
          (S.noncommProd (nonCliffordSiteUnitary Lx Ly N)
            fun u _ w _ _ ↦ commute_nonCliffordSiteUnitary Lx Ly N u w).1 := by
      induction S using Finset.induction_on with
      | empty =>
        have hemp : (∅ : Finset (Coord Lx Ly)).noncommProd (nonCliffordSiteUnitary Lx Ly N)
            (fun u _ w _ _ ↦ commute_nonCliffordSiteUnitary Lx Ly N u w) = 1 :=
          Finset.noncommProd_empty _ _
        rw [hemp]; simp [Commute.one_right]
      | insert v S hv ih =>
        rw [Finset.noncommProd_insert_of_notMem S v _
          (fun u _ w _ _ ↦ commute_nonCliffordSiteUnitary Lx Ly N u w) hv, Submonoid.coe_mul]
        exact (hsite v).mul_right ih
    exact hgen Finset.univ
  have hnil : (G2 Lx Ly N * (G1 Lx Ly N)ᵀ) * (G2 Lx Ly N * (G1 Lx Ly N)ᵀ) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (G1 Lx Ly N)ᵀ, G1_transpose_mul_G2,
      Matrix.zero_mul, Matrix.mul_zero]
  have h12 : (1 + G2 Lx Ly N * (G1 Lx Ly N)ᵀ) * (1 - G2 Lx Ly N * (G1 Lx Ly N)ᵀ) = 1 := by
    rw [add_mul, one_mul, mul_sub, mul_one, hnil, sub_zero, sub_add_cancel]
  have h21 : (1 - G2 Lx Ly N * (G1 Lx Ly N)ᵀ) * (1 + G2 Lx Ly N * (G1 Lx Ly N)ᵀ) = 1 := by
    rw [sub_mul, one_mul, mul_add, mul_one, hnil, add_zero, add_sub_cancel_right]
  let K_u := cssPermUnitary (1 + G2 Lx Ly N * (G1 Lx Ly N)ᵀ) (1 - G2 Lx Ly N * (G1 Lx Ly N)ᵀ)
    h12 h21
  have hsq : (dressedUem Lx Ly N).1 ^ 2 = K_u.1 * ((explicitUem Lx Ly N).1 ^ 2) := by
    have hu1 : (explicitUem Lx Ly N).1ᴴ * (explicitUem Lx Ly N).1 = 1 := by
      rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff'.mp (explicitUem Lx Ly N).2
    rw [sq, dressedUem_def, Submonoid.coe_mul, cssPermUnitary_coe,
      ← explicitUem_conj_nonCliffordDressing_mul_self]
    calc (explicitUem Lx Ly N).1 * (nonCliffordDressing Lx Ly N).1 *
            ((explicitUem Lx Ly N).1 * (nonCliffordDressing Lx Ly N).1)
        = ((explicitUem Lx Ly N).1 * (nonCliffordDressing Lx Ly N).1 * (explicitUem Lx Ly N).1ᴴ) *
            (((explicitUem Lx Ly N).1 ^ 2) * (nonCliffordDressing Lx Ly N).1) := by
          rw [sq]; simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (explicitUem Lx Ly N).1ᴴ (explicitUem Lx Ly N).1, hu1,
            Matrix.one_mul]
      _ = ((explicitUem Lx Ly N).1 * (nonCliffordDressing Lx Ly N).1 * (explicitUem Lx Ly N).1ᴴ) *
            (nonCliffordDressing Lx Ly N).1 * (explicitUem Lx Ly N).1 ^ 2 := by
          rw [hcomm_U2_D.eq]; simp only [Matrix.mul_assoc]
  have hcoe : (dressedUem Lx Ly N ^ 2).1 = (dressedUem Lx Ly N).1 ^ 2 := by simp
  rw [← hcoe, isProportionalToId_iff_conj_single]
  intro e
  rw [hcoe, hsq, conjTranspose_mul]
  have hconj (z x : Edge Lx Ly → ZMod N) :
      (K_u.1 * (explicitUem Lx Ly N).1 ^ 2) * pauliZX z x *
        (((explicitUem Lx Ly N).1 ^ 2)ᴴ * K_u.1ᴴ) = pauliZX z x := by
    have hassoc :
        (K_u.1 * (explicitUem Lx Ly N).1 ^ 2) * pauliZX z x *
          (((explicitUem Lx Ly N).1 ^ 2)ᴴ * K_u.1ᴴ) =
        K_u.1 * ((explicitUem Lx Ly N).1 ^ 2 * pauliZX z x * ((explicitUem Lx Ly N).1 ^ 2)ᴴ) *
          K_u.1ᴴ := by simp only [Matrix.mul_assoc]
    rw [hassoc, explicitUem_sq_conj_pauliZX, cssPermUnitary_conj_pauliZX]
    have hz : (1 + G2 Lx Ly N * (G1 Lx Ly N)ᵀ) *ᵥ
        (z - G2 Lx Ly N *ᵥ ((G1 Lx Ly N)ᵀ *ᵥ z)) = z := by
      have : z - G2 Lx Ly N *ᵥ ((G1 Lx Ly N)ᵀ *ᵥ z) = (1 - G2 Lx Ly N * (G1 Lx Ly N)ᵀ) *ᵥ z := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
      rw [this, Matrix.mulVec_mulVec, h12, Matrix.one_mulVec]
    have hx : (1 - G2 Lx Ly N * (G1 Lx Ly N)ᵀ)ᵀ *ᵥ
        (x + G1 Lx Ly N *ᵥ ((G2 Lx Ly N)ᵀ *ᵥ x)) = x := by
      have : x + G1 Lx Ly N *ᵥ ((G2 Lx Ly N)ᵀ *ᵥ x) =
          (1 + G2 Lx Ly N * (G1 Lx Ly N)ᵀ)ᵀ *ᵥ x := by
        rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul,
          Matrix.transpose_transpose, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
      rw [this, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, h12, Matrix.transpose_one,
        Matrix.one_mulVec]
    rw [hz, hx]
  exact ⟨hconj (Pi.single e 1) 0, hconj 0 (Pi.single e 1)⟩

/-- `dressedUem` is nontrivial (`\widetilde{U}_{em} \not\propto I`) whenever `Lx, N ≥ 2` and
`Ly ≥ 1`. -/
theorem dressedUem_not_proportional (hLx : 2 ≤ Lx) (hN : 2 ≤ N) :
    ¬ IsProportionalToId (dressedUem Lx Ly N).1 := by
  intro hprop
  obtain ⟨c, hc⟩ := (isProportionalToId_def _).mp hprop
  have hU : (dressedUem Lx Ly N).1 * (dressedUem Lx Ly N).1ᴴ = 1 := by
    rw [← star_eq_conjTranspose]; exact mem_unitaryGroup_iff.mp (dressedUem Lx Ly N).2
  rw [hc] at hU
  have hcc : star c * c = 1 := by
    have h1 : (star c * c) • (1 : Matrix (Edge Lx Ly → ZMod N) (Edge Lx Ly → ZMod N) ℂ) = 1 := by
      simpa [conjTranspose_smul, smul_smul, mul_comm] using hU
    have := congrFun (congrFun h1 0) 0; simpa using this
  have hA := dressedUem_conj_starOp Lx Ly N (0, 0)
  rw [hc] at hA
  have hfix : (c • (1 : Matrix _ _ ℂ)) * starOp Lx Ly N (0, 0) 1 *
      (c • (1 : Matrix _ _ ℂ))ᴴ = starOp Lx Ly N (0, 0) 1 := by
    calc (c • (1 : Matrix _ _ ℂ)) * starOp Lx Ly N (0, 0) 1 * (c • (1 : Matrix _ _ ℂ))ᴴ
        = (star c * c) • starOp Lx Ly N (0, 0) 1 := by simp [conjTranspose_smul, smul_smul]
      _ = starOp Lx Ly N (0, 0) 1 := by rw [hcc, one_smul]
  rw [hfix, ← starFamily_single, ← plaqFamily_single, starFamily_def, plaqFamily_def] at hA
  have hinj := pauliZX_injective_up_to_phase _ _ _ _
    ((one_smul ℂ _).trans (hA.trans (one_smul ℂ _).symm)) one_ne_zero
  have hcoord := congrFun hinj.2.2 (hEdge (0, 0))
  have h1x : (1 : ZMod Lx) ≠ 0 := by have : Fact (1 < Lx) := ⟨by omega⟩; exact one_ne_zero
  have h1ne0 : (1 : ZMod N) ≠ 0 := by have : Fact (1 < N) := ⟨by omega⟩; exact one_ne_zero
  simp [G1_mulVec_hEdge, h1x, h1ne0] at hcoord

end NonCliffordDressing

end Papers.arxiv_2610_02097
