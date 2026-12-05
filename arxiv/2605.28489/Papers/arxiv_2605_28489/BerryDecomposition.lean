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

public import Papers.arxiv_2605_28489.Defs
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Berry et al. Dense Site-Isometry Decomposition (`arXiv:2605.28489`, Appendix B)

This module formalizes Appendix B (`main.tex:664-972`) of Felix Rupprecht and Sabine Wölk,
*"Faster matrix product state preparation by exploiting symmetry-induced block-sparsity"*
(`arXiv:2605.28489`).

## Main results

- `berry_lemma_without_le_counterexample`: refutation under standard Lean axioms of the unguarded
  literal Appendix B Lemma (`main.tex:670-706`) when `k > m` (the hypothesis `k ≤ m` is only
  stated later at `main.tex:732`).
- `berry_block_isometry_decomp`, `berry_block_isometry_decomp_complex`,
  `berry_block_isometry_decomp_real`: repaired Appendix B Lemma (`\label{eq:dec_berry}`,
  `main.tex:670-723`) with explicit `k ≤ m` over any `[RCLike 𝕜]`, specialized to `ℂ` and `ℝ`.
- `qr_rank_deficient_not_diagonal_witness`: concrete rank-deficient `2 × 2` witness (`main.tex:726`)
  showing why QR does not always produce a diagonal `D_2` when `B` is rank-deficient.
- `exists_qr_rect`: rectangular QR decomposition over `[RCLike 𝕜]` for arbitrary (possibly
  rank-deficient) matrices with `q ≤ r ≤ p`.
- `berry_fifth_factor_zero_block_not_unitary`: refutation of the printed `(4, 4)` zero block in the
  fifth factor at `main.tex:883`, showing `diag(I, W₁, W₁, 0)` is never unitary for `m ≥ 1`.
- `berry_four_block_unitary_decomp`, `berry_four_block_unitary_decomp_complex`,
  `berry_four_block_unitary_decomp_real`: repaired 7-factor unitary/orthogonal decomposition of a
  4-block site isometry `[A₁; A₂; A₃; A₄]` (`main.tex:729-906`), matching Figure 5
  (`fig:decomposition_berry`).
- `berry_circuit_cnot_equivalence`: exact equivalence between the CNOT-conjugated controlled gates
  of Figure 5 (`main.tex:907-957`) and the middle factors `F₄ * F₅`.
- `berryToffoliReal_le_complex`: comparison of the dense real vs. complex Berry Toffoli bounds
  (`main.tex:964-971`).
-/

public section

namespace Papers.arxiv_2605_28489

open Matrix

/-! ### Helper block builders on `Fin 4 × Fin m` -/

/-- Build a `4m × 4m` block matrix indexed by `Fin 4 × Fin m` from a `4 × 4` grid of `m × m`
blocks. -/
def block4x4 {m : ℕ} {α : Type*} (B : Fin 4 → Fin 4 → Matrix (Fin m) (Fin m) α) :
    Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) α :=
  Matrix.of fun p q ↦ B p.1 q.1 p.2 q.2

theorem block4x4_apply {m : ℕ} {α : Type*} (B : Fin 4 → Fin 4 → Matrix (Fin m) (Fin m) α)
    (a b : Fin 4) (i j : Fin m) :
    block4x4 B (a, i) (b, j) = B a b i j := by
  rfl

theorem block4x4_mul {m : ℕ} {α : Type*} [Semiring α]
    (B C : Fin 4 → Fin 4 → Matrix (Fin m) (Fin m) α) :
    block4x4 B * block4x4 C = block4x4 (fun a c ↦ ∑ b : Fin 4, B a b * C b c) := by
  ext ⟨a, i⟩ ⟨c, j⟩
  simp only [Matrix.mul_apply, block4x4_apply, Fintype.sum_prod_type, Matrix.sum_apply]

theorem block4x4_conjTranspose {m : ℕ} {α : Type*} [Star α]
    (B : Fin 4 → Fin 4 → Matrix (Fin m) (Fin m) α) :
    (block4x4 B)ᴴ = block4x4 (fun a b ↦ (B b a)ᴴ) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp [block4x4_apply]

theorem block4x4_one {m : ℕ} {α : Type*} [Zero α] [One α] :
    (1 : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) α) =
      block4x4 (fun a b ↦ if a = b then 1 else 0) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hab : a = b
  · subst hab
    by_cases hij : i = j <;> simp [Matrix.one_apply, block4x4_apply, hij]
  · simp [block4x4_apply, hab]

/-- Block-diagonal `4m × 4m` matrix `diag(M₀, M₁, M₂, M₃)` indexed by `Fin 4 × Fin m`. -/
def blockDiag4 {m : ℕ} {α : Type*} [Zero α] (M : Fin 4 → Matrix (Fin m) (Fin m) α) :
    Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) α :=
  block4x4 (fun a b ↦ if a = b then M a else 0)

theorem blockDiag4_apply {m : ℕ} {α : Type*} [Zero α] (M : Fin 4 → Matrix (Fin m) (Fin m) α)
    (a b : Fin 4) (i j : Fin m) :
    blockDiag4 M (a, i) (b, j) = if a = b then M a i j else 0 := by
  by_cases h : a = b <;> simp [blockDiag4, block4x4_apply, h]

theorem blockDiag4_mem_unitaryGroup {m : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    {M : Fin 4 → Matrix (Fin m) (Fin m) 𝕜}
    (hM : ∀ a : Fin 4, M a ∈ Matrix.unitaryGroup (Fin m) 𝕜) :
    blockDiag4 M ∈ Matrix.unitaryGroup (Fin 4 × Fin m) 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff']
  simp only [star_eq_conjTranspose, blockDiag4, block4x4_conjTranspose, block4x4_mul,
    block4x4_one]
  congr 1
  funext a b
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · have hU : (M a)ᴴ * M a = 1 :=
        (hasOrthonormalCols_iff _).mp (hasOrthonormalCols_of_mem_unitaryGroup (hM a))
      simp [hU]
    · intro c _ hca; simp [hca]
    · intro h; exact absurd (Finset.mem_univ a) h
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hca : c = a
    · subst hca; simp [hab]
    · simp [hca]

/-- Build a `4m × 4m` block matrix whose `(p, q)` two-block subspace acts as
`[[D, -D'], [D', D]]` and the remaining two blocks act as `I`. -/
def block2x2Rot4 {m : ℕ} {α : Type*} [Ring α] (p q : Fin 4)
    (D D' : Matrix (Fin m) (Fin m) α) :
    Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) α :=
  block4x4 fun a b ↦
    if a = p ∧ b = p then D
    else if a = p ∧ b = q then -D'
    else if a = q ∧ b = p then D'
    else if a = q ∧ b = q then D
    else if a = b then 1
    else 0

theorem block2x2Rot4_mem_unitaryGroup {m : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    {p q : Fin 4} (hpq : p ≠ q) {D D' : Matrix (Fin m) (Fin m) 𝕜}
    (hDD : Dᴴ * D + D'ᴴ * D' = 1) (hcomm : Dᴴ * D' = D'ᴴ * D) :
    block2x2Rot4 p q D D' ∈ Matrix.unitaryGroup (Fin 4 × Fin m) 𝕜 := by
  have hcomm1 : -(Dᴴ * D') + D'ᴴ * D = 0 := by rw [neg_add_eq_sub, sub_eq_zero.mpr hcomm.symm]
  have hcomm2 : -(D'ᴴ * D) + Dᴴ * D' = 0 := by rw [neg_add_eq_sub, sub_eq_zero.mpr hcomm]
  have hDD' : D'ᴴ * D' + Dᴴ * D = 1 := by rw [add_comm, hDD]
  rw [Matrix.mem_unitaryGroup_iff']
  simp only [star_eq_conjTranspose, block2x2Rot4, block4x4_conjTranspose, block4x4_mul,
    block4x4_one]
  congr 1
  funext a b
  let f : Fin 4 → Fin 4 → Matrix (Fin m) (Fin m) 𝕜 := fun x y ↦
    if x = p ∧ y = p then D
    else if x = p ∧ y = q then -D'
    else if x = q ∧ y = p then D'
    else if x = q ∧ y = q then D
    else if x = y then 1
    else 0
  have hfp : ∀ y, f p y = if y = p then D else if y = q then -D' else 0 := by
    intro y
    by_cases hyp : y = p
    · simp [f, hyp]
    · by_cases hyq : y = q
      · simp [f, hyq]
      · simp [f, hyp, hyq, Ne.symm hyp]
  have hfq : ∀ y, f q y = if y = p then D' else if y = q then D else 0 := by
    intro y
    by_cases hyp : y = p
    · simp [f, hyp, hpq.symm]
    · by_cases hyq : y = q
      · simp [f, hyq, hpq.symm]
      · simp [f, hyp, hyq, hpq.symm, Ne.symm hyq]
  have hfo : ∀ x y, x ≠ p → x ≠ q → f x y = if x = y then 1 else 0 := by
    intro x y hxp hxq; simp [f, hxp, hxq]
  change ∑ x : Fin 4, (f x a)ᴴ * f x b = if a = b then 1 else 0
  by_cases hap : a = p
  · subst a
    by_cases hbp : b = p
    · subst b
      rw [Finset.sum_eq_add p q hpq]
      · simp [hfp, hfq, hDD]
      · intro c _ hc; rw [hfo c p hc.1 hc.2]; simp [hc.1]
      · intro h; exact absurd (Finset.mem_univ p) h
      · intro h; exact absurd (Finset.mem_univ q) h
    · by_cases hbq : b = q
      · subst b
        rw [Finset.sum_eq_add p q hpq]
        · simp [hfp, hfq, hpq, hpq.symm, hcomm1]
        · intro c _ hc; rw [hfo c p hc.1 hc.2, hfo c q hc.1 hc.2]; simp [hc.1]
        · intro h; exact absurd (Finset.mem_univ p) h
        · intro h; exact absurd (Finset.mem_univ q) h
      · simp only [Ne.symm hbp, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hxp : x = p
        · subst x; simp [hfp, hbp, hbq]
        · by_cases hxq : x = q
          · subst x; simp [hfq, hbp, hbq]
          · rw [hfo x p hxp hxq]; simp [hxp]
  · by_cases haq : a = q
    · subst a
      by_cases hbp : b = p
      · subst b
        rw [Finset.sum_eq_add p q hpq]
        · simp [hfp, hfq, hpq.symm, Matrix.conjTranspose_neg, hcomm2]
        · intro c _ hc; rw [hfo c q hc.1 hc.2, hfo c p hc.1 hc.2]; simp [hc.2]
        · intro h; exact absurd (Finset.mem_univ p) h
        · intro h; exact absurd (Finset.mem_univ q) h
      · by_cases hbq : b = q
        · subst b
          rw [Finset.sum_eq_add p q hpq]
          · simp [hfp, hfq, hpq.symm, Matrix.conjTranspose_neg, hDD']
          · intro c _ hc; rw [hfo c q hc.1 hc.2]; simp [hc.2]
          · intro h; exact absurd (Finset.mem_univ p) h
          · intro h; exact absurd (Finset.mem_univ q) h
        · simp only [Ne.symm hbq, ↓reduceIte]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          by_cases hxp : x = p
          · subst x; simp [hfp, hbp, hbq]
          · by_cases hxq : x = q
            · subst x; simp [hfq, hbp, hbq]
            · rw [hfo x q hxp hxq]; simp [hxq]
    · by_cases hab : a = b
      · subst hab
        rw [Finset.sum_eq_single a]
        · rw [hfo a a hap haq]; simp
        · intro c _ hca
          by_cases hcp : c = p
          · subst hcp; simp [hfp, hap, haq]
          · by_cases hcq : c = q
            · subst hcq; simp [hfq, hap, haq]
            · rw [hfo c a hcp hcq]; simp [hca]
        · intro h; exact absurd (Finset.mem_univ a) h
      · simp only [hab, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hxp : x = p
        · subst hxp; simp [hfp, hap, haq]
        · by_cases hxq : x = q
          · subst hxq; simp [hfq, hap, haq]
          · rw [hfo x a hxp hxq, hfo x b hxp hxq]
            by_cases hxa : x = a
            · subst hxa; simp [hab]
            · simp [hxa]

/-! ### Gram-matrix alignment and rectangular QR decomposition over `[RCLike 𝕜]` -/

/-- **Gram-matrix alignment over `[RCLike 𝕜]`**: two `m × n` matrices with the same column Gram
matrix `Aᴴ * A = Bᴴ * B` differ by a left unitary (orthogonal when `𝕜 = ℝ`) matrix `U`.
Generalizes `CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition` from `ℂ` to any
`[RCLike 𝕜]`. -/
theorem exists_unitary_mul_eq_of_conjTranspose_mul_eq_rclike {m n 𝕜 : Type*}
    [Fintype m] [DecidableEq m] [Finite n] [RCLike 𝕜]
    (A B : Matrix m n 𝕜) (h : Aᴴ * A = Bᴴ * B) :
    ∃ U ∈ Matrix.unitaryGroup m 𝕜, U * A = B := by
  classical
  let := Fintype.ofFinite n
  let f := Matrix.toEuclideanLin (𝕜 := 𝕜) A
  let g := Matrix.toEuclideanLin (𝕜 := 𝕜) B
  have hs : (LinearMap.adjoint f).comp f = (LinearMap.adjoint g).comp g := by
    have he (M : Matrix m n 𝕜) :
        Matrix.toEuclideanLin (𝕜 := 𝕜) (Mᴴ * M) =
          (LinearMap.adjoint (Matrix.toEuclideanLin (𝕜 := 𝕜) M)).comp
            (Matrix.toEuclideanLin (𝕜 := 𝕜) M) := by
      change Matrix.toLpLin 2 2 (Mᴴ * M) = _
      rw [Matrix.toLpLin_mul_same]
      exact congrArg (fun L ↦ L.comp (Matrix.toEuclideanLin (𝕜 := 𝕜) M))
        (Matrix.toEuclideanLin_conjTranspose_eq_adjoint M)
    rw [← he A, ← he B, h]
  have hn (x : EuclideanSpace 𝕜 n) : ‖f x‖ = ‖g x‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have h₁ : inner 𝕜 (f x) (f x) = inner 𝕜 (g x) (g x) := by
      rw [← LinearMap.adjoint_inner_right f, ← LinearMap.adjoint_inner_right g]
      exact congrArg (fun L : EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n ↦ inner 𝕜 x (L x)) hs
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← inner_self_eq_norm_sq (𝕜 := 𝕜), h₁]
  have hk : LinearMap.ker f ≤ LinearMap.ker g := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    exact norm_eq_zero.mp (by rw [← hn x, hx, norm_zero])
  let L := ((LinearMap.ker f).liftQ g hk).comp f.quotKerEquivRange.symm.toLinearMap
  have hL (x : EuclideanSpace 𝕜 n) : L ⟨f x, LinearMap.mem_range_self f x⟩ = g x := by
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivRange_symm_apply_image]
    exact Submodule.liftQ_apply _ _ x
  let V : LinearMap.range f →ₗᵢ[𝕜] EuclideanSpace 𝕜 m :=
    ⟨L, by
      rintro ⟨_, x, rfl⟩
      rw [hL]
      exact (hn x).symm⟩
  let U := (Matrix.toEuclideanLin (𝕜 := 𝕜)).symm V.extend.toLinearMap
  have hU : Matrix.toEuclideanLin (𝕜 := 𝕜) U = V.extend.toLinearMap :=
    LinearEquiv.apply_symm_apply _ _
  refine ⟨U, ?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM]
    intro x
    change ‖Matrix.toEuclideanLin (𝕜 := 𝕜) U x‖ = ‖x‖
    rw [hU]
    exact V.extend.norm_map x
  · apply (Matrix.toEuclideanLin (𝕜 := 𝕜)).injective
    change Matrix.toLpLin 2 2 (U * A) = g
    rw [Matrix.toLpLin_mul_same]
    change (Matrix.toEuclideanLin (𝕜 := 𝕜) U).comp f = g
    rw [hU]
    ext x : 1
    exact (V.extend_apply ⟨f x, LinearMap.mem_range_self f x⟩).trans (hL x)

/-- Expansion of any vector in the span of an orthonormal family `u : Fin r → E`. -/
private theorem eq_sum_inner_smul_of_mem_span_orthonormal {r : ℕ} {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {u : Fin r → E} (hu : Orthonormal 𝕜 u) {x : E}
    (hx : x ∈ Submodule.span 𝕜 (Set.range u)) :
    x = ∑ a : Fin r, inner 𝕜 (u a) x • u a := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c, rfl⟩ := hx
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  rw [inner_sum, Finset.sum_eq_single a]
  · rw [inner_smul_right, (orthonormal_iff_ite.mp hu) a a]; simp
  · intro b _ hba
    rw [inner_smul_right, (orthonormal_iff_ite.mp hu) a b]
    simp [Ne.symm hba]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- **Rectangular QR decomposition over `[RCLike 𝕜]`**: for any `p × q` matrix `M` and intermediate
dimension `r` with `q ≤ r ≤ p`, there exist `Q : Matrix (Fin p) (Fin r) 𝕜` with orthonormal columns
and an upper-triangular `R : Matrix (Fin r) (Fin q) 𝕜` such that `M = Q * R`. Handles arbitrary
rank-deficient matrices without requiring full column rank. -/
theorem exists_qr_rect {p r q : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (hqr : q ≤ r) (hrp : r ≤ p) (M : Matrix (Fin p) (Fin q) 𝕜) :
    ∃ (Q : Matrix (Fin p) (Fin r) 𝕜) (R : Matrix (Fin r) (Fin q) 𝕜),
      HasOrthonormalCols Q ∧ IsUpperTriangular R ∧ M = Q * R := by
  let cols : Fin q → EuclideanSpace 𝕜 (Fin p) :=
    fun j ↦ WithLp.toLp 2 (fun i ↦ M i j)
  have hbuild : ∀ k : ℕ, k ≤ r →
      ∃ u : Fin k → EuclideanSpace 𝕜 (Fin p),
        Orthonormal 𝕜 u ∧
        ∀ j : Fin q, ∀ hj : j.val < k,
          cols j ∈ Submodule.span 𝕜 (u '' {a : Fin k | a.val ≤ j.val}) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, by rw [orthonormal_iff_ite]; intro i; exact Fin.elim0 i,
        fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hkr
      obtain ⟨u, hu, hspan⟩ := ih (Nat.le_of_succ_le hkr)
      let W : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin p)) := Submodule.span 𝕜 (Set.range u)
      have hfinW : Module.finrank 𝕜 W = k := by
        rw [finrank_span_eq_card hu.linearIndependent, Fintype.card_fin]
      have hWperp_pos : 0 < Module.finrank 𝕜 Wᗮ := by
        have hadd := Submodule.finrank_add_finrank_orthogonal W
        rw [finrank_euclideanSpace_fin, hfinW] at hadd
        omega
      have hex_unit : ∃ w : EuclideanSpace 𝕜 (Fin p), w ∈ Wᗮ ∧ ‖w‖ = 1 := by
        have hne : Wᗮ ≠ ⊥ := by
          intro hbot
          rw [hbot, finrank_bot] at hWperp_pos
          omega
        obtain ⟨y, hyW, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        refine ⟨(‖y‖ : 𝕜)⁻¹ • y, Submodule.smul_mem Wᗮ _ hyW, ?_⟩
        rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg y),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]
      have hstep : ∃ w : EuclideanSpace 𝕜 (Fin p),
          w ∈ Wᗮ ∧ ‖w‖ = 1 ∧
          (∀ hkq : k < q, cols ⟨k, hkq⟩ ∈ Submodule.span 𝕜 (insert w (Set.range u))) := by
        by_cases hkq : k < q
        · let v := cols ⟨k, hkq⟩
          let z := v - W.starProjection v
          have hz_orth : z ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal v
          by_cases hz0 : z = 0
          · obtain ⟨w, hwW, hwnorm⟩ := hex_unit
            refine ⟨w, hwW, hwnorm, fun _ ↦ ?_⟩
            have hvW : v ∈ W := by
              have hv_eq : v = W.starProjection v := sub_eq_zero.mp hz0
              rw [hv_eq]
              exact Submodule.starProjection_apply_mem W v
            exact Submodule.span_mono (Set.subset_insert w (Set.range u)) hvW
          · let w := (‖z‖ : 𝕜)⁻¹ • z
            have hwW : w ∈ Wᗮ := Submodule.smul_mem Wᗮ _ hz_orth
            have hwnorm : ‖w‖ = 1 := by
              rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg z),
                inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]
            refine ⟨w, hwW, hwnorm, fun _ ↦ ?_⟩
            have hv_eq : v = W.starProjection v + (‖z‖ : 𝕜) • w := by
              have hzw : (‖z‖ : 𝕜) • w = z := by
                simp only [w, smul_smul]
                have hne : (‖z‖ : 𝕜) ≠ 0 :=
                  RCLike.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0)
                rw [mul_inv_cancel₀ hne, one_smul]
              rw [hzw]
              simp [z]
            change v ∈ _
            rw [hv_eq]
            refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _
              (Submodule.subset_span (Set.mem_insert w _)))
            exact Submodule.span_mono (Set.subset_insert w (Set.range u))
              (Submodule.starProjection_apply_mem W v)
        · obtain ⟨w, hwW, hwnorm⟩ := hex_unit
          exact ⟨w, hwW, hwnorm, fun h ↦ absurd h hkq⟩
      obtain ⟨w, hwW, hwnorm, hwspan⟩ := hstep
      let u' : Fin (k + 1) → EuclideanSpace 𝕜 (Fin p) := Fin.snoc u w
      have hsnoc : ∀ (x : Fin (k + 1)) (hx : x.val < k), u' x = u ⟨x.val, hx⟩ := by
        intro x hx; simp only [u', Fin.snoc, hx, ↓reduceDIte, cast_eq]; rfl
      have hu' : Orthonormal 𝕜 u' := by
        rw [orthonormal_iff_ite]
        intro a b
        by_cases ha : a = Fin.last k <;> by_cases hb : b = Fin.last k
        · subst ha hb
          simp only [u', Fin.snoc_last, ↓reduceIte, inner_self_eq_norm_sq_to_K, hwnorm,
            RCLike.ofReal_one, one_pow]
        · subst ha
          have hb_lt : b.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp b.isLt)
            (fun h ↦ hb (Fin.ext h))
          simp only [u', Fin.snoc_last, hsnoc b hb_lt, Ne.symm hb, ↓reduceIte]
          have hmem : u ⟨b.val, hb_lt⟩ ∈ W := Submodule.subset_span ⟨⟨b.val, hb_lt⟩, rfl⟩
          have h0 : inner 𝕜 (u ⟨b.val, hb_lt⟩) w = 0 :=
            (Submodule.mem_orthogonal W w).mp hwW (u ⟨b.val, hb_lt⟩) hmem
          rw [← inner_conj_symm, h0, map_zero]
        · subst hb
          have ha_lt : a.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp a.isLt)
            (fun h ↦ ha (Fin.ext h))
          simp only [u', Fin.snoc_last, hsnoc a ha_lt, ha, ↓reduceIte]
          have hmem : u ⟨a.val, ha_lt⟩ ∈ W := Submodule.subset_span ⟨⟨a.val, ha_lt⟩, rfl⟩
          exact (Submodule.mem_orthogonal W w).mp hwW (u ⟨a.val, ha_lt⟩) hmem
        · have ha_lt : a.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp a.isLt)
            (fun h ↦ ha (Fin.ext h))
          have hb_lt : b.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp b.isLt)
            (fun h ↦ hb (Fin.ext h))
          rw [hsnoc a ha_lt, hsnoc b hb_lt,
            (orthonormal_iff_ite.mp hu) ⟨a.val, ha_lt⟩ ⟨b.val, hb_lt⟩]
          by_cases hab : a = b
          · subst hab; simp
          · have hne : (⟨a.val, ha_lt⟩ : Fin k) ≠ ⟨b.val, hb_lt⟩ := fun h ↦
              hab (Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
            simp [hab, hne]
      refine ⟨u', hu', fun j hj ↦ ?_⟩
      by_cases hjk : j.val < k
      · have hmem := hspan j hjk
        refine Submodule.span_mono ?_ hmem
        rintro _ ⟨a, ha, rfl⟩
        refine ⟨a.castSucc, ha, ?_⟩
        simp [u']
      · have hjeq : j.val = k := by omega
        have hjeq' : j = ⟨k, by omega⟩ := Fin.ext hjeq
        rw [hjeq']
        have hmem := hwspan (by omega)
        refine Submodule.span_mono ?_ hmem
        rintro x (rfl | ⟨a, rfl⟩)
        · exact ⟨Fin.last k, by simp, by simp [u']⟩
        · refine ⟨a.castSucc, Nat.le_of_lt a.isLt, ?_⟩
          simp [u']
  obtain ⟨u, hu, hspan⟩ := hbuild r le_rfl
  let Q : Matrix (Fin p) (Fin r) 𝕜 := Matrix.of fun i a ↦ u a i
  let R : Matrix (Fin r) (Fin q) 𝕜 := Qᴴ * M
  have hQorth : HasOrthonormalCols Q := by
    rw [hasOrthonormalCols_iff_orthonormal]
    exact hu
  have hR_apply : ∀ (a : Fin r) (j : Fin q), R a j = inner 𝕜 (u a) (cols j) := by
    intro a j
    simp only [R, Q, cols, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def, mul_comm]
  have hRupper : IsUpperTriangular R := by
    rw [isUpperTriangular_iff]
    intro a j hja
    rw [hR_apply]
    have hmem : cols j ∈ Submodule.span 𝕜 (u '' {b : Fin r | b.val ≤ j.val}) :=
      hspan j (lt_of_lt_of_le j.isLt hqr)
    have horth_a : u a ∈ (Submodule.span 𝕜 (u '' {b : Fin r | b.val ≤ j.val}))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro x hx
      refine Submodule.span_induction ?_ (by simp) (fun y z _ _ hy hz ↦ by
        rw [inner_add_left, hy, hz, add_zero]) (fun c y _ hy ↦ by
        rw [inner_smul_left, hy, mul_zero]) hx
      rintro _ ⟨b, hb, rfl⟩
      have hba : b ≠ a := fun h ↦ by
        have hv := congrArg Fin.val h
        have hbj : b.val ≤ j.val := hb
        omega
      rw [(orthonormal_iff_ite.mp hu) b a]
      simp [hba]
    have h0 := (Submodule.mem_orthogonal _ _).mp horth_a (cols j) hmem
    rw [← inner_conj_symm, h0, map_zero]
  have hQR : M = Q * R := by
    ext i j
    have hmem : cols j ∈ Submodule.span 𝕜 (Set.range u) :=
      Submodule.span_mono (Set.image_subset_range u _) (hspan j (lt_of_lt_of_le j.isLt hqr))
    have hexp := eq_sum_inner_smul_of_mem_span_orthonormal hu hmem
    have hcoord := congrArg (fun v : EuclideanSpace 𝕜 (Fin p) ↦
      (WithLp.linearEquiv 2 𝕜 (Fin p → 𝕜) v) i) hexp
    rw [map_sum] at hcoord
    simp only [cols, WithLp.linearEquiv_apply, Finset.sum_apply, map_smul, Pi.smul_apply,
      smul_eq_mul] at hcoord
    change M i j = ∑ x : Fin r, inner 𝕜 (u x) (cols j) * (u x).ofLp i at hcoord
    rw [hcoord, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hR_apply, mul_comm]
    rfl
  exact ⟨Q, R, hQorth, hRupper, hQR⟩

/-! ### Appendix B Lemma (`\label{eq:dec_berry}`, `main.tex:670-723`) -/

/-- **Refutation of the literal unguarded Appendix B Lemma (`main.tex:670-706`)**:
when `m = 1` and `k = 2` (violating the `k ≤ m` hypothesis omitted from the Lemma statement and
only introduced at `main.tex:732`), `A = [[1, 0]]` and `B = [[0, 1]]` have `[A; B] = I_2` with
orthonormal columns, yet there exist NO unitaries `U₁, U₂ ∈ U(1)`, `V ∈ U(2)` and real diagonal
matrices `D₁, D₂ ∈ ℝ^{1 × 2}` satisfying eq. — and moreover no
`D = [[D₁, -D₂], [D₂, D₁]] ∈ ℝ^{2 × 4}` can have orthonormal columns. -/
theorem berry_lemma_without_le_counterexample :
    ∃ (A B : Matrix (Fin 1) (Fin 2) ℂ),
      HasOrthonormalCols (stackRows A B) ∧
      (¬∃ (U₁ U₂ : Matrix (Fin 1) (Fin 1) ℂ) (V : Matrix (Fin 2) (Fin 2) ℂ)
          (D₁ D₂ : Matrix (Fin 1) (Fin 2) ℝ),
          U₁ ∈ Matrix.unitaryGroup (Fin 1) ℂ ∧
          U₂ ∈ Matrix.unitaryGroup (Fin 1) ℂ ∧
          V ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
          IsRectDiagonal D₁ ∧ IsRectDiagonal D₂ ∧
          stackRows A B =
            Matrix.fromBlocks U₁ 0 0 U₂ *
              Matrix.fromBlocks (D₁.map Complex.ofReal) (-(D₂.map Complex.ofReal))
                (D₂.map Complex.ofReal) (D₁.map Complex.ofReal) *
              stackRows V 0) ∧
      (∀ (D₁ D₂ : Matrix (Fin 1) (Fin 2) ℝ),
        ¬HasOrthonormalCols (Matrix.fromBlocks D₁ (-D₂) D₂ D₁)) := by
  let A : Matrix (Fin 1) (Fin 2) ℂ := !![1, 0]
  let B : Matrix (Fin 1) (Fin 2) ℂ := !![0, 1]
  refine ⟨A, B, ?_, ?_, ?_⟩
  · rw [hasOrthonormalCols_stackRows_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply]
  · rintro ⟨U₁, U₂, V, D₁, D₂, _, _, _, hD₁, hD₂, heq⟩
    rw [isRectDiagonal_iff] at hD₁ hD₂
    have hD₁01 : D₁ 0 1 = 0 := hD₁ 0 1 (by decide)
    have hD₂01 : D₂ 0 1 = 0 := hD₂ 0 1 (by decide)
    have hA_eq : ∀ j : Fin 2, A 0 j = U₁ 0 0 * (D₁ 0 0 : ℂ) * V 0 j := by
      intro j
      have h := congrFun (congrFun heq (Sum.inl 0)) j
      rw [Matrix.mul_assoc, fromBlocks_mul_stackRows, fromBlocks_mul_stackRows] at h
      simp only [stackRows_inl, Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add] at h
      rw [h]
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.map_apply,
        hD₁01, Complex.ofReal_zero, zero_mul, add_zero]
      ring
    have hB_eq : ∀ j : Fin 2, B 0 j = U₂ 0 0 * (D₂ 0 0 : ℂ) * V 0 j := by
      intro j
      have h := congrFun (congrFun heq (Sum.inr 0)) j
      rw [Matrix.mul_assoc, fromBlocks_mul_stackRows, fromBlocks_mul_stackRows] at h
      simp only [stackRows_inr, Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add] at h
      rw [h]
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.map_apply,
        hD₂01, Complex.ofReal_zero, zero_mul, add_zero]
      ring
    have hA0 := hA_eq 0
    have hA1 := hA_eq 1
    have hB0 := hB_eq 0
    have hB1 := hB_eq 1
    simp only [A, B, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hA0 hA1 hB0 hB1
    have hV00 : V 0 0 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hA0; exact one_ne_zero hA0
    have hU2D2 : U₂ 0 0 * (D₂ 0 0 : ℂ) = 0 := by
      rcases mul_eq_zero.mp hB0.symm with h | h
      · exact h
      · exact absurd h hV00
    rw [hU2D2, zero_mul] at hB1
    exact one_ne_zero hB1
  · intro D₁ D₂ hD
    have hcard := card_le_of_hasOrthonormalCols hD
    simp at hcard

/-- **Appendix B Lemma (`\label{eq:dec_berry}`, `main.tex:670-723`, general `[RCLike 𝕜]`)**:
given `A, B : Matrix (Fin m) (Fin k) 𝕜` with `k ≤ m` such that `[A; B]` has orthonormal columns,
there exist `U₁, U₂ ∈ U(m)`, `V ∈ U(k)`, and real rectangular diagonal `D₁, D₂ ∈ ℝ^{m × k}`
satisfying eq. such that `[[D₁, -D₂], [D₂, D₁]]` has orthonormal
columns. -/
theorem berry_block_isometry_decomp {m k : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hkm : k ≤ m)
    {A B : Matrix (Fin m) (Fin k) 𝕜} (hAB : HasOrthonormalCols (stackRows A B)) :
    ∃ (U₁ U₂ : Matrix (Fin m) (Fin m) 𝕜) (V : Matrix (Fin k) (Fin k) 𝕜)
      (D₁ D₂ : Matrix (Fin m) (Fin k) ℝ),
      U₁ ∈ Matrix.unitaryGroup (Fin m) 𝕜 ∧
      U₂ ∈ Matrix.unitaryGroup (Fin m) 𝕜 ∧
      V ∈ Matrix.unitaryGroup (Fin k) 𝕜 ∧
      IsRectDiagonal D₁ ∧ IsRectDiagonal D₂ ∧
      HasOrthonormalCols (Matrix.fromBlocks D₁ (-D₂) D₂ D₁) ∧
      stackRows A B =
        Matrix.fromBlocks U₁ 0 0 U₂ *
          Matrix.fromBlocks (D₁.map RCLike.ofReal) (-(D₂.map RCLike.ofReal))
            (D₂.map RCLike.ofReal) (D₁.map RCLike.ofReal) *
          stackRows V 0 := by
  have hgram : Aᴴ * A + Bᴴ * B = 1 := (hasOrthonormalCols_stackRows_iff A B).mp hAB
  let H : Matrix (Fin k) (Fin k) 𝕜 := Aᴴ * A
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  let W : Matrix (Fin k) (Fin k) 𝕜 := (hH.eigenvectorUnitary : Matrix (Fin k) (Fin k) 𝕜)
  have hW : W ∈ Matrix.unitaryGroup (Fin k) 𝕜 := hH.eigenvectorUnitary.property
  let V : Matrix (Fin k) (Fin k) 𝕜 := Wᴴ
  have hV : V ∈ Matrix.unitaryGroup (Fin k) 𝕜 := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact (Matrix.mem_unitaryGroup_iff').mp hW
  have hVV : Vᴴ * V = 1 :=
    (hasOrthonormalCols_iff V).mp (hasOrthonormalCols_of_mem_unitaryGroup hV)
  let lam : Fin k → ℝ := hH.eigenvalues
  have hspec : H = Vᴴ * Matrix.diagonal (RCLike.ofReal ∘ lam) * V := by
    have hs := hH.spectral_theorem
    simpa [V, W, lam, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] using hs
  have hlam_bounds : ∀ j : Fin k, 0 ≤ lam j ∧ lam j ≤ 1 := by
    intro j
    let vj : Fin k → 𝕜 := ⇑(hH.eigenvectorBasis j)
    have hv_norm : ∑ i : Fin k, ‖vj i‖ ^ 2 = 1 := by
      have h1 : ‖hH.eigenvectorBasis j‖ = 1 := hH.eigenvectorBasis.orthonormal.1 j
      have h2 := congrArg (fun x : ℝ ↦ x ^ 2) h1
      rw [one_pow, EuclideanSpace.norm_sq_eq] at h2
      simpa [vj] using h2
    have hquad : ∀ M : Matrix (Fin m) (Fin k) 𝕜,
        RCLike.re (dotProduct (star vj) ((Mᴴ * M) *ᵥ vj)) = ∑ i : Fin m, ‖(M *ᵥ vj) i‖ ^ 2 := by
      intro M
      have hvec : star vj ᵥ* Mᴴ = star (M *ᵥ vj) := by
        ext i
        simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
          Matrix.conjTranspose_apply, star_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by rw [star_mul, mul_comm]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec]
      simp only [dotProduct, map_sum, Pi.star_apply, RCLike.star_def, RCLike.conj_mul,
        ← RCLike.ofReal_pow, RCLike.ofReal_re]
    have hlam_eq : lam j = ∑ i : Fin m, ‖(A *ᵥ vj) i‖ ^ 2 := by
      rw [show lam j = RCLike.re (dotProduct (star vj) (H *ᵥ vj)) from hH.eigenvalues_eq j]
      exact hquad A
    have hsum_eq : ∑ i : Fin m, ‖(A *ᵥ vj) i‖ ^ 2 + ∑ i : Fin m, ‖(B *ᵥ vj) i‖ ^ 2 = 1 := by
      rw [← hquad A, ← hquad B, ← map_add, ← dotProduct_add, ← Matrix.add_mulVec, hgram,
        Matrix.one_mulVec]
      simpa only [dotProduct, map_sum, Pi.star_apply, RCLike.star_def, RCLike.conj_mul,
        ← RCLike.ofReal_pow, RCLike.ofReal_re] using hv_norm
    have hB_nonneg : 0 ≤ ∑ i : Fin m, ‖(B *ᵥ vj) i‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hA_nonneg : 0 ≤ ∑ i : Fin m, ‖(A *ᵥ vj) i‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact ⟨hlam_eq ▸ hA_nonneg, by linarith⟩
  let σ₁ : Fin k → ℝ := fun j ↦ Real.sqrt (lam j)
  let σ₂ : Fin k → ℝ := fun j ↦ Real.sqrt (1 - lam j)
  let D₁ : Matrix (Fin m) (Fin k) ℝ := rectDiagonal σ₁
  let D₂ : Matrix (Fin m) (Fin k) ℝ := rectDiagonal σ₂
  let D₁k : Matrix (Fin m) (Fin k) 𝕜 := D₁.map RCLike.ofReal
  let D₂k : Matrix (Fin m) (Fin k) 𝕜 := D₂.map RCLike.ofReal
  have hD₁k_eq : D₁k = rectDiagonal (RCLike.ofReal ∘ σ₁) :=
    rectDiagonal_map σ₁ RCLike.ofReal (map_zero _)
  have hD₂k_eq : D₂k = rectDiagonal (RCLike.ofReal ∘ σ₂) :=
    rectDiagonal_map σ₂ RCLike.ofReal (map_zero _)
  have hgram1 : (D₁k * V)ᴴ * (D₁k * V) = Aᴴ * A := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc D₁kᴴ D₁k V, hD₁k_eq,
      conjTranspose_rectDiagonal_mul_rectDiagonal hkm]
    have hdiag : (fun j : Fin k ↦
        star ((RCLike.ofReal (K := 𝕜) ∘ σ₁) j) * (RCLike.ofReal (K := 𝕜) ∘ σ₁) j) =
        RCLike.ofReal ∘ lam := by
      funext j
      simp only [Function.comp_apply, RCLike.star_def, RCLike.conj_ofReal,
        ← RCLike.ofReal_mul, σ₁, Real.mul_self_sqrt (hlam_bounds j).1]
    rw [hdiag, ← Matrix.mul_assoc, ← hspec]
  have hgram2 : (D₂k * V)ᴴ * (D₂k * V) = Bᴴ * B := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc D₂kᴴ D₂k V, hD₂k_eq,
      conjTranspose_rectDiagonal_mul_rectDiagonal hkm]
    have hdiag : (fun j : Fin k ↦
        star ((RCLike.ofReal (K := 𝕜) ∘ σ₂) j) * (RCLike.ofReal (K := 𝕜) ∘ σ₂) j) =
        fun j ↦ (1 : 𝕜) - RCLike.ofReal (lam j) := by
      funext j
      have h1 : 0 ≤ 1 - lam j := sub_nonneg.mpr (hlam_bounds j).2
      simp only [Function.comp_apply, RCLike.star_def, RCLike.conj_ofReal,
        ← RCLike.ofReal_mul, σ₂, Real.mul_self_sqrt h1, map_sub, map_one]
    rw [hdiag]
    have hdiag_sub : Matrix.diagonal (fun j : Fin k ↦ (1 : 𝕜) - RCLike.ofReal (lam j)) =
        1 - Matrix.diagonal (RCLike.ofReal ∘ lam) := by
      ext i j; by_cases h : i = j <;> simp [h]
    rw [hdiag_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, hVV, ← Matrix.mul_assoc, ← hspec]
    exact (eq_sub_of_add_eq' hgram).symm
  obtain ⟨U₁, hU₁, hU₁_eq⟩ :=
    exists_unitary_mul_eq_of_conjTranspose_mul_eq_rclike (D₁k * V) A hgram1
  obtain ⟨U₂, hU₂, hU₂_eq⟩ :=
    exists_unitary_mul_eq_of_conjTranspose_mul_eq_rclike (D₂k * V) B hgram2
  have hD_orth : HasOrthonormalCols (Matrix.fromBlocks D₁ (-D₂) D₂ D₁) := by
    rw [hasOrthonormalCols_iff, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      ← Matrix.fromBlocks_one]
    have h11 : D₁ᴴ * D₁ + D₂ᴴ * D₂ = 1 := by
      rw [conjTranspose_rectDiagonal_mul_rectDiagonal hkm,
        conjTranspose_rectDiagonal_mul_rectDiagonal hkm]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, star_trivial,
          σ₁, σ₂, Real.mul_self_sqrt (hlam_bounds i).1,
          Real.mul_self_sqrt (sub_nonneg.mpr (hlam_bounds i).2)]
        ring
      · simp [hij]
    have h12 : D₁ᴴ * -D₂ + D₂ᴴ * D₁ = 0 := by
      rw [Matrix.mul_neg, conjTranspose_rectDiagonal_mul_rectDiagonal hkm,
        conjTranspose_rectDiagonal_mul_rectDiagonal hkm]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [mul_comm]
      · simp [hij]
    have h21 : (-D₂)ᴴ * D₁ + D₁ᴴ * D₂ = 0 := by
      rw [Matrix.conjTranspose_neg, Matrix.neg_mul, conjTranspose_rectDiagonal_mul_rectDiagonal hkm,
        conjTranspose_rectDiagonal_mul_rectDiagonal hkm]
      ext i j
      by_cases hij : i = j
      · subst hij; simp [mul_comm]
      · simp [hij]
    have h22 : (-D₂)ᴴ * -D₂ + D₁ᴴ * D₁ = 1 := by
      rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, add_comm, h11]
    rw [h11, h12, h21, h22]
  refine ⟨U₁, U₂, V, D₁, D₂, hU₁, hU₂, hV, isRectDiagonal_rectDiagonal σ₁,
    isRectDiagonal_rectDiagonal σ₂, hD_orth, ?_⟩
  rw [Matrix.mul_assoc, fromBlocks_mul_stackRows, fromBlocks_mul_stackRows]
  simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add]
  change stackRows A B = stackRows (U₁ * (D₁k * V)) (U₂ * (D₂k * V))
  rw [hU₁_eq, hU₂_eq]

/-- Complex specialization of the Appendix B Lemma (`\label{eq:dec_berry}`, `main.tex:670-704`). -/
theorem berry_block_isometry_decomp_complex {m k : ℕ} (hkm : k ≤ m)
    {A B : Matrix (Fin m) (Fin k) ℂ} (hAB : HasOrthonormalCols (stackRows A B)) :
    ∃ (U₁ U₂ : Matrix (Fin m) (Fin m) ℂ) (V : Matrix (Fin k) (Fin k) ℂ)
      (D₁ D₂ : Matrix (Fin m) (Fin k) ℝ),
      U₁ ∈ Matrix.unitaryGroup (Fin m) ℂ ∧
      U₂ ∈ Matrix.unitaryGroup (Fin m) ℂ ∧
      V ∈ Matrix.unitaryGroup (Fin k) ℂ ∧
      IsRectDiagonal D₁ ∧ IsRectDiagonal D₂ ∧
      HasOrthonormalCols (Matrix.fromBlocks D₁ (-D₂) D₂ D₁) ∧
      stackRows A B =
        Matrix.fromBlocks U₁ 0 0 U₂ *
          Matrix.fromBlocks (D₁.map Complex.ofReal) (-(D₂.map Complex.ofReal))
            (D₂.map Complex.ofReal) (D₁.map Complex.ofReal) *
          stackRows V 0 :=
  berry_block_isometry_decomp hkm hAB

/-- Real orthogonal specialization of the Appendix B Lemma (`main.tex:705`): when `A, B` are real,
all matrices `U₁, U₂ ∈ O(m)`, `V ∈ O(k)`, `D₁, D₂ ∈ ℝ^{m × k}` are real. -/
theorem berry_block_isometry_decomp_real {m k : ℕ} (hkm : k ≤ m)
    {A B : Matrix (Fin m) (Fin k) ℝ} (hAB : HasOrthonormalCols (stackRows A B)) :
    ∃ (U₁ U₂ : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin k) (Fin k) ℝ)
      (D₁ D₂ : Matrix (Fin m) (Fin k) ℝ),
      U₁ ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
      U₂ ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
      V ∈ Matrix.orthogonalGroup (Fin k) ℝ ∧
      IsRectDiagonal D₁ ∧ IsRectDiagonal D₂ ∧
      HasOrthonormalCols (Matrix.fromBlocks D₁ (-D₂) D₂ D₁) ∧
      stackRows A B =
        Matrix.fromBlocks U₁ 0 0 U₂ *
          Matrix.fromBlocks D₁ (-D₂) D₂ D₁ *
          stackRows V 0 := by
  obtain ⟨U₁, U₂, V, D₁, D₂, hU₁, hU₂, hV, hD₁, hD₂, hDorth, heq⟩ :=
    berry_block_isometry_decomp (𝕜 := ℝ) hkm hAB
  refine ⟨U₁, U₂, V, D₁, D₂, hU₁, hU₂, hV, hD₁, hD₂, hDorth, ?_⟩
  simpa using heq

/-- **Rank-deficient QR counterexample (`main.tex:726`)**: for `m = k = 2`, take `A = diag(1, 0)`
and rank-1 `B = [[0, 0], [0, 1]]` with `V = I`. A valid QR factorization `B = Q * R` with
orthogonal `Q` and upper-triangular `R` can have a **non-diagonal** `R` (`R = [[0, 1], [0, 0]]`),
explaining why Rupprecht & Wölk replace Berry et al.'s QR step by a polar decomposition. -/
theorem qr_rank_deficient_not_diagonal_witness :
    ∃ (A B Q R : Matrix (Fin 2) (Fin 2) ℝ),
      HasOrthonormalCols (stackRows A B) ∧
      Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧
      IsUpperTriangular R ∧
      B = Q * R ∧
      ¬IsRectDiagonal R := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  let R : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]
  refine ⟨A, B, Q, R, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hasOrthonormalCols_stackRows_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [Matrix.orthogonalGroup, Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [isUpperTriangular_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [R]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Q, R, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [isRectDiagonal_iff]
    intro h
    have h01 := h 0 1 (by decide)
    simp [R] at h01

/-! ### 4-Block Berry et al. Site-Isometry Decomposition (`main.tex:729-957`) -/

/-- **Refutation of the `(4, 4)` zero block in `main.tex:883`**:
the printed fifth factor `diag(I, W₁, W₁, 0)` is never unitary (or orthogonal) for any `m ≥ 1`.
Replacing the `(4, 4)` block by `I` restores unitarity and matches Figure 5
(`fig:decomposition_berry`). -/
theorem berry_fifth_factor_zero_block_not_unitary {m : ℕ} (hm : 1 ≤ m) {𝕜 : Type*}
    [CommRing 𝕜] [Nontrivial 𝕜] [StarRing 𝕜] (W₁ : Matrix (Fin m) (Fin m) 𝕜) :
    blockDiag4 ![1, W₁, W₁, 0] ∉ Matrix.unitaryGroup (Fin 4 × Fin m) 𝕜 := by
  intro hU
  have hgram : (blockDiag4 ![1, W₁, W₁, 0])ᴴ * blockDiag4 ![1, W₁, W₁, 0] = 1 :=
    (hasOrthonormalCols_iff _).mp (hasOrthonormalCols_of_mem_unitaryGroup hU)
  let p : Fin 4 × Fin m := (3, ⟨0, hm⟩)
  have h1 := congrFun (congrFun hgram p) p
  simp only [p, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Fintype.sum_prod_type, blockDiag4_apply] at h1
  have h0 : (∑ a : Fin 4, ∑ r : Fin m,
      star (if a = (3 : Fin 4) then (![1, W₁, W₁, 0] : Fin 4 → Matrix (Fin m) (Fin m) 𝕜) a
        r ⟨0, hm⟩ else 0) *
      (if a = (3 : Fin 4) then (![1, W₁, W₁, 0] : Fin 4 → Matrix (Fin m) (Fin m) 𝕜) a
        r ⟨0, hm⟩ else 0)) = 0 := by
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases ha : a = 3
    · subst ha; simp
    · simp [ha]
  rw [h0] at h1
  exact zero_ne_one h1

/-- Embed a `k × k` unitary `V` (`k ≤ m`) into `Matrix (Fin m) (Fin m) 𝕜` as
`diag(V, I_{m - k})`. -/
def padUnitary {m k : ℕ} {𝕜 : Type*} [Zero 𝕜] [One 𝕜]
    (V : Matrix (Fin k) (Fin k) 𝕜) : Matrix (Fin m) (Fin m) 𝕜 :=
  Matrix.of fun i j ↦
    if hi : i.val < k then
      if hj : j.val < k then V ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if i = j then 1 else 0

theorem padUnitary_mem_unitaryGroup {m k : ℕ} {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]
    (hkm : k ≤ m) {V : Matrix (Fin k) (Fin k) 𝕜} (hV : V ∈ Matrix.unitaryGroup (Fin k) 𝕜) :
    padUnitary (m := m) V ∈ Matrix.unitaryGroup (Fin m) 𝕜 := by
  have hVV : Vᴴ * V = 1 :=
    (hasOrthonormalCols_iff V).mp (hasOrthonormalCols_of_mem_unitaryGroup hV)
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  simp only [star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, padUnitary, Matrix.of_apply]
  by_cases hi : i.val < k <;> by_cases hj : j.val < k
  · have hterm : ∀ x : Fin m,
        star (if hx : x.val < k then V ⟨x.val, hx⟩ ⟨i.val, hi⟩ else if x = i then 1 else 0) *
          (if hx : x.val < k then V ⟨x.val, hx⟩ ⟨j.val, hj⟩ else if x = j then 1 else 0) =
        if hx : x.val < k then star (V ⟨x.val, hx⟩ ⟨i.val, hi⟩) * V ⟨x.val, hx⟩ ⟨j.val, hj⟩
        else 0 := by
      intro x
      by_cases hx : x.val < k
      · simp [hx]
      · have hxi : x ≠ i := fun h ↦ hx (h ▸ hi)
        simp [hx, hxi]
    simp only [hi, hj, ↓reduceDIte]
    simp_rw [hterm]
    have hsum : (∑ x : Fin m, if hx : x.val < k then
          star (V ⟨x.val, hx⟩ ⟨i.val, hi⟩) * V ⟨x.val, hx⟩ ⟨j.val, hj⟩ else 0) =
        ∑ y : Fin k, star (V y ⟨i.val, hi⟩) * V y ⟨j.val, hj⟩ := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin m ↦ x.val < k)]
      have hrest : (∑ x ∈ Finset.univ.filter (fun x : Fin m ↦ ¬x.val < k),
          if hx : x.val < k then
            star (V ⟨x.val, hx⟩ ⟨i.val, hi⟩) * V ⟨x.val, hx⟩ ⟨j.val, hj⟩ else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hlt : ¬x.val < k := (Finset.mem_filter.mp hx).2
        simp [hlt]
      rw [hrest, add_zero]
      refine Finset.sum_bij'
        (fun x hx ↦ ⟨x.val, (Finset.mem_filter.mp hx).2⟩)
        (fun y _ ↦ ⟨y.val, lt_of_lt_of_le y.isLt hkm⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun y _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.isLt⟩)
        (fun _ _ ↦ Fin.ext rfl)
        (fun _ _ ↦ Fin.ext rfl)
        (fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2])
    rw [hsum]
    have hV' := congrFun (congrFun hVV ⟨i.val, hi⟩) ⟨j.val, hj⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hV'
    rw [hV']
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨i.val, hi⟩ : Fin k) ≠ ⟨j.val, hj⟩ := fun h ↦
        hij (Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
      simp [hij, hne]
  · simp only [hi, hj, ↓reduceDIte]
    have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
    simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : x.val < k
    · simp [hx]
    · have hxi : x ≠ i := fun h ↦ hx (h ▸ hi)
      simp [hx, hxi]
  · simp only [hi, hj, ↓reduceDIte]
    have hij : i ≠ j := fun h ↦ hi (h.symm ▸ hj)
    simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : x.val < k
    · simp [hx]
    · have hxj : x ≠ j := fun h ↦ hx (h ▸ hj)
      simp [hx, hxj]
  · simp only [hi, hj, ↓reduceDIte]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro x _ hxi
        by_cases hx : x.val < k <;> simp [hx, hxi]
      · intro h; exact absurd (Finset.mem_univ i) h
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hx : x.val < k
      · simp [hx]
      · by_cases hxi : x = i
        · subst hxi; simp [hx, hij]
        · simp [hx, hxi]

private def padDiagCos {m k : ℕ} (D₁ : Matrix (Fin m) (Fin k) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun i ↦ if h : i.val < k then D₁ i ⟨i.val, h⟩ else 1

private def padDiagSin {m k : ℕ} (D₁' : Matrix (Fin m) (Fin k) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun i ↦ if h : i.val < k then D₁' i ⟨i.val, h⟩ else 0

private theorem padDiag_orth {m k : ℕ} (hkm : k ≤ m)
    {D₁r D₁r' : Matrix (Fin m) (Fin k) ℝ}
    (hD₁r : IsRectDiagonal D₁r) (hD₁r' : IsRectDiagonal D₁r')
    (hD₁r_orth : HasOrthonormalCols (Matrix.fromBlocks D₁r (-D₁r') D₁r' D₁r)) :
    HasOrthonormalCols
      (Matrix.fromBlocks (padDiagCos D₁r) (-(padDiagSin D₁r'))
        (padDiagSin D₁r') (padDiagCos D₁r)) := by
  let D₁ := padDiagCos D₁r
  let D₁' := padDiagSin D₁r'
  rw [hasOrthonormalCols_iff, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one] at hD₁r_orth ⊢
  have h11r : D₁rᴴ * D₁r + D₁r'ᴴ * D₁r' = 1 := by
    ext i j; exact congrFun (congrFun hD₁r_orth (Sum.inl i)) (Sum.inl j)
  rw [isRectDiagonal_iff] at hD₁r hD₁r'
  have hsq : ∀ i : Fin k, D₁r ⟨i.val, lt_of_lt_of_le i.isLt hkm⟩ i *
      D₁r ⟨i.val, lt_of_lt_of_le i.isLt hkm⟩ i +
      D₁r' ⟨i.val, lt_of_lt_of_le i.isLt hkm⟩ i *
      D₁r' ⟨i.val, lt_of_lt_of_le i.isLt hkm⟩ i = 1 := by
    intro i
    have h := congrFun (congrFun h11r i) i
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
      Matrix.one_apply_eq] at h
    let i' : Fin m := ⟨i.val, lt_of_lt_of_le i.isLt hkm⟩
    rw [Finset.sum_eq_single i', Finset.sum_eq_single i'] at h
    · exact h
    · intro b _ hb; have hne : b.val ≠ i.val := fun e ↦ hb (Fin.ext e); simp [hD₁r' b i hne]
    · intro hm'; exact absurd (Finset.mem_univ i') hm'
    · intro b _ hb; have hne : b.val ≠ i.val := fun e ↦ hb (Fin.ext e); simp [hD₁r b i hne]
    · intro hm'; exact absurd (Finset.mem_univ i') hm'
  have hD1H : D₁ᴴ = D₁ := by
    ext i j
    by_cases h : i = j
    · subst h; simp [D₁, padDiagCos]
    · simp [D₁, padDiagCos, h, Ne.symm h]
  have hD1'H : D₁'ᴴ = D₁' := by
    ext i j
    by_cases h : i = j
    · subst h; simp [D₁', padDiagSin]
    · simp [D₁', padDiagSin, h, Ne.symm h]
  have h11 : D₁ᴴ * D₁ + D₁'ᴴ * D₁' = 1 := by
    rw [hD1H, hD1'H]
    ext i j
    simp only [D₁, D₁', padDiagCos, padDiagSin, Matrix.diagonal_mul_diagonal, Matrix.add_apply,
      Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      by_cases hi : i.val < k
      · simp only [hi, ↓reduceDIte]
        exact hsq ⟨i.val, hi⟩
      · simp [hi]
    · simp [hij]
  have h12 : D₁ᴴ * -D₁' + D₁'ᴴ * D₁ = 0 := by
    rw [Matrix.mul_neg, hD1H, hD1'H]
    ext i j
    simp only [D₁, D₁', padDiagCos, padDiagSin, Matrix.diagonal_mul_diagonal, Matrix.add_apply,
      Matrix.neg_apply, Matrix.diagonal_apply, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; ring
    · simp [hij]
  have h21 : (-D₁')ᴴ * D₁ + D₁ᴴ * D₁' = 0 := by
    rw [Matrix.conjTranspose_neg, Matrix.neg_mul, hD1H, hD1'H]
    ext i j
    simp only [D₁, D₁', padDiagCos, padDiagSin, Matrix.diagonal_mul_diagonal, Matrix.add_apply,
      Matrix.neg_apply, Matrix.diagonal_apply, Matrix.zero_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; ring
    · simp [hij]
  have h22 : (-D₁')ᴴ * -D₁' + D₁ᴴ * D₁ = 1 := by
    rw [Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, add_comm, h11]
  change Matrix.fromBlocks (D₁ᴴ * D₁ + D₁'ᴴ * D₁') (D₁ᴴ * -D₁' + D₁'ᴴ * D₁)
      ((-D₁')ᴴ * D₁ + D₁ᴴ * D₁') ((-D₁')ᴴ * -D₁' + D₁ᴴ * D₁) = _
  rw [h11, h12, h21, h22]

private theorem diag_pair_rclike_props {m : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {E₁ E₂ : Matrix (Fin m) (Fin m) ℝ}
    (hE₁ : IsRectDiagonal E₁) (hE₂ : IsRectDiagonal E₂)
    (hEo : HasOrthonormalCols (Matrix.fromBlocks E₁ (-E₂) E₂ E₁)) :
    (E₁.map (RCLike.ofReal (K := 𝕜)))ᴴ * E₁.map RCLike.ofReal +
      (E₂.map (RCLike.ofReal (K := 𝕜)))ᴴ * E₂.map RCLike.ofReal = 1 ∧
    (E₁.map (RCLike.ofReal (K := 𝕜)))ᴴ * E₂.map RCLike.ofReal =
      (E₂.map (RCLike.ofReal (K := 𝕜)))ᴴ * E₁.map RCLike.ofReal := by
  rw [hasOrthonormalCols_iff, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one] at hEo
  have h11_real : E₁ᴴ * E₁ + E₂ᴴ * E₂ = 1 := by
    ext i j
    exact congrFun (congrFun hEo (Sum.inl i)) (Sum.inl j)
  refine ⟨?_, ?_⟩
  · ext i j
    have h := congrFun (congrFun h11_real i) j
    have hc := congrArg (RCLike.ofReal (K := 𝕜)) h
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
      Matrix.one_apply, map_add, map_sum, map_mul, apply_ite RCLike.ofReal, map_one,
      map_zero] at hc ⊢
    simpa [Matrix.map_apply, RCLike.star_def, RCLike.conj_ofReal] using hc
  · rw [isRectDiagonal_iff] at hE₁ hE₂
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply,
        RCLike.star_def, RCLike.conj_ofReal]
      refine Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    · have hzero : ∀ X Y : Matrix (Fin m) (Fin m) ℝ,
          (∀ a b : Fin m, a.val ≠ b.val → X a b = 0) →
          (∀ a b : Fin m, a.val ≠ b.val → Y a b = 0) →
          ((X.map (RCLike.ofReal (K := 𝕜)))ᴴ * Y.map (RCLike.ofReal (K := 𝕜))) i j = 0 := by
        intro X Y hX hY
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hxi : x = i
        · subst hxi
          have hne : x.val ≠ j.val := fun h ↦ hij (Fin.ext h)
          simp [hY x j hne]
        · have hne : x.val ≠ i.val := fun h ↦ hxi (Fin.ext h)
          simp [hX x i hne]
      rw [hzero E₁ E₂ hE₁ hE₂, hzero E₂ E₁ hE₂ hE₁]

/-- **Repaired 7-factor Berry et al. unitary/orthogonal site decomposition (`main.tex:729-906`)**:
for any four `m × k` blocks `A₁, A₂, A₃, A₄` (`k ≤ m`) whose vertical stack `[A₁; A₂; A₃; A₄]` has
orthonormal columns (`A₁ᴴ A₁ + A₂ᴴ A₂ + A₃ᴴ A₃ + A₄ᴴ A₄ = 1`), and any choice of free unitary
`W₃ ∈ U(m)`, there exist `U₁, U₂, U₃, U₄, W₁, W₂ ∈ U(m)`, `V ∈ U(k)`, and real diagonal `m × m`
matrices `D₁, D₁', D₂, D₂', D₃, D₃'` such that all 7 `4m × 4m` block factors `F₁, ..., F₇` (with
the repaired `(4, 4)` block `I` in `F₅ = diag(I, W₁, W₁, I)`) are unitary/orthogonal, and the
first `k` columns of `F₁ * F₂ * F₃ * F₄ * F₅ * F₆ * F₇` reproduce `[A₁; A₂; A₃; A₄]`. -/
theorem berry_four_block_unitary_decomp {m k : ℕ} {𝕜 : Type*} [RCLike 𝕜] (hkm : k ≤ m)
    (A : Fin 4 → Matrix (Fin m) (Fin k) 𝕜)
    (hA : ∑ a : Fin 4, (A a)ᴴ * A a = 1)
    (W₃ : Matrix (Fin m) (Fin m) 𝕜) (hW₃ : W₃ ∈ Matrix.unitaryGroup (Fin m) 𝕜) :
    ∃ (U : Fin 4 → Matrix (Fin m) (Fin m) 𝕜) (W₁ W₂ : Matrix (Fin m) (Fin m) 𝕜)
      (V : Matrix (Fin k) (Fin k) 𝕜) (D₁ D₁' D₂ D₂' D₃ D₃' : Matrix (Fin m) (Fin m) ℝ),
      (∀ a : Fin 4, U a ∈ Matrix.unitaryGroup (Fin m) 𝕜) ∧
      W₁ ∈ Matrix.unitaryGroup (Fin m) 𝕜 ∧ W₂ ∈ Matrix.unitaryGroup (Fin m) 𝕜 ∧
      V ∈ Matrix.unitaryGroup (Fin k) 𝕜 ∧ IsRectDiagonal D₁ ∧ IsRectDiagonal D₁' ∧
      IsRectDiagonal D₂ ∧ IsRectDiagonal D₂' ∧ IsRectDiagonal D₃ ∧ IsRectDiagonal D₃' ∧
      let F₁ := blockDiag4 U
      let F₂ := block2x2Rot4 (2 : Fin 4) (3 : Fin 4)
        (D₃.map RCLike.ofReal) (D₃'.map RCLike.ofReal)
      let F₃ := blockDiag4 ![1, 1, W₂, W₃]
      let F₄ := block2x2Rot4 (1 : Fin 4) (2 : Fin 4)
        (D₂.map RCLike.ofReal) (D₂'.map RCLike.ofReal)
      let F₅ := blockDiag4 ![1, W₁, W₁, 1]
      let F₆ := block4x4 fun a b ↦
        if (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 3) then
          D₁.map RCLike.ofReal
        else if (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3) then -(D₁'.map RCLike.ofReal)
        else if (a = 1 ∧ b = 0) ∨ (a = 3 ∧ b = 2) then D₁'.map RCLike.ofReal
        else 0
      let Vtilde := padUnitary (m := m) V
      let F₇ := blockDiag4 ![Vtilde, Vtilde, Vtilde, Vtilde]
      F₁ ∈ Matrix.unitaryGroup (Fin 4 × Fin m) 𝕜 ∧ F₂ ∈ Matrix.unitaryGroup (Fin 4 × Fin m) 𝕜 ∧
      F₃ ∈ Matrix.unitaryGroup (Fin 4 × Fin m) 𝕜 ∧ F₄ ∈ Matrix.unitaryGroup (Fin 4 × Fin m) 𝕜 ∧
      F₅ ∈ Matrix.unitaryGroup (Fin 4 × Fin m) 𝕜 ∧ F₆ ∈ Matrix.unitaryGroup (Fin 4 × Fin m) 𝕜 ∧
      F₇ ∈ Matrix.unitaryGroup (Fin 4 × Fin m) 𝕜 ∧
      ∀ (a : Fin 4) (i : Fin m) (j : Fin k),
        (F₁ * F₂ * F₃ * F₄ * F₅ * F₆ * F₇) (a, i) (0, ⟨j.val, lt_of_lt_of_le j.isLt hkm⟩) =
          A a i j := by
  -- Step 1: QR on `[A 1; A 2; A 3]` (`3m × k`) with `r = m`.
  let M3 : Matrix (Fin (3 * m)) (Fin k) 𝕜 := Matrix.of fun i j ↦
    if h1 : i.val < m then A 1 ⟨i.val, h1⟩ j
    else if h2 : i.val < 2 * m then A 2 ⟨i.val - m, by omega⟩ j
    else A 3 ⟨i.val - 2 * m, by omega⟩ j
  obtain ⟨Q₃, R₂, hQ₃, _, hM3⟩ := exists_qr_rect hkm (by omega : m ≤ 3 * m) M3
  let B₂ : Matrix (Fin m) (Fin m) 𝕜 := Matrix.of fun i j ↦ Q₃ ⟨i.val, by omega⟩ j
  let B₃ : Matrix (Fin m) (Fin m) 𝕜 := Matrix.of fun i j ↦ Q₃ ⟨m + i.val, by omega⟩ j
  let B₄ : Matrix (Fin m) (Fin m) 𝕜 := Matrix.of fun i j ↦ Q₃ ⟨2 * m + i.val, by omega⟩ j
  have hB2_R2 : B₂ * R₂ = A 1 := by
    ext i j
    have h := congrFun (congrFun hM3 ⟨i.val, by omega⟩) j
    simpa [M3, B₂, Matrix.mul_apply, i.isLt] using h.symm
  have hB3_R2 : B₃ * R₂ = A 2 := by
    ext i j
    have hi := i.isLt
    have h := congrFun (congrFun hM3 ⟨m + i.val, by omega⟩) j
    have h1 : ¬m + i.val < m := by omega
    have h2 : m + i.val < 2 * m := by omega
    have hsub : m + i.val - m = i.val := by omega
    simpa [M3, B₃, Matrix.mul_apply, h1, h2, hsub] using h.symm
  have hB4_R2 : B₄ * R₂ = A 3 := by
    ext i j
    have hi := i.isLt
    have h := congrFun (congrFun hM3 ⟨2 * m + i.val, by omega⟩) j
    have h1 : ¬2 * m + i.val < m := by omega
    have h2 : ¬2 * m + i.val < 2 * m := by omega
    have hsub : 2 * m + i.val - 2 * m = i.val := by omega
    simpa [M3, B₄, Matrix.mul_apply, h1, h2, hsub] using h.symm
  have hB_gram : B₂ᴴ * B₂ + B₃ᴴ * B₃ + B₄ᴴ * B₄ = 1 := by
    have hQ3' : Q₃ᴴ * Q₃ = 1 := (hasOrthonormalCols_iff _).mp hQ₃
    ext i j
    have h := congrFun (congrFun hQ3' i) j
    rw [← h]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, B₂, B₃, B₄,
      Matrix.of_apply]
    let f : Fin (3 * m) → 𝕜 := fun x ↦ star (Q₃ x i) * Q₃ x j
    have hsplit : ∑ x : Fin (3 * m), f x =
        (∑ x : Fin m, f ⟨x.val, by omega⟩) +
        (∑ x : Fin m, f ⟨m + x.val, by omega⟩) +
        (∑ x : Fin m, f ⟨2 * m + x.val, by omega⟩) := by
      let e : Fin 3 × Fin m ≃ Fin (3 * m) := finProdFinEquiv
      rw [← Equiv.sum_comp e f, Fintype.sum_prod_type, Fin.sum_univ_three]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        congr 1; apply Fin.ext; simp [e, finProdFinEquiv]; omega
      · refine Finset.sum_congr rfl fun x _ ↦ ?_
        congr 1; apply Fin.ext; simp [e, finProdFinEquiv]; omega
    exact hsplit.symm
  have hA1_R2 : HasOrthonormalCols (stackRows (A 0) R₂) := by
    rw [hasOrthonormalCols_stackRows_iff]
    have h4 : (A 0)ᴴ * A 0 + (A 1)ᴴ * A 1 + (A 2)ᴴ * A 2 + (A 3)ᴴ * A 3 = 1 := by
      simpa [Fin.sum_univ_four, add_assoc] using hA
    calc
      (A 0)ᴴ * A 0 + R₂ᴴ * R₂
      _ = (A 0)ᴴ * A 0 + R₂ᴴ * (B₂ᴴ * B₂ + B₃ᴴ * B₃ + B₄ᴴ * B₄) * R₂ := by
            rw [hB_gram, Matrix.mul_one]
      _ = (A 0)ᴴ * A 0 + (B₂ * R₂)ᴴ * (B₂ * R₂) + (B₃ * R₂)ᴴ * (B₃ * R₂) +
            (B₄ * R₂)ᴴ * (B₄ * R₂) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_mul,
              Matrix.mul_assoc, add_assoc]
      _ = 1 := by rw [hB2_R2, hB3_R2, hB4_R2, h4]
  -- Step 2: QR on `[B₃; B₄]` (`2m × m`) with `r = m`.
  let M2 : Matrix (Fin (2 * m)) (Fin m) 𝕜 := Matrix.of fun i j ↦
    if h1 : i.val < m then B₃ ⟨i.val, h1⟩ j else B₄ ⟨i.val - m, by omega⟩ j
  obtain ⟨Q₂, S₃, hQ₂, _, hM2⟩ := exists_qr_rect le_rfl (by omega : m ≤ 2 * m) M2
  let C₃ : Matrix (Fin m) (Fin m) 𝕜 := Matrix.of fun i j ↦ Q₂ ⟨i.val, by omega⟩ j
  let C₄ : Matrix (Fin m) (Fin m) 𝕜 := Matrix.of fun i j ↦ Q₂ ⟨m + i.val, by omega⟩ j
  have hC3_S3 : C₃ * S₃ = B₃ := by
    ext i j
    have h := congrFun (congrFun hM2 ⟨i.val, by omega⟩) j
    simpa [M2, C₃, Matrix.mul_apply, i.isLt] using h.symm
  have hC4_S3 : C₄ * S₃ = B₄ := by
    ext i j
    have hi := i.isLt
    have h := congrFun (congrFun hM2 ⟨m + i.val, by omega⟩) j
    have h1 : ¬m + i.val < m := by omega
    have hsub : m + i.val - m = i.val := by omega
    simpa [M2, C₄, Matrix.mul_apply, h1, hsub] using h.symm
  have hC_gram : C₃ᴴ * C₃ + C₄ᴴ * C₄ = 1 := by
    have hQ2' : Q₂ᴴ * Q₂ = 1 := (hasOrthonormalCols_iff _).mp hQ₂
    ext i j
    have h := congrFun (congrFun hQ2' i) j
    rw [← h]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, C₃, C₄,
      Matrix.of_apply]
    let f : Fin (2 * m) → 𝕜 := fun x ↦ star (Q₂ x i) * Q₂ x j
    have hsplit : ∑ x : Fin (2 * m), f x =
        (∑ x : Fin m, f ⟨x.val, by omega⟩) + (∑ x : Fin m, f ⟨m + x.val, by omega⟩) := by
      let e : Fin 2 × Fin m ≃ Fin (2 * m) := finProdFinEquiv
      rw [← Equiv.sum_comp e f, Fintype.sum_prod_type, Fin.sum_univ_two]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      congr 1; apply Fin.ext; simp [e, finProdFinEquiv]; omega
    exact hsplit.symm
  have hC3_C4 : HasOrthonormalCols (stackRows C₃ C₄) :=
    (hasOrthonormalCols_stackRows_iff C₃ C₄).mpr hC_gram
  have hB2_S3 : HasOrthonormalCols (stackRows B₂ S₃) := by
    rw [hasOrthonormalCols_stackRows_iff]
    calc
      B₂ᴴ * B₂ + S₃ᴴ * S₃
      _ = B₂ᴴ * B₂ + S₃ᴴ * (C₃ᴴ * C₃ + C₄ᴴ * C₄) * S₃ := by rw [hC_gram, Matrix.mul_one]
      _ = B₂ᴴ * B₂ + (C₃ * S₃)ᴴ * (C₃ * S₃) + (C₄ * S₃)ᴴ * (C₄ * S₃) := by
            simp only [Matrix.mul_add, Matrix.add_mul, Matrix.conjTranspose_mul,
              Matrix.mul_assoc, add_assoc]
      _ = 1 := by rw [hC3_S3, hC4_S3, hB_gram]
  -- Step 3: Three applications of the Appendix B Lemma.
  obtain ⟨U₁, U', V, D₁r, D₁r', hU₁, hU', hV, hD₁r, hD₁r', hD₁r_orth, hdec1⟩ :=
    berry_block_isometry_decomp hkm hA1_R2
  obtain ⟨U₂, U_mid, V', D₂, D₂', hU₂, hU_mid, hV', hD₂, hD₂', hD₂_orth, hdec2⟩ :=
    berry_block_isometry_decomp le_rfl hB2_S3
  obtain ⟨U₃, U₄, V'', D₃, D₃', hU₃, hU₄, hV'', hD₃, hD₃', hD₃_orth, hdec3⟩ :=
    berry_block_isometry_decomp le_rfl hC3_C4
  have hextract : ∀ {p q : ℕ} {X Y : Matrix (Fin p) (Fin q) 𝕜}
      {P₁ P₂ : Matrix (Fin p) (Fin p) 𝕜} {Q : Matrix (Fin q) (Fin q) 𝕜}
      {E₁ E₂ : Matrix (Fin p) (Fin q) 𝕜},
      stackRows X Y = Matrix.fromBlocks P₁ 0 0 P₂ * Matrix.fromBlocks E₁ (-E₂) E₂ E₁ *
        stackRows Q 0 →
      X = P₁ * E₁ * Q ∧ Y = P₂ * E₂ * Q := by
    intro p q X Y P₁ P₂ Q E₁ E₂ h
    rw [Matrix.mul_assoc, fromBlocks_mul_stackRows, fromBlocks_mul_stackRows] at h
    simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, zero_add] at h
    refine ⟨?_, ?_⟩
    · ext i j; have h' := congrFun (congrFun h (Sum.inl i)) j
      simpa [Matrix.mul_assoc] using h'
    · ext i j; have h' := congrFun (congrFun h (Sum.inr i)) j
      simpa [Matrix.mul_assoc] using h'
  obtain ⟨hA0_eq, hR2_eq⟩ := hextract hdec1
  obtain ⟨hB2_eq, hS3_eq⟩ := hextract hdec2
  obtain ⟨hC3_eq, hC4_eq⟩ := hextract hdec3
  let D₁ := padDiagCos D₁r
  let D₁' := padDiagSin D₁r'
  have hD₁_diag : IsRectDiagonal D₁ := by
    rw [isRectDiagonal_iff]
    intro i j hij
    have hne : i ≠ j := fun h ↦ hij (congrArg Fin.val h)
    simp [D₁, padDiagCos, Matrix.diagonal_apply_ne _ hne]
  have hD₁'_diag : IsRectDiagonal D₁' := by
    rw [isRectDiagonal_iff]
    intro i j hij
    have hne : i ≠ j := fun h ↦ hij (congrArg Fin.val h)
    simp [D₁', padDiagSin, Matrix.diagonal_apply_ne _ hne]
  have hD₁_orth : HasOrthonormalCols (Matrix.fromBlocks D₁ (-D₁') D₁' D₁) :=
    padDiag_orth hkm hD₁r hD₁r' hD₁r_orth
  obtain ⟨hD₁_sum, hD₁_comm⟩ := diag_pair_rclike_props (𝕜 := 𝕜) hD₁_diag hD₁'_diag hD₁_orth
  obtain ⟨hD₂_sum, hD₂_comm⟩ := diag_pair_rclike_props (𝕜 := 𝕜) hD₂ hD₂' hD₂_orth
  obtain ⟨hD₃_sum, hD₃_comm⟩ := diag_pair_rclike_props (𝕜 := 𝕜) hD₃ hD₃' hD₃_orth
  let U : Fin 4 → Matrix (Fin m) (Fin m) 𝕜 := ![U₁, U₂, U₃, U₄]
  let W₁ : Matrix (Fin m) (Fin m) 𝕜 := V' * U'
  let W₂ : Matrix (Fin m) (Fin m) 𝕜 := V'' * U_mid
  have hU_mem : ∀ a : Fin 4, U a ∈ Matrix.unitaryGroup (Fin m) 𝕜 := by
    intro a; fin_cases a <;> assumption
  have hW₁ : W₁ ∈ Matrix.unitaryGroup (Fin m) 𝕜 :=
    (Matrix.unitaryGroup (Fin m) 𝕜).mul_mem hV' hU'
  have hW₂ : W₂ ∈ Matrix.unitaryGroup (Fin m) 𝕜 :=
    (Matrix.unitaryGroup (Fin m) 𝕜).mul_mem hV'' hU_mid
  have h1m : (1 : Matrix (Fin m) (Fin m) 𝕜) ∈ Matrix.unitaryGroup (Fin m) 𝕜 :=
    (Matrix.unitaryGroup (Fin m) 𝕜).one_mem
  have hVt : padUnitary (m := m) V ∈ Matrix.unitaryGroup (Fin m) 𝕜 :=
    padUnitary_mem_unitaryGroup hkm hV
  refine ⟨U, W₁, W₂, V, D₁, D₁', D₂, D₂', D₃, D₃', hU_mem, hW₁, hW₂, hV,
    hD₁_diag, hD₁'_diag, hD₂, hD₂', hD₃, hD₃', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact blockDiag4_mem_unitaryGroup hU_mem
  · exact block2x2Rot4_mem_unitaryGroup (by decide) hD₃_sum hD₃_comm
  · exact blockDiag4_mem_unitaryGroup (fun a ↦ by fin_cases a <;> assumption)
  · exact block2x2Rot4_mem_unitaryGroup (by decide) hD₂_sum hD₂_comm
  · exact blockDiag4_mem_unitaryGroup (fun a ↦ by fin_cases a <;> assumption)
  · have hF6_eq :
        (block4x4 fun a b : Fin 4 ↦
          if (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 3) then
            D₁.map (RCLike.ofReal (K := 𝕜))
          else if (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3) then -(D₁'.map RCLike.ofReal)
          else if (a = 1 ∧ b = 0) ∨ (a = 3 ∧ b = 2) then D₁'.map RCLike.ofReal
          else 0) =
        block2x2Rot4 (0 : Fin 4) (1 : Fin 4)
          (D₁.map RCLike.ofReal) (D₁'.map RCLike.ofReal) *
        block2x2Rot4 (2 : Fin 4) (3 : Fin 4)
          (D₁.map RCLike.ofReal) (D₁'.map RCLike.ofReal) := by
      simp only [block2x2Rot4, block4x4_mul]
      congr 1; funext a b
      fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_four]
    rw [hF6_eq]
    exact (Matrix.unitaryGroup (Fin 4 × Fin m) 𝕜).mul_mem
      (block2x2Rot4_mem_unitaryGroup (by decide) hD₁_sum hD₁_comm)
      (block2x2Rot4_mem_unitaryGroup (by decide) hD₁_sum hD₁_comm)
  · exact blockDiag4_mem_unitaryGroup (fun a ↦ by fin_cases a <;> exact hVt)
  · intro a i j
    let j' : Fin m := ⟨j.val, lt_of_lt_of_le j.isLt hkm⟩
    have hprod_block : ∀ (x : Fin 4),
        let D₁k := D₁.map (RCLike.ofReal (K := 𝕜))
        let D₁'k := D₁'.map (RCLike.ofReal (K := 𝕜))
        let D₂k := D₂.map (RCLike.ofReal (K := 𝕜))
        let D₂'k := D₂'.map (RCLike.ofReal (K := 𝕜))
        let D₃k := D₃.map (RCLike.ofReal (K := 𝕜))
        let D₃'k := D₃'.map (RCLike.ofReal (K := 𝕜))
        let Vtilde := padUnitary (m := m) V
        ((blockDiag4 U *
          block2x2Rot4 (2 : Fin 4) (3 : Fin 4) D₃k D₃'k *
          blockDiag4 ![1, 1, W₂, W₃] *
          block2x2Rot4 (1 : Fin 4) (2 : Fin 4) D₂k D₂'k *
          blockDiag4 ![1, W₁, W₁, 1] *
          (block4x4 fun a b : Fin 4 ↦
            if (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 3) then D₁k
            else if (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3) then -D₁'k
            else if (a = 1 ∧ b = 0) ∨ (a = 3 ∧ b = 2) then D₁'k
            else 0) *
          blockDiag4 ![Vtilde, Vtilde, Vtilde, Vtilde]) (x, i) (0, j')) =
        match x with
        | ⟨0, _⟩ => (U₁ * D₁k * Vtilde) i j'
        | ⟨1, _⟩ => (U₂ * D₂k * W₁ * D₁'k * Vtilde) i j'
        | ⟨2, _⟩ => (U₃ * D₃k * W₂ * D₂'k * W₁ * D₁'k * Vtilde) i j'
        | ⟨3, _⟩ => (U₄ * D₃'k * W₂ * D₂'k * W₁ * D₁'k * Vtilde) i j' := by
      intro x
      simp only [blockDiag4, block2x2Rot4, block4x4_mul, block4x4_apply]
      fin_cases x <;>
        simp [U, Fin.sum_univ_four, Matrix.mul_assoc]
    have hpadCol : ∀ (Dr : Matrix (Fin m) (Fin k) ℝ) (c : ℝ) (hDr : IsRectDiagonal Dr) (r : Fin m),
        ((Matrix.diagonal (fun i : Fin m ↦ if h : i.val < k then Dr i ⟨i.val, h⟩ else c)).map
            (RCLike.ofReal (K := 𝕜)) * padUnitary (m := m) V) r j' =
          (Dr.map (RCLike.ofReal (K := 𝕜)) * V) r j := by
      intro Dr c hDr r
      rw [isRectDiagonal_iff] at hDr
      simp only [Matrix.mul_apply, Matrix.map_apply, padUnitary, Matrix.of_apply,
        Matrix.diagonal_apply]
      by_cases hr : r.val < k
      · rw [Finset.sum_eq_single r]
        · rw [Finset.sum_eq_single ⟨r.val, hr⟩]
          · simp [hr, j', j.isLt]
          · intro b _ hb
            have hne : r.val ≠ b.val := fun h ↦ hb (Fin.ext h.symm)
            simp [hDr r b hne]
          · intro hm'; exact absurd (Finset.mem_univ _) hm'
        · intro x _ hxr; simp [hxr.symm]
        · intro hm'; exact absurd (Finset.mem_univ r) hm'
      · rw [Finset.sum_eq_single r]
        · have hrj : r ≠ j' := fun h ↦ hr (h ▸ j.isLt)
          simp only [↓reduceIte, hr, ↓reduceDIte, hrj, mul_zero]
          symm
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          have hne : r.val ≠ b.val := fun h ↦ hr (h ▸ b.isLt)
          simp [hDr r b hne]
        · intro x _ hxr; simp [hxr.symm]
        · intro hm'; exact absurd (Finset.mem_univ r) hm'
    have hD1V : ∀ r : Fin m,
        (D₁.map (RCLike.ofReal (K := 𝕜)) * padUnitary (m := m) V) r j' =
          (D₁r.map (RCLike.ofReal (K := 𝕜)) * V) r j := hpadCol D₁r 1 hD₁r
    have hD1'V : ∀ r : Fin m,
        (D₁'.map (RCLike.ofReal (K := 𝕜)) * padUnitary (m := m) V) r j' =
          (D₁r'.map (RCLike.ofReal (K := 𝕜)) * V) r j := hpadCol D₁r' 0 hD₁r'
    have hmul_col : ∀ (X : Matrix (Fin m) (Fin m) 𝕜)
        (Y₁ : Matrix (Fin m) (Fin m) 𝕜) (Y₂ : Matrix (Fin m) (Fin k) 𝕜),
        (∀ r : Fin m, Y₁ r j' = Y₂ r j) → (X * Y₁) i j' = (X * Y₂) i j := by
      intro X Y₁ Y₂ hY
      simp only [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun r _ ↦ by rw [hY r]
    have hstep := hprod_block a
    dsimp only at hstep
    rw [hstep]
    fin_cases a
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [Matrix.mul_assoc, hmul_col U₁ _ _ hD1V, ← Matrix.mul_assoc, ← hA0_eq]
    · simp only [Fin.mk_one, Fin.isValue]
      rw [Matrix.mul_assoc (U₂ * D₂.map RCLike.ofReal * W₁),
        hmul_col (U₂ * D₂.map RCLike.ofReal * W₁) _ _ hD1'V]
      have hW1_eq : U₂ * D₂.map RCLike.ofReal * W₁ * (D₁r'.map RCLike.ofReal * V) = A 1 := by
        rw [← hB2_R2, hB2_eq, hR2_eq]; simp only [W₁, Matrix.mul_assoc]
      exact congrFun (congrFun hW1_eq i) j
    · dsimp only
      rw [Matrix.mul_assoc (U₃ * D₃.map RCLike.ofReal * W₂ * D₂'.map RCLike.ofReal * W₁),
        hmul_col _ _ _ hD1'V]
      have h2_eq : U₃ * D₃.map RCLike.ofReal * W₂ * D₂'.map RCLike.ofReal * W₁ *
          (D₁r'.map RCLike.ofReal * V) = A 2 := by
        rw [← hB3_R2, ← hC3_S3, hC3_eq, hS3_eq, hR2_eq]; simp only [W₁, W₂, Matrix.mul_assoc]
      exact congrFun (congrFun h2_eq i) j
    · dsimp only
      rw [Matrix.mul_assoc (U₄ * D₃'.map RCLike.ofReal * W₂ * D₂'.map RCLike.ofReal * W₁),
        hmul_col _ _ _ hD1'V]
      have h3_eq : U₄ * D₃'.map RCLike.ofReal * W₂ * D₂'.map RCLike.ofReal * W₁ *
          (D₁r'.map RCLike.ofReal * V) = A 3 := by
        rw [← hB4_R2, ← hC4_S3, hC4_eq, hS3_eq, hR2_eq]; simp only [W₁, W₂, Matrix.mul_assoc]
      exact congrFun (congrFun h3_eq i) j

/-- Complex specialization of the 7-factor Berry site decomposition (`main.tex:847-899`). -/
theorem berry_four_block_unitary_decomp_complex {m k : ℕ} (hkm : k ≤ m)
    (A : Fin 4 → Matrix (Fin m) (Fin k) ℂ) (hA : ∑ a : Fin 4, (A a)ᴴ * A a = 1)
    (W₃ : Matrix (Fin m) (Fin m) ℂ) (hW₃ : W₃ ∈ Matrix.unitaryGroup (Fin m) ℂ) :
    ∃ (U : Fin 4 → Matrix (Fin m) (Fin m) ℂ) (W₁ W₂ : Matrix (Fin m) (Fin m) ℂ)
      (V : Matrix (Fin k) (Fin k) ℂ) (D₁ D₁' D₂ D₂' D₃ D₃' : Matrix (Fin m) (Fin m) ℝ),
      (∀ a : Fin 4, U a ∈ Matrix.unitaryGroup (Fin m) ℂ) ∧
      W₁ ∈ Matrix.unitaryGroup (Fin m) ℂ ∧ W₂ ∈ Matrix.unitaryGroup (Fin m) ℂ ∧
      V ∈ Matrix.unitaryGroup (Fin k) ℂ ∧ IsRectDiagonal D₁ ∧ IsRectDiagonal D₁' ∧
      IsRectDiagonal D₂ ∧ IsRectDiagonal D₂' ∧ IsRectDiagonal D₃ ∧ IsRectDiagonal D₃' ∧
      let F₁ := blockDiag4 U
      let F₂ := block2x2Rot4 (2 : Fin 4) (3 : Fin 4)
        (D₃.map Complex.ofReal) (D₃'.map Complex.ofReal)
      let F₃ := blockDiag4 ![1, 1, W₂, W₃]
      let F₄ := block2x2Rot4 (1 : Fin 4) (2 : Fin 4)
        (D₂.map Complex.ofReal) (D₂'.map Complex.ofReal)
      let F₅ := blockDiag4 ![1, W₁, W₁, 1]
      let F₆ := block4x4 fun a b ↦
        if (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 3) then
          D₁.map Complex.ofReal
        else if (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3) then -(D₁'.map Complex.ofReal)
        else if (a = 1 ∧ b = 0) ∨ (a = 3 ∧ b = 2) then D₁'.map Complex.ofReal
        else 0
      let Vtilde := padUnitary (m := m) V
      let F₇ := blockDiag4 ![Vtilde, Vtilde, Vtilde, Vtilde]
      F₁ ∈ Matrix.unitaryGroup (Fin 4 × Fin m) ℂ ∧ F₂ ∈ Matrix.unitaryGroup (Fin 4 × Fin m) ℂ ∧
      F₃ ∈ Matrix.unitaryGroup (Fin 4 × Fin m) ℂ ∧ F₄ ∈ Matrix.unitaryGroup (Fin 4 × Fin m) ℂ ∧
      F₅ ∈ Matrix.unitaryGroup (Fin 4 × Fin m) ℂ ∧ F₆ ∈ Matrix.unitaryGroup (Fin 4 × Fin m) ℂ ∧
      F₇ ∈ Matrix.unitaryGroup (Fin 4 × Fin m) ℂ ∧
      ∀ (a : Fin 4) (i : Fin m) (j : Fin k),
        (F₁ * F₂ * F₃ * F₄ * F₅ * F₆ * F₇) (a, i) (0, ⟨j.val, lt_of_lt_of_le j.isLt hkm⟩) =
          A a i j :=
  berry_four_block_unitary_decomp (𝕜 := ℂ) hkm A hA W₃ hW₃

/-- Real orthogonal specialization of the 7-factor Berry site decomposition
(`main.tex:847-899, 970`): every factor lies in the real orthogonal group `O(4m)`. -/
theorem berry_four_block_unitary_decomp_real {m k : ℕ} (hkm : k ≤ m)
    (A : Fin 4 → Matrix (Fin m) (Fin k) ℝ) (hA : ∑ a : Fin 4, (A a)ᴴ * A a = 1)
    (W₃ : Matrix (Fin m) (Fin m) ℝ) (hW₃ : W₃ ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    ∃ (U : Fin 4 → Matrix (Fin m) (Fin m) ℝ) (W₁ W₂ : Matrix (Fin m) (Fin m) ℝ)
      (V : Matrix (Fin k) (Fin k) ℝ) (D₁ D₁' D₂ D₂' D₃ D₃' : Matrix (Fin m) (Fin m) ℝ),
      (∀ a : Fin 4, U a ∈ Matrix.orthogonalGroup (Fin m) ℝ) ∧
      W₁ ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧ W₂ ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
      V ∈ Matrix.orthogonalGroup (Fin k) ℝ ∧ IsRectDiagonal D₁ ∧ IsRectDiagonal D₁' ∧
      IsRectDiagonal D₂ ∧ IsRectDiagonal D₂' ∧ IsRectDiagonal D₃ ∧ IsRectDiagonal D₃' ∧
      let F₁ := blockDiag4 U
      let F₂ := block2x2Rot4 (2 : Fin 4) (3 : Fin 4) D₃ D₃'
      let F₃ := blockDiag4 ![1, 1, W₂, W₃]
      let F₄ := block2x2Rot4 (1 : Fin 4) (2 : Fin 4) D₂ D₂'
      let F₅ := blockDiag4 ![1, W₁, W₁, 1]
      let F₆ := block4x4 fun a b ↦
        if (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 2) ∨ (a = 3 ∧ b = 3) then D₁
        else if (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3) then -D₁'
        else if (a = 1 ∧ b = 0) ∨ (a = 3 ∧ b = 2) then D₁'
        else 0
      let Vtilde := padUnitary (m := m) V
      let F₇ := blockDiag4 ![Vtilde, Vtilde, Vtilde, Vtilde]
      F₁ ∈ Matrix.orthogonalGroup (Fin 4 × Fin m) ℝ ∧
        F₂ ∈ Matrix.orthogonalGroup (Fin 4 × Fin m) ℝ ∧
      F₃ ∈ Matrix.orthogonalGroup (Fin 4 × Fin m) ℝ ∧
        F₄ ∈ Matrix.orthogonalGroup (Fin 4 × Fin m) ℝ ∧
      F₅ ∈ Matrix.orthogonalGroup (Fin 4 × Fin m) ℝ ∧
        F₆ ∈ Matrix.orthogonalGroup (Fin 4 × Fin m) ℝ ∧
      F₇ ∈ Matrix.orthogonalGroup (Fin 4 × Fin m) ℝ ∧
      ∀ (a : Fin 4) (i : Fin m) (j : Fin k),
        (F₁ * F₂ * F₃ * F₄ * F₅ * F₆ * F₇) (a, i) (0, ⟨j.val, lt_of_lt_of_le j.isLt hkm⟩) =
          A a i j := by
  simpa [Matrix.orthogonalGroup] using
    berry_four_block_unitary_decomp (𝕜 := ℝ) hkm A hA W₃ hW₃

/-- **Figure 5 CNOT-conjugated circuit identity (`main.tex:907-957`, `fig:decomposition_berry`)**:
with basis order `(site[0], site[1]) ∈ {00 (0), 01 (1), 10 (2), 11 (3)}`, conjugating
`ctrl_{site[1]}(D₂) · ctrl_{site[1]}(W₁)` by `CNOT(site[0] → site[1])` (which swaps blocks `2` and
`3`) equals `F₄ * F₅`, with `F₅ = diag(I, W₁, W₁, I)`. -/
theorem berry_circuit_cnot_equivalence {m : ℕ} {𝕜 : Type*} [Ring 𝕜]
    (W₁ D₂ D₂' : Matrix (Fin m) (Fin m) 𝕜) :
    let cnot01 : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) 𝕜 :=
      block4x4 fun a b ↦
        if (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then 1 else 0
    let ctrlW₁ : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) 𝕜 := blockDiag4 ![1, W₁, 1, W₁]
    let ctrlD₂ : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) 𝕜 :=
      block2x2Rot4 (1 : Fin 4) (3 : Fin 4) D₂ D₂'
    let F₄ : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) 𝕜 :=
      block2x2Rot4 (1 : Fin 4) (2 : Fin 4) D₂ D₂'
    let F₅ : Matrix (Fin 4 × Fin m) (Fin 4 × Fin m) 𝕜 := blockDiag4 ![1, W₁, W₁, 1]
    cnot01 * ctrlD₂ * ctrlW₁ * cnot01 = F₄ * F₅ := by
  intro cnot01 ctrlW₁ ctrlD₂ F₄ F₅
  simp only [cnot01, ctrlW₁, ctrlD₂, F₄, F₅, blockDiag4, block2x2Rot4, block4x4_mul]
  congr 1
  funext a b
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_four]

/-! ### Dense Berry et al. Toffoli Cost Bounds (`main.tex:964-971`) -/

/-- Complex dense Berry et al. site-preparation Toffoli cost upper bound (`main.tex:966`). -/
noncomputable def berryToffoliComplex (χ b Λ Λ' Λ'' Λ''' : ℕ) : ℕ :=
  3 * (Nat.ceil ((χ : ℝ) / Λ) + b * Λ) +
  2 * (χ + 1) * (Nat.ceil ((χ : ℝ) / (2 * Λ')) + 2 * b * Λ') +
  (χ + 1) * (Nat.ceil ((2 * χ : ℝ) / Λ'') + 2 * b * Λ'') +
  3 * (χ * Nat.ceil (Real.logb 2 χ) + b) +
  (Nat.ceil ((4 * χ : ℝ) / Λ''') + Λ''')

/-- Real dense Berry et al. site-preparation Toffoli cost upper bound (`main.tex:970-971`),
using the improved real `R_y`-only unitary synthesis of Section 2. -/
noncomputable def berryToffoliReal (χ b Λ Λ' Λ'' Λ''' : ℕ) : ℕ :=
  3 * (Nat.ceil ((χ : ℝ) / Λ) + b * Λ) +
  2 * χ * (Nat.ceil ((χ : ℝ) / (2 * Λ')) + b * Λ') +
  χ * (Nat.ceil ((2 * χ : ℝ) / Λ'') + b * Λ'') +
  3 * (χ * Nat.ceil (Real.logb 2 χ)) +
  (Nat.ceil ((4 * χ : ℝ) / Λ''') + Λ''')

/-- The real dense Berry Toffoli cost (`main.tex:970-971`) never exceeds the complex cost
(`main.tex:966`). -/
theorem berryToffoliReal_le_complex (χ b Λ Λ' Λ'' Λ''' : ℕ) :
    berryToffoliReal χ b Λ Λ' Λ'' Λ''' ≤ berryToffoliComplex χ b Λ Λ' Λ'' Λ''' := by
  simp only [berryToffoliReal, berryToffoliComplex]
  have h1 : 2 * χ * (Nat.ceil ((χ : ℝ) / (2 * Λ')) + b * Λ') ≤
      2 * (χ + 1) * (Nat.ceil ((χ : ℝ) / (2 * Λ')) + 2 * b * Λ') := by
    apply Nat.mul_le_mul (by omega)
    exact Nat.add_le_add_left (Nat.mul_le_mul_right Λ' (by omega)) _
  have h2 : χ * (Nat.ceil ((2 * χ : ℝ) / Λ'') + b * Λ'') ≤
      (χ + 1) * (Nat.ceil ((2 * χ : ℝ) / Λ'') + 2 * b * Λ'') := by
    apply Nat.mul_le_mul (Nat.le_succ χ)
    exact Nat.add_le_add_left (Nat.mul_le_mul_right Λ'' (by omega)) _
  have h3 : 3 * (χ * Nat.ceil (Real.logb 2 χ)) ≤
      3 * (χ * Nat.ceil (Real.logb 2 χ) + b) :=
    Nat.mul_le_mul_left 3 (Nat.le_add_right _ _)
  omega

/-! ### Joint-hypothesis non-vacuity witness for Appendix B -/

/-- Non-degenerate joint-hypothesis non-vacuity witness for `berry_four_block_unitary_decomp` with
`m = 2, k = 2` (four non-zero `2 × 2` blocks summing in Gram matrix to `I_2`, with genuine
off-diagonal coupling). -/
theorem berry_four_block_nonvacuity_witness :
    ∃ (A : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ),
      (∑ a : Fin 4, (A a)ᴴ * A a = 1) ∧
      A 0 ≠ 0 ∧ A 1 ≠ 0 ∧ A 2 ≠ 0 ∧ A 3 ≠ 0 := by
  let c : ℝ := 1 / 2
  let A : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ :=
    ![!![c, 0; 0, c], !![0, c; c, 0], !![c, 0; 0, -c], !![0, -c; c, 0]]
  refine ⟨A, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, c, Fin.sum_univ_four, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · intro h; have h0 := congrFun (congrFun h 0) 0; simp [A, c] at h0
  · intro h; have h0 := congrFun (congrFun h 0) 1; simp [A, c] at h0
  · intro h; have h0 := congrFun (congrFun h 0) 0; simp [A, c] at h0
  · intro h; have h0 := congrFun (congrFun h 1) 0; simp [A, c] at h0

end Papers.arxiv_2605_28489
