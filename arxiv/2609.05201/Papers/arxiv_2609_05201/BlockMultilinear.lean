module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Escudero Gutiérrez, Miquel
   Saucedo, Carlos Palazuelos, "Optimal inequalities for completely bounded polynomials and the
   limitations of quantum query algorithms", arXiv:2609.05201 (v1),
   https://arxiv.org/abs/2609.05201. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05201.Defs
public import PaperLib.Analysis.Normed.BleiFractional
public import PaperLib.LinearAlgebra.TraceNorm.DaySo

/-!
# Optimal Root-Influence and Bohnenblust–Hille Inequalities for Block-Multilinear Polynomials

Formalization of Section 3.1 and Theorem 1.3 (with Equations (6)–(7) of Section 1.2.1) of
`arXiv:2609.05201v1` under standard Lean axioms: Remark 3.2's slice Schatten-1 lower bound,
Theorem 3.1's directional $(\ell_1, \ell_2)$ lower bound on $\|p\|_{\mathrm{cb}}$, Theorem 1.3's
optimal root-influence inequality with tightness and total-influence/variance consequences, and
Corollary 3.3's completely bounded Bohnenblust–Hille inequality with optimal constant $1$.

## Main declarations

- `Papers.arxiv_2609_05201.blockSliceIdxSplit`, `Papers.arxiv_2609_05201.blockSliceMatrix`,
  `Papers.arxiv_2609_05201.sum_traceNorm_blockSliceMatrix_le_blockCBNorm`: coordinate
  tripartition, slice matrix $P^{s,i}$, and Remark 3.2 bound $\sum_i \|P^{s,i}\|_{S_1} \le
  \|p\|_{\mathrm{cb}}$.
- `Papers.arxiv_2609_05201.sqrt_sum_sq_le_traceNorm`,
  `Papers.arxiv_2609_05201.sum_sqrt_blockCoeff_sq_le_blockCBNorm`: Hilbert–Schmidt vs.
  Schatten-1 inequality and Theorem 3.1 directional $(\ell_1, \ell_2)$ lower bound.
- `Papers.arxiv_2609_05201.IsBlockMultilinear.sum_sqrt_coordInf_div_le_blockCBNorm`,
  `Papers.arxiv_2609_05201.blockFirstProd`,
  `Papers.arxiv_2609_05201.optimalAA_blockMultilinear_tight`: Theorem 1.3 optimal
  root-influence bound and tightness witness.
- `Papers.arxiv_2609_05201.IsBlockMultilinear.totalInf_sq_div_le_maxCoordInf_mul_blockCBNorm_sq`
  and `Papers.arxiv_2609_05201.IsBlockMultilinear.totalInf_sq_div_le_maxCoordInf` and
  `Papers.arxiv_2609_05201.IsBlockMultilinear.cubeVar_sq_div_le_maxCoordInf`: total-influence
  and Poincaré–variance consequences (Equations (6) and (7) in Section 1.2.1).
- `Papers.arxiv_2609_05201.bh_blockCoeff_le_blockCBNorm`,
  `Papers.arxiv_2609_05201.bh_blockCoeff_blockFirstProd_eq`,
  `Papers.arxiv_2609_05201.bh_blockCoeff_fin_one_tight`: Corollary 3.3 optimal completely
  bounded Bohnenblust–Hille inequality with constant $1$ and sharpness witnesses.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2609.05201v1`):
- Remark 3.2 (pp. 20–21): `Papers.arxiv_2609_05201.blockSliceMatrix`,
  `Papers.arxiv_2609_05201.sum_traceNorm_blockSliceMatrix_le_blockCBNorm`.
- Schatten-1 vs. Hilbert–Schmidt inequality in Step 3 of Theorem 3.1:
  `Papers.arxiv_2609_05201.sqrt_sum_sq_le_traceNorm`.
- Theorem 3.1:
  `Papers.arxiv_2609_05201.sum_sqrt_blockCoeff_sq_le_blockCBNorm`.
- Theorem 1.3:
  `Papers.arxiv_2609_05201.IsBlockMultilinear.sum_sqrt_coordInf_div_le_blockCBNorm`,
  `Papers.arxiv_2609_05201.blockFirstProd`,
  `Papers.arxiv_2609_05201.optimalAA_blockMultilinear_tight`.
- Equations (6) and (7) in Section 1.2.1:
  `Papers.arxiv_2609_05201.IsBlockMultilinear.totalInf_sq_div_le_maxCoordInf_mul_blockCBNorm_sq`
  and `Papers.arxiv_2609_05201.IsBlockMultilinear.totalInf_sq_div_le_maxCoordInf` and
  `Papers.arxiv_2609_05201.IsBlockMultilinear.cubeVar_sq_div_le_maxCoordInf`.
- Corollary 3.3:
  `Papers.arxiv_2609_05201.bh_blockCoeff_le_blockCBNorm`,
  `Papers.arxiv_2609_05201.bh_blockCoeff_blockFirstProd_eq`,
  `Papers.arxiv_2609_05201.bh_blockCoeff_fin_one_tight`.
-/

public section
noncomputable section

namespace Papers.arxiv_2609_05201

open scoped BigOperators Matrix

/-! ### Section 1: Slice Matrices, Remark 3.2 Schatten-1 Bound, and Theorem 3.1 -/

section SliceAndTheorem31

/-- Coordinate tripartition $(\mathbf{i}_L, i, \mathbf{i}_R) \mapsto \mathbf{i} \in [n]_0^t$ around
block $s \in \mathrm{Fin}\,t$, assigning $\mathbf{i}_L(r)$ for $r < s$, $i$ at $r = s$, and
$\mathbf{i}_R(r)$ for $s < r$. -/
def blockSliceIdxSplit {t n : ℕ} (s : Fin t)
    (iL : {r : Fin t // r < s} → Fin (n + 1)) (i : Fin (n + 1))
    (iR : {r : Fin t // s < r} → Fin (n + 1)) (r : Fin t) : Fin (n + 1) :=
  if hlt : r < s then iL ⟨r, hlt⟩ else if hgt : s < r then iR ⟨r, hgt⟩ else i

section SplitAPI
variable {t n : ℕ} (s : Fin t) (iL : {r : Fin t // r < s} → Fin (n + 1)) (i : Fin (n + 1))
  (iR : {r : Fin t // s < r} → Fin (n + 1))

lemma blockSliceIdxSplit_def : blockSliceIdxSplit s iL i iR = fun r : Fin t ↦
    if hlt : r < s then iL ⟨r, hlt⟩ else if hgt : s < r then iR ⟨r, hgt⟩ else i := by rfl

lemma blockSliceIdxSplit_apply (r : Fin t) : blockSliceIdxSplit s iL i iR r =
    if hlt : r < s then iL ⟨r, hlt⟩ else if hgt : s < r then iR ⟨r, hgt⟩ else i := by rfl

@[simp, grind =] lemma blockSliceIdxSplit_lt {r : Fin t} (hr : r < s) :
    blockSliceIdxSplit s iL i iR r = iL ⟨r, hr⟩ := by simp [blockSliceIdxSplit_apply, hr]

@[simp, grind =] lemma blockSliceIdxSplit_eq : blockSliceIdxSplit s iL i iR s = i := by
  simp [blockSliceIdxSplit_apply]

@[simp, grind =] lemma blockSliceIdxSplit_gt {r : Fin t} (hr : s < r) :
    blockSliceIdxSplit s iL i iR r = iR ⟨r, hr⟩ := by
  simp [blockSliceIdxSplit_apply, lt_asymm hr, hr]
end SplitAPI

private def blockSliceIdxEquiv {t n : ℕ} (s : Fin t) :
    (({r : Fin t // r < s} → Fin (n + 1)) × Fin (n + 1) ×
      ({r : Fin t // s < r} → Fin (n + 1))) ≃ (Fin t → Fin (n + 1)) where
  toFun q := blockSliceIdxSplit s q.1 q.2.1 q.2.2
  invFun idx := (fun r ↦ idx r.1, idx s, fun r ↦ idx r.1)
  left_inv := fun ⟨iL, i, iR⟩ ↦ Prod.ext (funext fun r ↦ blockSliceIdxSplit_lt s iL i iR r.2)
    (Prod.ext (blockSliceIdxSplit_eq s iL i iR)
      (funext fun r ↦ blockSliceIdxSplit_gt s iL i iR r.2))
  right_inv idx := funext fun r ↦ by
    rcases lt_trichotomy r s with hlt | heq | hgt
    · exact blockSliceIdxSplit_lt s _ _ _ hlt
    · subst heq; exact blockSliceIdxSplit_eq r _ _ _
    · exact blockSliceIdxSplit_gt s _ _ _ hgt

/-- Slice matrix $P^{s,i}$ with rows indexed by right multi-indices $\mathbf{i}_R \in
[n]_0^{\{r > s\}}$ and columns indexed by left multi-indices $\mathbf{i}_L \in [n]_0^{\{r < s\}}$,
having $(\mathbf{i}_R, \mathbf{i}_L)$-entry $p_{(\mathbf{i}_L, i, \mathbf{i}_R)}$. -/
def blockSliceMatrix {t n : ℕ} (p : (Fin t × Fin n → Bool) → ℝ) (s : Fin t) (i : Fin (n + 1)) :
    Matrix ({r : Fin t // s < r} → Fin (n + 1)) ({r : Fin t // r < s} → Fin (n + 1)) ℝ :=
  fun iR iL ↦ blockCoeff p (blockSliceIdxSplit s iL i iR)

lemma blockSliceMatrix_def {t n : ℕ} (p : (Fin t × Fin n → Bool) → ℝ) (s : Fin t)
    (i : Fin (n + 1)) :
    blockSliceMatrix p s i = fun iR iL ↦ blockCoeff p (blockSliceIdxSplit s iL i iR) := by rfl

@[simp, grind =] lemma blockSliceMatrix_apply {t n : ℕ} (p : (Fin t × Fin n → Bool) → ℝ)
    (s : Fin t) (i : Fin (n + 1)) (iR : {r : Fin t // s < r} → Fin (n + 1))
    (iL : {r : Fin t // r < s} → Fin (n + 1)) :
    blockSliceMatrix p s i iR iL = blockCoeff p (blockSliceIdxSplit s iL i iR) := by rfl

private lemma basisFun_inner_self {α : Type*} [Fintype α] (a : α) :
    inner ℝ (EuclideanSpace.basisFun α ℝ a) (EuclideanSpace.basisFun α ℝ a) = 1 := by
  rw [real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun α ℝ).norm_eq_one, one_pow]

private def embedSliceL {t n : ℕ} (s : Fin t) :
    ({r : Fin t // r < s} → Fin (n + 1)) ↪ (Fin t → Fin (n + 1)) :=
  ⟨fun iL ↦ blockSliceIdxSplit s iL 0 0, fun _ _ h ↦ funext fun r ↦ by
    simpa [r.2] using congrFun h r.1⟩

@[simp] private lemma embedSliceL_apply {t n : ℕ} (s : Fin t)
    (iL : {r : Fin t // r < s} → Fin (n + 1)) :
    embedSliceL s iL = blockSliceIdxSplit s iL 0 0 := rfl

private def embedSliceR {t n : ℕ} (s : Fin t) :
    ({r : Fin t // s < r} → Fin (n + 1)) ↪ (Fin t → Fin (n + 1)) :=
  ⟨fun iR ↦ blockSliceIdxSplit s 0 0 iR, fun _ _ h ↦ funext fun r ↦ by
    simpa [r.2] using congrFun h r.1⟩

@[simp] private lemma embedSliceR_apply {t n : ℕ} (s : Fin t)
    (iR : {r : Fin t // s < r} → Fin (n + 1)) :
    embedSliceR s iR = blockSliceIdxSplit s 0 0 iR := rfl

private def zeroExtendIsometry {α β : Type*} [Fintype α] [Fintype β] (f : α ↪ β) :
    EuclideanSpace ℝ α →ₗᵢ[ℝ] EuclideanSpace ℝ β where
  toFun u := ∑ a : α, u a • EuclideanSpace.basisFun β ℝ (f a)
  map_add' u v := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c u := by simp [Finset.smul_sum, smul_smul]
  norm_map' u := by
    have hsq : ‖∑ a : α, u a • EuclideanSpace.basisFun β ℝ (f a)‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single a₁]
      · rw [real_inner_smul_left, real_inner_smul_right, basisFun_inner_self]; ring
      · intro a₂ _ hne
        rw [real_inner_smul_left, real_inner_smul_right,
          (EuclideanSpace.basisFun β ℝ).orthonormal.2 (f.injective.ne hne.symm)]; ring
      · intro hmem; exact absurd (Finset.mem_univ a₁) hmem
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma adjoint_zeroExtendIsometry_apply {α β : Type*} [Fintype α] [Fintype β]
    (f : α ↪ β) (w : EuclideanSpace ℝ β) (a : α) :
    LinearMap.adjoint (zeroExtendIsometry f).toLinearMap w a = w (f a) := by
  rw [← EuclideanSpace.basisFun_inner, LinearMap.adjoint_inner_right]
  change inner ℝ (∑ a' : α, (EuclideanSpace.basisFun α ℝ a a') •
    EuclideanSpace.basisFun β ℝ (f a')) w = w (f a)
  rw [sum_inner, Finset.sum_eq_single a]
  · rw [show EuclideanSpace.basisFun α ℝ a a = 1 by
      rw [← EuclideanSpace.basisFun_inner, basisFun_inner_self], one_smul,
      EuclideanSpace.basisFun_inner]
  · intro a' _ hne
    rw [show EuclideanSpace.basisFun α ℝ a a' = 0 by
      rw [← EuclideanSpace.basisFun_inner]; exact (EuclideanSpace.basisFun α ℝ).orthonormal.2 hne,
      zero_smul, inner_zero_left]
  · intro hmem; exact absurd (Finset.mem_univ a) hmem

private def coordSwapPerm {t n : ℕ} (r : Fin t) (m : Fin (n + 1)) :
    Equiv.Perm (Fin t → Fin (n + 1)) :=
  ⟨fun idx ↦ Function.update idx r (Equiv.swap 0 m (idx r)),
    fun idx ↦ Function.update idx r (Equiv.swap 0 m (idx r)),
    fun _ ↦ by simp, fun _ ↦ by simp⟩

private def coordSwapLIE {t n : ℕ} (r : Fin t) (m : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin t → Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin t → Fin (n + 1)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (coordSwapPerm r m)

private lemma coordSwapLIE_zero {t n : ℕ} (r : Fin t) :
    coordSwapLIE (n := n) r 0 = LinearIsometryEquiv.refl ℝ _ := by
  ext x idx; change x (coordSwapPerm r 0 idx) = x idx
  rw [show coordSwapPerm r (0 : Fin (n + 1)) idx = idx from
    funext fun r' ↦ by by_cases h : r' = r <;> simp [coordSwapPerm, h]]

private lemma coordSwapLIE_basisFun {t n : ℕ} (r : Fin t) (m : Fin (n + 1))
    (idx : Fin t → Fin (n + 1)) :
    coordSwapLIE r m (EuclideanSpace.basisFun (Fin t → Fin (n + 1)) ℝ idx) =
      EuclideanSpace.basisFun (Fin t → Fin (n + 1)) ℝ (coordSwapPerm r m idx) := by
  let b := EuclideanSpace.basisFun (Fin t → Fin (n + 1)) ℝ
  refine b.repr.injective (by
    ext idx'; rw [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_repr]
    change (b idx) ((coordSwapPerm r m).symm idx') = b (coordSwapPerm r m idx) idx'
    rw [← EuclideanSpace.basisFun_inner, ← EuclideanSpace.basisFun_inner]
    by_cases h : idx' = coordSwapPerm r m idx
    · subst h; rw [(coordSwapPerm r m).symm_apply_apply idx, basisFun_inner_self,
        basisFun_inner_self]
    · rw [b.orthonormal.2 fun heq ↦ h (by simpa using congrArg (coordSwapPerm r m) heq),
        b.orthonormal.2 h])

private lemma inner_coordSwapLIE_right {t n : ℕ} (r : Fin t) (m : Fin (n + 1))
    (x y : EuclideanSpace ℝ (Fin t → Fin (n + 1))) :
    inner ℝ x (coordSwapLIE r m y) = inner ℝ (coordSwapLIE r m x) y := by
  rw [← (coordSwapLIE r m).inner_map_map x (coordSwapLIE r m y),
    show coordSwapLIE r m (coordSwapLIE r m y) = y by
      ext idx; change y ((coordSwapPerm r m).symm ((coordSwapPerm r m).symm idx)) = y idx
      simp [coordSwapPerm]]

private def clmFrom {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {t : ℕ}
    (F : Fin t → (H →L[ℝ] H)) (k : ℕ) : H →L[ℝ] H :=
  if h : k < t then (F ⟨k, h⟩).comp (clmFrom F (k + 1)) else ContinuousLinearMap.id ℝ H
termination_by t - k

private lemma clmFrom_lt {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {t : ℕ}
    (F : Fin t → (H →L[ℝ] H)) {k : ℕ} (hk : k < t) :
    clmFrom F k = (F ⟨k, hk⟩).comp (clmFrom F (k + 1)) := by rw [clmFrom]; simp [hk]

private lemma clmFrom_ge {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {t : ℕ}
    (F : Fin t → (H →L[ℝ] H)) {k : ℕ} (hk : t ≤ k) :
    clmFrom F k = ContinuousLinearMap.id ℝ H := by rw [clmFrom]; simp [not_lt.mpr hk]

private lemma clmFrom_tail {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {t : ℕ}
    (F : Fin (t + 1) → (H →L[ℝ] H)) (k : ℕ) : clmFrom (Fin.tail F) k = clmFrom F (k + 1) := by
  by_cases hk : k < t
  · rw [clmFrom_lt (Fin.tail F) hk, clmFrom_lt F (Nat.succ_lt_succ hk), clmFrom_tail F (k + 1)]; rfl
  · rw [clmFrom_ge (Fin.tail F) (not_lt.mp hk), clmFrom_ge F (Nat.succ_le_succ (not_lt.mp hk))]
termination_by t - k

private lemma clmFinProd_eq_clmFrom_zero {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] :
    ∀ {t : ℕ} (F : Fin t → (H →L[ℝ] H)), clmFinProd F = clmFrom F 0
  | 0, F => by rw [clmFinProd_zero, clmFrom_ge F le_rfl]
  | t + 1, F => by
    rw [clmFinProd_succ, clmFrom_lt F (Nat.zero_lt_succ t), ← clmFrom_tail F 0,
      ← clmFinProd_eq_clmFrom_zero (Fin.tail F)]; rfl

/-- **Remark 3.2** (`paper.tex`, p. 20): For every function
$p : (\mathrm{Fin}\,t \times \mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$ and every block
$s \in \mathrm{Fin}\,t$, the trace norms of the slice matrices $P^{s,i}$ satisfy
$\sum_{i=0}^n \|P^{s,i}\|_{S_1} \le \|p\|_{\mathrm{cb}}$. -/
theorem sum_traceNorm_blockSliceMatrix_le_blockCBNorm {t n : ℕ}
    (p : (Fin t × Fin n → Bool) → ℝ) (s : Fin t) :
    (∑ i : Fin (n + 1), (blockSliceMatrix p s i).traceNorm) ≤ blockCBNorm p := by
  let H := EuclideanSpace ℝ (Fin t → Fin (n + 1))
  let b := EuclideanSpace.basisFun (Fin t → Fin (n + 1)) ℝ
  let ιL := zeroExtendIsometry (embedSliceL (n := n) s)
  let ιR := zeroExtendIsometry (embedSliceR (n := n) s)
  let T : Fin (n + 1) → (H →ₗ[ℝ] H) := fun i ↦
    ιR.toLinearMap ∘ₗ Matrix.toEuclideanLin (blockSliceMatrix p s i) ∘ₗ
      LinearMap.adjoint ιL.toLinearMap
  have htn (i : Fin (n + 1)) :
      (T i).kyFanSum (Module.finrank ℝ H) = (blockSliceMatrix p s i).traceNorm := by
    have hsv : (T i).singularValues =
        (Matrix.toEuclideanLin (blockSliceMatrix p s i)).singularValues := by
      dsimp only [T]
      rw [LinearMap.singularValues_linearIsometry_comp,
        LinearMap.singularValues_comp_adjoint_linearIsometry]
    rw [LinearMap.kyFanSum_eq_nuclear (T i) (Submodule.finrank_le _),
      TauCeti.UnitarilyInvariantSeminorm.nuclear_apply, hsv,
      ← TauCeti.UnitarilyInvariantSeminorm.nuclear_apply, ← Matrix.traceNorm_eq_nuclear]
  have hU_ex (i : Fin (n + 1)) : ∃ U : H ≃ₗᵢ[ℝ] H,
      LinearMap.trace ℝ H (T i ∘ₗ (U : H →ₗ[ℝ] H)) = (blockSliceMatrix p s i).traceNorm := by
    obtain ⟨U, hU⟩ := LinearMap.exists_linearIsometryEquiv_trace_comp_eq_kyFanSum (T i)
    exact ⟨U, by simpa [htn i] using hU⟩
  choose U hU using hU_ex
  have htrace (i : Fin (n + 1)) : LinearMap.trace ℝ H (T i ∘ₗ (U i : H →ₗ[ℝ] H)) =
      ∑ iR : {r : Fin t // s < r} → Fin (n + 1), ∑ iL : {r : Fin t // r < s} → Fin (n + 1),
        blockCoeff p (blockSliceIdxSplit s iL i iR) *
          inner ℝ (b (embedSliceL s iL)) (U i (b (embedSliceR s iR))) := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    have hterm (idx : Fin t → Fin (n + 1)) :
        inner ℝ (b idx) ((T i ∘ₗ (U i : H →ₗ[ℝ] H)) (b idx)) =
          ∑ iR : {r : Fin t // s < r} → Fin (n + 1),
            (Matrix.toEuclideanLin (blockSliceMatrix p s i)
              (LinearMap.adjoint ιL.toLinearMap (U i (b idx))) iR) *
              inner ℝ (b idx) (b (embedSliceR s iR)) := by
      change inner ℝ (b idx) (∑ iR, (Matrix.toEuclideanLin (blockSliceMatrix p s i)
        (LinearMap.adjoint ιL.toLinearMap (U i (b idx))) iR) • b (embedSliceR s iR)) = _
      rw [inner_sum]; exact Finset.sum_congr rfl fun iR _ ↦ real_inner_smul_right _ _ _
    simp_rw [hterm]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun iR _ ↦ ?_
    rw [Finset.sum_eq_single (embedSliceR s iR)]
    · rw [basisFun_inner_self, mul_one]
      change (blockSliceMatrix p s i *ᵥ
        LinearMap.adjoint ιL.toLinearMap (U i (b (embedSliceR s iR)))) iR = _
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun iL _ ↦ ?_
      rw [blockSliceMatrix_apply, adjoint_zeroExtendIsometry_apply, ← EuclideanSpace.basisFun_inner]
    · intro idx _ hne; rw [b.orthonormal.2 hne, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  let X : Fin t → Fin (n + 1) → (H →L[ℝ] H) := fun r m ↦
    if r < s then
      ((U 0).trans ((coordSwapLIE r m).trans (U 0).symm)).toLinearIsometry.toContinuousLinearMap
    else if s < r then (coordSwapLIE r m).toLinearIsometry.toContinuousLinearMap
    else ((U m).trans (U 0).symm).toLinearIsometry.toContinuousLinearMap
  have hX (r : Fin t) (m : Fin (n + 1)) : ‖X r m‖ ≤ 1 := by
    dsimp only [X]; split_ifs <;> exact LinearIsometry.norm_toContinuousLinearMap_le _
  have hid (r : Fin t) : X r 0 = ContinuousLinearMap.id ℝ H := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    dsimp only [X]; split_ifs <;> simp [coordSwapLIE_zero]; rfl
  let u : H := (U 0).symm (b 0)
  let v : H := b 0
  have hu : ‖u‖ ≤ 1 := by rw [(U 0).symm.norm_map, b.norm_eq_one]
  have hv : ‖v‖ ≤ 1 := by rw [b.norm_eq_one]
  have hprod (idx : Fin t → Fin (n + 1)) :
      inner ℝ u (clmFinProd (fun r ↦ X r (idx r)) v) =
        inner ℝ (b (embedSliceL s (fun r ↦ idx r.1)))
          (U (idx s) (b (embedSliceR s (fun r ↦ idx r.1)))) := by
    let F : Fin t → (H →L[ℝ] H) := fun r ↦ X r (idx r)
    rw [clmFinProd_eq_clmFrom_zero F]
    have hright : ∀ d k : ℕ, t - k = d → s.val < k →
        clmFrom F k (b 0) = b (fun r : Fin t ↦ if k ≤ r.val then idx r else 0) := by
      intro d; induction d with
      | zero =>
        intro k _ _; rw [clmFrom_ge F (by omega), ContinuousLinearMap.id_apply]
        congr 1; funext r; simp [show ¬ k ≤ r.val by omega]
      | succ d ih =>
        intro k _ hsk
        have hkt : k < t := by omega
        have hs_lt : s < ⟨k, hkt⟩ := hsk
        rw [clmFrom_lt F hkt, ContinuousLinearMap.comp_apply, ih (k + 1) (by omega) (by omega)]
        dsimp only [F, X]
        simp only [lt_asymm hs_lt, hs_lt, ↓reduceIte, LinearIsometry.coe_toContinuousLinearMap,
          LinearIsometryEquiv.coe_toLinearIsometry]
        rw [coordSwapLIE_basisFun]; congr 1; funext r
        by_cases hr : r = ⟨k, hkt⟩
        · subst hr; simp [coordSwapPerm]
        · have hr_val : r.val ≠ k := fun hv ↦ hr (Fin.ext hv)
          have hiff : (k ≤ r.val) ↔ (k + 1 ≤ r.val) := by omega
          simp [coordSwapPerm, Function.update_of_ne hr, hiff]
    have hmid : clmFrom F s.val (b 0) =
        (U 0).symm (U (idx s) (b (embedSliceR s (fun r ↦ idx r.1)))) := by
      rw [clmFrom_lt F s.isLt, ContinuousLinearMap.comp_apply,
        hright (t - (s.val + 1)) (s.val + 1) rfl (Nat.lt_succ_self s.val),
        show (⟨s.val, s.isLt⟩ : Fin t) = s from Fin.ext rfl]
      dsimp only [F, X]
      simp only [lt_irrefl s, ↓reduceIte, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.trans_apply]
      congr 3; funext r; rw [embedSliceR_apply, blockSliceIdxSplit_apply]
      by_cases hgt : s < r
      · simp [lt_asymm hgt, hgt, show s.val + 1 ≤ r.val from hgt]
      · by_cases hlt : r < s <;> simp [hlt, hgt, show ¬ s.val + 1 ≤ r.val by omega]
    let wL : ℕ → (Fin t → Fin (n + 1)) := fun k r ↦ if r.val < k then idx r else 0
    have hleft : ∀ k : ℕ, k ≤ s.val →
        inner ℝ ((U 0).symm (b (wL 0))) (clmFrom F 0 (b 0)) =
          inner ℝ ((U 0).symm (b (wL k))) (clmFrom F k (b 0)) := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk1
        have hk_lt_t : k < t := lt_trans hk1 s.isLt
        have hlt_fin : (⟨k, hk_lt_t⟩ : Fin t) < s := hk1
        rw [ih (Nat.le_of_succ_le hk1), clmFrom_lt F hk_lt_t, ContinuousLinearMap.comp_apply]
        dsimp only [F, X]
        simp only [hlt_fin, ↓reduceIte, LinearIsometry.coe_toContinuousLinearMap,
          LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.trans_apply]
        rw [(U 0).symm.inner_map_map, inner_coordSwapLIE_right, coordSwapLIE_basisFun]
        have hwLk : coordSwapPerm ⟨k, hk_lt_t⟩ (idx ⟨k, hk_lt_t⟩) (wL k) = wL (k + 1) := by
          funext r
          by_cases hr : r = ⟨k, hk_lt_t⟩
          · subst hr; simp [coordSwapPerm, wL]
          · have hr_val : r.val ≠ k := fun hv ↦ hr (Fin.ext hv)
            have hiff : (r.val < k + 1) ↔ (r.val < k) := by omega
            simp [coordSwapPerm, Function.update_of_ne hr, wL, hiff]
        rw [hwLk, ← (U 0).symm.inner_map_map, (U 0).symm_apply_apply]
    have hwL0 : wL 0 = 0 := by funext r; simp [wL]
    have hwLs : wL s.val = embedSliceL s (fun r ↦ idx r.1) := by
      funext r; dsimp only [wL]; rw [embedSliceL_apply, blockSliceIdxSplit_apply]
      by_cases hlt : r < s
      · simp [hlt, show r.val < s.val from hlt]
      · by_cases hgt : s < r <;> simp [hlt, hgt, show ¬ r.val < s.val from hlt]
    calc inner ℝ u (clmFrom F 0 v)
        = inner ℝ ((U 0).symm (b (wL 0))) (clmFrom F 0 (b 0)) := by rw [hwL0]
      _ = inner ℝ ((U 0).symm (b (wL s.val))) (clmFrom F s.val (b 0)) := hleft s.val le_rfl
      _ = inner ℝ (b (embedSliceL s (fun r ↦ idx r.1)))
            (U (idx s) (b (embedSliceR s (fun r ↦ idx r.1)))) := by
          rw [hwLs, hmid, (U 0).symm.inner_map_map]
  have heval : inner ℝ u (blockOpEval p X v) =
      ∑ i : Fin (n + 1), (blockSliceMatrix p s i).traceNorm := by
    rw [blockOpEval_apply, inner_sum]; simp_rw [real_inner_smul_right, hprod]
    rw [← (blockSliceIdxEquiv s).sum_comp, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm, ← hU i, htrace i]
    refine Finset.sum_congr rfl fun iR _ ↦ Finset.sum_congr rfl fun iL _ ↦ ?_
    have hidx : blockSliceIdxEquiv s (iL, i, iR) = blockSliceIdxSplit s iL i iR := rfl
    rw [hidx, blockSliceIdxSplit_eq,
      show (fun r : {r : Fin t // r < s} ↦ (blockSliceIdxSplit s iL i iR) r.1) = iL from
        funext fun r ↦ blockSliceIdxSplit_lt s iL i iR r.2,
      show (fun r : {r : Fin t // s < r} ↦ (blockSliceIdxSplit s iL i iR) r.1) = iR from
        funext fun r ↦ blockSliceIdxSplit_gt s iL i iR r.2]
  exact heval.symm.trans_le ((le_abs_self _).trans
    (abs_inner_blockOpEval_le_blockCBNorm p hX hid hu hv))

private lemma sum_sq_le_sq_sum_of_nonneg {α : Type*} (s : Finset α) {f : α → ℝ}
    (hf : ∀ a ∈ s, 0 ≤ f a) : (∑ a ∈ s, f a ^ 2) ≤ (∑ a ∈ s, f a) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    nlinarith [hf a (Finset.mem_insert_self a s),
      Finset.sum_nonneg fun b hb ↦ hf b (Finset.mem_insert_of_mem hb),
      ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)]

/-- For every real rectangular matrix $M$, its Frobenius (Hilbert–Schmidt) norm is bounded above by
its trace (nuclear) norm: $(\sum_{r, c} M_{r, c}^2)^{1/2} \le \|M\|_{S_1}$. -/
theorem sqrt_sum_sq_le_traceNorm {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M : Matrix ι₁ ι₂ ℝ) :
    Real.sqrt (∑ r : ι₁, ∑ c : ι₂, M r c ^ 2) ≤ M.traceNorm := by
  classical
  let A := Matrix.toEuclideanLin M
  let e₁ := EuclideanSpace.basisFun ι₁ ℝ
  let e₂ := EuclideanSpace.basisFun ι₂ ℝ
  let v := A.rightSingularBasis
  have hentry (r : ι₁) (c : ι₂) : M r c = inner ℝ (e₁ r) (A (e₂ c)) := by
    rw [EuclideanSpace.basisFun_inner, show e₂ c = EuclideanSpace.single c 1 from
      EuclideanSpace.basisFun_apply ι₂ ℝ c]
    change M r c = (M *ᵥ (EuclideanSpace.single c (1 : ℝ)).ofLp) r
    simp [Matrix.mulVec, dotProduct]
  have hparseval : (∑ r : ι₁, ∑ c : ι₂, M r c ^ 2) =
      ∑ k : Fin (Module.finrank ℝ (EuclideanSpace ℝ ι₂)), A.singularValues k ^ 2 := by
    calc (∑ r : ι₁, ∑ c : ι₂, M r c ^ 2)
        = ∑ r : ι₁, ∑ c : ι₂, inner ℝ (LinearMap.adjoint A (e₁ r)) (e₂ c) ^ 2 :=
          Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by
            rw [hentry, LinearMap.adjoint_inner_left]
      _ = ∑ r : ι₁, ‖LinearMap.adjoint A (e₁ r)‖ ^ 2 :=
          Finset.sum_congr rfl fun r _ ↦ e₂.sum_sq_inner_left _
      _ = ∑ r : ι₁, ∑ k, inner ℝ (LinearMap.adjoint A (e₁ r)) (v k) ^ 2 :=
          Finset.sum_congr rfl fun r _ ↦ (v.sum_sq_inner_left _).symm
      _ = ∑ k, ∑ r : ι₁, inner ℝ (e₁ r) (A (v k)) ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ by
            rw [LinearMap.adjoint_inner_left]
      _ = ∑ k, ‖A (v k)‖ ^ 2 := Finset.sum_congr rfl fun k _ ↦ e₁.sum_sq_inner_right _
      _ = ∑ k : Fin (Module.finrank ℝ (EuclideanSpace ℝ ι₂)), A.singularValues k ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ by rw [LinearMap.norm_apply_rightSingularBasis]
  let eFin : Fin (Module.finrank ℝ (EuclideanSpace ℝ ι₂)) ≃ Fin (Fintype.card ι₂) :=
    finCongr finrank_euclideanSpace
  have hsum_sv :
      (∑ k : Fin (Module.finrank ℝ (EuclideanSpace ℝ ι₂)), A.singularValues k ^ 2) =
        ∑ j : Fin (Fintype.card ι₂), A.singularValues j ^ 2 :=
    eFin.sum_comp fun j : Fin (Fintype.card ι₂) ↦ A.singularValues j ^ 2
  rw [Real.sqrt_le_iff]
  refine ⟨M.traceNorm_nonneg, ?_⟩
  rw [hparseval, hsum_sv, Matrix.traceNorm_eq_sum_singularValues]
  exact sum_sq_le_sq_sum_of_nonneg Finset.univ fun j _ ↦ A.singularValues_nonneg j

private lemma sum_filter_blockCoeff_sq_eq_slice {t n : ℕ}
    (p : (Fin t × Fin n → Bool) → ℝ) (s : Fin t) (i : Fin (n + 1)) :
    (∑ idx ∈ Finset.univ.filter (fun idx : Fin t → Fin (n + 1) ↦ idx s = i),
        blockCoeff p idx ^ 2) =
      ∑ iR : {r : Fin t // s < r} → Fin (n + 1),
        ∑ iL : {r : Fin t // r < s} → Fin (n + 1), blockSliceMatrix p s i iR iL ^ 2 := by
  simp_rw [blockSliceMatrix_apply]
  rw [← Fintype.sum_prod_type (f := fun q : ({r : Fin t // s < r} → Fin (n + 1)) ×
    ({r : Fin t // r < s} → Fin (n + 1)) ↦ blockCoeff p (blockSliceIdxSplit s q.2 i q.1) ^ 2)]
  symm
  refine Finset.sum_bij (fun q _ ↦ blockSliceIdxSplit s q.2 i q.1)
    (fun _ _ ↦ by simp) ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨iR₁, iL₁⟩ _ ⟨iR₂, iL₂⟩ _ h
    exact Prod.ext (funext fun r ↦ by simpa [r.2] using congrFun h r.1)
      (funext fun r ↦ by simpa [r.2] using congrFun h r.1)
  · intro idx hidx
    refine ⟨(fun r ↦ idx r.1, fun r ↦ idx r.1), Finset.mem_univ _, funext fun r ↦ ?_⟩
    rcases lt_trichotomy r s with hlt | heq | hgt
    · exact blockSliceIdxSplit_lt s _ _ _ hlt
    · subst heq; rw [blockSliceIdxSplit_eq, (Finset.mem_filter.mp hidx).2]
    · exact blockSliceIdxSplit_gt s _ _ _ hgt

/-- For every function $p : (\mathrm{Fin}\,t \times \mathrm{Fin}\,n \to \mathrm{Bool}) \to
\mathbb{R}$ and every block $s \in \mathrm{Fin}\,t$,
$$\sum_{i=0}^n \left(\sum_{\mathbf{i} \in [n]_0^t : i_s = i} p_{\mathbf{i}}^2\right)^{1/2}
  \le \|p\|_{\mathrm{cb}}.$$
Because `blockCoeff p` and `blockCBNorm p` depend only on the block-multilinear Walsh–Fourier
coefficients of $p$, this holds for arbitrary $p$ without requiring an `IsBlockMultilinear p`
hypothesis. -/
theorem sum_sqrt_blockCoeff_sq_le_blockCBNorm {t n : ℕ}
    (p : (Fin t × Fin n → Bool) → ℝ) (s : Fin t) :
    (∑ i : Fin (n + 1),
      Real.sqrt (∑ idx ∈ Finset.univ.filter (fun idx : Fin t → Fin (n + 1) ↦ idx s = i),
        blockCoeff p idx ^ 2)) ≤ blockCBNorm p :=
  (Finset.sum_le_sum fun i _ ↦ by
    rw [sum_filter_blockCoeff_sq_eq_slice]
    exact sqrt_sum_sq_le_traceNorm (blockSliceMatrix p s i)).trans
    (sum_traceNorm_blockSliceMatrix_le_blockCBNorm p s)

end SliceAndTheorem31

/-! ### Section 2: Theorem 1.3 (Optimal Root-Influence Bound), Tightness, and AA Consequences -/

section OptimalRootInfluence

/-- Every block-multilinear polynomial $a : (\mathrm{Fin}\,t \times \mathrm{Fin}\,n \to
\mathrm{Bool}) \to \mathbb{R}$ across $t \ge 1$ blocks satisfies
$\frac{1}{t} \sum_{s \in \mathrm{Fin}\,t} \sum_{j \in \mathrm{Fin}\,n}
\sqrt{\mathrm{Inf}_{(s, j)}[a]} \le \|a\|_{\mathrm{cb}}$. -/
theorem IsBlockMultilinear.sum_sqrt_coordInf_div_le_blockCBNorm {t n : ℕ} (ht : 1 ≤ t)
    {a : (Fin t × Fin n → Bool) → ℝ} (ha : IsBlockMultilinear a) :
    (∑ s : Fin t, ∑ j : Fin n, Real.sqrt (BooleanFunction.coordInf (s, j) a)) / (t : ℝ) ≤
      blockCBNorm a := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr ht),
    show blockCBNorm a * (t : ℝ) = ∑ _ : Fin t, blockCBNorm a by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  have hblock := sum_sqrt_blockCoeff_sq_le_blockCBNorm a s
  rw [Fin.sum_univ_succ] at hblock
  have hsucc : (∑ j : Fin n, Real.sqrt (BooleanFunction.coordInf (s, j) a)) =
      ∑ j : Fin n, Real.sqrt
        (∑ idx ∈ Finset.univ.filter (fun idx : Fin t → Fin (n + 1) ↦ idx s = j.succ),
          blockCoeff a idx ^ 2) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [ha.coordInf_eq_sum_blockCoeff_sq s j]
  linarith [Real.sqrt_nonneg
    (∑ idx ∈ Finset.univ.filter (fun idx : Fin t → Fin (n + 1) ↦ idx s = 0), blockCoeff a idx ^ 2)]

/-- Product $a(x) := \prod_{s=0}^{t-1} \sigma(x(s, 0))$ of the first coordinate across all $t$
blocks. -/
def blockFirstProd {n : ℕ} (t : ℕ) (hn : 1 ≤ n) (x : Fin t × Fin n → Bool) : ℝ :=
  ∏ s : Fin t, CommunicationComplexity.boolSign (x (s, ⟨0, hn⟩))

lemma blockFirstProd_def {n : ℕ} (t : ℕ) (hn : 1 ≤ n) : blockFirstProd t hn =
    fun x : Fin t × Fin n → Bool ↦ ∏ s : Fin t, CommunicationComplexity.boolSign (x (s, ⟨0, hn⟩)) :=
  by rfl

@[simp, grind =] lemma blockFirstProd_apply {n : ℕ} (t : ℕ) (hn : 1 ≤ n)
    (x : Fin t × Fin n → Bool) :
    blockFirstProd t hn x = ∏ s : Fin t, CommunicationComplexity.boolSign (x (s, ⟨0, hn⟩)) := by
  rfl

private def firstCoordIdx {t n : ℕ} (hn : 1 ≤ n) : Fin t → Fin (n + 1) :=
  fun _ ↦ (⟨0, hn⟩ : Fin n).succ

private lemma isBlockMultilinear_and_blockCoeff_blockFirstProd {t n : ℕ} (hn : 1 ≤ n) :
    IsBlockMultilinear (blockFirstProd t hn) ∧ ∀ idx : Fin t → Fin (n + 1),
      blockCoeff (blockFirstProd t hn) idx = if idx = firstCoordIdx hn then 1 else 0 := by
  refine isBlockMultilinear_and_blockCoeff_of_eq_sum
    (c := fun idx ↦ if idx = firstCoordIdx hn then 1 else 0) fun x ↦ ?_
  rw [Finset.sum_eq_single (firstCoordIdx hn)]
  · simp only [↓reduceIte, one_mul, blockFirstProd_apply]
    exact Finset.prod_congr rfl fun s _ ↦ (blockVarEval_succ x s ⟨0, hn⟩).symm
  · intro idx _ hne; simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- For every $t \ge 1$ and $n \ge 1$, `blockFirstProd t hn` is block-multilinear with
$\|a\|_{\mathrm{cb}} = 1$ and $\frac{1}{t} \sum_{s, j} \sqrt{\mathrm{Inf}_{(s, j)}[a]} = 1$. -/
theorem optimalAA_blockMultilinear_tight {t n : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n) :
    IsBlockMultilinear (blockFirstProd t hn) ∧
      blockCBNorm (blockFirstProd t hn) = 1 ∧
      (∑ s : Fin t, ∑ j : Fin n,
        Real.sqrt (BooleanFunction.coordInf (s, j) (blockFirstProd t hn))) / (t : ℝ) = 1 := by
  obtain ⟨ha, hcoeff⟩ := isBlockMultilinear_and_blockCoeff_blockFirstProd (t := t) hn
  have hinf (s : Fin t) (j : Fin n) :
      BooleanFunction.coordInf (s, j) (blockFirstProd t hn) = if j = ⟨0, hn⟩ then 1 else 0 := by
    rw [ha.coordInf_eq_sum_blockCoeff_sq s j]
    by_cases hj : j = ⟨0, hn⟩
    · subst hj; rw [Finset.sum_eq_single (firstCoordIdx hn)]
      · rw [hcoeff]; simp
      · intro idx _ hne; rw [hcoeff]; simp [hne]
      · intro hmem; exact absurd ((Finset.mem_filter (p := fun idx : Fin t → Fin (n + 1) ↦
          idx s = (⟨0, hn⟩ : Fin n).succ)).mpr ⟨Finset.mem_univ _, rfl⟩) hmem
    · simp only [hj, ↓reduceIte]
      refine Finset.sum_eq_zero fun idx hidx ↦ ?_
      have hne : idx ≠ firstCoordIdx hn := fun heq ↦ hj (Fin.succ_injective _
        ((Finset.mem_filter.mp hidx).2.symm.trans (congrFun heq s)))
      rw [hcoeff]; simp [hne]
  have hlhs :
      (∑ s : Fin t, ∑ j : Fin n,
        Real.sqrt (BooleanFunction.coordInf (s, j) (blockFirstProd t hn))) / (t : ℝ) = 1 := by
    have hinner (s : Fin t) :
        (∑ j : Fin n, Real.sqrt (BooleanFunction.coordInf (s, j) (blockFirstProd t hn))) = 1 := by
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp [hinf]
      · intro j _ hne; simp [hinf, hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      div_self (Nat.cast_pos.mpr ht).ne']
  have hcb_le : blockCBNorm (blockFirstProd t hn) ≤ 1 := by
    refine (blockCBNorm_le_sum_abs _).trans ?_
    rw [Finset.sum_eq_single (firstCoordIdx hn)]
    · rw [hcoeff]; simp
    · intro idx _ hne; rw [hcoeff]; simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  exact ⟨ha, le_antisymm hcb_le (hlhs ▸ ha.sum_sqrt_coordInf_div_le_blockCBNorm ht), hlhs⟩

/-- Every block-multilinear polynomial $a$ across $t \ge 1$ blocks satisfies the total-influence
bound $\mathrm{Inf}[a]^2 / t^2 \le \max_{(s, j)} \mathrm{Inf}_{(s, j)}[a] \cdot
\|a\|_{\mathrm{cb}}^2$. -/
theorem IsBlockMultilinear.totalInf_sq_div_le_maxCoordInf_mul_blockCBNorm_sq {t n : ℕ}
    (ht : 1 ≤ t) {a : (Fin t × Fin n → Bool) → ℝ} (ha : IsBlockMultilinear a) :
    BooleanFunction.totalInf a ^ 2 / (t : ℝ) ^ 2 ≤
      BooleanFunction.maxCoordInf a * blockCBNorm a ^ 2 := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have htot : BooleanFunction.totalInf a ≤
      (∑ s : Fin t, ∑ j : Fin n, Real.sqrt (BooleanFunction.coordInf (s, j) a)) *
        Real.sqrt (BooleanFunction.maxCoordInf a) := by
    rw [BooleanFunction.totalInf_def, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j _ ↦ ?_
    conv_lhs => rw [← Real.mul_self_sqrt (BooleanFunction.coordInf_nonneg (s, j) a)]
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (BooleanFunction.coordInf_le_maxCoordInf (s, j) a)) (Real.sqrt_nonneg _)
  have hdiv : BooleanFunction.totalInf a / (t : ℝ) ≤
      Real.sqrt (BooleanFunction.maxCoordInf a) * blockCBNorm a :=
    (div_le_div_of_nonneg_right htot ht_pos.le).trans
      ((by ring : _ = Real.sqrt (BooleanFunction.maxCoordInf a) *
        ((∑ s : Fin t, ∑ j : Fin n, Real.sqrt (BooleanFunction.coordInf (s, j) a)) /
          (t : ℝ))).trans_le
        (mul_le_mul_of_nonneg_left (ha.sum_sqrt_coordInf_div_le_blockCBNorm ht)
          (Real.sqrt_nonneg _)))
  calc BooleanFunction.totalInf a ^ 2 / (t : ℝ) ^ 2
      = (BooleanFunction.totalInf a / (t : ℝ)) ^ 2 := (div_pow _ _ 2).symm
    _ ≤ (Real.sqrt (BooleanFunction.maxCoordInf a) * blockCBNorm a) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (BooleanFunction.totalInf_nonneg a) ht_pos.le) hdiv 2
    _ = BooleanFunction.maxCoordInf a * blockCBNorm a ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (BooleanFunction.maxCoordInf_nonneg a)]

/-- Every block-multilinear polynomial $a$ across $t \ge 1$ blocks with $\|a\|_{\mathrm{cb}} \le 1$
satisfies $\mathrm{Inf}[a]^2 / t^2 \le \max_{(s, j)} \mathrm{Inf}_{(s, j)}[a]$. -/
theorem IsBlockMultilinear.totalInf_sq_div_le_maxCoordInf {t n : ℕ} (ht : 1 ≤ t)
    {a : (Fin t × Fin n → Bool) → ℝ} (ha : IsBlockMultilinear a) (hcb : blockCBNorm a ≤ 1) :
    BooleanFunction.totalInf a ^ 2 / (t : ℝ) ^ 2 ≤ BooleanFunction.maxCoordInf a :=
  (ha.totalInf_sq_div_le_maxCoordInf_mul_blockCBNorm_sq ht).trans
    (mul_le_of_le_one_right (BooleanFunction.maxCoordInf_nonneg a)
      (by nlinarith [blockCBNorm_nonneg a, hcb]))

/-- By Poincaré's inequality $\mathrm{Var}[a] \le \mathrm{Inf}[a]$, every block-multilinear
polynomial $a$ across $t \ge 1$ blocks with $\|a\|_{\mathrm{cb}} \le 1$ satisfies
$\mathrm{Var}[a]^2 / t^2 \le \max_{(s, j)} \mathrm{Inf}_{(s, j)}[a]$. -/
theorem IsBlockMultilinear.cubeVar_sq_div_le_maxCoordInf {t n : ℕ} (ht : 1 ≤ t)
    {a : (Fin t × Fin n → Bool) → ℝ} (ha : IsBlockMultilinear a) (hcb : blockCBNorm a ≤ 1) :
    BooleanFunction.cubeVar a ^ 2 / (t : ℝ) ^ 2 ≤ BooleanFunction.maxCoordInf a :=
  (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (BooleanFunction.cubeVar_nonneg a) (BooleanFunction.cubeVar_le_totalInf a) 2)
    (sq_nonneg (t : ℝ))).trans (ha.totalInf_sq_div_le_maxCoordInf ht hcb)

end OptimalRootInfluence

/-! ### Section 3: Corollary 3.3 (Optimal CB Bohnenblust–Hille Inequality with Constant 1) -/

section BohnenblustHille

/-- Every block-multilinear polynomial (and more generally every Boolean function via its
block-multilinear projection) across $t \ge 1$ blocks satisfies the completely bounded
Bohnenblust–Hille inequality with optimal constant $1$:
$(\sum_{\mathbf{i} \in [n]_0^t} |p_{\mathbf{i}}|^{2t/(t+1)})^{(t+1)/(2t)} \le \|p\|_{\mathrm{cb}}$.
-/
theorem bh_blockCoeff_le_blockCBNorm {t n : ℕ} (ht : 1 ≤ t)
    (p : (Fin t × Fin n → Bool) → ℝ) :
    (∑ idx : Fin t → Fin (n + 1), |blockCoeff p idx| ^ TauCeti.bhExponent t) ^
        (1 / TauCeti.bhExponent t) ≤
      blockCBNorm p := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  set P : ℝ := ∏ s : Fin t, ∑ i : Fin (n + 1),
    Real.sqrt (∑ idx ∈ Finset.univ.filter (fun idx : Fin t → Fin (n + 1) ↦ idx s = i),
      blockCoeff p idx ^ 2)
  have hP_nn : 0 ≤ P := Finset.prod_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
  have hP_le : P ≤ ∏ _ : Fin t, blockCBNorm p :=
    Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
      fun s _ ↦ sum_sqrt_blockCoeff_sq_le_blockCBNorm p s
  refine (Real.blei_l1_l2_mixed_norm_filter_le ht (blockCoeff p)).trans
    ((Real.rpow_le_rpow hP_nn hP_le (one_div_nonneg.mpr ht_pos.le)).trans_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
    ← Real.rpow_mul (blockCBNorm_nonneg p), mul_one_div_cancel ht_pos.ne', Real.rpow_one]

/-- Across every degree $t \ge 1$ and block size $n \ge 1$, both the $\ell_{2t/(t+1)}$ norm of
`blockCoeff` and `blockCBNorm` equal $1$ on `blockFirstProd t hn`. -/
theorem bh_blockCoeff_blockFirstProd_eq {t n : ℕ} (ht : 1 ≤ t) (hn : 1 ≤ n) :
    (∑ idx : Fin t → Fin (n + 1),
        |blockCoeff (blockFirstProd t hn) idx| ^ TauCeti.bhExponent t) ^
      (1 / TauCeti.bhExponent t) = 1 ∧
      blockCBNorm (blockFirstProd t hn) = 1 := by
  obtain ⟨_, hcoeff⟩ := isBlockMultilinear_and_blockCoeff_blockFirstProd (t := t) hn
  have hexp_pos : 0 < TauCeti.bhExponent t := TauCeti.bhExponent_pos ht
  refine ⟨?_, (optimalAA_blockMultilinear_tight ht hn).2.1⟩
  have hsum : (∑ idx : Fin t → Fin (n + 1),
      |blockCoeff (blockFirstProd t hn) idx| ^ TauCeti.bhExponent t) = 1 := by
    rw [Finset.sum_eq_single (firstCoordIdx hn)]
    · rw [hcoeff]; simp
    · intro idx _ hne; rw [hcoeff]; simp [hne, Real.zero_rpow hexp_pos.ne']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hsum, Real.one_rpow]

/-- For $n \ge 1$, the single-variable linear coordinate $p(x) = \sigma(x(0, 0))$ on $t = 1$ block
is block-multilinear and satisfies both $\|p\|_{\mathrm{cb}} = 1$ and
$(\sum_{\mathbf{i}} |p_{\mathbf{i}}|^{\mathrm{bhExponent}(1)})^{1/\mathrm{bhExponent}(1)} = 1$. -/
theorem bh_blockCoeff_fin_one_tight {n : ℕ} (hn : 1 ≤ n) :
    let p : (Fin 1 × Fin n → Bool) → ℝ :=
      fun x ↦ CommunicationComplexity.boolSign (x (0, ⟨0, hn⟩))
    IsBlockMultilinear p ∧ blockCBNorm p = 1 ∧
      (∑ idx : Fin 1 → Fin (n + 1), |blockCoeff p idx| ^ TauCeti.bhExponent 1) ^
        (1 / TauCeti.bhExponent 1) = 1 := by
  intro p
  have hp_eq : p = blockFirstProd 1 hn := by funext x; simp [p, blockFirstProd_apply]
  rw [hp_eq]
  obtain ⟨hm, hcb, _⟩ := optimalAA_blockMultilinear_tight le_rfl hn
  exact ⟨hm, hcb, (bh_blockCoeff_blockFirstProd_eq le_rfl hn).1⟩

end BohnenblustHille

end Papers.arxiv_2609_05201
