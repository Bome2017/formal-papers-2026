module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Schmitz, Hannes Gernandt, Maria C.
   Honecker, Karl Worthmann, "Data informativity for feedback rectification of switched linear
   systems", arXiv:2607.19578, https://arxiv.org/abs/2607.19578. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19578.Defs
public import Mathlib.Algebra.Order.Star.Real
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.WillemsFundamentalLemma
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Data Consistency, System Identification, Willems' Lemma, and Left Annihilators

Formalization of Section 3.1 of Schmitz, Gernandt, Honecker, and Worthmann,
*Data informativity for feedback rectification of switched linear systems*
(`arXiv:2607.19578v2`), under standard Lean axioms:

- **Direct system identification** (`cor:full_rank_rectification`, Equation (25)): recovery of
  `[A  B]` via the Moore–Penrose pseudoinverse `[X; U]†` (`fromRows_isMoorePenroseInverse_pinv`)
  when `[X; U]` has full row rank `n + m`.
- **Data consistency and affine parametrization** (`lem:data_consistency`, Equation (15)):
  4-way equivalence characterizing `Σ_q(D_q) ≠ ∅`, Moore–Penrose affine parametrization of all
  data-compatible systems, annihilator duality for `im [X; U]`, and singleton equivalence under
  full row rank.
- **Willems' fundamental lemma and mosaic-Hankel extension**: full-row-rank criteria for
  single-trajectory (`u_0, ..., u_{T-1}`) and collectively persistently exciting fragmented
  input–state data (Willems et al. 2005; van Waarde et al. 2020).
- **Data-based kernel parametrization** (`cor:full_rank_rectification`, Equation (26)):
  characterization of `ker [λ I - A  B]` and `im N(λ)` via `[X; -U] ker(λ X - X_+)`.
- **Left annihilators and reduced data pencil** (`eq:left_annihilator`,
  `lem:reduced_eigenspace`): existence and rank `2n - rank [X; X_+]` of a full-row-rank left
  annihilator `L = [L₀, L₁]`, modewise equivalence `E_q^D(λ) = ker (L₀ + λ L₁)`, and joint
  reduced pencil representation `E^D(λ) = ker Φ(λ)`.
-/

public section

namespace Papers.arxiv_2607_19578

open Matrix

/-! ### 1. Direct system identification via Moore–Penrose pseudoinverse -/

section SystemIdentification

private lemma surjective_mulVec_of_rank_eq_card {K r c : Type*} [Field K] [Fintype r]
    [Fintype c] {M : Matrix r c K} (hRank : M.rank = Fintype.card r) :
    Function.Surjective M.mulVec := by
  have hfin : Module.finrank K (LinearMap.range M.mulVecLin) = Module.finrank K (r → K) := by
    rw [← Matrix.rank, hRank, Module.finrank_fintype_fun_eq_card]
  have htop : LinearMap.range M.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq hfin
  exact LinearMap.range_eq_top.mp htop

private lemma mul_pinv_eq_one_of_rank_eq_card {r c : Type*} [Fintype r] [DecidableEq r]
    [Fintype c] {M : Matrix r c ℝ} (hRank : M.rank = Fintype.card r) :
    M * M.pinv = 1 := by
  have hsurj := surjective_mulVec_of_rank_eq_card hRank
  ext i j
  obtain ⟨z, hz⟩ := hsurj (Pi.single j (1 : ℝ))
  have h1 : ((M * M.pinv) *ᵥ (M *ᵥ z)) i = (M *ᵥ z) i := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_pinv_mul_self]
  rw [hz, Matrix.mulVec_single_one, Matrix.col_apply] at h1
  simpa only [Matrix.one_apply, Pi.single_apply, eq_comm] using h1

/-- The canonical Moore–Penrose pseudoinverse of the stacked real data matrix `[X; U]` satisfies
all four Penrose equations. -/
theorem fromRows_isMoorePenroseInverse_pinv {ι : Type*} [Fintype ι] {n m : ℕ}
    (X : Matrix (Fin n) ι ℝ) (U : Matrix (Fin m) ι ℝ) :
    Matrix.IsMoorePenroseInverse (Matrix.fromRows X U) (Matrix.fromRows X U).pinv :=
  Matrix.isMoorePenroseInverse_pinv (Matrix.fromRows X U)

/-- For any finitely indexed real data matrices `X` and `U` such that `[X; U]` has full row rank
`n + m`, the Moore–Penrose pseudoinverse `[X; U]†` is a right inverse of `[X; U]`. -/
theorem fromRows_mul_pinv_of_rank {ι : Type*} [Fintype ι] {n m : ℕ}
    {X : Matrix (Fin n) ι ℝ} {U : Matrix (Fin m) ι ℝ}
    (hRank : (Matrix.fromRows X U).rank = n + m) :
    Matrix.fromRows X U * (Matrix.fromRows X U).pinv = 1 := by
  refine mul_pinv_eq_one_of_rank_eq_card ?_
  simpa only [Fintype.card_sum, Fintype.card_fin] using hRank

/-- When `[X; U]` has full row rank `n + m`, its Moore–Penrose pseudoinverse is a right inverse:
`[X; U] * [X; U]† = I`. -/
theorem fromRows_mul_pinv_of_fullRowRankData {n m T : ℕ}
    {X : Matrix (Fin n) (Fin T) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    (hRank : IsFullRowRankData X U) :
    Matrix.fromRows X U * (Matrix.fromRows X U).pinv = 1 :=
  fromRows_mul_pinv_of_rank ((isFullRowRankData_iff X U).mp hRank)

/-- Direct system identification for arbitrarily indexed full-row-rank data matrices:
if `X_+ = A X + B U` and `rank [X; U] = n + m`, then `[A  B] = X_+ [X; U]†`. -/
theorem sysId_from_fullRowRankData_indexed {ι : Type*} [Fintype ι] {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X : Matrix (Fin n) ι ℝ} {U : Matrix (Fin m) ι ℝ} {XPlus : Matrix (Fin n) ι ℝ}
    (hDyn : XPlus = A * X + B * U) (hRank : (Matrix.fromRows X U).rank = n + m) :
    Matrix.fromCols A B = XPlus * (Matrix.fromRows X U).pinv := by
  have hfac : XPlus = Matrix.fromCols A B * Matrix.fromRows X U := by
    rw [hDyn, Matrix.fromCols_mul_fromRows]
  rw [hfac, Matrix.mul_assoc, fromRows_mul_pinv_of_rank hRank, Matrix.mul_one]

/-- Direct system identification from full-row-rank trajectory data:
if `X_+ = A X + B U` and `rank [X; U] = n + m`, then `[A  B] = X_+ [X; U]†`. -/
theorem sysId_from_fullRowRankData {n m T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X : Matrix (Fin n) (Fin T) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    {XPlus : Matrix (Fin n) (Fin T) ℝ}
    (hDyn : XPlus = A * X + B * U) (hRank : IsFullRowRankData X U) :
    Matrix.fromCols A B = XPlus * (Matrix.fromRows X U).pinv :=
  sysId_from_fullRowRankData_indexed hDyn ((isFullRowRankData_iff X U).mp hRank)

end SystemIdentification

/-! ### 2. Data consistency, affine parametrization, and annihilator duality -/

section DataConsistency

/-- Membership of `Sum.elim v w` in `im [X; U]` is equivalent to existence of a common
preimage `g` satisfying `X *ᵥ g = v` and `U *ᵥ g = w`. -/
theorem mem_range_fromRows_iff {K ι : Type*} [CommSemiring K] [Fintype ι] {n m : ℕ}
    (X : Matrix (Fin n) ι K) (U : Matrix (Fin m) ι K) (v : Fin n → K) (w : Fin m → K) :
    Sum.elim v w ∈ LinearMap.range (Matrix.fromRows X U).mulVecLin ↔
      ∃ g : ι → K, X *ᵥ g = v ∧ U *ᵥ g = w := by
  simp only [LinearMap.mem_range]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g, ?_, ?_⟩
    · ext i
      simpa [Matrix.mulVec, dotProduct] using congr_fun hg (Sum.inl i)
    · ext j
      simpa [Matrix.mulVec, dotProduct] using congr_fun hg (Sum.inr j)
  · rintro ⟨g, hXg, hUg⟩
    refine ⟨g, ?_⟩
    ext (i | j)
    · simpa [Matrix.mulVec, dotProduct] using congr_fun hXg i
    · simpa [Matrix.mulVec, dotProduct] using congr_fun hUg j

/-- Vector-row annihilator duality: over any field `K`, if every row vector `(δA, δB)`
satisfying `δA ᵥ* X + δB ᵥ* U = 0` also satisfies `δA ⬝ᵥ v + δB ⬝ᵥ w = 0`, then `(v, w)` lies in
the range of `[X; U]`. -/
theorem mem_range_fromRows_of_forall_vecMul_eq_zero {K ι : Type*} [Field K] [Fintype ι]
    {n m : ℕ} {X : Matrix (Fin n) ι K} {U : Matrix (Fin m) ι K}
    {v : Fin n → K} {w : Fin m → K}
    (h : ∀ (δA : Fin n → K) (δB : Fin m → K),
      δA ᵥ* X + δB ᵥ* U = 0 → δA ⬝ᵥ v + δB ⬝ᵥ w = 0) :
    Sum.elim v w ∈ LinearMap.range (Matrix.fromRows X U).mulVecLin := by
  classical
  by_contra hnot
  obtain ⟨f, hfy, hker⟩ := Submodule.exists_le_ker_of_notMem hnot
  let δ : Fin n ⊕ Fin m → K := fun k ↦ f (Pi.single k 1)
  have hf_eq : ∀ y : Fin n ⊕ Fin m → K, f y = δ ⬝ᵥ y := fun y ↦ by
    have hy : y = ∑ k : Fin n ⊕ Fin m, y k • Pi.single k (1 : K) := by
      ext k'
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy]
    simp [map_sum, map_smul, dotProduct, δ, smul_eq_mul, mul_comm]
  have hmul : (δ ∘ Sum.inl) ᵥ* X + (δ ∘ Sum.inr) ᵥ* U = 0 := by
    rw [← Matrix.vecMul_fromRows]
    ext c
    have hc : Matrix.fromRows X U *ᵥ Pi.single c (1 : K) ∈
        LinearMap.range (Matrix.fromRows X U).mulVecLin := ⟨Pi.single c 1, rfl⟩
    have hfc := LinearMap.mem_ker.mp (hker hc)
    rw [hf_eq, Matrix.dotProduct_mulVec, dotProduct_single, mul_one] at hfc
    exact hfc
  have hdot := h (δ ∘ Sum.inl) (δ ∘ Sum.inr) hmul
  apply hfy
  rw [hf_eq (Sum.elim v w)]
  simpa [dotProduct, Fintype.sum_sum_type] using hdot

/-- Matrix annihilator duality over any field `K` (including `ℝ` and `ℂ`) for `n > 0`: if
every `[ΔA  ΔB]` with `[ΔA  ΔB] * [X; U] = 0` satisfies `ΔA *ᵥ v + ΔB *ᵥ w = 0`, then `(v, w)`
lies in the range of `[X; U]`. -/
theorem mem_range_fromRows_of_forall_annihilating_mul_eq_zero {K ι : Type*} [Field K] [Fintype ι]
    {n m : ℕ} (hn : 0 < n) {X : Matrix (Fin n) ι K} {U : Matrix (Fin m) ι K}
    {v : Fin n → K} {w : Fin m → K}
    (h : ∀ (ΔA : Matrix (Fin n) (Fin n) K) (ΔB : Matrix (Fin n) (Fin m) K),
      Matrix.fromCols ΔA ΔB * Matrix.fromRows X U = 0 → ΔA *ᵥ v + ΔB *ᵥ w = 0) :
    Sum.elim v w ∈ LinearMap.range (Matrix.fromRows X U).mulVecLin := by
  refine mem_range_fromRows_of_forall_vecMul_eq_zero fun δA δB hδ ↦ ?_
  let i₀ : Fin n := ⟨0, hn⟩
  let ΔA : Matrix (Fin n) (Fin n) K := Matrix.of fun i j ↦ if i = i₀ then δA j else 0
  let ΔB : Matrix (Fin n) (Fin m) K := Matrix.of fun i j ↦ if i = i₀ then δB j else 0
  have hM : Matrix.fromCols ΔA ΔB * Matrix.fromRows X U = 0 := by
    rw [Matrix.fromCols_mul_fromRows]
    ext i c
    by_cases hi : i = i₀
    · subst hi
      have hc := congr_fun hδ c
      simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, ΔA, ΔB] using hc
    · simp [Matrix.mul_apply, ΔA, ΔB, hi]
  have hvw := congr_fun (h ΔA ΔB hM) i₀
  simpa [Matrix.mulVec, dotProduct, ΔA, ΔB] using hvw

/-- Complex-vector variant of matrix annihilator duality: for real data `[X; U]` (`n > 0`) and
complex vectors `v : Fin n → ℂ`, `w : Fin m → ℂ`, if every real annihilator `[ΔA  ΔB]` of
`[X; U]` satisfies `ΔA *ᵥ v + ΔB *ᵥ w = 0`, then `(v, w)` lies in the complex range of
`[X; U]`. -/
theorem mem_range_fromRows_complex_of_forall_real_annihilating_mul_eq_zero {ι : Type*} [Fintype ι]
    {n m : ℕ} (hn : 0 < n) {X : Matrix (Fin n) ι ℝ} {U : Matrix (Fin m) ι ℝ}
    {v : Fin n → ℂ} {w : Fin m → ℂ}
    (h : ∀ (ΔA : Matrix (Fin n) (Fin n) ℝ) (ΔB : Matrix (Fin n) (Fin m) ℝ),
      Matrix.fromCols ΔA ΔB * Matrix.fromRows X U = 0 →
        ΔA.map Complex.ofReal *ᵥ v + ΔB.map Complex.ofReal *ᵥ w = 0) :
    Sum.elim v w ∈ LinearMap.range ((Matrix.fromRows X U).map Complex.ofReal).mulVecLin := by
  have hre : Sum.elim (fun i ↦ (v i).re) (fun j ↦ (w j).re) ∈
      LinearMap.range (Matrix.fromRows X U).mulVecLin := by
    refine mem_range_fromRows_of_forall_annihilating_mul_eq_zero hn fun ΔA ΔB hΔ ↦ ?_
    ext i
    have hi := congr_arg Complex.re (congr_fun (h ΔA ΔB hΔ) i)
    simpa [Matrix.mulVec, dotProduct] using hi
  have him : Sum.elim (fun i ↦ (v i).im) (fun j ↦ (w j).im) ∈
      LinearMap.range (Matrix.fromRows X U).mulVecLin := by
    refine mem_range_fromRows_of_forall_annihilating_mul_eq_zero hn fun ΔA ΔB hΔ ↦ ?_
    ext i
    have hi := congr_arg Complex.im (congr_fun (h ΔA ΔB hΔ) i)
    simpa [Matrix.mulVec, dotProduct] using hi
  rw [mem_range_fromRows_iff] at hre him
  rcases hre with ⟨gRe, hgReX, hgReU⟩
  rcases him with ⟨gIm, hgImX, hgImU⟩
  refine ⟨fun t ↦ (gRe t : ℂ) + (gIm t : ℂ) * Complex.I, ?_⟩
  ext (i | j)
  · have hXre := congr_fun hgReX i
    have hXim := congr_fun hgImX i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Matrix.fromRows_apply_inl, Sum.elim_inl]
    apply Complex.ext
    · simpa [Complex.add_re, Complex.mul_re, Matrix.mulVec, dotProduct] using hXre
    · simpa [Complex.add_im, Complex.mul_im, Matrix.mulVec, dotProduct] using hXim
  · have hUre := congr_fun hgReU j
    have hUim := congr_fun hgImU j
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Matrix.fromRows_apply_inr, Sum.elim_inr]
    apply Complex.ext
    · simpa [Complex.add_re, Complex.mul_re, Matrix.mulVec, dotProduct] using hUre
    · simpa [Complex.add_im, Complex.mul_im, Matrix.mulVec, dotProduct] using hUim

/-- Block transpose identity `[Xᵀ  Uᵀ  (X_+)ᵀ]ᵀ = [[X; U]; X_+]`. -/
theorem transpose_fromCols_transpose_eq_fromRows {n m T : ℕ}
    (X : Matrix (Fin n) (Fin T) ℝ) (U : Matrix (Fin m) (Fin T) ℝ)
    (XPlus : Matrix (Fin n) (Fin T) ℝ) :
    (Matrix.fromCols (Matrix.fromCols Xᵀ Uᵀ) XPlusᵀ)ᵀ =
      Matrix.fromRows (Matrix.fromRows X U) XPlus := by
  ext ((i | i) | i) j <;> simp

/-- **Lemma `lem:data_consistency`**: four-way equivalence for nonemptiness of the consistency
set `Σ(D) = {(A, B) : X_+ = A X + B U}`. -/
theorem data_consistency_tfae {n m T : ℕ}
    (X : Matrix (Fin n) (Fin T) ℝ) (U : Matrix (Fin m) (Fin T) ℝ)
    (XPlus : Matrix (Fin n) (Fin T) ℝ) :
    List.TFAE
      [ (consistentSet X U XPlus).Nonempty,
        LinearMap.ker (Matrix.fromRows X U).mulVecLin ≤ LinearMap.ker XPlus.mulVecLin,
        XPlus * (1 - (Matrix.fromRows X U).pinv * Matrix.fromRows X U) = 0,
        (Matrix.fromRows (Matrix.fromRows X U) XPlus).rank = (Matrix.fromRows X U).rank ] := by
  let W := Matrix.fromRows X U
  let M := Matrix.fromRows W XPlus
  have h01 : (consistentSet X U XPlus).Nonempty →
      LinearMap.ker W.mulVecLin ≤ LinearMap.ker XPlus.mulVecLin := by
    rintro ⟨⟨A, B⟩, hAB⟩ g hg
    rw [mem_consistentSet_iff] at hAB
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hg ⊢
    have hfac : XPlus = Matrix.fromCols A B * W := by
      rw [hAB, Matrix.fromCols_mul_fromRows]
    rw [hfac, ← Matrix.mulVec_mulVec, hg, Matrix.mulVec_zero]
  have h12 : LinearMap.ker W.mulVecLin ≤ LinearMap.ker XPlus.mulVecLin →
      XPlus * (1 - W.pinv * W) = 0 := by
    intro hle
    have hmul : ∀ g : Fin T → ℝ, (XPlus * (1 - W.pinv * W)) *ᵥ g = 0 := fun g ↦ by
      have hgker : (1 - W.pinv * W) *ᵥ g ∈ LinearMap.ker W.mulVecLin := by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_sub,
          Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self, sub_self,
          Matrix.zero_mulVec]
      simpa [Matrix.mulVec_mulVec] using hle hgker
    ext i t
    simpa [Matrix.mulVec_single_one, Matrix.col_apply] using congr_fun (hmul (Pi.single t 1)) i
  have h20 : XPlus * (1 - W.pinv * W) = 0 → (consistentSet X U XPlus).Nonempty := by
    intro h0
    have hfac : XPlus = (XPlus * W.pinv) * W := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_zero] at h0
      exact h0
    let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (XPlus * W.pinv) i (Sum.inl j)
    let B : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j ↦ (XPlus * W.pinv) i (Sum.inr j)
    have hAB_cols : Matrix.fromCols A B = XPlus * W.pinv := by
      ext i (j | j) <;> simp [A, B]
    refine ⟨(A, B), ?_⟩
    rw [mem_consistentSet_iff]
    calc XPlus = (XPlus * W.pinv) * W := hfac
      _ = Matrix.fromCols A B * W := by rw [hAB_cols]
      _ = A * X + B * U := Matrix.fromCols_mul_fromRows A B X U
  have hkerM : LinearMap.ker M.mulVecLin =
      LinearMap.ker W.mulVecLin ⊓ LinearMap.ker XPlus.mulVecLin := by
    ext g
    simp only [Submodule.mem_inf, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro hg
      refine ⟨?_, ?_⟩
      · ext (i | j)
        · simpa [M, W, Matrix.mulVec, dotProduct] using congr_fun hg (Sum.inl (Sum.inl i))
        · simpa [M, W, Matrix.mulVec, dotProduct] using congr_fun hg (Sum.inl (Sum.inr j))
      · ext i
        simpa [M, Matrix.mulVec, dotProduct] using congr_fun hg (Sum.inr i)
    · rintro ⟨hgW, hgP⟩
      ext ((i | j) | i)
      · simpa [M, W, Matrix.mulVec, dotProduct] using congr_fun hgW (Sum.inl i)
      · simpa [M, W, Matrix.mulVec, dotProduct] using congr_fun hgW (Sum.inr j)
      · simpa [M, Matrix.mulVec, dotProduct] using congr_fun hgP i
  have h13 : LinearMap.ker W.mulVecLin ≤ LinearMap.ker XPlus.mulVecLin ↔ M.rank = W.rank := by
    have hker_le : LinearMap.ker M.mulVecLin ≤ LinearMap.ker W.mulVecLin := by
      rw [hkerM]
      exact inf_le_left
    have hrnM : M.rank + Module.finrank ℝ (LinearMap.ker M.mulVecLin) =
        Module.finrank ℝ (Fin T → ℝ) := by
      simpa [Matrix.rank] using LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    have hrnW : W.rank + Module.finrank ℝ (LinearMap.ker W.mulVecLin) =
        Module.finrank ℝ (Fin T → ℝ) := by
      simpa [Matrix.rank] using LinearMap.finrank_range_add_finrank_ker W.mulVecLin
    constructor
    · intro hle
      have hkeq : LinearMap.ker M.mulVecLin = LinearMap.ker W.mulVecLin := by
        rw [hkerM, inf_eq_left.mpr hle]
      rw [hkeq] at hrnM
      omega
    · intro hrk
      have hfin : Module.finrank ℝ (LinearMap.ker M.mulVecLin) =
          Module.finrank ℝ (LinearMap.ker W.mulVecLin) := by omega
      have hkeq := Submodule.eq_of_le_of_finrank_eq hker_le hfin
      have hle' : LinearMap.ker M.mulVecLin ≤ LinearMap.ker XPlus.mulVecLin := by
        rw [hkerM]
        exact inf_le_right
      rwa [hkeq] at hle'
  refine List.tfae_of_forall (b := LinearMap.ker W.mulVecLin ≤ LinearMap.ker XPlus.mulVecLin) ?_
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact ⟨h01, fun hle ↦ h20 (h12 hle)⟩
  · exact Iff.rfl
  · exact ⟨fun h0 ↦ h01 (h20 h0), h12⟩
  · exact h13.symm

/-- Equivalence (i) ↔ (ii) of `lem:data_consistency`: `Σ(D) ≠ ∅ ↔ ker [X; U] ⊆ ker X_+`. -/
theorem consistentSet_nonempty_iff_ker_le {n m T : ℕ}
    (X : Matrix (Fin n) (Fin T) ℝ) (U : Matrix (Fin m) (Fin T) ℝ)
    (XPlus : Matrix (Fin n) (Fin T) ℝ) :
    (consistentSet X U XPlus).Nonempty ↔
      LinearMap.ker (Matrix.fromRows X U).mulVecLin ≤ LinearMap.ker XPlus.mulVecLin :=
  (data_consistency_tfae X U XPlus).out 1 2

/-- Equivalence (i) ↔ (iii) of `lem:data_consistency`:
`Σ(D) ≠ ∅ ↔ X_+ (I - [X; U]† [X; U]) = 0`. -/
theorem consistentSet_nonempty_iff_mul_pinv_eq_zero {n m T : ℕ}
    (X : Matrix (Fin n) (Fin T) ℝ) (U : Matrix (Fin m) (Fin T) ℝ)
    (XPlus : Matrix (Fin n) (Fin T) ℝ) :
    (consistentSet X U XPlus).Nonempty ↔
      XPlus * (1 - (Matrix.fromRows X U).pinv * Matrix.fromRows X U) = 0 :=
  (data_consistency_tfae X U XPlus).out 1 3

/-- Equivalence (i) ↔ (iv) of `lem:data_consistency`:
`Σ(D) ≠ ∅ ↔ rank [[X; U]; X_+] = rank [X; U]`. -/
theorem consistentSet_nonempty_iff_rank_fromRows_eq {n m T : ℕ}
    (X : Matrix (Fin n) (Fin T) ℝ) (U : Matrix (Fin m) (Fin T) ℝ)
    (XPlus : Matrix (Fin n) (Fin T) ℝ) :
    (consistentSet X U XPlus).Nonempty ↔
      (Matrix.fromRows (Matrix.fromRows X U) XPlus).rank = (Matrix.fromRows X U).rank :=
  (data_consistency_tfae X U XPlus).out 1 4

/-- **Affine parametrization of the consistency set (`lem:data_consistency`, Equation (15))**:
when `Σ(D) ≠ ∅`, `(A, B) ∈ Σ(D)` if and only if `[A  B] = X_+ [X; U]† + Z (I - [X; U] [X; U]†)`
for some `Z ∈ ℝ^{n × (n + m)}`. -/
theorem consistentSet_parametrization {n m T : ℕ}
    {X : Matrix (Fin n) (Fin T) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    {XPlus : Matrix (Fin n) (Fin T) ℝ}
    (hCons : (consistentSet X U XPlus).Nonempty)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (A, B) ∈ consistentSet X U XPlus ↔
      ∃ Z : Matrix (Fin n) (Fin n ⊕ Fin m) ℝ,
        Matrix.fromCols A B =
          XPlus * (Matrix.fromRows X U).pinv +
            Z * (1 - Matrix.fromRows X U * (Matrix.fromRows X U).pinv) := by
  let W := Matrix.fromRows X U
  have hpinv : XPlus * (1 - W.pinv * W) = 0 :=
    (consistentSet_nonempty_iff_mul_pinv_eq_zero X U XPlus).mp hCons
  have hXPlus : XPlus * W.pinv * W = XPlus := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_zero] at hpinv
    exact hpinv.symm
  constructor
  · intro hAB
    rw [mem_consistentSet_iff] at hAB
    refine ⟨Matrix.fromCols A B, ?_⟩
    have hABW : Matrix.fromCols A B * W = XPlus := by
      rw [Matrix.fromCols_mul_fromRows, ← hAB]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hABW]
    abel
  · rintro ⟨Z, hZ⟩
    rw [mem_consistentSet_iff]
    calc XPlus = XPlus * W.pinv * W := hXPlus.symm
      _ = (XPlus * W.pinv + Z * (1 - W * W.pinv)) * W := by
        rw [Matrix.add_mul, Matrix.mul_assoc Z (1 - W * W.pinv) W, Matrix.sub_mul,
          Matrix.one_mul, Matrix.mul_pinv_mul_self, sub_self, Matrix.mul_zero, add_zero]
      _ = Matrix.fromCols A B * W := by rw [← hZ]
      _ = A * X + B * U := Matrix.fromCols_mul_fromRows A B X U

/-- Nullspace-factor characterization of `consistentSet`: when `Σ(D) ≠ ∅`, `(A, B) ∈ Σ(D)` if
and only if `[A  B] = X_+ [X; U]† + [ΔA  ΔB]` with `[ΔA  ΔB] [X; U] = 0`. -/
theorem mem_consistentSet_iff_exists_nullspace_factor {n m T : ℕ}
    {X : Matrix (Fin n) (Fin T) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    {XPlus : Matrix (Fin n) (Fin T) ℝ}
    (hCons : (consistentSet X U XPlus).Nonempty)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    (A, B) ∈ consistentSet X U XPlus ↔
      ∃ (ΔA : Matrix (Fin n) (Fin n) ℝ) (ΔB : Matrix (Fin n) (Fin m) ℝ),
        Matrix.fromCols ΔA ΔB * Matrix.fromRows X U = 0 ∧
          Matrix.fromCols A B = XPlus * (Matrix.fromRows X U).pinv + Matrix.fromCols ΔA ΔB := by
  let W := Matrix.fromRows X U
  have hpinv : XPlus * (1 - W.pinv * W) = 0 :=
    (consistentSet_nonempty_iff_mul_pinv_eq_zero X U XPlus).mp hCons
  have hXPlus : XPlus * W.pinv * W = XPlus := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, sub_eq_zero] at hpinv
    exact hpinv.symm
  constructor
  · intro hAB
    rw [mem_consistentSet_iff] at hAB
    let D := Matrix.fromCols A B - XPlus * W.pinv
    let ΔA : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ D i (Sum.inl j)
    let ΔB : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j ↦ D i (Sum.inr j)
    have hD : Matrix.fromCols ΔA ΔB = D := by ext i (j | j) <;> simp [ΔA, ΔB]
    refine ⟨ΔA, ΔB, ?_, ?_⟩
    · rw [hD, Matrix.sub_mul, Matrix.fromCols_mul_fromRows, ← hAB, hXPlus, sub_self]
    · rw [hD]
      exact (add_sub_cancel (XPlus * W.pinv) (Matrix.fromCols A B)).symm
  · rintro ⟨ΔA, ΔB, hΔ, hAB⟩
    rw [mem_consistentSet_iff]
    calc XPlus = XPlus * W.pinv * W + Matrix.fromCols ΔA ΔB * W := by
          rw [hXPlus, hΔ, add_zero]
      _ = (XPlus * W.pinv + Matrix.fromCols ΔA ΔB) * W := by rw [← Matrix.add_mul]
      _ = Matrix.fromCols A B * W := by rw [← hAB]
      _ = A * X + B * U := Matrix.fromCols_mul_fromRows A B X U

/-- Adding any `[ΔA  ΔB]` satisfying `[ΔA  ΔB] * [X; U] = 0` to a compatible pair `(A₀, B₀)`
yields another pair in `consistentSet X U XPlus`. -/
theorem add_mem_consistentSet_of_annihilating {n m T : ℕ}
    {X : Matrix (Fin n) (Fin T) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    {XPlus : Matrix (Fin n) (Fin T) ℝ}
    {A₀ ΔA : Matrix (Fin n) (Fin n) ℝ} {B₀ ΔB : Matrix (Fin n) (Fin m) ℝ}
    (h0 : (A₀, B₀) ∈ consistentSet X U XPlus)
    (hΔ : Matrix.fromCols ΔA ΔB * Matrix.fromRows X U = 0) :
    (A₀ + ΔA, B₀ + ΔB) ∈ consistentSet X U XPlus := by
  rw [mem_consistentSet_iff] at h0 ⊢
  rw [Matrix.fromCols_mul_fromRows] at hΔ
  calc XPlus = A₀ * X + B₀ * U := h0
    _ = A₀ * X + B₀ * U + (ΔA * X + ΔB * U) := by rw [hΔ, add_zero]
    _ = (A₀ + ΔA) * X + (B₀ + ΔB) * U := by
      rw [Matrix.add_mul, Matrix.add_mul]
      abel

/-- First part of `cor:full_rank_rectification` (for `n > 0` and nonempty `Σ(D)`):
`rank [X; U] = n + m` if and only if `Σ(D) = {(A, B)}` is a singleton, in which case
`[A  B] = X_+ [X; U]†`. -/
theorem isFullRowRankData_iff_consistentSet_singleton {n m T : ℕ} (hn : 0 < n)
    {X : Matrix (Fin n) (Fin T) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    {XPlus : Matrix (Fin n) (Fin T) ℝ}
    (hCons : (consistentSet X U XPlus).Nonempty) :
    IsFullRowRankData X U ↔
      ∃ A B, consistentSet X U XPlus = {(A, B)} ∧
        Matrix.fromCols A B = XPlus * (Matrix.fromRows X U).pinv := by
  let W := Matrix.fromRows X U
  constructor
  · intro hRank
    let K := XPlus * W.pinv
    let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ K i (Sum.inl j)
    let B : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j ↦ K i (Sum.inr j)
    have hAB : Matrix.fromCols A B = XPlus * W.pinv := by ext i (j | j) <;> simp [A, B, K]
    have hWW : W * W.pinv = 1 := fromRows_mul_pinv_of_fullRowRankData hRank
    refine ⟨A, B, ?_, hAB⟩
    ext ⟨A', B'⟩
    rw [Set.mem_singleton_iff, Prod.mk.injEq, consistentSet_parametrization hCons A' B', hWW,
      sub_self]
    constructor
    · rintro ⟨Z, hZ⟩
      rw [Matrix.mul_zero, add_zero] at hZ
      have hZ' : Matrix.fromCols A' B' = Matrix.fromCols A B := hZ.trans hAB.symm
      exact ⟨by ext i j; simpa using congr_arg (fun M ↦ M i (Sum.inl j)) hZ',
        by ext i j; simpa using congr_arg (fun M ↦ M i (Sum.inr j)) hZ'⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨0, by rw [Matrix.mul_zero, add_zero]; exact hAB⟩
  · rintro ⟨A, B, hSing, hAB⟩
    have hmem : ∀ Z : Matrix (Fin n) (Fin n ⊕ Fin m) ℝ,
        XPlus * W.pinv + Z * (1 - W * W.pinv) = Matrix.fromCols A B := fun Z ↦ by
      let K := XPlus * W.pinv + Z * (1 - W * W.pinv)
      let A' : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ K i (Sum.inl j)
      let B' : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j ↦ K i (Sum.inr j)
      have hK : Matrix.fromCols A' B' = XPlus * W.pinv + Z * (1 - W * W.pinv) := by
        ext i (j | j) <;> simp [A', B', K]
      have hmem' : (A', B') ∈ consistentSet X U XPlus :=
        (consistentSet_parametrization hCons A' B').mpr ⟨Z, hK⟩
      rw [hSing, Set.mem_singleton_iff, Prod.mk.injEq] at hmem'
      calc XPlus * W.pinv + Z * (1 - W * W.pinv)
          = Matrix.fromCols A' B' := hK.symm
        _ = Matrix.fromCols A B := by rw [hmem'.1, hmem'.2]
    have hZ0 : ∀ Z : Matrix (Fin n) (Fin n ⊕ Fin m) ℝ, Z * (1 - W * W.pinv) = 0 := fun Z ↦ by
      have hZ := hmem Z
      have hAB' : Matrix.fromCols A B = XPlus * W.pinv := hAB
      rw [hAB', add_eq_left] at hZ
      exact hZ
    have hWW : W * W.pinv = 1 := by
      have hsub : 1 - W * W.pinv = 0 := by
        ext k₀ k₁
        let i₀ : Fin n := ⟨0, hn⟩
        let Z : Matrix (Fin n) (Fin n ⊕ Fin m) ℝ :=
          Matrix.of fun i k ↦ if i = i₀ ∧ k = k₀ then 1 else 0
        have hk := congr_arg (fun M ↦ M i₀ k₁) (hZ0 Z)
        simpa [Z, Matrix.mul_apply] using hk
      exact (sub_eq_zero.mp hsub).symm
    rw [isFullRowRankData_iff]
    have hr : (W * W.pinv).rank = (1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ).rank :=
      congrArg Matrix.rank hWW
    rw [Matrix.rank_one, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hr
    exact le_antisymm (by simpa [Fintype.card_sum, Fintype.card_fin] using W.rank_le_card_height)
      (hr ▸ Matrix.rank_mul_le_left W W.pinv)

end DataConsistency

/-! ### 3. Willems' fundamental lemma -/

section WillemsSingleTrajectory

private lemma rank_fromRows_swap_full {K α β ι : Type*} [Field K] [Fintype α] [Fintype β]
    [Fintype ι] {M : Matrix α ι K} {N : Matrix β ι K}
    (hRank : (Matrix.fromRows N M).rank = Fintype.card α + Fintype.card β) :
    (Matrix.fromRows M N).rank = Fintype.card α + Fintype.card β := by
  have hinjNM : Function.Injective (Matrix.fromRows N M).vecMul := by
    rw [← Matrix.rank_eq_card_iff_vecMul_injective, Fintype.card_sum, add_comm]
    exact hRank
  have hinjMN : Function.Injective (Matrix.fromRows M N).vecMul := by
    intro w₁ w₂ hw
    have hswap : (w₁ ∘ Sum.swap) ᵥ* Matrix.fromRows N M =
        (w₂ ∘ Sum.swap) ᵥ* Matrix.fromRows N M := by
      ext c
      have hwc := congr_fun hw c
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Function.comp_apply,
        Sum.swap_inl, Sum.swap_inr, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr] at hwc ⊢
      rw [add_comm, hwc, add_comm]
    have heq := hinjNM hswap
    ext (i | j)
    · exact congr_fun heq (Sum.inr i)
    · exact congr_fun heq (Sum.inl j)
  rw [← Fintype.card_sum]
  exact (Matrix.rank_eq_card_iff_vecMul_injective (Matrix.fromRows M N)).mpr hinjMN

/-- Willems' fundamental lemma: for a controllable pair `(A, B)` and a trajectory `(u, x)`
satisfying `x (k + 1) = A *ᵥ x k + B *ᵥ u k` for all `k < T`, if the recorded input window
`u_0, ..., u_{T-1}` is persistently exciting of order `n + 1`, then the stacked data matrix
`[dataX x T; dataU u T]` has full row rank `n + m`. -/
theorem willems_fullRowRankData {n m T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {u : ℕ → Fin m → ℝ} {x : ℕ → Fin n → ℝ}
    (hCtrl : Matrix.IsControllable A B)
    (hx : ∀ k < T, x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (hPE : Dynamics.IsPersistentlyExciting u T (n + 1)) :
    IsFullRowRankData (dataX x T) (dataU u T) := by
  rw [isFullRowRankData_iff, dataX_def, dataU_def]
  have hPE' : Dynamics.IsPersistentlyExciting u T (Fintype.card (Fin n) + 1) := by
    simpa only [Fintype.card_fin] using hPE
  have hRank := Dynamics.willems_fundamental_lemma_rank hCtrl hx hPE'
  simpa only [Fintype.card_fin] using rank_fromRows_swap_full hRank

end WillemsSingleTrajectory

/-! ### 4. Mosaic-Hankel fundamental lemma for fragmented trajectories -/

section FragmentedTrajectories

/-- Mosaic-Hankel matrix of depth `L` formed by horizontally concatenating the block Hankel
matrices `H_L(u^i)` over fragments `i : K` with window lengths `T i`. -/
def mosaicHankel {K : Type*} {m : ℕ} (u : K → ℕ → Fin m → ℝ) (T : K → ℕ) (L : ℕ) :
    Matrix (Fin L × Fin m) (Σ i : K, Fin (T i + 1 - L)) ℝ :=
  Matrix.of fun r c ↦ Dynamics.hankelMatrixNat (u c.1) 0 L (T c.1 + 1 - L) r c.2

/-- Definitional unfolding of `mosaicHankel`. -/
theorem mosaicHankel_def {K : Type*} {m : ℕ} (u : K → ℕ → Fin m → ℝ) (T : K → ℕ) (L : ℕ) :
    mosaicHankel u T L =
      Matrix.of fun r c ↦ Dynamics.hankelMatrixNat (u c.1) 0 L (T c.1 + 1 - L) r c.2 := by
  rw [mosaicHankel]

/-- Entrywise evaluation of `mosaicHankel`. -/
@[simp]
lemma mosaicHankel_apply {K : Type*} {m : ℕ} (u : K → ℕ → Fin m → ℝ) (T : K → ℕ) (L : ℕ)
    (r : Fin L × Fin m) (c : Σ i : K, Fin (T i + 1 - L)) :
    mosaicHankel u T L r c = u c.1 ((r.1 : ℕ) + (c.2 : ℕ)) r.2 := by
  simp [mosaicHankel, Dynamics.hankelMatrixNat_apply]

/-- Relation between entries of `mosaicHankel` and the individual fragment Hankel matrices. -/
theorem mosaicHankel_apply_eq_hankelMatrixNat {K : Type*} {m : ℕ} (u : K → ℕ → Fin m → ℝ)
    (T : K → ℕ) (L : ℕ) (r : Fin L × Fin m) (i : K) (c : Fin (T i + 1 - L)) :
    mosaicHankel u T L r ⟨i, c⟩ = Dynamics.hankelMatrixNat (u i) 0 L (T i + 1 - L) r c := by
  simp [mosaicHankel_apply, Dynamics.hankelMatrixNat_apply]

/-- Collective persistence of excitation of order `L` for fragmented inputs `{u^i}_{i ∈ K}`
with recorded window lengths `T i`: each fragment satisfies `L ≤ T i + 1` and the mosaic-Hankel
matrix has full row rank `L * m`. -/
def IsCollectivelyPersistentlyExciting {K : Type*} [Fintype K] {m : ℕ}
    (u : K → ℕ → Fin m → ℝ) (T : K → ℕ) (L : ℕ) : Prop :=
  (∀ i, L ≤ T i + 1) ∧ (mosaicHankel u T L).rank = L * m

/-- Definitional unfolding of `IsCollectivelyPersistentlyExciting`. -/
theorem isCollectivelyPersistentlyExciting_def {K : Type*} [Fintype K] {m : ℕ}
    (u : K → ℕ → Fin m → ℝ) (T : K → ℕ) (L : ℕ) :
    IsCollectivelyPersistentlyExciting u T L =
      ((∀ i, L ≤ T i + 1) ∧ (mosaicHankel u T L).rank = L * m) := by
  rw [IsCollectivelyPersistentlyExciting]

/-- Equivalence unfolding of `IsCollectivelyPersistentlyExciting`. -/
@[simp]
lemma isCollectivelyPersistentlyExciting_iff {K : Type*} [Fintype K] {m : ℕ}
    (u : K → ℕ → Fin m → ℝ) (T : K → ℕ) (L : ℕ) :
    IsCollectivelyPersistentlyExciting u T L ↔
      (∀ i, L ≤ T i + 1) ∧ (mosaicHankel u T L).rank = L * m := Iff.rfl

/-- Concatenated input data matrix across fragments `i : K` with column lengths `T i`. -/
def fragDataU {K : Type*} {m : ℕ} (u : K → ℕ → Fin m → ℝ) (T : K → ℕ) :
    Matrix (Fin m) (Σ i : K, Fin (T i)) ℝ :=
  Matrix.of fun r c ↦ u c.1 c.2 r

/-- Definitional unfolding of `fragDataU`. -/
theorem fragDataU_def {K : Type*} {m : ℕ} (u : K → ℕ → Fin m → ℝ) (T : K → ℕ) :
    fragDataU u T = Matrix.of fun r c ↦ u c.1 c.2 r := by
  rw [fragDataU]

/-- Entrywise evaluation of `fragDataU`. -/
@[simp]
lemma fragDataU_apply {K : Type*} {m : ℕ} (u : K → ℕ → Fin m → ℝ) (T : K → ℕ)
    (r : Fin m) (c : Σ i : K, Fin (T i)) :
    fragDataU u T r c = u c.1 c.2 r := by
  rw [fragDataU, Matrix.of_apply]

/-- Concatenated state data matrix across fragments `i : K` with column lengths `T i`. -/
def fragDataX {K : Type*} {n : ℕ} (x : K → ℕ → Fin n → ℝ) (T : K → ℕ) :
    Matrix (Fin n) (Σ i : K, Fin (T i)) ℝ :=
  Matrix.of fun r c ↦ x c.1 c.2 r

/-- Definitional unfolding of `fragDataX`. -/
theorem fragDataX_def {K : Type*} {n : ℕ} (x : K → ℕ → Fin n → ℝ) (T : K → ℕ) :
    fragDataX x T = Matrix.of fun r c ↦ x c.1 c.2 r := by
  rw [fragDataX]

/-- Entrywise evaluation of `fragDataX`. -/
@[simp]
lemma fragDataX_apply {K : Type*} {n : ℕ} (x : K → ℕ → Fin n → ℝ) (T : K → ℕ)
    (r : Fin n) (c : Σ i : K, Fin (T i)) :
    fragDataX x T r c = x c.1 c.2 r := by
  rw [fragDataX, Matrix.of_apply]

/-- Concatenated one-step shifted state data matrix across fragments `i : K` with column lengths
`T i`. -/
def fragDataXPlus {K : Type*} {n : ℕ} (x : K → ℕ → Fin n → ℝ) (T : K → ℕ) :
    Matrix (Fin n) (Σ i : K, Fin (T i)) ℝ :=
  Matrix.of fun r c ↦ x c.1 (1 + (c.2 : ℕ)) r

/-- Definitional unfolding of `fragDataXPlus`. -/
theorem fragDataXPlus_def {K : Type*} {n : ℕ} (x : K → ℕ → Fin n → ℝ) (T : K → ℕ) :
    fragDataXPlus x T = Matrix.of fun r c ↦ x c.1 (1 + (c.2 : ℕ)) r := by
  rw [fragDataXPlus]

/-- Entrywise evaluation of `fragDataXPlus`. -/
@[simp]
lemma fragDataXPlus_apply {K : Type*} {n : ℕ} (x : K → ℕ → Fin n → ℝ) (T : K → ℕ)
    (r : Fin n) (c : Σ i : K, Fin (T i)) :
    fragDataXPlus x T r c = x c.1 (1 + (c.2 : ℕ)) r := by
  rw [fragDataXPlus, Matrix.of_apply]

/-- Fragmented data dynamics identity `X_+ = A X + B U`. -/
theorem fragDataXPlus_eq_mul_add_mul {K : Type*} {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (u : K → ℕ → Fin m → ℝ) (x : K → ℕ → Fin n → ℝ) (T : K → ℕ)
    (hx : ∀ i, ∀ k < T i, x i (k + 1) = A *ᵥ x i k + B *ᵥ u i k) :
    fragDataXPlus x T = A * fragDataX x T + B * fragDataU u T := by
  ext r ⟨i, c⟩
  have hstep := congr_fun (hx i (c : ℕ) c.isLt) r
  simp only [fragDataXPlus_apply, Nat.add_comm 1 (c : ℕ), hstep, Matrix.add_apply,
    Matrix.mul_apply, fragDataX_apply, fragDataU_apply, Pi.add_apply, Matrix.mulVec, dotProduct]

private lemma traj_unroll_of_le {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (u : ℕ → Fin m → ℝ) (x : ℕ → Fin n → ℝ) (T : ℕ)
    (hx : ∀ k < T, x (k + 1) = A *ᵥ x k + B *ᵥ u k) (t c : ℕ) (htc : t + c ≤ T) :
    x (t + c) =
      (A ^ t) *ᵥ x c + ∑ s ∈ Finset.range t, (A ^ (t - 1 - s) * B) *ᵥ u (s + c) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have htc_lt : t + c < T := by omega
    rw [show t + 1 + c = (t + c) + 1 by omega, hx (t + c) htc_lt,
      ih (Nat.le_of_lt htc_lt), Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ',
      Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul,
      add_assoc, show A *ᵥ ∑ s ∈ Finset.range t, (A ^ (t - 1 - s) * B) *ᵥ u (s + c) =
        ∑ s ∈ Finset.range t, A *ᵥ ((A ^ (t - 1 - s) * B) *ᵥ u (s + c)) from
          map_sum A.mulVecLin _ _]
    congr 2
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hst : s < t := Finset.mem_range.mp hs
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ',
      show t - s = t - 1 - s + 1 by omega]

private lemma charpoly_fin_sum_eq_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∑ t : Fin (n + 1), A.charpoly.coeff (t : ℕ) • A ^ (t : ℕ) = 0 := by
  have h := Matrix.aeval_self_charpoly A
  rw [Polynomial.aeval_eq_sum_range, A.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ A.charpoly.coeff k • A ^ k)]
  exact h

private lemma eq_zero_of_vecMul_fragData_eq_zero {K : Type*} [Fintype K] {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {u : K → ℕ → Fin m → ℝ} {x : K → ℕ → Fin n → ℝ} {T : K → ℕ}
    (hCtrl : Matrix.IsControllable A B)
    (hx : ∀ i, ∀ k < T i, x i (k + 1) = A *ᵥ x i k + B *ᵥ u i k)
    (hCPE : IsCollectivelyPersistentlyExciting u T (n + 1))
    {η : Fin n → ℝ} {ζ : Fin m → ℝ}
    (hzero : η ᵥ* fragDataX x T + ζ ᵥ* fragDataU u T = 0) :
    η = 0 ∧ ζ = 0 := by
  have hdot : ∀ i : K, ∀ k < T i, η ⬝ᵥ x i k + ζ ⬝ᵥ u i k = 0 := fun i k hk ↦ by
    have hk0 := congr_fun hzero ⟨i, ⟨k, hk⟩⟩
    simpa only [Pi.add_apply, Pi.zero_apply, Matrix.vecMul, fragDataX_apply, fragDataU_apply,
      dotProduct] using hk0
  let α : Fin (n + 1) → ℝ := fun t ↦ A.charpoly.coeff (t : ℕ)
  let tMax : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
  have hα_sum : ∑ t : Fin (n + 1), α t • A ^ (t : ℕ) = 0 := charpoly_fin_sum_eq_zero A
  have hα_top : α tMax = 1 := by
    have h := A.charpoly_monic.leadingCoeff
    rw [Polynomial.leadingCoeff, A.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
    exact h
  let w : Fin (n + 1) × Fin m → ℝ := fun p ↦
    α p.1 * ζ p.2 +
      ∑ t : Fin (n + 1),
        if (p.1 : ℕ) < (t : ℕ) then α t * (η ᵥ* (A ^ ((t : ℕ) - 1 - (p.1 : ℕ)) * B)) p.2
        else 0
  have hw_mul : w ᵥ* mosaicHankel u T (n + 1) = 0 := by
    ext ⟨i, c⟩
    simp only [Matrix.vecMul, Pi.zero_apply]
    rw [dotProduct, Fintype.sum_prod_type]
    have hsum1 :
        ∑ r : Fin (n + 1), ∑ a : Fin m, w (r, a) * mosaicHankel u T (n + 1) (r, a) ⟨i, c⟩ =
          (∑ r : Fin (n + 1), α r * (ζ ⬝ᵥ u i ((r : ℕ) + (c : ℕ)))) +
            ∑ t : Fin (n + 1), α t *
              ∑ s ∈ Finset.range (t : ℕ),
                (η ᵥ* (A ^ ((t : ℕ) - 1 - s) * B)) ⬝ᵥ u i (s + (c : ℕ)) := by
      simp_rw [mosaicHankel_apply, w, add_mul, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp_rw [mul_assoc, ← Finset.mul_sum, dotProduct]
      · simp_rw [Finset.sum_mul, ite_mul, zero_mul]
        have hswap1 : ∀ r : Fin (n + 1),
            (∑ a : Fin m, ∑ t : Fin (n + 1),
              if (r : ℕ) < (t : ℕ) then
                α t * (η ᵥ* (A ^ ((t : ℕ) - 1 - (r : ℕ)) * B)) a *
                  u i ((r : ℕ) + (c : ℕ)) a
              else 0) =
            ∑ t : Fin (n + 1), ∑ a : Fin m,
              if (r : ℕ) < (t : ℕ) then
                α t * (η ᵥ* (A ^ ((t : ℕ) - 1 - (r : ℕ)) * B)) a *
                  u i ((r : ℕ) + (c : ℕ)) a
              else 0 := fun _ ↦ Finset.sum_comm
        simp_rw [hswap1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hlt_range :
            ∑ r : Fin (n + 1),
              (∑ a : Fin m,
                if (r : ℕ) < (t : ℕ) then
                  α t * (η ᵥ* (A ^ ((t : ℕ) - 1 - (r : ℕ)) * B)) a *
                    u i ((r : ℕ) + (c : ℕ)) a
                else 0) =
            ∑ s ∈ Finset.range (t : ℕ),
              α t * ((η ᵥ* (A ^ ((t : ℕ) - 1 - s) * B)) ⬝ᵥ u i (s + (c : ℕ))) := by
          have hite_pull : ∀ r : Fin (n + 1),
              (∑ a : Fin m,
                if (r : ℕ) < (t : ℕ) then
                  α t * (η ᵥ* (A ^ ((t : ℕ) - 1 - (r : ℕ)) * B)) a *
                    u i ((r : ℕ) + (c : ℕ)) a
                else 0) =
              if (r : ℕ) < (t : ℕ) then
                ∑ a : Fin m,
                  α t * (η ᵥ* (A ^ ((t : ℕ) - 1 - (r : ℕ)) * B)) a *
                    u i ((r : ℕ) + (c : ℕ)) a
              else 0 := fun r ↦ by
            split_ifs <;> simp
          simp_rw [hite_pull]
          rw [Fin.sum_univ_eq_sum_range (fun s ↦
            if s < (t : ℕ) then
              ∑ a : Fin m, α t * (η ᵥ* (A ^ ((t : ℕ) - 1 - s) * B)) a * u i (s + (c : ℕ)) a
            else 0)]
          rw [← Finset.sum_filter]
          have hfilt : (Finset.range (n + 1)).filter (· < (t : ℕ)) = Finset.range (t : ℕ) := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_range]
            omega
          rw [hfilt]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp_rw [mul_assoc, ← Finset.mul_sum, dotProduct]
        rw [hlt_range, ← Finset.mul_sum]
    have hstate_zero :
        ∑ t : Fin (n + 1), α t * (η ⬝ᵥ ((A ^ (t : ℕ)) *ᵥ x i (c : ℕ))) = 0 := by
      have hterm : ∀ t : Fin (n + 1),
          α t * (η ⬝ᵥ ((A ^ (t : ℕ)) *ᵥ x i (c : ℕ))) =
            η ⬝ᵥ ((α t • A ^ (t : ℕ)) *ᵥ x i (c : ℕ)) := fun t ↦ by
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      simp_rw [hterm, ← dotProduct_sum, ← Matrix.sum_mulVec, hα_sum, Matrix.zero_mulVec,
        dotProduct_zero]
    calc (∑ r : Fin (n + 1), ∑ a : Fin m,
            w (r, a) * mosaicHankel u T (n + 1) (r, a) ⟨i, c⟩)
        = ((∑ r : Fin (n + 1), α r * (ζ ⬝ᵥ u i ((r : ℕ) + (c : ℕ)))) +
            ∑ t : Fin (n + 1), α t *
              ∑ s ∈ Finset.range (t : ℕ),
                (η ᵥ* (A ^ ((t : ℕ) - 1 - s) * B)) ⬝ᵥ u i (s + (c : ℕ))) +
            ∑ t : Fin (n + 1), α t * (η ⬝ᵥ ((A ^ (t : ℕ)) *ᵥ x i (c : ℕ))) := by
          rw [hsum1, hstate_zero, add_zero]
      _ = ∑ t : Fin (n + 1),
            α t * (ζ ⬝ᵥ u i ((t : ℕ) + (c : ℕ)) +
              ((∑ s ∈ Finset.range (t : ℕ),
                  (η ᵥ* (A ^ ((t : ℕ) - 1 - s) * B)) ⬝ᵥ u i (s + (c : ℕ))) +
                η ⬝ᵥ ((A ^ (t : ℕ)) *ᵥ x i (c : ℕ)))) := by
          simp_rw [mul_add, Finset.sum_add_distrib, add_assoc]
      _ = 0 := by
          refine Finset.sum_eq_zero fun t _ ↦ ?_
          have htc_lt : (t : ℕ) + (c : ℕ) < T i := by
            have hc := c.isLt
            have ht := t.isLt
            omega
          have hstep_sum :
              ((∑ s ∈ Finset.range (t : ℕ),
                  (η ᵥ* (A ^ ((t : ℕ) - 1 - s) * B)) ⬝ᵥ u i (s + (c : ℕ))) +
                η ⬝ᵥ ((A ^ (t : ℕ)) *ᵥ x i (c : ℕ))) =
              η ⬝ᵥ x i ((t : ℕ) + (c : ℕ)) := by
            rw [traj_unroll_of_le A B (u i) (x i) (T i) (hx i) (t : ℕ) (c : ℕ)
              (Nat.le_of_lt htc_lt), dotProduct_add, dotProduct_sum, add_comm]
            congr 1
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Matrix.dotProduct_mulVec]
          rw [hstep_sum, add_comm, hdot i ((t : ℕ) + (c : ℕ)) htc_lt, mul_zero]
  have hinj_mosaic : Function.Injective (mosaicHankel u T (n + 1)).vecMul := by
    rw [← Matrix.rank_eq_card_iff_vecMul_injective, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    exact hCPE.2
  have hw : w = 0 := hinj_mosaic (by simpa [Matrix.zero_vecMul] using hw_mul)
  have hζ : ζ = 0 := by
    ext a
    have htop := congr_fun hw (tMax, a)
    have hsum0 :
        ∑ t : Fin (n + 1),
          (if (tMax : ℕ) < (t : ℕ) then
            α t * (η ᵥ* (A ^ ((t : ℕ) - 1 - (tMax : ℕ)) * B)) a
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hnot : ¬ ((tMax : ℕ) < (t : ℕ)) := by change ¬ (n < (t : ℕ)); omega
      simp [hnot]
    simp only [w, Pi.zero_apply, hsum0, add_zero, hα_top, one_mul] at htop
    exact htop
  refine ⟨?_, hζ⟩
  have hreach_pow : ∀ k < n, η ᵥ* (A ^ k * B) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkn
      ext a
      let r₀ : Fin (n + 1) := ⟨n - 1 - k, by omega⟩
      have hr₀ := congr_fun hw (r₀, a)
      simp only [w, hζ, Pi.zero_apply, mul_zero, zero_add] at hr₀
      have hsingle :
          (∑ t : Fin (n + 1),
            if (r₀ : ℕ) < (t : ℕ) then
              α t * (η ᵥ* (A ^ ((t : ℕ) - 1 - (r₀ : ℕ)) * B)) a
            else 0) =
          (η ᵥ* (A ^ k * B)) a := by
        rw [Finset.sum_eq_single tMax]
        · have hrlt : (r₀ : ℕ) < (tMax : ℕ) := by change n - 1 - k < n; omega
          have hexp : (tMax : ℕ) - 1 - (r₀ : ℕ) = k := by change n - 1 - (n - 1 - k) = k; omega
          simp [hrlt, hexp, hα_top]
        · intro t _ ht
          split_ifs with hlt
          · have ht_lt : (t : ℕ) < n := by
              have hne : (t : ℕ) ≠ n := fun h ↦ ht (Fin.ext h)
              omega
            have hr₀_val : (r₀ : ℕ) = n - 1 - k := rfl
            have hs_lt : (t : ℕ) - 1 - (r₀ : ℕ) < k := by omega
            rw [ih _ hs_lt (by omega), Pi.zero_apply, mul_zero]
          · rfl
        · intro hmem
          exact (hmem (Finset.mem_univ tMax)).elim
      rw [hsingle] at hr₀
      exact hr₀
  have hdot_reach : ∀ y ∈ Matrix.reachableSubmoduleUpTo A B n, η ⬝ᵥ y = 0 := by
    intro y hy
    rw [Matrix.reachableSubmoduleUpTo_def] at hy
    refine Submodule.iSup_induction (motive := fun y ↦ η ⬝ᵥ y = 0)
      (fun k ↦ ⨆ (_ : k ∈ Finset.range n), LinearMap.range ((A ^ k * B).mulVecLin))
      hy (fun k z hz ↦ ?_) (dotProduct_zero η)
      (fun z₁ z₂ h₁ h₂ ↦ by rw [dotProduct_add, h₁, h₂, add_zero])
    refine Submodule.iSup_induction (motive := fun z ↦ η ⬝ᵥ z = 0)
      (fun (_ : k ∈ Finset.range n) ↦ LinearMap.range ((A ^ k * B).mulVecLin))
      hz (fun hk w' hw' ↦ ?_) (dotProduct_zero η)
      (fun w₁ w₂ h₁ h₂ ↦ by rw [dotProduct_add, h₁, h₂, add_zero])
    rcases hw' with ⟨v, rfl⟩
    change η ⬝ᵥ ((A ^ k * B) *ᵥ v) = 0
    rw [Matrix.dotProduct_mulVec, hreach_pow k (Finset.mem_range.mp hk), zero_dotProduct]
  have htop_reach : Matrix.reachableSubmoduleUpTo A B n = ⊤ := by
    simpa only [Fintype.card_fin] using
      Matrix.isControllable_iff_reachableSubmoduleUpTo_card.mp hCtrl
  ext i
  have hi_mem : Pi.single i (1 : ℝ) ∈ Matrix.reachableSubmoduleUpTo A B n := by
    rw [htop_reach]
    exact Submodule.mem_top
  simpa only [dotProduct_single, mul_one, Pi.zero_apply] using
    hdot_reach (Pi.single i (1 : ℝ)) hi_mem

/-- Mosaic-Hankel fundamental lemma for fragmented trajectories:
for a controllable pair `(A, B)` and fragmented trajectories `(u^i, x^i)` (`i : K`) satisfying
`x^i (k + 1) = A *ᵥ x^i k + B *ᵥ u^i k` for `k < T i`, if the recorded input windows are
collectively persistently exciting of order `n + 1`, then the concatenated data matrices satisfy
`X_+ = A X + B U` and `rank [X; U] = n + m`. -/
theorem willems_fragmented_fullRowRankData {K : Type*} [Fintype K] {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {u : K → ℕ → Fin m → ℝ} {x : K → ℕ → Fin n → ℝ} {T : K → ℕ}
    (hCtrl : Matrix.IsControllable A B)
    (hx : ∀ i, ∀ k < T i, x i (k + 1) = A *ᵥ x i k + B *ᵥ u i k)
    (hCPE : IsCollectivelyPersistentlyExciting u T (n + 1)) :
    fragDataXPlus x T = A * fragDataX x T + B * fragDataU u T ∧
      (Matrix.fromRows (fragDataX x T) (fragDataU u T)).rank = n + m := by
  refine ⟨fragDataXPlus_eq_mul_add_mul A B u x T hx, ?_⟩
  let W := Matrix.fromRows (fragDataX x T) (fragDataU u T)
  have hinj : Function.Injective W.vecMul := by
    intro w₁ w₂ hw
    change w₁ ᵥ* W = w₂ ᵥ* W at hw
    have hdiff : (w₁ - w₂) ᵥ* W = 0 := by
      rw [Matrix.sub_vecMul, hw, sub_self]
    rw [Matrix.vecMul_fromRows] at hdiff
    obtain ⟨h1, h2⟩ := eq_zero_of_vecMul_fragData_eq_zero hCtrl hx hCPE hdiff
    ext (i | j)
    · exact sub_eq_zero.mp (congr_fun h1 i)
    · exact sub_eq_zero.mp (congr_fun h2 j)
  have hr := (Matrix.rank_eq_card_iff_vecMul_injective W).mpr hinj
  simpa only [Fintype.card_sum, Fintype.card_fin] using hr

end FragmentedTrajectories

/-! ### 5. Data-based kernel parameterization -/

section DataKernel

/-- For any linear maps `P` and `Q` with `Q` surjective, `ker P = Q '' ker (P ∘ Q)`. -/
theorem ker_eq_map_ker_comp_of_surjective {R V₁ V₂ V₃ : Type*} [Semiring R]
    [AddCommMonoid V₁] [AddCommMonoid V₂] [AddCommMonoid V₃]
    [Module R V₁] [Module R V₂] [Module R V₃]
    (P : V₂ →ₗ[R] V₃) (Q : V₁ →ₗ[R] V₂) (hQ : Function.Surjective Q) :
    LinearMap.ker P = Submodule.map Q (LinearMap.ker (P.comp Q)) := by
  ext y
  simp only [LinearMap.mem_ker, Submodule.mem_map, LinearMap.comp_apply]
  constructor
  · intro hy
    obtain ⟨x, rfl⟩ := hQ y
    exact ⟨x, hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx

private lemma rank_fromRows_neg_eq {ι : Type*} [Fintype ι] {n m : ℕ}
    {X : Matrix (Fin n) ι ℝ} {U : Matrix (Fin m) ι ℝ}
    (hRank : (Matrix.fromRows X U).rank = n + m) :
    (Matrix.fromRows X (-U)).rank = n + m := by
  have hinj : Function.Injective (Matrix.fromRows X U).vecMul := by
    rw [← Matrix.rank_eq_card_iff_vecMul_injective, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
    exact hRank
  have hinj' : Function.Injective (Matrix.fromRows X (-U)).vecMul := by
    intro w₁ w₂ hw
    change w₁ ᵥ* Matrix.fromRows X (-U) = w₂ ᵥ* Matrix.fromRows X (-U) at hw
    let f : (Fin n ⊕ Fin m → ℝ) → (Fin n ⊕ Fin m → ℝ) :=
      fun w ↦ Sum.elim (w ∘ Sum.inl) (-(w ∘ Sum.inr))
    have hmul : ∀ w : Fin n ⊕ Fin m → ℝ,
        w ᵥ* Matrix.fromRows X (-U) = f w ᵥ* Matrix.fromRows X U := by
      intro w
      ext c
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Matrix.fromRows_apply_inl,
        Matrix.fromRows_apply_inr, Matrix.neg_apply, f, Sum.elim_inl, Sum.elim_inr,
        Function.comp_apply, Pi.neg_apply, mul_neg, neg_mul]
    have hfw : f w₁ = f w₂ := hinj (show f w₁ ᵥ* Matrix.fromRows X U =
        f w₂ ᵥ* Matrix.fromRows X U by rw [← hmul, ← hmul, hw])
    ext (i | j)
    · exact congr_fun hfw (Sum.inl i)
    · exact neg_inj.mp (congr_fun hfw (Sum.inr j))
  have hr := (Matrix.rank_eq_card_iff_vecMul_injective (Matrix.fromRows X (-U))).mpr hinj'
  simpa only [Fintype.card_sum, Fintype.card_fin] using hr

/-- Over `ℂ`, full row rank of the real data matrix `[X; U]` implies surjectivity of
`[X; -U].mulVecLin` for any finite column index type `ι`. -/
theorem surjective_mulVecLin_fromRows_neg_complex_of_rank {ι : Type*} [Fintype ι] {n m : ℕ}
    {X : Matrix (Fin n) ι ℝ} {U : Matrix (Fin m) ι ℝ}
    (hRank : (Matrix.fromRows X U).rank = n + m) :
    Function.Surjective
      (Matrix.fromRows (X.map Complex.ofReal) (-(U.map Complex.ofReal))).mulVecLin := by
  have hmap : (Matrix.fromRows X (-U)).map Complex.ofRealHom =
      Matrix.fromRows (X.map Complex.ofReal) (-(U.map Complex.ofReal)) := by
    ext (i | j) c <;> simp
  have hrankC :
      (Matrix.fromRows (X.map Complex.ofReal) (-(U.map Complex.ofReal))).rank =
        Fintype.card (Fin n ⊕ Fin m) := by
    rw [← hmap, Matrix.rank_map, rank_fromRows_neg_eq hRank, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
  exact surjective_mulVec_of_rank_eq_card hrankC

/-- Over `ℂ`, full row rank of the single-trajectory data matrix `[X; U]` implies surjectivity of
`[X; -U].mulVecLin`. -/
theorem surjective_mulVecLin_fromRows_neg_complex {n m T : ℕ}
    {X : Matrix (Fin n) (Fin T) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    (hRank : IsFullRowRankData X U) :
    Function.Surjective
      (Matrix.fromRows (X.map Complex.ofReal) (-(U.map Complex.ofReal))).mulVecLin :=
  surjective_mulVecLin_fromRows_neg_complex_of_rank ((isFullRowRankData_iff X U).mp hRank)

/-- Data pencil factorization `[λ I - A  B] * [X; -U] = λ X - X_+` over `ℂ`, valid for any column
index type `ι` whenever `X_+ = A X + B U`. -/
theorem pencilMatrix_mul_fromRows_neg {ι : Type*} {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X : Matrix (Fin n) ι ℝ} {U : Matrix (Fin m) ι ℝ} {XPlus : Matrix (Fin n) ι ℝ}
    (hDyn : XPlus = A * X + B * U) (lam : ℂ) :
    pencilMatrix A B lam *
        Matrix.fromRows (X.map Complex.ofReal) (-(U.map Complex.ofReal)) =
      lam • X.map Complex.ofReal - XPlus.map Complex.ofReal := by
  rw [pencilMatrix_def, Matrix.fromCols_mul_fromRows, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_neg]
  have hAX : A.map Complex.ofReal * X.map Complex.ofReal = (A * X).map Complex.ofReal := by
    ext i j
    simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  have hBU : B.map Complex.ofReal * U.map Complex.ofReal = (B * U).map Complex.ofReal := by
    ext i j
    simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  have hXPlus :
      XPlus.map Complex.ofReal = (A * X).map Complex.ofReal + (B * U).map Complex.ofReal := by
    ext i j
    simp [hDyn]
  rw [hAX, hBU, hXPlus]
  abel

/-- Data-based kernel identity for arbitrarily indexed full-row-rank data matrices:
if `X_+ = A X + B U` and `rank [X; U] = n + m`, then for every `lam : ℂ`,
`ker [lam I - A  B] = [X; -U] ker(lam X - X_+)`. -/
theorem data_kernel_eq_indexed {ι : Type*} [Fintype ι] {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X : Matrix (Fin n) ι ℝ} {U : Matrix (Fin m) ι ℝ} {XPlus : Matrix (Fin n) ι ℝ}
    (hDyn : XPlus = A * X + B * U) (hRank : (Matrix.fromRows X U).rank = n + m)
    (lam : ℂ) :
    LinearMap.ker (pencilMatrix A B lam).mulVecLin =
      Submodule.map
        (Matrix.fromRows (X.map Complex.ofReal) (-(U.map Complex.ofReal))).mulVecLin
        (LinearMap.ker (lam • X.map Complex.ofReal - XPlus.map Complex.ofReal).mulVecLin) := by
  have hsurj := surjective_mulVecLin_fromRows_neg_complex_of_rank hRank
  have hcomp :
      (pencilMatrix A B lam).mulVecLin.comp
          (Matrix.fromRows (X.map Complex.ofReal) (-(U.map Complex.ofReal))).mulVecLin =
        (lam • X.map Complex.ofReal - XPlus.map Complex.ofReal).mulVecLin := by
    rw [← Matrix.mulVecLin_mul, pencilMatrix_mul_fromRows_neg hDyn lam]
  rw [ker_eq_map_ker_comp_of_surjective _ _ hsurj, hcomp]

/-- Data-based kernel identity for single-trajectory full-row-rank data matrices:
if `X_+ = A X + B U` and `rank [X; U] = n + m`, then for every `lam : ℂ`,
`ker [lam I - A  B] = [X; -U] ker(lam X - X_+)`. -/
theorem data_kernel_eq {n m T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X : Matrix (Fin n) (Fin T) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    {XPlus : Matrix (Fin n) (Fin T) ℝ}
    (hDyn : XPlus = A * X + B * U) (hRank : IsFullRowRankData X U) (lam : ℂ) :
    LinearMap.ker (pencilMatrix A B lam).mulVecLin =
      Submodule.map
        (Matrix.fromRows (X.map Complex.ofReal) (-(U.map Complex.ofReal))).mulVecLin
        (LinearMap.ker (lam • X.map Complex.ofReal - XPlus.map Complex.ofReal).mulVecLin) :=
  data_kernel_eq_indexed hDyn ((isFullRowRankData_iff X U).mp hRank) lam

private def projInlLin (n m : ℕ) : (Fin n ⊕ Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun v i := v (Sum.inl i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma projInlLin_comp_fromRows {ι : Type*} [Fintype ι] {n m : ℕ}
    (N : Matrix (Fin n) ι ℂ) (M : Matrix (Fin m) ι ℂ) :
    (projInlLin n m).comp (Matrix.fromRows N M).mulVecLin = N.mulVecLin := by
  ext v i
  simp [projInlLin, Matrix.mulVec, dotProduct]

/-- Projection of the data-based kernel parameterization onto the state block for arbitrarily
indexed full-row-rank data: if `IsKernelParam A B lam N M`, then
`im N = X ker(lam X - X_+)`. -/
theorem range_kernelParam_top_eq_data_image_indexed {ι p : Type*} [Fintype ι] [Fintype p]
    {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X : Matrix (Fin n) ι ℝ} {U : Matrix (Fin m) ι ℝ} {XPlus : Matrix (Fin n) ι ℝ}
    {N : Matrix (Fin n) p ℂ} {M : Matrix (Fin m) p ℂ} {lam : ℂ}
    (hDyn : XPlus = A * X + B * U) (hRank : (Matrix.fromRows X U).rank = n + m)
    (hKP : IsKernelParam A B lam N M) :
    LinearMap.range N.mulVecLin =
      Submodule.map (X.map Complex.ofReal).mulVecLin
        (LinearMap.ker (lam • X.map Complex.ofReal - XPlus.map Complex.ofReal).mulVecLin) := by
  have heq : LinearMap.range (Matrix.fromRows N M).mulVecLin =
      Submodule.map
        (Matrix.fromRows (X.map Complex.ofReal) (-(U.map Complex.ofReal))).mulVecLin
        (LinearMap.ker (lam • X.map Complex.ofReal - XPlus.map Complex.ofReal).mulVecLin) :=
    (isKernelParam_iff A B lam N M).mp hKP ▸ data_kernel_eq_indexed hDyn hRank lam
  have hproj := congrArg (Submodule.map (projInlLin n m)) heq
  rw [← LinearMap.range_comp, projInlLin_comp_fromRows, ← Submodule.map_comp,
    projInlLin_comp_fromRows] at hproj
  exact hproj

/-- Projection of the data-based kernel parameterization onto the state block for
single-trajectory full-row-rank data: if `IsKernelParam A B lam N M`, then
`im N = X ker(lam X - X_+)`. -/
theorem range_kernelParam_top_eq_data_image {p : Type*} [Fintype p]
    {n m T : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X : Matrix (Fin n) (Fin T) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    {XPlus : Matrix (Fin n) (Fin T) ℝ}
    {N : Matrix (Fin n) p ℂ} {M : Matrix (Fin m) p ℂ} {lam : ℂ}
    (hDyn : XPlus = A * X + B * U) (hRank : IsFullRowRankData X U)
    (hKP : IsKernelParam A B lam N M) :
    LinearMap.range N.mulVecLin =
      Submodule.map (X.map Complex.ofReal).mulVecLin
        (LinearMap.ker (lam • X.map Complex.ofReal - XPlus.map Complex.ofReal).mulVecLin) :=
  range_kernelParam_top_eq_data_image_indexed hDyn ((isFullRowRankData_iff X U).mp hRank) hKP

end DataKernel

/-! ### 6. Left annihilators and reduced data pencil -/

section LeftAnnihilators

/-- Any full-row-rank left annihilator `L = [L₀, L₁] ∈ ℝ^{r × 2n}` of `[X; X_+]` has row count
`r = 2 * n - rank [X; X_+]` (Section 3.3). -/
theorem isLeftAnnihilator_rank_eq {r n T : ℕ}
    {X XPlus : Matrix (Fin n) (Fin T) ℝ}
    {L₀ L₁ : Matrix (Fin r) (Fin n) ℝ}
    (hL : IsLeftAnnihilator X XPlus L₀ L₁) :
    r = 2 * n - (Matrix.fromRows X XPlus).rank := by
  rw [isLeftAnnihilator_def] at hL
  rcases hL with ⟨hLrank, _, hker⟩
  have hrn : (Matrix.fromCols L₀ L₁).rank +
      Module.finrank ℝ (LinearMap.ker (Matrix.fromCols L₀ L₁).mulVecLin) =
      Module.finrank ℝ (Fin n ⊕ Fin n → ℝ) := by
    simpa [Matrix.rank] using
      LinearMap.finrank_range_add_finrank_ker (Matrix.fromCols L₀ L₁).mulVecLin
  have hfin_ker :
      Module.finrank ℝ (LinearMap.ker (Matrix.fromCols L₀ L₁).mulVecLin) =
        (Matrix.fromRows X XPlus).rank := by
    rw [hker, Matrix.rank]
  have hdom : Module.finrank ℝ (Fin n ⊕ Fin n → ℝ) = 2 * n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin]
    omega
  rw [hLrank, hfin_ker, hdom] at hrn
  omega

/-- Existence of a full-row-rank left annihilator `L = [L₀, L₁] ∈ ℝ^{r × 2n}` with
`r = 2 * n - rank [X; X_+]` satisfying `L [X; X_+] = 0` and `ker L = im [X; X_+]`
(`eq:left_annihilator`). -/
theorem exists_isLeftAnnihilator {n T : ℕ} (X XPlus : Matrix (Fin n) (Fin T) ℝ) :
    ∃ (r : ℕ) (L₀ L₁ : Matrix (Fin r) (Fin n) ℝ),
      r = 2 * n - (Matrix.fromRows X XPlus).rank ∧ IsLeftAnnihilator X XPlus L₀ L₁ := by
  let M := Matrix.fromRows X XPlus
  let K : Submodule ℝ (Fin n ⊕ Fin n → ℝ) := LinearMap.ker Mᵀ.mulVecLin
  let r := Module.finrank ℝ K
  let b := Module.finBasis ℝ K
  let L : Matrix (Fin r) (Fin n ⊕ Fin n) ℝ := Matrix.of fun i j ↦ (b i : Fin n ⊕ Fin n → ℝ) j
  let L₀ : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun i j ↦ L i (Sum.inl j)
  let L₁ : Matrix (Fin r) (Fin n) ℝ := Matrix.of fun i j ↦ L i (Sum.inr j)
  have hL_cols : Matrix.fromCols L₀ L₁ = L := by
    ext i (j | j) <;> simp [L₀, L₁]
  have hL_rank : L.rank = r := by
    have hlin : LinearIndependent ℝ (fun i : Fin r ↦ (b i : Fin n ⊕ Fin n → ℝ)) :=
      b.linearIndependent.map' K.subtype (Submodule.ker_subtype K)
    have hinj : Function.Injective L.vecMul := by
      intro w₁ w₂ hw
      change w₁ ᵥ* L = w₂ ᵥ* L at hw
      have hsub : (w₁ - w₂) ᵥ* L = 0 := by
        rw [Matrix.sub_vecMul, hw, sub_self]
      have hsum : ∑ i : Fin r, (w₁ - w₂) i • (b i : Fin n ⊕ Fin n → ℝ) = 0 := by
        ext j
        have hj := congr_fun hsub j
        simpa [Matrix.vecMul, dotProduct, L, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          using hj
      have hc := Fintype.linearIndependent_iff.mp hlin (w₁ - w₂) hsum
      ext i
      exact sub_eq_zero.mp (hc i)
    simpa [Fintype.card_fin] using (Matrix.rank_eq_card_iff_vecMul_injective L).mpr hinj
  have hLM : L * M = 0 := by
    ext i t
    have hbi : Mᵀ *ᵥ (b i : Fin n ⊕ Fin n → ℝ) = 0 := LinearMap.mem_ker.mp (b i).2
    have ht := congr_fun hbi t
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, L,
      Matrix.of_apply, Matrix.zero_apply, Pi.zero_apply] at ht ⊢
    simpa only [mul_comm] using ht
  have hr_eq : r = 2 * n - M.rank := by
    have hrnM : Mᵀ.rank + r = Module.finrank ℝ (Fin n ⊕ Fin n → ℝ) := by
      simpa [Matrix.rank, r, K] using LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
    have hdom : Module.finrank ℝ (Fin n ⊕ Fin n → ℝ) = 2 * n := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin]
      omega
    rw [Matrix.rank_transpose, hdom] at hrnM
    omega
  have hker_eq : LinearMap.ker L.mulVecLin = LinearMap.range M.mulVecLin := by
    have hle : LinearMap.range M.mulVecLin ≤ LinearMap.ker L.mulVecLin := by
      rintro _ ⟨g, rfl⟩
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
        hLM, Matrix.zero_mulVec]
    have hrnL : L.rank + Module.finrank ℝ (LinearMap.ker L.mulVecLin) =
        Module.finrank ℝ (Fin n ⊕ Fin n → ℝ) := by
      simpa [Matrix.rank] using LinearMap.finrank_range_add_finrank_ker L.mulVecLin
    have hdom : Module.finrank ℝ (Fin n ⊕ Fin n → ℝ) = 2 * n := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin]
      omega
    have hle_M : M.rank ≤ 2 * n := by
      have hcard := M.rank_le_card_height
      rw [Fintype.card_sum, Fintype.card_fin] at hcard
      omega
    have hL_rank' : L.rank = 2 * n - M.rank := hL_rank.trans hr_eq
    have hrnL' : (2 * n - M.rank) + Module.finrank ℝ (LinearMap.ker L.mulVecLin) = 2 * n := by
      rw [← hL_rank', ← hdom]
      exact hrnL
    have hfin : Module.finrank ℝ (LinearMap.range M.mulVecLin) =
        Module.finrank ℝ (LinearMap.ker L.mulVecLin) := by
      rw [← Matrix.rank]
      omega
    exact (Submodule.eq_of_le_of_finrank_eq hle hfin).symm
  refine ⟨r, L₀, L₁, hr_eq, ?_⟩
  rw [isLeftAnnihilator_def, hL_cols]
  exact ⟨hL_rank, hLM, hker_eq⟩

/-- Complexification of the left-annihilator property: if `IsLeftAnnihilator X XPlus L₀ L₁`,
then over `ℂ`, `ker [L₀, L₁] = im [X; X_+]`. -/
theorem isLeftAnnihilator_complex_ker_eq_range {r n T : ℕ}
    {X XPlus : Matrix (Fin n) (Fin T) ℝ}
    {L₀ L₁ : Matrix (Fin r) (Fin n) ℝ}
    (hL : IsLeftAnnihilator X XPlus L₀ L₁) :
    LinearMap.ker ((Matrix.fromCols L₀ L₁).map Complex.ofReal).mulVecLin =
      LinearMap.range ((Matrix.fromRows X XPlus).map Complex.ofReal).mulVecLin := by
  rw [isLeftAnnihilator_def] at hL
  rcases hL with ⟨_, hLM, hker⟩
  ext y
  simp only [LinearMap.mem_ker, LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · intro hy
    let yRe : Fin n ⊕ Fin n → ℝ := fun k ↦ (y k).re
    let yIm : Fin n ⊕ Fin n → ℝ := fun k ↦ (y k).im
    have hRe : yRe ∈ LinearMap.ker (Matrix.fromCols L₀ L₁).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext i
      have hi := congr_arg Complex.re (congr_fun hy i)
      simpa [Matrix.mulVec, dotProduct, yRe] using hi
    have hIm : yIm ∈ LinearMap.ker (Matrix.fromCols L₀ L₁).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      ext i
      have hi := congr_arg Complex.im (congr_fun hy i)
      simpa [Matrix.mulVec, dotProduct, yIm] using hi
    rw [hker] at hRe hIm
    rcases hRe with ⟨gRe, hgRe⟩
    rcases hIm with ⟨gIm, hgIm⟩
    refine ⟨fun t ↦ (gRe t : ℂ) + (gIm t : ℂ) * Complex.I, ?_⟩
    ext k
    have hkRe := congr_fun hgRe k
    have hkIm := congr_fun hgIm k
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    apply Complex.ext
    · simpa [yRe, Complex.add_re, Complex.mul_re, Matrix.mulVec, dotProduct] using hkRe
    · simpa [yIm, Complex.add_im, Complex.mul_im, Matrix.mulVec, dotProduct] using hkIm
  · rintro ⟨g, rfl⟩
    rw [Matrix.mulVec_mulVec]
    have hLM_C : (Matrix.fromCols L₀ L₁).map Complex.ofReal *
        (Matrix.fromRows X XPlus).map Complex.ofReal = 0 := by
      ext i t
      have hit := congr_arg Complex.ofReal (congr_fun (congr_fun hLM i) t)
      simpa [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul] using hit
    rw [hLM_C, Matrix.zero_mulVec]

/-- Modewise eigenspace equivalence via a left annihilator (`eq:left_annihilator`):
if `IsLeftAnnihilator X XPlus L₀ L₁`, then
`v ∈ dataEigenspaceMode X XPlus λ ↔ (L₀ + λ L₁) *ᵥ v = 0`. -/
theorem mem_dataEigenspaceMode_iff_leftAnnihilator {r n T : ℕ}
    {X XPlus : Matrix (Fin n) (Fin T) ℝ}
    {L₀ L₁ : Matrix (Fin r) (Fin n) ℝ}
    (hL : IsLeftAnnihilator X XPlus L₀ L₁) (lam : ℂ) (v : Fin n → ℂ) :
    v ∈ dataEigenspaceMode X XPlus lam ↔
      (L₀.map Complex.ofReal + lam • L₁.map Complex.ofReal) *ᵥ v = 0 := by
  have hkerC := isLeftAnnihilator_complex_ker_eq_range hL
  have hy_ker :
      Sum.elim v (lam • v) ∈
        LinearMap.ker ((Matrix.fromCols L₀ L₁).map Complex.ofReal).mulVecLin ↔
      (L₀.map Complex.ofReal + lam • L₁.map Complex.ofReal) *ᵥ v = 0 := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hmul :
        (Matrix.fromCols L₀ L₁).map Complex.ofReal *ᵥ Sum.elim v (lam • v) =
          (L₀.map Complex.ofReal + lam • L₁.map Complex.ofReal) *ᵥ v := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply,
        Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Sum.elim_inl, Sum.elim_inr,
        Pi.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply, add_mul]
      rw [Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hmul]
  have hmapM : (Matrix.fromRows X XPlus).map Complex.ofReal =
      Matrix.fromRows (X.map Complex.ofReal) (XPlus.map Complex.ofReal) := by
    ext (i | i) t <;> simp
  have hy_range :
      Sum.elim v (lam • v) ∈
        LinearMap.range ((Matrix.fromRows X XPlus).map Complex.ofReal).mulVecLin ↔
      v ∈ dataEigenspaceMode X XPlus lam := by
    rw [hmapM, mem_range_fromRows_iff, mem_dataEigenspaceMode_iff]
    refine exists_congr fun g ↦ ?_
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
    constructor
    · rintro ⟨hgX, hgXP⟩
      exact ⟨by rw [hgXP, hgX, sub_self], hgX⟩
    · rintro ⟨hker, hgX⟩
      exact ⟨hgX, by rw [← sub_eq_zero, ← hgX]; exact hker⟩
  rw [← hy_range, ← hkerC, hy_ker]

/-- **Lemma `lem:reduced_eigenspace` (membership form)**: if `L_q = [L_{q,0}, L_{q,1}]` is a
left annihilator of `[X_q; X_+^q]` for each mode `q ∈ Q`, then
`v ∈ E^D(λ) ↔ Φ(λ) *ᵥ v = 0`. -/
theorem mem_dataEigenspace_iff_reducedDataPencil {Q : Type*} {n : ℕ} {T r : Q → ℕ}
    {X XPlus : (q : Q) → Matrix (Fin n) (Fin (T q)) ℝ}
    {L₀ L₁ : ∀ q, Matrix (Fin (r q)) (Fin n) ℝ}
    (hL : ∀ q, IsLeftAnnihilator (X q) (XPlus q) (L₀ q) (L₁ q))
    (lam : Q → ℂ) (v : Fin n → ℂ) :
    v ∈ dataEigenspace X XPlus lam ↔ reducedDataPencil L₀ L₁ lam *ᵥ v = 0 := by
  rw [mem_dataEigenspace_iff, reducedDataPencil_mulVec_eq_zero_iff]
  exact forall_congr' fun q ↦ mem_dataEigenspaceMode_iff_leftAnnihilator (hL q) (lam q) v

/-- **Lemma `lem:reduced_eigenspace`**: if `L_q = [L_{q,0}, L_{q,1}]` is a left annihilator of
`[X_q; X_+^q]` for each mode `q ∈ Q`, then `E^D(λ) = ker Φ(λ)`. -/
theorem dataEigenspace_eq_ker_reducedDataPencil {Q : Type*} {n : ℕ} {T r : Q → ℕ}
    {X XPlus : (q : Q) → Matrix (Fin n) (Fin (T q)) ℝ}
    {L₀ L₁ : ∀ q, Matrix (Fin (r q)) (Fin n) ℝ}
    (hL : ∀ q, IsLeftAnnihilator (X q) (XPlus q) (L₀ q) (L₁ q))
    (lam : Q → ℂ) :
    dataEigenspace X XPlus lam = LinearMap.ker (reducedDataPencil L₀ L₁ lam).mulVecLin := by
  ext v
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact mem_dataEigenspace_iff_reducedDataPencil hL lam v

end LeftAnnihilators

end Papers.arxiv_2607_19578
