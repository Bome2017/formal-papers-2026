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
public import Papers.arxiv_2607_19578.Lyapunov
public import Papers.arxiv_2607_19578.MooreRectification
public import Papers.arxiv_2607_19578.WillemsData
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Data Informativity for Feedback Rectification and Reduced Data Pencils

Formalization of Section 3.1 of Schmitz, Gernandt, Honecker, and Worthmann,
*Data informativity for feedback rectification of switched linear systems* (`arXiv:2607.19578v2`),
together with single-mode data-driven eigenstructure assignment and stability synthesis helpers,
all proved under standard Lean axioms.

## Main declarations

- `exists_tupleConjugate_eigenbasis_of_real`, `mem_data_image_ker_iff`,
  `moore_dd_explicit_feedback`, `moore_dd_sufficient`, `moore_dd_necessary_mem_image`,
  `moore_dd_exists_eigenbasis_iff`: single-mode data-driven Moore eigenstructure assignment.
- `informativity_explicit_feedback`, `informativity_rectification_iff`: Theorem
  `thm:informativity_rectification` (`eq:informativity_G`, `eq:F_data`).
- `fixed_poles_informativity_iff`, `fixed_poles_informativity_explicit_feedback`,
  `counterexample_moore_dd_explicit_formula_nonreal`,
  `counterexample_fixed_poles_explicit_formula_nonreal`: Corollary `cor:fixed_poles_informativity`
  and non-real counterexamples for unguarded column lifts (`eq:column_lifts`).
- `informativity_explicit_feedback_and_schur_stability`,
  `informativity_feedback_and_schur_stability`, `rank_X_eq_of_isInformativeForRectification`,
  `informative_without_fullRowRankData_witness`: Schur-stability certification, necessary rank
  condition `rank X_q = n`, and non-full-row-rank informativity witness.
- `existsUnique_consistentSet_of_fullRowRankData`, `fullRowRankData_iff_existsUnique_consistentSet`,
  `counterexample_fullRank_iff_n_zero`, `dataEigenspaceMode_eq_range_kernelParam`,
  `isInformativeForRectification_iff_isFeedbackRectifiable`,
  `isFeedbackRectifiable_iff_exists_common_kerParam`: Corollary `cor:full_rank_rectification`.
- `dataEigenspaceMode_eq_ker_leftAnnihilator`, `dataEigenspace_eq_ker_reducedDataPencil`,
  `fixed_poles_informativity_iff_reducedDataPencil`: Lemma `lem:reduced_eigenspace`.
-/

public section

namespace Papers.arxiv_2607_19578

open Matrix

/-! ### Private linear-algebra helpers and simultaneous real-matrix eigenbasis conjugation -/

section PrivateHelpers

variable {n m : ℕ}

private lemma map_ofReal_mul {a b c : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    (N : Matrix (Fin b) (Fin c) ℝ) :
    (M * N).map Complex.ofReal = M.map Complex.ofReal * N.map Complex.ofReal := by
  ext r k; simp [Matrix.mul_apply]
private lemma map_ofReal_add {a b : ℕ} (M N : Matrix (Fin a) (Fin b) ℝ) :
    (M + N).map Complex.ofReal = M.map Complex.ofReal + N.map Complex.ofReal := by ext r k; simp
private lemma map_ofReal_one :
    ((1 : Matrix (Fin n) (Fin n) ℝ)).map Complex.ofReal = (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext r c; by_cases h : r = c <;> simp [Matrix.one_apply, h]
private lemma smul_one_mulVec {R : Type*} [CommRing R] (a : R) (x : Fin n → R) :
    (a • (1 : Matrix (Fin n) (Fin n) R)) *ᵥ x = a • x := by
  ext i; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
private lemma map_star_mulVec_ofReal {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (x : Fin b → ℂ) :
    star (M.map Complex.ofReal *ᵥ x) = M.map Complex.ofReal *ᵥ star x := by
  ext r; simp [Matrix.mulVec, dotProduct]
private lemma ofReal_re_eq_half_add_star (z : ℂ) : (z.re : ℂ) = (1 / 2 : ℂ) * (z + star z) :=
  Complex.ext (by simp; ring) (by simp)
private lemma mulVec_ofReal_comp {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (x : Fin b → ℝ) :
    M.map Complex.ofReal *ᵥ (fun j ↦ (x j : ℂ)) = fun i ↦ ((M *ᵥ x) i : ℂ) := by
  ext i; simp [Matrix.mulVec, dotProduct]
private lemma mulVec_ofReal_re {α β : Type*} [Fintype β] (M : Matrix α β ℝ) (x : β → ℂ) :
    (fun i ↦ ((M.map Complex.ofReal *ᵥ x) i).re) = M *ᵥ (fun j ↦ (x j).re) := by
  ext i; simp [Matrix.mulVec, dotProduct]
private lemma mulVec_ofReal_im {α β : Type*} [Fintype β] (M : Matrix α β ℝ) (x : β → ℂ) :
    (fun i ↦ ((M.map Complex.ofReal *ᵥ x) i).im) = M *ᵥ (fun j ↦ (x j).im) := by
  ext i; simp [Matrix.mulVec, dotProduct]
private lemma mulVec_ofReal_injective {a b : ℕ} {M : Matrix (Fin a) (Fin b) ℝ}
    (hM : Function.Injective M.mulVec) : Function.Injective (M.map Complex.ofReal).mulVec := by
  intro x y hxy
  have hre : M *ᵥ (fun j ↦ (x j).re) = M *ᵥ (fun j ↦ (y j).re) := by
    rw [← mulVec_ofReal_re, ← mulVec_ofReal_re, hxy]
  have him : M *ᵥ (fun j ↦ (x j).im) = M *ᵥ (fun j ↦ (y j).im) := by
    rw [← mulVec_ofReal_im, ← mulVec_ofReal_im, hxy]
  funext j; exact Complex.ext (congr_fun (hM hre) j) (congr_fun (hM him) j)
private lemma fromRows_mulVec_eq {α β ι : Type*} [Fintype ι] {R : Type*} [Semiring R]
    (N : Matrix α ι R) (M : Matrix β ι R) (w : ι → R) :
    Matrix.fromRows N M *ᵥ w = Sum.elim (N *ᵥ w) (M *ᵥ w) := by
  ext (r | r) <;> simp [Matrix.mulVec, dotProduct]
private lemma fromCols_mulVec_sumElim {α β γ : Type*} [Fintype β] [Fintype γ] {R : Type*}
    [Semiring R] (L₀ : Matrix α β R) (L₁ : Matrix α γ R) (x : β → R) (y : γ → R) :
    Matrix.fromCols L₀ L₁ *ᵥ Sum.elim x y = L₀ *ᵥ x + L₁ *ᵥ y := by
  ext r; simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
private lemma star_vec_linearIndependent {ι : Type*} (u : ι → Fin n → ℂ)
    (hu : LinearIndependent ℂ u) : LinearIndependent ℂ (fun i ↦ star (u i)) := by
  rw [linearIndependent_iff'] at hu ⊢
  intro s c hc i hi
  have h0 : ∑ j ∈ s, star (c j) • u j = 0 := by
    simpa [star_sum, star_smul] using show star (∑ j ∈ s, c j • star (u j)) = 0 by
      rw [hc, star_zero]
  simpa using congr_arg star (hu s (fun j ↦ star (c j)) h0 i hi)
private lemma star_data_pencil_eq_zero {T : ℕ} (X XPlus : Matrix (Fin n) (Fin T) ℝ)
    (lam : ℂ) (g : Fin T → ℂ)
    (h : (lam • X.map Complex.ofReal - XPlus.map Complex.ofReal) *ᵥ g = 0) :
    (star lam • X.map Complex.ofReal - XPlus.map Complex.ofReal) *ᵥ star g = 0 := by
  have hs : star ((lam • X.map Complex.ofReal - XPlus.map Complex.ofReal) *ᵥ g) = 0 := by
    rw [h, star_zero]
  simpa [Matrix.sub_mulVec, Matrix.smul_mulVec, star_sub, star_smul,
    map_star_mulVec_ofReal] using hs
private lemma vecCols_mulVec_eq {a b c : ℕ} (M : Matrix (Fin a) (Fin b) ℂ)
    (g : Fin c → Fin b → ℂ) : vecCols (fun i ↦ M *ᵥ g i) = M * vecCols g := by
  ext r j; simp [vecCols_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
private lemma vecCols_col_eq {d : ℕ} (M : Matrix (Fin d) (Fin n) ℂ) :
    vecCols (fun i ↦ M.col i) = M := by ext r c; simp [vecCols_apply, Matrix.col_apply]

private lemma exists_mul_eq_of_vecMul_eq_zero_imp {α : Type*} [Fintype α] {T : ℕ}
    (D : Matrix α (Fin T) ℝ) (W : Matrix α (Fin n) ℝ)
    (himp : ∀ y : α → ℝ, y ᵥ* D = 0 → y ᵥ* W = 0) :
    ∃ H : Matrix (Fin T) (Fin n) ℝ, D * H = W := by
  classical
  have hcol : ∀ j : Fin n, ∃ h : Fin T → ℝ, D *ᵥ h = W.col j := fun j ↦ by
    have hcompl : IsCompl (LinearMap.ker Dᵀ.mulVecLin) (LinearMap.range D.mulVecLin) := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isCompl_ker_mulVecLin_range_mulVecLin_conjTranspose Dᵀ
    rcases Submodule.mem_sup.mp (show W.col j ∈ _ by rw [hcompl.sup_eq_top]; trivial) with
      ⟨u, hu, v, hv, huv⟩
    have hu_vec : u ᵥ* D = 0 := by
      rwa [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_transpose] at hu
    rcases LinearMap.mem_range.mp hv with ⟨x, hx⟩
    have hux : dotProduct u v = 0 := by
      rw [← hx, Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec, hu_vec, zero_dotProduct]
    have huw : dotProduct u (W.col j) = 0 := by
      simpa [Matrix.vecMul, dotProduct, Matrix.col_apply] using congr_fun (himp u hu_vec) j
    have huu : dotProduct u u = 0 := by
      have h1 : dotProduct u (u + v) = 0 := by rw [huv]; exact huw
      rwa [dotProduct_add, hux, add_zero] at h1
    have hu0 : u = 0 := funext fun a ↦ sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (u i)).mp
        (by simpa [dotProduct, sq] using huu) a (Finset.mem_univ a)
    exact ⟨x, by rw [← huv, hu0, zero_add]; exact hx⟩
  choose h hh using hcol
  exact ⟨Matrix.of fun t j ↦ h j t, by
    ext a j; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply] using
      congr_fun (hh j) a⟩

private lemma consistent_perturb_of_vecMul_eq_zero {T : ℕ}
    {X : Matrix (Fin n) (Fin T) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    {XPlus : Matrix (Fin n) (Fin T) ℝ} {A₀ : Matrix (Fin n) (Fin n) ℝ}
    {B₀ : Matrix (Fin n) (Fin m) ℝ}
    (hAB₀ : (A₀, B₀) ∈ consistentSet X U XPlus) (r₀ : Fin n) {y : Fin n ⊕ Fin m → ℝ}
    (hy : y ᵥ* Matrix.fromRows X U = 0) :
    let ΔA : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r c ↦ if r = r₀ then y (Sum.inl c) else 0
    let ΔB : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun r c ↦ if r = r₀ then y (Sum.inr c) else 0
    (A₀ + ΔA, B₀ + ΔB) ∈ consistentSet X U XPlus := by
  intro ΔA ΔB
  have hΔ : ΔA * X + ΔB * U = 0 := by
    ext r t; by_cases hr : r = r₀
    · subst hr; simpa [ΔA, ΔB, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fintype.sum_sum_type,
        Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr] using congr_fun hy t
    · simp [ΔA, ΔB, hr, Matrix.mul_apply]
  rw [mem_consistentSet_iff, Matrix.add_mul, Matrix.add_mul]
  calc XPlus = A₀ * X + B₀ * U := (mem_consistentSet_iff _ _ _ _ _).mp hAB₀
    _ = A₀ * X + B₀ * U + (ΔA * X + ΔB * U) := by rw [hΔ, add_zero]
    _ = A₀ * X + ΔA * X + (B₀ * U + ΔB * U) := by abel

private lemma pencilMatrix_mul_fromRows_neg_local {T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X : Matrix (Fin n) (Fin T) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    {XPlus : Matrix (Fin n) (Fin T) ℝ} (hDyn : XPlus = A * X + B * U) (lam : ℂ) :
    pencilMatrix A B lam *
        Matrix.fromRows (X.map Complex.ofReal) (-(U.map Complex.ofReal)) =
      lam • X.map Complex.ofReal - XPlus.map Complex.ofReal := by
  rw [pencilMatrix_def, Matrix.fromCols_mul_fromRows, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_neg, ← map_ofReal_mul, ← map_ofReal_mul, hDyn, map_ofReal_add]; abel

private lemma data_kernel_eq_local {T : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {X : Matrix (Fin n) (Fin T) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
    {XPlus : Matrix (Fin n) (Fin T) ℝ}
    (hDyn : XPlus = A * X + B * U) (hRank : IsFullRowRankData X U) (lam : ℂ) :
    LinearMap.ker (pencilMatrix A B lam).mulVecLin =
      Submodule.map
        (Matrix.fromRows (X.map Complex.ofReal) (-(U.map Complex.ofReal))).mulVecLin
        (LinearMap.ker (lam • X.map Complex.ofReal - XPlus.map Complex.ofReal).mulVecLin) := by
  have hinj : Function.Injective (Matrix.fromRows X U).vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective _).mp <| by
      simpa [Fintype.card_sum, Fintype.card_fin] using (isFullRowRankData_iff X U).mp hRank
  have hinjNeg : Function.Injective (Matrix.fromRows X (-U)).vecMul := fun y₁ y₂ h ↦ by
    let flip : (Fin n ⊕ Fin m → ℝ) → (Fin n ⊕ Fin m → ℝ) := fun y ↦
      Sum.elim (fun i ↦ y (Sum.inl i)) (fun j ↦ -y (Sum.inr j))
    have hflip : flip y₁ ᵥ* Matrix.fromRows X U = flip y₂ ᵥ* Matrix.fromRows X U := by
      ext t; simpa [flip, Matrix.vecMul, dotProduct, Fintype.sum_sum_type,
        Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, neg_mul, mul_neg] using congr_fun h t
    have heq := hinj hflip
    ext (i | j)
    · simpa [flip] using congr_fun heq (Sum.inl i)
    · simpa [flip] using congr_fun heq (Sum.inr j)
  have hmap : (Matrix.fromRows X (-U)).map Complex.ofRealHom =
      Matrix.fromRows (X.map Complex.ofReal) (-(U.map Complex.ofReal)) := by ext (i | j) t <;> simp
  have hsurj : Function.Surjective
      (Matrix.fromRows (X.map Complex.ofReal) (-(U.map Complex.ofReal))).mulVecLin :=
    LinearMap.range_eq_top.mp <| Submodule.eq_top_of_finrank_eq <| by
      rw [← Matrix.rank, ← hmap, Matrix.rank_map,
        (Matrix.rank_eq_card_iff_vecMul_injective _).mpr hinjNeg,
          Module.finrank_fintype_fun_eq_card]
  have hcomp : (pencilMatrix A B lam).mulVecLin.comp
        (Matrix.fromRows (X.map Complex.ofReal) (-(U.map Complex.ofReal))).mulVecLin =
      (lam • X.map Complex.ofReal - XPlus.map Complex.ofReal).mulVecLin := by
    rw [← Matrix.mulVecLin_mul, pencilMatrix_mul_fromRows_neg_local hDyn lam]
  ext z; simp only [LinearMap.mem_ker, Submodule.mem_map]; constructor
  · intro hz; obtain ⟨g, rfl⟩ := hsurj z
    exact ⟨g, by rw [← hcomp, LinearMap.comp_apply]; exact hz, rfl⟩
  · rintro ⟨g, hg, rfl⟩; rw [← LinearMap.comp_apply, hcomp]; exact hg

private lemma spectralRadius_lt_one_of_diagonal_conj {M V : Matrix (Fin n) (Fin n) ℂ}
    {d : Fin n → ℂ} (hV : IsUnit V) (hdiag : V⁻¹ * M * V = Matrix.diagonal d)
    (hd : ∀ i, ‖d i‖ < 1) : spectralRadius ℂ M < 1 := by
  rw [spectralRadius_lt_one_iff_forall_eigenvalue_norm_lt_one]; intro μ w hw hMw
  have hVdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  set y : Fin n → ℂ := V⁻¹ *ᵥ w
  have hy_ne : y ≠ 0 := fun hy0 ↦ hw <| by
    calc w = (V * V⁻¹) *ᵥ w := by rw [Matrix.mul_nonsing_inv V hVdet, Matrix.one_mulVec]
      _ = V *ᵥ y := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hy0, Matrix.mulVec_zero]
  obtain ⟨i, hi⟩ : ∃ i : Fin n, y i ≠ 0 := by
    by_contra hall; push Not at hall; exact hy_ne (funext hall)
  have hdy : Matrix.diagonal d *ᵥ y = μ • y := by
    calc Matrix.diagonal d *ᵥ y = (V⁻¹ * M * (V * V⁻¹)) *ᵥ w := by
          rw [← hdiag]; simp only [y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = μ • y := by rw [Matrix.mul_nonsing_inv V hVdet, Matrix.mul_one, ← Matrix.mulVec_mulVec,
            hMw, Matrix.mulVec_smul]
  have hdi : d i * y i = μ * y i := by
    simpa [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] using congr_fun hdy i
  rw [(mul_right_cancel₀ hi hdi).symm]; exact hd i

private lemma eq_zero_of_sum_simEigenvectors_eq_zero {Q : Type*}
    (K : Q → Matrix (Fin n) (Fin n) ℂ) (s : Finset (Q → ℂ)) (u : (Q → ℂ) → Fin n → ℂ)
    (hu : ∀ μ ∈ s, ∀ q, K q *ᵥ u μ = μ q • u μ) (hsum : ∑ μ ∈ s, u μ = 0) :
    ∀ μ ∈ s, u μ = 0 := by
  classical
  induction s using Finset.induction_on generalizing u with
  | empty => intro μ hμ; simp at hμ
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hsum
    have hs0 : ∀ μ₀ ∈ s, u μ₀ = 0 := fun μ₀ hμ₀ ↦ by
      obtain ⟨q, hq⟩ : ∃ q : Q, μ₀ q ≠ a q := Function.ne_iff.mp fun h ↦ ha (h ▸ hμ₀)
      have hKsum : a q • u a + ∑ μ ∈ s, μ q • u μ = 0 := by
        have h := congr_arg (K q).mulVec hsum
        rw [Matrix.mulVec_add, Matrix.mulVec_sum, Matrix.mulVec_zero,
          hu a (Finset.mem_insert_self a s) q] at h
        rwa [Finset.sum_congr rfl fun μ hμ ↦ hu μ (Finset.mem_insert_of_mem hμ) q] at h
      have hscaled : ∑ μ ∈ s, (μ q - a q) • u μ = 0 := by
        have h2 : a q • u a + ∑ μ ∈ s, a q • u μ = 0 := by
          rw [← Finset.smul_sum, ← smul_add, hsum, smul_zero]
        simpa [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, sub_smul] using
          congr_arg₂ (· - ·) hKsum h2
      have hsub := ih (fun μ ↦ (μ q - a q) • u μ) (fun μ hμ q' ↦ by
        rw [Matrix.mulVec_smul, hu μ (Finset.mem_insert_of_mem hμ) q', smul_comm]) hscaled
      exact (smul_eq_zero.mp (hsub μ₀ hμ₀)).resolve_left (sub_ne_zero.mpr hq)
    intro μ hμ
    rcases Finset.mem_insert.mp hμ with rfl | hμs
    · simpa [Finset.sum_eq_zero hs0] using hsum
    · exact hs0 μ hμs

private lemma eval_subtype_eq {α β γ : Type*} {P : α → β → Prop}
    (f : ∀ μ, {x // P μ x} → γ) {μ₁ μ₂ : α} (hμ : μ₁ = μ₂) {x₁ x₂ : β} (hx : x₁ = x₂)
    (h₁ : P μ₁ x₁) (h₂ : P μ₂ x₂) : f μ₁ ⟨x₁, h₁⟩ = f μ₂ ⟨x₂, h₂⟩ := by subst hμ; subst hx; rfl
private lemma equiv_val_eq {α : Type*} [Star α] {P : α → Fin n → Prop}
    (φ : ∀ μ, {x // P μ x} ≃ {x // P (star μ) x}) {μ₁ μ₂ : α} (hμ : μ₁ = μ₂)
    {x₁ x₂ : Fin n} (hx : x₁ = x₂) (h₁ : P μ₁ x₁) (h₂ : P μ₂ x₂) :
    (φ μ₁ ⟨x₁, h₁⟩).1 = (φ μ₂ ⟨x₂, h₂⟩).1 := by subst hμ; subst hx; rfl
private lemma equiv_symm_val_eq {α : Type*} [Star α] {P : α → Fin n → Prop}
    (φ : ∀ μ, {x // P μ x} ≃ {x // P (star μ) x}) {μ₁ μ₂ : α} (hμ : μ₁ = μ₂)
    {x₁ x₂ : Fin n} (hx : x₁ = x₂) (h₁ : P (star μ₁) x₁) (h₂ : P (star μ₂) x₂) :
    ((φ μ₁).symm ⟨x₁, h₁⟩).1 = ((φ μ₂).symm ⟨x₂, h₂⟩).1 := by subst hμ; subst hx; rfl
private noncomputable def pairRepAux {α : Type*} (s : Set α) (hs : s.Nonempty) : α :=
  Classical.choose hs
private noncomputable def pairRep {α : Type*} [InvolutiveStar α] (μ : α) : α :=
  pairRepAux {μ, star μ} ⟨μ, Set.mem_insert _ _⟩
private lemma pairRep_mem {α : Type*} [InvolutiveStar α] (μ : α) :
    pairRep μ = μ ∨ pairRep μ = star μ := by
  simpa [pairRep, pairRepAux] using
    Classical.choose_spec (⟨μ, Set.mem_insert _ _⟩ : ({μ, star μ} : Set α).Nonempty)
private lemma pairRep_star {α : Type*} [InvolutiveStar α] (μ : α) :
    pairRep (star μ) = pairRep μ := by
  have hset : ({star μ, star (star μ)} : Set α) = {μ, star μ} := by rw [star_star, Set.pair_comm]
  simp only [pairRep, hset]

/-- If a family of real matrices `K : Q → Matrix (Fin n) (Fin n) ℝ` admits a simultaneous complex
eigenbasis `v` with eigenvalue tuples `lam`, then it also admits a simultaneous eigenbasis `v'`
paired by a tuple-conjugate involution `π`. -/
theorem exists_tupleConjugate_eigenbasis_of_real {Q : Type*}
    (K : Q → Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → Q → ℂ) (v : Fin n → Fin n → ℂ)
    (hv : LinearIndependent ℂ v)
    (hKv : ∀ i q, (K q).map Complex.ofReal *ᵥ v i = lam i q • v i) :
    ∃ (v' : Fin n → Fin n → ℂ) (π : Fin n → Fin n),
      LinearIndependent ℂ v' ∧ IsTupleConjugateInvolution π lam v' ∧
      ∀ i q, (K q).map Complex.ofReal *ᵥ v' i = lam i q • v' i := by
  classical
  let E : (Q → ℂ) → Submodule ℂ (Fin n → ℂ) := fun μ ↦
    ⨅ q : Q,
      LinearMap.ker ((K q).map Complex.ofReal - μ q • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin
  have hmem_E : ∀ (μ : Q → ℂ) (x : Fin n → ℂ),
      x ∈ E μ ↔ ∀ q, (K q).map Complex.ofReal *ᵥ x = μ q • x := fun μ x ↦ by
    simp only [E, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      Matrix.sub_mulVec, smul_one_mulVec, sub_eq_zero]
  let S : (Q → ℂ) → Finset (Fin n) := fun μ ↦ Finset.univ.filter (fun i ↦ lam i = μ)
  have hVdet : IsUnit (vecCols v).det := (isUnit_det_vecCols_iff_linearIndependent v).mpr hv
  have hfinrank_E : ∀ μ : Q → ℂ, Module.finrank ℂ (E μ) = (S μ).card := fun μ ↦ by
    let u : {i : Fin n // i ∈ S μ} → E μ := fun i ↦
      ⟨v i.1, (hmem_E μ _).mpr fun q ↦ by rw [hKv i.1 q, (Finset.mem_filter.mp i.2).2]⟩
    have hu_lin : LinearIndependent ℂ u :=
      LinearIndependent.of_comp (E μ).subtype (hv.comp _ Subtype.val_injective)
    have hu_span : Submodule.span ℂ (Set.range u) = ⊤ := by
      rw [eq_top_iff]; intro x _
      let c : Fin n → ℂ := (vecCols v)⁻¹ *ᵥ (x : Fin n → ℂ)
      have hx_eq : (x : Fin n → ℂ) = ∑ i : Fin n, c i • v i := by
        have h1 : vecCols v *ᵥ c = (x : Fin n → ℂ) := by
          simp only [c, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hVdet, Matrix.one_mulVec]
        rw [← h1]; ext r
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      have hc_zero : ∀ i : Fin n, lam i ≠ μ → c i = 0 := fun i hne ↦ by
        obtain ⟨q, hq⟩ : ∃ q : Q, lam i q ≠ μ q := Function.ne_iff.mp hne
        have hsum_eq : ∑ j : Fin n, (c j * (lam j q - μ q)) • v j = 0 := by
          have h1 : (K q).map Complex.ofReal *ᵥ (x : Fin n → ℂ) =
              ∑ j : Fin n, (c j * lam j q) • v j := by
            rw [hx_eq, Matrix.mulVec_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mulVec_smul, hKv j q, smul_smul]
          have h2 : μ q • (x : Fin n → ℂ) = ∑ j : Fin n, (c j * μ q) • v j := by
            rw [hx_eq, Finset.smul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm]
          have h3 := congr_arg₂ (· - ·) h1 h2
          rw [(hmem_E μ x).mp x.2 q, sub_self] at h3
          simpa [← Finset.sum_sub_distrib, ← sub_smul, mul_sub] using h3.symm
        exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp hv _ hsum_eq i)).resolve_right
          (sub_ne_zero.mpr hq)
      have hx_sum : x = ∑ i : {i : Fin n // i ∈ S μ}, c i.1 • u i := Subtype.ext <| by
        rw [Submodule.coe_sum]
        simp only [Submodule.coe_smul_of_tower, u, Finset.sum_coe_sort (S μ) (fun i ↦ c i • v i),
          hx_eq]
        exact (Finset.sum_subset (Finset.subset_univ (S μ)) fun i _ hi ↦ by
          rw [hc_zero i (by simpa [S] using hi), zero_smul]).symm
      rw [hx_sum]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hu_lin (le_of_eq hu_span.symm)),
      Fintype.card_coe]
  let E_ℝ : (Q → ℝ) → Submodule ℝ (Fin n → ℝ) := fun r ↦
    ⨅ q : Q, LinearMap.ker (K q - r q • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVecLin
  have hmem_ER : ∀ (r : Q → ℝ) (x : Fin n → ℝ), x ∈ E_ℝ r ↔ ∀ q, K q *ᵥ x = r q • x :=
    fun r x ↦ by
      simp only [E_ℝ, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply,
        Matrix.sub_mulVec, smul_one_mulVec, sub_eq_zero]
  have hreal_basis : ∀ μ : Q → ℂ, star μ = μ →
      ∃ b : {i : Fin n // i ∈ S μ} → Fin n → ℝ,
        LinearIndependent ℂ (fun j ↦ (fun r ↦ (b j r : ℂ))) ∧
        ∀ j q, (K q).map Complex.ofReal *ᵥ (fun r ↦ (b j r : ℂ)) = μ q • (fun r ↦ (b j r : ℂ)) :=
    fun μ hμ ↦ by
      have hμ_im : ∀ q, (μ q).im = 0 := fun q ↦ by
        have hq := congr_arg Complex.im (congr_fun hμ q); simp at hq; linarith
      let rμ : Q → ℝ := fun q ↦ (μ q).re; let bR := Module.finBasis ℝ (E_ℝ rμ)
      let lift : Fin (Module.finrank ℝ (E_ℝ rμ)) → E μ := fun k ↦
        ⟨fun r ↦ ((bR k : Fin n → ℝ) r : ℂ), (hmem_E μ _).mpr fun q ↦ by
          rw [mulVec_ofReal_comp, (hmem_ER rμ (bR k)).mp (bR k).2 q]
          ext r; simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, rμ]
          rw [show ((μ q).re : ℂ) = μ q from Complex.ext rfl (by simp [hμ_im q])]⟩
      have hlift_lin : LinearIndependent ℂ lift := by
        rw [Fintype.linearIndependent_iff]; intro c hc k
        have hcoe : ∑ j, c j • (lift j : Fin n → ℂ) = 0 := by simpa using congr_arg Subtype.val hc
        have hre : ∑ j, (c j).re • bR j = 0 := Subtype.ext <| by
          ext r; simpa [lift, Finset.sum_apply] using congr_arg Complex.re (congr_fun hcoe r)
        have him : ∑ j, (c j).im • bR j = 0 := Subtype.ext <| by
          ext r; simpa [lift, Finset.sum_apply] using congr_arg Complex.im (congr_fun hcoe r)
        exact Complex.ext (Fintype.linearIndependent_iff.mp bR.linearIndependent _ hre k)
          (Fintype.linearIndependent_iff.mp bR.linearIndependent _ him k)
      have hlift_span : Submodule.span ℂ (Set.range lift) = ⊤ := by
        rw [eq_top_iff]; intro x _
        let xre : Fin n → ℝ := fun r ↦ ((x : Fin n → ℂ) r).re
        let xim : Fin n → ℝ := fun r ↦ ((x : Fin n → ℂ) r).im
        have hxre_mem : xre ∈ E_ℝ rμ := (hmem_ER rμ xre).mpr fun q ↦ by
          rw [← mulVec_ofReal_re, (hmem_E μ x).mp x.2 q]; ext r; simp [xre, rμ, hμ_im q]
        have hxim_mem : xim ∈ E_ℝ rμ := (hmem_ER rμ xim).mpr fun q ↦ by
          rw [← mulVec_ofReal_im, (hmem_E μ x).mp x.2 q]; ext r; simp [xim, rμ, hμ_im q]
        have hrepr : ∀ (y : E_ℝ rμ) (r : Fin n),
            (y : Fin n → ℝ) r = ∑ k, bR.repr y k * (bR k : Fin n → ℝ) r := fun y r ↦ by
          have h := congr_arg Subtype.val (bR.sum_repr y); rw [Submodule.coe_sum] at h
          simpa [Finset.sum_apply] using (congr_fun h r).symm
        have hx_eq : x = ∑ k, ((bR.repr ⟨xre, hxre_mem⟩ k : ℂ) +
            (bR.repr ⟨xim, hxim_mem⟩ k : ℂ) * Complex.I) • lift k := Subtype.ext <| by
          ext r; rw [(Complex.re_add_im ((x : Fin n → ℂ) r)).symm]
          change (xre r : ℂ) + (xim r : ℂ) * Complex.I = _
          rw [show xre r = _ from hrepr ⟨xre, hxre_mem⟩ r,
            show xim r = _ from hrepr ⟨xim, hxim_mem⟩ r]
          simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, lift, Finset.sum_apply,
            Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hx_eq]
        exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      let bC := Module.Basis.mk hlift_lin (le_of_eq hlift_span.symm)
      let e : {i : Fin n // i ∈ S μ} ≃ Fin (Module.finrank ℝ (E_ℝ rμ)) :=
        Fintype.equivFinOfCardEq (by
          rw [Fintype.card_coe, ← hfinrank_E μ, Module.finrank_eq_card_basis bC, Fintype.card_fin])
      exact ⟨fun j ↦ (bR (e j) : Fin n → ℝ),
        (hlift_lin.map' (E μ).subtype (Submodule.ker_subtype _)).comp e e.injective,
        fun j ↦ (hmem_E μ _).mp (lift (e j)).2⟩
  have hcard_conj : ∀ μ : Q → ℂ, (S μ).card = (S (star μ)).card := by
    have hle : ∀ μ : Q → ℂ, (S μ).card ≤ (S (star μ)).card := fun μ ↦ by
      let b := Module.finBasis ℂ (E μ)
      let g : Fin (Module.finrank ℂ (E μ)) → E (star μ) := fun k ↦
        ⟨star (b k : Fin n → ℂ), (hmem_E (star μ) _).mpr fun q ↦ by
          rw [← map_star_mulVec_ofReal, (hmem_E μ _).mp (b k).2 q, star_smul]; rfl⟩
      have hg_lin : LinearIndependent ℂ g := LinearIndependent.of_comp (E (star μ)).subtype
        (star_vec_linearIndependent _ (b.linearIndependent.map' (E μ).subtype
          (Submodule.ker_subtype _)))
      simpa [Fintype.card_fin, hfinrank_E μ, hfinrank_E (star μ)] using
        hg_lin.fintype_card_le_finrank
    exact fun μ ↦ le_antisymm (hle μ) (by simpa [star_star] using hle (star μ))
  let φ : ∀ μ : Q → ℂ, {i : Fin n // i ∈ S μ} ≃ {i : Fin n // i ∈ S (star μ)} :=
    fun μ ↦ Classical.choice ⟨Fintype.equivOfCardEq (by simp [hcard_conj μ])⟩
  let bReal : ∀ μ : Q → ℂ, star μ = μ → {i : Fin n // i ∈ S μ} → Fin n → ℝ :=
    fun μ hμ ↦ Classical.choose (hreal_basis μ hμ)
  have hbReal_spec := fun (μ : Q → ℂ) (hμ : star μ = μ) ↦ Classical.choose_spec (hreal_basis μ hμ)
  let eC : ∀ μ : Q → ℂ, {i : Fin n // i ∈ S μ} ≃ Fin (Module.finrank ℂ (E μ)) :=
    fun μ ↦ Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hfinrank_E μ])
  let bC : ∀ μ : Q → ℂ, {i : Fin n // i ∈ S μ} → Fin n → ℂ :=
    fun μ j ↦ (Module.finBasis ℂ (E μ) (eC μ j) : Fin n → ℂ)
  have hbC_lin : ∀ μ : Q → ℂ, LinearIndependent ℂ (bC μ) := fun μ ↦
    ((Module.finBasis ℂ (E μ)).linearIndependent.map' (E μ).subtype
      (Submodule.ker_subtype _)).comp (eC μ) (eC μ).injective
  have hbC_eig : ∀ (μ : Q → ℂ) (j : {i : Fin n // i ∈ S μ}) (q : Q),
      (K q).map Complex.ofReal *ᵥ bC μ j = μ q • bC μ j :=
    fun μ j q ↦ (hmem_E μ _).mp (Module.finBasis ℂ (E μ) (eC μ j)).2 q
  have hmem_S : ∀ i : Fin n, i ∈ S (lam i) := fun i ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  let π : Fin n → Fin n := fun i ↦
    if star (lam i) = lam i then i
    else if pairRep (lam i) = lam i then (φ (lam i) ⟨i, hmem_S i⟩).1
    else ((φ (star (lam i))).symm ⟨i, by simpa [star_star] using hmem_S i⟩).1
  have hlam_π : ∀ i, lam (π i) = star (lam i) := fun i ↦ by
    by_cases hreal : star (lam i) = lam i
    · simp only [π, hreal, ↓reduceIte]
    · by_cases hrep : pairRep (lam i) = lam i
      · simp only [π, hreal, hrep, ↓reduceIte]
        exact (Finset.mem_filter.mp (φ (lam i) ⟨i, hmem_S i⟩).2).2
      · simp only [π, hreal, hrep, ↓reduceIte]
        exact (Finset.mem_filter.mp ((φ (star (lam i))).symm
          ⟨i, by simpa [star_star] using hmem_S i⟩).2).2
  have hπ_inv : ∀ i, π (π i) = i := fun i ↦ by
    by_cases hreal : star (lam i) = lam i
    · simp [π, hreal]
    · have hreal' : star (lam (π i)) ≠ lam (π i) := by rw [hlam_π i, star_star]; exact Ne.symm hreal
      by_cases hrep : pairRep (lam i) = lam i
      · have hrep' : pairRep (lam (π i)) ≠ lam (π i) := by
          rw [hlam_π i, pairRep_star, hrep]; exact Ne.symm hreal
        simp only [π, hreal', hrep', ↓reduceIte]
        rw [equiv_symm_val_eq (P := fun μ x ↦ x ∈ S μ) φ (by rw [hlam_π i, star_star])
          (by simp [hreal, hrep]) _ (φ (lam i) ⟨i, hmem_S i⟩).2]; simp
      · have hrep' : pairRep (lam (π i)) = lam (π i) := by
          rw [hlam_π i, pairRep_star, (pairRep_mem (lam i)).resolve_left hrep]
        simp only [π, hreal', hrep', ↓reduceIte]
        rw [equiv_val_eq (P := fun μ x ↦ x ∈ S μ) φ (hlam_π i) (by simp [hreal, hrep]) _
          ((φ (star (lam i))).symm ⟨i, by simpa [star_star] using hmem_S i⟩).2]; simp
  let v' : Fin n → Fin n → ℂ := fun i ↦
    if hreal : star (lam i) = lam i then fun r ↦ (bReal (lam i) hreal ⟨i, hmem_S i⟩ r : ℂ)
    else if pairRep (lam i) = lam i then bC (lam i) ⟨i, hmem_S i⟩
    else star (bC (star (lam i)) ⟨π i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlam_π i⟩⟩)
  have hv'_conj : ∀ i, v' (π i) = star (v' i) := fun i ↦ by
    by_cases hreal : star (lam i) = lam i
    · simp only [show π i = i by simp [π, hreal], v', hreal, ↓reduceDIte]
      ext r; exact (Complex.conj_ofReal _).symm
    · have hreal' : star (lam (π i)) ≠ lam (π i) := by rw [hlam_π i, star_star]; exact Ne.symm hreal
      by_cases hrep : pairRep (lam i) = lam i
      · have hrep' : pairRep (lam (π i)) ≠ lam (π i) := by
          rw [hlam_π i, pairRep_star, hrep]; exact Ne.symm hreal
        simp only [v', hreal, hrep, hreal', hrep', ↓reduceDIte, ↓reduceIte]
        exact congr_arg star (eval_subtype_eq bC (by rw [hlam_π i, star_star]) (hπ_inv i) _ _)
      · have hrep' : pairRep (lam (π i)) = lam (π i) := by
          rw [hlam_π i, pairRep_star, (pairRep_mem (lam i)).resolve_left hrep]
        simp only [v', hreal, hrep, hreal', hrep', ↓reduceDIte, ↓reduceIte, star_star]
        exact eval_subtype_eq bC (hlam_π i) rfl _ _
  have hv'_eig : ∀ i q, (K q).map Complex.ofReal *ᵥ v' i = lam i q • v' i := fun i q ↦ by
    by_cases hreal : star (lam i) = lam i
    · simp only [v', hreal, ↓reduceDIte]; exact (hbReal_spec (lam i) hreal).2 ⟨i, hmem_S i⟩ q
    · by_cases hrep : pairRep (lam i) = lam i
      · simp only [v', hreal, hrep, ↓reduceDIte, ↓reduceIte]; exact hbC_eig (lam i) ⟨i, hmem_S i⟩ q
      · simp only [v', hreal, hrep, ↓reduceDIte, ↓reduceIte]
        rw [← map_star_mulVec_ofReal, hbC_eig (star (lam i)) _ q, star_smul]
        change star (star (lam i q)) • _ = _; rw [star_star]
  have hv'_lin_fiber : ∀ μ : Q → ℂ,
      LinearIndependent ℂ (fun j : {i : Fin n // i ∈ S μ} ↦ v' j.1) := fun μ ↦ by
    by_cases hreal : star μ = μ
    · have hfun : (fun j : {i : Fin n // i ∈ S μ} ↦ v' j.1) =
          (fun j ↦ fun r ↦ (bReal μ hreal j r : ℂ)) := by
        funext j; have hj : lam j.1 = μ := (Finset.mem_filter.mp j.2).2
        have hreal' : star (lam j.1) = lam j.1 := by rw [hj, hreal]
        simp only [v', hreal', ↓reduceDIte]
        exact eval_subtype_eq (fun ν x ↦ if h : star ν = ν then fun r ↦ (bReal ν h x r : ℂ) else 0)
          hj rfl _ _ |> fun h ↦ by simpa [hreal, hreal'] using h
      rw [hfun]; exact (hbReal_spec μ hreal).1
    · by_cases hrep : pairRep μ = μ
      · have hfun : (fun j : {i : Fin n // i ∈ S μ} ↦ v' j.1) = bC μ := by
          funext j; have hj : lam j.1 = μ := (Finset.mem_filter.mp j.2).2
          simp only [v', show star (lam j.1) ≠ lam j.1 by rw [hj]; exact hreal,
            show pairRep (lam j.1) = lam j.1 by rw [hj]; exact hrep, ↓reduceDIte, ↓reduceIte]
          exact eval_subtype_eq bC hj rfl _ _
        rw [hfun]; exact hbC_lin μ
      · let ψ : {i : Fin n // i ∈ S μ} → {i : Fin n // i ∈ S (star μ)} := fun j ↦
          ⟨π j.1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by rw [hlam_π j.1, (Finset.mem_filter.mp j.2).2]⟩⟩
        have hψ_inj : Function.Injective ψ := fun j₁ j₂ h ↦ Subtype.ext <| by
          simpa [ψ, hπ_inv] using congr_arg π (congr_arg Subtype.val h)
        have hfun : (fun j : {i : Fin n // i ∈ S μ} ↦ v' j.1) =
            fun j ↦ star (bC (star μ) (ψ j)) := by
          funext j; have hj : lam j.1 = μ := (Finset.mem_filter.mp j.2).2
          simp only [v', show star (lam j.1) ≠ lam j.1 by rw [hj]; exact hreal,
            show pairRep (lam j.1) ≠ lam j.1 by rw [hj]; exact hrep, ↓reduceDIte, ↓reduceIte]
          exact congr_arg star (eval_subtype_eq bC (congr_arg star hj) rfl _ _)
        rw [hfun]; exact star_vec_linearIndependent _ ((hbC_lin (star μ)).comp ψ hψ_inj)
  have hv'_lin : LinearIndependent ℂ v' := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hsum : ∑ μ ∈ Finset.univ.image lam, (∑ i ∈ S μ, c i • v' i) = 0 := by
      simpa [S, hc] using Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Fin n))) (t := Finset.univ.image lam) (g := lam)
        (f := fun i ↦ c i • v' i) (fun i _ ↦ Finset.mem_image_of_mem lam (Finset.mem_univ i))
    have hμ0 := eq_zero_of_sum_simEigenvectors_eq_zero (fun q ↦ (K q).map Complex.ofReal)
      (Finset.univ.image lam) (fun μ ↦ ∑ i ∈ S μ, c i • v' i) (fun μ _ q ↦ by
        rw [Matrix.mulVec_sum, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i hi ↦ by
          rw [Matrix.mulVec_smul, hv'_eig i q, (Finset.mem_filter.mp hi).2, smul_comm]) hsum
    intro i
    have hfib0 : ∑ j : {k : Fin n // k ∈ S (lam i)}, c j.1 • v' j.1 = 0 := by
      rw [Finset.sum_coe_sort (S (lam i)) (fun k ↦ c k • v' k)]
      exact hμ0 (lam i) (Finset.mem_image_of_mem lam (Finset.mem_univ i))
    exact Fintype.linearIndependent_iff.mp (hv'_lin_fiber (lam i)) (fun j ↦ c j.1) hfib0
      ⟨i, hmem_S i⟩
  exact ⟨v', π, hv'_lin, (isTupleConjugateInvolution_iff π lam v').mpr
    ⟨hπ_inv, fun i q ↦ congr_fun (hlam_π i) q, hv'_conj⟩, hv'_eig⟩

end PrivateHelpers

/-! ### Section 1: Single-mode data-driven eigenstructure assignment -/

section DataDrivenMoore

variable {n m T : ℕ}
variable {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
variable {X : Matrix (Fin n) (Fin T) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
variable {XPlus : Matrix (Fin n) (Fin T) ℝ}

/-- Explicit characterization of membership in `X ker(λ X - X_+)`. -/
theorem mem_data_image_ker_iff (X XPlus : Matrix (Fin n) (Fin T) ℝ) (lam : ℂ) (v : Fin n → ℂ) :
    v ∈ Submodule.map (X.map Complex.ofReal).mulVecLin
        (LinearMap.ker (lam • X.map Complex.ofReal - XPlus.map Complex.ofReal).mulVecLin) ↔
      ∃ g : Fin T → ℂ,
        (lam • X.map Complex.ofReal - XPlus.map Complex.ofReal) *ᵥ g = 0 ∧
        X.map Complex.ofReal *ᵥ g = v := by
  simp only [Submodule.mem_map, LinearMap.mem_ker, Matrix.mulVecLin_apply]

/-- Under full-row-rank trajectory data `X_+ = A X + B U`, `v ∈ X ker(λ X - X_+)` holds if and
only if there exists `z ∈ ℂᵐ` with `(λ I - A) v + B z = 0`. -/
theorem mem_data_image_ker_iff_exists_pencil
    (hDyn : XPlus = A * X + B * U) (hRank : IsFullRowRankData X U) (lam : ℂ) (v : Fin n → ℂ) :
    v ∈ Submodule.map (X.map Complex.ofReal).mulVecLin
        (LinearMap.ker (lam • X.map Complex.ofReal - XPlus.map Complex.ofReal).mulVecLin) ↔
      ∃ z : Fin m → ℂ,
        (lam • (1 : Matrix (Fin n) (Fin n) ℂ) - A.map Complex.ofReal) *ᵥ v +
          B.map Complex.ofReal *ᵥ z = 0 := by
  rw [mem_data_image_ker_iff]; constructor
  · rintro ⟨g, hg_ker, hg_X⟩; refine ⟨-(U.map Complex.ofReal *ᵥ g), ?_⟩
    have hmul := congr_fun
      (congr_arg Matrix.mulVec (pencilMatrix_mul_fromRows_neg_local hDyn lam)) g
    rw [← Matrix.mulVec_mulVec, fromRows_mulVec_eq, hg_X, Matrix.neg_mulVec,
      pencilMatrix_mulVec_sumElim] at hmul
    exact hmul.trans hg_ker
  · rintro ⟨z, hz⟩
    have hmem : Sum.elim v z ∈ LinearMap.ker (pencilMatrix A B lam).mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, pencilMatrix_mulVec_sumElim]; exact hz
    rw [data_kernel_eq_local hDyn hRank lam] at hmem
    rcases hmem with ⟨g, hg_ker, hg_eq⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hg_ker
    rw [Matrix.mulVecLin_apply, fromRows_mulVec_eq] at hg_eq
    exact ⟨g, hg_ker, by ext r; simpa using congr_fun hg_eq (Sum.inl r)⟩

/-- Under `IsSelfConjugateInvolution π lam v` and `v_i ∈ X ker(λ_i X - X_+)`, there exist
conjugate-paired data witnesses `g_i ∈ ker(λ_i X - X_+)` with `X g_i = v_i` and
`g_{π(i)} = conj(g_i)`. -/
theorem exists_conjugate_data_witness
    {lam : Fin n → ℂ} {v : Fin n → Fin n → ℂ} {π : Fin n → Fin n}
    (hinv : IsSelfConjugateInvolution π lam v)
    (hmem : ∀ i, v i ∈ Submodule.map (X.map Complex.ofReal).mulVecLin
      (LinearMap.ker (lam i • X.map Complex.ofReal - XPlus.map Complex.ofReal).mulVecLin)) :
    ∃ g : Fin n → Fin T → ℂ,
      (∀ i, (lam i • X.map Complex.ofReal - XPlus.map Complex.ofReal) *ᵥ g i = 0) ∧
      (∀ i, X.map Complex.ofReal *ᵥ g i = v i) ∧ (∀ i, g (π i) = star (g i)) := by
  classical
  rcases (isSelfConjugateInvolution_iff π lam v).mp hinv with ⟨hπ, hlam_conj, hv_conj⟩
  choose g₀ hg₀_ker hg₀_X using fun i ↦ (mem_data_image_ker_iff X XPlus (lam i) (v i)).mp (hmem i)
  let g : Fin n → Fin T → ℂ := fun i ↦
    if π i = i then fun t ↦ ((g₀ i t).re : ℂ)
    else if i < π i then g₀ i else star (g₀ (π i))
  have havg : ∀ i, (fun t ↦ ((g₀ i t).re : ℂ)) = (1 / 2 : ℂ) • (g₀ i + star (g₀ i)) :=
    fun i ↦ by ext t; simp [ofReal_re_eq_half_add_star]
  refine ⟨g, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · by_cases hfix : π i = i
    · simp only [g, hfix, ↓reduceIte, havg i, Matrix.mulVec_smul, Matrix.mulVec_add, hg₀_ker i]
      have hs := star_data_pencil_eq_zero X XPlus (lam i) (g₀ i) (hg₀_ker i)
      rw [show star (lam i) = lam i by rw [← hlam_conj i, hfix]] at hs
      rw [hs, add_zero, smul_zero]
    · by_cases hlt : i < π i
      · simp only [g, hfix, hlt, ↓reduceIte]; exact hg₀_ker i
      · simp only [g, hfix, hlt, ↓reduceIte]
        have hs := star_data_pencil_eq_zero X XPlus (lam (π i)) (g₀ (π i)) (hg₀_ker (π i))
        rwa [show star (lam (π i)) = lam i by rw [hlam_conj i, star_star]] at hs
  · by_cases hfix : π i = i
    · simp only [g, hfix, ↓reduceIte, havg i, Matrix.mulVec_smul, Matrix.mulVec_add, hg₀_X i,
        ← map_star_mulVec_ofReal, show star (v i) = v i by rw [← hv_conj i, hfix]]
      ext r; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    · by_cases hlt : i < π i
      · simp only [g, hfix, hlt, ↓reduceIte]; exact hg₀_X i
      · simp only [g, hfix, hlt, ↓reduceIte, ← map_star_mulVec_ofReal, hg₀_X (π i), hv_conj i,
          star_star]
  · by_cases hfix : π i = i
    · simp only [g, hfix, ↓reduceIte]; ext t; exact (Complex.conj_ofReal _).symm
    · have hne : i ≠ π i := Ne.symm hfix
      by_cases hlt : i < π i
      · simp only [g, hfix, hlt, hπ i, hne, not_lt_of_gt hlt, ↓reduceIte]
      · simp only [g, hfix, hlt, hπ i, hne, lt_of_le_of_ne (le_of_not_gt hlt) hfix, ↓reduceIte,
          star_star]

/-- When `B` is injective, any data witnesses `g_i ∈ ker(λ_i X - X_+)` with `X g_i = v_i`
automatically satisfy `U g_{π(i)} = conj(U g_i)`. -/
theorem data_input_conjugate_of_injective
    (hDyn : XPlus = A * X + B * U) (hB : Function.Injective B.mulVec)
    {lam : Fin n → ℂ} {v : Fin n → Fin n → ℂ} {π : Fin n → Fin n}
    (hinv : IsSelfConjugateInvolution π lam v) {g : Fin n → Fin T → ℂ}
    (hg_ker : ∀ i, (lam i • X.map Complex.ofReal - XPlus.map Complex.ofReal) *ᵥ g i = 0)
    (hg_X : ∀ i, X.map Complex.ofReal *ᵥ g i = v i) :
    ∀ i, U.map Complex.ofReal *ᵥ g (π i) = star (U.map Complex.ofReal *ᵥ g i) := by
  rcases (isSelfConjugateInvolution_iff π lam v).mp hinv with ⟨_, hlam_conj, hv_conj⟩
  have hBU : ∀ i, B.map Complex.ofReal *ᵥ (U.map Complex.ofReal *ᵥ g i) =
      (lam i • (1 : Matrix (Fin n) (Fin n) ℂ) - A.map Complex.ofReal) *ᵥ v i := fun i ↦ by
    have hmul := congr_fun
      (congr_arg Matrix.mulVec (pencilMatrix_mul_fromRows_neg_local hDyn (lam i))) (g i)
    rw [← Matrix.mulVec_mulVec, fromRows_mulVec_eq, hg_X i, Matrix.neg_mulVec,
      pencilMatrix_mulVec_sumElim, Matrix.mulVec_neg, hg_ker i] at hmul
    exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hmul)).symm
  intro i
  have h2 : B.map Complex.ofReal *ᵥ star (U.map Complex.ofReal *ᵥ g i) =
      (lam (π i) • (1 : Matrix (Fin n) (Fin n) ℂ) - A.map Complex.ofReal) *ᵥ v (π i) := by
    have hs := congr_arg star (hBU i)
    rwa [map_star_mulVec_ofReal, Matrix.sub_mulVec, smul_one_mulVec, star_sub, star_smul,
      map_star_mulVec_ofReal (M := A), ← hlam_conj i, ← hv_conj i, ← smul_one_mulVec,
      ← Matrix.sub_mulVec] at hs
  exact mulVec_ofReal_injective hB ((hBU (π i)).trans h2.symm)

/-- **Data-driven explicit feedback formula**: for conjugate-paired inputs
`U g_{π(i)} = conj(U g_i)`, `F_ℂ = U [g₁ … gₙ] [v₁ … vₙ]⁻¹` is purely real and its real part `F`
assigns every eigenpair `(λ_i, v_i)` of `A + B F`. -/
theorem moore_dd_explicit_feedback (hDyn : XPlus = A * X + B * U)
    {lam : Fin n → ℂ} {v : Fin n → Fin n → ℂ} {π : Fin n → Fin n}
    (hv : LinearIndependent ℂ v) (hinv : IsSelfConjugateInvolution π lam v)
    {g : Fin n → Fin T → ℂ}
    (hg_ker : ∀ i, (lam i • X.map Complex.ofReal - XPlus.map Complex.ofReal) *ᵥ g i = 0)
    (hg_X : ∀ i, X.map Complex.ofReal *ᵥ g i = v i)
    (hg_Uconj : ∀ i, U.map Complex.ofReal *ᵥ g (π i) = star (U.map Complex.ofReal *ᵥ g i)) :
    let F_ℂ := U.map Complex.ofReal * vecCols g * (vecCols v)⁻¹
    let F := F_ℂ.map Complex.re
    F.map Complex.ofReal = F_ℂ ∧
      F.map Complex.ofReal * vecCols v = U.map Complex.ofReal * vecCols g ∧
      ∀ i, ((A + B * F).map Complex.ofReal) *ᵥ v i = lam i • v i ∧ v i ≠ 0 := by
  intro F_ℂ F
  rcases (isSelfConjugateInvolution_iff π lam v).mp hinv with ⟨hπ, _, hv_conj⟩
  let z : Fin n → Fin m → ℂ := fun i ↦ U.map Complex.ofReal *ᵥ g i
  have hz_cols : vecCols z = U.map Complex.ofReal * vecCols g :=
    vecCols_mulVec_eq (U.map Complex.ofReal) g
  have hF_ℂ : F_ℂ = vecCols z * (vecCols v)⁻¹ := by simp only [F_ℂ, hz_cols]
  have hspec := realPart_mul_vecCols_inv_spec hv z π hπ hv_conj hg_Uconj
  have hFv : ∀ i, F.map Complex.ofReal *ᵥ v i = U.map Complex.ofReal *ᵥ g i := by
    simpa [F, hF_ℂ, z] using hspec.2.2
  refine ⟨by simpa [F, hF_ℂ] using hspec.1, by simpa [F, hF_ℂ, hz_cols] using hspec.2.1,
    fun i ↦ ⟨?_, hv.ne_zero i⟩⟩
  have hXPlus : XPlus.map Complex.ofReal *ᵥ g i = lam i • v i := by
    have hk := hg_ker i; rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hg_X i] at hk
    exact (sub_eq_zero.mp hk).symm
  calc ((A + B * F).map Complex.ofReal) *ᵥ v i
      = A.map Complex.ofReal *ᵥ (X.map Complex.ofReal *ᵥ g i) +
          B.map Complex.ofReal *ᵥ (U.map Complex.ofReal *ᵥ g i) := by
        rw [map_ofReal_add, map_ofReal_mul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hFv i,
          hg_X i]
    _ = XPlus.map Complex.ofReal *ᵥ g i := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← map_ofReal_mul, ← map_ofReal_mul,
          ← Matrix.add_mulVec, ← map_ofReal_add, ← hDyn]
    _ = lam i • v i := hXPlus

/-- **Single-mode data-driven Moore's theorem, sufficiency**. -/
theorem moore_dd_sufficient (hDyn : XPlus = A * X + B * U)
    {lam : Fin n → ℂ} {v : Fin n → Fin n → ℂ} {π : Fin n → Fin n}
    (hv : LinearIndependent ℂ v) (hinv : IsSelfConjugateInvolution π lam v)
    (hmem : ∀ i, v i ∈ Submodule.map (X.map Complex.ofReal).mulVecLin
      (LinearMap.ker (lam i • X.map Complex.ofReal - XPlus.map Complex.ofReal).mulVecLin)) :
    ∃ F : Matrix (Fin m) (Fin n) ℝ,
      ∀ i, ((A + B * F).map Complex.ofReal) *ᵥ v i = lam i • v i ∧ v i ≠ 0 := by
  obtain ⟨g, hg_ker, hg_X, hg_conj⟩ := exists_conjugate_data_witness hinv hmem
  exact ⟨(U.map Complex.ofReal * vecCols g * (vecCols v)⁻¹).map Complex.re,
    (moore_dd_explicit_feedback hDyn hv hinv hg_ker hg_X fun i ↦ by
      rw [hg_conj i, map_star_mulVec_ofReal]).2.2⟩

/-- **Single-mode data-driven Moore's theorem, necessity of image membership**. -/
theorem moore_dd_necessary_mem_image
    (hDyn : XPlus = A * X + B * U) (hRank : IsFullRowRankData X U)
    {lam : Fin n → ℂ} {v : Fin n → Fin n → ℂ} :
    (∃ F : Matrix (Fin m) (Fin n) ℝ,
      ∀ i, ((A + B * F).map Complex.ofReal) *ᵥ v i = lam i • v i) →
      ∀ i, v i ∈ Submodule.map (X.map Complex.ofReal).mulVecLin
        (LinearMap.ker (lam i • X.map Complex.ofReal - XPlus.map Complex.ofReal).mulVecLin) := by
  rintro ⟨F, hF⟩ i; rw [mem_data_image_ker_iff_exists_pencil hDyn hRank]
  refine ⟨-(F.map Complex.ofReal *ᵥ v i), ?_⟩
  have hFi := hF i
  rw [map_ofReal_add, map_ofReal_mul, Matrix.add_mulVec, ← Matrix.mulVec_mulVec] at hFi
  simp only [Matrix.sub_mulVec, smul_one_mulVec, Matrix.mulVec_neg]
  ext r; have hr := congr_fun hFi r
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply,
    smul_eq_mul] at hr ⊢; linear_combination -hr

/-- **Single-mode data-driven Moore's theorem, fixed-`v` equivalence**. -/
theorem moore_dd_iff_of_linearIndependent_selfConjugate
    (hDyn : XPlus = A * X + B * U) (hRank : IsFullRowRankData X U)
    {lam : Fin n → ℂ} {v : Fin n → Fin n → ℂ} {π : Fin n → Fin n}
    (hv : LinearIndependent ℂ v) (hinv : IsSelfConjugateInvolution π lam v) :
    (∃ F : Matrix (Fin m) (Fin n) ℝ,
      ∀ i, ((A + B * F).map Complex.ofReal) *ᵥ v i = lam i • v i) ↔
      ∀ i, v i ∈ Submodule.map (X.map Complex.ofReal).mulVecLin
        (LinearMap.ker (lam i • X.map Complex.ofReal - XPlus.map Complex.ofReal).mulVecLin) :=
  ⟨moore_dd_necessary_mem_image hDyn hRank, fun hmem ↦
    let ⟨F, hF⟩ := moore_dd_sufficient hDyn hv hinv hmem; ⟨F, fun i ↦ (hF i).1⟩⟩

/-- **Single-mode data-driven Moore's theorem, existential eigenbasis equivalence**. -/
theorem moore_dd_exists_eigenbasis_iff
    (hDyn : XPlus = A * X + B * U) (hRank : IsFullRowRankData X U) {lam : Fin n → ℂ} :
    (∃ (F : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → Fin n → ℂ),
      LinearIndependent ℂ v ∧ ∀ i, ((A + B * F).map Complex.ofReal) *ᵥ v i = lam i • v i) ↔
    (∃ (v : Fin n → Fin n → ℂ) (π : Fin n → Fin n),
      LinearIndependent ℂ v ∧ IsSelfConjugateInvolution π lam v ∧
      ∀ i, v i ∈ Submodule.map (X.map Complex.ofReal).mulVecLin
        (LinearMap.ker (lam i • X.map Complex.ofReal - XPlus.map Complex.ofReal).mulVecLin)) := by
  constructor
  · rintro ⟨F, v, hv, hFv⟩
    obtain ⟨v', π, hv'_lin, hinv, hv'_eig⟩ := exists_tupleConjugate_eigenbasis_of_real (Q := Unit)
      (fun _ ↦ A + B * F) (fun i _ ↦ lam i) v hv (fun i _ ↦ hFv i)
    rcases (isTupleConjugateInvolution_iff π (fun i _ ↦ lam i) v').mp hinv with ⟨hπ, hl, hv'⟩
    exact ⟨v', π, hv'_lin, (isSelfConjugateInvolution_iff π lam v').mpr ⟨hπ, fun i ↦ hl i (), hv'⟩,
      moore_dd_necessary_mem_image hDyn hRank ⟨F, fun i ↦ hv'_eig i ()⟩⟩
  · rintro ⟨v, π, hv, hinv, hmem⟩
    obtain ⟨F, hF⟩ := moore_dd_sufficient hDyn hv hinv hmem; exact ⟨F, v, hv, fun i ↦ (hF i).1⟩

/-- **Counterexample to unguarded column-lift formula (`cor:fixed_poles_informativity`,
`eq:column_lifts`, `eq:F_data`)**: without conjugation compatibility on `g_{q,i}`, for
`n = 1, m = 2, T = 3`, `A = 0`, `B = [1, 0]`, `λ = 0`, `v₀ = [1]`, and `g₀ = [1, i, 0]ᵀ`, all
hypotheses of `eq:column_lifts` hold yet `(U [g₀] [v₀]⁻¹) 1 0 = i` has nonzero imaginary part. -/
theorem counterexample_moore_dd_explicit_formula_nonreal :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ)
      (u : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 1 → ℝ)
      (lam : Fin 1 → ℂ) (v : Fin 1 → Fin 1 → ℂ) (g : Fin 1 → Fin 3 → ℂ),
      (∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ u k) ∧ IsFullRowRankData (dataX x 3) (dataU u 3) ∧
      LinearIndependent ℂ v ∧ IsSelfConjugateInvolution id lam v ∧
      (∀ i, (lam i • (dataX x 3).map Complex.ofReal -
        (dataXPlus x 3).map Complex.ofReal) *ᵥ g i = 0) ∧
      (∀ i, (dataX x 3).map Complex.ofReal *ᵥ g i = v i) ∧
      (((dataU u 3).map Complex.ofReal * vecCols g * (vecCols v)⁻¹) 1 0).im ≠ 0 := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 0; let B : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]
  let u : ℕ → Fin 2 → ℝ := fun k ↦ match k with
    | 0 => ![0, 0] | 1 => ![0, 1] | 2 => ![1, 0] | _ + 3 => 0
  let x : ℕ → Fin 1 → ℝ := fun k ↦ match k with
    | 0 => ![1] | 1 => ![0] | 2 => ![0] | 3 => ![1] | _ + 4 => 0
  let lam : Fin 1 → ℂ := 0; let v : Fin 1 → Fin 1 → ℂ := fun _ ↦ ![1]
  let g : Fin 1 → Fin 3 → ℂ := fun _ ↦ ![1, Complex.I, 0]
  refine ⟨A, B, u, x, lam, v, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; rcases k with _ | _ | _ | _ | k <;> ext r <;> fin_cases r <;> simp [A, B, u, x]
  · rw [isFullRowRankData_iff]
    have hinj : Function.Injective (Matrix.fromRows (dataX x 3) (dataU u 3)).vecMul :=
      fun w₁ w₂ hw ↦ by
        have h0 := congr_fun hw 0; have h1 := congr_fun hw 1; have h2 := congr_fun hw 2
        simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one,
          Fin.sum_univ_two, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr, dataX_apply,
          dataU_apply, x, u, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] at h0 h1 h2
        norm_num at h0 h1 h2; ext (r | r) <;> fin_cases r <;> assumption
    simpa only [Fintype.card_sum, Fintype.card_fin] using
      (Matrix.rank_eq_card_iff_vecMul_injective _).mpr hinj
  · rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i; simpa [v] using congr_fun hc 0
  · rw [isSelfConjugateInvolution_iff]
    exact ⟨fun _ ↦ rfl, fun _ ↦ by simp [lam], fun _ ↦ by ext r; fin_cases r; simp [v]⟩
  · intro i; ext r; fin_cases r; simp [lam, x, g, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · intro i; ext r; fin_cases r; simp [x, g, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · have hV : vecCols v = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext r c; fin_cases r; fin_cases c; simp [v]
    have hinv1 : (1 : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ = 1 := by
      rw [← Matrix.one_mul (1 : Matrix (Fin 1) (Fin 1) ℂ)⁻¹, Matrix.mul_nonsing_inv _ (by simp)]
    rw [hV, hinv1, Matrix.mul_one]; simp [u, g, Matrix.mul_apply, Fin.sum_univ_three]

end DataDrivenMoore

/-! ### Section 2: Data informativity (`thm:informativity_rectification`,
`cor:fixed_poles_informativity`, necessary rank condition) -/

section DataInformativity

variable {Q : Type*} {n m : ℕ} {T : Q → ℕ}
variable {X : (q : Q) → Matrix (Fin n) (Fin (T q)) ℝ}
variable {U : (q : Q) → Matrix (Fin m) (Fin (T q)) ℝ}
variable {XPlus : (q : Q) → Matrix (Fin n) (Fin (T q)) ℝ}

private theorem explicit_feedback_core
    {lam : Fin n → Q → ℂ} {π : Fin n → Fin n}
    {V : Matrix (Fin n) (Fin n) ℂ} {G : ∀ q, Matrix (Fin (T q)) (Fin n) ℂ}
    (hV : IsUnit V) (hinv : IsTupleConjugateInvolution π lam (fun i ↦ V.col i))
    (hUG_conj : ∀ q i,
      (U q).map Complex.ofReal *ᵥ (G q).col (π i) =
        star ((U q).map Complex.ofReal *ᵥ (G q).col i))
    (hXG : ∀ q, (X q).map Complex.ofReal * G q = V)
    (hXPlusG : ∀ q, (XPlus q).map Complex.ofReal * G q = V * Matrix.diagonal (fun i ↦ lam i q)) :
    (∀ q, (((U q).map Complex.ofReal * G q * V⁻¹).map Complex.re).map Complex.ofReal =
        (U q).map Complex.ofReal * G q * V⁻¹) ∧
      (∀ q, (((U q).map Complex.ofReal * G q * V⁻¹).map Complex.re).map Complex.ofReal * V =
        (U q).map Complex.ofReal * G q) ∧
      (∀ (q : Q) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
        (A, B) ∈ consistentSet (X q) (U q) (XPlus q) →
          ((A + B * ((U q).map Complex.ofReal * G q * V⁻¹).map Complex.re).map Complex.ofReal) *
              V = V * Matrix.diagonal (fun i ↦ lam i q) ∧
            (A + B * ((U q).map Complex.ofReal * G q * V⁻¹).map Complex.re).map Complex.ofReal =
              V * Matrix.diagonal (fun i ↦ lam i q) * V⁻¹) := by
  let F_ℂ : Q → Matrix (Fin m) (Fin n) ℂ := fun q ↦ (U q).map Complex.ofReal * G q * V⁻¹
  let F : Q → Matrix (Fin m) (Fin n) ℝ := fun q ↦ (F_ℂ q).map Complex.re
  change (∀ q, (F q).map Complex.ofReal = F_ℂ q) ∧
    (∀ q, (F q).map Complex.ofReal * V = (U q).map Complex.ofReal * G q) ∧
    (∀ (q : Q) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
      (A, B) ∈ consistentSet (X q) (U q) (XPlus q) →
        ((A + B * F q).map Complex.ofReal) * V = V * Matrix.diagonal (fun i ↦ lam i q) ∧
          (A + B * F q).map Complex.ofReal = V * Matrix.diagonal (fun i ↦ lam i q) * V⁻¹)
  rcases (isTupleConjugateInvolution_iff π lam (fun i ↦ V.col i)).mp hinv with ⟨hπ, _, hV_conj⟩
  have hVcols : vecCols (fun i ↦ V.col i) = V := vecCols_col_eq V
  have hv_lin : LinearIndependent ℂ (fun i ↦ V.col i) :=
    (isUnit_vecCols_iff_linearIndependent (fun i ↦ V.col i)).mp (by rwa [hVcols])
  have hVdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  have hF_spec : ∀ q, (F q).map Complex.ofReal = F_ℂ q ∧
      (F q).map Complex.ofReal * V = (U q).map Complex.ofReal * G q := fun q ↦ by
    let z : Fin n → Fin m → ℂ := fun i ↦ (U q).map Complex.ofReal *ᵥ (G q).col i
    have hz_cols : vecCols z = (U q).map Complex.ofReal * G q := by
      have h1 := vecCols_mulVec_eq ((U q).map Complex.ofReal) (fun i ↦ (G q).col i)
      rwa [vecCols_col_eq] at h1
    have hspec := realPart_mul_vecCols_inv_spec hv_lin z π hπ hV_conj (hUG_conj q)
    have hF_eq : F_ℂ q = vecCols z * (vecCols (fun i ↦ V.col i))⁻¹ := by
      simp only [F_ℂ, hz_cols, hVcols]
    exact ⟨by simpa [F, hF_eq] using hspec.1, by simpa [F, hF_eq, hVcols, hz_cols] using hspec.2.1⟩
  refine ⟨fun q ↦ (hF_spec q).1, fun q ↦ (hF_spec q).2, fun q A B hAB ↦ ?_⟩
  have hDyn : XPlus q = A * X q + B * U q := (mem_consistentSet_iff _ _ _ _ _).mp hAB
  have hmul : ((A + B * F q).map Complex.ofReal) * V = V * Matrix.diagonal (fun i ↦ lam i q) := by
    calc ((A + B * F q).map Complex.ofReal) * V
        = A.map Complex.ofReal * V + B.map Complex.ofReal * ((F q).map Complex.ofReal * V) := by
          rw [map_ofReal_add, map_ofReal_mul, Matrix.add_mul, Matrix.mul_assoc]
      _ = A.map Complex.ofReal * ((X q).map Complex.ofReal * G q) +
            B.map Complex.ofReal * ((U q).map Complex.ofReal * G q) := by
          rw [(hF_spec q).2, hXG q]
      _ = (A * X q + B * U q).map Complex.ofReal * G q := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_ofReal_mul, ← map_ofReal_mul,
            ← Matrix.add_mul, ← map_ofReal_add]
      _ = V * Matrix.diagonal (fun i ↦ lam i q) := by rw [← hDyn, hXPlusG q]
  exact ⟨hmul, by
    calc (A + B * F q).map Complex.ofReal
        = ((A + B * F q).map Complex.ofReal * V) * V⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv V hVdet, Matrix.mul_one]
      _ = V * Matrix.diagonal (fun i ↦ lam i q) * V⁻¹ := by rw [hmul]⟩

/-- **Explicit feedback formula for data informativity (`thm:informativity_rectification`,
Equation `eq:F_data`)**: given nonsingular conjugation-compatible `V` and conjugation-compatible
`G_q` satisfying `X_q G_q = V` and `X_q^+ G_q = V Λ_q`, the matrix `F_ℂ q = U_q G_q V⁻¹` is purely
real and its real part `F q` satisfies `(A + B F_q) V = V Λ_q` and `A + B F_q = V Λ_q V⁻¹` for
every `(A, B) ∈ Σ_q(D_q)` and every mode `q`. -/
theorem informativity_explicit_feedback
    {lam : Fin n → Q → ℂ} {π : Fin n → Fin n}
    {V : Matrix (Fin n) (Fin n) ℂ} {G : ∀ q, Matrix (Fin (T q)) (Fin n) ℂ}
    (hV : IsUnit V) (hinv : IsTupleConjugateInvolution π lam (fun i ↦ V.col i))
    (hG_conj : ∀ q, IsConjugationCompatible π (G q))
    (hXG : ∀ q, (X q).map Complex.ofReal * G q = V)
    (hXPlusG : ∀ q, (XPlus q).map Complex.ofReal * G q = V * Matrix.diagonal (fun i ↦ lam i q)) :
    let F_ℂ : Q → Matrix (Fin m) (Fin n) ℂ := fun q ↦ (U q).map Complex.ofReal * G q * V⁻¹
    let F : Q → Matrix (Fin m) (Fin n) ℝ := fun q ↦ (F_ℂ q).map Complex.re
    (∀ q, (F q).map Complex.ofReal = F_ℂ q) ∧
      (∀ q, (F q).map Complex.ofReal * V = (U q).map Complex.ofReal * G q) ∧
      (∀ (q : Q) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
        (A, B) ∈ consistentSet (X q) (U q) (XPlus q) →
          ((A + B * F q).map Complex.ofReal) * V = V * Matrix.diagonal (fun i ↦ lam i q) ∧
            (A + B * F q).map Complex.ofReal = V * Matrix.diagonal (fun i ↦ lam i q) * V⁻¹) :=
  explicit_feedback_core hV hinv
    (fun q i ↦ by
      rw [((isConjugationCompatible_iff π (G q)).mp (hG_conj q)).2 i, ← map_star_mulVec_ofReal])
    hXG hXPlusG

/-- **Theorem `thm:informativity_rectification`**: assuming `Σ_q(D_q)` is nonempty for every mode
`q`, the data are informative for feedback rectification with `{Λ_q}` if and only if there exist a
nonsingular conjugation-compatible matrix `V ∈ ℂ^{n × n}` and conjugation-compatible matrices
`G_q ∈ ℂ^{T_q × n}` such that `X_q G_q = V` and `X_q^+ G_q = V Λ_q` for all `q`. -/
theorem informativity_rectification_iff {lam : Fin n → Q → ℂ}
    (hCons : ∀ q, (consistentSet (X q) (U q) (XPlus q)).Nonempty) :
    IsInformativeForRectification X U XPlus lam ↔
      ∃ (π : Fin n → Fin n) (V : Matrix (Fin n) (Fin n) ℂ)
        (G : ∀ q, Matrix (Fin (T q)) (Fin n) ℂ),
        IsUnit V ∧ IsTupleConjugateInvolution π lam (fun i ↦ V.col i) ∧
        (∀ q, IsConjugationCompatible π (G q)) ∧
        (∀ q, (X q).map Complex.ofReal * G q = V) ∧
        (∀ q, (XPlus q).map Complex.ofReal * G q = V * Matrix.diagonal (fun i ↦ lam i q)) := by
  constructor
  · intro hInf
    rw [isInformativeForRectification_def] at hInf
    rcases hInf with ⟨π, V, F, hV, hinv, hRect⟩
    have hVdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
    have hH : ∀ q : Q, ∃ H : Matrix (Fin (T q)) (Fin n) ℝ,
        X q * H = 1 ∧ U q * H = F q := fun q ↦ by
      rcases hCons q with ⟨⟨A₀, B₀⟩, hAB₀⟩
      by_cases hn : n = 0
      · subst hn; refine ⟨0, ?_, ?_⟩ <;> ext r c <;> exact Fin.elim0 c
      · let r₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
        have himp : ∀ y : Fin n ⊕ Fin m → ℝ,
            y ᵥ* Matrix.fromRows (X q) (U q) = 0 →
              y ᵥ* Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℝ) (F q) = 0 := fun y hy ↦ by
          let ΔA : Matrix (Fin n) (Fin n) ℝ :=
            Matrix.of fun r c ↦ if r = r₀ then y (Sum.inl c) else 0
          let ΔB : Matrix (Fin n) (Fin m) ℝ :=
            Matrix.of fun r c ↦ if r = r₀ then y (Sum.inr c) else 0
          have hmem' := consistent_perturb_of_vecMul_eq_zero hAB₀ r₀ hy
          have hSame : ((A₀ + ΔA + (B₀ + ΔB) * F q).map Complex.ofReal) =
              ((A₀ + B₀ * F q).map Complex.ofReal) := by
            have h1 := congr_arg (· * V⁻¹)
              ((hRect q (A₀ + ΔA) (B₀ + ΔB) hmem').trans (hRect q A₀ B₀ hAB₀).symm)
            simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv V hVdet, Matrix.mul_one] using h1
          have hΔF : ΔA + ΔB * F q = 0 := by
            rw [Matrix.add_mul] at hSame; ext r c
            have hrc := congr_arg Complex.re (congr_fun (congr_fun hSame r) c)
            simp only [Matrix.map_apply, Matrix.add_apply, Matrix.zero_apply,
              Complex.ofReal_re] at hrc ⊢
            linarith
          ext c
          simpa [ΔA, ΔB, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Matrix.fromRows_apply_inl,
            Matrix.fromRows_apply_inr, Matrix.one_apply, Matrix.mul_apply] using
            congr_fun (congr_fun hΔF r₀) c
        obtain ⟨H, hH_eq⟩ := exists_mul_eq_of_vecMul_eq_zero_imp (Matrix.fromRows (X q) (U q))
          (Matrix.fromRows (1 : Matrix (Fin n) (Fin n) ℝ) (F q)) himp
        exact ⟨H,
          by ext r c; simpa [Matrix.mul_apply, Matrix.fromRows_apply_inl] using
            congr_fun (congr_fun hH_eq (Sum.inl r)) c,
          by ext r c; simpa [Matrix.mul_apply, Matrix.fromRows_apply_inr] using
            congr_fun (congr_fun hH_eq (Sum.inr r)) c⟩
    choose H hXH hUH using hH
    let G : ∀ q, Matrix (Fin (T q)) (Fin n) ℂ := fun q ↦ (H q).map Complex.ofReal * V
    rcases (isTupleConjugateInvolution_iff π lam (fun i ↦ V.col i)).mp hinv with ⟨hπ, _, hV_conj⟩
    refine ⟨π, V, G, hV, hinv, fun q ↦ (isConjugationCompatible_iff π _).mpr ⟨hπ, fun i ↦ ?_⟩,
      fun q ↦ by simp only [G, ← Matrix.mul_assoc, ← map_ofReal_mul, hXH q, map_ofReal_one,
        Matrix.one_mul],
      fun q ↦ ?_⟩
    · have hcol : ∀ k, (G q).col k = (H q).map Complex.ofReal *ᵥ V.col k := fun k ↦ by
        ext t; simp [G, Matrix.col_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [hcol (π i), hcol i, hV_conj i, ← map_star_mulVec_ofReal]
    · rcases hCons q with ⟨⟨A₀, B₀⟩, hAB₀⟩
      calc (XPlus q).map Complex.ofReal * G q
          = ((A₀ * X q + B₀ * U q) * H q).map Complex.ofReal * V := by
            simp only [G, (mem_consistentSet_iff _ _ _ _ _).mp hAB₀, ← Matrix.mul_assoc,
              ← map_ofReal_mul]
        _ = (A₀ + B₀ * F q).map Complex.ofReal * V := by
            rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hXH q, hUH q, Matrix.mul_one]
        _ = V * Matrix.diagonal (fun i ↦ lam i q) := hRect q A₀ B₀ hAB₀
  · rintro ⟨π, V, G, hV, hinv, hG_conj, hXG, hXPlusG⟩
    have hfb := informativity_explicit_feedback (U := U) hV hinv hG_conj hXG hXPlusG
    rw [isInformativeForRectification_def]
    exact ⟨π, V, fun q ↦ ((U q).map Complex.ofReal * G q * V⁻¹).map Complex.re,
      hV, hinv, fun q A B hAB ↦ (hfb.2.2 q A B hAB).1⟩

/-- Given tuple-conjugate vectors `v_i ∈ E^D(λ_i)`, there exist conjugation-compatible lift
matrices `G_q ∈ ℂ^{T_q × n}` such that `X_q G_q = [v₁ … vₙ]` and `X_q^+ G_q = [v₁ … vₙ] Λ_q`. -/
theorem exists_conjugate_dataEigenspace_witness
    {lam : Fin n → Q → ℂ} {v : Fin n → Fin n → ℂ} {π : Fin n → Fin n}
    (hinv : IsTupleConjugateInvolution π lam v)
    (hmem : ∀ i, v i ∈ dataEigenspace X XPlus (lam i)) :
    ∃ G : ∀ q, Matrix (Fin (T q)) (Fin n) ℂ,
      (∀ q, IsConjugationCompatible π (G q)) ∧
      (∀ q, (X q).map Complex.ofReal * G q = vecCols v) ∧
      (∀ q, (XPlus q).map Complex.ofReal * G q =
        vecCols v * Matrix.diagonal (fun i ↦ lam i q)) := by
  classical
  rcases (isTupleConjugateInvolution_iff π lam v).mp hinv with ⟨hπ, hlam_conj, hv_conj⟩
  have hmode : ∀ q : Q, ∃ g : Fin n → Fin (T q) → ℂ,
      (∀ i, (lam i q • (X q).map Complex.ofReal - (XPlus q).map Complex.ofReal) *ᵥ g i = 0) ∧
      (∀ i, (X q).map Complex.ofReal *ᵥ g i = v i) ∧ (∀ i, g (π i) = star (g i)) := fun q ↦
    exists_conjugate_data_witness
      ((isSelfConjugateInvolution_iff π (fun i ↦ lam i q) v).mpr
        ⟨hπ, fun i ↦ hlam_conj i q, hv_conj⟩) fun i ↦ by
      rw [mem_data_image_ker_iff]
      exact (mem_dataEigenspaceMode_iff_sub (X q) (XPlus q) (lam i q) (v i)).mp
        ((mem_dataEigenspace_iff X XPlus (lam i) (v i)).mp (hmem i) q)
  choose g hg_ker hg_X hg_conj using hmode
  refine ⟨fun q ↦ vecCols (g q), fun q ↦ (isConjugationCompatible_iff π _).mpr
      ⟨hπ, fun i ↦ by simpa [vecCols_col] using hg_conj q i⟩, fun q ↦ by
        rw [← vecCols_mulVec_eq]; ext r i; simpa [vecCols_apply] using congr_fun (hg_X q i) r,
    fun q ↦ ?_⟩
  ext r i
  have hk := hg_ker q i; rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hg_X q i] at hk
  have hlhs : (((XPlus q).map Complex.ofReal) * vecCols (g q)).col i = lam i q • v i := by
    rw [mul_vecCols_col, (sub_eq_zero.mp hk).symm]
  simpa [Matrix.col_apply] using
    congr_fun (hlhs.trans (vecCols_mul_diagonal_col v (fun j ↦ lam j q) i).symm) r

/-- **Corollary `cor:fixed_poles_informativity`**: assuming `Σ_q(D_q) ≠ ∅` for all `q`, the data
are informative for feedback rectification with `{Λ_q}` if and only if there exist linearly
independent, conjugation-compatible vectors `v_i ∈ E^D(λ_i)` for all `i`. -/
theorem fixed_poles_informativity_iff {lam : Fin n → Q → ℂ}
    (hCons : ∀ q, (consistentSet (X q) (U q) (XPlus q)).Nonempty) :
    IsInformativeForRectification X U XPlus lam ↔
      ∃ (π : Fin n → Fin n) (v : Fin n → Fin n → ℂ),
        LinearIndependent ℂ v ∧ IsTupleConjugateInvolution π lam v ∧
        ∀ i, v i ∈ dataEigenspace X XPlus (lam i) := by
  rw [informativity_rectification_iff hCons]; constructor
  · rintro ⟨π, V, G, hV, hinv, _, hXG, hXPlusG⟩
    refine ⟨π, fun i ↦ V.col i,
      (isUnit_vecCols_iff_linearIndependent _).mp (by rwa [vecCols_col_eq]), hinv, fun i ↦ ?_⟩
    rw [mem_dataEigenspace_iff]; intro q; rw [mem_dataEigenspaceMode_iff]
    have hXcol : (X q).map Complex.ofReal *ᵥ (G q).col i = V.col i := by
      have h1 : ((X q).map Complex.ofReal * G q).col i = V.col i := by rw [hXG q]
      simpa [← mul_vecCols_col, vecCols_col_eq] using h1
    have hXPcol : (XPlus q).map Complex.ofReal *ᵥ (G q).col i = lam i q • V.col i := by
      have h1 : ((XPlus q).map Complex.ofReal * G q).col i =
          (V * Matrix.diagonal (fun j ↦ lam j q)).col i := by rw [hXPlusG q]
      rw [← vecCols_col_eq (G q), mul_vecCols_col] at h1
      rw [← vecCols_col_eq V, vecCols_mul_diagonal_col] at h1; exact h1
    exact ⟨(G q).col i, by rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hXPcol, hXcol, sub_self],
      hXcol⟩
  · rintro ⟨π, v, hv, hinv, hmem⟩
    obtain ⟨G, hG_conj, hXG, hXPlusG⟩ := exists_conjugate_dataEigenspace_witness hinv hmem
    exact ⟨π, vecCols v, G, (isUnit_vecCols_iff_linearIndependent v).mpr hv,
      by simpa [vecCols_col] using hinv, hG_conj, hXG, hXPlusG⟩

/-- **Repaired explicit feedback formula for Corollary `cor:fixed_poles_informativity`
(`eq:column_lifts`, `eq:F_data`)**: if column lifts `g_{q,i}` satisfy `X_q g_{q,i} = v_i`,
`(X_q^+ - λ_{q,i} X_q) g_{q,i} = 0`, and input-conjugacy `U_q g_{q,π(i)} = conj(U_q g_{q,i})`,
then `F_ℂ q = U_q G_q V⁻¹` is purely real and rectifies every consistent `(A, B) ∈ Σ_q(D_q)`. -/
theorem fixed_poles_informativity_explicit_feedback
    {lam : Fin n → Q → ℂ} {v : Fin n → Fin n → ℂ} {π : Fin n → Fin n}
    (hv : LinearIndependent ℂ v) (hinv : IsTupleConjugateInvolution π lam v)
    {g : ∀ q, Fin n → Fin (T q) → ℂ}
    (hg_X : ∀ q i, (X q).map Complex.ofReal *ᵥ g q i = v i)
    (hg_ker : ∀ q i,
      ((XPlus q).map Complex.ofReal - lam i q • (X q).map Complex.ofReal) *ᵥ g q i = 0)
    (hg_Uconj : ∀ q i,
      (U q).map Complex.ofReal *ᵥ g q (π i) = star ((U q).map Complex.ofReal *ᵥ g q i)) :
    let V : Matrix (Fin n) (Fin n) ℂ := vecCols v
    let G : ∀ q, Matrix (Fin (T q)) (Fin n) ℂ := fun q ↦ vecCols (g q)
    let F_ℂ : Q → Matrix (Fin m) (Fin n) ℂ := fun q ↦ (U q).map Complex.ofReal * G q * V⁻¹
    let F : Q → Matrix (Fin m) (Fin n) ℝ := fun q ↦ (F_ℂ q).map Complex.re
    (∀ q, (F q).map Complex.ofReal = F_ℂ q) ∧
      (∀ q, (F q).map Complex.ofReal * V = (U q).map Complex.ofReal * G q) ∧
      (∀ (q : Q) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ),
        (A, B) ∈ consistentSet (X q) (U q) (XPlus q) →
          ((A + B * F q).map Complex.ofReal) * V = V * Matrix.diagonal (fun i ↦ lam i q) ∧
            (A + B * F q).map Complex.ofReal = V * Matrix.diagonal (fun i ↦ lam i q) * V⁻¹) := by
  refine explicit_feedback_core ((isUnit_vecCols_iff_linearIndependent v).mpr hv)
    (by simpa [vecCols_col] using hinv) (fun q i ↦ by simpa [vecCols_col] using hg_Uconj q i)
    (fun q ↦ by
      rw [← vecCols_mulVec_eq]; ext r i; simpa [vecCols_apply] using congr_fun (hg_X q i) r)
    (fun q ↦ ?_)
  ext r i
  have hk := hg_ker q i; rw [Matrix.sub_mulVec, Matrix.smul_mulVec, hg_X q i, sub_eq_zero] at hk
  have hlhs : ((XPlus q).map Complex.ofReal * vecCols (g q)).col i = lam i q • v i := by
    rw [mul_vecCols_col, hk]
  simpa [Matrix.col_apply] using
    congr_fun (hlhs.trans (vecCols_mul_diagonal_col v (fun j ↦ lam j q) i).symm) r

/-- **Counterexample directly matching `cor:fixed_poles_informativity` (`eq:column_lifts`,
`eq:F_data`)**: even with nonempty singleton consistency set `Σ_q(D_q)` and linearly independent
conjugation-compatible `v_i ∈ E^D(λ_i)`, arbitrary column lifts `g_{q,i}` without conjugation
compatibility can produce a non-real matrix `U_q G_q V⁻¹`. -/
theorem counterexample_fixed_poles_explicit_formula_nonreal :
    ∃ (X : Unit → Matrix (Fin 1) (Fin 3) ℝ) (U : Unit → Matrix (Fin 2) (Fin 3) ℝ)
      (XPlus : Unit → Matrix (Fin 1) (Fin 3) ℝ)
      (lam : Fin 1 → Unit → ℂ) (v : Fin 1 → Fin 1 → ℂ) (g : Unit → Fin 1 → Fin 3 → ℂ),
      (∀ q, (consistentSet (X q) (U q) (XPlus q)).Nonempty) ∧
      LinearIndependent ℂ v ∧ IsTupleConjugateInvolution id lam v ∧
      (∀ i, v i ∈ dataEigenspace X XPlus (lam i)) ∧
      (∀ q i, (X q).map Complex.ofReal *ᵥ g q i = v i) ∧
      (∀ q i, ((XPlus q).map Complex.ofReal - lam i q • (X q).map Complex.ofReal) *ᵥ g q i = 0) ∧
      (((U ()).map Complex.ofReal * vecCols (g ()) * (vecCols v)⁻¹) 1 0).im ≠ 0 := by
  obtain ⟨A, B, u, x, lam, v, g, hDyn, _, hv, hinv, hg_ker, hg_X, him⟩ :=
    counterexample_moore_dd_explicit_formula_nonreal
  rcases (isSelfConjugateInvolution_iff id lam v).mp hinv with ⟨hπ, hl, hv'⟩
  refine ⟨fun _ ↦ dataX x 3, fun _ ↦ dataU u 3, fun _ ↦ dataXPlus x 3,
    fun i _ ↦ lam i, v, fun _ ↦ g,
    fun _ ↦ ⟨(A, B), (mem_consistentSet_iff _ _ _ _ _).mpr
      (dataXPlus_eq_mul_add_mul A B u x 3 fun k _ ↦ hDyn k)⟩,
    hv, (isTupleConjugateInvolution_iff id _ v).mpr ⟨hπ, fun i _ ↦ hl i, hv'⟩,
    fun i ↦ (mem_dataEigenspace_iff _ _ _ _).mpr fun _ ↦
      (mem_dataEigenspaceMode_iff_sub _ _ _ _).mpr ⟨g i, hg_ker i, hg_X i⟩,
    fun _ ↦ hg_X, fun _ i ↦ by
      rw [show (dataXPlus x 3).map Complex.ofReal - lam i • (dataX x 3).map Complex.ofReal =
        -(lam i • (dataX x 3).map Complex.ofReal - (dataXPlus x 3).map Complex.ofReal) by abel,
        Matrix.neg_mulVec, hg_ker i, neg_zero], him⟩

/-- **Simultaneous feedback synthesis and Schur-stability certification from `(V, G)`**:
given nonsingular conjugation-compatible `V`, conjugation-compatible `G_q` with `X_q G_q = V`,
`X_q^+ G_q = V Λ_q`, and `‖λ_{q,i}‖ < 1`, `F_q = U_q G_q V⁻¹` and `P = Re(V⁻¹ᴴ V⁻¹)` yield
diagonalization, spectral radius `< 1`, a purely real CQLF `P`, and exponential/asymptotic
stability for every consistent `(A_q, B_q) ∈ Σ_q(D_q)`. -/
theorem informativity_explicit_feedback_and_schur_stability [Finite Q]
    {lam : Fin n → Q → ℂ} (hEig : ∀ i q, ‖lam i q‖ < 1) {π : Fin n → Fin n}
    {V : Matrix (Fin n) (Fin n) ℂ} {G : ∀ q, Matrix (Fin (T q)) (Fin n) ℂ}
    (hV : IsUnit V) (hinv : IsTupleConjugateInvolution π lam (fun i ↦ V.col i))
    (hG_conj : ∀ q, IsConjugationCompatible π (G q))
    (hXG : ∀ q, (X q).map Complex.ofReal * G q = V)
    (hXPlusG : ∀ q, (XPlus q).map Complex.ofReal * G q = V * Matrix.diagonal (fun i ↦ lam i q)) :
    let F_ℂ : Q → Matrix (Fin m) (Fin n) ℂ := fun q ↦ (U q).map Complex.ofReal * G q * V⁻¹
    let F : Q → Matrix (Fin m) (Fin n) ℝ := fun q ↦ (F_ℂ q).map Complex.re
    let P : Matrix (Fin n) (Fin n) ℝ := (V⁻¹ᴴ * V⁻¹).map Complex.re
    (∀ q, (F q).map Complex.ofReal = F_ℂ q) ∧ P.map Complex.ofReal = V⁻¹ᴴ * V⁻¹ ∧
      ∀ (A : Q → Matrix (Fin n) (Fin n) ℝ) (B : Q → Matrix (Fin n) (Fin m) ℝ),
        (∀ q, (A q, B q) ∈ consistentSet (X q) (U q) (XPlus q)) →
          (∀ q, V⁻¹ * ((A q + B q * F q).map Complex.ofReal) * V =
            Matrix.diagonal (fun i ↦ lam i q)) ∧
          (∀ q, spectralRadius ℂ ((A q + B q * F q).map Complex.ofReal) < 1) ∧
          IsCQLF (fun q ↦ A q + B q * F q) P ∧ IsExponentiallyStable (fun q ↦ A q + B q * F q) ∧
          IsAsymptoticallyStable (fun q ↦ A q + B q * F q) := by
  intro F_ℂ F P
  have hfb := informativity_explicit_feedback (U := U) hV hinv hG_conj hXG hXPlusG
  have hVdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  rcases (isTupleConjugateInvolution_iff π lam (fun i ↦ V.col i)).mp hinv with ⟨hπ, _, hV_conj⟩
  refine ⟨hfb.1,
    map_ofReal_map_re_inv_conjTranspose_mul_inv_eq_of_col_involution hV ⟨π, hπ, hV_conj⟩,
    fun A B hAB ↦ ?_⟩
  have hdiag : ∀ q, V⁻¹ * ((A q + B q * F q).map Complex.ofReal) * V =
      Matrix.diagonal (fun i ↦ lam i q) := fun q ↦ by
    rw [Matrix.mul_assoc, (hfb.2.2 q (A q) (B q) (hAB q)).1, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul V hVdet, Matrix.one_mul]
  have hCQLF := (isCQLF_of_simultaneous_diagonal_eq hV hdiag (fun q i ↦ hEig i q)).1
  exact ⟨hdiag, fun q ↦ spectralRadius_lt_one_of_diagonal_conj hV (hdiag q) (fun i ↦ hEig i q),
    hCQLF, hCQLF.isExponentiallyStable, hCQLF.isExponentiallyStable.isAsymptoticallyStable⟩

/-- **Feedback reconstruction and Schur-stability certification directly from `dataEigenspace`**:
given linearly independent, conjugation-compatible `v_i ∈ E^D(λ_i)` with `‖λ_{q,i}‖ < 1`, there
exists `F_q` such that `P = Re(V⁻¹ᴴ V⁻¹)` (`V = [v₁ … vₙ]`) is a purely real CQLF certifying
exponential and asymptotic stability for every consistent `(A_q, B_q) ∈ Σ_q(D_q)`. -/
theorem informativity_feedback_and_schur_stability [Finite Q]
    {lam : Fin n → Q → ℂ} (hEig : ∀ i q, ‖lam i q‖ < 1)
    {π : Fin n → Fin n} {v : Fin n → Fin n → ℂ}
    (hV : IsUnit (vecCols v)) (hinv : IsTupleConjugateInvolution π lam v)
    (hmem : ∀ i, v i ∈ dataEigenspace X XPlus (lam i)) :
    let V : Matrix (Fin n) (Fin n) ℂ := vecCols v
    let P : Matrix (Fin n) (Fin n) ℝ := (V⁻¹ᴴ * V⁻¹).map Complex.re
    ∃ F : Q → Matrix (Fin m) (Fin n) ℝ, P.map Complex.ofReal = V⁻¹ᴴ * V⁻¹ ∧
      ∀ (A : Q → Matrix (Fin n) (Fin n) ℝ) (B : Q → Matrix (Fin n) (Fin m) ℝ),
        (∀ q, (A q, B q) ∈ consistentSet (X q) (U q) (XPlus q)) →
          (∀ q, V⁻¹ * ((A q + B q * F q).map Complex.ofReal) * V =
            Matrix.diagonal (fun i ↦ lam i q)) ∧
          (∀ q, spectralRadius ℂ ((A q + B q * F q).map Complex.ofReal) < 1) ∧
          IsCQLF (fun q ↦ A q + B q * F q) P ∧ IsExponentiallyStable (fun q ↦ A q + B q * F q) ∧
          IsAsymptoticallyStable (fun q ↦ A q + B q * F q) := by
  intro V P
  obtain ⟨G, hG_conj, hXG, hXPlusG⟩ := exists_conjugate_dataEigenspace_witness hinv hmem
  have hstab := informativity_explicit_feedback_and_schur_stability (U := U) hEig hV
    (by simpa [V, vecCols_col] using hinv) hG_conj hXG hXPlusG
  exact ⟨fun q ↦ ((U q).map Complex.ofReal * G q * V⁻¹).map Complex.re, hstab.2.1, hstab.2.2⟩

/-- **Necessary rank condition for data informativity (Section 3.1)**: if `Σ_q(D_q) ≠ ∅` for all
`q` and the data are informative for feedback rectification, then `rank X_q = n` for all `q`. -/
theorem rank_X_eq_of_isInformativeForRectification {lam : Fin n → Q → ℂ}
    (hCons : ∀ q, (consistentSet (X q) (U q) (XPlus q)).Nonempty)
    (hInf : IsInformativeForRectification X U XPlus lam) : ∀ q, (X q).rank = n := by
  obtain ⟨π, V, G, hV, _, _, hXG, _⟩ := (informativity_rectification_iff hCons).mp hInf
  have hVdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).mp hV
  intro q
  have hright : (X q).map Complex.ofReal * (G q * V⁻¹) = (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [← Matrix.mul_assoc, hXG q, Matrix.mul_nonsing_inv V hVdet]
  have hge : n ≤ ((X q).map Complex.ofReal).rank := by
    calc n = (1 : Matrix (Fin n) (Fin n) ℂ).rank := by rw [Matrix.rank_one, Fintype.card_fin]
      _ = ((X q).map Complex.ofReal * (G q * V⁻¹)).rank := by rw [hright]
      _ ≤ ((X q).map Complex.ofReal).rank := Matrix.rank_mul_le_left _ _
  exact (Matrix.rank_map (X q) Complex.ofRealHom).symm.trans
    (le_antisymm (Matrix.rank_le_height _) hge)

/-- **Non-degenerate witness of data informativity without full row rank `[X_q; U_q]`**:
for `Q = Fin 2`, `n = 2`, `m = 2`, and `T_q = 2 < 4`, `¬ IsFullRowRankData (X q) (U q)` holds and
each `Σ_q(D_q)` contains distinct systems, yet the data are informative for Schur-stable targets
`λ_0 = (1/2, 1/4)`, `λ_1 = (1/3, 1/5)`. -/
theorem informative_without_fullRowRankData_witness :
    ∃ (X : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (U : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (XPlus : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (lam : Fin 2 → Fin 2 → ℂ),
      (∀ q, (consistentSet (X q) (U q) (XPlus q)).Nonempty) ∧
      (∀ q, ¬ IsFullRowRankData (X q) (U q)) ∧
      (∀ q, ∃ p₁ p₂, p₁ ∈ consistentSet (X q) (U q) (XPlus q) ∧
        p₂ ∈ consistentSet (X q) (U q) (XPlus q) ∧ p₁ ≠ p₂) ∧
      (∀ i q, ‖lam i q‖ < 1) ∧ IsInformativeForRectification X U XPlus lam := by
  let X : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  let U : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun q ↦
    if q = 0 then (1 : Matrix (Fin 2) (Fin 2) ℝ) else !![0, 1; 1, 0]
  let XPlus : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun q ↦
    if q = 0 then !![(1 / 2 : ℝ), 0; 0, (1 / 3 : ℝ)] else !![(1 / 4 : ℝ), 0; 0, (1 / 5 : ℝ)]
  let lam : Fin 2 → Fin 2 → ℂ := fun i q ↦
    if i = 0 then (if q = 0 then (1 / 2 : ℂ) else (1 / 4 : ℂ))
    else (if q = 0 then (1 / 3 : ℂ) else (1 / 5 : ℂ))
  refine ⟨X, U, XPlus, lam,
    fun q ↦ ⟨(XPlus q, 0), by rw [mem_consistentSet_iff]; simp [X]⟩, ?_, ?_,
    fun i q ↦ by fin_cases i <;> fin_cases q <;> norm_num [lam], ?_⟩
  · intro q hfull; rw [isFullRowRankData_iff] at hfull
    have hle := Matrix.rank_le_card_width (Matrix.fromRows (X q) (U q))
    simp only [Fintype.card_fin] at hle; omega
  · intro q
    refine ⟨(XPlus q, 0), (0, XPlus q * U q), by rw [mem_consistentSet_iff]; simp [X], ?_, ?_⟩
    · rw [mem_consistentSet_iff, Matrix.zero_mul, zero_add, Matrix.mul_assoc, show U q * U q = 1 by
        fin_cases q <;> ext r c <;> fin_cases r <;> fin_cases c <;>
          simp [U, Matrix.mul_apply, Fin.sum_univ_two], Matrix.mul_one]
    · intro hEq; have h00 := congr_fun (congr_fun (congr_arg Prod.fst hEq) 0) 0
      fin_cases q <;> norm_num [XPlus] at h00
  · rw [isInformativeForRectification_def]
    refine ⟨id, 1, U, isUnit_one, (isTupleConjugateInvolution_iff id lam _).mpr ⟨fun _ ↦ rfl,
      fun i q ↦ by fin_cases i <;> fin_cases q <;> simp [lam],
      fun i ↦ by ext r; by_cases h : r = i <;> simp [Matrix.col_apply, h]⟩, fun q A B hAB ↦ ?_⟩
    have hDyn : XPlus q = A + B * U q := by simpa [X] using (mem_consistentSet_iff _ _ _ _ _).mp hAB
    rw [Matrix.mul_one, Matrix.one_mul, ← hDyn]
    ext r c; fin_cases q <;> fin_cases r <;> fin_cases c <;> simp [XPlus, lam]

end DataInformativity

/-! ### Section 3: Full-row-rank specialization (`cor:full_rank_rectification`) -/

section FullRowRankSpecialization

variable {Q : Type*} {n m T : ℕ}
variable {X : Matrix (Fin n) (Fin T) ℝ} {U : Matrix (Fin m) (Fin T) ℝ}
variable {XPlus : Matrix (Fin n) (Fin T) ℝ}

/-- **Corollary `cor:full_rank_rectification` (Part (a), forward direction)**:
if `Σ(D) ≠ ∅` and `rank [X; U] = n + m`, then `Σ(D)` is a singleton (for every `n`). -/
theorem existsUnique_consistentSet_of_fullRowRankData
    (hCons : (consistentSet X U XPlus).Nonempty) (hRank : IsFullRowRankData X U) :
    ∃! p, p ∈ consistentSet X U XPlus := by
  have hinj : Function.Injective (Matrix.fromRows X U).vecMul :=
    (Matrix.rank_eq_card_iff_vecMul_injective _).mp <| by
      simpa [Fintype.card_sum, Fintype.card_fin] using (isFullRowRankData_iff X U).mp hRank
  rcases hCons with ⟨⟨A₀, B₀⟩, hAB₀⟩
  refine ⟨(A₀, B₀), hAB₀, fun ⟨A, B⟩ hAB ↦ ?_⟩
  have hrow : ∀ r : Fin n, Sum.elim (A r) (B r) = Sum.elim (A₀ r) (B₀ r) := fun r ↦ hinj <| by
    ext t
    have h10 := (congr_fun (congr_fun ((mem_consistentSet_iff _ _ _ _ _).mp hAB) r) t).symm.trans
      (congr_fun (congr_fun ((mem_consistentSet_iff _ _ _ _ _).mp hAB₀) r) t)
    simpa [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Matrix.fromRows_apply_inl,
      Matrix.fromRows_apply_inr, Matrix.mul_apply] using h10
  exact Prod.ext (by ext r c; simpa using congr_fun (hrow r) (Sum.inl c))
    (by ext r c; simpa using congr_fun (hrow r) (Sum.inr c))

/-- **Corollary `cor:full_rank_rectification` (Part (a), sharp equivalence for `n > 0`)**:
when `n > 0` and `Σ(D) ≠ ∅`, `rank [X; U] = n + m` holds if and only if `Σ(D)` is a singleton. -/
theorem fullRowRankData_iff_existsUnique_consistentSet (hn : 0 < n)
    (hCons : (consistentSet X U XPlus).Nonempty) :
    IsFullRowRankData X U ↔ ∃! p, p ∈ consistentSet X U XPlus := by
  refine ⟨existsUnique_consistentSet_of_fullRowRankData hCons, ?_⟩
  rintro ⟨⟨A₀, B₀⟩, hAB₀, huniq⟩
  rw [isFullRowRankData_iff, show n + m = Fintype.card (Fin n ⊕ Fin m) by
    simp [Fintype.card_sum, Fintype.card_fin], Matrix.rank_eq_card_iff_vecMul_injective]
  by_contra hnotinj; unfold Function.Injective at hnotinj; push Not at hnotinj
  rcases hnotinj with ⟨y₁, y₂, hmul, hne⟩
  let y : Fin n ⊕ Fin m → ℝ := y₁ - y₂
  have hy_mul : y ᵥ* Matrix.fromRows X U = 0 := by rw [Matrix.sub_vecMul, hmul, sub_self]
  let r₀ : Fin n := ⟨0, hn⟩
  let ΔA : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r c ↦ if r = r₀ then y (Sum.inl c) else 0
  let ΔB : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun r c ↦ if r = r₀ then y (Sum.inr c) else 0
  have heq := huniq (A₀ + ΔA, B₀ + ΔB) (consistent_perturb_of_vecMul_eq_zero hAB₀ r₀ hy_mul)
  have hΔA0 : ΔA = 0 := by simpa using congr_arg Prod.fst heq
  have hΔB0 : ΔB = 0 := by simpa using congr_arg Prod.snd heq
  exact sub_ne_zero.mpr hne <| by
    ext (c | c)
    · simpa [ΔA, y] using congr_fun (congr_fun hΔA0 r₀) c
    · simpa [ΔB, y] using congr_fun (congr_fun hΔB0 r₀) c

/-- **Boundary case `n = 0` for `cor:full_rank_rectification` Part (a)**: when `n = 0, m = 1`,
`Σ(D)` is a singleton even though `rank [X; U] = 0 < 1 = n + m`. -/
theorem counterexample_fullRank_iff_n_zero :
    ∃ (X : Matrix (Fin 0) (Fin 1) ℝ) (U : Matrix (Fin 1) (Fin 1) ℝ)
      (XPlus : Matrix (Fin 0) (Fin 1) ℝ),
      (∃! p, p ∈ consistentSet X U XPlus) ∧ ¬ IsFullRowRankData X U := by
  refine ⟨0, 0, 0, ⟨(0, 0), by dsimp only; rw [mem_consistentSet_iff]; ext r; exact Fin.elim0 r,
    fun ⟨_, _⟩ _ ↦ Prod.ext (by ext r; exact Fin.elim0 r) (by ext r; exact Fin.elim0 r)⟩, ?_⟩
  rw [isFullRowRankData_iff, show Matrix.fromRows (0 : Matrix (Fin 0) (Fin 1) ℝ)
    (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 by ext (r | r) c <;> simp, Matrix.rank_zero]; omega

/-- **Corollary `cor:full_rank_rectification` (Part (b), Equation `eq:data_kernel`)**:
under `(A, B) ∈ Σ(D)`, `rank [X; U] = n + m`, and `ker [λ I - A, B] = im [N(λ); M(λ)]`,
we have `E_q^D(λ) = im N_q(λ)`. -/
theorem dataEigenspaceMode_eq_range_kernelParam {p : Type*} [Fintype p]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {N : Matrix (Fin n) p ℂ} {M : Matrix (Fin m) p ℂ} {lam : ℂ}
    (hMem : (A, B) ∈ consistentSet X U XPlus) (hRank : IsFullRowRankData X U)
    (hKP : IsKernelParam A B lam N M) :
    dataEigenspaceMode X XPlus lam = LinearMap.range N.mulVecLin := by
  ext v; rw [mem_dataEigenspaceMode_iff_sub, ← mem_data_image_ker_iff,
    mem_data_image_ker_iff_exists_pencil ((mem_consistentSet_iff _ _ _ _ _).mp hMem) hRank]
  constructor
  · rintro ⟨z, hz⟩
    have hker : Sum.elim v z ∈ LinearMap.range (Matrix.fromRows N M).mulVecLin := by
      rw [← (isKernelParam_iff A B lam N M).mp hKP, LinearMap.mem_ker, Matrix.mulVecLin_apply,
        pencilMatrix_mulVec_sumElim]; exact hz
    rcases LinearMap.mem_range.mp hker with ⟨w, hw⟩
    rw [Matrix.mulVecLin_apply, fromRows_mulVec_eq] at hw
    exact ⟨w, by ext r; simpa using congr_fun hw (Sum.inl r)⟩
  · rintro ⟨w, rfl⟩; refine ⟨M *ᵥ w, ?_⟩
    have hrange : Matrix.fromRows N M *ᵥ w ∈ LinearMap.range (Matrix.fromRows N M).mulVecLin :=
      ⟨w, rfl⟩
    rwa [← (isKernelParam_iff A B lam N M).mp hKP, LinearMap.mem_ker, Matrix.mulVecLin_apply,
      fromRows_mulVec_eq, pencilMatrix_mulVec_sumElim] at hrange

/-- Multi-mode form of Equation `eq:data_kernel`: under per-mode full row rank and kernel
parameterizations, `E^D(λ) = ⋂_q im N_q(λ_q)`. -/
theorem dataEigenspace_eq_iInf_range_kernelParam {T : Q → ℕ} {p : Q → Type*} [∀ q, Fintype (p q)]
    {A : Q → Matrix (Fin n) (Fin n) ℝ} {B : Q → Matrix (Fin n) (Fin m) ℝ}
    {Xq : ∀ q, Matrix (Fin n) (Fin (T q)) ℝ} {Uq : ∀ q, Matrix (Fin m) (Fin (T q)) ℝ}
    {XPlusq : ∀ q, Matrix (Fin n) (Fin (T q)) ℝ}
    {N : ∀ q, Matrix (Fin n) (p q) ℂ} {M : ∀ q, Matrix (Fin m) (p q) ℂ} {lam : Q → ℂ}
    (hMem : ∀ q, (A q, B q) ∈ consistentSet (Xq q) (Uq q) (XPlusq q))
    (hRank : ∀ q, IsFullRowRankData (Xq q) (Uq q))
    (hKP : ∀ q, IsKernelParam (A q) (B q) (lam q) (N q) (M q)) :
    dataEigenspace Xq XPlusq lam = ⨅ q : Q, LinearMap.range (N q).mulVecLin := by
  ext v; simp only [mem_dataEigenspace_iff, Submodule.mem_iInf]
  exact forall_congr' fun q ↦ by
    rw [dataEigenspaceMode_eq_range_kernelParam (hMem q) (hRank q) (hKP q)]

/-- **Corollary `cor:full_rank_rectification` (Part (c))**: under full-row-rank data consistent
with `{(A_q, B_q)}_{q ∈ Q}`, data informativity for feedback rectification with `{Λ_q}` is
equivalent to feedback rectifiability of `{(A_q, B_q)}_{q ∈ Q}` with `{Λ_q}`. -/
theorem isInformativeForRectification_iff_isFeedbackRectifiable {T : Q → ℕ}
    {A : Q → Matrix (Fin n) (Fin n) ℝ} {B : Q → Matrix (Fin n) (Fin m) ℝ}
    {Xq : ∀ q, Matrix (Fin n) (Fin (T q)) ℝ} {Uq : ∀ q, Matrix (Fin m) (Fin (T q)) ℝ}
    {XPlusq : ∀ q, Matrix (Fin n) (Fin (T q)) ℝ} {lam : Fin n → Q → ℂ}
    (hMem : ∀ q, (A q, B q) ∈ consistentSet (Xq q) (Uq q) (XPlusq q))
    (hRank : ∀ q, IsFullRowRankData (Xq q) (Uq q)) :
    IsInformativeForRectification Xq Uq XPlusq lam ↔ IsFeedbackRectifiable A B lam := by
  constructor
  · intro hInf; rw [isInformativeForRectification_def] at hInf
    rcases hInf with ⟨π, V, F, hV, _, hRect⟩; rw [isFeedbackRectifiable_def]
    refine ⟨F, fun i ↦ V.col i,
      (isUnit_vecCols_iff_linearIndependent _).mp (by rwa [vecCols_col_eq]), fun i q ↦ ?_⟩
    have hcol : (((A q + B q * F q).map Complex.ofReal) * V).col i =
        (V * Matrix.diagonal (fun j ↦ lam j q)).col i := by rw [hRect q (A q) (B q) (hMem q)]
    rwa [← vecCols_col_eq V, mul_vecCols_col, vecCols_mul_diagonal_col] at hcol
  · intro hRect; rw [isFeedbackRectifiable_def] at hRect
    rcases hRect with ⟨F, v, hv, hFv⟩
    obtain ⟨v', π, hv'_lin, hinv, hv'_eig⟩ :=
      exists_tupleConjugate_eigenbasis_of_real (fun q ↦ A q + B q * F q) lam v hv hFv
    rw [isInformativeForRectification_def]
    refine ⟨π, vecCols v', F, (isUnit_vecCols_iff_linearIndependent v').mpr hv'_lin,
      by simpa [vecCols_col] using hinv, fun q A' B' hAB' ↦ ?_⟩
    rcases existsUnique_consistentSet_of_fullRowRankData ⟨(A q, B q), hMem q⟩ (hRank q) with
      ⟨_, _, hp₀⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((hp₀ (A', B') hAB').trans (hp₀ (A q, B q) (hMem q)).symm)
    ext r c
    have hcol : (((A q + B q * F q).map Complex.ofReal) * vecCols v').col c =
        (vecCols v' * Matrix.diagonal (fun j ↦ lam j q)).col c := by
      rw [mul_vecCols_col, vecCols_mul_diagonal_col, hv'_eig c q]
    simpa [Matrix.col_apply] using congr_fun hcol r

/-- **Model-based intersection equivalence (`cor:full_rank_rectification`,
Equation `eq:model_based_intersection_recovered`)**: a switched system `{(A_q, B_q)}_{q ∈ Q}` is
feedback rectifiable with `{Λ_q}` if and only if there exist linearly independent,
conjugation-compatible vectors `v_i ∈ ⋂_q im N_q(λ_{q,i})`. -/
theorem isFeedbackRectifiable_iff_exists_common_kerParam
    {A : Q → Matrix (Fin n) (Fin n) ℝ} {B : Q → Matrix (Fin n) (Fin m) ℝ}
    {lam : Fin n → Q → ℂ} {p : Q → Fin n → Type*} [∀ q i, Fintype (p q i)]
    {N : ∀ q i, Matrix (Fin n) (p q i) ℂ} {M : ∀ q i, Matrix (Fin m) (p q i) ℂ}
    (hKP : ∀ q i, IsKernelParam (A q) (B q) (lam i q) (N q i) (M q i)) :
    IsFeedbackRectifiable A B lam ↔
      ∃ (π : Fin n → Fin n) (v : Fin n → Fin n → ℂ),
        LinearIndependent ℂ v ∧ IsTupleConjugateInvolution π lam v ∧
        ∀ i, v i ∈ ⨅ q : Q, LinearMap.range (N q i).mulVecLin := by
  constructor
  · intro hRect; rw [isFeedbackRectifiable_def] at hRect
    rcases hRect with ⟨F, v, hv, hFv⟩
    obtain ⟨v', π, hv'_lin, hinv, hv'_eig⟩ :=
      exists_tupleConjugate_eigenbasis_of_real (fun q ↦ A q + B q * F q) lam v hv hFv
    exact ⟨π, v', hv'_lin, hinv, fun i ↦ (Submodule.mem_iInf _).mpr fun q ↦
      moore_necessary_mem_range (hKP q) ⟨F q, fun j ↦ hv'_eig j q⟩ i⟩
  · rintro ⟨π, v, hv, hinv, hmem⟩
    exact isFeedbackRectifiable_of_common_kerParam hv hinv hKP
      fun i q ↦ (Submodule.mem_iInf _).mp (hmem i) q

end FullRowRankSpecialization

/-! ### Section 4: Left annihilator and reduced data pencil (`lem:reduced_eigenspace`) -/

section ReducedDataPencil

variable {Q : Type*} {n m : ℕ}

/-- Single-mode left-annihilator characterization (`eq:left_annihilator`): if `L = [L₀, L₁]` is a
left annihilator of `[X; X_+]`, then `E_q^D(λ) = ker(L₀ + λ L₁)`. -/
theorem dataEigenspaceMode_eq_ker_leftAnnihilator {T r : ℕ}
    {X XPlus : Matrix (Fin n) (Fin T) ℝ} {L₀ L₁ : Matrix (Fin r) (Fin n) ℝ}
    (hL : IsLeftAnnihilator X XPlus L₀ L₁) (lam : ℂ) :
    dataEigenspaceMode X XPlus lam =
      LinearMap.ker (L₀.map Complex.ofReal + lam • L₁.map Complex.ofReal).mulVecLin := by
  ext v
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact mem_dataEigenspaceMode_iff_leftAnnihilator hL lam v

/-- Combined characterization of fixed-pole data informativity in terms of the reduced data pencil
`Φ(λ)` (`cor:fixed_poles_informativity` + `lem:reduced_eigenspace`). -/
theorem fixed_poles_informativity_iff_reducedDataPencil {T r : Q → ℕ}
    {X : ∀ q, Matrix (Fin n) (Fin (T q)) ℝ} {U : ∀ q, Matrix (Fin m) (Fin (T q)) ℝ}
    {XPlus : ∀ q, Matrix (Fin n) (Fin (T q)) ℝ}
    {L₀ L₁ : ∀ q, Matrix (Fin (r q)) (Fin n) ℝ} {lam : Fin n → Q → ℂ}
    (hCons : ∀ q, (consistentSet (X q) (U q) (XPlus q)).Nonempty)
    (hL : ∀ q, IsLeftAnnihilator (X q) (XPlus q) (L₀ q) (L₁ q)) :
    IsInformativeForRectification X U XPlus lam ↔
      ∃ (π : Fin n → Fin n) (v : Fin n → Fin n → ℂ),
        LinearIndependent ℂ v ∧ IsTupleConjugateInvolution π lam v ∧
        ∀ i, reducedDataPencil L₀ L₁ (lam i) *ᵥ v i = 0 := by
  rw [fixed_poles_informativity_iff hCons]
  refine exists_congr fun π ↦ exists_congr fun v ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [dataEigenspace_eq_ker_reducedDataPencil hL (lam i), LinearMap.mem_ker, Matrix.mulVecLin_apply]

end ReducedDataPencil

end Papers.arxiv_2607_19578
