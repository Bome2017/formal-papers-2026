module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stuart Hadfield, "No Free Compression in
   Quantum Relaxations for Optimization", arXiv:2608.25151, https://arxiv.org/abs/2608.25151.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25151.GaussianCompleteness
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Tournament Skew-Spectral Bound and Uniqueness (Deng et al. 2018)

This module formalizes skew-adjacency tournament matrices $T_x$, switching/relabeling
equivalence, the exact Fourier diagonalization of the transitive tournament $T_{\mathrm{tr}}$,
and a self-contained proof under standard Lean axioms of the sharp tournament skew-spectral
bound $\|T_x\|_{\mathrm{op}} \le \cot(\pi / (2d))$ with equality iff $T_x$ is switching- and
relabeling-equivalent to $T_{\mathrm{tr}}$ (Deng et al. 2018; Eq. (7) and Eq. (S6)–(S8) of
Stuart Hadfield, *"No Free Compression in Quantum Relaxations for Optimization"*,
`arXiv:2608.25151`).

## Main definitions

* `UpperPair`: index type `{ p : Fin d × Fin d // p.1 < p.2 }` of unordered pairs $a < b$.
* `signVal`, `tournamentMatrix`, `transitiveTournament`: $\pm 1$ sign patterns and skew-adjacency
  tournament matrices $T_x$ (Eq. (S6)).
* `IsSwitchingRelabelingEquiv`: equivalence of tournament matrices under vertex switching
  ($T \mapsto D T D$) and relabeling ($T \mapsto P T P^T$).
* `fourierVec`: antiperiodic Fourier eigenvectors of $-i T_{\mathrm{tr}}$.

## Main results

* `transitiveTournament_opNorm`: $\|T_{\mathrm{tr}}\|_{\mathrm{op}} = \cot(\pi / (2d))$.
* `tournament_opNorm_le_cot_and_eq_iff`: sharp tournament skew-spectral bound
  $\|T_x\|_{\mathrm{op}} \le \cot(\pi / (2d))$ with equality iff $T_x$ is switching- and
  relabeling-equivalent to $T_{\mathrm{tr}}$.
-/

public section

namespace Papers.arxiv_2608_25151

open Matrix Finset Cslib.Quantum
open scoped Matrix.Norms.L2Operator ComplexOrder

/-! ### Sign patterns, tournament skew-adjacency matrices, and switching/relabeling -/

/-- The finite set of ordered pairs $(a, b)$ with $a < b$ in $\mathrm{Fin}\, d$. -/
abbrev UpperPair (d : ℕ) := { p : Fin d × Fin d // p.1 < p.2 }

/-- Map a Boolean bit to a sign in $\{\pm 1\}$ (`false ↦ +1`, `true ↦ -1`). -/
@[expose] def signVal (b : Bool) : ℝ := if b then -1 else 1

@[simp]
theorem signVal_false : signVal false = 1 := rfl

@[simp]
theorem signVal_true : signVal true = -1 := rfl

theorem signVal_sq (b : Bool) : signVal b ^ 2 = 1 := by cases b <;> norm_num [signVal]

theorem signVal_mul_self (b : Bool) : signVal b * signVal b = 1 := by cases b <;> norm_num [signVal]

theorem abs_signVal (b : Bool) : |signVal b| = 1 := by cases b <;> norm_num [signVal]

theorem signVal_le_one (b : Bool) : signVal b ≤ 1 := by cases b <;> norm_num [signVal]

/-- The all-`+1` transitive target sign pattern $x_{ab} = +1$ for all $a < b$. -/
@[expose] def transitivePattern (d : ℕ) : UpperPair d → Bool :=
  fun p => !decide (p.1.1 < p.1.2)

@[simp]
theorem transitivePattern_apply {d : ℕ} (p : UpperPair d) : transitivePattern d p = false := by
  simp [transitivePattern, p.2]

/-- The skew-symmetric tournament matrix $T_x \in \mathbb{R}^{d \times d}$ associated with a target
sign pattern $x = (x_{ab})_{a < b}$ (Eq. (S6)). -/
@[expose] def tournamentMatrix {d : ℕ} (x : UpperPair d → Bool) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b =>
    if h : a < b then signVal (x ⟨(a, b), h⟩)
    else if h' : b < a then -signVal (x ⟨(b, a), h'⟩)
    else 0

/-- The transitive tournament skew-adjacency matrix $T_{\mathrm{tr}}$ ($+1$ above diagonal,
$-1$ below diagonal, $0$ on diagonal). -/
@[expose] def transitiveTournament (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  tournamentMatrix (transitivePattern d)

theorem tournamentMatrix_apply_of_lt {d : ℕ} (x : UpperPair d → Bool) {a b : Fin d} (h : a < b) :
    tournamentMatrix x a b = signVal (x ⟨(a, b), h⟩) := by
  simp only [tournamentMatrix, of_apply, h, ↓reduceDIte]

theorem tournamentMatrix_apply_of_gt {d : ℕ} (x : UpperPair d → Bool) {a b : Fin d} (h : b < a) :
    tournamentMatrix x a b = -signVal (x ⟨(b, a), h⟩) := by
  have h1 : ¬ a < b := not_lt.mpr h.le
  simp only [tournamentMatrix, of_apply, h1, h, ↓reduceDIte]

theorem tournamentMatrix_diag {d : ℕ} (x : UpperPair d → Bool) (a : Fin d) :
    tournamentMatrix x a a = 0 := by
  have h1 : ¬ a < a := lt_irrefl a
  simp only [tournamentMatrix, of_apply, h1, ↓reduceDIte]

theorem tournamentMatrix_transpose {d : ℕ} (x : UpperPair d → Bool) :
    (tournamentMatrix x)ᵀ = -tournamentMatrix x := by
  ext a b
  rw [transpose_apply, Matrix.neg_apply]
  rcases lt_trichotomy a b with h | rfl | h
  · rw [tournamentMatrix_apply_of_gt x h, tournamentMatrix_apply_of_lt x h]
  · rw [tournamentMatrix_diag, neg_zero]
  · rw [tournamentMatrix_apply_of_lt x h, tournamentMatrix_apply_of_gt x h, neg_neg]

theorem tournamentMatrix_ne_zero {d : ℕ} (hd : 2 ≤ d) (x : UpperPair d → Bool) :
    tournamentMatrix x ≠ 0 := by
  intro h0
  have hlt : (⟨0, by omega⟩ : Fin d) < ⟨1, by omega⟩ := by
    change (0 : ℕ) < 1; norm_num
  have hval := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨1, by omega⟩
  rw [tournamentMatrix_apply_of_lt x hlt, Matrix.zero_apply] at hval
  have habs := abs_signVal (x ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), hlt⟩)
  rw [hval, abs_zero] at habs
  norm_num at habs

/-- Diagonal $\pm 1$ vertex-switching matrix $D_s = \mathrm{diag}(s_1, \dots, s_d)$. -/
@[expose] def switchDiag {d : ℕ} (s : Fin d → Bool) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i => signVal (s i)

theorem switchDiag_mem_orthogonalGroup {d : ℕ} (s : Fin d → Bool) :
    switchDiag s ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, switchDiag, diagonal_transpose, diagonal_mul_diagonal,
    ← diagonal_one]
  congr 1
  ext i
  exact signVal_mul_self (s i)

theorem transitiveTournament_transpose (d : ℕ) :
    (transitiveTournament d)ᵀ = -transitiveTournament d :=
  tournamentMatrix_transpose (transitivePattern d)

theorem transitiveTournament_apply_of_lt {d : ℕ} {a b : Fin d} (h : a < b) :
    transitiveTournament d a b = 1 := by
  rw [transitiveTournament, tournamentMatrix_apply_of_lt _ h, transitivePattern_apply,
    signVal_false]

theorem transitiveTournament_sq_apply {d : ℕ} (a b : Fin d) :
    (transitiveTournament d a b) ^ 2 = if a = b then 0 else 1 := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · simp only [ne_of_lt hab, ↓reduceIte, transitiveTournament_apply_of_lt hab]; norm_num
  · simp only [↓reduceIte, transitiveTournament, tournamentMatrix_diag]; norm_num
  · simp only [ne_of_gt hba, ↓reduceIte, transitiveTournament, tournamentMatrix_apply_of_gt _ hba,
      transitivePattern_apply, signVal_false]
    norm_num

theorem switchDiag_transpose {d : ℕ} (s : Fin d → Bool) :
    (switchDiag s)ᵀ = switchDiag s := by
  simp [switchDiag]

theorem switchDiag_mul_mul_switchDiag_apply {d : ℕ} (s : Fin d → Bool)
    (M : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    (switchDiag s * M * switchDiag s) i j = signVal (s i) * M i j * signVal (s j) := by
  simp only [switchDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-- Equivalence of real $d \times d$ matrices under vertex switching ($T \mapsto D T D$) and
vertex relabeling ($T \mapsto P T P^T$). -/
@[expose] def IsSwitchingRelabelingEquiv {d : ℕ} (T₁ T₂ : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin d)) (s : Fin d → Bool),
    σ.permMatrix ℝ * switchDiag s * T₁ * switchDiag s * (σ.permMatrix ℝ)ᵀ = T₂

theorem permMatrix_mem_orthogonalGroup {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    σ.permMatrix ℝ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul,
    inv_mul_cancel, Matrix.permMatrix_one]

theorem IsSwitchingRelabelingEquiv.exists_signedPerm {d : ℕ} {T₁ T₂ : Matrix (Fin d) (Fin d) ℝ}
    (h : IsSwitchingRelabelingEquiv T₁ T₂) :
    ∃ Q ∈ Matrix.orthogonalGroup (Fin d) ℝ, Q * T₁ * Qᵀ = T₂ := by
  rcases h with ⟨σ, s, rfl⟩
  let Q := σ.permMatrix ℝ * switchDiag s
  refine ⟨Q, Submonoid.mul_mem _ (permMatrix_mem_orthogonalGroup σ)
    (switchDiag_mem_orthogonalGroup s), ?_⟩
  simp only [Q, transpose_mul, switchDiag, diagonal_transpose, Matrix.mul_assoc]

theorem IsSwitchingRelabelingEquiv.opNorm_eq {d : ℕ} {T₁ T₂ : Matrix (Fin d) (Fin d) ℝ}
    (h : IsSwitchingRelabelingEquiv T₁ T₂) : ‖T₁‖ = ‖T₂‖ := by
  rcases h.exists_signedPerm with ⟨Q, hQ, rfl⟩
  exact (l2_opNorm_orthogonal_conj hQ T₁).symm

theorem isSwitchingRelabelingEquiv_symm {d : ℕ} {T₁ T₂ : Matrix (Fin d) (Fin d) ℝ}
    (h : IsSwitchingRelabelingEquiv T₁ T₂) : IsSwitchingRelabelingEquiv T₂ T₁ := by
  rcases h with ⟨σ, s, rfl⟩
  refine ⟨σ⁻¹, s ∘ ⇑σ, ?_⟩
  have hP_mul : (σ⁻¹).permMatrix ℝ * σ.permMatrix ℝ = 1 := by
    rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  have hP_comm : ∀ (τ : Equiv.Perm (Fin d)) (t : Fin d → Bool),
      τ.permMatrix ℝ * switchDiag t = switchDiag (t ∘ ⇑τ) * τ.permMatrix ℝ := by
    intro τ t
    ext i j
    simp only [switchDiag, Matrix.mul_diagonal, Matrix.diagonal_mul, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Function.comp_apply]
    by_cases h : τ i = j
    · subst h; simp
    · simp [h]
  have hD_sq : ∀ t : Fin d → Bool, switchDiag t * switchDiag t = 1 := by
    intro t
    have h1 : switchDiag t * (switchDiag t)ᵀ = 1 := by
      simpa [Matrix.mem_orthogonalGroup_iff] using switchDiag_mem_orthogonalGroup t
    simpa [switchDiag] using h1
  have hcomp : (s ∘ ⇑σ) ∘ ⇑(σ⁻¹) = s := by ext i; simp
  calc
    (σ⁻¹).permMatrix ℝ * switchDiag (s ∘ ⇑σ) *
        (σ.permMatrix ℝ * switchDiag s * T₁ * switchDiag s * (σ.permMatrix ℝ)ᵀ) *
        switchDiag (s ∘ ⇑σ) * ((σ⁻¹).permMatrix ℝ)ᵀ
      = (switchDiag s * (σ⁻¹).permMatrix ℝ) *
          (σ.permMatrix ℝ * switchDiag s * T₁ * switchDiag s * (σ.permMatrix ℝ)ᵀ) *
          (σ.permMatrix ℝ * switchDiag s) := by
            rw [hP_comm σ⁻¹ (s ∘ ⇑σ), hcomp, Matrix.transpose_permMatrix σ⁻¹, inv_inv,
              Matrix.mul_assoc _ (switchDiag (s ∘ ⇑σ)), ← hP_comm σ s]
    _ = switchDiag s * (((σ⁻¹).permMatrix ℝ * σ.permMatrix ℝ) * switchDiag s) * T₁ *
          (switchDiag s * (((σ.permMatrix ℝ)ᵀ * σ.permMatrix ℝ) * switchDiag s)) := by
            simp only [Matrix.mul_assoc]
    _ = (switchDiag s * switchDiag s) * T₁ * (switchDiag s * switchDiag s) := by
            rw [Matrix.transpose_permMatrix, hP_mul, Matrix.one_mul]
    _ = T₁ := by rw [hD_sq s, Matrix.one_mul, Matrix.mul_one]

/-! ### Complexification of real `ℓ²` operator norm -/

/-- Complexifying a real matrix preserves its `ℓ²` operator norm:
$\|A_{\mathbb{C}}\|_{\mathrm{op}} = \|A\|_{\mathrm{op}}$. -/
theorem l2_opNorm_map_ofReal {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖A.map Complex.ofReal‖ = ‖A‖ := by
  apply le_antisymm
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v => ?_
    change ‖(A.map Complex.ofReal).toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖
    let vr : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => (v.ofLp i).re)
    let vi : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => (v.ofLp i).im)
    have hv_sq : ‖v‖ ^ 2 = ‖vr‖ ^ 2 + ‖vi‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      change (v.ofLp i).re * (v.ofLp i).re + (v.ofLp i).im * (v.ofLp i).im =
        (v.ofLp i).re ^ 2 + (v.ofLp i).im ^ 2
      ring
    have hAv_sq : ‖(A.map Complex.ofReal).toEuclideanLin v‖ ^ 2 =
        ‖A.toEuclideanLin vr‖ ^ 2 + ‖A.toEuclideanLin vi‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (((A.map Complex.ofReal).toEuclideanLin v).ofLp i).re =
          (A.toEuclideanLin vr).ofLp i := by
        change (∑ j, (A i j : ℂ) * v.ofLp j).re = ∑ j, A i j * (v.ofLp j).re
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => by simp
      have him : (((A.map Complex.ofReal).toEuclideanLin v).ofLp i).im =
          (A.toEuclideanLin vi).ofLp i := by
        change (∑ j, (A i j : ℂ) * v.ofLp j).im = ∑ j, A i j * (v.ofLp j).im
        rw [Complex.im_sum]
        refine Finset.sum_congr rfl fun j _ => by simp
      rw [hre, him]; ring
    have hbr : ‖A.toEuclideanLin vr‖ ≤ ‖A‖ * ‖vr‖ := by
      rw [Matrix.l2_opNorm_def]
      exact ContinuousLinearMap.le_opNorm
        ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A) vr
    have hbi : ‖A.toEuclideanLin vi‖ ≤ ‖A‖ * ‖vi‖ := by
      rw [Matrix.l2_opNorm_def]
      exact ContinuousLinearMap.le_opNorm
        ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A) vi
    have hsq : ‖(A.map Complex.ofReal).toEuclideanLin v‖ ^ 2 ≤ (‖A‖ * ‖v‖) ^ 2 := by
      rw [hAv_sq, mul_pow, hv_sq]
      nlinarith [norm_nonneg (A.toEuclideanLin vr), norm_nonneg (A.toEuclideanLin vi),
        mul_nonneg (norm_nonneg A) (norm_nonneg vr), mul_nonneg (norm_nonneg A) (norm_nonneg vi)]
    nlinarith [norm_nonneg ((A.map Complex.ofReal).toEuclideanLin v),
      mul_nonneg (norm_nonneg A) (norm_nonneg v)]
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (A.map Complex.ofReal)) fun v => ?_
    change ‖A.toEuclideanLin v‖ ≤ ‖A.map Complex.ofReal‖ * ‖v‖
    let vc : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun i => (v.ofLp i : ℂ))
    have hvc_norm : ‖vc‖ = ‖v‖ := by
      have hsq : ‖vc‖ ^ 2 = ‖v‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => by simp [vc]
      nlinarith [norm_nonneg vc, norm_nonneg v]
    have hAvc_norm : ‖(A.map Complex.ofReal).toEuclideanLin vc‖ = ‖A.toEuclideanLin v‖ := by
      have hsq : ‖(A.map Complex.ofReal).toEuclideanLin vc‖ ^ 2 = ‖A.toEuclideanLin v‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hcomp : ((A.map Complex.ofReal).toEuclideanLin vc).ofLp i =
            ((A.toEuclideanLin v).ofLp i : ℂ) := by
          change ∑ j, (A i j : ℂ) * (v.ofLp j : ℂ) = ((∑ j, A i j * v.ofLp j : ℝ) : ℂ)
          push_cast; rfl
        rw [hcomp, Complex.norm_real]
      nlinarith [norm_nonneg ((A.map Complex.ofReal).toEuclideanLin vc),
        norm_nonneg (A.toEuclideanLin v)]
    calc
      ‖A.toEuclideanLin v‖ = ‖(A.map Complex.ofReal).toEuclideanLin vc‖ := hAvc_norm.symm
      _ ≤ ‖A.map Complex.ofReal‖ * ‖vc‖ := by
            rw [Matrix.l2_opNorm_def]
            exact ContinuousLinearMap.le_opNorm
              ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) (A.map Complex.ofReal))
              vc
      _ = ‖A.map Complex.ofReal‖ * ‖v‖ := by rw [hvc_norm]

/-- For a real antisymmetric matrix $T$, $H = -i T$ is Hermitian with $\|H\|_{\mathrm{op}} =
\|T\|_{\mathrm{op}}$. -/
theorem neg_I_smul_isHermitian {d : ℕ} {T : Matrix (Fin d) (Fin d) ℝ} (hT : Tᵀ = -T) :
    ((-Complex.I) • T.map Complex.ofReal).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext a b
  rw [conjTranspose_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.map_apply, smul_eq_mul, smul_eq_mul, star_mul', Complex.star_def, map_neg,
    Complex.conj_I, neg_neg, Complex.conj_ofReal]
  have hsk : T b a = -T a b := by
    have := congrFun (congrFun hT a) b; simpa using this
  rw [hsk]
  push_cast
  ring

private theorem l2_opNorm_neg_I_smul {d : ℕ} (T : Matrix (Fin d) (Fin d) ℝ) :
    ‖(-Complex.I) • T.map Complex.ofReal‖ = ‖T‖ := by
  rw [norm_smul, norm_neg, Complex.norm_I, one_mul, l2_opNorm_map_ofReal]

/-- Existence of a unit eigenvector of $-i T$ with eigenvalue $\|T\|_{\mathrm{op}}$ for any real
antisymmetric matrix $T$ of order $d \ge 1$. -/
theorem exists_unit_eigenvector_neg_I_smul {d : ℕ} (hd : 1 ≤ d)
    {T : Matrix (Fin d) (Fin d) ℝ} (hT : Tᵀ = -T) :
    ∃ v : EuclideanSpace ℂ (Fin d), ‖v‖ = 1 ∧
      ((-Complex.I) • T.map Complex.ofReal) *ᵥ v.ofLp = (‖T‖ : ℂ) • v.ofLp := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  let H : Matrix (Fin d) (Fin d) ℂ := (-Complex.I) • T.map Complex.ofReal
  have hH : H.IsHermitian := neg_I_smul_isHermitian hT
  have hnormH : ‖H‖ = ‖T‖ := l2_opNorm_neg_I_smul T
  rw [hH.l2_opNorm_eq_norm_eigenvalues] at hnormH
  -- Pick `i` attaining `‖hH.eigenvalues‖`
  obtain ⟨i, hi⟩ : ∃ i : Fin d, |hH.eigenvalues i| = ‖T‖ := by
    obtain ⟨i, _, hi_max⟩ := Finset.exists_max_image Finset.univ
      (fun j : Fin d => |hH.eigenvalues j|) Finset.univ_nonempty
    refine ⟨i, le_antisymm ?_ ?_⟩
    · rw [← hnormH, ← Real.norm_eq_abs]; exact norm_le_pi_norm hH.eigenvalues i
    · rw [← hnormH]
      exact (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j => by
        simpa [Real.norm_eq_abs] using hi_max j (Finset.mem_univ j)
  let u : EuclideanSpace ℂ (Fin d) := hH.eigenvectorBasis i
  have hu_norm : ‖u‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  have hu_eig : H *ᵥ u.ofLp = (hH.eigenvalues i : ℂ) • u.ofLp := by
    simpa [u] using hH.mulVec_eigenvectorBasis i
  by_cases hpos : 0 ≤ hH.eigenvalues i
  · rw [abs_of_nonneg hpos] at hi
    exact ⟨u, hu_norm, by rwa [hi] at hu_eig⟩
  · -- Complex conjugation negates the eigenvalue of `-i T`!
    have hneg : hH.eigenvalues i = -‖T‖ := by
      have hlt : hH.eigenvalues i < 0 := lt_of_not_ge hpos
      rw [abs_of_neg hlt] at hi; linarith
    let v : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun a => star (u.ofLp a))
    have hv_norm : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun a _ => by simp [v]
      nlinarith [norm_nonneg v, hu_norm]
    refine ⟨v, hv_norm, ?_⟩
    ext a
    have hua : (-Complex.I) * ∑ b : Fin d, (T a b : ℂ) * u.ofLp b =
        (-(‖T‖ : ℂ)) * u.ofLp a := by
      have h1 := congrFun hu_eig a
      rw [hneg, Matrix.smul_mulVec] at h1
      simpa [H, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply] using h1
    have hconj := congrArg (starRingEnd ℂ) hua
    simp only [map_mul, map_neg, Complex.conj_I, neg_neg, map_sum, Complex.conj_ofReal] at hconj
    rw [Matrix.smul_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply, v,
      Complex.star_def]
    linear_combination -hconj

/-! ### Exact Fourier eigendecomposition of the transitive tournament -/

/-- Orthonormal skew-Fourier vectors $f^{(k)}_a = d^{-1/2} e^{i (2k+1) \pi a / d}$. -/
noncomputable def fourierVec (d : ℕ) (k : Fin d) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun a : Fin d =>
    (((Real.sqrt d : ℝ)⁻¹ : ℝ) : ℂ) *
      Complex.exp (Complex.I * (((2 * k.val + 1 : ℕ) * Real.pi * a.val / d : ℝ) : ℂ))

theorem exp_two_pi_mul_int_div_sum {d : ℕ} (hd : 1 ≤ d) {m : ℤ}
    (hm : ¬ ((d : ℤ) ∣ m)) :
    ∑ a : Fin d, Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) * a.val / d : ℝ) : ℂ)) = 0 := by
  let ω : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / d : ℝ) : ℂ))
  have hterm : ∀ a : Fin d,
      Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) * a.val / d : ℝ) : ℂ)) = ω ^ a.val := by
    intro a
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hω_pow : ω ^ d = 1 := by
    rw [← Complex.exp_nat_mul]
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (d : ℂ) * (Complex.I * ((2 * Real.pi * (m : ℝ) / d : ℝ) : ℂ)) =
        (m : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; field_simp [hd0]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hω_ne : ω ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨q, hq⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmq : (m : ℂ) = (q : ℂ) * (d : ℂ) := by
      push_cast at hq
      have h2 : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
        exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) hI
      have h3 : ((m : ℂ) / (d : ℂ)) * (2 * Real.pi * Complex.I) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        linear_combination hq
      have h4 : (m : ℂ) / (d : ℂ) = (q : ℂ) := mul_right_cancel₀ h2 h3
      exact (div_eq_iff hd0).mp h4
    have hmq_int : m = q * (d : ℤ) := by exact_mod_cast hmq
    exact hm ⟨q, by linarith⟩
  have hgeom : (ω - 1) * ∑ a : Fin d, ω ^ a.val = ω ^ d - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun a => ω ^ a), mul_comm, geom_sum_mul]
  have h0 : (ω - 1) * ∑ a : Fin d, ω ^ a.val = 0 := by rw [hgeom, hω_pow, sub_self]
  simp_rw [hterm]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hω_ne)

/-- The skew-Fourier vectors `{fourierVec d k}` form an orthonormal basis of $\mathbb{C}^d$. -/
theorem fourierVec_orthonormal {d : ℕ} (hd : 1 ≤ d) : Orthonormal ℂ (fourierVec d) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hsqrt_sq : (Real.sqrt d) ^ 2 = d := Real.sq_sqrt hd_pos.le
  rw [orthonormal_iff_ite]
  intro j k
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, fourierVec, WithLp.ofLp_toLp, map_mul, Complex.conj_ofReal]
  have hsum :
      ∑ a : Fin d,
        ((((Real.sqrt d : ℝ)⁻¹ : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((2 * k.val + 1 : ℕ) * Real.pi * a.val / d : ℝ) : ℂ))) *
        ((((Real.sqrt d : ℝ)⁻¹ : ℝ) : ℂ) *
          (starRingEnd ℂ) (Complex.exp
            (Complex.I * (((2 * j.val + 1 : ℕ) * Real.pi * a.val / d : ℝ) : ℂ)))) =
      ((d : ℝ)⁻¹ : ℂ) * ∑ a : Fin d,
        Complex.exp (Complex.I * ((2 * Real.pi * (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℝ) *
          a.val / d : ℝ) : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hconj : (starRingEnd ℂ)
        (Complex.exp (Complex.I * (((2 * j.val + 1 : ℕ) * Real.pi * a.val / d : ℝ) : ℂ))) =
        Complex.exp (-(Complex.I * (((2 * j.val + 1 : ℕ) * Real.pi * a.val / d : ℝ) : ℂ))) := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    have hinv : (((Real.sqrt d : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt d : ℝ)⁻¹ : ℝ) : ℂ) =
        ((d : ℝ)⁻¹ : ℂ) := by
      have hr : (Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹ = (d : ℝ)⁻¹ := by
        rw [← mul_inv, ← sq, hsqrt_sq]
      exact_mod_cast hr
    calc
      _ = ((((Real.sqrt d : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt d : ℝ)⁻¹ : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * (((2 * k.val + 1 : ℕ) * Real.pi * a.val / d : ℝ) : ℂ)) *
              Complex.exp
                (-(Complex.I * (((2 * j.val + 1 : ℕ) * Real.pi * a.val / d : ℝ) : ℂ)))) := by
            rw [hconj]; ring
      _ = ((d : ℝ)⁻¹ : ℂ) * Complex.exp _ := by
            rw [hinv, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hsum]
  by_cases hjk : j = k
  · subst hjk
    simp only [sub_self, Int.cast_zero, mul_zero, zero_mul, zero_div, Complex.ofReal_zero,
      Complex.exp_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, ↓reduceIte]
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    exact inv_mul_cancel₀ hd0
  · simp only [hjk, ↓reduceIte]
    have hndiv : ¬ ((d : ℤ) ∣ ((k.val : ℤ) - (j.val : ℤ))) := by
      rintro ⟨q, hq⟩
      have hjlt : (j.val : ℤ) < d := Int.ofNat_lt.mpr j.isLt
      have hklt : (k.val : ℤ) < d := Int.ofNat_lt.mpr k.isLt
      have hne : (k.val : ℤ) - (j.val : ℤ) ≠ 0 := by
        intro h0; apply hjk; ext; omega
      have hq0 : q ≠ 0 := fun h0 => hne (by rw [hq, h0, mul_zero])
      rcases lt_or_gt_of_ne hq0 with hneg | hpos
      · nlinarith
      · nlinarith
    rw [exp_two_pi_mul_int_div_sum hd hndiv, mul_zero]

/-- Exact eigenvector equation for `-i T_tr`:
$(-i T_{\mathrm{tr}}) f^{(k)} = \cot\!\left(\frac{(2k+1)\pi}{2d}\right) f^{(k)}$. -/
theorem neg_I_smul_transitiveTournament_mulVec {d : ℕ} (hd : 1 ≤ d) (k : Fin d) :
    ((-Complex.I) • (transitiveTournament d).map Complex.ofReal) *ᵥ (fourierVec d k).ofLp =
      ((Real.cot (((2 * k.val + 1 : ℕ) * Real.pi) / (2 * (d : ℝ))) : ℝ) : ℂ) •
        (fourierVec d k).ofLp := by
  let α : ℝ := ((2 * k.val + 1 : ℕ) * Real.pi) / (d : ℝ)
  let ω : ℂ := Complex.exp (Complex.I * (α : ℂ))
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hα_pos : 0 < α / 2 := by
    dsimp [α]; positivity
  have hα_lt : α / 2 < Real.pi := by
    have hk : ((2 * k.val + 1 : ℕ) : ℝ) < 2 * (d : ℝ) := by
      have : 2 * k.val + 1 < 2 * d := by omega
      exact_mod_cast this
    dsimp [α]
    rw [div_div, div_lt_iff₀ (by positivity : (0 : ℝ) < d * 2)]
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt
  have hω_pow_d : ω ^ d = -1 := by
    rw [← Complex.exp_nat_mul]
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (d : ℂ) * (Complex.I * (α : ℂ)) =
        ((2 * k.val + 1 : ℕ) : ℂ) * (Real.pi * Complex.I) := by
      dsimp [α]; push_cast; field_simp [hd0]
    rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    simp [Odd.neg_one_pow ⟨k.val, rfl⟩]
  have hω_ne : 1 - ω ≠ 0 := by
    intro h0
    have h1 : ω = 1 := (sub_eq_zero.mp h0).symm
    have h2 : ω ^ d = 1 := by rw [h1, one_pow]
    rw [hω_pow_d] at h2
    norm_num at h2
  have hcot_id : (-Complex.I) * (1 + ω) =
      ((Real.cot (α / 2) : ℝ) : ℂ) * (1 - ω) := by
    have hω_half : ω = Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ)) := by
      dsimp only [ω]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    let e := Complex.exp (Complex.I * ((α / 2 : ℝ) : ℂ))
    let ei := Complex.exp (-(Complex.I * ((α / 2 : ℝ) : ℂ)))
    have hee : e * ei = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have h1pe : ei * (1 + ω) = ei + e := by
      rw [hω_half, mul_add, mul_one, ← mul_assoc, mul_comm ei e, hee, one_mul]
    have h1me : ei * (1 - ω) = ei - e := by
      rw [hω_half, mul_sub, mul_one, ← mul_assoc, mul_comm ei e, hee, one_mul]
    have he_val : e = (Real.cos (α / 2) : ℂ) + (Real.sin (α / 2) : ℂ) * Complex.I := by
      dsimp only [e]
      rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hei_val : ei = (Real.cos (α / 2) : ℂ) - (Real.sin (α / 2) : ℂ) * Complex.I := by
      dsimp only [ei]
      rw [show -(Complex.I * ((α / 2 : ℝ) : ℂ)) = ((-(α / 2) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    have hsum_e : ei + e = (2 : ℂ) * (Real.cos (α / 2) : ℂ) := by rw [he_val, hei_val]; ring
    have hdiff_e : ei - e = -(2 : ℂ) * Complex.I * (Real.sin (α / 2) : ℂ) := by
      rw [he_val, hei_val]; ring
    have hei_ne : ei ≠ 0 := Complex.exp_ne_zero _
    apply mul_left_cancel₀ hei_ne
    calc
      ei * ((-Complex.I) * (1 + ω))
        = (-Complex.I) * (ei * (1 + ω)) := by ring
      _ = (-Complex.I) * ((2 : ℂ) * (Real.cos (α / 2) : ℂ)) := by rw [h1pe, hsum_e]
      _ = ((Real.cot (α / 2) : ℝ) : ℂ) * (-(2 : ℂ) * Complex.I * (Real.sin (α / 2) : ℂ)) := by
            rw [Real.cot_eq_cos_div_sin, Complex.ofReal_div]
            have hs : (Real.sin (α / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin_pos.ne'
            field_simp [hs]
      _ = ei * (((Real.cot (α / 2) : ℝ) : ℂ) * (1 - ω)) := by rw [← hdiff_e, ← h1me]; ring
  ext a
  rw [Matrix.smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.map_apply, fourierVec, WithLp.ofLp_toLp]
  have hpow : ∀ b : Fin d,
      Complex.exp (Complex.I * (((2 * k.val + 1 : ℕ) * Real.pi * b.val / d : ℝ) : ℂ)) =
        ω ^ b.val := by
    intro b
    rw [← Complex.exp_nat_mul]
    congr 1; dsimp [α]; push_cast; ring
  have hfactor : ∑ b : Fin d, (transitiveTournament d a b : ℂ) *
      ((((Real.sqrt d : ℝ)⁻¹ : ℝ) : ℂ) * ω ^ b.val) =
      (∑ b : Fin d, (transitiveTournament d a b : ℂ) * ω ^ b.val) *
        (((Real.sqrt d : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp_rw [hpow]
  rw [hfactor]
  have hα2 : α / 2 = ((2 * k.val + 1 : ℕ) * Real.pi) / (2 * (d : ℝ)) := by
    dsimp [α]; ring
  rw [← hα2]
  -- Core telescoping sum: `(1 - ω) * ∑ b, T_tr a b * ω^b = ω^a * (1 + ω)`
  have hsum_eq :
      (∑ b : Fin d, (transitiveTournament d a b : ℂ) * ω ^ b.val) * (1 - ω) =
        ω ^ a.val * (1 + ω) := by
    have hsplit :
        ∑ b : Fin d, (transitiveTournament d a b : ℂ) * ω ^ b.val =
          (∑ b ∈ Finset.univ.filter (fun b : Fin d => a < b), ω ^ b.val) -
          (∑ b ∈ Finset.univ.filter (fun b : Fin d => b < a), ω ^ b.val) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), transitiveTournament,
        tournamentMatrix_diag, Complex.ofReal_zero, zero_mul, zero_add]
      have hunion : Finset.univ.erase a =
          Finset.univ.filter (fun b : Fin d => a < b) ∪
          Finset.univ.filter (fun b : Fin d => b < a) := by
        ext b
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_filter, true_and]
        exact ne_iff_gt_or_lt
      have hdisj : Disjoint (Finset.univ.filter (fun b : Fin d => a < b))
          (Finset.univ.filter (fun b : Fin d => b < a)) := by
        rw [Finset.disjoint_left]
        intro b hb1 hb2
        exact lt_asymm (Finset.mem_filter.mp hb1).2 (Finset.mem_filter.mp hb2).2
      rw [hunion, Finset.sum_union hdisj, sub_eq_add_neg]
      congr 1
      · refine Finset.sum_congr rfl fun b hb => ?_
        rw [tournamentMatrix_apply_of_lt _ (Finset.mem_filter.mp hb).2]
        simp
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [tournamentMatrix_apply_of_gt _ (Finset.mem_filter.mp hb).2]
        simp
    have hhi : (∑ b ∈ Finset.univ.filter (fun b : Fin d => a < b), ω ^ b.val) * (1 - ω) =
        ω ^ (a.val + 1) - ω ^ d := by
      have hbij : ∑ b ∈ Finset.univ.filter (fun b : Fin d => a < b), ω ^ b.val =
          ∑ r ∈ Finset.range (d - (a.val + 1)), ω ^ (a.val + 1 + r) := by
        refine Finset.sum_bij (fun b _ => b.val - (a.val + 1)) ?_ ?_ ?_ ?_
        · intro b hb
          have hlt : a.val < b.val := (Finset.mem_filter.mp hb).2
          rw [Finset.mem_range]; omega
        · intro b₁ hb₁ b₂ hb₂ heq
          have h1 : a.val < b₁.val := (Finset.mem_filter.mp hb₁).2
          have h2 : a.val < b₂.val := (Finset.mem_filter.mp hb₂).2
          ext; omega
        · intro r hr
          rw [Finset.mem_range] at hr
          refine ⟨⟨a.val + 1 + r, by omega⟩, ?_, by dsimp; omega⟩
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by change a.val < a.val + 1 + r; omega⟩
        · intro b hb
          have hlt : a.val < b.val := (Finset.mem_filter.mp hb).2
          congr 1; omega
      rw [hbij]
      simp_rw [pow_add, ← Finset.mul_sum, mul_assoc]
      have hg : (∑ r ∈ Finset.range (d - (a.val + 1)), ω ^ r) * (1 - ω) =
          1 - ω ^ (d - (a.val + 1)) := by
        have h := geom_sum_mul ω (d - (a.val + 1))
        linear_combination -h
      rw [hg, mul_sub, mul_one, ← pow_add, mul_sub, ← pow_add, ← pow_add,
        show a.val + (1 + (d - (a.val + 1))) = d by have := a.isLt; omega]
    have hlo : (∑ b ∈ Finset.univ.filter (fun b : Fin d => b < a), ω ^ b.val) * (1 - ω) =
        1 - ω ^ a.val := by
      have hbij : ∑ b ∈ Finset.univ.filter (fun b : Fin d => b < a), ω ^ b.val =
          ∑ r ∈ Finset.range a.val, ω ^ r := by
        refine Finset.sum_bij (fun b _ => b.val) ?_ ?_ ?_ ?_
        · intro b hb; rw [Finset.mem_range]; exact (Finset.mem_filter.mp hb).2
        · intro b₁ _ b₂ _ heq; exact Fin.ext heq
        · intro r hr
          rw [Finset.mem_range] at hr
          exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩
        · intro _ _; rfl
      rw [hbij]
      have h := geom_sum_mul ω a.val
      linear_combination -h
    rw [hsplit, sub_mul, hhi, hlo, hω_pow_d]
    rw [pow_succ]
    ring
  have hgoal_mul :
      ((-Complex.I) * (∑ b : Fin d, (transitiveTournament d a b : ℂ) * ω ^ b.val)) * (1 - ω) =
        (((Real.cot (α / 2) : ℝ) : ℂ) * ω ^ a.val) * (1 - ω) := by
    calc
      ((-Complex.I) * (∑ b : Fin d, (transitiveTournament d a b : ℂ) * ω ^ b.val)) * (1 - ω)
        = (-Complex.I) * ((∑ b : Fin d, (transitiveTournament d a b : ℂ) * ω ^ b.val) * (1 - ω)) :=
            by ring
      _ = (-Complex.I) * (ω ^ a.val * (1 + ω)) := by rw [hsum_eq]
      _ = ω ^ a.val * ((-Complex.I) * (1 + ω)) := by ring
      _ = ω ^ a.val * (((Real.cot (α / 2) : ℝ) : ℂ) * (1 - ω)) := by rw [hcot_id]
      _ = (((Real.cot (α / 2) : ℝ) : ℂ) * ω ^ a.val) * (1 - ω) := by ring
  have hmain := mul_right_cancel₀ hω_ne hgoal_mul
  calc
    (-Complex.I) * ((∑ b : Fin d, (transitiveTournament d a b : ℂ) * ω ^ b.val) *
        (((Real.sqrt d : ℝ)⁻¹ : ℝ) : ℂ))
      = ((-Complex.I) * ∑ b : Fin d, (transitiveTournament d a b : ℂ) * ω ^ b.val) *
          (((Real.sqrt d : ℝ)⁻¹ : ℝ) : ℂ) := by ring
    _ = (((Real.cot (α / 2) : ℝ) : ℂ) * ω ^ a.val) * (((Real.sqrt d : ℝ)⁻¹ : ℝ) : ℂ) := by
          rw [hmain]
    _ = ((Real.cot (α / 2) : ℝ) : ℂ) * ((((Real.sqrt d : ℝ)⁻¹ : ℝ) : ℂ) * ω ^ a.val) := by ring

/-- Strict monotonicity of `Real.cot` on `(0, π)`: if `0 < x < y < π`, then `cot y < cot x`. -/
theorem cot_strictAntiOn_Ioo {x y : ℝ} (hx0 : 0 < x) (hxy : x < y) (hy : y < Real.pi) :
    Real.cot y < Real.cot x := by
  have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (hxy.trans hy)
  have hsy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi (hx0.trans hxy) hy
  have hdiff_pos : 0 < Real.sin (y - x) :=
    Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hxy) (by linarith)
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, ← sub_pos]
  have hsub : Real.cos x / Real.sin x - Real.cos y / Real.sin y =
      Real.sin (y - x) / (Real.sin x * Real.sin y) := by
    rw [Real.sin_sub]
    field_simp [hsx.ne', hsy.ne']
  rw [hsub]
  exact div_pos hdiff_pos (mul_pos hsx hsy)

/-- Rayleigh-quotient upper bound and unique maximizer for `-i T_tr` on the unit sphere of
$\mathbb{C}^d$ ($d \ge 2$). -/
theorem transitiveTournament_rayleigh_le {d : ℕ} (hd : 2 ≤ d)
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖ = 1) :
    (inner ℂ u (((-Complex.I) • (transitiveTournament d).map Complex.ofReal).toEuclideanLin u)).re ≤
      Real.cot (Real.pi / (2 * (d : ℝ))) ∧
    ((inner ℂ u
        (((-Complex.I) • (transitiveTournament d).map Complex.ofReal).toEuclideanLin u)).re =
      Real.cot (Real.pi / (2 * (d : ℝ))) →
      ∃ c : ℂ, ‖c‖ = 1 ∧ u = c • fourierVec d ⟨0, by omega⟩) := by
  have hd1 : 1 ≤ d := by omega
  have hne : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hon := fourierVec_orthonormal hd1
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range (fourierVec d)) := by
    let hb := basisOfOrthonormalOfCardEqFinrank hon (by simp)
    have hcoe : (hb : Fin d → EuclideanSpace ℂ (Fin d)) = fourierVec d :=
      coe_basisOfOrthonormalOfCardEqFinrank hon (by simp)
    rw [← hcoe, hb.span_eq]
  let b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)) := OrthonormalBasis.mk hon hspan
  let H : Matrix (Fin d) (Fin d) ℂ := (-Complex.I) • (transitiveTournament d).map Complex.ofReal
  let lam (k : Fin d) : ℝ := Real.cot (((2 * k.val + 1 : ℕ) * Real.pi) / (2 * (d : ℝ)))
  have hlam0 : lam ⟨0, by omega⟩ = Real.cot (Real.pi / (2 * (d : ℝ))) := by
    simp [lam]
  have hlam_lt : ∀ k : Fin d, k ≠ ⟨0, by omega⟩ → lam k < lam ⟨0, by omega⟩ := by
    intro k hk
    have hk_pos : 1 ≤ k.val := by
      have : k.val ≠ 0 := fun h0 => hk (Fin.ext h0)
      omega
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    refine cot_strictAntiOn_Ioo (by positivity) ?_ ?_
    · rw [div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * d)]
      have h1 : (1 : ℝ) < ((2 * k.val + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 1 < 2 * k.val + 1 by omega)
      simpa [one_mul] using mul_lt_mul_of_pos_right h1 Real.pi_pos
    · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * d)]
      have h2 : ((2 * k.val + 1 : ℕ) : ℝ) < 2 * (d : ℝ) := by
        exact_mod_cast (show 2 * k.val + 1 < 2 * d by omega)
      nlinarith [Real.pi_pos]
  have hH_b : ∀ k : Fin d, H.toEuclideanLin (b k) = (lam k : ℂ) • b k := by
    intro k
    ext a
    have hbk : b k = fourierVec d k := by rw [OrthonormalBasis.coe_mk]
    rw [hbk]
    exact congrFun (neg_I_smul_transitiveTournament_mulVec hd1 k) a
  have hcoeff_sum : ∑ k : Fin d, ‖b.repr u k‖ ^ 2 = 1 := by
    have hsq := b.repr.norm_map u
    rw [hu] at hsq
    rw [← EuclideanSpace.norm_sq_eq, hsq, one_pow]
  have hrepr : ∀ k : Fin d, inner ℂ (b k) u = b.repr u k := fun k => (b.repr_apply_apply u k).symm
  have hray : (inner ℂ u (H.toEuclideanLin u)).re =
      ∑ k : Fin d, lam k * ‖b.repr u k‖ ^ 2 := by
    have hu_eq : u = ∑ k : Fin d, b.repr u k • b k := by
      simpa [hrepr] using (b.sum_repr' u).symm
    have h1 : inner ℂ u (H.toEuclideanLin u) =
        ∑ k : Fin d, (lam k : ℂ) * ((‖b.repr u k‖ ^ 2 : ℝ) : ℂ) := by
      conv_lhs => rw [hu_eq]
      simp only [map_sum, map_smul, hH_b, smul_smul]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_sum, Finset.sum_eq_single k]
      · rw [inner_smul_left, inner_smul_right, (orthonormal_iff_ite.mp b.orthonormal) k k]
        simp only [↓reduceIte, mul_one]
        have hmul : (starRingEnd ℂ) (b.repr u k) * (b.repr u k) =
            ((‖b.repr u k‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc
          (starRingEnd ℂ) (b.repr u k) * ((b.repr u k) * (lam k : ℂ))
            = (lam k : ℂ) * ((starRingEnd ℂ) (b.repr u k) * (b.repr u k)) := by ring
          _ = (lam k : ℂ) * ((‖b.repr u k‖ ^ 2 : ℝ) : ℂ) := by rw [hmul]
      · intro j _ hjk
        rw [inner_smul_left, inner_smul_right, (orthonormal_iff_ite.mp b.orthonormal) k j]
        simp [hjk.symm]
      · intro h; exact absurd (mem_univ _) h
    rw [h1, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [← Complex.ofReal_mul, Complex.ofReal_re]
  have hle : (inner ℂ u (H.toEuclideanLin u)).re ≤ lam ⟨0, by omega⟩ := by
    rw [hray]
    calc
      ∑ k : Fin d, lam k * ‖b.repr u k‖ ^ 2
        ≤ ∑ k : Fin d, lam ⟨0, by omega⟩ * ‖b.repr u k‖ ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hk_le : lam k ≤ lam ⟨0, by omega⟩ := by
              by_cases h0 : k = ⟨0, by omega⟩
              · subst h0; exact le_rfl
              · exact (hlam_lt k h0).le
            exact mul_le_mul_of_nonneg_right hk_le (sq_nonneg _)
      _ = lam ⟨0, by omega⟩ := by rw [← Finset.mul_sum, hcoeff_sum, mul_one]
  refine ⟨by rwa [hlam0] at hle, fun heq => ?_⟩
  rw [← hlam0, hray] at heq
  have hdiff0 : ∑ k : Fin d, (lam ⟨0, by omega⟩ - lam k) * ‖b.repr u k‖ ^ 2 = 0 := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hcoeff_sum, mul_one]
    linarith
  have hzero_k : ∀ k : Fin d, k ≠ ⟨0, by omega⟩ → b.repr u k = 0 := by
    intro k hk
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin d)),
        0 ≤ (lam ⟨0, by omega⟩ - lam j) * ‖b.repr u j‖ ^ 2 := by
      intro j _
      by_cases h0 : j = ⟨0, by omega⟩
      · subst h0; simp
      · exact mul_nonneg (sub_nonneg.mpr (hlam_lt j h0).le) (sq_nonneg _)
    have hk0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdiff0 k (Finset.mem_univ k)
    have hpos : 0 < lam ⟨0, by omega⟩ - lam k := sub_pos.mpr (hlam_lt k hk)
    have hsq0 : ‖b.repr u k‖ ^ 2 = 0 := (mul_eq_zero.mp hk0).resolve_left hpos.ne'
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  let c : ℂ := b.repr u ⟨0, by omega⟩
  have hc_norm : ‖c‖ = 1 := by
    have h1 : ‖c‖ ^ 2 = 1 := by
      rw [← hcoeff_sum, Finset.sum_eq_single ⟨0, by omega⟩]
      · intro k _ hk; rw [hzero_k k hk, norm_zero, zero_pow (by norm_num)]
      · intro h; exact absurd (mem_univ _) h
    nlinarith [norm_nonneg c]
  refine ⟨c, hc_norm, ?_⟩
  rw [← b.sum_repr' u]
  simp_rw [hrepr]
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · rw [OrthonormalBasis.coe_mk]
  · intro k _ hk; rw [hzero_k k hk, zero_smul]
  · intro h; exact absurd (mem_univ _) h

/-- **Exact operator norm of the transitive tournament**:
$\|T_{\mathrm{tr}}\|_{\mathrm{op}} = \cot\!\left(\frac{\pi}{2d}\right)$ for $d \ge 2$. -/
theorem transitiveTournament_opNorm {d : ℕ} (hd : 2 ≤ d) :
    ‖transitiveTournament d‖ = Real.cot (Real.pi / (2 * (d : ℝ))) := by
  have hd1 : 1 ≤ d := by omega
  apply le_antisymm
  · obtain ⟨v, hv_norm, hv_eig⟩ :=
      exists_unit_eigenvector_neg_I_smul hd1 (tournamentMatrix_transpose (transitivePattern d))
    have hray :
        (inner ℂ v
          (((-Complex.I) • (transitiveTournament d).map Complex.ofReal).toEuclideanLin v)).re =
        ‖transitiveTournament d‖ := by
      have hlin : (((-Complex.I) • (transitiveTournament d).map Complex.ofReal).toEuclideanLin v) =
          (‖transitiveTournament d‖ : ℂ) • v := by
        ext a; exact congrFun hv_eig a
      rw [hlin, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm]
      simp
    rw [← hray]
    exact (transitiveTournament_rayleigh_le hd v hv_norm).1
  · let f0 := fourierVec d ⟨0, by omega⟩
    have hf0_norm : ‖f0‖ = 1 := (fourierVec_orthonormal hd1).1 ⟨0, by omega⟩
    have hf0_eig :
        ((-Complex.I) • (transitiveTournament d).map Complex.ofReal).toEuclideanLin f0 =
          ((Real.cot (Real.pi / (2 * (d : ℝ))) : ℝ) : ℂ) • f0 := by
      have h0 := neg_I_smul_transitiveTournament_mulVec hd1 ⟨0, by omega⟩
      simp only [Nat.mul_zero, zero_add, Nat.cast_one, one_mul] at h0
      ext a
      exact congrFun h0 a
    have hcot_nn : 0 ≤ Real.cot (Real.pi / (2 * (d : ℝ))) := by
      rw [Real.cot_eq_cos_div_sin]
      have hpos : 0 < Real.pi / (2 * (d : ℝ)) := by positivity
      have hle : Real.pi / (2 * (d : ℝ)) ≤ Real.pi / 4 := by
        have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [Real.pi_pos]
      exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],
        by linarith [Real.pi_pos]⟩)
        (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [Real.pi_pos])).le
    calc
      Real.cot (Real.pi / (2 * (d : ℝ)))
        = ‖((Real.cot (Real.pi / (2 * (d : ℝ))) : ℝ) : ℂ) • f0‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcot_nn, hf0_norm,
              mul_one]
      _ = ‖((-Complex.I) • (transitiveTournament d).map Complex.ofReal).toEuclideanLin f0‖ := by
            rw [hf0_eig]
      _ ≤ ‖(-Complex.I) • (transitiveTournament d).map Complex.ofReal‖ * ‖f0‖ := by
            rw [Matrix.l2_opNorm_def]
            exact ContinuousLinearMap.le_opNorm
              ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
                ((-Complex.I) • (transitiveTournament d).map Complex.ofReal)) f0
      _ = ‖transitiveTournament d‖ := by rw [hf0_norm, mul_one, l2_opNorm_neg_I_smul]

/-! ### Deng et al. (2018) sharp tournament skew-spectral bound and uniqueness -/

/-- Upper half-plane predicate $H_+ = \{ z \in \mathbb{C} : \mathrm{Im}(z) > 0 \lor
(\mathrm{Im}(z) = 0 \land \mathrm{Re}(z) \ge 0) \}$. -/
private def inUpperHalfPlane (z : ℂ) : Prop :=
  0 < z.im ∨ (z.im = 0 ∧ 0 ≤ z.re)

private theorem exists_polar_of_inUpperHalfPlane {z : ℂ} (hz : inUpperHalfPlane z) :
    ∃ φ : ℝ, 0 ≤ φ ∧ φ < Real.pi ∧ z = (‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
  by_cases hz0 : z = 0
  · subst hz0; exact ⟨0, le_rfl, Real.pi_pos, by simp⟩
  · refine ⟨Complex.arg z, ?_, ?_, (Complex.norm_mul_exp_arg_mul_I z).symm⟩
    · rcases hz with him | ⟨him, hre⟩
      · exact Complex.arg_nonneg_iff.mpr him.le
      · rw [Complex.arg_eq_zero_iff.mpr ⟨hre, him⟩]
    · have hle := Complex.arg_le_pi z
      refine lt_of_le_of_ne hle fun hpi => ?_
      have hneg := Complex.arg_eq_pi_iff.mp hpi
      rcases hz with him | ⟨_, hre⟩
      · linarith [hneg.2]
      · linarith [hneg.1]

/-- Rayleigh quotient expansion of $\mathrm{Re}\,\langle u, (-i T) u \rangle$ for any real
antisymmetric matrix $T$ and polar-form vector $u_a = r_a e^{i \phi_a}$. -/
private theorem re_inner_neg_I_smul_skew {d : ℕ}
    {T : Matrix (Fin d) (Fin d) ℝ} (hT : Tᵀ = -T)
    (u : EuclideanSpace ℂ (Fin d)) (r φ : Fin d → ℝ)
    (hu : ∀ a, u.ofLp a = (r a : ℂ) * Complex.exp ((φ a : ℂ) * Complex.I)) :
    (inner ℂ u (((-Complex.I) • T.map Complex.ofReal).toEuclideanLin u)).re =
      2 * ∑ p : UpperPair d, T p.1.1 p.1.2 * r p.1.1 * r p.1.2 * Real.sin (φ p.1.2 - φ p.1.1) := by
  have hdiag : ∀ a, T a a = 0 := fun a => by
    have h := congrFun (congrFun hT a) a; simp only [transpose_apply, Matrix.neg_apply] at h
    linarith
  have hskew : ∀ a b, T b a = -T a b := fun a b => by
    have h := congrFun (congrFun hT a) b; simpa using h
  -- Compute `(inner ℂ u ((-I • T) u)).re` directly as a double sum
  have hterm : ∀ a b : Fin d,
      ((-Complex.I) * (T a b : ℂ) * u.ofLp b * (starRingEnd ℂ) (u.ofLp a)).re =
        T a b * r a * r b * Real.sin (φ b - φ a) := by
    intro a b
    rw [hu a, hu b]
    have hconj : (starRingEnd ℂ) ((r a : ℂ) * Complex.exp ((φ a : ℂ) * Complex.I)) =
        (r a : ℂ) * Complex.exp (-((φ a : ℂ) * Complex.I)) := by
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp [Complex.conj_I]
    rw [hconj]
    have hexp : Complex.exp ((φ b : ℂ) * Complex.I) * Complex.exp (-((φ a : ℂ) * Complex.I)) =
        Complex.exp (((φ b - φ a : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hmul :
        (-Complex.I) * (T a b : ℂ) * ((r b : ℂ) * Complex.exp ((φ b : ℂ) * Complex.I)) *
          ((r a : ℂ) * Complex.exp (-((φ a : ℂ) * Complex.I))) =
        ((T a b * r a * r b : ℝ) : ℂ) *
          ((-Complex.I) * Complex.exp (((φ b - φ a : ℝ) : ℂ) * Complex.I)) := by
      rw [← hexp]; push_cast; ring
    rw [hmul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im]
    ring
  have hdouble :
      (inner ℂ u (((-Complex.I) • T.map Complex.ofReal).toEuclideanLin u)).re =
        ∑ a : Fin d, ∑ b : Fin d, T a b * r a * r b * Real.sin (φ b - φ a) := by
    rw [PiLp.inner_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [RCLike.inner_apply]
    change ((((-Complex.I) • T.map Complex.ofReal) *ᵥ u.ofLp) a * (starRingEnd ℂ) (u.ofLp a)).re = _
    rw [Matrix.smul_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [Finset.mul_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h1 : (-Complex.I) * ((T a b : ℂ) * u.ofLp b) * (starRingEnd ℂ) (u.ofLp a) =
        (-Complex.I) * (T a b : ℂ) * u.ofLp b * (starRingEnd ℂ) (u.ofLp a) := by ring
    rw [h1, hterm a b]
  rw [hdouble]
  -- Pair `(a, b)` with `(b, a)` using antisymmetry of both `T` and `sin`
  have hsym : ∀ a b : Fin d,
      T b a * r b * r a * Real.sin (φ a - φ b) = T a b * r a * r b * Real.sin (φ b - φ a) := by
    intro a b
    rw [hskew a b, show φ a - φ b = -(φ b - φ a) by ring, Real.sin_neg]
    ring
  have hsplit :
      ∑ a : Fin d, ∑ b : Fin d, T a b * r a * r b * Real.sin (φ b - φ a) =
        (∑ a : Fin d, ∑ b ∈ Finset.univ.filter (fun b : Fin d => a < b),
          T a b * r a * r b * Real.sin (φ b - φ a)) +
        (∑ a : Fin d, ∑ b ∈ Finset.univ.filter (fun b : Fin d => b < a),
          T a b * r a * r b * Real.sin (φ b - φ a)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hdiag a, zero_mul, zero_mul, zero_mul,
      zero_add]
    have hunion : Finset.univ.erase a =
        Finset.univ.filter (fun b : Fin d => a < b) ∪
        Finset.univ.filter (fun b : Fin d => b < a) := by
      ext b
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_filter, true_and]
      exact ne_iff_gt_or_lt
    have hdisj : Disjoint (Finset.univ.filter (fun b : Fin d => a < b))
        (Finset.univ.filter (fun b : Fin d => b < a)) := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      exact lt_asymm (Finset.mem_filter.mp hb1).2 (Finset.mem_filter.mp hb2).2
    rw [hunion, Finset.sum_union hdisj]
  have hswap :
      ∑ a : Fin d, ∑ b ∈ Finset.univ.filter (fun b : Fin d => b < a),
          T a b * r a * r b * Real.sin (φ b - φ a) =
        ∑ b : Fin d, ∑ a ∈ Finset.univ.filter (fun a : Fin d => b < a),
          T b a * r b * r a * Real.sin (φ a - φ b) := by
    have h1 : ∀ a, ∑ b ∈ Finset.univ.filter (fun b : Fin d => b < a),
        T a b * r a * r b * Real.sin (φ b - φ a) =
        ∑ b : Fin d, if b < a then T a b * r a * r b * Real.sin (φ b - φ a) else 0 := fun a =>
      Finset.sum_filter _ _
    have h2 : ∀ b, ∑ a ∈ Finset.univ.filter (fun a : Fin d => b < a),
        T b a * r b * r a * Real.sin (φ a - φ b) =
        ∑ a : Fin d, if b < a then T b a * r b * r a * Real.sin (φ a - φ b) else 0 := fun b =>
      Finset.sum_filter _ _
    simp_rw [h1, h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    by_cases hba : b < a
    · simp only [hba, ↓reduceIte]; exact hsym b a
    · simp [hba]
  have hpair :
      ∑ a : Fin d, ∑ b ∈ Finset.univ.filter (fun b : Fin d => a < b),
          T a b * r a * r b * Real.sin (φ b - φ a) =
        ∑ p : UpperPair d, T p.1.1 p.1.2 * r p.1.1 * r p.1.2 * Real.sin (φ p.1.2 - φ p.1.1) := by
    symm
    let S : Finset (Fin d × Fin d) := Finset.univ.filter fun q => q.1 < q.2
    let e : UpperPair d ≃ S := Equiv.subtypeEquivRight fun q => by simp [S]
    rw [Fintype.sum_equiv e
      (fun p : UpperPair d =>
        T p.1.1 p.1.2 * r p.1.1 * r p.1.2 * Real.sin (φ p.1.2 - φ p.1.1))
      (fun q : S => T q.1.1 q.1.2 * r q.1.1 * r q.1.2 * Real.sin (φ q.1.2 - φ q.1.1))
      (fun _ => rfl)]
    rw [Finset.sum_coe_sort S
      (fun q : Fin d × Fin d => T q.1 q.2 * r q.1 * r q.2 * Real.sin (φ q.2 - φ q.1)),
      Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => (Finset.sum_filter _ _).symm
  rw [hsplit, hswap, hpair]; ring

/-- **Deng et al. (2018) sharp tournament skew-spectral bound and uniqueness** (Main text Eq. (7),
Supplemental Material Eq. (S8)): for every $d \ge 2$ and every tournament sign pattern $x$,
$\|T_x\|_{\mathrm{op}} \le \cot\!\left(\frac{\pi}{2d}\right)$, with equality if and only if
$T_x$ is equivalent to the transitive tournament $T_{\mathrm{tr}}$ under vertex switching and
relabeling. -/
theorem tournament_opNorm_le_cot_and_eq_iff {d : ℕ} (hd : 2 ≤ d) (x : UpperPair d → Bool) :
    ‖tournamentMatrix x‖ ≤ Real.cot (Real.pi / (2 * (d : ℝ))) ∧
    (‖tournamentMatrix x‖ = Real.cot (Real.pi / (2 * (d : ℝ))) ↔
      IsSwitchingRelabelingEquiv (tournamentMatrix x) (transitiveTournament d)) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨v, hv_norm, hv_eig⟩ :=
    exists_unit_eigenvector_neg_I_smul hd1 (tournamentMatrix_transpose x)
  -- Switch signs so every coordinate lies in the upper half-plane `H_+`.
  let s : Fin d → Bool := fun a =>
    decide ((v.ofLp a).im < 0 ∨ ((v.ofLp a).im = 0 ∧ (v.ofLp a).re < 0))
  let w : Fin d → ℂ := fun a => (signVal (s a) : ℂ) * v.ofLp a
  have hw_uhp : ∀ a : Fin d, inUpperHalfPlane (w a) := by
    intro a
    dsimp only [w, s]
    by_cases hneg : (v.ofLp a).im < 0 ∨ ((v.ofLp a).im = 0 ∧ (v.ofLp a).re < 0)
    · simp only [hneg, decide_true, signVal_true, Complex.ofReal_neg, Complex.ofReal_one,
        neg_one_mul]
      rcases hneg with him | ⟨him, hre⟩
      · left; simp; linarith
      · right; simp [him]; linarith
    · simp only [hneg, decide_false, signVal_false, Complex.ofReal_one, one_mul]
      push Not at hneg
      rcases lt_or_eq_of_le hneg.1 with him | him
      · exact Or.inl him
      · exact Or.inr ⟨him.symm, hneg.2 him.symm⟩
  have hpolar : ∀ a : Fin d, ∃ φ : ℝ, 0 ≤ φ ∧ φ < Real.pi ∧
      w a = (‖w a‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) :=
    fun a => exists_polar_of_inUpperHalfPlane (hw_uhp a)
  choose φ hφ_nn hφ_lt hw_eq using hpolar
  -- Permute indices so `φ ∘ σ` is nondecreasing.
  let σ : Equiv.Perm (Fin d) := Tuple.sort φ
  have hφ_mono : Monotone (φ ∘ σ) := Tuple.monotone_sort φ
  -- Conjugate `T_x` by `P_σ * D_s`: entry `(a, b)` is `signVal (s (σ a)) * T_x (σ a) (σ b) *
  -- signVal (s (σ b))`.
  let T' : Matrix (Fin d) (Fin d) ℝ :=
    σ.permMatrix ℝ * switchDiag s * tournamentMatrix x * switchDiag s * (σ.permMatrix ℝ)ᵀ
  have hT'_equiv : IsSwitchingRelabelingEquiv (tournamentMatrix x) T' := ⟨σ, s, rfl⟩
  have hT'_skew : T'ᵀ = -T' := by
    rcases hT'_equiv.exists_signedPerm with ⟨Q, _, hQeq⟩
    rw [← hQeq]
    simp only [transpose_mul, transpose_transpose, tournamentMatrix_transpose, mul_neg, neg_mul,
      Matrix.mul_assoc]
  have hT'_entry : ∀ a b : Fin d,
      T' a b = signVal (s (σ a)) * tournamentMatrix x (σ a) (σ b) * signVal (s (σ b)) := by
    intro a b
    have hL : ∀ (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d),
        (σ.permMatrix ℝ * A) i j = A (σ i) j := by
      intro A i j
      rw [Matrix.mul_apply, Finset.sum_eq_single (σ i)]
      · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def]
      · intro k _ hk
        simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
          hk.symm]
      · intro h; exact absurd (mem_univ _) h
    have hR : ∀ (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d),
        (A * (σ.permMatrix ℝ)ᵀ) i j = A i (σ j) := by
      intro A i j
      rw [Matrix.mul_apply, Finset.sum_eq_single (σ j)]
      · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def]
      · intro k _ hk
        simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
          hk.symm]
      · intro h; exact absurd (mem_univ _) h
    dsimp only [T']
    rw [hR, Matrix.mul_assoc (σ.permMatrix ℝ), Matrix.mul_assoc (σ.permMatrix ℝ), hL]
    simp only [switchDiag, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hT'_le_one : ∀ p : UpperPair d, T' p.1.1 p.1.2 ≤ 1 := by
    intro p
    rw [hT'_entry]
    have hne : σ p.1.1 ≠ σ p.1.2 := fun h => ne_of_lt p.2 (σ.injective h)
    have htabs : |tournamentMatrix x (σ p.1.1) (σ p.1.2)| = 1 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [tournamentMatrix_apply_of_lt x hlt, abs_signVal]
      · rw [tournamentMatrix_apply_of_gt x hgt, abs_neg, abs_signVal]
    have habs : |signVal (s (σ p.1.1)) * tournamentMatrix x (σ p.1.1) (σ p.1.2) *
        signVal (s (σ p.1.2))| = 1 := by
      rw [abs_mul, abs_mul, abs_signVal, abs_signVal, htabs]; norm_num
    exact (abs_le.mp habs.le).2
  -- Define permuted unit vector `u a = w (σ a)`.
  let u : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (fun a => w (σ a))
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = ‖v‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, u]
      rw [Equiv.sum_comp σ (fun a => ‖w a‖ ^ 2)]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [w, abs_signVal]
    nlinarith [norm_nonneg u, hv_norm]
  have hu_eig : ((-Complex.I) • T'.map Complex.ofReal) *ᵥ u.ofLp =
      (‖tournamentMatrix x‖ : ℂ) • u.ofLp := by
    ext a
    rw [Matrix.smul_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Matrix.map_apply, u, hT'_entry, w]
    have hsum :
        ∑ b : Fin d, ((signVal (s (σ a)) * tournamentMatrix x (σ a) (σ b) *
            signVal (s (σ b)) : ℝ) : ℂ) * ((signVal (s (σ b)) : ℂ) * v.ofLp (σ b)) =
          (signVal (s (σ a)) : ℂ) *
            ∑ b : Fin d, (tournamentMatrix x (σ a) b : ℂ) * v.ofLp b := by
      rw [Finset.mul_sum,
        ← Equiv.sum_comp σ (fun b => (signVal (s (σ a)) : ℂ) *
          ((tournamentMatrix x (σ a) b : ℂ) * v.ofLp b))]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hsq : (signVal (s (σ b)) : ℂ) * (signVal (s (σ b)) : ℂ) = 1 := by
        exact_mod_cast signVal_mul_self (s (σ b))
      push_cast
      linear_combination (signVal (s (σ a)) : ℂ) * (tournamentMatrix x (σ a) (σ b) : ℂ) *
        v.ofLp (σ b) * hsq
    rw [hsum]
    have hv_a := congrFun hv_eig (σ a)
    rw [Matrix.smul_mulVec] at hv_a
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply] at hv_a
    calc
      (-Complex.I) * ((signVal (s (σ a)) : ℂ) * ∑ b, (tournamentMatrix x (σ a) b : ℂ) * v.ofLp b)
        = (signVal (s (σ a)) : ℂ) * ((-Complex.I) * ∑ b,
          (tournamentMatrix x (σ a) b : ℂ) * v.ofLp b) :=
            by ring
      _ = (signVal (s (σ a)) : ℂ) * ((‖tournamentMatrix x‖ : ℂ) * v.ofLp (σ a)) := by rw [hv_a]
      _ = (‖tournamentMatrix x‖ : ℂ) * ((signVal (s (σ a)) : ℂ) * v.ofLp (σ a)) := by ring
  have hnorm_ray : ‖tournamentMatrix x‖ =
      (inner ℂ u (((-Complex.I) • T'.map Complex.ofReal).toEuclideanLin u)).re := by
    have hlin : (((-Complex.I) • T'.map Complex.ofReal).toEuclideanLin u) =
        (‖tournamentMatrix x‖ : ℂ) • u := by
      ext a; exact congrFun hu_eig a
    rw [hlin, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm]
    simp
  have hu_polar : ∀ a : Fin d,
      u.ofLp a = (‖u.ofLp a‖ : ℂ) * Complex.exp ((φ (σ a) : ℂ) * Complex.I) := fun a => hw_eq (σ a)
  have hray_T' :=
    re_inner_neg_I_smul_skew hT'_skew u (fun a => ‖u.ofLp a‖) (fun a => φ (σ a)) hu_polar
  have hray_tr := re_inner_neg_I_smul_skew (tournamentMatrix_transpose (transitivePattern d))
    u (fun a => ‖u.ofLp a‖) (fun a => φ (σ a)) hu_polar
  have hsin_nn : ∀ p : UpperPair d, 0 ≤ Real.sin (φ (σ p.1.2) - φ (σ p.1.1)) := by
    intro p
    have hle : φ (σ p.1.1) ≤ φ (σ p.1.2) := hφ_mono p.2.le
    exact Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hle)
      (by linarith [hφ_nn (σ p.1.1), hφ_lt (σ p.1.2)])
  have hle_tr : ‖tournamentMatrix x‖ ≤
      (inner ℂ u
        (((-Complex.I) • (transitiveTournament d).map Complex.ofReal).toEuclideanLin u)).re := by
    rw [hnorm_ray, hray_T', transitiveTournament, hray_tr]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) (by norm_num)
    rw [tournamentMatrix_apply_of_lt _ p.2, transitivePattern_apply, signVal_false, one_mul]
    have hfac : 0 ≤ ‖u.ofLp p.1.1‖ * ‖u.ofLp p.1.2‖ * Real.sin (φ (σ p.1.2) - φ (σ p.1.1)) := by
      positivity [hsin_nn p]
    have h1 := hT'_le_one p
    nlinarith
  have htr_bound := transitiveTournament_rayleigh_le hd u hu_norm
  refine ⟨hle_tr.trans htr_bound.1, ?_⟩
  constructor
  · intro heq
    have htr_eq :
        (inner ℂ u
          (((-Complex.I) • (transitiveTournament d).map Complex.ofReal).toEuclideanLin u)).re =
          Real.cot (Real.pi / (2 * (d : ℝ))) := le_antisymm htr_bound.1 (heq ▸ hle_tr)
    obtain ⟨c, hc_norm, hu_eq⟩ := htr_bound.2 htr_eq
    -- Write `c = exp (γ * I)` with `γ ∈ [0, 2π)` and deduce `γ ∈ [0, π/d)`.
    let γ : ℝ := if Complex.arg c < 0 then Complex.arg c + 2 * Real.pi else Complex.arg c
    have hγ_nn : 0 ≤ γ := by
      dsimp only [γ]; split_ifs with h
      · linarith [Complex.neg_pi_lt_arg c]
      · linarith
    have hγ_lt_2pi : γ < 2 * Real.pi := by
      dsimp only [γ]; split_ifs with h
      · linarith
      · linarith [Complex.arg_le_pi c, Real.pi_pos]
    have hc_exp : c = Complex.exp ((γ : ℂ) * Complex.I) := by
      have h1 := (Complex.norm_mul_exp_arg_mul_I c).symm
      rw [hc_norm, Complex.ofReal_one, one_mul] at h1
      dsimp only [γ]
      split_ifs with h
      · push_cast; rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]; exact h1
      · exact h1
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
    have hu_formula : ∀ a : Fin d,
        u.ofLp a = (((Real.sqrt d : ℝ)⁻¹ : ℝ) : ℂ) *
          Complex.exp (((γ + Real.pi * (a.val : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I) := by
      intro a
      rw [hu_eq]
      change c * (fourierVec d ⟨0, by omega⟩).ofLp a = _
      rw [hc_exp]
      simp only [fourierVec, WithLp.ofLp_toLp, Nat.mul_zero, zero_add, Nat.cast_one, one_mul]
      calc
        Complex.exp ((γ : ℂ) * Complex.I) *
            ((((Real.sqrt d : ℝ)⁻¹ : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((Real.pi * (a.val : ℝ) / (d : ℝ) : ℝ) : ℂ)))
          = (((Real.sqrt d : ℝ)⁻¹ : ℝ) : ℂ) *
              (Complex.exp ((γ : ℂ) * Complex.I) *
                Complex.exp (((Real.pi * (a.val : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I)) := by
              rw [mul_comm Complex.I]; ring
        _ = _ := by rw [← Complex.exp_add, ← add_mul]; push_cast; rfl
    have hnot_uhp_of_mem : ∀ β : ℝ, Real.pi ≤ β → β < 2 * Real.pi →
        ¬ inUpperHalfPlane ((((Real.sqrt d : ℝ)⁻¹ : ℝ) : ℂ) *
          Complex.exp ((β : ℂ) * Complex.I)) := by
      intro β hβ1 hβ2 huhp
      have hre : ((((Real.sqrt d : ℝ)⁻¹ : ℝ) : ℂ) * Complex.exp ((β : ℂ) * Complex.I)).re =
          (Real.sqrt d)⁻¹ * Real.cos β := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
        ring
      have him : ((((Real.sqrt d : ℝ)⁻¹ : ℝ) : ℂ) * Complex.exp ((β : ℂ) * Complex.I)).im =
          (Real.sqrt d)⁻¹ * Real.sin β := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im]
        ring
      rcases eq_or_lt_of_le hβ1 with rfl | hβ_gt
      · rw [Real.sin_pi, mul_zero] at him
        rw [Real.cos_pi, mul_neg_one] at hre
        rcases huhp with h1 | ⟨_, h2⟩
        · linarith
        · have : (0 : ℝ) < (Real.sqrt d)⁻¹ := inv_pos.mpr hsqrt_pos
          linarith
      · have hsin_neg : Real.sin β < 0 := by
          have h1 : Real.sin (β - Real.pi) > 0 :=
            Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hβ_gt) (by linarith)
          rw [Real.sin_sub_pi] at h1
          linarith
        have him_neg :
            ((((Real.sqrt d : ℝ)⁻¹ : ℝ) : ℂ) * Complex.exp ((β : ℂ) * Complex.I)).im < 0 := by
          rw [him]; exact mul_neg_of_pos_of_neg (inv_pos.mpr hsqrt_pos) hsin_neg
        rcases huhp with h1 | ⟨h1, _⟩ <;> linarith
    have hγ_lt_pi : γ < Real.pi := by
      by_contra hge
      push Not at hge
      have h0 : inUpperHalfPlane (u.ofLp ⟨0, by omega⟩) := hw_uhp (σ ⟨0, by omega⟩)
      rw [hu_formula ⟨0, by omega⟩] at h0
      simp only [Nat.cast_zero, mul_zero, zero_div, add_zero] at h0
      exact hnot_uhp_of_mem γ hge hγ_lt_2pi h0
    have hγ_lt_step : γ < Real.pi / (d : ℝ) := by
      by_contra hge
      push Not at hge
      let amax : Fin d := ⟨d - 1, by omega⟩
      have hm : inUpperHalfPlane (u.ofLp amax) := hw_uhp (σ amax)
      rw [hu_formula amax] at hm
      have hval : ((amax.val : ℝ)) = (d : ℝ) - 1 := by
        dsimp [amax]; rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      have hβ1 : Real.pi ≤ γ + Real.pi * (amax.val : ℝ) / (d : ℝ) := by
        rw [hval]
        have : Real.pi * ((d : ℝ) - 1) / (d : ℝ) = Real.pi - Real.pi / (d : ℝ) := by
          field_simp [hd_pos.ne']
        linarith
      have hβ2 : γ + Real.pi * (amax.val : ℝ) / (d : ℝ) < 2 * Real.pi := by
        rw [hval]
        have : Real.pi * ((d : ℝ) - 1) / (d : ℝ) < Real.pi := by
          rw [div_lt_iff₀ hd_pos]; nlinarith [Real.pi_pos]
        linarith
      exact hnot_uhp_of_mem _ hβ1 hβ2 hm
    -- Identify `φ (σ a) = γ + π * a / d` and `‖u a‖ = (√d)⁻¹` for every `a`.
    have hu_norm_a : ∀ a : Fin d, ‖u.ofLp a‖ = (Real.sqrt d)⁻¹ := by
      intro a
      rw [hu_formula a, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hsqrt_pos), Complex.norm_exp_ofReal_mul_I, mul_one]
    have hφ_eq : ∀ a : Fin d, φ (σ a) = γ + Real.pi * (a.val : ℝ) / (d : ℝ) := by
      intro a
      have heq_a : Complex.exp ((φ (σ a) : ℂ) * Complex.I) =
          Complex.exp (((γ + Real.pi * (a.val : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I) := by
        have h1 := hu_polar a
        rw [hu_norm_a a, hu_formula a] at h1
        have hne : (((Real.sqrt d : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (inv_ne_zero hsqrt_pos.ne')
        exact (mul_left_cancel₀ hne h1).symm
      have harg1 : Complex.arg (Complex.exp ((φ (σ a) : ℂ) * Complex.I)) = φ (σ a) := by
        rw [Complex.exp_mul_I]
        exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [hφ_nn (σ a), Real.pi_pos],
          (hφ_lt (σ a)).le⟩
      have hα_nn : 0 ≤ γ + Real.pi * (a.val : ℝ) / (d : ℝ) := by positivity
      have hα_lt : γ + Real.pi * (a.val : ℝ) / (d : ℝ) < Real.pi := by
        have ha_le : (a.val : ℝ) ≤ (d : ℝ) - 1 := by
          have : a.val + 1 ≤ d := a.isLt
          have hcast : (a.val : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast this
          linarith
        have hstep : Real.pi * (a.val : ℝ) / (d : ℝ) ≤ Real.pi - Real.pi / (d : ℝ) := by
          have : Real.pi * ((d : ℝ) - 1) / (d : ℝ) = Real.pi - Real.pi / (d : ℝ) := by
            field_simp [hd_pos.ne']
          rw [← this]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left ha_le Real.pi_pos.le) hd_pos.le
        linarith
      have harg2 : Complex.arg (Complex.exp (((γ + Real.pi * (a.val : ℝ) / (d : ℝ) : ℝ) : ℂ) *
          Complex.I)) = γ + Real.pi * (a.val : ℝ) / (d : ℝ) := by
        rw [Complex.exp_mul_I]
        exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], hα_lt.le⟩
      rw [← harg1, heq_a, harg2]
    -- Every off-diagonal upper entry of `T'` must equal `1`!
    have hsum_eq0 :
        ∑ p : UpperPair d, (1 - T' p.1.1 p.1.2) *
          (‖u.ofLp p.1.1‖ * ‖u.ofLp p.1.2‖ * Real.sin (φ (σ p.1.2) - φ (σ p.1.1))) = 0 := by
      have h1 : 2 * ∑ p : UpperPair d, T' p.1.1 p.1.2 * ‖u.ofLp p.1.1‖ * ‖u.ofLp p.1.2‖ *
          Real.sin (φ (σ p.1.2) - φ (σ p.1.1)) =
        2 * ∑ p : UpperPair d, ‖u.ofLp p.1.1‖ * ‖u.ofLp p.1.2‖ *
          Real.sin (φ (σ p.1.2) - φ (σ p.1.1)) := by
        have hL : 2 * ∑ p : UpperPair d, T' p.1.1 p.1.2 * ‖u.ofLp p.1.1‖ * ‖u.ofLp p.1.2‖ *
            Real.sin (φ (σ p.1.2) - φ (σ p.1.1)) = Real.cot (Real.pi / (2 * (d : ℝ))) := by
          rw [← hray_T', ← hnorm_ray, heq]
        have hR : 2 * ∑ p : UpperPair d, ‖u.ofLp p.1.1‖ * ‖u.ofLp p.1.2‖ *
            Real.sin (φ (σ p.1.2) - φ (σ p.1.1)) = Real.cot (Real.pi / (2 * (d : ℝ))) := by
          rw [← htr_eq, transitiveTournament, hray_tr]
          congr 1
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [tournamentMatrix_apply_of_lt _ p.2, transitivePattern_apply, signVal_false, one_mul]
        linarith
      have h2 :
          ∑ p : UpperPair d, (1 - T' p.1.1 p.1.2) *
            (‖u.ofLp p.1.1‖ * ‖u.ofLp p.1.2‖ * Real.sin (φ (σ p.1.2) - φ (σ p.1.1))) =
          (∑ p : UpperPair d, ‖u.ofLp p.1.1‖ * ‖u.ofLp p.1.2‖ *
            Real.sin (φ (σ p.1.2) - φ (σ p.1.1))) -
          (∑ p : UpperPair d, T' p.1.1 p.1.2 * ‖u.ofLp p.1.1‖ * ‖u.ofLp p.1.2‖ *
            Real.sin (φ (σ p.1.2) - φ (σ p.1.1))) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
      linarith
    have hT'_eq_tr : T' = transitiveTournament d := by
      ext a b
      rcases lt_trichotomy a b with hab | rfl | hba
      · let p : UpperPair d := ⟨(a, b), hab⟩
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ =>
          mul_nonneg (sub_nonneg.mpr (hT'_le_one q))
            (by positivity [hsin_nn q]))).mp hsum_eq0 p (Finset.mem_univ p)
        have hdiff_pos : 0 < φ (σ b) - φ (σ a) := by
          rw [hφ_eq b, hφ_eq a]
          have hlt : (a.val : ℝ) < (b.val : ℝ) := by exact_mod_cast hab
          have : (γ + Real.pi * (b.val : ℝ) / (d : ℝ)) - (γ + Real.pi * (a.val : ℝ) / (d : ℝ)) =
              Real.pi * ((b.val : ℝ) - (a.val : ℝ)) / (d : ℝ) := by ring
          rw [this]; positivity
        have hdiff_lt_pi : φ (σ b) - φ (σ a) < Real.pi := by
          linarith [hφ_nn (σ a), hφ_lt (σ b)]
        have hpos_fac : 0 < ‖u.ofLp a‖ * ‖u.ofLp b‖ * Real.sin (φ (σ b) - φ (σ a)) := by
          rw [hu_norm_a a, hu_norm_a b]
          exact mul_pos (mul_pos (inv_pos.mpr hsqrt_pos) (inv_pos.mpr hsqrt_pos))
            (Real.sin_pos_of_pos_of_lt_pi hdiff_pos hdiff_lt_pi)
        have h1 : 1 - T' a b = 0 := (mul_eq_zero.mp hterm0).resolve_right hpos_fac.ne'
        rw [transitiveTournament, tournamentMatrix_apply_of_lt _ hab, transitivePattern_apply,
          signVal_false]
        linarith
      · have hdiag : T' a a = 0 := by
          have h := congrFun (congrFun hT'_skew a) a; simp only [transpose_apply,
            Matrix.neg_apply] at h
          linarith
        rw [hdiag, transitiveTournament, tournamentMatrix_diag]
      · let p : UpperPair d := ⟨(b, a), hba⟩
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun q _ =>
          mul_nonneg (sub_nonneg.mpr (hT'_le_one q))
            (by positivity [hsin_nn q]))).mp hsum_eq0 p (Finset.mem_univ p)
        have hdiff_pos : 0 < φ (σ a) - φ (σ b) := by
          rw [hφ_eq a, hφ_eq b]
          have hlt : (b.val : ℝ) < (a.val : ℝ) := by exact_mod_cast hba
          have : (γ + Real.pi * (a.val : ℝ) / (d : ℝ)) - (γ + Real.pi * (b.val : ℝ) / (d : ℝ)) =
              Real.pi * ((a.val : ℝ) - (b.val : ℝ)) / (d : ℝ) := by ring
          rw [this]; positivity
        have hdiff_lt_pi : φ (σ a) - φ (σ b) < Real.pi := by
          linarith [hφ_nn (σ b), hφ_lt (σ a)]
        have hpos_fac : 0 < ‖u.ofLp b‖ * ‖u.ofLp a‖ * Real.sin (φ (σ a) - φ (σ b)) := by
          rw [hu_norm_a b, hu_norm_a a]
          exact mul_pos (mul_pos (inv_pos.mpr hsqrt_pos) (inv_pos.mpr hsqrt_pos))
            (Real.sin_pos_of_pos_of_lt_pi hdiff_pos hdiff_lt_pi)
        have h1 : 1 - T' b a = 0 := (mul_eq_zero.mp hterm0).resolve_right hpos_fac.ne'
        have hsk : T' a b = -T' b a := by
          have h := congrFun (congrFun hT'_skew b) a; simpa using h
        rw [transitiveTournament, tournamentMatrix_apply_of_gt _ hba, transitivePattern_apply,
          signVal_false]
        linarith
    rwa [← hT'_eq_tr]
  · intro hequiv
    rw [hequiv.opNorm_eq, transitiveTournament_opNorm hd]


end Papers.arxiv_2608_25151
