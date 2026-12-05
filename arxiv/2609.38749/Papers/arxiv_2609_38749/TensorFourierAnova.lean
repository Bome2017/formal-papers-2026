module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, Jingchun Shao, "Worst-Case
   Completion of Tensors with Approximately Few ANOVA Terms", arXiv:2609.38749,
   https://arxiv.org/abs/2609.38749. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import Papers.arxiv_2609_38749.AnovaProjection

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Tensor Discrete Fourier Transform and ANOVA Diagonalization

This module formalizes the kernel-intersection necessity remark (Section 2.2, Footnote 1) and the
FFT-based ANOVA diagonalization of Section 2.3 (Theorem `\label{ThmCheapANOVAS}`, Corollary
`\label{CorCompPi<=s}`) of Simon Foucart and Jingchun Shao, *Worst-Case Completion of Tensors with
Approximately Few ANOVA Terms* (`arXiv:2609.38749`), entirely under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2609.38749».not_bddAbove_localError_of_ker_inf_ne_bot`,
  `Papers.«arxiv-2609.38749».not_bddAbove_globalError_of_ker_inf_ne_bot`,
  `Papers.«arxiv-2609.38749».ker_inf_eq_bot_of_bddAbove_localError`,
  `Papers.«arxiv-2609.38749».ker_inf_eq_bot_of_bddAbove_globalError`:
  Footnote 1 on unbounded worst-case errors when $\ker(T) \cap \ker(\Lambda) \neq \{0\}$.
- `Papers.«arxiv-2609.38749».tensorAddChar`, `Papers.«arxiv-2609.38749».tensorAddCharEquiv`,
  `Papers.«arxiv-2609.38749».tensorFourierVec`, `Papers.«arxiv-2609.38749».tensorDFT`,
  `Papers.«arxiv-2609.38749».tensorHadamard`, `Papers.«arxiv-2609.38749».tensorAnovaMask`,
  `Papers.«arxiv-2609.38749».tensorAnovaTruncMask`, `Papers.«arxiv-2609.38749».ofRealTensor`:
  product characters, unitary $d$-mode DFT, Hadamard product, binary masks, and real embedding.
- `Papers.«arxiv-2609.38749».tensorAnovaTermProj_eq_dft_mask`,
  `Papers.«arxiv-2609.38749».tensorAnovaTruncProj_eq_dft_mask`:
  Theorem `\label{ThmCheapANOVAS}` and Corollary `\label{CorCompPi<=s}`.

## Source correspondence

Corresponds to `OR_ANOVA.tex` (`arXiv:2609.38749`):
- Section 2.2, Footnote 1 (L648-653).
- Section 2.3, Theorem (`\label{ThmCheapANOVAS}`, L765-824) and Corollary
  (`\label{CorCompPi<=s}`, L839-874).
-/

public section

open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2609_38749

/-! ### 1. Necessity of Trivial Kernel Intersection (Section 2.2, Footnote 1) -/

section KernelIntersectionNecessity

variable {𝕜 F H Y : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- **Section 2.2, Footnote 1 (local worst-case error)**: if
$\ker(T) \cap \ker(\Lambda) \neq \{0\}$, then for any feasible measurement $y$ and recovery point
$g$, the local error set $\{ \|f - g\| : \|Tf\| \le 1,\, \Lambda f = y \}$ is unbounded above. -/
theorem not_bddAbove_localError_of_ker_inf_ne_bot (T : F →L[𝕜] H) (Λ : F →L[𝕜] Y)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap ≠ ⊥) {y : Y}
    (hy : ∃ f₀ : F, ‖T f₀‖ ≤ 1 ∧ Λ f₀ = y) (g : F) :
    ¬ BddAbove {r : ℝ | ∃ f : F, ‖T f‖ ≤ 1 ∧ Λ f = y ∧ r = ‖f - g‖} := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker] at hv
  obtain ⟨hvT, hvΛ⟩ := hv
  change T v = 0 at hvT; change Λ v = 0 at hvΛ
  obtain ⟨f₀, hf₀T, hf₀Λ⟩ := hy
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  rintro ⟨M, hM⟩
  let t : ℝ := (max M 0 + ‖f₀ - g‖ + 1) / ‖v‖
  let f : F := f₀ + (t : 𝕜) • v
  have hfT : ‖T f‖ ≤ 1 := by simpa [f, map_add, map_smul, hvT] using hf₀T
  have hfΛ : Λ f = y := by simp [f, map_add, map_smul, hvΛ, hf₀Λ]
  have hle : ‖f - g‖ ≤ M := hM ⟨f, hfT, hfΛ, rfl⟩
  have hnorm_tv : ‖(t : 𝕜) • v‖ = max M 0 + ‖f₀ - g‖ + 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    dsimp [t]; field_simp [hv_pos.ne']
  have htri := norm_add_le (f - g) (-(f₀ - g))
  have hsub : (f - g) + -(f₀ - g) = (t : 𝕜) • v := by dsimp [f]; abel
  rw [hsub, norm_neg, hnorm_tv] at htri
  linarith [le_max_left M 0]

/-- **Section 2.2, Footnote 1 (global worst-case error)**: if
$\ker(T) \cap \ker(\Lambda) \neq \{0\}$, then for every recovery map $\Delta : Y \to F$, the
global error set $\{ \|f - \Delta(\Lambda f)\| : \|Tf\| \le 1 \}$ is unbounded above. -/
theorem not_bddAbove_globalError_of_ker_inf_ne_bot (T : F →L[𝕜] H) (Λ : F →L[𝕜] Y)
    (hker : LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap ≠ ⊥) (Δ : Y → F) :
    ¬ BddAbove {r : ℝ | ∃ f : F, ‖T f‖ ≤ 1 ∧ r = ‖f - Δ (Λ f)‖} := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  rw [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.mem_ker] at hv
  obtain ⟨hvT, hvΛ⟩ := hv
  change T v = 0 at hvT; change Λ v = 0 at hvΛ
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  rintro ⟨M, hM⟩
  let t : ℝ := (max M 0 + ‖Δ 0‖ + 1) / ‖v‖
  let f : F := (t : 𝕜) • v
  have hfT : ‖T f‖ ≤ 1 := by simp [f, map_smul, hvT]
  have hfΛ : Λ f = 0 := by simp [f, map_smul, hvΛ]
  have hle : ‖f - Δ (Λ f)‖ ≤ M := hM ⟨f, hfT, rfl⟩
  have hnorm_f : ‖f‖ = max M 0 + ‖Δ 0‖ + 1 := by
    dsimp [f]
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    dsimp [t]; field_simp [hv_pos.ne']
  have htri := norm_add_le (f - Δ 0) (Δ 0)
  rw [sub_add_cancel, hnorm_f] at htri
  rw [hfΛ] at hle
  linarith [le_max_left M 0]

/-- Contrapositive form of Footnote 1 for local worst-case error. -/
theorem ker_inf_eq_bot_of_bddAbove_localError (T : F →L[𝕜] H) (Λ : F →L[𝕜] Y) {y : Y}
    (hy : ∃ f₀ : F, ‖T f₀‖ ≤ 1 ∧ Λ f₀ = y) (g : F)
    (hbdd : BddAbove {r : ℝ | ∃ f : F, ‖T f‖ ≤ 1 ∧ Λ f = y ∧ r = ‖f - g‖}) :
    LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥ := by
  by_contra hne; exact not_bddAbove_localError_of_ker_inf_ne_bot T Λ hne hy g hbdd

/-- Contrapositive form of Footnote 1 for global worst-case error. -/
theorem ker_inf_eq_bot_of_bddAbove_globalError (T : F →L[𝕜] H) (Λ : F →L[𝕜] Y) (Δ : Y → F)
    (hbdd : BddAbove {r : ℝ | ∃ f : F, ‖T f‖ ≤ 1 ∧ r = ‖f - Δ (Λ f)‖}) :
    LinearMap.ker T.toLinearMap ⊓ LinearMap.ker Λ.toLinearMap = ⊥ := by
  by_contra hne; exact not_bddAbove_globalError_of_ker_inf_ne_bot T Λ hne Δ hbdd

end KernelIntersectionNecessity

/-! ### 2. Multi-Mode Discrete Fourier Transform and ANOVA Diagonalization (Section 2.3) -/

section TensorDFT

variable {d : ℕ}

/-- Product additive character
$\chi_{\mathbf{k}}(\mathbf{i}) = \prod_{j=1}^d e^{2\pi i k_j i_j / n_j}$ on `TensorIdx n`. -/
noncomputable def tensorAddChar (n : Fin d → ℕ) [∀ j, NeZero (n j)] (k : TensorIdx n) :
    AddChar (TensorIdx n) ℂ where
  toFun i := ∏ j : Fin d, ZMod.stdAddCharHom (k j) (i j)
  map_zero_eq_one' := by simp
  map_add_eq_mul' i₁ i₂ := by
    simp only [Pi.add_apply, AddChar.map_add_eq_mul, Finset.prod_mul_distrib]

/-- Function-level defining equation for `tensorAddChar`. -/
theorem tensorAddChar_def (n : Fin d → ℕ) [∀ j, NeZero (n j)] (k : TensorIdx n) :
    (tensorAddChar n k : TensorIdx n → ℂ) =
      fun i ↦ ∏ j : Fin d, ZMod.stdAddCharHom (k j) (i j) := by
  unfold tensorAddChar; rfl

/-- Pointwise evaluation formula for `tensorAddChar`. -/
@[simp, grind =]
theorem tensorAddChar_apply (n : Fin d → ℕ) [∀ j, NeZero (n j)] (k i : TensorIdx n) :
    tensorAddChar n k i = ∏ j : Fin d, ZMod.stdAddCharHom (k j) (i j) := by
  unfold tensorAddChar; rfl

/-- The zero multi-frequency induces the trivial additive character on `TensorIdx n`. -/
@[simp]
theorem tensorAddChar_zero (n : Fin d → ℕ) [∀ j, NeZero (n j)] :
    tensorAddChar n (0 : TensorIdx n) = 0 := by ext i; simp

/-- Additivity of `tensorAddChar` in the frequency argument. -/
theorem tensorAddChar_add (n : Fin d → ℕ) [∀ j, NeZero (n j)] (k₁ k₂ : TensorIdx n) :
    tensorAddChar n (k₁ + k₂) = tensorAddChar n k₁ + tensorAddChar n k₂ := by
  ext i
  simp only [AddChar.add_apply, tensorAddChar_apply, Pi.add_apply, ZMod.stdAddCharHom_add,
    Finset.prod_mul_distrib]

/-- Negation equivariance of `tensorAddChar` in the frequency argument. -/
theorem tensorAddChar_neg (n : Fin d → ℕ) [∀ j, NeZero (n j)] (k : TensorIdx n) :
    tensorAddChar n (-k) = -tensorAddChar n k := by
  ext i
  simp only [AddChar.neg_apply, tensorAddChar_apply, Pi.neg_apply, ZMod.stdAddCharHom_neg]

/-- Injectivity of the multi-frequency character map `tensorAddChar n`. -/
theorem tensorAddChar_injective (n : Fin d → ℕ) [∀ j, NeZero (n j)] :
    Function.Injective (tensorAddChar n) := by
  intro k₁ k₂ h; ext j; apply ZMod.stdAddCharHom_injective; ext a
  have ha := DFunLike.congr_fun h (Function.update (0 : TensorIdx n) j a)
  simp only [tensorAddChar_apply] at ha
  have hprod (k : TensorIdx n) :
      ∏ l : Fin d, ZMod.stdAddCharHom (k l) (Function.update (0 : TensorIdx n) j a l) =
        ZMod.stdAddCharHom (k j) a := by
    rw [Finset.prod_eq_single j]
    · simp
    · intro l _ hlj; simp [Function.update_of_ne hlj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rwa [hprod k₁, hprod k₂] at ha

private noncomputable def tensorAddCharHom (n : Fin d → ℕ) [∀ j, NeZero (n j)] :
    TensorIdx n →+ AddChar (TensorIdx n) ℂ where
  toFun := tensorAddChar n
  map_zero' := tensorAddChar_zero n
  map_add' := tensorAddChar_add n

private theorem tensorAddCharHom_bijective (n : Fin d → ℕ) [∀ j, NeZero (n j)] :
    Function.Bijective (tensorAddCharHom n) := by
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨tensorAddChar_injective n, AddChar.card_eq.symm⟩

/-- Canonical Pontryagin self-duality isomorphism `TensorIdx n ≃+ AddChar (TensorIdx n) ℂ`. -/
noncomputable def tensorAddCharEquiv (n : Fin d → ℕ) [∀ j, NeZero (n j)] :
    TensorIdx n ≃+ AddChar (TensorIdx n) ℂ :=
  AddEquiv.ofBijective (tensorAddCharHom n) (tensorAddCharHom_bijective n)

/-- Function-level defining equation for `tensorAddCharEquiv`. -/
theorem tensorAddCharEquiv_def (n : Fin d → ℕ) [∀ j, NeZero (n j)] :
    (tensorAddCharEquiv n : TensorIdx n → AddChar (TensorIdx n) ℂ) = tensorAddChar n := by
  unfold tensorAddCharEquiv tensorAddCharHom; rfl

/-- Pointwise evaluation formula for `tensorAddCharEquiv`. -/
@[simp, grind =]
theorem tensorAddCharEquiv_apply (n : Fin d → ℕ) [∀ j, NeZero (n j)] (k : TensorIdx n) :
    tensorAddCharEquiv n k = tensorAddChar n k := by
  unfold tensorAddCharEquiv tensorAddCharHom; rfl

@[simp]
theorem tensorAddCharEquiv_symm_tensorAddChar (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (k : TensorIdx n) :
    (tensorAddCharEquiv n).symm (tensorAddChar n k) = k := by
  rw [← tensorAddCharEquiv_apply]
  exact (tensorAddCharEquiv n).symm_apply_apply k

/-- Cardinality of `TensorIdx n` equals `∏ j, n j`. -/
theorem card_tensorIdx (n : Fin d → ℕ) [∀ j, NeZero (n j)] :
    Fintype.card (TensorIdx n) = ∏ j : Fin d, n j := by simp [Fintype.card_pi, ZMod.card]

theorem card_tensorIdx_cast_real (n : Fin d → ℕ) [∀ j, NeZero (n j)] :
    (Fintype.card (TensorIdx n) : ℝ) = ∏ j : Fin d, (n j : ℝ) := by
  rw [card_tensorIdx, Nat.cast_prod]

theorem sqrt_prod_ne_zero_complex (n : Fin d → ℕ) [∀ j, NeZero (n j)] :
    (Real.sqrt (∏ j : Fin d, (n j : ℝ)) : ℂ) ≠ 0 := by
  have hpos : 0 < ∏ j : Fin d, (n j : ℝ) :=
    Finset.prod_pos fun j _ ↦ Nat.cast_pos.mpr (NeZero.pos (n j))
  exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'

/-- Unnormalized $d$-dimensional Fourier basis vector $\phi_{\mathbf{k}}(\mathbf{i}) =
\chi_{\mathbf{k}}(\mathbf{i})$ on `TensorSpace ℂ n`. -/
noncomputable def tensorFourierVec (n : Fin d → ℕ) [∀ j, NeZero (n j)] (k : TensorIdx n) :
    TensorSpace ℂ n :=
  WithLp.toLp 2 fun i ↦ tensorAddChar n k i

/-- Defining equation for `tensorFourierVec`. -/
theorem tensorFourierVec_def (n : Fin d → ℕ) [∀ j, NeZero (n j)] (k : TensorIdx n) :
    tensorFourierVec n k = WithLp.toLp 2 fun i ↦ tensorAddChar n k i := by
  unfold tensorFourierVec; rfl

/-- Pointwise evaluation formula for `tensorFourierVec`. -/
@[simp, grind =]
theorem tensorFourierVec_apply (n : Fin d → ℕ) [∀ j, NeZero (n j)] (k i : TensorIdx n) :
    tensorFourierVec n k i = tensorAddChar n k i := by
  unfold tensorFourierVec; rfl

/-- Coordinate averaging of an unnormalized Fourier vector:
$P_{-\ell}(\phi_{\mathbf{k}}) = \phi_{\mathbf{k}}$ if $k_\ell = 0$ and $0$ otherwise. -/
theorem tensorCoordAvg_tensorFourierVec (n : Fin d → ℕ) [∀ j, NeZero (n j)] (l : Fin d)
    (k : TensorIdx n) :
    tensorCoordAvg ℂ n l (tensorFourierVec n k) =
      if k l = 0 then tensorFourierVec n k else 0 := by
  have hnl : (n l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne (n l))
  ext i
  rw [tensorCoordAvg_apply]
  have hsplit :
      ∑ a : ZMod (n l), tensorFourierVec n k (Function.update i l a) =
        (∑ a : ZMod (n l), ZMod.stdAddCharHom (k l) a) *
          ∏ j ∈ Finset.univ.erase l, ZMod.stdAddCharHom (k j) (i j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [tensorFourierVec_apply, tensorAddChar_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hsplit]
  by_cases hkl : k l = 0
  · have hsum : ∑ a : ZMod (n l), ZMod.stdAddCharHom (k l) a = (n l : ℂ) := by simp [hkl]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkl h), hsum, ← mul_assoc, inv_mul_cancel₀ hnl,
      one_mul, tensorFourierVec_apply, tensorAddChar_apply,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)]
    simp [hkl]
  · have hne : ZMod.stdAddCharHom (k l) ≠ 0 := fun h0 ↦
      hkl (ZMod.stdAddCharHom_injective (h0.trans ZMod.stdAddCharHom_zero.symm))
    have hsum : ∑ a : ZMod (n l), ZMod.stdAddCharHom (k l) a = 0 :=
      AddChar.sum_eq_zero_iff_ne_zero.mpr hne
    rw [hsum, zero_mul, mul_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hkl)]; rfl

private theorem commOpProd_tensorCoordAvg_tensorFourierVec (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (T : Finset (Fin d)) (k : TensorIdx n) :
    commOpProd (tensorCoordAvg ℂ n) (tensorCoordAvg_comm ℂ n) T (tensorFourierVec n k) =
      if ∀ l ∈ T, k l = 0 then tensorFourierVec n k else 0 := by
  induction T using Finset.induction with
  | empty => simp
  | @insert a T ha ih =>
    rw [commOpProd_insert _ _ ha, mul_apply_eq_comp, ih]
    by_cases hT : ∀ l ∈ T, k l = 0 <;> by_cases hall : ∀ l ∈ insert a T, k l = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hT h), ite_eq_left_iff.mpr (fun h ↦ absurd hall h),
        tensorCoordAvg_tensorFourierVec,
        ite_eq_left_iff.mpr (fun h ↦ absurd (hall a (Finset.mem_insert_self a T)) h)]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hT h), ite_eq_right_iff.mpr (fun h ↦ absurd h hall),
        tensorCoordAvg_tensorFourierVec]
      by_cases ha0 : k a = 0
      · exact absurd (fun l hl ↦ (Finset.mem_insert.mp hl).elim (fun h ↦ h ▸ ha0) (hT l)) hall
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha0)]
    · exact absurd (fun l hl ↦ hall l (Finset.mem_insert_of_mem hl)) hT
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hT),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hall), map_zero]

private theorem commOpProd_one_sub_tensorCoordAvg_tensorFourierVec (n : Fin d → ℕ)
    [∀ j, NeZero (n j)] (S : Finset (Fin d)) (k : TensorIdx n) :
    commOpProd (fun j ↦ 1 - tensorCoordAvg ℂ n j)
        (comm_one_sub (tensorCoordAvg ℂ n) (tensorCoordAvg_comm ℂ n)) S
        (tensorFourierVec n k) =
      if ∀ j ∈ S, k j ≠ 0 then tensorFourierVec n k else 0 := by
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    rw [commOpProd_insert _ _ ha, mul_apply_eq_comp, ih]
    by_cases hS : ∀ j ∈ S, k j ≠ 0 <;> by_cases hall : ∀ j ∈ insert a S, k j ≠ 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hS h), ite_eq_left_iff.mpr (fun h ↦ absurd hall h),
        sub_apply, one_apply_eq_self, tensorCoordAvg_tensorFourierVec,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (hall a (Finset.mem_insert_self a S))), sub_zero]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hS h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hall), sub_apply, one_apply_eq_self,
        tensorCoordAvg_tensorFourierVec]
      by_cases ha0 : k a = 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha0 h), sub_self]
      · exact absurd (fun j hj ↦ (Finset.mem_insert.mp hj).elim (fun h ↦ by rwa [h]) (hS j)) hall
    · exact absurd (fun j hj ↦ hall j (Finset.mem_insert_of_mem hj)) hS
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hS),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hall), map_zero]

/-- Unitary multi-mode discrete Fourier transform on `TensorSpace ℂ n` normalized by
$1 / \sqrt{\prod_{j=1}^d n_j}$, so that `(tensorDFT n).symm` maps canonical basis vectors to an
orthonormal Fourier basis. -/
noncomputable def tensorDFT (n : Fin d → ℕ) [∀ j, NeZero (n j)] :
    TensorSpace ℂ n ≃ₗᵢ[ℂ] TensorSpace ℂ n where
  toFun X := WithLp.toLp 2 fun k : TensorIdx n ↦
    (Real.sqrt (Fintype.card (TensorIdx n)) : ℂ)⁻¹ *
      AddChar.dft (WithLp.ofLp X) (tensorAddCharEquiv n k)
  invFun Y := WithLp.toLp 2 fun i : TensorIdx n ↦
    (Real.sqrt (Fintype.card (TensorIdx n)) : ℂ) *
      AddChar.dftInv (WithLp.ofLp Y ∘ (tensorAddCharEquiv n).symm) i
  map_add' X₁ X₂ := by
    ext k
    rw [PiLp.toLp_apply, PiLp.add_apply, PiLp.toLp_apply, PiLp.toLp_apply, WithLp.ofLp_add,
      AddChar.dft_add, Pi.add_apply, mul_add]
  map_smul' c X := by
    ext k
    rw [PiLp.toLp_apply, PiLp.smul_apply, PiLp.toLp_apply, WithLp.ofLp_smul, AddChar.dft_smul,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul, RingHom.id_apply]; ring
  left_inv X := by
    have hsqrt : (Real.sqrt (Fintype.card (TensorIdx n)) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
    ext i
    have hsmul :
        (fun k ↦ (Real.sqrt (Fintype.card (TensorIdx n)) : ℂ)⁻¹ *
            AddChar.dft (WithLp.ofLp X) (tensorAddCharEquiv n k)) ∘
          (tensorAddCharEquiv n).symm =
          (Real.sqrt (Fintype.card (TensorIdx n)) : ℂ)⁻¹ • AddChar.dft (WithLp.ofLp X) := by
      ext χ; simp only [Function.comp_apply, AddEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul]
    rw [PiLp.toLp_apply, WithLp.ofLp_toLp, hsmul, AddChar.dftInv_smul, AddChar.dftInv_dft,
      Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hsqrt]
  right_inv Y := by
    have hsqrt : (Real.sqrt (Fintype.card (TensorIdx n)) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'
    ext k
    have hsmul :
        (fun i ↦ (Real.sqrt (Fintype.card (TensorIdx n)) : ℂ) *
            AddChar.dftInv (WithLp.ofLp Y ∘ (tensorAddCharEquiv n).symm) i) =
          (Real.sqrt (Fintype.card (TensorIdx n)) : ℂ) •
            AddChar.dftInv (WithLp.ofLp Y ∘ (tensorAddCharEquiv n).symm) := rfl
    rw [PiLp.toLp_apply, WithLp.ofLp_toLp, hsmul, AddChar.dft_smul, AddChar.dft_dftInv,
      Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      (tensorAddCharEquiv n).symm_apply_apply, inv_mul_cancel_left₀ hsqrt]
  norm_map' X := by
    have hcard_ne : (Fintype.card (TensorIdx n) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    change ∑ k : TensorIdx n,
        ‖(WithLp.toLp 2 fun k' : TensorIdx n ↦
          (Real.sqrt (Fintype.card (TensorIdx n)) : ℂ)⁻¹ *
            AddChar.dft (WithLp.ofLp X) (tensorAddCharEquiv n k')) k‖ ^ 2 =
      ∑ i : TensorIdx n, ‖X i‖ ^ 2
    have hsum1 :
        ∑ k : TensorIdx n,
            ‖(WithLp.toLp 2 fun k' : TensorIdx n ↦
              (Real.sqrt (Fintype.card (TensorIdx n)) : ℂ)⁻¹ *
                AddChar.dft (WithLp.ofLp X) (tensorAddCharEquiv n k')) k‖ ^ 2 =
          ∑ k : TensorIdx n,
            (Fintype.card (TensorIdx n) : ℝ)⁻¹ *
              ‖AddChar.dft (WithLp.ofLp X) (tensorAddCharEquiv n k)‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [PiLp.toLp_apply, norm_mul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hsum2 :
        ∑ k : TensorIdx n,
            (Fintype.card (TensorIdx n) : ℝ)⁻¹ *
              ‖AddChar.dft (WithLp.ofLp X) (tensorAddCharEquiv n k)‖ ^ 2 =
          (Fintype.card (TensorIdx n) : ℝ)⁻¹ *
            ∑ χ : AddChar (TensorIdx n) ℂ, ‖AddChar.dft (WithLp.ofLp X) χ‖ ^ 2 := by
      rw [← Finset.mul_sum]; congr 1
      exact Fintype.sum_equiv (tensorAddCharEquiv n).toEquiv _ _ fun _ ↦ rfl
    rw [hsum1, hsum2, AddChar.sum_norm_dft_sq_eq (WithLp.ofLp X), inv_mul_cancel_left₀ hcard_ne]

/-- Defining equation for `tensorDFT`. -/
theorem tensorDFT_def (n : Fin d → ℕ) [∀ j, NeZero (n j)] (X : TensorSpace ℂ n) :
    tensorDFT n X = WithLp.toLp 2 fun k : TensorIdx n ↦
      (Real.sqrt (Fintype.card (TensorIdx n)) : ℂ)⁻¹ *
        AddChar.dft (WithLp.ofLp X) (tensorAddCharEquiv n k) := by
  unfold tensorDFT; rfl

/-- Explicit sum formula for `tensorDFT n X k`. -/
@[simp, grind =]
theorem tensorDFT_apply (n : Fin d → ℕ) [∀ j, NeZero (n j)] (X : TensorSpace ℂ n)
    (k : TensorIdx n) :
    tensorDFT n X k =
      (Real.sqrt (∏ j : Fin d, (n j : ℝ)) : ℂ)⁻¹ *
        ∑ i : TensorIdx n, tensorAddChar n k (-i) * X i := by
  rw [tensorDFT_def, PiLp.toLp_apply, card_tensorIdx_cast_real, AddChar.dft_apply]; rfl

/-- Explicit sum formula for `(tensorDFT n).symm Y i`. -/
@[simp, grind =]
theorem tensorDFT_symm_apply (n : Fin d → ℕ) [∀ j, NeZero (n j)] (Y : TensorSpace ℂ n)
    (i : TensorIdx n) :
    (tensorDFT n).symm Y i =
      (Real.sqrt (∏ j : Fin d, (n j : ℝ)) : ℂ)⁻¹ *
        ∑ k : TensorIdx n, tensorAddChar n k i * Y k := by
  change (Real.sqrt (Fintype.card (TensorIdx n)) : ℂ) *
      AddChar.dftInv (WithLp.ofLp Y ∘ (tensorAddCharEquiv n).symm) i = _
  rw [AddChar.dftInv_apply, smul_eq_mul, ← mul_assoc, card_tensorIdx_cast_real,
    card_tensorIdx, Nat.cast_prod]
  have hsqrt_sq : (Real.sqrt (∏ j : Fin d, (n j : ℝ)) : ℂ) *
      (Real.sqrt (∏ j : Fin d, (n j : ℝ)) : ℂ) = ∏ j : Fin d, (n j : ℂ) := by
    have hnonneg : 0 ≤ ∏ j : Fin d, (n j : ℝ) :=
      Finset.prod_nonneg fun j _ ↦ Nat.cast_nonneg (n j)
    simpa [Nat.cast_prod] using congrArg Complex.ofReal (Real.mul_self_sqrt hnonneg)
  have hcoeff : (Real.sqrt (∏ j : Fin d, (n j : ℝ)) : ℂ) * (∏ j : Fin d, (n j : ℂ))⁻¹ =
      (Real.sqrt (∏ j : Fin d, (n j : ℝ)) : ℂ)⁻¹ := by
    rw [← hsqrt_sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ (sqrt_prod_ne_zero_complex n), one_mul]
  rw [hcoeff]; congr 1
  refine (Fintype.sum_equiv (tensorAddCharEquiv n).toEquiv _ _ fun k ↦ ?_).symm
  simp [smul_eq_mul]

/-- The inverse unitary DFT maps canonical basis vectors to normalized Fourier vectors,
forming an orthonormal basis of `TensorSpace ℂ n` (Section 3.2). -/
theorem tensorDFT_symm_single (n : Fin d → ℕ) [∀ j, NeZero (n j)] (k : TensorIdx n) :
    (tensorDFT n).symm (EuclideanSpace.single k (1 : ℂ)) =
      (Real.sqrt (∏ j : Fin d, (n j : ℝ)) : ℂ)⁻¹ • tensorFourierVec n k := by
  ext i
  rw [tensorDFT_symm_apply, PiLp.smul_apply, smul_eq_mul, tensorFourierVec_apply]; congr 1
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'; simp [hk']
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Expansion of `(tensorDFT n).symm Y` as a linear combination of `tensorFourierVec n k`. -/
theorem tensorDFT_symm_eq_sum_tensorFourierVec (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (Y : TensorSpace ℂ n) :
    (tensorDFT n).symm Y =
      (Real.sqrt (∏ j : Fin d, (n j : ℝ)) : ℂ)⁻¹ •
        ∑ k : TensorIdx n, Y k • tensorFourierVec n k := by
  ext i
  rw [tensorDFT_symm_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PiLp.smul_apply, smul_eq_mul, tensorFourierVec_apply, mul_comm]

/-- Entrywise (Hadamard) product of two tensors in `TensorSpace 𝕜 n`. -/
def tensorHadamard {𝕜 : Type*} {n : Fin d → ℕ} [Mul 𝕜] (X Y : TensorSpace 𝕜 n) :
    TensorSpace 𝕜 n :=
  WithLp.toLp 2 fun i ↦ X i * Y i

/-- Function-level defining equation for `tensorHadamard`. -/
theorem tensorHadamard_def {𝕜 : Type*} {n : Fin d → ℕ} [Mul 𝕜] (X Y : TensorSpace 𝕜 n) :
    tensorHadamard X Y = WithLp.toLp 2 fun i ↦ X i * Y i := by
  unfold tensorHadamard; rfl

/-- Pointwise evaluation formula for `tensorHadamard`. -/
@[simp, grind =]
theorem tensorHadamard_apply {𝕜 : Type*} {n : Fin d → ℕ} [Mul 𝕜] (X Y : TensorSpace 𝕜 n)
    (i : TensorIdx n) :
    tensorHadamard X Y i = X i * Y i := by
  unfold tensorHadamard; rfl

/-- Commutativity of `tensorHadamard` over a commutative multiplication. -/
theorem tensorHadamard_comm {𝕜 : Type*} {n : Fin d → ℕ} [CommMagma 𝕜] (X Y : TensorSpace 𝕜 n) :
    tensorHadamard X Y = tensorHadamard Y X := by ext i; exact mul_comm (X i) (Y i)

/-- Binary frequency mask $M_S \in \{0,1\}^{n_1 \times \cdots \times n_d}$ taking value $1$ iff
$k_j \neq 0$ for $j \in S$ and $k_\ell = 0$ for $\ell \notin S$. -/
def tensorAnovaMask (n : Fin d → ℕ) (S : Finset (Fin d)) : TensorSpace ℂ n :=
  WithLp.toLp 2 fun k ↦ if (∀ j ∈ S, k j ≠ 0) ∧ (∀ l ∉ S, k l = 0) then 1 else 0

/-- Defining equation for `tensorAnovaMask`. -/
theorem tensorAnovaMask_def (n : Fin d → ℕ) (S : Finset (Fin d)) :
    tensorAnovaMask n S =
      WithLp.toLp 2 fun k ↦ if (∀ j ∈ S, k j ≠ 0) ∧ (∀ l ∉ S, k l = 0) then 1 else 0 := by
  unfold tensorAnovaMask; rfl

/-- Pointwise evaluation formula for `tensorAnovaMask`. -/
@[simp, grind =]
theorem tensorAnovaMask_apply (n : Fin d → ℕ) (S : Finset (Fin d)) (k : TensorIdx n) :
    tensorAnovaMask n S k =
      if (∀ j ∈ S, k j ≠ 0) ∧ (∀ l ∉ S, k l = 0) then 1 else 0 := by
  unfold tensorAnovaMask; rfl

/-- Binary frequency mask $M_{\le s} \in \{0,1\}^{n_1 \times \cdots \times n_d}$ taking value $1$
iff $|\{j \in [1:d] : k_j \neq 0\}| \le s$. -/
def tensorAnovaTruncMask (n : Fin d → ℕ) (s : ℕ) : TensorSpace ℂ n :=
  WithLp.toLp 2 fun k ↦ if (Finset.univ.filter fun j : Fin d ↦ k j ≠ 0).card ≤ s then 1 else 0

/-- Defining equation for `tensorAnovaTruncMask`. -/
theorem tensorAnovaTruncMask_def (n : Fin d → ℕ) (s : ℕ) :
    tensorAnovaTruncMask n s =
      WithLp.toLp 2 fun k ↦
        if (Finset.univ.filter fun j : Fin d ↦ k j ≠ 0).card ≤ s then 1 else 0 := by
  unfold tensorAnovaTruncMask; rfl

/-- Pointwise evaluation formula for `tensorAnovaTruncMask`. -/
@[simp, grind =]
theorem tensorAnovaTruncMask_apply (n : Fin d → ℕ) (s : ℕ) (k : TensorIdx n) :
    tensorAnovaTruncMask n s k =
      if (Finset.univ.filter fun j : Fin d ↦ k j ≠ 0).card ≤ s then 1 else 0 := by
  unfold tensorAnovaTruncMask; rfl

private theorem tensorAnovaMask_eq_ite_filter (n : Fin d → ℕ) (S : Finset (Fin d))
    (k : TensorIdx n) :
    tensorAnovaMask n S k =
      if S = Finset.univ.filter (fun j : Fin d ↦ k j ≠ 0) then 1 else 0 := by
  have heq :
      ((∀ j ∈ S, k j ≠ 0) ∧ (∀ l ∉ S, k l = 0)) ↔
        S = Finset.univ.filter (fun j : Fin d ↦ k j ≠ 0) := by
    rw [Finset.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩ j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hj ↦ h1 j hj, fun hkj ↦ by_contra fun hj ↦ hkj (h2 j hj)⟩
    · intro h
      refine ⟨fun j hj ↦ (Finset.mem_filter.mp ((h j).mp hj)).2, fun l hl ↦ ?_⟩
      by_contra hkl
      exact hl ((h l).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hkl⟩))
  simp only [tensorAnovaMask_apply, heq]

/-- **Theorem (`\label{ThmCheapANOVAS}`, L765–824)**: the ANOVA component projector $\Pi_S$ is
diagonalized by `tensorDFT`: $\Pi_S(X) = \mathcal{F}^{-1}(M_S \odot \mathcal{F}(X))$. -/
theorem tensorAnovaTermProj_eq_dft_mask (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (S : Finset (Fin d)) (X : TensorSpace ℂ n) :
    tensorAnovaTermProj ℂ n S X =
      (tensorDFT n).symm (tensorHadamard (tensorAnovaMask n S) (tensorDFT n X)) := by
  have hvec (k : TensorIdx n) :
      tensorAnovaTermProj ℂ n S (tensorFourierVec n k) =
        tensorAnovaMask n S k • tensorFourierVec n k := by
    rw [tensorAnovaTermProj_def, anovaTermProj_def, anovaSetProj_def, mul_apply_eq_comp,
      commOpProd_tensorCoordAvg_tensorFourierVec, tensorAnovaMask_apply]
    by_cases hcompl : ∀ l ∈ Sᶜ, k l = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcompl h),
        commOpProd_one_sub_tensorCoordAvg_tensorFourierVec]
      by_cases hS : ∀ j ∈ S, k j ≠ 0
      · have hc : (∀ j ∈ S, k j ≠ 0) ∧ (∀ l ∉ S, k l = 0) :=
          ⟨hS, fun l hl ↦ hcompl l (Finset.mem_compl.mpr hl)⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hS h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hc h), one_smul]
      · have hnc : ¬ ((∀ j ∈ S, k j ≠ 0) ∧ (∀ l ∉ S, k l = 0)) := fun h ↦ hS h.1
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hS),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnc), zero_smul]
    · have hnc : ¬ ((∀ j ∈ S, k j ≠ 0) ∧ (∀ l ∉ S, k l = 0)) := fun h ↦
        hcompl fun l hl ↦ h.2 l (Finset.mem_compl.mp hl)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcompl), map_zero,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hnc), zero_smul]
  have hX : X = (tensorDFT n).symm (tensorDFT n X) := ((tensorDFT n).symm_apply_apply X).symm
  conv_lhs => rw [hX, tensorDFT_symm_eq_sum_tensorFourierVec]
  rw [map_smul, map_sum]; simp_rw [map_smul, hvec]
  rw [tensorDFT_symm_eq_sum_tensorFourierVec]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [tensorHadamard_apply, smul_smul, mul_comm (tensorDFT n X k) (tensorAnovaMask n S k)]

/-- Summation decomposition of the truncated mask: $M_{\le s} = \sum_{|S| \le s} M_S$. -/
theorem tensorAnovaTruncMask_eq_sum_mask (n : Fin d → ℕ) (s : ℕ) :
    tensorAnovaTruncMask n s =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card ≤ s), tensorAnovaMask n S := by
  ext k
  rw [tensorAnovaTruncMask_apply, WithLp.ofLp_sum, Finset.sum_apply]
  let S₀ : Finset (Fin d) := Finset.univ.filter fun j : Fin d ↦ k j ≠ 0
  have hsum :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card ≤ s), tensorAnovaMask n S k =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card ≤ s),
          if S = S₀ then (1 : ℂ) else 0 :=
    Finset.sum_congr rfl fun S _ ↦ tensorAnovaMask_eq_ite_filter n S k
  rw [hsum, Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₀]

/-- **Corollary (`\label{CorCompPi<=s}`, L839–874)**: the order-$s$ ANOVA truncation projector
$\Pi_{\le s}$ is diagonalized by `tensorDFT`:
$\Pi_{\le s}(X) = \mathcal{F}^{-1}(M_{\le s} \odot \mathcal{F}(X))$. -/
theorem tensorAnovaTruncProj_eq_dft_mask (n : Fin d → ℕ) [∀ j, NeZero (n j)] (s : ℕ)
    (X : TensorSpace ℂ n) :
    tensorAnovaTruncProj ℂ n s X =
      (tensorDFT n).symm (tensorHadamard (tensorAnovaTruncMask n s) (tensorDFT n X)) := by
  rw [tensorAnovaTruncProj_def, anovaTruncProj_def, sum_apply]
  have hsum :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card ≤ s),
          anovaTermProj (tensorCoordAvg ℂ n) (tensorCoordAvg_comm ℂ n) S X =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin d) ↦ S.card ≤ s),
          (tensorDFT n).symm (tensorHadamard (tensorAnovaMask n S) (tensorDFT n X)) :=
    Finset.sum_congr rfl fun S _ ↦ by
      rw [← tensorAnovaTermProj_def, tensorAnovaTermProj_eq_dft_mask]
  rw [hsum, ← map_sum]; congr 1; ext k
  rw [WithLp.ofLp_sum, Finset.sum_apply, tensorHadamard_apply, tensorAnovaTruncMask_eq_sum_mask,
    WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun S _ ↦ (tensorHadamard_apply _ _ _).symm

/-- Entrywise $\mathbb{R}$-linear map on `TensorSpace 𝕜 n` induced by `f : 𝕜 →ₗ[ℝ] 𝕜'`. -/
def scalarMapTensor {𝕜 𝕜' : Type*} [RCLike 𝕜] [RCLike 𝕜'] (f : 𝕜 →ₗ[ℝ] 𝕜') (n : Fin d → ℕ) :
    TensorSpace 𝕜 n →ₗ[ℝ] TensorSpace 𝕜' n where
  toFun X := WithLp.toLp 2 fun i ↦ f (X i)
  map_add' _ _ := by ext _; simp
  map_smul' _ _ := by ext _; simp

/-- Defining equation for `scalarMapTensor`. -/
theorem scalarMapTensor_def {𝕜 𝕜' : Type*} [RCLike 𝕜] [RCLike 𝕜'] (f : 𝕜 →ₗ[ℝ] 𝕜')
    (n : Fin d → ℕ) (X : TensorSpace 𝕜 n) :
    scalarMapTensor f n X = WithLp.toLp 2 fun i ↦ f (X i) := by unfold scalarMapTensor; rfl

/-- Pointwise evaluation formula for `scalarMapTensor`. -/
@[simp, grind =]
theorem scalarMapTensor_apply {𝕜 𝕜' : Type*} [RCLike 𝕜] [RCLike 𝕜'] (f : 𝕜 →ₗ[ℝ] 𝕜')
    (n : Fin d → ℕ) (X : TensorSpace 𝕜 n) (i : TensorIdx n) :
    scalarMapTensor f n X i = f (X i) := by unfold scalarMapTensor; rfl

/-- Compatibility of coordinate averaging with entrywise $\mathbb{R}$-linear scalar maps. -/
theorem tensorCoordAvg_scalarMapTensor {𝕜 𝕜' : Type*} [RCLike 𝕜] [RCLike 𝕜'] (f : 𝕜 →ₗ[ℝ] 𝕜')
    (n : Fin d → ℕ) [∀ j, NeZero (n j)] (l : Fin d) (X : TensorSpace 𝕜 n) :
    tensorCoordAvg 𝕜' n l (scalarMapTensor f n X) =
      scalarMapTensor f n (tensorCoordAvg 𝕜 n l X) := by
  ext i
  let hc : (n l : 𝕜)⁻¹ * ∑ x, X.ofLp (Function.update i l x) =
      ((n l : ℝ)⁻¹) • ∑ x, X.ofLp (Function.update i l x) := by
    rw [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv, RCLike.ofReal_natCast]
  let hc' : (n l : 𝕜')⁻¹ * ∑ x, f (X.ofLp (Function.update i l x)) =
      ((n l : ℝ)⁻¹) • ∑ x, f (X.ofLp (Function.update i l x)) := by
    rw [RCLike.real_smul_eq_coe_mul, RCLike.ofReal_inv, RCLike.ofReal_natCast]
  simp only [tensorCoordAvg_apply, scalarMapTensor_apply]
  rw [hc', hc, ← map_sum, ← map_smul]

private theorem commOpProd_tensorCoordAvg_scalarMapTensor {𝕜 𝕜' : Type*} [RCLike 𝕜] [RCLike 𝕜']
    (f : 𝕜 →ₗ[ℝ] 𝕜') (n : Fin d → ℕ) [∀ j, NeZero (n j)] (T : Finset (Fin d))
    (X : TensorSpace 𝕜 n) :
    commOpProd (tensorCoordAvg 𝕜' n) (tensorCoordAvg_comm 𝕜' n) T (scalarMapTensor f n X) =
      scalarMapTensor f n (commOpProd (tensorCoordAvg 𝕜 n) (tensorCoordAvg_comm 𝕜 n) T X) := by
  induction T using Finset.induction with
  | empty => simp
  | @insert a T ha ih =>
    rw [commOpProd_insert _ _ ha, commOpProd_insert _ _ ha, mul_apply_eq_comp, mul_apply_eq_comp,
      ih, tensorCoordAvg_scalarMapTensor]

private theorem commOpProd_one_sub_tensorCoordAvg_scalarMapTensor {𝕜 𝕜' : Type*} [RCLike 𝕜]
    [RCLike 𝕜'] (f : 𝕜 →ₗ[ℝ] 𝕜') (n : Fin d → ℕ) [∀ j, NeZero (n j)] (S : Finset (Fin d))
    (X : TensorSpace 𝕜 n) :
    commOpProd (fun j ↦ 1 - tensorCoordAvg 𝕜' n j)
        (comm_one_sub (tensorCoordAvg 𝕜' n) (tensorCoordAvg_comm 𝕜' n)) S (scalarMapTensor f n X) =
      scalarMapTensor f n
        (commOpProd (fun j ↦ 1 - tensorCoordAvg 𝕜 n j)
          (comm_one_sub (tensorCoordAvg 𝕜 n) (tensorCoordAvg_comm 𝕜 n)) S X) := by
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    rw [commOpProd_insert _ _ ha, commOpProd_insert _ _ ha, mul_apply_eq_comp, mul_apply_eq_comp,
      ih]
    simp [tensorCoordAvg_scalarMapTensor, map_sub]

/-- Compatibility of `tensorAnovaSetProj` with entrywise $\mathbb{R}$-linear scalar maps. -/
theorem tensorAnovaSetProj_scalarMapTensor {𝕜 𝕜' : Type*} [RCLike 𝕜] [RCLike 𝕜'] (f : 𝕜 →ₗ[ℝ] 𝕜')
    (n : Fin d → ℕ) [∀ j, NeZero (n j)] (S : Finset (Fin d)) (X : TensorSpace 𝕜 n) :
    tensorAnovaSetProj 𝕜' n S (scalarMapTensor f n X) =
      scalarMapTensor f n (tensorAnovaSetProj 𝕜 n S X) := by
  rw [tensorAnovaSetProj_def, tensorAnovaSetProj_def, anovaSetProj_def, anovaSetProj_def]
  exact commOpProd_tensorCoordAvg_scalarMapTensor f n Sᶜ X

/-- Compatibility of `tensorAnovaTermProj` with entrywise $\mathbb{R}$-linear scalar maps. -/
theorem tensorAnovaTermProj_scalarMapTensor {𝕜 𝕜' : Type*} [RCLike 𝕜] [RCLike 𝕜'] (f : 𝕜 →ₗ[ℝ] 𝕜')
    (n : Fin d → ℕ) [∀ j, NeZero (n j)] (S : Finset (Fin d)) (X : TensorSpace 𝕜 n) :
    tensorAnovaTermProj 𝕜' n S (scalarMapTensor f n X) =
      scalarMapTensor f n (tensorAnovaTermProj 𝕜 n S X) := by
  rw [tensorAnovaTermProj_def, tensorAnovaTermProj_def, anovaTermProj_def, anovaTermProj_def,
    mul_apply_eq_comp, mul_apply_eq_comp, ← tensorAnovaSetProj_def, ← tensorAnovaSetProj_def,
    tensorAnovaSetProj_scalarMapTensor, commOpProd_one_sub_tensorCoordAvg_scalarMapTensor]

/-- Compatibility of `tensorAnovaTruncProj` with entrywise $\mathbb{R}$-linear scalar maps. -/
theorem tensorAnovaTruncProj_scalarMapTensor {𝕜 𝕜' : Type*} [RCLike 𝕜] [RCLike 𝕜']
    (f : 𝕜 →ₗ[ℝ] 𝕜') (n : Fin d → ℕ) [∀ j, NeZero (n j)] (s : ℕ) (X : TensorSpace 𝕜 n) :
    tensorAnovaTruncProj 𝕜' n s (scalarMapTensor f n X) =
      scalarMapTensor f n (tensorAnovaTruncProj 𝕜 n s X) := by
  rw [tensorAnovaTruncProj_def, tensorAnovaTruncProj_def, anovaTruncProj_def,
    anovaTruncProj_def, sum_apply, sum_apply, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← tensorAnovaTermProj_def, ← tensorAnovaTermProj_def, tensorAnovaTermProj_scalarMapTensor]

/-- Real-to-complex scalar embedding `ℝ →ₗ[ℝ] ℂ`. -/
def ofRealLm : ℝ →ₗ[ℝ] ℂ where
  toFun := Complex.ofReal
  map_add' := Complex.ofReal_add
  map_smul' r x := by simp

/-- Pointwise evaluation formula for `ofRealLm`. -/
@[simp, grind =]
theorem ofRealLm_apply (x : ℝ) : ofRealLm x = (x : ℂ) := by unfold ofRealLm; rfl

/-- Canonical $\mathbb{R}$-linear embedding `TensorSpace ℝ n →ₗ[ℝ] TensorSpace ℂ n`. -/
noncomputable def ofRealTensor (n : Fin d → ℕ) : TensorSpace ℝ n →ₗ[ℝ] TensorSpace ℂ n :=
  scalarMapTensor ofRealLm n

/-- Defining equation for `ofRealTensor`. -/
theorem ofRealTensor_def (n : Fin d → ℕ) (X : TensorSpace ℝ n) :
    ofRealTensor n X = WithLp.toLp 2 fun i ↦ (X i : ℂ) := by
  unfold ofRealTensor ofRealLm; simp [scalarMapTensor_def]

/-- Pointwise evaluation formula for `ofRealTensor`. -/
@[simp, grind =]
theorem ofRealTensor_apply (n : Fin d → ℕ) (X : TensorSpace ℝ n) (i : TensorIdx n) :
    ofRealTensor n X i = (X i : ℂ) := by unfold ofRealTensor ofRealLm; simp [scalarMapTensor_apply]

/-- Injectivity of the real-to-complex tensor embedding `ofRealTensor`. -/
theorem ofRealTensor_injective (n : Fin d → ℕ) : Function.Injective (ofRealTensor n) := by
  intro X Y h; ext i
  have h1 := congrArg (fun Z : TensorSpace ℂ n ↦ Z i) h
  rw [ofRealTensor_apply, ofRealTensor_apply] at h1
  exact Complex.ofReal_injective h1

/-- Real-to-complex compatibility of coordinate averaging `tensorCoordAvg`. -/
theorem tensorCoordAvg_ofRealTensor (n : Fin d → ℕ) [∀ j, NeZero (n j)] (l : Fin d)
    (X : TensorSpace ℝ n) :
    tensorCoordAvg ℂ n l (ofRealTensor n X) = ofRealTensor n (tensorCoordAvg ℝ n l X) :=
  tensorCoordAvg_scalarMapTensor ofRealLm n l X

/-- Real-to-complex compatibility of `tensorAnovaSetProj`. -/
theorem tensorAnovaSetProj_ofRealTensor (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (S : Finset (Fin d)) (X : TensorSpace ℝ n) :
    tensorAnovaSetProj ℂ n S (ofRealTensor n X) = ofRealTensor n (tensorAnovaSetProj ℝ n S X) :=
  tensorAnovaSetProj_scalarMapTensor ofRealLm n S X

/-- Real-to-complex compatibility of `tensorAnovaTermProj`. -/
theorem tensorAnovaTermProj_ofRealTensor (n : Fin d → ℕ) [∀ j, NeZero (n j)]
    (S : Finset (Fin d)) (X : TensorSpace ℝ n) :
    tensorAnovaTermProj ℂ n S (ofRealTensor n X) = ofRealTensor n (tensorAnovaTermProj ℝ n S X) :=
  tensorAnovaTermProj_scalarMapTensor ofRealLm n S X

/-- Real-to-complex compatibility of `tensorAnovaTruncProj`. -/
theorem tensorAnovaTruncProj_ofRealTensor (n : Fin d → ℕ) [∀ j, NeZero (n j)] (s : ℕ)
    (X : TensorSpace ℝ n) :
    tensorAnovaTruncProj ℂ n s (ofRealTensor n X) =
      ofRealTensor n (tensorAnovaTruncProj ℝ n s X) :=
  tensorAnovaTruncProj_scalarMapTensor ofRealLm n s X

end TensorDFT

end Papers.arxiv_2609_38749
