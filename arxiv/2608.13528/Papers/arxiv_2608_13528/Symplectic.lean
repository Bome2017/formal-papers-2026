module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxwell West, M. Cerezo, Martin Larocca,
   "Ambient unitaries don't enable shallow group designs", arXiv:2608.13528,
   https://arxiv.org/abs/2608.13528. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13528.SymplecticGroup
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Symplectic OTOC and Corollary 2 (Section 3.2 of `arXiv:2608.13528`)

This module proves the exact symplectic Haar-averaged Pauli OTOC (**Eq. (20)**, `main.tex:974`) and
the symplectic half of **Corollary 2** (`cor:orthogonal-symplectic`, `main.tex:985`) of Maxwell
West, M. Cerezo, and Martin Larocca, *"Ambient unitaries don't enable shallow group designs"*
(`arXiv:2608.13528`).

## Main results

* `Papers.arxiv_2608_13528.symplectic_pauliZ_otoc`: **Eq. (20)** (`main.tex:974`) evaluating the
  Haar-averaged Pauli OTOC `𝔼_{W ∼ μ_Sp} F_{\overline{L}}(Ad_W(Z_1)) = d_L(d_L + 1) / (d(d + 1))`.
* `Papers.arxiv_2608_13528.symplectic_shallow_design_lower_bound`: **Corollary 2** (symplectic
  half, `cor:orthogonal-symplectic`, `main.tex:985`), establishing
  `‖Φ_{μE}^(2) - Φ_{μ_{Sp(d/2)}}^(2)‖_◇ ≥ (3d + 2) / (4(d + 1))` for all depth-`L` nearest-neighbour
  ensembles with `n ≥ 2` and `L ≤ n - 2`.
* `Papers.arxiv_2608_13528.symplectic_shallow_design_witness`: unconditional non-vacuity witness
  at `n = 2`, `L = 0`.
-/

public section

namespace Papers.arxiv_2608_13528

open Matrix MeasureTheory Cslib.Quantum Finset
open scoped Kronecker BigOperators

/-! ### Exact symplectic OTOC (Eq. (20)) and Corollary 2 (`cor:orthogonal-symplectic`) -/

private noncomputable def spHsProjSplit {m n : ℕ} (hm : m ≤ n)
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (hsProjLeft (Fin m → Bool) (Fin (n - m) → Bool)
    (M.submatrix (splitQubitsEquiv m n hm).symm (splitQubitsEquiv m n hm).symm)).submatrix
    (splitQubitsEquiv m n hm) (splitQubitsEquiv m n hm)

private theorem spHsProjSplit_apply {m n : ℕ} (hm : m ≤ n)
    (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (i j : Fin n → Bool) :
    spHsProjSplit hm M i j =
      if ((splitQubitsEquiv m n hm) i).2 = ((splitQubitsEquiv m n hm) j).2 then
        ((2 ^ (n - m) : ℂ)⁻¹) * ∑ r : Fin (n - m) → Bool,
          M ((splitQubitsEquiv m n hm).symm (((splitQubitsEquiv m n hm) i).1, r))
            ((splitQubitsEquiv m n hm).symm (((splitQubitsEquiv m n hm) j).1, r))
      else 0 := by
  unfold spHsProjSplit
  rw [submatrix_apply, hsProjLeft_apply, Matrix.smul_apply, kroneckerMap_apply,
    partialTraceRight_apply, Matrix.one_apply, smul_eq_mul]
  have hcard : (Fintype.card (Fin (n - m) → Bool) : ℂ) = (2 ^ (n - m) : ℂ) := by
    simp [Fintype.card_pi, Fintype.card_bool]
  rw [hcard]
  split_ifs with h
  · simp only [mul_one, submatrix_apply]
  · simp

private theorem spTrace_conjTranspose_mul_hsProjSplit {m n : ℕ} (hm : m ≤ n)
    (X Y : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (Xᴴ * spHsProjSplit hm Y).trace =
      ((X.submatrix (splitQubitsEquiv m n hm).symm (splitQubitsEquiv m n hm).symm)ᴴ *
        hsProjLeft (Fin m → Bool) (Fin (n - m) → Bool)
          (Y.submatrix (splitQubitsEquiv m n hm).symm (splitQubitsEquiv m n hm).symm)).trace := by
  let e := splitQubitsEquiv m n hm
  have h1 : Xᴴ * spHsProjSplit hm Y =
      ((X.submatrix e.symm e.symm)ᴴ *
        hsProjLeft (Fin m → Bool) (Fin (n - m) → Bool)
          (Y.submatrix e.symm e.symm)).submatrix e e := by
    unfold spHsProjSplit
    change Xᴴ * (hsProjLeft (Fin m → Bool) (Fin (n - m) → Bool)
        (Y.submatrix e.symm e.symm)).submatrix e e = _
    rw [← submatrix_mul_equiv _ _ e e e, conjTranspose_submatrix]
    congr 1
    ext i j; simp
  rw [h1]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- **Eq. (20) (`main.tex:974`)**: For `1 ≤ m ≤ n`, the symplectic Haar-averaged Pauli OTOC of
`Z_1` on the complement of the first `m` qubits equals `d_L(d_L + 1) / (d(d + 1))`,
where `d = 2^n` and `d_L = 2^m`. -/
theorem symplectic_pauliZ_otoc {m n : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ n) :
    let hn : 1 ≤ n := by omega
    let e := splitQubitsEquiv m n hm
    let Z1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      pauliZPow (fun k : Fin n ↦ decide (k = ⟨0, by omega⟩))
    let d : ℝ := (2 : ℝ) ^ n
    let dL : ℝ := (2 : ℝ) ^ m
    ∫ W : symplecticSubgroup n hn,
        pauliOTOC ((adMatrix (W : Matrix _ _ ℂ) Z1).submatrix e.symm e.symm)
        ∂(TauCeti.haarProb (symplecticSubgroup n hn)) =
      (dL * (dL + 1)) / (d * (d + 1)) := by
  intro hn e Z1 d dL
  let ι := Fin n → Bool
  let g : symplecticSubgroup n hn → Matrix ι ι ℂ → Matrix ι ι ℂ → ℝ := fun W X Y ↦
    ((2 ^ n : ℝ)⁻¹) * ((adMatrix (W : Matrix _ _ ℂ) X)ᴴ *
      spHsProjSplit hm (adMatrix (W : Matrix _ _ ℂ) Y)).trace.re
  let B : Matrix ι ι ℂ → Matrix ι ι ℂ → ℝ := fun X Y ↦
    ∫ W : symplecticSubgroup n hn, g W X Y ∂(TauCeti.haarProb (symplecticSubgroup n hn))
  have hint_g : ∀ X Y : Matrix ι ι ℂ,
      Integrable (fun W : symplecticSubgroup n hn ↦ g W X Y)
        (TauCeti.haarProb (symplecticSubgroup n hn)) := by
    intro X Y
    have hval : Continuous fun W : symplecticSubgroup n hn ↦ (W : Matrix ι ι ℂ) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hAd_cont : ∀ (M : Matrix ι ι ℂ) i j,
        Continuous fun W : symplecticSubgroup n hn ↦ adMatrix (W : Matrix _ _ ℂ) M i j := by
      intro M i j
      simp only [adMatrix_apply, Matrix.mul_apply, conjTranspose_apply]
      refine continuous_finsetSum _ fun a _ ↦ ?_
      refine (continuous_finsetSum _ fun b _ ↦ ?_).mul ?_
      · exact (((continuous_apply b).comp
          ((continuous_apply i : Continuous fun A : Matrix ι ι ℂ ↦ A i).comp hval))).mul
          continuous_const
      · exact continuous_star.comp ((continuous_apply a).comp
          ((continuous_apply j : Continuous fun A : Matrix ι ι ℂ ↦ A j).comp hval))
    have hcont : Continuous fun W : symplecticSubgroup n hn ↦ g W X Y := by
      refine continuous_const.mul ?_
      simp only [trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
      refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        Complex.continuous_re.comp ((continuous_star.comp (hAd_cont X j i)).mul ?_)
      simp_rw [spHsProjSplit_apply hm]
      by_cases h : ((splitQubitsEquiv m n hm) j).2 = ((splitQubitsEquiv m n hm) i).2
      · simp only [h, ↓reduceIte]
        exact continuous_const.mul (continuous_finsetSum _ fun r _ ↦ hAd_cont Y _ _)
      · simp only [h, ↓reduceIte]
        exact continuous_const
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hB_inv : ∀ (U : symplecticSubgroup n hn) (X Y : Matrix ι ι ℂ),
      B (adMatrix (U : Matrix _ _ ℂ) X) (adMatrix (U : Matrix _ _ ℂ) Y) = B X Y := by
    intro U X Y
    dsimp only [B, g]
    symm
    rw [← MeasureTheory.integral_mul_right_eq_self
      (μ := TauCeti.haarProb (symplecticSubgroup n hn)) _ U]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
    dsimp only
    have hmul : ((W * U : symplecticSubgroup n hn) : Matrix ι ι ℂ) =
        (W : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ) := rfl
    rw [hmul, adMatrix_mul, adMatrix_mul]
  have hB_add_left : ∀ X₁ X₂ Y, B (X₁ + X₂) Y = B X₁ Y + B X₂ Y := by
    intro X₁ X₂ Y
    dsimp only [B]
    have hpt : ∀ W : symplecticSubgroup n hn, g W (X₁ + X₂) Y = g W X₁ Y + g W X₂ Y := fun W ↦ by
      dsimp only [g]
      rw [map_add, conjTranspose_add, Matrix.add_mul, trace_add, Complex.add_re, mul_add]
    simp_rw [hpt]
    exact integral_add (hint_g X₁ Y) (hint_g X₂ Y)
  have hB_add_right : ∀ X Y₁ Y₂, B X (Y₁ + Y₂) = B X Y₁ + B X Y₂ := by
    intro X Y₁ Y₂
    dsimp only [B]
    have hpt : ∀ W : symplecticSubgroup n hn, g W X (Y₁ + Y₂) = g W X Y₁ + g W X Y₂ := fun W ↦ by
      dsimp only [g]
      have hhs_add : ∀ A B : Matrix ι ι ℂ, spHsProjSplit hm (A + B) =
          spHsProjSplit hm A + spHsProjSplit hm B := fun A B ↦ by
        unfold spHsProjSplit
        have hsub : (A + B).submatrix e.symm e.symm =
            A.submatrix e.symm e.symm + B.submatrix e.symm e.symm := rfl
        rw [hsub, map_add]; rfl
      rw [map_add, hhs_add, Matrix.mul_add, trace_add, Complex.add_re, mul_add]
    simp_rw [hpt]
    exact integral_add (hint_g X Y₁) (hint_g X Y₂)
  have hB_smul_left : ∀ (r : ℝ) (X Y : Matrix ι ι ℂ), B ((r : ℂ) • X) Y = r * B X Y := by
    intro r X Y
    dsimp only [B]
    have hpt : ∀ W : symplecticSubgroup n hn, g W ((r : ℂ) • X) Y = r * g W X Y := fun W ↦ by
      dsimp only [g]
      rw [map_smul, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
        trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
      ring
    simp_rw [hpt]
    exact integral_const_mul r _
  have hB_smul_right : ∀ (r : ℝ) (X Y : Matrix ι ι ℂ), B X ((r : ℂ) • Y) = r * B X Y := by
    intro r X Y
    dsimp only [B]
    have hpt : ∀ W : symplecticSubgroup n hn, g W X ((r : ℂ) • Y) = r * g W X Y := fun W ↦ by
      dsimp only [g]
      have hhs_smul : ∀ (c : ℂ) (A : Matrix ι ι ℂ), spHsProjSplit hm (c • A) =
          c • spHsProjSplit hm A := fun c A ↦ by
        unfold spHsProjSplit
        have hsub : (c • A).submatrix e.symm e.symm = c • A.submatrix e.symm e.symm := rfl
        rw [hsub, map_smul]; rfl
      rw [map_smul, hhs_smul, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      ring
    simp_rw [hpt]
    exact integral_const_mul r _
  have hB_neg_left : ∀ X Y, B (-X) Y = -B X Y := fun X Y ↦ by
    have : (-X : Matrix ι ι ℂ) = ((-1 : ℝ) : ℂ) • X := by simp
    rw [this, hB_smul_left]; ring
  have hB_neg_right : ∀ X Y, B X (-Y) = -B X Y := fun X Y ↦ by
    have : (-Y : Matrix ι ι ℂ) = ((-1 : ℝ) : ℂ) • Y := by simp
    rw [this, hB_smul_right]; ring
  have hB_I_negI : ∀ X Y, B (Complex.I • X) ((-Complex.I) • Y) = -B X Y := by
    intro X Y
    dsimp only [B]
    have hpt : ∀ W : symplecticSubgroup n hn,
        g W (Complex.I • X) ((-Complex.I) • Y) = -g W X Y := fun W ↦ by
      dsimp only [g]
      have hhs_smul : ∀ (c : ℂ) (A : Matrix ι ι ℂ), spHsProjSplit hm (c • A) =
          c • spHsProjSplit hm A := fun c A ↦ by
        unfold spHsProjSplit
        have hsub : (c • A).submatrix e.symm e.symm = c • A.submatrix e.symm e.symm := rfl
        rw [hsub, map_smul]; rfl
      rw [map_smul, map_smul, hhs_smul, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, Complex.star_def, Complex.conj_I, neg_mul_neg, Complex.I_mul_I, neg_one_smul,
        trace_neg, Complex.neg_re, mul_neg]
    simp_rw [hpt]
    exact integral_neg _
  have hB_sum_left : ∀ (s : Finset ι) (f : ι → Matrix ι ι ℂ) (Y : Matrix ι ι ℂ),
      B (∑ a ∈ s, f a) Y = ∑ a ∈ s, B (f a) Y := by
    intro s f Y
    classical
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty]; dsimp only [B, g]; simp
    | insert a s has ih =>
      rw [Finset.sum_insert has, hB_add_left, ih, Finset.sum_insert has]
  have hB_sum_right : ∀ (s : Finset ι) (X : Matrix ι ι ℂ) (f : ι → Matrix ι ι ℂ),
      B X (∑ a ∈ s, f a) = ∑ a ∈ s, B X (f a) := by
    intro s X f
    classical
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      dsimp only [B, g]
      have h0 : spHsProjSplit hm (0 : Matrix ι ι ℂ) = 0 := by
        unfold spHsProjSplit
        have hsub0 : (0 : Matrix ι ι ℂ).submatrix e.symm e.symm = 0 := rfl
        rw [hsub0, map_zero]; rfl
      simp [h0]
    | insert a s has ih =>
      rw [Finset.sum_insert has, hB_add_right, ih, Finset.sum_insert has]
  -- Base point x₀ with x₀(0) = false
  let x₀ : ι := fun _ ↦ false
  have hx₀ : x₀ ⟨0, by omega⟩ = false := rfl
  let c₁ : ℝ := B (spBasis hn x₀ (spFlip hn x₀)) (spBasis hn x₀ (spFlip hn x₀))
  -- 1. B(T_{x, τx}, T_{x, τx}) = c₁ for all x ∈ ι
  have hB_flip_eq : ∀ x : ι, B (spBasis hn x (spFlip hn x)) (spBasis hn x (spFlip hn x)) = c₁ := by
    have hfalse : ∀ x : ι, x ⟨0, by omega⟩ = false →
        B (spBasis hn x (spFlip hn x)) (spBasis hn x (spFlip hn x)) = c₁ := by
      intro x hx
      let π : Equiv.Perm ι := Equiv.swap x₀ x * Equiv.swap (spFlip hn x₀) (spFlip hn x)
      have hdisj : x₀ ≠ spFlip hn x₀ ∧ x₀ ≠ spFlip hn x := by
        constructor <;> intro h <;> have h0 := congr_fun h ⟨0, by omega⟩ <;>
          simp [spFlip_apply_zero, hx₀, hx] at h0
      have hπ1 : π x₀ = x := by
        simp only [π, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hdisj.1 hdisj.2,
          Equiv.swap_apply_left]
      have hπ2 : π (spFlip hn x₀) = spFlip hn x := by
        have hdisj' : spFlip hn x ≠ x₀ ∧ spFlip hn x ≠ x := by
          constructor <;> intro h <;> have h0 := congr_fun h ⟨0, by omega⟩ <;>
            simp [spFlip_apply_zero, hx₀, hx] at h0
        simp only [π, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hdisj'.1 hdisj'.2]
      have h := hB_inv (spPairSwap hn x₀ x hx₀ hx)
        (spBasis hn x₀ (spFlip hn x₀)) (spBasis hn x₀ (spFlip hn x₀))
      rw [adMatrix_spPairSwap_spBasis, hπ1, hπ2] at h
      exact h
    intro x
    by_cases hx : x ⟨0, by omega⟩ = false
    · exact hfalse x hx
    · have htx : spFlip hn x ⟨0, by omega⟩ = false := by
        rw [spFlip_apply_zero]
        cases h0 : x ⟨0, by omega⟩
        · exact (hx h0).elim
        · rfl
      have h := hB_inv (spSwap hn (spFlip hn x) htx)
        (spBasis hn (spFlip hn x) (spFlip hn (spFlip hn x)))
        (spBasis hn (spFlip hn x) (spFlip hn (spFlip hn x)))
      rw [adMatrix_spSwap_spBasis_flip htx, spFlip_spFlip, hB_neg_left, hB_neg_right, neg_neg] at h
      have h' := hfalse (spFlip hn x) htx
      rw [spFlip_spFlip] at h'
      rw [h, h']
  -- 2. B(T_{x, x}, T_{x, x}) = (1/2) * c₁ for all x ∈ ι
  have hB_diag_eq : ∀ x : ι, B (spBasis hn x x) (spBasis hn x x) = (1 / 2 : ℝ) * c₁ := by
    have hfalse : ∀ x : ι, x ⟨0, by omega⟩ = false →
        B (spBasis hn x x) (spBasis hn x x) = (1 / 2 : ℝ) * c₁ := by
      intro x hx
      -- Prove cross-term B(T_{x, τx}, T_{τx, x}) = 0 using spPhase with θ(x) = (1 + I)/√2
      let ω : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℝ) * (1 + Complex.I)
      have hω_sq : ω * ω = Complex.I := by
        dsimp only [ω]
        have hc2 : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) =
            (1 / 2 : ℂ) := by
          rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
          push_cast; ring
        calc
          (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (1 + Complex.I) *
              ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (1 + Complex.I))
            = ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)) *
                ((1 + Complex.I) * (1 + Complex.I)) := by ring
          _ = (1 / 2 : ℂ) * (2 * Complex.I) := by
                rw [hc2]; congr 1; linear_combination Complex.I_sq
          _ = Complex.I := by ring
      have hω_norm : star ω * ω = 1 := by
        dsimp only [ω]
        have hc2 : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) =
            (1 / 2 : ℂ) := by
          rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
          push_cast; ring
        simp only [star_mul', star_add, star_one, Complex.star_def, Complex.conj_ofReal,
          Complex.conj_I]
        calc
          (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (1 + -Complex.I) *
              ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (1 + Complex.I))
            = ((((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)) *
                ((1 - Complex.I) * (1 + Complex.I)) := by ring
          _ = (1 / 2 : ℂ) * 2 := by rw [hc2]; congr 1; linear_combination -Complex.I_sq
          _ = 1 := by ring
      let θ : ι → ℂ := fun z ↦ if z = x then ω else if z = spFlip hn x then star ω else 1
      have hθ_norm : ∀ z, star (θ z) * θ z = 1 := fun z ↦ by
        dsimp only [θ]
        split_ifs
        · exact hω_norm
        · rw [star_star, mul_comm]; exact hω_norm
        · simp
      have hθ_pair : ∀ z, θ (spFlip hn z) = star (θ z) := fun z ↦ by
        dsimp only [θ]
        by_cases h1 : z = x
        · subst h1; simp [spFlip_ne hn z]
        · by_cases h2 : z = spFlip hn x
          · subst h2; simp [spFlip_spFlip, spFlip_ne hn x]
          · have ha : spFlip hn z ≠ x := fun h ↦ h2 ((spFlip_eq_iff hn z x).mp h)
            have hb : spFlip hn z ≠ spFlip hn x := fun h ↦ h1 (spFlip_injective hn h)
            simp [h1, h2, ha, hb]
      have hcross1 : B (spBasis hn x (spFlip hn x)) (spBasis hn (spFlip hn x) x) = 0 := by
        have h := hB_inv (spPhase hn θ hθ_norm hθ_pair)
          (spBasis hn x (spFlip hn x)) (spBasis hn (spFlip hn x) x)
        rw [adMatrix_spPhase_spBasis, adMatrix_spPhase_spBasis] at h
        have hc1 : θ x * star (θ (spFlip hn x)) = Complex.I := by
          simp only [θ, (spFlip_ne hn x), ↓reduceIte, star_star, hω_sq]
        have hc2 : θ (spFlip hn x) * star (θ x) = -Complex.I := by
          simp only [θ, (spFlip_ne hn x), ↓reduceIte]
          have hst := congrArg star hω_sq
          simpa only [star_mul', Complex.star_def, Complex.conj_I] using hst
        rw [hc1, hc2, hB_I_negI] at h
        linarith
      have hcross2 : B (spBasis hn (spFlip hn x) x) (spBasis hn x (spFlip hn x)) = 0 := by
        have h := hB_inv (spSwap hn x hx)
          (spBasis hn x (spFlip hn x)) (spBasis hn (spFlip hn x) x)
        have h2 : adMatrix ((spSwap hn x hx : symplecticSubgroup n hn) : Matrix _ _ ℂ)
            (spBasis hn (spFlip hn x) x) = -spBasis hn x (spFlip hn x) := by
          have hsq : ((spSwap hn x hx : symplecticSubgroup n hn) : Matrix _ _ ℂ) *
              ((spSwap hn x hx : symplecticSubgroup n hn) : Matrix _ _ ℂ) =
              Matrix.of fun i j ↦ if i = j then
                (if i = x ∨ i = spFlip hn x then -1 else 1) else 0 := by
            ext i j
            rw [Matrix.mul_apply, Matrix.of_apply]
            have hne := (spFlip_ne hn x).symm
            by_cases hj1 : j = x
            · subst hj1
              rw [Finset.sum_eq_single (spFlip hn j) (fun k _ hk ↦ by simp [spSwap_apply, hk])
                (fun h ↦ (h (Finset.mem_univ _)).elim)]
              by_cases hi1 : i = j
              · subst hi1; simp [spSwap_apply, hne.symm]
              · simp [spSwap_apply, hi1, hne.symm]
            · by_cases hj2 : j = spFlip hn x
              · subst hj2
                rw [Finset.sum_eq_single x (fun k _ hk ↦ by simp [spSwap_apply, hne.symm, hk])
                  (fun h ↦ (h (Finset.mem_univ _)).elim)]
                by_cases hi1 : i = spFlip hn x
                · subst hi1; simp [spSwap_apply, hne.symm]
                · simp [spSwap_apply, hi1, hne.symm]
              · rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [spSwap_apply, hj1, hj2, hk])
                  (fun h ↦ (h (Finset.mem_univ _)).elim)]
                by_cases hi1 : i = j
                · subst hi1; simp [spSwap_apply, hj1, hj2]
                · simp [spSwap_apply, hj1, hj2, hi1]
          have hmul : adMatrix ((spSwap hn x hx : symplecticSubgroup n hn) : Matrix _ _ ℂ)
              (adMatrix ((spSwap hn x hx : symplecticSubgroup n hn) : Matrix _ _ ℂ)
                (spBasis hn x (spFlip hn x))) = spBasis hn x (spFlip hn x) := by
            rw [← adMatrix_mul, hsq]
            ext i j
            rw [adMatrix_apply, Matrix.mul_apply, Finset.sum_eq_single j
              (fun b _ hb ↦ by
                simp only [conjTranspose_apply, Matrix.of_apply]
                simp [Ne.symm hb])
              (fun h ↦ (h (Finset.mem_univ _)).elim)]
            rw [Matrix.mul_apply, Finset.sum_eq_single i
              (fun a _ ha ↦ by simp [Matrix.of_apply, Ne.symm ha])
              (fun h ↦ (h (Finset.mem_univ _)).elim)]
            simp only [conjTranspose_apply, Matrix.of_apply, ↓reduceIte, spBasis_apply,
              spFlip_spFlip]
            by_cases h1 : x = i ∧ spFlip hn x = j
            · obtain ⟨rfl, rfl⟩ := h1; simp
            · simp [h1]
          rw [adMatrix_spSwap_spBasis_flip hx, map_neg] at hmul
          exact neg_eq_iff_eq_neg.mp hmul
        rw [adMatrix_spSwap_spBasis_flip hx, h2, hB_neg_left, hB_neg_right, neg_neg] at h
        linarith
      have hrot := hB_inv (spSingleRot45 hn x hx) (spBasis hn x x) (spBasis hn x x)
      have hflip2 : B (spBasis hn (spFlip hn x) x) (spBasis hn (spFlip hn x) x) = c₁ := by
        simpa [spFlip_spFlip] using hB_flip_eq (spFlip hn x)
      rw [adMatrix_spSingleRot45_diag hx, hB_smul_left, hB_smul_right, hB_add_left, hB_add_right,
        hB_add_right, hB_flip_eq x, hflip2, hcross1, hcross2] at hrot
      linarith
    intro x
    by_cases hx : x ⟨0, by omega⟩ = false
    · exact hfalse x hx
    · have htx : spFlip hn x ⟨0, by omega⟩ = false := by
        rw [spFlip_apply_zero]
        cases h0 : x ⟨0, by omega⟩
        · exact (hx h0).elim
        · rfl
      have hneg : spBasis hn x x = -spBasis hn (spFlip hn x) (spFlip hn x) := by
        ext i j; simp [spBasis_apply, spFlip_spFlip, spSign_mul_self]
      rw [hneg, hB_neg_left, hB_neg_right, neg_neg]
      exact hfalse (spFlip hn x) htx
  -- 3. B(T_{x, x}, T_{y, y}) = 0 whenever y ≠ x and y ≠ τx
  have hB_diag_orth : ∀ x y : ι, y ≠ x → y ≠ spFlip hn x →
      B (spBasis hn x x) (spBasis hn y y) = 0 := by
    intro x y hyx hytx
    by_cases hx : x ⟨0, by omega⟩ = false
    · have h := hB_inv (spSwap hn x hx) (spBasis hn x x) (spBasis hn y y)
      rw [adMatrix_spSwap_spBasis_diag hx, adMatrix_spSwap_spBasis_diag_other hx hyx hytx,
        hB_neg_left] at h
      linarith
    · have htx : spFlip hn x ⟨0, by omega⟩ = false := by
        rw [spFlip_apply_zero]
        cases h0 : x ⟨0, by omega⟩
        · exact (hx h0).elim
        · rfl
      have hneg : spBasis hn x x = -spBasis hn (spFlip hn x) (spFlip hn x) := by
        ext i j; simp [spBasis_apply, spFlip_spFlip, spSign_mul_self]
      have h := hB_inv (spSwap hn (spFlip hn x) htx)
        (spBasis hn (spFlip hn x) (spFlip hn x)) (spBasis hn y y)
      have hy1 : y ≠ spFlip hn x := hytx
      have hy2 : y ≠ spFlip hn (spFlip hn x) := by rwa [spFlip_spFlip]
      rw [adMatrix_spSwap_spBasis_diag htx, adMatrix_spSwap_spBasis_diag_other htx hy1 hy2,
        hB_neg_left] at h
      rw [hneg, hB_neg_left]
      linarith
  -- 4. B(T_{x, y}, T_{x, y}) = (1/2) * c₁ whenever y ≠ τx
  have hB_off_eq : ∀ x y : ι, y ≠ spFlip hn x →
      B (spBasis hn x y) (spBasis hn x y) = (1 / 2 : ℝ) * c₁ := by
    have hboth_false : ∀ x y : ι, x ⟨0, by omega⟩ = false → y ⟨0, by omega⟩ = false →
        x ≠ y → B (spBasis hn x y) (spBasis hn x y) = (1 / 2 : ℝ) * c₁ := by
      intro x y hx hy hxy
      have hdisj : ∀ a b : ι, a ⟨0, by omega⟩ = false → b ⟨0, by omega⟩ = false →
          a ≠ spFlip hn b := fun a b ha hb heq ↦ by
        have h0 := congr_fun heq ⟨0, by omega⟩
        rw [spFlip_apply_zero, ha, hb] at h0
        cases h0
      -- Prove B(T_{x, y}, T_{y, x}) = 0 using spPhase with θ(x) = I, θ(τx) = -I, else 1
      let θ : ι → ℂ := fun z ↦
        if z = x then Complex.I else if z = spFlip hn x then -Complex.I else 1
      have hθ_norm : ∀ z, star (θ z) * θ z = 1 := fun z ↦ by
        dsimp only [θ]; split_ifs <;> simp
      have hθ_pair : ∀ z, θ (spFlip hn z) = star (θ z) := fun z ↦ by
        dsimp only [θ]
        by_cases h1 : z = x
        · subst h1; simp [spFlip_ne hn z]
        · by_cases h2 : z = spFlip hn x
          · subst h2; simp [spFlip_spFlip, spFlip_ne hn x]
          · have ha : spFlip hn z ≠ x := fun h ↦ h2 ((spFlip_eq_iff hn z x).mp h)
            have hb : spFlip hn z ≠ spFlip hn x := fun h ↦ h1 (spFlip_injective hn h)
            simp [h1, h2, ha, hb]
      have hcross : ∀ u v : ι, u ⟨0, by omega⟩ = false → v ⟨0, by omega⟩ = false → u ≠ v →
          B (spBasis hn u v) (spBasis hn v u) = 0 := by
        intro u v hu hv huv
        let θ' : ι → ℂ := fun z ↦
          if z = u then Complex.I else if z = spFlip hn u then -Complex.I else 1
        have hθ'_n : ∀ z, star (θ' z) * θ' z = 1 := fun z ↦ by dsimp only [θ']; split_ifs <;> simp
        have hθ'_p : ∀ z, θ' (spFlip hn z) = star (θ' z) := fun z ↦ by
          dsimp only [θ']
          by_cases h1 : z = u
          · subst h1; simp [spFlip_ne hn z]
          · by_cases h2 : z = spFlip hn u
            · subst h2; simp [spFlip_spFlip, spFlip_ne hn u]
            · have ha : spFlip hn z ≠ u := fun h ↦ h2 ((spFlip_eq_iff hn z u).mp h)
              have hb : spFlip hn z ≠ spFlip hn u := fun h ↦ h1 (spFlip_injective hn h)
              simp [h1, h2, ha, hb]
        have h := hB_inv (spPhase hn θ' hθ'_n hθ'_p) (spBasis hn u v) (spBasis hn v u)
        rw [adMatrix_spPhase_spBasis, adMatrix_spPhase_spBasis] at h
        have hvu' : v ≠ spFlip hn u := hdisj v u hv hu
        have hc1 : θ' u * star (θ' v) = Complex.I := by simp [θ', huv.symm, hvu']
        have hc2 : θ' v * star (θ' u) = -Complex.I := by simp [θ', huv.symm, hvu']
        rw [hc1, hc2, hB_I_negI] at h
        linarith
      -- B(T_{x, y}, T_{x, y}) = B(T_{y, x}, T_{y, x}) via spPairSwap x y
      have hsym : B (spBasis hn y x) (spBasis hn y x) = B (spBasis hn x y) (spBasis hn x y) := by
        let π : Equiv.Perm ι := Equiv.swap x y * Equiv.swap (spFlip hn x) (spFlip hn y)
        have hπx : π x = y := by
          simp only [π, Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne (hdisj x x hx hx) (hdisj x y hx hy), Equiv.swap_apply_left]
        have hπy : π y = x := by
          simp only [π, Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne (hdisj y x hy hx) (hdisj y y hy hy),
            Equiv.swap_apply_right]
        have h := hB_inv (spPairSwap hn x y hx hy) (spBasis hn x y) (spBasis hn x y)
        rw [adMatrix_spPairSwap_spBasis, hπx, hπy] at h
        exact h
      -- Apply spPairRot45 to T_{x, x} - T_{y, y} ↦ T_{x, y} + T_{y, x}
      have hrot := hB_inv (spPairRot45 hn hx hy hxy)
        (spBasis hn x x - spBasis hn y y) (spBasis hn x x - spBasis hn y y)
      rw [adMatrix_spPairRot45_sub hx hy hxy] at hrot
      have hsub : spBasis hn x x - spBasis hn y y =
          spBasis hn x x + ((-1 : ℝ) : ℂ) • spBasis hn y y := by simp [sub_eq_add_neg]
      rw [hsub, hB_add_left, hB_add_right, hB_add_right, hB_add_left, hB_add_right, hB_add_right,
        hB_smul_left, hB_smul_right, hB_smul_right, hB_smul_left, hB_diag_eq x, hB_diag_eq y,
        hB_diag_orth x y hxy.symm (hdisj y x hy hx), hB_diag_orth y x hxy (hdisj x y hx hy),
        hcross x y hx hy hxy, hcross y x hy hx hxy.symm, hsym] at hrot
      linarith
    intro x y hy_nflip
    by_cases hxy : x = y
    · subst hxy; exact hB_diag_eq x
    · by_cases hx : x ⟨0, by omega⟩ = false
      · by_cases hy : y ⟨0, by omega⟩ = false
        · exact hboth_false x y hx hy hxy
        · have hty : spFlip hn y ⟨0, by omega⟩ = false := by
            rw [spFlip_apply_zero]
            cases h0 : y ⟨0, by omega⟩
            · exact (hy h0).elim
            · rfl
          have h1 : x ≠ spFlip hn y := fun h ↦ hy_nflip ((spFlip_eq_iff hn y x).mp h.symm)
          have h2 : x ≠ spFlip hn (spFlip hn y) := by rwa [spFlip_spFlip]
          have h := hB_inv (spSwap hn (spFlip hn y) hty)
            (spBasis hn x (spFlip hn y)) (spBasis hn x (spFlip hn y))
          rw [adMatrix_spSwap_spBasis_right hty h1 h2, spFlip_spFlip] at h
          rw [h, hboth_false x (spFlip hn y) hx hty h1]
      · have htx : spFlip hn x ⟨0, by omega⟩ = false := by
          rw [spFlip_apply_zero]
          cases h0 : x ⟨0, by omega⟩
          · exact (hx h0).elim
          · rfl
        have hy1 : y ≠ spFlip hn x := hy_nflip
        have hy2 : y ≠ spFlip hn (spFlip hn x) := by rw [spFlip_spFlip]; exact Ne.symm hxy
        have h := hB_inv (spSwap hn (spFlip hn x) htx)
          (spBasis hn (spFlip hn x) y) (spBasis hn (spFlip hn x) y)
        rw [adMatrix_spSwap_spBasis_left htx hy1 hy2, spFlip_spFlip] at h
        rw [h]
        by_cases hy : y ⟨0, by omega⟩ = false
        · exact hboth_false (spFlip hn x) y htx hy (Ne.symm hy1)
        · have hty : spFlip hn y ⟨0, by omega⟩ = false := by
            rw [spFlip_apply_zero]
            cases h0 : y ⟨0, by omega⟩
            · exact (hy h0).elim
            · rfl
          have h1 : spFlip hn x ≠ spFlip hn y := fun h ↦ hxy (spFlip_injective hn h)
          have h2 : spFlip hn x ≠ spFlip hn (spFlip hn y) := by
            rw [spFlip_spFlip]; exact Ne.symm hy1
          have h' := hB_inv (spSwap hn (spFlip hn y) hty)
            (spBasis hn (spFlip hn x) (spFlip hn y)) (spBasis hn (spFlip hn x) (spFlip hn y))
          rw [adMatrix_spSwap_spBasis_right hty h1 h2, spFlip_spFlip] at h'
          rw [h', hboth_false (spFlip hn x) (spFlip hn y) htx hty h1]
  -- 5. Pointwise W-invariance: ∑_{x, y} g_W(T_{x, y}, T_{x, y}) = 2 * dL * (dL + 1) / d
  have htrace_inv : ∀ W : symplecticSubgroup n hn,
      ∑ x : ι, ∑ y : ι, g W (spBasis hn x y) (spBasis hn x y) =
        (2 * dL * (dL + 1)) / d := by
    intro W
    let M : Matrix ι ι ℂ := W
    have hMM' : M * Mᴴ = 1 := (mem_unitaryGroup_iff).mp W.1.prop
    have hM_orth : ∀ a b : ι, ∑ x : ι, M a x * star (M b x) = if a = b then 1 else 0 := by
      intro a b
      have h := congr_fun (congr_fun hMM' a) b
      simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using h
    have hquad : ∀ i j k l : ι,
        ∑ x : ι, ∑ y : ι,
            star (adMatrix M (spBasis hn x y) i j) * adMatrix M (spBasis hn x y) k l =
          (2 : ℂ) * ((if i = k then 1 else 0) * (if j = l then 1 else 0) -
            spSign hn i * spSign hn j *
              ((if spFlip hn j = k then 1 else 0) * (if spFlip hn i = l then 1 else 0))) := by
      intro i j k l
      have hterm : ∀ x y : ι,
          star (adMatrix M (spBasis hn x y) i j) * adMatrix M (spBasis hn x y) k l =
            (M k x * star (M i x)) * (M j y * star (M l y)) -
            spSign hn k * spSign hn l *
              ((M (spFlip hn l) x * star (M i x)) * (M j y * star (M (spFlip hn k) y))) -
            spSign hn i * spSign hn j *
              ((M k x * star (M (spFlip hn j) x)) * (M (spFlip hn i) y * star (M l y))) +
            (spSign hn i * spSign hn j * spSign hn k * spSign hn l) *
              ((M (spFlip hn l) x * star (M (spFlip hn j) x)) *
                (M (spFlip hn i) y * star (M (spFlip hn k) y))) := by
        intro x y
        rw [adMatrix_spBasis_apply, adMatrix_spBasis_apply]
        simp only [star_sub, star_mul', star_star, spSign_star]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hM_orth]
      have h1 : (if k = i then (1 : ℂ) else 0) * (if j = l then 1 else 0) =
          (if i = k then 1 else 0) * (if j = l then 1 else 0) := by
        by_cases h : i = k <;> simp [h, Ne.symm]
      have h2 : spSign hn k * spSign hn l *
            ((if spFlip hn l = i then (1 : ℂ) else 0) * (if j = spFlip hn k then 1 else 0)) =
          spSign hn i * spSign hn j *
            ((if spFlip hn j = k then 1 else 0) * (if spFlip hn i = l then 1 else 0)) := by
        by_cases ha : spFlip hn j = k
        · by_cases hb : spFlip hn i = l
          · subst ha hb
            simp only [spFlip_spFlip, ↓reduceIte, spSign_spFlip]
            ring
          · have : spFlip hn l ≠ i := fun h ↦ hb ((spFlip_eq_iff hn l i).mp h).symm
            simp [hb, this]
        · have : j ≠ spFlip hn k := fun h ↦ ha ((spFlip_eq_iff hn j k).mpr h)
          simp [ha, this]
      have h3 : spSign hn i * spSign hn j *
            ((if k = spFlip hn j then (1 : ℂ) else 0) * (if spFlip hn i = l then 1 else 0)) =
          spSign hn i * spSign hn j *
            ((if spFlip hn j = k then 1 else 0) * (if spFlip hn i = l then 1 else 0)) := by
        by_cases h : spFlip hn j = k <;> simp [h, Ne.symm]
      have h4 : spSign hn i * spSign hn j * spSign hn k * spSign hn l *
            ((if spFlip hn l = spFlip hn j then (1 : ℂ) else 0) *
              (if spFlip hn i = spFlip hn k then 1 else 0)) =
          (if i = k then 1 else 0) * (if j = l then 1 else 0) := by
        by_cases ha : i = k
        · by_cases hb : j = l
          · subst ha hb
            simp only [↓reduceIte, mul_one]
            calc
              spSign hn i * spSign hn j * spSign hn i * spSign hn j
                = (spSign hn i * spSign hn i) * (spSign hn j * spSign hn j) := by ring
              _ = 1 := by rw [spSign_mul_self, spSign_mul_self, one_mul]
          · have : spFlip hn l ≠ spFlip hn j := fun h ↦ hb (spFlip_injective hn h).symm
            simp [hb, this]
        · have : spFlip hn i ≠ spFlip hn k := fun h ↦ ha (spFlip_injective hn h)
          simp [ha, this]
      rw [h1, h2, h3, h4]
      ring
    have hg_eval : ∀ X : Matrix ι ι ℂ,
        g W X X = (((2 ^ n : ℂ)⁻¹) * ((2 ^ (n - m) : ℂ)⁻¹) *
          ∑ i : ι, ∑ j : ι, if (e j).2 = (e i).2 then
            ∑ r : Fin (n - m) → Bool,
              star (adMatrix M X j i) *
                adMatrix M X (e.symm ((e j).1, r)) (e.symm ((e i).1, r))
          else 0).re := by
      intro X
      dsimp only [g]
      have hcast : ((2 ^ n : ℝ)⁻¹) *
          ((adMatrix M X)ᴴ * spHsProjSplit hm (adMatrix M X)).trace.re =
          (((2 ^ n : ℂ)⁻¹) * ((adMatrix M X)ᴴ * spHsProjSplit hm (adMatrix M X)).trace).re := by
        have h2 : ((2 ^ n : ℂ)⁻¹) = (((2 ^ n : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [h2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hcast]
      congr 1
      rw [mul_assoc]
      congr 1
      simp only [trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply, spHsProjSplit_apply hm]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [e]
      by_cases h : ((splitQubitsEquiv m n hm) j).2 = ((splitQubitsEquiv m n hm) i).2
      · simp only [h, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      · simp [h]
    have hLHS_re : ∑ x : ι, ∑ y : ι, g W (spBasis hn x y) (spBasis hn x y) =
        (((2 ^ n : ℂ)⁻¹) * ((2 ^ (n - m) : ℂ)⁻¹) *
          ∑ i : ι, ∑ j : ι, if (e j).2 = (e i).2 then
            ∑ r : Fin (n - m) → Bool,
              (2 : ℂ) * ((if j = e.symm ((e j).1, r) then 1 else 0) *
                  (if i = e.symm ((e i).1, r) then 1 else 0) -
                spSign hn j * spSign hn i *
                  ((if spFlip hn i = e.symm ((e j).1, r) then 1 else 0) *
                    (if spFlip hn j = e.symm ((e i).1, r) then 1 else 0)))
          else 0).re := by
      simp_rw [hg_eval, ← Complex.re_sum]
      congr 1
      let coeff : ℂ := ((2 ^ n : ℂ)⁻¹) * ((2 ^ (n - m) : ℂ)⁻¹)
      have hpull : (∑ x : ι, ∑ y : ι, coeff * ∑ i : ι, ∑ j : ι,
            if (e j).2 = (e i).2 then ∑ r : Fin (n - m) → Bool,
              star (adMatrix M (spBasis hn x y) j i) *
                adMatrix M (spBasis hn x y) (e.symm ((e j).1, r)) (e.symm ((e i).1, r))
            else 0) =
          coeff * ∑ x : ι, ∑ y : ι, ∑ i : ι, ∑ j : ι,
            if (e j).2 = (e i).2 then ∑ r : Fin (n - m) → Bool,
              star (adMatrix M (spBasis hn x y) j i) *
                adMatrix M (spBasis hn x y) (e.symm ((e j).1, r)) (e.symm ((e i).1, r))
            else 0 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
      change (∑ x : ι, ∑ y : ι, coeff * _) = coeff * _
      rw [hpull]
      congr 1
      calc
        ∑ x : ι, ∑ y : ι, ∑ i : ι, ∑ j : ι,
            (if (e j).2 = (e i).2 then
              ∑ r : Fin (n - m) → Bool,
                star (adMatrix M (spBasis hn x y) j i) *
                  adMatrix M (spBasis hn x y) (e.symm ((e j).1, r)) (e.symm ((e i).1, r))
            else 0)
          = ∑ x : ι, ∑ i : ι, ∑ j : ι, ∑ y : ι,
              (if (e j).2 = (e i).2 then
                ∑ r : Fin (n - m) → Bool,
                  star (adMatrix M (spBasis hn x y) j i) *
                    adMatrix M (spBasis hn x y) (e.symm ((e j).1, r)) (e.symm ((e i).1, r))
              else 0) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ i : ι, ∑ j : ι, ∑ x : ι, ∑ y : ι,
              (if (e j).2 = (e i).2 then
                ∑ r : Fin (n - m) → Bool,
                  star (adMatrix M (spBasis hn x y) j i) *
                    adMatrix M (spBasis hn x y) (e.symm ((e j).1, r)) (e.symm ((e i).1, r))
              else 0) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ i : ι, ∑ j : ι, if (e j).2 = (e i).2 then
              ∑ r : Fin (n - m) → Bool,
                ∑ x : ι, ∑ y : ι,
                  star (adMatrix M (spBasis hn x y) j i) *
                    adMatrix M (spBasis hn x y) (e.symm ((e j).1, r)) (e.symm ((e i).1, r))
            else 0 := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              by_cases h : (e j).2 = (e i).2
              · simp only [h, ↓reduceIte]
                rw [Finset.sum_comm]
                conv_lhs =>
                  arg 2; ext y; rw [Finset.sum_comm]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
              · simp [h]
        _ = _ := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              split_ifs with h
              · refine Finset.sum_congr rfl fun r _ ↦ hquad j i _ _
              · rfl
    rw [hLHS_re]
    -- Relate spFlip and spSign to the left factor Fin m → Bool (using 1 ≤ m)
    have h0m : (⟨0, by omega⟩ : Fin n).1 < m := hm1
    have hflip_split : ∀ (a : Fin m → Bool) (s : Fin (n - m) → Bool),
        spFlip hn (e.symm (a, s)) = e.symm (spFlip hm1 a, s) := by
      intro a s
      ext k
      dsimp only [e]
      by_cases hk0 : k = ⟨0, by omega⟩
      · subst hk0
        rw [spFlip_apply_zero,
          splitQubitsEquiv_symm_apply_lt hm (a, s) h0m,
          splitQubitsEquiv_symm_apply_lt hm (spFlip hm1 a, s) h0m]
        dsimp only
        rw [spFlip_apply_zero]
      · rw [spFlip_apply_ne hn _ hk0]
        by_cases hkm : k.1 < m
        · rw [splitQubitsEquiv_symm_apply_lt hm (a, s) hkm,
            splitQubitsEquiv_symm_apply_lt hm (spFlip hm1 a, s) hkm]
          dsimp only
          rw [spFlip_apply_ne hm1 a (fun h ↦ hk0 (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)))]
        · have hge : m ≤ k.1 := by omega
          rw [splitQubitsEquiv_symm_apply_ge hm (a, s) hge,
            splitQubitsEquiv_symm_apply_ge hm (spFlip hm1 a, s) hge]
    have hsign_split : ∀ (a : Fin m → Bool) (s : Fin (n - m) → Bool),
        spSign hn (e.symm (a, s)) = spSign hm1 a := by
      intro a s
      dsimp only [e]
      rw [spSign_apply, spSign_apply, splitQubitsEquiv_symm_apply_lt hm (a, s) h0m]
    have hcount : ∑ i : ι, ∑ j : ι, (if (e j).2 = (e i).2 then
          ∑ r : Fin (n - m) → Bool,
            (2 : ℂ) * ((if j = e.symm ((e j).1, r) then 1 else 0) *
                (if i = e.symm ((e i).1, r) then 1 else 0) -
              spSign hn j * spSign hn i *
                ((if spFlip hn i = e.symm ((e j).1, r) then 1 else 0) *
                  (if spFlip hn j = e.symm ((e i).1, r) then 1 else 0)))
        else 0) = (2 : ℂ) * (2 ^ (n - m) : ℂ) * ((2 ^ m : ℂ) * ((2 ^ m : ℂ) + 1)) := by
      have heq_sum := Fintype.sum_equiv e.symm
        (fun p : (Fin m → Bool) × (Fin (n - m) → Bool) ↦
          ∑ q : (Fin m → Bool) × (Fin (n - m) → Bool),
            if q.2 = p.2 then
              ∑ r : Fin (n - m) → Bool,
                (2 : ℂ) * ((if q = (q.1, r) then 1 else 0) * (if p = (p.1, r) then 1 else 0) -
                  spSign hm1 q.1 * spSign hm1 p.1 *
                    ((if (spFlip hm1 p.1, p.2) = (q.1, r) then 1 else 0) *
                      (if (spFlip hm1 q.1, q.2) = (p.1, r) then 1 else 0)))
            else 0)
        (fun i : ι ↦ ∑ j : ι, if (e j).2 = (e i).2 then
          ∑ r : Fin (n - m) → Bool,
            (2 : ℂ) * ((if j = e.symm ((e j).1, r) then 1 else 0) *
                (if i = e.symm ((e i).1, r) then 1 else 0) -
              spSign hn j * spSign hn i *
                ((if spFlip hn i = e.symm ((e j).1, r) then 1 else 0) *
                  (if spFlip hn j = e.symm ((e i).1, r) then 1 else 0))) else 0)
        (fun p ↦ by
          refine Fintype.sum_equiv e.symm _ _ fun q ↦ ?_
          simp only [Equiv.apply_symm_apply]
          split_ifs with h
          · refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp only [hflip_split, hsign_split, e.symm.injective.eq_iff]
          · rfl)
      rw [← heq_sum]
      simp only [Fintype.sum_prod_type]
      have hinner : ∀ (a : Fin m → Bool) (s : Fin (n - m) → Bool),
          ∑ b : Fin m → Bool, ∑ t : Fin (n - m) → Bool,
            (if t = s then
              ∑ r : Fin (n - m) → Bool,
                (2 : ℂ) * ((if (b, t) = (b, r) then 1 else 0) * (if (a, s) = (a, r) then 1 else 0) -
                  spSign hm1 b * spSign hm1 a *
                    ((if (spFlip hm1 a, s) = (b, r) then 1 else 0) *
                      (if (spFlip hm1 b, t) = (a, r) then 1 else 0)))
            else 0) = (2 : ℂ) * ((2 ^ m : ℂ) + 1) := by
        intro a s
        have hstep : ∀ b : Fin m → Bool,
            ∑ t : Fin (n - m) → Bool,
              (if t = s then
                ∑ r : Fin (n - m) → Bool,
                  (2 : ℂ) * ((if (b, t) = (b, r) then 1 else 0) *
                      (if (a, s) = (a, r) then 1 else 0) -
                    spSign hm1 b * spSign hm1 a *
                      ((if (spFlip hm1 a, s) = (b, r) then 1 else 0) *
                        (if (spFlip hm1 b, t) = (a, r) then 1 else 0)))
              else 0) = (2 : ℂ) * (1 + if spFlip hm1 a = b then 1 else 0) := by
          intro b
          rw [Finset.sum_eq_single s (fun t _ ht ↦ by simp [ht])
            (fun h ↦ (h (Finset.mem_univ _)).elim)]
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single s (fun r _ hr ↦ by simp [Prod.mk.injEq, Ne.symm hr])
            (fun h ↦ (h (Finset.mem_univ _)).elim)]
          simp only [Prod.mk.injEq, and_true, ↓reduceIte, mul_one]
          by_cases hab : spFlip hm1 a = b
          · subst hab
            simp only [spFlip_spFlip, ↓reduceIte, mul_one, spSign_spFlip]
            rw [neg_mul, spSign_mul_self]; ring
          · simp [hab]
        simp_rw [hstep]
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Fintype.card_fin]
        push_cast; rfl
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_pi,
        Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      push_cast; ring
    rw [hcount]
    have h2R : ((2 : ℂ) ^ (n - m)) ≠ 0 := pow_ne_zero _ two_ne_zero
    have hsimp : ((2 ^ n : ℂ)⁻¹) * ((2 ^ (n - m) : ℂ)⁻¹) *
        ((2 : ℂ) * (2 ^ (n - m) : ℂ) * ((2 ^ m : ℂ) * ((2 ^ m : ℂ) + 1))) =
        (((2 * dL * (dL + 1)) / d : ℝ) : ℂ) := by
      dsimp only [d, dL]
      push_cast
      field_simp [h2R, pow_ne_zero n (two_ne_zero : (2 : ℂ) ≠ 0)]
    rw [hsimp, Complex.ofReal_re]
  -- 6. Integrate htrace_inv to solve for c₁
  have hcard_ι : (Fintype.card ι : ℝ) = d := by
    simp [ι, d, Fintype.card_pi, Fintype.card_bool]
  have hLHS_int : ∑ x : ι, ∑ y : ι, B (spBasis hn x y) (spBasis hn x y) =
      (2 * dL * (dL + 1)) / d := by
    have hsum_int : ∑ x : ι, ∑ y : ι, B (spBasis hn x y) (spBasis hn x y) =
        ∫ W : symplecticSubgroup n hn, ∑ x : ι, ∑ y : ι, g W (spBasis hn x y) (spBasis hn x y)
          ∂(TauCeti.haarProb (symplecticSubgroup n hn)) := by
      calc
        ∑ x : ι, ∑ y : ι, B (spBasis hn x y) (spBasis hn x y)
          = ∑ x : ι, ∫ W : symplecticSubgroup n hn, ∑ y : ι, g W (spBasis hn x y) (spBasis hn x y)
              ∂(TauCeti.haarProb (symplecticSubgroup n hn)) :=
            Finset.sum_congr rfl fun x _ ↦ (integral_finsetSum _ fun y _ ↦ hint_g _ _).symm
        _ = _ := (integral_finsetSum _ fun x _ ↦
            integrable_finsetSum _ fun y _ ↦ hint_g _ _).symm
    rw [hsum_int]
    simp_rw [htrace_inv]
    simp
  have hLHS_c1 : ∑ x : ι, ∑ y : ι, B (spBasis hn x y) (spBasis hn x y) =
      (d * (d + 1) / 2) * c₁ := by
    have hrow : ∀ x : ι, ∑ y : ι, B (spBasis hn x y) (spBasis hn x y) =
        c₁ + (d - 1) * ((1 / 2 : ℝ) * c₁) := by
      intro x
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (spFlip hn x)), hB_flip_eq x]
      have hoff : ∑ y ∈ Finset.univ.erase (spFlip hn x), B (spBasis hn x y) (spBasis hn x y) =
          (d - 1) * ((1 / 2 : ℝ) * c₁) := by
        rw [Finset.sum_congr rfl fun y hy ↦ hB_off_eq x y (Finset.ne_of_mem_erase hy),
          Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Nat.cast_sub (Fintype.card_pos (α := ι)), Nat.cast_one, hcard_ι]
      rw [hoff]
    simp_rw [hrow]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_ι]
    ring
  -- 7. Express Z1 = ∑_{x : x_0 = false} T_{x, x} and evaluate B(Z1, Z1)
  let S0 : Finset ι := Finset.univ.filter fun x : ι ↦ x ⟨0, by omega⟩ = false
  have hZ1_eq : Z1 = ∑ x ∈ S0, spBasis hn x x := by
    ext i j
    rw [Matrix.sum_apply]
    have hZ1_app : Z1 i j = if i = j then spSign hn i else 0 := by
      dsimp only [Z1]
      rw [pauliZPow_apply]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, dotProduct]
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)
          (fun k _ hk ↦ by simp only [hk, decide_false]; cases i k <;> rfl)
          (fun h ↦ (h (Finset.mem_univ _)).elim)]
        simp only [decide_true, spSign_apply]
        have htf : (true : Bool) * false = false := rfl
        have htt : (true : Bool) * true = true := rfl
        cases i ⟨0, by omega⟩ <;> simp [Cslib.BitString.signVal, htf, htt]
      · simp [hij]
    rw [hZ1_app]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i ⟨0, by omega⟩ = false
      · have hiS : i ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [Finset.sum_eq_single i
          (fun x hx hxi ↦ by
            have hx0 : x ⟨0, by omega⟩ = false := (Finset.mem_filter.mp hx).2
            have htx : spFlip hn x ≠ i := fun h ↦ by
              have h0 := congr_fun h ⟨0, by omega⟩
              rw [spFlip_apply_zero, hx0, hi] at h0; cases h0
            simp [spBasis_apply, hxi, htx])
          (fun h ↦ (h hiS).elim)]
        simp [spBasis_apply, spSign_apply, hi, (spFlip_ne hn i)]
      · have hti0 : spFlip hn i ⟨0, by omega⟩ = false := by
          rw [spFlip_apply_zero]
          cases h0 : i ⟨0, by omega⟩
          · exact (hi h0).elim
          · rfl
        have htiS : spFlip hn i ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hti0⟩
        rw [Finset.sum_eq_single (spFlip hn i)
          (fun x hx hxti ↦ by
            have hx0 : x ⟨0, by omega⟩ = false := (Finset.mem_filter.mp hx).2
            have hxi : x ≠ i := fun h ↦ hi (h ▸ hx0)
            have htx : spFlip hn x ≠ i := fun h ↦ hxti ((spFlip_eq_iff hn x i).mp h)
            simp [spBasis_apply, hxi, htx])
          (fun h ↦ (h htiS).elim)]
        have hi_true : i ⟨0, by omega⟩ = true := by
          cases h0 : i ⟨0, by omega⟩
          · exact (hi h0).elim
          · rfl
        simp [spBasis_apply, spFlip_spFlip, spFlip_ne hn i, spSign_apply, hi_true, hti0]
    · rw [Finset.sum_eq_zero fun x _ ↦ by
        simp only [spBasis_apply]
        have h1 : ¬ (x = i ∧ x = j) := fun ⟨a, b⟩ ↦ hij (a.symm.trans b)
        have h2 : ¬ (spFlip hn x = i ∧ spFlip hn x = j) := fun ⟨a, b⟩ ↦ hij (a.symm.trans b)
        simp [h1, h2]]
      simp [hij]
  have hS0_card : (S0.card : ℝ) = d / 2 := by
    let S1 : Finset ι := Finset.univ.filter fun x : ι ↦ x ⟨0, by omega⟩ = true
    have hdisj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun x h0 h1 ↦ by
      have a := (Finset.mem_filter.mp h0).2
      have b := (Finset.mem_filter.mp h1).2
      rw [a] at b; cases b
    have hunion : S0 ∪ S1 = Finset.univ := by
      ext x
      simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases x ⟨0, by omega⟩ <;> simp
    have hcard_eq : S0.card = S1.card := by
      refine Finset.card_bij (fun x _ ↦ spFlip hn x) ?_ ?_ ?_
      · intro x hx
        have hx0 := (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [spFlip_apply_zero, hx0]; rfl⟩
      · intro a _ b _ h; exact spFlip_injective hn h
      · intro y hy
        have hy0 := (Finset.mem_filter.mp hy).2
        refine ⟨spFlip hn y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [spFlip_apply_zero, hy0]; rfl⟩, spFlip_spFlip hn y⟩
    have hsum : S0.card + S1.card = Fintype.card ι := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
    have hcast : (S0.card : ℝ) + (S0.card : ℝ) = d := by
      rw [← hcard_ι]
      rw [← hcard_eq] at hsum
      exact_mod_cast hsum
    linarith
  have hBZ1 : B Z1 Z1 = (d / 4) * c₁ := by
    rw [hZ1_eq, hB_sum_left]
    have hrow : ∀ x ∈ S0, B (spBasis hn x x) (∑ y ∈ S0, spBasis hn y y) = (1 / 2 : ℝ) * c₁ := by
      intro x hx
      rw [hB_sum_right, Finset.sum_eq_single x
        (fun y hy hyx ↦ by
          have hx0 : x ⟨0, by omega⟩ = false := (Finset.mem_filter.mp hx).2
          have hy0 : y ⟨0, by omega⟩ = false := (Finset.mem_filter.mp hy).2
          have hytx : y ≠ spFlip hn x := fun h ↦ by
            have h0 := congr_fun h ⟨0, by omega⟩
            rw [spFlip_apply_zero, hx0, hy0] at h0; cases h0
          exact hB_diag_orth x y hyx hytx)
        (fun h ↦ (h hx).elim)]
      exact hB_diag_eq x
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, nsmul_eq_mul, hS0_card]
    ring
  have hgoal_eq : ∫ W : symplecticSubgroup n hn,
      pauliOTOC ((adMatrix (W : Matrix _ _ ℂ) Z1).submatrix e.symm e.symm)
      ∂(TauCeti.haarProb (symplecticSubgroup n hn)) = B Z1 Z1 := by
    dsimp only [B, g]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W ↦ ?_)
    dsimp only
    rw [pauliOTOC_eq_hsProjLeft, spTrace_conjTranspose_mul_hsProjSplit]
    congr 2
    have hcard : Fintype.card ((Fin m → Bool) × (Fin (n - m) → Bool)) = 2 ^ n := by
      rw [← Fintype.card_congr e, Fintype.card_pi, Fintype.card_bool, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin]
    rw [hcard]; push_cast; rfl
  rw [hgoal_eq, hBZ1]
  have hd_pos : (0 : ℝ) < d := by dsimp only [d]; positivity
  have hden_pos : (0 : ℝ) < d * (d + 1) := by positivity
  rw [hLHS_c1] at hLHS_int
  have hc1_eq : d * (d + 1) * c₁ = (4 * dL * (dL + 1)) / d := by linear_combination 2 * hLHS_int
  have hmul : (d / 4 * c₁) * (d * (d + 1)) = dL * (dL + 1) := by
    calc
      (d / 4 * c₁) * (d * (d + 1)) = (d / 4) * (d * (d + 1) * c₁) := by ring
      _ = (d / 4) * ((4 * dL * (dL + 1)) / d) := by rw [hc1_eq]
      _ = dL * (dL + 1) := by field_simp [hd_pos.ne']
  exact (eq_div_iff hden_pos.ne').mpr hmul

/-- **Corollary 2 (symplectic case, `cor:orthogonal-symplectic`)**: Let `μE` be any probability
ensemble of `n`-qubit unitaries supported on depth-`L` nearest-neighbour 1D circuits. For `n ≥ 2`
and `L + 2 ≤ n`, with `d = 2^n`,
`‖Φ_{μE}^(2) - Φ_{μ_{Sp(d/2)}}^(2)‖_◇ ≥ (3d + 2) / (4(d + 1))`. -/
theorem symplectic_shallow_design_lower_bound {n L : ℕ} (hn : 2 ≤ n) (hL : L + 2 ≤ n)
    (μE : Measure (unitaryGroup (Fin n → Bool) ℂ)) [IsProbabilityMeasure μE]
    (hdepth : ∀ U ∈ μE.support, IsDepthLCircuit n L U) :
    let d : ℝ := (2 : ℝ) ^ n
    (3 * d + 2) / (4 * (d + 1)) ≤
      diamondNorm (momentChannel μE 2 -
        momentChannel (haarMeasureOn (symplecticSubgroup n (by omega))) 2) := by
  intro d
  let m := L + 1
  have hm1 : 1 ≤ m := by omega
  have hm : m ≤ n := by omega
  let e := splitQubitsEquiv m n hm
  let j₀ : Fin n := ⟨0, by omega⟩
  let Z1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := pauliZPow (fun k ↦ decide (k = j₀))
  have hZ1_unit : Z1 ∈ unitaryGroup (Fin n → Bool) ℂ := pauliZPow_mem_unitaryGroup _
  have hZ1_supp : SupportedOn {j₀} Z1 := by
    have hfun : (fun k : Fin n ↦ decide (k = j₀)) = Pi.single j₀ true := by
      ext k; by_cases hk : k = j₀
      · subst hk; simp
      · simp [hk]; rfl
    have hzero : (0 : Fin n → Bool) = Pi.single j₀ false := by
      ext k; by_cases hk : k = j₀
      · subst hk; simp; rfl
      · simp [hk]
    have h1 : Z1 = pauliString (Pi.single j₀ false) (Pi.single j₀ true) := by
      rw [← hfun, ← hzero]
      simp [Z1, pauliString, pauliXPow_zero]
    rw [h1]
    exact supportedOn_pauliString_single j₀ false true
  have hsupp : ∀ U ∈ μE.support, ∃ U_L ∈ unitaryGroup (Fin m → Bool) ℂ,
      (adMatrix (U : Matrix _ _ ℂ) Z1).submatrix e.symm e.symm =
        U_L ⊗ₖ (1 : Matrix (Fin (n - m) → Bool) (Fin (n - m) → Bool) ℂ) := by
    intro U hU
    have hcone : j₀.1 + L < m := by dsimp [j₀, m]; omega
    obtain ⟨U_L, hUL_eq⟩ :=
      exists_kronecker_one_adMatrix_depthLCircuit hm hcone (hdepth U hU) hZ1_supp
    have hAd_unit : (adMatrix (U : Matrix _ _ ℂ) Z1).submatrix e.symm e.symm ∈
        unitaryGroup ((Fin m → Bool) × (Fin (n - m) → Bool)) ℂ := by
      have hAd : adMatrix (U : Matrix _ _ ℂ) Z1 ∈ unitaryGroup (Fin n → Bool) ℂ :=
        adMatrix_mem_unitaryGroup U.prop hZ1_unit
      have hU' := (unitaryGroupCongr e.symm ⟨_, hAd⟩).prop
      rwa [unitaryGroupCongr_apply] at hU'
    rw [hUL_eq] at hAd_unit
    exact ⟨U_L, mem_unitaryGroup_of_kronecker_one_mem hAd_unit, hUL_eq⟩
  have hbound := diamondNorm_momentChannel_two_ge_one_sub_otoc_of_equiv e
    (symplecticSubgroup n (by omega))
    (isMaximallyEntangled_symplecticInvariantState n (by omega))
    (symplecticInvariantState_invariant n (by omega)) hZ1_unit μE hsupp
  rw [symplectic_pauliZ_otoc hm1 hm] at hbound
  let dL : ℝ := (2 : ℝ) ^ m
  have hd_pos : (0 : ℝ) < d := by dsimp only [d]; positivity
  have hdL_le : 2 * dL ≤ d := by
    dsimp only [d, dL]
    have hpow : (2 : ℝ) * (2 : ℝ) ^ m = (2 : ℝ) ^ (m + 1) := (pow_succ' (2 : ℝ) m).symm
    rw [hpow]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hdL_pos : 0 ≤ dL := by positivity
  have hden_pos : 0 < d * (d + 1) := by positivity
  have hineq : (3 * d + 2) / (4 * (d + 1)) ≤ 1 - (dL * (dL + 1)) / (d * (d + 1)) := by
    have hrewrite : (3 * d + 2) / (4 * (d + 1)) + (dL * (dL + 1)) / (d * (d + 1)) =
        (d * (3 * d + 2) + 4 * dL * (dL + 1)) / (4 * (d * (d + 1))) := by
      field_simp [hd_pos.ne', (show d + 1 ≠ 0 by positivity)]
    rw [le_sub_iff_add_le, hrewrite, div_le_one (by positivity)]
    nlinarith
  exact hineq.trans hbound

/-- Non-vacuity witness for Corollary 2 (symplectic case, `n = 2`, `L = 0`): the identity Dirac
ensemble achieves diamond distance at least `7 / 10` from the 2-qubit symplectic 2-design. -/
theorem symplectic_shallow_design_witness :
    (7 / 10 : ℝ) ≤
      diamondNorm (momentChannel (Measure.dirac (1 : unitaryGroup (Fin 2 → Bool) ℂ)) 2 -
        momentChannel (haarMeasureOn (symplecticSubgroup 2 (by omega))) 2) := by
  have hsupp : ∀ U ∈ (Measure.dirac (1 : unitaryGroup (Fin 2 → Bool) ℂ)).support,
      IsDepthLCircuit 2 0 U := by
    intro U hU
    have h1 : U = 1 := by
      by_contra hne
      have hopen : IsOpen ({(1 : unitaryGroup (Fin 2 → Bool) ℂ)}ᶜ) := isOpen_compl_singleton
      have hnhds : ({(1 : unitaryGroup (Fin 2 → Bool) ℂ)}ᶜ) ∈ nhds U := hopen.mem_nhds hne
      have hzero : Measure.dirac (1 : unitaryGroup (Fin 2 → Bool) ℂ) ({1}ᶜ) = 0 := by
        rw [Measure.dirac_apply' _ hopen.measurableSet]
        simp
      exact (Measure.notMem_support_iff_exists.mpr ⟨_, hnhds, hzero⟩) hU
    rw [h1]
    exact isDepthLCircuit_one 2 0
  have h := symplectic_shallow_design_lower_bound (n := 2) (L := 0) (by decide) (by decide)
    (Measure.dirac 1) hsupp
  norm_num at h
  exact h

end Papers.arxiv_2608_13528
