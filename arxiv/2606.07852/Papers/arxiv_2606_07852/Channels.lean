module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avijit Mandal, Noah Shutty, Henry D.
   Pfister, Stephen P. Jordan, "Affine Filtering Measurements and Their Applications to Quantum
   Decoding", arXiv:2606.07852 (v2), https://arxiv.org/abs/2606.07852. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_07852.Defs
public import Papers.arxiv_2606_07852.QuditOperators
public import Papers.arxiv_2606_07852.Subspaces

/-!
# Quantum Channels, Pretty Good Measurement, USD SDP, and Codeword Filtering

This module formalizes the Section 2.2 channel and measurement results of arXiv:2606.07852v2:

1. Pretty good measurement (PGM / square-root measurement) operators `CQChannel.averageState`,
   `CQChannel.invSqrtAverageState`, and `CQChannel.pgmOperator`, plus symmetric Holevo information
   `CQChannel.symmetricHolevoInfo`.
2. Feasibility and lower-bound properties of the optimal USD SDP `optimalUSDInconclusiveProb`.
3. Codeword filtering POVM equivalence `CodewordFilteringPOVM.isFeasibleForSeed_iff_isFeasible`
   and the exact embedding `CodewordFilteringPOVM.toAffineFilteringPOVM` into `V = ⊥` singleton
   affine filtering measurements (when `0 < finrank (ZMod q) C`).

## Main declarations

- `Papers.arxiv_2606_07852.CQChannel.averageState`
- `Papers.arxiv_2606_07852.CQChannel.invSqrtAverageState`
- `Papers.arxiv_2606_07852.CQChannel.pgmOperator`
- `Papers.arxiv_2606_07852.CQChannel.symmetricHolevoInfo`
- `Papers.arxiv_2606_07852.optimalUSDInconclusiveProb_le`
- `Papers.arxiv_2606_07852.CodewordFilteringPOVM.isFeasibleForSeed_iff_isFeasible`
- `Papers.arxiv_2606_07852.CodewordFilteringPOVM.toAffineFilteringPOVM`

## Source correspondence

`quantum_main.tex`, Section 2.2:
- Definitions 2.1–2.3: `CQChannel`, `PureStateChannel`, `CQChannel.averageState`,
  `CQChannel.invSqrtAverageState`, `CQChannel.pgmOperator`.
- Definitions 2.4–2.5: `USDPOVM`, `optimalUSDInconclusiveProb`,
  `CodewordFilteringPOVM`, `CodewordFilteringPOVM.toAffineFilteringPOVM`.
- Definition 2.6: `CQChannel.symmetricHolevoInfo`.
-/

public section

namespace Papers.arxiv_2606_07852

noncomputable section

open Matrix
open scoped ComplexOrder Matrix

/-! ### Pretty good measurement and symmetric Holevo information -/

namespace CQChannel

variable {𝒳 n : Type*} [Fintype 𝒳] [Fintype n] [DecidableEq n]

/-- Uniform ensemble average state `ρ̄ = |𝒳|⁻¹ ∑_{x ∈ 𝒳} ρ_x` of a CQ channel `W`. -/
def averageState (W : CQChannel 𝒳 n) : Matrix n n ℂ :=
  ((Fintype.card 𝒳 : ℂ))⁻¹ • ∑ x : 𝒳, W.state x

theorem averageState_def (W : CQChannel 𝒳 n) :
    W.averageState = ((Fintype.card 𝒳 : ℂ))⁻¹ • ∑ x : 𝒳, W.state x := by rfl

theorem posSemidef_averageState (W : CQChannel 𝒳 n) : W.averageState.PosSemidef := by
  have hsum : (∑ x : 𝒳, W.state x).PosSemidef :=
    Finset.sum_induction (fun x : 𝒳 ↦ W.state x) Matrix.PosSemidef
      (fun _ _ hA hB ↦ hA.add hB) PosSemidef.zero (fun x _ ↦ (W.isDensityMatrix x).posSemidef)
  have hsmul : W.averageState = ((Fintype.card 𝒳 : ℝ)⁻¹ : ℝ) • ∑ x : 𝒳, W.state x := by
    rw [averageState_def, RCLike.real_smul_eq_coe_smul (K := ℂ)]; push_cast; rfl
  rw [hsmul]
  exact hsum.smul (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem isHermitian_averageState (W : CQChannel 𝒳 n) : W.averageState.IsHermitian :=
  W.posSemidef_averageState.isHermitian

theorem isDensityMatrix_averageState [Nonempty 𝒳] (W : CQChannel 𝒳 n) :
    W.averageState.IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨W.posSemidef_averageState, ?_⟩
  have hcard : (Fintype.card 𝒳 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [averageState_def, trace_smul, trace_sum]
  simp_rw [(W.isDensityMatrix _).trace]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul,
    inv_mul_cancel₀ hcard]

/-- Moore–Penrose inverse square root `ρ̄^{-1/2}` of `W.averageState` on its positive support. -/
def invSqrtAverageState (W : CQChannel 𝒳 n) : Matrix n n ℂ :=
  cfc (fun μ : ℝ ↦ if 0 < μ then μ ^ (-(1 / 2 : ℝ)) else 0) W.averageState

theorem invSqrtAverageState_def (W : CQChannel 𝒳 n) :
    W.invSqrtAverageState =
      cfc (fun μ : ℝ ↦ if 0 < μ then μ ^ (-(1 / 2 : ℝ)) else 0) W.averageState := by rfl

theorem posSemidef_invSqrtAverageState (W : CQChannel 𝒳 n) :
    W.invSqrtAverageState.PosSemidef := by
  rw [invSqrtAverageState_def, W.isHermitian_averageState.cfc_eq, IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, star_eq_conjTranspose]
  refine (PosSemidef.diagonal fun i ↦ ?_).mul_mul_conjTranspose_same _
  simp only [Function.comp_apply]
  split_ifs with h
  · exact RCLike.ofReal_nonneg.mpr (Real.rpow_nonneg h.le _)
  · simp

theorem isHermitian_invSqrtAverageState (W : CQChannel 𝒳 n) :
    W.invSqrtAverageState.IsHermitian :=
  W.posSemidef_invSqrtAverageState.isHermitian

/-- Pretty good measurement (PGM) operator `M_x = |𝒳|⁻¹ ρ̄^{-1/2} ρ_x ρ̄^{-1/2}`. -/
def pgmOperator (W : CQChannel 𝒳 n) (x : 𝒳) : Matrix n n ℂ :=
  ((Fintype.card 𝒳 : ℂ))⁻¹ • (W.invSqrtAverageState * W.state x * W.invSqrtAverageState)

theorem pgmOperator_def (W : CQChannel 𝒳 n) (x : 𝒳) :
    W.pgmOperator x =
      ((Fintype.card 𝒳 : ℂ))⁻¹ • (W.invSqrtAverageState * W.state x * W.invSqrtAverageState) := by
  rfl

theorem posSemidef_pgmOperator (W : CQChannel 𝒳 n) (x : 𝒳) :
    (W.pgmOperator x).PosSemidef := by
  have hprod : (W.invSqrtAverageState * W.state x * W.invSqrtAverageState).PosSemidef := by
    simpa only [W.isHermitian_invSqrtAverageState.eq] using
      (W.isDensityMatrix x).posSemidef.mul_mul_conjTranspose_same W.invSqrtAverageState
  have hsmul : W.pgmOperator x =
      ((Fintype.card 𝒳 : ℝ)⁻¹ : ℝ) •
        (W.invSqrtAverageState * W.state x * W.invSqrtAverageState) := by
    rw [pgmOperator_def, RCLike.real_smul_eq_coe_smul (K := ℂ)]; push_cast; rfl
  rw [hsmul]
  exact hprod.smul (inv_nonneg.mpr (Nat.cast_nonneg _))

/-- Symmetric Holevo information `I(W) = S(ρ̄) - |𝒳|⁻¹ ∑_x S(ρ_x)` of a CQ channel `W`. -/
def symmetricHolevoInfo (W : CQChannel 𝒳 n) : ℝ :=
  W.averageState.vonNeumannEntropy -
    (Fintype.card 𝒳 : ℝ)⁻¹ * ∑ x : 𝒳, (W.state x).vonNeumannEntropy

theorem symmetricHolevoInfo_def (W : CQChannel 𝒳 n) :
    W.symmetricHolevoInfo =
      W.averageState.vonNeumannEntropy -
        (Fintype.card 𝒳 : ℝ)⁻¹ * ∑ x : 𝒳, (W.state x).vonNeumannEntropy := by rfl

end CQChannel

/-! ### Optimal USD SDP properties -/

section OptimalUSD

variable {𝒳 n : Type*} [Fintype 𝒳] [Fintype n] [DecidableEq n]

theorem isFeasible_trivialUSDPOVM (W : PureStateChannel 𝒳 n) :
    (trivialUSDPOVM : USDPOVM 𝒳 n).IsFeasible W where
  unambiguous _ _ _ := by simp
  complete := by simp
  posSemidef _ := by rw [«trivialUSDPOVM_Π»]; exact PosSemidef.zero
  posSemidef_erasure := by rw [«trivialUSDPOVM_Π_e»]; exact PosSemidef.one

theorem usdInconclusiveProb_nonneg_of_posSemidef (W : PureStateChannel 𝒳 n) (M : USDPOVM 𝒳 n)
    (herasure : M.«Π_e».PosSemidef) : 0 ≤ usdInconclusiveProb W M := by
  rw [usdInconclusiveProb_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun x _ ↦ ?_)
  rw [trace_mul_pureStateProjector]
  exact (RCLike.nonneg_iff.mp (herasure.dotProduct_mulVec_nonneg (W.vec x))).1

theorem usdInconclusiveProb_nonneg (W : PureStateChannel 𝒳 n) {M : USDPOVM 𝒳 n}
    (hM : M.IsFeasible W) : 0 ≤ usdInconclusiveProb W M :=
  usdInconclusiveProb_nonneg_of_posSemidef W M hM.posSemidef_erasure

theorem nonempty_setOf_isFeasible_usdPOVM (W : PureStateChannel 𝒳 n) :
    {M : USDPOVM 𝒳 n | M.IsFeasible W}.Nonempty :=
  ⟨trivialUSDPOVM, isFeasible_trivialUSDPOVM W⟩

theorem bddBelow_image_usdInconclusiveProb (W : PureStateChannel 𝒳 n) :
    BddBelow (usdInconclusiveProb W '' {M : USDPOVM 𝒳 n | M.IsFeasible W}) :=
  ⟨0, by rintro _ ⟨M, hM, rfl⟩; exact usdInconclusiveProb_nonneg W hM⟩

theorem optimalUSDInconclusiveProb_le (W : PureStateChannel 𝒳 n) {M : USDPOVM 𝒳 n}
    (hM : M.IsFeasible W) :
    optimalUSDInconclusiveProb W ≤ usdInconclusiveProb W M := by
  rw [optimalUSDInconclusiveProb_def]
  exact csInf_le (bddBelow_image_usdInconclusiveProb W) ⟨M, hM, rfl⟩

theorem optimalUSDInconclusiveProb_nonneg (W : PureStateChannel 𝒳 n) :
    0 ≤ optimalUSDInconclusiveProb W := by
  rw [optimalUSDInconclusiveProb_def]
  refine Real.sInf_nonneg ?_
  rintro _ ⟨M, hM, rfl⟩
  exact usdInconclusiveProb_nonneg W hM

end OptimalUSD

/-! ### Codeword filtering bridge to USD and singleton affine filtering -/

namespace CodewordFilteringPOVM

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I] [DecidableEq I]
variable {C : TauCeti.LinearCode (ZMod q) I}

theorem isFeasibleForSeed_iff_isFeasible [Fintype C] (M : CodewordFilteringPOVM C)
    (ψ : (I → ZMod q) → ℂ) (hψ : ∑ x : I → ZMod q, ‖ψ x‖ ^ 2 = 1) :
    M.IsFeasibleForSeed ψ ↔ M.IsFeasible (codewordPureStateChannel C ψ hψ) := by
  rw [isFeasibleForSeed_iff, USDPOVM.isFeasible_iff]
  simp only [codewordPureStateChannel_vec]

/-- Embed a codeword filtering POVM into an affine filtering POVM supported on the zero subspace
`V = ⊥` (singleton affine subspaces `{c}`). -/
def toAffineFilteringPOVM (M : CodewordFilteringPOVM C) : AffineFilteringPOVM I C where
  «Π» V s := by
    classical
    exact if V = ⊥ then M.«Π» (Quotient.out s) else 0
  «Π_e» := M.«Π_e»

@[simp, grind =]
theorem «toAffineFilteringPOVM_Π_bot_mk» (M : CodewordFilteringPOVM C) (w : C) :
    M.toAffineFilteringPOVM.«Π» ⊥ (Submodule.Quotient.mk w) = M.«Π» w := by
  classical
  simp only [toAffineFilteringPOVM, ↓reduceIte]
  have hout : (Quotient.out (Submodule.Quotient.mk w : C ⧸ (⊥ : Submodule (ZMod q) C))) = w := by
    rw [← sub_eq_zero, ← Submodule.mem_bot (R := ZMod q), ← Submodule.Quotient.eq]
    exact Quotient.out_eq (Submodule.Quotient.mk w)
  rw [hout]

@[simp, grind =]
theorem «toAffineFilteringPOVM_Π_of_ne_bot» (M : CodewordFilteringPOVM C)
    {V : Submodule (ZMod q) C} (hV : V ≠ ⊥) (s : C ⧸ V) :
    M.toAffineFilteringPOVM.«Π» V s = 0 := by
  classical
  simp [toAffineFilteringPOVM, hV]

@[simp, grind =]
theorem «toAffineFilteringPOVM_Π_e» (M : CodewordFilteringPOVM C) :
    M.toAffineFilteringPOVM.«Π_e» = M.«Π_e» := by rfl

/-- When `0 < finrank (ZMod q) C` (so `⊥ < ⊤`), any feasible codeword filtering POVM embeds into
a feasible affine filtering POVM supported on `V = ⊥`. -/
theorem isFeasible_toAffineFilteringPOVM [Fintype C] {M : CodewordFilteringPOVM C}
    {ψ : (I → ZMod q) → ℂ} (hM : M.IsFeasibleForSeed ψ)
    (hdim : 0 < Module.finrank (ZMod q) C) :
    M.toAffineFilteringPOVM.IsFeasible ψ where
  unambiguous V _ s _ c hc := by
    by_cases hV : V = ⊥
    · subst hV
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective (⊥ : Submodule (ZMod q) C) s
      rw [«toAffineFilteringPOVM_Π_bot_mk»]
      have hne : w ≠ c := by
        intro hwc; subst hwc; exact hc (by simp [affineCoset_bot_mk])
      exact hM.unambiguous w c hne
    · simp [hV]
  complete := by
    have hbot : (⊥ : Submodule (ZMod q) C) ∈ properCodeSubspaces C :=
      bot_mem_properCodeSubspaces_iff.mpr hdim
    rw [← Finset.add_sum_erase _ _ hbot]
    have hzero : ∑ V ∈ (properCodeSubspaces C).erase ⊥,
        ∑ s ∈ syndromeCosets V, M.toAffineFilteringPOVM.«Π» V s = 0 := by
      refine Finset.sum_eq_zero fun V hV ↦ Finset.sum_eq_zero fun s _ ↦ ?_
      exact «toAffineFilteringPOVM_Π_of_ne_bot» M (Finset.ne_of_mem_erase hV) s
    rw [hzero, add_zero, sum_syndromeCosets_eq_univ]
    have hsum : (∑ s : C ⧸ (⊥ : Submodule (ZMod q) C), M.toAffineFilteringPOVM.«Π» ⊥ s) =
        ∑ w : C, M.«Π» w := by
      refine (Fintype.sum_bijective
        (fun w : C ↦ (Submodule.Quotient.mk w : C ⧸ (⊥ : Submodule (ZMod q) C)))
        ⟨fun w₁ w₂ h ↦ by
          rwa [Submodule.Quotient.eq, Submodule.mem_bot, sub_eq_zero] at h,
          Submodule.Quotient.mk_surjective _⟩ _ _ fun w ↦ by
            simp [«toAffineFilteringPOVM_Π_bot_mk»]).symm
    rw [hsum]
    exact hM.complete
  posSemidef V _ s _ := by
    by_cases hV : V = ⊥
    · subst hV
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective (⊥ : Submodule (ZMod q) C) s
      rw [«toAffineFilteringPOVM_Π_bot_mk»]
      exact hM.posSemidef w
    · rw [«toAffineFilteringPOVM_Π_of_ne_bot» M hV s]
      exact PosSemidef.zero
  posSemidef_erasure := hM.posSemidef_erasure

/-- SDP objective of `M.toAffineFilteringPOVM` under `canonicalReward C` when `0 < finrank C`. -/
theorem affineFilteringSDPObj_toAffineFilteringPOVM [Fintype C] (M : CodewordFilteringPOVM C)
    (ψ : (I → ZMod q) → ℂ) (hψ : ∑ x : I → ZMod q, ‖ψ x‖ ^ 2 = 1)
    (hM : M.IsFeasibleForSeed ψ) (hdim : 0 < Module.finrank (ZMod q) C) :
    affineFilteringSDPObj C ψ (canonicalReward C) M.toAffineFilteringPOVM =
      (1 - usdInconclusiveProb (codewordPureStateChannel C ψ hψ) M) *
        (Module.finrank (ZMod q) C : ℝ) := by
  have hbot : (⊥ : Submodule (ZMod q) C) ∈ properCodeSubspaces C :=
    bot_mem_properCodeSubspaces_iff.mpr hdim
  rw [affineFilteringSDPObj_def]
  have hinner : ∀ c : C,
      (∑ V ∈ properCodeSubspaces C, ∑ s ∈ syndromeCosets V,
        RCLike.re (M.toAffineFilteringPOVM.«Π» V s *
          pureStateProjector (codewordState ψ c.1)).trace * canonicalReward C V) =
      (∑ w : C, RCLike.re (M.«Π» w * pureStateProjector (codewordState ψ c.1)).trace) *
        (Module.finrank (ZMod q) C : ℝ) := by
    intro c
    rw [← Finset.add_sum_erase _ _ hbot]
    have hzero : (∑ V ∈ (properCodeSubspaces C).erase ⊥, ∑ s ∈ syndromeCosets V,
        RCLike.re (M.toAffineFilteringPOVM.«Π» V s *
          pureStateProjector (codewordState ψ c.1)).trace * canonicalReward C V) = 0 := by
      refine Finset.sum_eq_zero fun V hV ↦ Finset.sum_eq_zero fun s _ ↦ ?_
      simp [«toAffineFilteringPOVM_Π_of_ne_bot» M (Finset.ne_of_mem_erase hV) s]
    rw [hzero, add_zero, sum_syndromeCosets_eq_univ]
    have hsum :
        (∑ s : C ⧸ (⊥ : Submodule (ZMod q) C),
          RCLike.re (M.toAffineFilteringPOVM.«Π» ⊥ s *
            pureStateProjector (codewordState ψ c.1)).trace * canonicalReward C ⊥) =
          ∑ w : C,
            RCLike.re (M.«Π» w * pureStateProjector (codewordState ψ c.1)).trace *
              (Module.finrank (ZMod q) C : ℝ) := by
      refine (Fintype.sum_bijective
        (fun w : C ↦ (Submodule.Quotient.mk w : C ⧸ (⊥ : Submodule (ZMod q) C)))
        ⟨fun w₁ w₂ h ↦ by
          rwa [Submodule.Quotient.eq, Submodule.mem_bot, sub_eq_zero] at h,
          Submodule.Quotient.mk_surjective _⟩ _ _ fun w ↦ by
            simp [canonicalReward_def]).symm
    rw [hsum, ← Finset.sum_mul]
  simp_rw [hinner]
  have hcomp : ∀ c : C,
      (∑ w : C, RCLike.re (M.«Π» w * pureStateProjector (codewordState ψ c.1)).trace) =
        1 - RCLike.re (M.«Π_e» * pureStateProjector (codewordState ψ c.1)).trace := by
    intro c
    have htr : ((∑ w : C, M.«Π» w + M.«Π_e») * pureStateProjector (codewordState ψ c.1)).trace =
        1 := by
      rw [hM.complete, Matrix.one_mul, trace_pureStateProjector,
        inner_codewordState_self_eq_one hψ c.1]
    have hre := congrArg RCLike.re htr
    simp only [Finset.sum_mul, Matrix.add_mul, trace_sum, trace_add, map_sum, map_add,
      RCLike.one_re] at hre
    linarith
  simp_rw [hcomp]
  rw [← Finset.sum_mul, sum_codewords_eq_univ, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcard : ((codewords C).card : ℝ) = (Fintype.card C : ℝ) := by
    have h1 : (∑ _c ∈ codewords C, (1 : ℝ)) = ∑ _c : C, (1 : ℝ) :=
      sum_codewords_eq_univ C (fun _ ↦ (1 : ℝ))
    simpa using h1
  have hcard_ne : (Fintype.card C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hcard, usdInconclusiveProb_def]
  simp only [codewordPureStateChannel_vec]
  field_simp [hcard_ne]

end CodewordFilteringPOVM

end

end Papers.arxiv_2606_07852
