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
public import TauCeti.InformationTheory.Coding.Basic

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Coset Symmetry and Subspace Restriction for Affine Filtering POVMs

This module formalizes Sections 3.1 and 3.2 of arXiv:2606.07852v2 under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. Translation `AffineFilteringPOVM.translate`, coset symmetrization
   `AffineFilteringPOVM.cosetSymmetrize`, and the coset symmetry predicate `IsCosetSymmetric`
   (`lem :coset symmetry`).
2. `X`-shift invariance of coset-symmetric subspace operators `subspaceOp` and codeword-state
   independence of the SDP objective (`lem: povm X symmetry relations`, `\eqref{SDP state
   independence}`).
3. Null-vector vanishing for PSD matrices via `CFC.sqrt`, commutation of codeword `X`-shifts with
   the orthogonal projector `projMatrix (codewordSpan C ψ)`, and optimality-preserving restriction
   `AffineFilteringPOVM.restrictToCodewordSpan` to `codewordSpan C ψ` and
   `(notCosetCodewordSpan C ψ V s)ᗮ ⊓ codewordSpan C ψ` (`lem: POVM space`, `corol:povm space`).

## Main declarations

- `Papers.arxiv_2606_07852.IsCosetSymmetric`
- `Papers.arxiv_2606_07852.AffineFilteringPOVM.translate`
- `Papers.arxiv_2606_07852.AffineFilteringPOVM.cosetSymmetrize`
- `Papers.arxiv_2606_07852.exists_isCosetSymmetric_eq_sdpObj`
- `Papers.arxiv_2606_07852.IsCosetSymmetric.conj_multiQuditX_subspaceOp`
- `Papers.arxiv_2606_07852.IsCosetSymmetric.affineFilteringSDPObj_eq_sum_subspaceOp_zero`
- `Papers.arxiv_2606_07852.mulVec_eq_zero_of_posSemidef_of_trace_mul_pureStateProjector_eq_zero`
- `Papers.arxiv_2606_07852.commute_multiQuditX_projMatrix_codewordSpan`
- `Papers.arxiv_2606_07852.AffineFilteringPOVM.restrictToCodewordSpan`
- `Papers.arxiv_2606_07852.exists_actsOnSubspace_codewordSpan_eq_sdpObj`
- `Papers.arxiv_2606_07852.actsOnSubspace_notCosetOrthogonal_inter_codewordSpan`
- `Papers.arxiv_2606_07852.exists_isCosetSymmetric_actsOnSubspace_notCoset_eq_sdpObj`

## Source correspondence

`affine_povm_lp.tex` (lines 208–521):
- Section 3.1 (`\label{lem :coset symmetry}`,
  `\eqref{SDP state independence}`): `IsCosetSymmetric`, `AffineFilteringPOVM.translate`,
  `AffineFilteringPOVM.cosetSymmetrize`, `exists_isCosetSymmetric_eq_sdpObj`,
  `IsCosetSymmetric.conj_multiQuditX_mem_subspace`,
  `IsCosetSymmetric.conj_multiQuditX_syndrome`, `IsCosetSymmetric.conj_multiQuditX_subspaceOp`,
  `IsCosetSymmetric.trace_subspaceOp_pureStateProjector_codeword`,
  `IsCosetSymmetric.affineFilteringSDPObj_eq_sum_subspaceOp_zero`.
- Section 3.2:
  `mulVec_eq_zero_of_posSemidef_of_trace_mul_pureStateProjector_eq_zero`,
  `commute_multiQuditX_projMatrix_codewordSpan`, `AffineFilteringPOVM.restrictToCodewordSpan`,
  `exists_actsOnSubspace_codewordSpan_eq_sdpObj`,
  `actsOnSubspace_notCosetOrthogonal_inter_codewordSpan`,
  `exists_isCosetSymmetric_actsOnSubspace_notCoset_eq_sdpObj`.
-/

public section

namespace Papers.arxiv_2606_07852

noncomputable section

open Matrix
open scoped ComplexOrder Matrix InnerProductSpace

/-! ### Section 3.1: Coset Symmetry and SDP State Independence -/

section FiniteHelpers

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Finite I] {C : TauCeti.LinearCode (ZMod q) I}

private theorem codewords_card_real_ne_zero : ((codewords C).card : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨0, mem_codewords 0⟩).ne'

private theorem codewords_card_complex_ne_zero : ((codewords C).card : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨0, mem_codewords 0⟩).ne'

private theorem sum_syndromeCosets_sub_right {β : Type*} [AddCommMonoid β]
    (V : Submodule (ZMod q) C) (s₀ : C ⧸ V) (f : (C ⧸ V) → β) :
    ∑ s ∈ syndromeCosets V, f (s - s₀) = ∑ s ∈ syndromeCosets V, f s :=
  Finset.sum_bij (fun s _ ↦ s - s₀) (fun _ _ ↦ mem_syndromeCosets _)
    (fun _ _ _ _ h ↦ sub_left_inj.mp h)
    (fun s _ ↦ ⟨s + s₀, mem_syndromeCosets _, add_sub_cancel_right s s₀⟩) (fun _ _ ↦ rfl)

private theorem sum_syndromeCosets_add_right {β : Type*} [AddCommMonoid β]
    (V : Submodule (ZMod q) C) (s₀ : C ⧸ V) (f : (C ⧸ V) → β) :
    ∑ s ∈ syndromeCosets V, f (s + s₀) = ∑ s ∈ syndromeCosets V, f s :=
  Finset.sum_bij (fun s _ ↦ s + s₀) (fun _ _ ↦ mem_syndromeCosets _)
    (fun _ _ _ _ h ↦ add_right_cancel h)
    (fun s _ ↦ ⟨s - s₀, mem_syndromeCosets _, sub_add_cancel s s₀⟩) (fun _ _ ↦ rfl)

private theorem sum_codewords_sub_right {β : Type*} [AddCommMonoid β] (w : C) (f : C → β) :
    ∑ c ∈ codewords C, f (c - w) = ∑ c ∈ codewords C, f c :=
  Finset.sum_bij (fun c _ ↦ c - w) (fun _ _ ↦ mem_codewords _)
    (fun _ _ _ _ h ↦ sub_left_inj.mp h)
    (fun c _ ↦ ⟨c + w, mem_codewords _, add_sub_cancel_right c w⟩) (fun _ _ ↦ rfl)

private theorem sum_codewords_add_right {β : Type*} [AddCommMonoid β] (w : C) (f : C → β) :
    ∑ c ∈ codewords C, f (c + w) = ∑ c ∈ codewords C, f c :=
  Finset.sum_bij (fun c _ ↦ c + w) (fun _ _ ↦ mem_codewords _)
    (fun _ _ _ _ h ↦ add_right_cancel h)
    (fun c _ ↦ ⟨c - w, mem_codewords _, sub_add_cancel c w⟩) (fun _ _ ↦ rfl)

private theorem inv_card_smul_eq_real (C : TauCeti.LinearCode (ZMod q) I)
    (A : Matrix (I → ZMod q) (I → ZMod q) ℂ) :
    (((codewords C).card : ℂ)⁻¹) • A = (((codewords C).card : ℝ)⁻¹ : ℝ) • A := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]; push_cast; rfl

end FiniteHelpers

section CosetSymmetry

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I] [DecidableEq I]
variable {C : TauCeti.LinearCode (ZMod q) I}

private theorem trace_conj_multiQuditX_mul_conj
    (w : I → ZMod q) (A B : Matrix (I → ZMod q) (I → ZMod q) ℂ) :
    ((multiQuditX w * A * multiQuditX (-w)) *
        (multiQuditX w * B * multiQuditX (-w))).trace = (A * B).trace := by
  have hmid : (multiQuditX w * A * multiQuditX (-w)) * (multiQuditX w * B * multiQuditX (-w)) =
      multiQuditX w * (A * B) * multiQuditX (-w) := by
    calc (multiQuditX w * A * multiQuditX (-w)) * (multiQuditX w * B * multiQuditX (-w))
        = multiQuditX w * A * (multiQuditX (-w) * multiQuditX w) * B * multiQuditX (-w) := by
            simp only [Matrix.mul_assoc]
      _ = multiQuditX w * (A * B) * multiQuditX (-w) := by
            rw [multiQuditX_mul, neg_add_cancel, multiQuditX_zero, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  rw [hmid, Matrix.mul_assoc, trace_mul_comm (multiQuditX w), Matrix.mul_assoc (A * B),
    multiQuditX_mul, neg_add_cancel, multiQuditX_zero, Matrix.mul_one]

private theorem trace_conj_multiQuditX_mul_pureStateProjector
    (w : I → ZMod q) (A : Matrix (I → ZMod q) (I → ZMod q) ℂ)
    (ψ : (I → ZMod q) → ℂ) (c : I → ZMod q) :
    (multiQuditX w * A * multiQuditX (-w) * pureStateProjector (codewordState ψ c)).trace =
      (A * pureStateProjector (codewordState ψ (c - w))).trace := by
  calc (multiQuditX w * A * multiQuditX (-w) * pureStateProjector (codewordState ψ c)).trace
      = (multiQuditX w * (A * (multiQuditX (-w) *
          pureStateProjector (codewordState ψ c)))).trace := by simp only [Matrix.mul_assoc]
    _ = (A * (multiQuditX (-w) * pureStateProjector (codewordState ψ c)) *
          multiQuditX w).trace := trace_mul_comm (multiQuditX w) _
    _ = (A * (multiQuditX (-w) * pureStateProjector (codewordState ψ c) *
          multiQuditX (-(-w)))).trace := by simp only [neg_neg, Matrix.mul_assoc]
    _ = (A * pureStateProjector (codewordState ψ (c - w))).trace := by
          rw [conj_multiQuditX_pureStateProjector_codewordState, sub_eq_add_neg]

/-- Coset symmetry predicate for an affine filtering POVM `M`: for every proper subspace `V`,
syndrome cosets `s₁, s₂`, and codewords `w₁ ∈ V_{s₁}`, `w₂ ∈ V_{s₂}`,
`Π_{V, s₂} = X^{w₂ - w₁} Π_{V, s₁} X^{-(w₂ - w₁)}` (`lem :coset symmetry`). -/
def IsCosetSymmetric (M : AffineFilteringPOVM I C) : Prop :=
  ∀ V ∈ properCodeSubspaces C, ∀ s₁ ∈ syndromeCosets V, ∀ s₂ ∈ syndromeCosets V,
    ∀ w₁ ∈ affineCoset V s₁, ∀ w₂ ∈ affineCoset V s₂,
      M.«Π» V s₂ = multiQuditX (w₂.1 - w₁.1) * M.«Π» V s₁ * multiQuditX (-(w₂.1 - w₁.1))

theorem isCosetSymmetric_def (M : AffineFilteringPOVM I C) :
    IsCosetSymmetric M =
      (∀ V ∈ properCodeSubspaces C, ∀ s₁ ∈ syndromeCosets V, ∀ s₂ ∈ syndromeCosets V,
        ∀ w₁ ∈ affineCoset V s₁, ∀ w₂ ∈ affineCoset V s₂, M.«Π» V s₂ =
          multiQuditX (w₂.1 - w₁.1) * M.«Π» V s₁ * multiQuditX (-(w₂.1 - w₁.1))) := by rfl

theorem isCosetSymmetric_iff (M : AffineFilteringPOVM I C) :
    IsCosetSymmetric M ↔
      ∀ V ∈ properCodeSubspaces C, ∀ s₁ ∈ syndromeCosets V, ∀ s₂ ∈ syndromeCosets V,
        ∀ w₁ ∈ affineCoset V s₁, ∀ w₂ ∈ affineCoset V s₂, M.«Π» V s₂ =
          multiQuditX (w₂.1 - w₁.1) * M.«Π» V s₁ * multiQuditX (-(w₂.1 - w₁.1)) := Iff.rfl

namespace AffineFilteringPOVM

/-- Translate an affine filtering POVM `M` by a codeword `w : C`:
`Π_{V, s}^{(w)} = X^w Π_{V, s - [w]} X^{-w}` and `Π_e^{(w)} = I - ∑_{V, s} Π_{V, s}^{(w)}`. -/
def translate (M : AffineFilteringPOVM I C) (w : C) : AffineFilteringPOVM I C where
  «Π» V s := multiQuditX w.1 * M.«Π» V (s - Submodule.Quotient.mk w) * multiQuditX (-w.1)
  «Π_e» := 1 - ∑ V ∈ properCodeSubspaces C, ∑ s ∈ syndromeCosets V,
    multiQuditX w.1 * M.«Π» V (s - Submodule.Quotient.mk w) * multiQuditX (-w.1)

theorem translate_def (M : AffineFilteringPOVM I C) (w : C) :
    M.translate w =
      ⟨fun V s ↦ multiQuditX w.1 * M.«Π» V (s - Submodule.Quotient.mk w) * multiQuditX (-w.1),
        1 - ∑ V ∈ properCodeSubspaces C, ∑ s ∈ syndromeCosets V,
          multiQuditX w.1 * M.«Π» V (s - Submodule.Quotient.mk w) * multiQuditX (-w.1)⟩ := by rfl

@[simp, grind =]
theorem «translate_Π» (M : AffineFilteringPOVM I C) (w : C)
    (V : Submodule (ZMod q) C) (s : C ⧸ V) :
    (M.translate w).«Π» V s =
      multiQuditX w.1 * M.«Π» V (s - Submodule.Quotient.mk w) * multiQuditX (-w.1) := by rfl

theorem «translate_Π_e» (M : AffineFilteringPOVM I C) (w : C) :
    (M.translate w).«Π_e» =
      1 - ∑ V ∈ properCodeSubspaces C, ∑ s ∈ syndromeCosets V, (M.translate w).«Π» V s := by rfl

private theorem «sum_translate_Π» (M : AffineFilteringPOVM I C) (w : C) :
    (∑ V ∈ properCodeSubspaces C, ∑ s ∈ syndromeCosets V, (M.translate w).«Π» V s) =
      multiQuditX w.1 * (∑ V ∈ properCodeSubspaces C, ∑ s ∈ syndromeCosets V, M.«Π» V s) *
        multiQuditX (-w.1) := by
  have hV : ∀ V : Submodule (ZMod q) C,
      (∑ s ∈ syndromeCosets V, (M.translate w).«Π» V s) =
        multiQuditX w.1 * (∑ s ∈ syndromeCosets V, M.«Π» V s) * multiQuditX (-w.1) := fun V ↦ by
    simp_rw [«translate_Π», ← Matrix.sum_mul, ← Matrix.mul_sum,
      sum_syndromeCosets_sub_right V (Submodule.Quotient.mk w)]
  simp_rw [hV, ← Matrix.sum_mul, ← Matrix.mul_sum]

/-- Translation preserves feasibility (`lem :coset symmetry`). -/
theorem IsFeasible.translate {M : AffineFilteringPOVM I C} {ψ : (I → ZMod q) → ℂ}
    (hM : M.IsFeasible ψ) (w : C) : (M.translate w).IsFeasible ψ where
  unambiguous V hV s _ c hc := by
    rw [«translate_Π», trace_conj_multiQuditX_mul_pureStateProjector, ← Submodule.coe_sub]
    have hsub : c - w ∉ affineCoset V (s - Submodule.Quotient.mk w) := by
      rwa [sub_mem_affineCoset_iff]
    exact hM.unambiguous V hV (s - Submodule.Quotient.mk w) (mem_syndromeCosets _) (c - w) hsub
  complete := by rw [«translate_Π_e», add_sub_cancel]
  posSemidef V hV s _ := by
    rw [«translate_Π», ← multiQuditX_conjTranspose]
    exact (hM.posSemidef V hV (s - Submodule.Quotient.mk w)
      (mem_syndromeCosets _)).mul_mul_conjTranspose_same (multiQuditX w.1)
  posSemidef_erasure := by
    have hcomp :
        (∑ V ∈ properCodeSubspaces C, ∑ s ∈ syndromeCosets V, M.«Π» V s) = 1 - M.«Π_e» :=
      eq_sub_of_add_eq hM.complete
    have her : (M.translate w).«Π_e» = multiQuditX w.1 * M.«Π_e» * (multiQuditX w.1)ᴴ := by
      rw [«translate_Π_e», «sum_translate_Π», hcomp, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, multiQuditX_conjTranspose, multiQuditX_mul, add_neg_cancel,
        multiQuditX_zero, sub_sub_cancel]
    rw [her]
    exact hM.posSemidef_erasure.mul_mul_conjTranspose_same (multiQuditX w.1)

end AffineFilteringPOVM

/-- Translating an affine filtering POVM preserves the SDP objective `affineFilteringSDPObj`. -/
theorem affineFilteringSDPObj_translate (ψ : (I → ZMod q) → ℂ)
    (R : Submodule (ZMod q) C → ℝ) (M : AffineFilteringPOVM I C) (w : C) :
    affineFilteringSDPObj C ψ R (M.translate w) = affineFilteringSDPObj C ψ R M := by
  rw [affineFilteringSDPObj_def, affineFilteringSDPObj_def]
  congr 1
  have hinner : ∀ c : C,
      (∑ V ∈ properCodeSubspaces C, ∑ s ∈ syndromeCosets V,
        RCLike.re ((M.translate w).«Π» V s *
          pureStateProjector (codewordState ψ c.1)).trace * R V) =
      ∑ V ∈ properCodeSubspaces C, ∑ s ∈ syndromeCosets V,
        RCLike.re (M.«Π» V s *
          pureStateProjector (codewordState ψ (c - w).1)).trace * R V := fun c ↦ by
    refine Finset.sum_congr rfl fun V _ ↦ ?_
    simp_rw [AffineFilteringPOVM.«translate_Π», trace_conj_multiQuditX_mul_pureStateProjector,
      ← Submodule.coe_sub]
    exact sum_syndromeCosets_sub_right V (Submodule.Quotient.mk w) fun s : C ⧸ V ↦
      RCLike.re (M.«Π» V s * pureStateProjector (codewordState ψ (c - w).1)).trace * R V
  simp_rw [hinner]
  exact sum_codewords_sub_right w fun x : C ↦ ∑ V ∈ properCodeSubspaces C,
    ∑ s ∈ syndromeCosets V, RCLike.re (M.«Π» V s * pureStateProjector (codewordState ψ x.1)).trace *
      R V

namespace AffineFilteringPOVM

/-- Average the codeword translates `M.translate c` over `c ∈ codewords C` to obtain a
coset-symmetric POVM (`lem :coset symmetry`). -/
def cosetSymmetrize (M : AffineFilteringPOVM I C) : AffineFilteringPOVM I C where
  «Π» V s := (((codewords C).card : ℂ)⁻¹) • ∑ c ∈ codewords C, (M.translate c).«Π» V s
  «Π_e» := 1 - ∑ V ∈ properCodeSubspaces C, ∑ s ∈ syndromeCosets V,
    (((codewords C).card : ℂ)⁻¹) • ∑ c ∈ codewords C, (M.translate c).«Π» V s

theorem cosetSymmetrize_def (M : AffineFilteringPOVM I C) :
    M.cosetSymmetrize =
      ⟨fun V s ↦ (((codewords C).card : ℂ)⁻¹) • ∑ c ∈ codewords C, (M.translate c).«Π» V s,
        1 - ∑ V ∈ properCodeSubspaces C, ∑ s ∈ syndromeCosets V,
          (((codewords C).card : ℂ)⁻¹) • ∑ c ∈ codewords C, (M.translate c).«Π» V s⟩ := by rfl

theorem «cosetSymmetrize_Π» (M : AffineFilteringPOVM I C)
    (V : Submodule (ZMod q) C) (s : C ⧸ V) :
    M.cosetSymmetrize.«Π» V s =
      (((codewords C).card : ℂ)⁻¹) • ∑ c ∈ codewords C, (M.translate c).«Π» V s := by rfl

theorem «cosetSymmetrize_Π_e» (M : AffineFilteringPOVM I C) :
    M.cosetSymmetrize.«Π_e» =
      1 - ∑ V ∈ properCodeSubspaces C, ∑ s ∈ syndromeCosets V, M.cosetSymmetrize.«Π» V s := by
  rfl

/-- Coset symmetrization preserves feasibility (`lem :coset symmetry`). -/
theorem IsFeasible.cosetSymmetrize {M : AffineFilteringPOVM I C} {ψ : (I → ZMod q) → ℂ}
    (hM : M.IsFeasible ψ) : M.cosetSymmetrize.IsFeasible ψ where
  unambiguous V hV s hs c hc := by
    rw [«cosetSymmetrize_Π», Matrix.smul_mul, Finset.sum_mul, trace_smul, trace_sum,
      Finset.sum_eq_zero (fun w _ ↦ (hM.translate w).unambiguous V hV s hs c hc), smul_zero]
  complete := by rw [«cosetSymmetrize_Π_e», add_sub_cancel]
  posSemidef V hV s hs := by
    rw [«cosetSymmetrize_Π», inv_card_smul_eq_real]
    exact (Finset.sum_induction (fun c ↦ (M.translate c).«Π» V s) Matrix.PosSemidef
      (fun _ _ ha hb ↦ ha.add hb) PosSemidef.zero
      fun c _ ↦ (hM.translate c).posSemidef V hV s hs).smul (inv_nonneg.mpr (Nat.cast_nonneg _))
  posSemidef_erasure := by
    have hne : ((codewords C).card : ℂ) ≠ 0 := codewords_card_complex_ne_zero (C := C)
    have h1 : (1 : Matrix (I → ZMod q) (I → ZMod q) ℂ) = (((codewords C).card : ℂ)⁻¹) •
        ∑ _c ∈ codewords C, (1 : Matrix (I → ZMod q) (I → ZMod q) ℂ) := by
      rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hne, one_smul]
    have hsum_comm : (∑ V ∈ properCodeSubspaces C, ∑ s ∈ syndromeCosets V,
        M.cosetSymmetrize.«Π» V s) = (((codewords C).card : ℂ)⁻¹) • ∑ c ∈ codewords C,
          ∑ V ∈ properCodeSubspaces C, ∑ s ∈ syndromeCosets V, (M.translate c).«Π» V s := by
      simp_rw [«cosetSymmetrize_Π», ← Finset.smul_sum]
      congr 1; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    have her : M.cosetSymmetrize.«Π_e» =
        (((codewords C).card : ℂ)⁻¹) • ∑ c ∈ codewords C, (M.translate c).«Π_e» := by
      rw [«cosetSymmetrize_Π_e», hsum_comm]
      nth_rw 1 [h1]
      rw [← smul_sub, ← Finset.sum_sub_distrib]
      refine congrArg ((((codewords C).card : ℂ)⁻¹) • ·) (Finset.sum_congr rfl fun c _ ↦ ?_)
      rw [← (hM.translate c).complete, add_sub_cancel_left]
    rw [her, inv_card_smul_eq_real]
    exact (Finset.sum_induction (fun c ↦ (M.translate c).«Π_e») Matrix.PosSemidef
      (fun _ _ ha hb ↦ ha.add hb) PosSemidef.zero
      fun c _ ↦ (hM.translate c).posSemidef_erasure).smul (inv_nonneg.mpr (Nat.cast_nonneg _))

end AffineFilteringPOVM

/-- Coset symmetrization preserves the SDP objective `affineFilteringSDPObj`
(`lem :coset symmetry`). -/
theorem affineFilteringSDPObj_cosetSymmetrize (ψ : (I → ZMod q) → ℂ)
    (R : Submodule (ZMod q) C → ℝ) (M : AffineFilteringPOVM I C) :
    affineFilteringSDPObj C ψ R M.cosetSymmetrize = affineFilteringSDPObj C ψ R M := by
  have hre_inv : ∀ z : ℂ,
      RCLike.re ((((codewords C).card : ℂ)⁻¹) * z) = (((codewords C).card : ℝ)⁻¹) * RCLike.re z :=
    fun z ↦ by simp
  let f (w c : C) (V : Submodule (ZMod q) C) (s : C ⧸ V) : ℝ :=
    RCLike.re ((M.translate w).«Π» V s * pureStateProjector (codewordState ψ c.1)).trace * R V
  have hterm : ∀ (c : C) (V : Submodule (ZMod q) C) (s : C ⧸ V),
      RCLike.re (M.cosetSymmetrize.«Π» V s * pureStateProjector (codewordState ψ c.1)).trace *
        R V = (((codewords C).card : ℝ)⁻¹) * ∑ w ∈ codewords C, f w c V s := fun c V s ↦ by
    rw [AffineFilteringPOVM.«cosetSymmetrize_Π», Matrix.smul_mul, Finset.sum_mul, trace_smul,
      trace_sum, smul_eq_mul, hre_inv, map_sum, mul_assoc, Finset.sum_mul, Finset.mul_sum]
  rw [affineFilteringSDPObj_def]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [mul_left_comm]
  have h1 : ∀ c V, (∑ s ∈ syndromeCosets V, ∑ w ∈ codewords C, f w c V s) =
      ∑ w ∈ codewords C, ∑ s ∈ syndromeCosets V, f w c V s := fun _ _ ↦ Finset.sum_comm
  have h2 : ∀ c, (∑ V ∈ properCodeSubspaces C, ∑ w ∈ codewords C,
      ∑ s ∈ syndromeCosets V, f w c V s) =
      ∑ w ∈ codewords C, ∑ V ∈ properCodeSubspaces C, ∑ s ∈ syndromeCosets V, f w c V s :=
    fun _ ↦ Finset.sum_comm
  simp_rw [h1, h2]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hconst : ∀ w ∈ codewords C,
      (((codewords C).card : ℝ)⁻¹) * (∑ c ∈ codewords C, ∑ V ∈ properCodeSubspaces C,
        ∑ s ∈ syndromeCosets V, f w c V s) = affineFilteringSDPObj C ψ R M := fun w _ ↦ by
    rw [← affineFilteringSDPObj_def, affineFilteringSDPObj_translate]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (codewords_card_real_ne_zero (C := C)), one_mul]

/-- The coset-symmetrized POVM `M.cosetSymmetrize` satisfies `IsCosetSymmetric`
(`lem :coset symmetry`). -/
theorem isCosetSymmetric_cosetSymmetrize (M : AffineFilteringPOVM I C) :
    IsCosetSymmetric M.cosetSymmetrize := by
  intro V _ s₁ _ s₂ _ w₁ hw₁ w₂ hw₂
  have hs₁ : Submodule.Quotient.mk w₁ = s₁ := mem_affineCoset_iff.mp hw₁
  have hs₂ : Submodule.Quotient.mk w₂ = s₂ := mem_affineCoset_iff.mp hw₂
  have hconj : ∀ c : C,
      multiQuditX (w₂.1 - w₁.1) * (M.translate c).«Π» V s₁ * multiQuditX (-(w₂.1 - w₁.1)) =
        (M.translate (c + (w₂ - w₁))).«Π» V s₂ := fun c ↦ by
    simp only [AffineFilteringPOVM.«translate_Π»]
    have hL : multiQuditX (w₂.1 - w₁.1) * multiQuditX c.1 = multiQuditX (c + (w₂ - w₁)).1 := by
      rw [multiQuditX_mul, Submodule.coe_add, Submodule.coe_sub, add_comm c.1]
    have hR : multiQuditX (-c.1) * multiQuditX (-(w₂.1 - w₁.1)) =
        multiQuditX (-(c + (w₂ - w₁)).1) := by
      rw [multiQuditX_mul, Submodule.coe_add, Submodule.coe_sub, neg_add]
    have hS : s₁ - Submodule.Quotient.mk c = s₂ - Submodule.Quotient.mk (c + (w₂ - w₁)) := by
      rw [← hs₁, ← hs₂, Submodule.Quotient.mk_add, Submodule.Quotient.mk_sub]; abel
    simp only [Matrix.mul_assoc] at hL hR ⊢
    rw [← Matrix.mul_assoc (multiQuditX (w₂.1 - w₁.1)), hL, hR, hS]
  rw [AffineFilteringPOVM.«cosetSymmetrize_Π», AffineFilteringPOVM.«cosetSymmetrize_Π»,
    Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact (sum_codewords_add_right (w₂ - w₁) (fun d ↦ (M.translate d).«Π» V s₂)).symm.trans
    (Finset.sum_congr rfl fun c _ ↦ (hconj c).symm)

/-- Every feasible affine filtering POVM admits a feasible coset-symmetric POVM attaining the
same SDP objective (`lem :coset symmetry`). -/
theorem exists_isCosetSymmetric_eq_sdpObj {ψ : (I → ZMod q) → ℂ}
    (R : Submodule (ZMod q) C → ℝ) {M : AffineFilteringPOVM I C} (hM : M.IsFeasible ψ) :
    ∃ M' : AffineFilteringPOVM I C,
      M'.IsFeasible ψ ∧ IsCosetSymmetric M' ∧
        affineFilteringSDPObj C ψ R M' = affineFilteringSDPObj C ψ R M :=
  ⟨M.cosetSymmetrize, hM.cosetSymmetrize, isCosetSymmetric_cosetSymmetrize M,
    affineFilteringSDPObj_cosetSymmetrize ψ R M⟩

namespace IsCosetSymmetric

/-- A coset-symmetric POVM element `Π_{V, s}` commutes with `X^v` for every `v ∈ V`
(`lem: povm X symmetry relations`). -/
theorem conj_multiQuditX_mem_subspace {M : AffineFilteringPOVM I C} (hM : IsCosetSymmetric M)
    {V : Submodule (ZMod q) C} (hV : V ∈ properCodeSubspaces C) (s : C ⧸ V)
    {v : C} (hv : v ∈ V) :
    multiQuditX v.1 * M.«Π» V s * multiQuditX (-v.1) = M.«Π» V s := by
  obtain ⟨w₁, rfl⟩ := Submodule.Quotient.mk_surjective V s
  have hw₁ : w₁ ∈ affineCoset V (Submodule.Quotient.mk w₁) := mem_affineCoset_iff.mpr rfl
  have hw₂ : w₁ + v ∈ affineCoset V (Submodule.Quotient.mk w₁) := by
    rw [mem_affineCoset_mk_iff, add_sub_cancel_left]; exact hv
  have hsym := hM V hV _ (mem_syndromeCosets _) _ (mem_syndromeCosets _) w₁ hw₁ (w₁ + v) hw₂
  rw [Submodule.coe_add, add_sub_cancel_left] at hsym
  exact hsym.symm

/-- Conjugating a coset-symmetric POVM element `Π_{V, s}` by `X^w` shifts the syndrome by `[w]`
(`lem: povm X symmetry relations`). -/
theorem conj_multiQuditX_syndrome {M : AffineFilteringPOVM I C} (hM : IsCosetSymmetric M)
    {V : Submodule (ZMod q) C} (hV : V ∈ properCodeSubspaces C) (s : C ⧸ V) (w : C) :
    multiQuditX w.1 * M.«Π» V s * multiQuditX (-w.1) =
      M.«Π» V (s + Submodule.Quotient.mk w) := by
  obtain ⟨w₁, rfl⟩ := Submodule.Quotient.mk_surjective V s
  have hw₁ : w₁ ∈ affineCoset V (Submodule.Quotient.mk w₁) := mem_affineCoset_iff.mpr rfl
  have hw₂ : w₁ + w ∈ affineCoset V (Submodule.Quotient.mk w₁ + Submodule.Quotient.mk w) := by
    rw [mem_affineCoset_iff, Submodule.Quotient.mk_add]
  have hsym := hM V hV _ (mem_syndromeCosets _) _ (mem_syndromeCosets _) w₁ hw₁ (w₁ + w) hw₂
  rw [Submodule.coe_add, add_sub_cancel_left] at hsym
  exact hsym.symm

/-- For a coset-symmetric POVM, the aggregated subspace operator `Π_V` is invariant under
conjugation by `X^c` for every `c : C` (`lem: povm X symmetry relations`). -/
theorem conj_multiQuditX_subspaceOp {M : AffineFilteringPOVM I C} (hM : IsCosetSymmetric M)
    {V : Submodule (ZMod q) C} (hV : V ∈ properCodeSubspaces C) (c : C) :
    multiQuditX c.1 * M.subspaceOp V * multiQuditX (-c.1) = M.subspaceOp V := by
  rw [AffineFilteringPOVM.subspaceOp_def, Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [hM.conj_multiQuditX_syndrome hV _ c]
  exact sum_syndromeCosets_add_right V (Submodule.Quotient.mk c) _

/-- For a coset-symmetric POVM, `Tr(Π_V |ψ_c⟩⟨ψ_c|)` is independent of `c : C`. -/
theorem trace_subspaceOp_pureStateProjector_codeword {M : AffineFilteringPOVM I C}
    (hM : IsCosetSymmetric M) {V : Submodule (ZMod q) C} (hV : V ∈ properCodeSubspaces C)
    (ψ : (I → ZMod q) → ℂ) (c : C) :
    (M.subspaceOp V * pureStateProjector (codewordState ψ c.1)).trace =
      (M.subspaceOp V * pureStateProjector (codewordState ψ 0)).trace := by
  have h1 : pureStateProjector (codewordState ψ c.1) =
      multiQuditX c.1 * pureStateProjector (codewordState ψ 0) * multiQuditX (-c.1) := by
    rw [conj_multiQuditX_pureStateProjector_codewordState, zero_add]
  rw [h1]
  nth_rw 1 [← hM.conj_multiQuditX_subspaceOp hV c]
  exact trace_conj_multiQuditX_mul_conj c.1 (M.subspaceOp V)
    (pureStateProjector (codewordState ψ 0))

/-- State-independent form of the SDP objective for a coset-symmetric POVM
(`\eqref{SDP state independence}`). -/
theorem affineFilteringSDPObj_eq_sum_subspaceOp_zero {M : AffineFilteringPOVM I C}
    (hM : IsCosetSymmetric M) (ψ : (I → ZMod q) → ℂ) (R : Submodule (ZMod q) C → ℝ) :
    affineFilteringSDPObj C ψ R M =
      ∑ V ∈ properCodeSubspaces C,
        RCLike.re (M.subspaceOp V * pureStateProjector (codewordState ψ 0)).trace * R V := by
  rw [affineFilteringSDPObj_def]
  have hinner : ∀ c ∈ codewords C,
      (∑ V ∈ properCodeSubspaces C, ∑ s ∈ syndromeCosets V,
        RCLike.re (M.«Π» V s * pureStateProjector (codewordState ψ c.1)).trace * R V) =
      ∑ V ∈ properCodeSubspaces C,
        RCLike.re (M.subspaceOp V * pureStateProjector (codewordState ψ 0)).trace * R V := by
    intro c _
    refine Finset.sum_congr rfl fun V hV ↦ ?_
    rw [← Finset.sum_mul, ← map_sum, ← trace_sum, ← Finset.sum_mul,
      ← AffineFilteringPOVM.subspaceOp_def, hM.trace_subspaceOp_pureStateProjector_codeword hV]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (codewords_card_real_ne_zero (C := C)), one_mul]

end IsCosetSymmetric

end CosetSymmetry

/-! ### Section 3.2: Restricting POVM Elements to Codeword Subspaces -/

section SubspaceRestriction

open scoped MatrixOrder in
/-- If `A` is positive semidefinite and `Tr(A |ψ⟩⟨ψ|) = 0`, then `A *ᵥ ψ = 0`. -/
theorem mulVec_eq_zero_of_posSemidef_of_trace_mul_pureStateProjector_eq_zero
    {n : Type*} [Fintype n] {A : Matrix n n ℂ} (hA : A.PosSemidef)
    {ψ : n → ℂ} (htr : (A * pureStateProjector ψ).trace = 0) :
    A *ᵥ ψ = 0 := by
  classical
  have hdot : star ψ ⬝ᵥ (A *ᵥ ψ) = 0 := by rwa [← trace_mul_pureStateProjector]
  let S : Matrix n n ℂ := CFC.sqrt A
  have hS_herm : Sᴴ = S := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian.eq
  have hS_sq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hinner : ⟪WithLp.toLp 2 (S *ᵥ ψ), WithLp.toLp 2 (S *ᵥ ψ)⟫_ℂ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, star_mulVec, ← dotProduct_mulVec,
      hS_herm, mulVec_mulVec, hS_sq, hdot]
  have hSψ : S *ᵥ ψ = 0 :=
    congrArg WithLp.ofLp (inner_self_eq_zero.mp hinner : (WithLp.toLp 2 (S *ᵥ ψ) : _) = 0)
  rw [← hS_sq, (mulVec_mulVec _ _ _).symm, hSψ, mulVec_zero]

variable {q : ℕ} [Fact q.Prime] {I : Type*} [Fintype I] [DecidableEq I]
variable {C : TauCeti.LinearCode (ZMod q) I}

private theorem toEuclideanLin_multiQuditX_mem_codewordSpan
    (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ) (c : C)
    {v : EuclideanSpace ℂ (I → ZMod q)} (hv : v ∈ codewordSpan C ψ) :
    Matrix.toEuclideanLin (multiQuditX c.1) v ∈ codewordSpan C ψ := by
  rw [codewordSpan_def] at hv ⊢
  refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
    (fun _ _ _ _ hx hy ↦ by simpa only [map_add] using Submodule.add_mem _ hx hy)
    (fun a _ _ hx ↦ by simpa only [map_smul] using Submodule.smul_mem _ a hx) hv
  rcases hy with ⟨d, rfl⟩
  have heq : Matrix.toEuclideanLin (multiQuditX c.1) (WithLp.toLp 2 (codewordState ψ d.1)) =
      WithLp.toLp 2 (codewordState ψ (c + d).1) := by
    ext i
    change (multiQuditX c.1 *ᵥ codewordState ψ d.1) i = codewordState ψ (c + d).1 i
    rw [multiQuditX_mulVec_codewordState, Submodule.coe_add]
  rw [heq]; exact Submodule.subset_span ⟨c + d, rfl⟩

private theorem toEuclideanLin_multiQuditX_mem_orthogonal_codewordSpan
    (C : TauCeti.LinearCode (ZMod q) I) (ψ : (I → ZMod q) → ℂ) (c : C)
    {v : EuclideanSpace ℂ (I → ZMod q)} (hv : v ∈ (codewordSpan C ψ)ᗮ) :
    Matrix.toEuclideanLin (multiQuditX c.1) v ∈ (codewordSpan C ψ)ᗮ := by
  intro u hu
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    multiQuditX_conjTranspose, ← Submodule.coe_neg]
  exact hv _ (toEuclideanLin_multiQuditX_mem_codewordSpan C ψ (-c) hu)

/-- Every codeword shift operator `X^c` commutes with the orthogonal projector `P_W` onto
`codewordSpan C ψ`. -/
theorem commute_multiQuditX_projMatrix_codewordSpan (ψ : (I → ZMod q) → ℂ) (c : C) :
    multiQuditX c.1 * projMatrix (codewordSpan C ψ) =
      projMatrix (codewordSpan C ψ) * multiQuditX c.1 := by
  apply Matrix.toEuclideanLin.injective
  change Matrix.toLpLin 2 2 (multiQuditX c.1 * projMatrix (codewordSpan C ψ)) =
    Matrix.toLpLin 2 2 (projMatrix (codewordSpan C ψ) * multiQuditX c.1)
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
  refine LinearMap.ext fun v ↦ ?_
  set W := codewordSpan C ψ
  let T := Matrix.toEuclideanLin (multiQuditX c.1)
  change T (Matrix.toEuclideanLin (projMatrix W) v) = Matrix.toEuclideanLin (projMatrix W) (T v)
  simp_rw [toEuclideanLin_projMatrix_apply]
  have hT_mem : T (W.starProjection v) ∈ W :=
    toEuclideanLin_multiQuditX_mem_codewordSpan C ψ c (W.starProjection_apply_mem v)
  have hT_orth : T (v - W.starProjection v) ∈ Wᗮ :=
    toEuclideanLin_multiQuditX_mem_orthogonal_codewordSpan C ψ c
      (W.sub_starProjection_mem_orthogonal v)
  conv_rhs => rw [show v = W.starProjection v + (v - W.starProjection v) from by abel,
    map_add, map_add]
  rw [W.starProjection_eq_self_iff.mpr hT_mem,
    (W.starProjection_apply_eq_zero_iff).mpr hT_orth, add_zero]

private theorem trace_projMatrix_mul_conj_pureStateProjector
    (ψ : (I → ZMod q) → ℂ) (A : Matrix (I → ZMod q) (I → ZMod q) ℂ) (c : C) :
    ((projMatrix (codewordSpan C ψ) * A * projMatrix (codewordSpan C ψ)) *
        pureStateProjector (codewordState ψ c.1)).trace =
      (A * pureStateProjector (codewordState ψ c.1)).trace := by
  set P := projMatrix (codewordSpan C ψ)
  have hfix : P * pureStateProjector (codewordState ψ c.1) * P =
      pureStateProjector (codewordState ψ c.1) :=
    projMatrix_mul_pureStateProjector_mul_of_mem (v := WithLp.toLp 2 (codewordState ψ c.1))
      (mem_codewordSpan_of_codeword C ψ c)
  calc (P * A * P * pureStateProjector (codewordState ψ c.1)).trace
      = (P * (A * (P * pureStateProjector (codewordState ψ c.1)))).trace := by
          simp only [Matrix.mul_assoc]
    _ = (A * (P * pureStateProjector (codewordState ψ c.1)) * P).trace := trace_mul_comm P _
    _ = (A * (P * pureStateProjector (codewordState ψ c.1) * P)).trace := by
          simp only [Matrix.mul_assoc]
    _ = (A * pureStateProjector (codewordState ψ c.1)).trace := by rw [hfix]

namespace AffineFilteringPOVM

/-- Compress every conclusive POVM element `Π_{V, s}` to `codewordSpan C ψ` via
`P_W Π_{V, s} P_W`, setting `Π_e = I - ∑_{V, s} P_W Π_{V, s} P_W` (`lem: POVM space`). -/
def restrictToCodewordSpan (M : AffineFilteringPOVM I C) (ψ : (I → ZMod q) → ℂ) :
    AffineFilteringPOVM I C where
  «Π» V s := projMatrix (codewordSpan C ψ) * M.«Π» V s * projMatrix (codewordSpan C ψ)
  «Π_e» := 1 - ∑ V ∈ properCodeSubspaces C, ∑ s ∈ syndromeCosets V,
    projMatrix (codewordSpan C ψ) * M.«Π» V s * projMatrix (codewordSpan C ψ)

theorem restrictToCodewordSpan_def (M : AffineFilteringPOVM I C) (ψ : (I → ZMod q) → ℂ) :
    M.restrictToCodewordSpan ψ =
      ⟨fun V s ↦ projMatrix (codewordSpan C ψ) * M.«Π» V s * projMatrix (codewordSpan C ψ),
        1 - ∑ V ∈ properCodeSubspaces C, ∑ s ∈ syndromeCosets V,
          projMatrix (codewordSpan C ψ) * M.«Π» V s * projMatrix (codewordSpan C ψ)⟩ := by rfl

@[simp, grind =]
theorem «restrictToCodewordSpan_Π» (M : AffineFilteringPOVM I C) (ψ : (I → ZMod q) → ℂ)
    (V : Submodule (ZMod q) C) (s : C ⧸ V) :
    (M.restrictToCodewordSpan ψ).«Π» V s =
      projMatrix (codewordSpan C ψ) * M.«Π» V s * projMatrix (codewordSpan C ψ) := by rfl

theorem «restrictToCodewordSpan_Π_e» (M : AffineFilteringPOVM I C) (ψ : (I → ZMod q) → ℂ) :
    (M.restrictToCodewordSpan ψ).«Π_e» =
      1 - ∑ V ∈ properCodeSubspaces C, ∑ s ∈ syndromeCosets V,
        (M.restrictToCodewordSpan ψ).«Π» V s := by rfl

theorem restrictToCodewordSpan_subspaceOp (M : AffineFilteringPOVM I C)
    (ψ : (I → ZMod q) → ℂ) (V : Submodule (ZMod q) C) :
    (M.restrictToCodewordSpan ψ).subspaceOp V =
      projMatrix (codewordSpan C ψ) * M.subspaceOp V * projMatrix (codewordSpan C ψ) := by
  rw [subspaceOp_def, subspaceOp_def, Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [«restrictToCodewordSpan_Π»]

/-- Restriction to `codewordSpan C ψ` preserves feasibility (`lem: POVM space`). -/
theorem IsFeasible.restrictToCodewordSpan {M : AffineFilteringPOVM I C} {ψ : (I → ZMod q) → ℂ}
    (hM : M.IsFeasible ψ) : (M.restrictToCodewordSpan ψ).IsFeasible ψ where
  unambiguous V hV s hs c hc := by
    rw [«restrictToCodewordSpan_Π», trace_projMatrix_mul_conj_pureStateProjector]
    exact hM.unambiguous V hV s hs c hc
  complete := by rw [«restrictToCodewordSpan_Π_e», add_sub_cancel]
  posSemidef V hV s hs := by
    rw [«restrictToCodewordSpan_Π»]
    nth_rw 2 [← projMatrix_conjTranspose (codewordSpan C ψ)]
    exact (hM.posSemidef V hV s hs).mul_mul_conjTranspose_same _
  posSemidef_erasure := by
    set P := projMatrix (codewordSpan C ψ)
    have hsum : (∑ V ∈ properCodeSubspaces C, ∑ s ∈ syndromeCosets V,
        (M.restrictToCodewordSpan ψ).«Π» V s) = P * (1 - M.«Π_e») * P := by
      simp_rw [«restrictToCodewordSpan_Π», ← Matrix.sum_mul, ← Matrix.mul_sum]
      rw [eq_sub_of_add_eq hM.complete]
    have her : (M.restrictToCodewordSpan ψ).«Π_e» = (1 - P) + P * M.«Π_e» * Pᴴ := by
      rw [«restrictToCodewordSpan_Π_e», hsum, projMatrix_conjTranspose, Matrix.mul_sub,
        Matrix.sub_mul, Matrix.mul_one, projMatrix_mul_projMatrix]
      abel
    rw [her]
    exact (posSemidef_one_sub_projMatrix (codewordSpan C ψ)).add
      (hM.posSemidef_erasure.mul_mul_conjTranspose_same P)

end AffineFilteringPOVM

/-- Restriction to `codewordSpan C ψ` preserves `affineFilteringSDPObj` (`lem: POVM space`). -/
theorem affineFilteringSDPObj_restrictToCodewordSpan (ψ : (I → ZMod q) → ℂ)
    (R : Submodule (ZMod q) C → ℝ) (M : AffineFilteringPOVM I C) :
    affineFilteringSDPObj C ψ R (M.restrictToCodewordSpan ψ) =
      affineFilteringSDPObj C ψ R M := by
  rw [affineFilteringSDPObj_def, affineFilteringSDPObj_def]
  simp_rw [AffineFilteringPOVM.«restrictToCodewordSpan_Π»,
    trace_projMatrix_mul_conj_pureStateProjector]

/-- Every conclusive element of `M.restrictToCodewordSpan ψ` acts on `codewordSpan C ψ`
(`lem: POVM space`). -/
theorem actsOnSubspace_restrictToCodewordSpan (M : AffineFilteringPOVM I C)
    (ψ : (I → ZMod q) → ℂ) (V : Submodule (ZMod q) C) (s : C ⧸ V) :
    ActsOnSubspace (codewordSpan C ψ) ((M.restrictToCodewordSpan ψ).«Π» V s) := by
  rw [actsOnSubspace_iff_projMatrix_mul_eq, AffineFilteringPOVM.«restrictToCodewordSpan_Π»]
  calc projMatrix (codewordSpan C ψ) *
        (projMatrix (codewordSpan C ψ) * M.«Π» V s * projMatrix (codewordSpan C ψ)) *
        projMatrix (codewordSpan C ψ)
      = (projMatrix (codewordSpan C ψ) * projMatrix (codewordSpan C ψ)) * M.«Π» V s *
          (projMatrix (codewordSpan C ψ) * projMatrix (codewordSpan C ψ)) := by
          simp only [Matrix.mul_assoc]
    _ = projMatrix (codewordSpan C ψ) * M.«Π» V s * projMatrix (codewordSpan C ψ) := by
          rw [projMatrix_mul_projMatrix]

/-- Restriction to `codewordSpan C ψ` preserves `IsCosetSymmetric`. -/
theorem IsCosetSymmetric.restrictToCodewordSpan {M : AffineFilteringPOVM I C}
    (hM : IsCosetSymmetric M) (ψ : (I → ZMod q) → ℂ) :
    IsCosetSymmetric (M.restrictToCodewordSpan ψ) := by
  intro V hV s₁ hs₁ s₂ hs₂ w₁ hw₁ w₂ hw₂
  have hcomm_pos := commute_multiQuditX_projMatrix_codewordSpan ψ (w₂ - w₁)
  have hcomm_neg := commute_multiQuditX_projMatrix_codewordSpan ψ (-(w₂ - w₁))
  rw [Submodule.coe_sub] at hcomm_pos
  rw [Submodule.coe_neg, Submodule.coe_sub] at hcomm_neg
  have hsym := hM V hV s₁ hs₁ s₂ hs₂ w₁ hw₁ w₂ hw₂
  simp only [AffineFilteringPOVM.«restrictToCodewordSpan_Π»]
  calc projMatrix (codewordSpan C ψ) * M.«Π» V s₂ * projMatrix (codewordSpan C ψ)
      = projMatrix (codewordSpan C ψ) *
          (multiQuditX (w₂.1 - w₁.1) * M.«Π» V s₁ * multiQuditX (-(w₂.1 - w₁.1))) *
          projMatrix (codewordSpan C ψ) := by rw [hsym]
    _ = (projMatrix (codewordSpan C ψ) * multiQuditX (w₂.1 - w₁.1)) * M.«Π» V s₁ *
          (multiQuditX (-(w₂.1 - w₁.1)) * projMatrix (codewordSpan C ψ)) := by
          simp only [Matrix.mul_assoc]
    _ = (multiQuditX (w₂.1 - w₁.1) * projMatrix (codewordSpan C ψ)) * M.«Π» V s₁ *
          (projMatrix (codewordSpan C ψ) * multiQuditX (-(w₂.1 - w₁.1))) := by
          rw [hcomm_pos, hcomm_neg]
    _ = multiQuditX (w₂.1 - w₁.1) *
          (projMatrix (codewordSpan C ψ) * M.«Π» V s₁ * projMatrix (codewordSpan C ψ)) *
          multiQuditX (-(w₂.1 - w₁.1)) := by
          simp only [Matrix.mul_assoc]

/-- Any feasible POVM can be replaced by a feasible, coset-symmetric POVM acting on
`codewordSpan C ψ` with the same SDP objective (`lem :coset symmetry` + `lem: POVM space`). -/
theorem exists_actsOnSubspace_codewordSpan_eq_sdpObj {ψ : (I → ZMod q) → ℂ}
    (R : Submodule (ZMod q) C → ℝ) {M : AffineFilteringPOVM I C} (hM : M.IsFeasible ψ) :
    ∃ M' : AffineFilteringPOVM I C,
      M'.IsFeasible ψ ∧ IsCosetSymmetric M' ∧
        (∀ V ∈ properCodeSubspaces C, ∀ s ∈ syndromeCosets V,
          ActsOnSubspace (codewordSpan C ψ) (M'.«Π» V s)) ∧
        affineFilteringSDPObj C ψ R M' = affineFilteringSDPObj C ψ R M := by
  refine ⟨M.cosetSymmetrize.restrictToCodewordSpan ψ,
    hM.cosetSymmetrize.restrictToCodewordSpan,
    (isCosetSymmetric_cosetSymmetrize M).restrictToCodewordSpan ψ,
    fun V _ s _ ↦ actsOnSubspace_restrictToCodewordSpan _ ψ V s, ?_⟩
  rw [affineFilteringSDPObj_restrictToCodewordSpan, affineFilteringSDPObj_cosetSymmetrize]

/-- For a feasible POVM `M` whose element `Π_{V, s}` acts on `codewordSpan C ψ`, `Π_{V, s}`
acts on `(notCosetCodewordSpan C ψ V s)ᗮ ⊓ codewordSpan C ψ` (`corol:povm space`). -/
theorem actsOnSubspace_notCosetOrthogonal_inter_codewordSpan
    {M : AffineFilteringPOVM I C} {ψ : (I → ZMod q) → ℂ} (hM : M.IsFeasible ψ)
    {V : Submodule (ZMod q) C} (hV : V ∈ properCodeSubspaces C)
    {s : C ⧸ V} (hs : s ∈ syndromeCosets V)
    (hact : ActsOnSubspace (codewordSpan C ψ) (M.«Π» V s)) :
    ActsOnSubspace ((notCosetCodewordSpan C ψ V s)ᗮ ⊓ codewordSpan C ψ) (M.«Π» V s) := by
  rw [actsOnSubspace_def] at hact ⊢
  have hpsd : (M.«Π» V s).PosSemidef := hM.posSemidef V hV s hs
  have hadj : (Matrix.toEuclideanLin (M.«Π» V s)).adjoint = Matrix.toEuclideanLin (M.«Π» V s) := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hpsd.isHermitian.eq]
  have hker_not : notCosetCodewordSpan C ψ V s ≤
      LinearMap.ker (Matrix.toEuclideanLin (M.«Π» V s)) := by
    rw [notCosetCodewordSpan_def, Submodule.span_le]
    rintro _ ⟨c, hc, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    ext i
    exact congrFun (mulVec_eq_zero_of_posSemidef_of_trace_mul_pureStateProjector_eq_zero hpsd
      (hM.unambiguous V hV s hs c hc)) i
  have hrange : ∀ v : EuclideanSpace ℂ (I → ZMod q), Matrix.toEuclideanLin (M.«Π» V s) v ∈
      (notCosetCodewordSpan C ψ V s)ᗮ ⊓ codewordSpan C ψ := fun v ↦
    ⟨fun u hu ↦ by rw [← LinearMap.adjoint_inner_left, hadj,
      LinearMap.mem_ker.mp (hker_not hu), inner_zero_left], hact.1 v⟩
  refine ⟨hrange, fun v hv ↦ ?_⟩
  have hzero : ⟪Matrix.toEuclideanLin (M.«Π» V s) v,
      Matrix.toEuclideanLin (M.«Π» V s) v⟫_ℂ = 0 := by
    nth_rw 2 [← hadj]
    rw [LinearMap.adjoint_inner_right]
    exact hv _ (hrange _)
  exact inner_self_eq_zero.mp hzero

/-- Every feasible POVM admits a feasible, coset-symmetric POVM attaining the same SDP
objective whose elements `Π_{V, s}` act on `(notCosetCodewordSpan C ψ V s)ᗮ ⊓ codewordSpan C ψ`
(`corol:povm space`). -/
theorem exists_isCosetSymmetric_actsOnSubspace_notCoset_eq_sdpObj
    {ψ : (I → ZMod q) → ℂ} (R : Submodule (ZMod q) C → ℝ)
    {M : AffineFilteringPOVM I C} (hM : M.IsFeasible ψ) :
    ∃ M' : AffineFilteringPOVM I C,
      M'.IsFeasible ψ ∧ IsCosetSymmetric M' ∧
        (∀ V ∈ properCodeSubspaces C, ∀ s ∈ syndromeCosets V,
          ActsOnSubspace ((notCosetCodewordSpan C ψ V s)ᗮ ⊓ codewordSpan C ψ)
            (M'.«Π» V s)) ∧
        affineFilteringSDPObj C ψ R M' = affineFilteringSDPObj C ψ R M := by
  obtain ⟨M', hfeas, hsymm, hact, hobj⟩ := exists_actsOnSubspace_codewordSpan_eq_sdpObj R hM
  exact ⟨M', hfeas, hsymm,
    fun V hV s hs ↦ actsOnSubspace_notCosetOrthogonal_inter_codewordSpan hfeas hV hs
      (hact V hV s hs), hobj⟩

end SubspaceRestriction

end

end Papers.arxiv_2606_07852
