module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bui Phuoc Minh, Songpon Sriwongsa, "Quantum
   fractional revival on zero-divisor graphs over $\mathbb{Z}_n$", arXiv:2605.00518,
   https://arxiv.org/abs/2605.00518. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.QuantumStateTransfer

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Fractional Revival, Parallelism, and Twin Spectral Theory

This module formalizes continuous-time quantum fractional revival, parallel vertices, strong
cospectrality, and twin spectral theory for `arXiv:2605.00518v1` (*Quantum fractional revival on
zero-divisor graphs over $\mathbb{Z}_n$*, by Bui Phuoc Minh and Songpon Sriwongsa).

## Main declarations

- **Fractional revival & Chan symmetry**: `HasFractionalRevivalAt`,
  `HasFractionalRevivalBetweenAt`, `HasFractionalRevival`, `HasProperFractionalRevivalAt`,
  `HasProperFractionalRevival`, `hasFractionalRevivalAt_zero_right_iff`,
  `hasFractionalRevivalAt_zero_left_iff`,
  `hasProperFractionalRevivalAt_of_hasPerfectStateTransferAt`,
  `HasProperFractionalRevivalAt.symm`, `HasProperFractionalRevival.symm`.
- **Parallelism & strong cospectrality supports**: `AreParallelVertices`,
  `areParallelVertices_of_areStronglyCospectral`,
  `areParallelVertices_of_hasProperFractionalRevival`, `strongCospectralPlusSupport`,
  `strongCospectralMinusSupport`, `strongCospectralPlusSupport_disjoint_minusSupport`,
  `strongCospectralPlusSupport_union_minusSupport`.
- **Twin vertices & Monterde spectral results**: `AreTwins`, `AreTrueTwins`, `AreFalseTwins`,
  `twinEigenvalue`, `twinSwapIso`, `spectralProj_diag_eq_of_areTwins`,
  `isPeriodicAt_iff_of_areTwins`, `adjMatrix_mulVec_single_sub_single_of_areTwins`,
  `spectralProj_mulVec_single_eq_of_ne_twinEigenvalue`,
  `areParallelVertices_iff_areStronglyCospectral_of_areTwins`,
  `areStronglyCospectral_of_areTwins_of_hasProperFractionalRevival`,
  `not_areParallelVertices_of_twinSet`, `not_areStronglyCospectral_of_twinSet`,
  `not_hasProperFractionalRevival_of_twinSet`,
  `not_hasProperFractionalRevival_of_areTwins_notMem`,
  `spectralProj_twinEigenvalue_mulVec_single`,
  `strongCospectralMinusSupport_eq_singleton_twinEigenvalue`,
  `strongCospectralPlusSupport_eq_erase_twinEigenvalue`,
  `sum_spectralProj_strongCospectralPlusSupport_diag`, `two_le_card_strongCospectralPlusSupport`.
- **Phase alignment & trigonometric amplitudes**:
  `hasFractionalRevivalBetweenAt_iff_forall_exp_eq`, `quantumWalk_apply_eq_cos_sin_of_areTwins`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.00518v1`):
- Section 1 (`main.tex` lines 101-117): fractional revival, periodicity/PST special cases, and
  Chan et al. symmetry.
- Section 3 (`main.tex` lines 402-443): twins, twin eigenvectors, and twin non-existence of
  proper fractional revival.
- Section 5 (`main.tex` lines 666-684, 720-723, 911-958): parallelism, strong cospectrality
  support decomposition, spectral projection at the twin eigenvalue, phase alignment, and Chan
  trigonometric amplitudes.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2605_00518

/-! ### 1. Fractional Revival, Periodicity, PST, and Chan Symmetry -/

section GraphDefs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `G` exhibits `(α, β)`-**fractional revival** from `u` to `v` at time `τ > 0` if `u ≠ v`,
`U(τ)_{u,u} = α`, `U(τ)_{u,v} = β`, and `‖α‖^2 + ‖β‖^2 = 1`. -/
def HasFractionalRevivalAt (u v : V) (α β : ℂ) (τ : ℝ) : Prop :=
  u ≠ v ∧ 0 < τ ∧ G.quantumWalk τ u u = α ∧ G.quantumWalk τ u v = β ∧ ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1

theorem hasFractionalRevivalAt_def (u v : V) (α β : ℂ) (τ : ℝ) :
    HasFractionalRevivalAt G u v α β τ = (u ≠ v ∧ 0 < τ ∧ G.quantumWalk τ u u = α ∧
      G.quantumWalk τ u v = β ∧ ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) := rfl

@[simp, grind =] theorem hasFractionalRevivalAt_iff (u v : V) (α β : ℂ) (τ : ℝ) :
    HasFractionalRevivalAt G u v α β τ ↔ u ≠ v ∧ 0 < τ ∧ G.quantumWalk τ u u = α ∧
      G.quantumWalk τ u v = β ∧ ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := Iff.rfl

/-- `G` exhibits fractional revival from `u` to `v` at time `τ` for some amplitudes `α, β`. -/
def HasFractionalRevivalBetweenAt (u v : V) (τ : ℝ) : Prop :=
  ∃ α β : ℂ, HasFractionalRevivalAt G u v α β τ

theorem hasFractionalRevivalBetweenAt_def (u v : V) (τ : ℝ) :
    HasFractionalRevivalBetweenAt G u v τ = ∃ α β : ℂ, HasFractionalRevivalAt G u v α β τ := rfl

@[simp, grind =] theorem hasFractionalRevivalBetweenAt_iff (u v : V) (τ : ℝ) :
    HasFractionalRevivalBetweenAt G u v τ ↔ ∃ α β : ℂ, HasFractionalRevivalAt G u v α β τ :=
  Iff.rfl

/-- Entrywise norm characterization of fractional revival at time `τ`. -/
theorem hasFractionalRevivalBetweenAt_iff_norm_sq (u v : V) (τ : ℝ) :
    HasFractionalRevivalBetweenAt G u v τ ↔
      u ≠ v ∧ 0 < τ ∧ ‖G.quantumWalk τ u u‖ ^ 2 + ‖G.quantumWalk τ u v‖ ^ 2 = 1 := by
  simp only [hasFractionalRevivalBetweenAt_iff, hasFractionalRevivalAt_iff]
  exact ⟨fun ⟨α, β, hne, hτ, huu, huv, hsum⟩ ↦ ⟨hne, hτ, by rw [huu, huv, hsum]⟩,
    fun ⟨hne, hτ, hsum⟩ ↦ ⟨_, _, hne, hτ, rfl, rfl, hsum⟩⟩

/-- `G` exhibits fractional revival from `u` to `v` at some positive time `τ`. -/
def HasFractionalRevival (u v : V) : Prop := ∃ τ : ℝ, HasFractionalRevivalBetweenAt G u v τ

theorem hasFractionalRevival_def (u v : V) :
    HasFractionalRevival G u v = ∃ τ : ℝ, HasFractionalRevivalBetweenAt G u v τ := rfl

@[simp, grind =] theorem hasFractionalRevival_iff (u v : V) :
    HasFractionalRevival G u v ↔ ∃ τ : ℝ, HasFractionalRevivalBetweenAt G u v τ := Iff.rfl

/-- `G` exhibits **proper** `(α, β)`-fractional revival from `u` to `v` at time `τ` if
`HasFractionalRevivalAt G u v α β τ` and `β ≠ 0`. -/
def HasProperFractionalRevivalAt (u v : V) (α β : ℂ) (τ : ℝ) : Prop :=
  HasFractionalRevivalAt G u v α β τ ∧ β ≠ 0

theorem hasProperFractionalRevivalAt_def (u v : V) (α β : ℂ) (τ : ℝ) :
    HasProperFractionalRevivalAt G u v α β τ = (HasFractionalRevivalAt G u v α β τ ∧ β ≠ 0) := rfl

@[simp, grind =] theorem hasProperFractionalRevivalAt_iff (u v : V) (α β : ℂ) (τ : ℝ) :
    HasProperFractionalRevivalAt G u v α β τ ↔ HasFractionalRevivalAt G u v α β τ ∧ β ≠ 0 :=
  Iff.rfl

/-- `G` exhibits proper fractional revival from `u` to `v`. -/
def HasProperFractionalRevival (u v : V) : Prop :=
  ∃ α β : ℂ, ∃ τ : ℝ, HasProperFractionalRevivalAt G u v α β τ

theorem hasProperFractionalRevival_def (u v : V) :
    HasProperFractionalRevival G u v =
      ∃ α β : ℂ, ∃ τ : ℝ, HasProperFractionalRevivalAt G u v α β τ := rfl

@[simp, grind =] theorem hasProperFractionalRevival_iff (u v : V) :
    HasProperFractionalRevival G u v ↔
      ∃ α β : ℂ, ∃ τ : ℝ, HasProperFractionalRevivalAt G u v α β τ := Iff.rfl

/-- Vertices `u` and `v` are **parallel** in `G` if `E_θ e_u` and `E_θ e_v` are linearly
dependent over `ℝ` for every `θ : ℝ`. -/
def AreParallelVertices (u v : V) : Prop :=
  ∀ θ : ℝ,
    (∃ c : ℝ, G.spectralProj θ *ᵥ Pi.single u 1 = c • (G.spectralProj θ *ᵥ Pi.single v 1)) ∨
    (∃ c : ℝ, G.spectralProj θ *ᵥ Pi.single v 1 = c • (G.spectralProj θ *ᵥ Pi.single u 1))

theorem areParallelVertices_def (u v : V) : AreParallelVertices G u v = (∀ θ : ℝ,
    (∃ c : ℝ, G.spectralProj θ *ᵥ Pi.single u 1 = c • (G.spectralProj θ *ᵥ Pi.single v 1)) ∨
    (∃ c : ℝ, G.spectralProj θ *ᵥ Pi.single v 1 = c • (G.spectralProj θ *ᵥ Pi.single u 1))) := rfl

theorem areParallelVertices_iff (u v : V) : AreParallelVertices G u v ↔ ∀ θ : ℝ,
    (∃ c : ℝ, G.spectralProj θ *ᵥ Pi.single u 1 = c • (G.spectralProj θ *ᵥ Pi.single v 1)) ∨
    (∃ c : ℝ, G.spectralProj θ *ᵥ Pi.single v 1 = c • (G.spectralProj θ *ᵥ Pi.single u 1)) :=
  Iff.rfl

/-- Positive support `Φ⁺_{u, v} = {θ ∈ σ_u : E_θ e_u = E_θ e_v}`. -/
noncomputable def strongCospectralPlusSupport (u v : V) : Finset ℝ :=
  (G.eigenvalueSupport u).filter fun θ ↦
    G.spectralProj θ *ᵥ Pi.single u 1 = G.spectralProj θ *ᵥ Pi.single v 1

theorem strongCospectralPlusSupport_def (u v : V) : strongCospectralPlusSupport G u v =
    (G.eigenvalueSupport u).filter fun θ ↦
      G.spectralProj θ *ᵥ Pi.single u 1 = G.spectralProj θ *ᵥ Pi.single v 1 := rfl

@[simp, grind =] theorem mem_strongCospectralPlusSupport_iff (u v : V) (θ : ℝ) :
    θ ∈ strongCospectralPlusSupport G u v ↔ θ ∈ G.eigenvalueSupport u ∧
      G.spectralProj θ *ᵥ Pi.single u 1 = G.spectralProj θ *ᵥ Pi.single v 1 := by
  rw [strongCospectralPlusSupport_def, Finset.mem_filter]

/-- Negative support `Φ⁻_{u, v} = {θ ∈ σ_u : E_θ e_u = - E_θ e_v}`. -/
noncomputable def strongCospectralMinusSupport (u v : V) : Finset ℝ :=
  (G.eigenvalueSupport u).filter fun θ ↦
    G.spectralProj θ *ᵥ Pi.single u 1 = -(G.spectralProj θ *ᵥ Pi.single v 1)

theorem strongCospectralMinusSupport_def (u v : V) : strongCospectralMinusSupport G u v =
    (G.eigenvalueSupport u).filter fun θ ↦
      G.spectralProj θ *ᵥ Pi.single u 1 = -(G.spectralProj θ *ᵥ Pi.single v 1) := rfl

@[simp, grind =] theorem mem_strongCospectralMinusSupport_iff (u v : V) (θ : ℝ) :
    θ ∈ strongCospectralMinusSupport G u v ↔ θ ∈ G.eigenvalueSupport u ∧
      G.spectralProj θ *ᵥ Pi.single u 1 = -(G.spectralProj θ *ᵥ Pi.single v 1) := by
  rw [strongCospectralMinusSupport_def, Finset.mem_filter]

end GraphDefs

section FractionalRevivalProps

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma quantumWalk_apply_eq_zero_of_norm_sq_add_sq {u v w : V} {τ : ℝ}
    (hne : u ≠ v) (hsum : ‖G.quantumWalk τ u u‖ ^ 2 + ‖G.quantumWalk τ u v‖ ^ 2 = 1)
    (hwu : w ≠ u) (hwv : w ≠ v) : G.quantumWalk τ u w = 0 := by
  have hsplit := Finset.sum_sdiff (s₁ := ({u, v} : Finset V)) (s₂ := Finset.univ)
    (Finset.subset_univ _) (f := fun x ↦ ‖G.quantumWalk τ u x‖ ^ 2)
  rw [G.sum_norm_sq_quantumWalk_eq_one τ u, Finset.sum_pair hne, hsum] at hsplit
  have hw0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
    (by linarith : ∑ x ∈ Finset.univ \ ({u, v} : Finset V), ‖G.quantumWalk τ u x‖ ^ 2 = 0) w
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, by simp [hwu, hwv]⟩)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hw0)

private lemma quantumWalk_apply_eq_zero_of_norm_eq_one {u x y : V} {τ : ℝ}
    (hnorm : ‖G.quantumWalk τ u x‖ = 1) (hy : y ≠ x) : G.quantumWalk τ u y = 0 := by
  have hsplit := Finset.add_sum_erase Finset.univ (fun w ↦ ‖G.quantumWalk τ u w‖ ^ 2)
    (Finset.mem_univ x)
  rw [G.sum_norm_sq_quantumWalk_eq_one τ u, hnorm, one_pow] at hsplit
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
    (by linarith : ∑ w ∈ Finset.univ.erase x, ‖G.quantumWalk τ u w‖ ^ 2 = 0) y
    (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)

/-- Fractional revival with `β = 0` reduces to periodicity at `u`. -/
theorem hasFractionalRevivalAt_zero_right_iff {u v : V} {α : ℂ} {τ : ℝ} :
    HasFractionalRevivalAt G u v α 0 τ ↔ u ≠ v ∧ G.quantumWalk τ u u = α ∧ G.IsPeriodicAt u τ := by
  rw [hasFractionalRevivalAt_iff, G.isPeriodicAt_iff_norm_eq_one]
  refine ⟨fun ⟨hne, hτ, huu, _, hsum⟩ ↦ ⟨hne, huu, hτ, ?_⟩,
    fun ⟨hne, huu, hτ, hnorm⟩ ↦ ⟨hne, hτ, huu,
      quantumWalk_apply_eq_zero_of_norm_eq_one hnorm hne.symm, by rw [← huu, hnorm]; norm_num⟩⟩
  have hsq : ‖G.quantumWalk τ u u‖ ^ 2 = 1 := by simpa [huu] using hsum
  nlinarith [norm_nonneg (G.quantumWalk τ u u)]

/-- Fractional revival with `α = 0` reduces to perfect state transfer from `u` to `v`. -/
theorem hasFractionalRevivalAt_zero_left_iff {u v : V} {β : ℂ} {τ : ℝ} :
    HasFractionalRevivalAt G u v 0 β τ ↔
      G.quantumWalk τ u v = β ∧ G.HasPerfectStateTransferAt u v τ := by
  rw [hasFractionalRevivalAt_iff, G.hasPerfectStateTransferAt_iff_norm_eq_one]
  refine ⟨fun ⟨hne, hτ, _, huv, hsum⟩ ↦ ⟨huv, hne, hτ, ?_⟩,
    fun ⟨huv, hne, hτ, hnorm⟩ ↦ ⟨hne, hτ,
      quantumWalk_apply_eq_zero_of_norm_eq_one hnorm hne, huv, by rw [← huv, hnorm]; norm_num⟩⟩
  have hsq : ‖G.quantumWalk τ u v‖ ^ 2 = 1 := by simpa [huv] using hsum
  nlinarith [norm_nonneg (G.quantumWalk τ u v)]

/-- Perfect state transfer is a special case of proper fractional revival with `α = 0`. -/
theorem hasProperFractionalRevivalAt_of_hasPerfectStateTransferAt {u v : V} {τ : ℝ}
    (h : G.HasPerfectStateTransferAt u v τ) :
    HasProperFractionalRevivalAt G u v 0 (G.quantumWalk τ u v) τ :=
  ⟨(hasFractionalRevivalAt_zero_left_iff (G := G)).mpr ⟨rfl, h⟩, norm_ne_zero_iff.mp
    (by rw [((G.hasPerfectStateTransferAt_iff_norm_eq_one u v τ).mp h).2.2]; exact one_ne_zero)⟩

/-- **Chan et al. (2019, Prop. 4.1) symmetry**: proper `(α, β)`-fractional revival from `u` to
`v` at time `τ` implies proper `(-(star α * β) / star β, β)`-fractional revival from `v` to `u`
at the same time `τ`. -/
theorem HasProperFractionalRevivalAt.symm {u v : V} {α β : ℂ} {τ : ℝ}
    (h : HasProperFractionalRevivalAt G u v α β τ) :
    HasProperFractionalRevivalAt G v u (-(star α * β) / star β) β τ := by
  obtain ⟨⟨hne, hτ, huu, huv, hsum⟩, hβ⟩ := h
  have hunit := congrArg (fun M : Matrix V V ℂ ↦ M u v) (G.quantumWalk_conjTranspose_mul τ)
  rw [Matrix.one_apply_ne hne, Matrix.mul_apply,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ v⟩)] at hunit
  have hrest : ∑ w ∈ (Finset.univ.erase u).erase v,
      (G.quantumWalk τ)ᴴ u w * G.quantumWalk τ w v = 0 := Finset.sum_eq_zero fun w hw ↦ by
    rw [Finset.mem_erase, Finset.mem_erase] at hw
    have hw0 := quantumWalk_apply_eq_zero_of_norm_sq_add_sq hne (by rwa [huu, huv]) hw.2.1 hw.1
    rw [Matrix.conjTranspose_apply, G.quantumWalk_apply_comm τ w u, hw0]
    simp
  have hvu : G.quantumWalk τ v u = β := by rw [G.quantumWalk_apply_comm τ v u, huv]
  rw [hrest, add_zero] at hunit
  simp only [Matrix.conjTranspose_apply, huu, huv, hvu] at hunit
  have hvv : G.quantumWalk τ v v = -(star α * β) / star β :=
    eq_div_of_mul_eq (star_ne_zero.mpr hβ) (by linear_combination hunit)
  have hnorm_vv : ‖-(star α * β) / star β‖ = ‖α‖ := by
    rw [norm_div, norm_neg, norm_mul, norm_star, norm_star,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hβ)]
  exact ⟨⟨hne.symm, hτ, hvv, hvu, by rw [hnorm_vv, hsum]⟩, hβ⟩

/-- Proper fractional revival between vertices is symmetric. -/
theorem HasProperFractionalRevival.symm {u v : V} (h : HasProperFractionalRevival G u v) :
    HasProperFractionalRevival G v u := let ⟨_, β, τ, hτ⟩ := h; ⟨_, β, τ, hτ.symm⟩

/-- Proper fractional revival implies distinctness of the endpoints. -/
theorem HasProperFractionalRevival.ne {u v : V} (h : HasProperFractionalRevival G u v) : u ≠ v :=
  let ⟨_, _, _, hτ⟩ := h; hτ.1.1

/-! ### 2. Parallel Vertices and Strong Cospectrality Support Decomposition -/

/-- Every vertex is parallel to itself. -/
theorem AreParallelVertices.refl (u : V) : AreParallelVertices G u u :=
  fun _ ↦ Or.inl ⟨1, (one_smul _ _).symm⟩

/-- Parallelism of vertices is symmetric. -/
theorem AreParallelVertices.symm {u v : V} (h : AreParallelVertices G u v) :
    AreParallelVertices G v u := fun θ ↦ (h θ).symm

/-- Strongly cospectral vertices are parallel. -/
theorem areParallelVertices_of_areStronglyCospectral {u v : V}
    (h : G.AreStronglyCospectral u v) : AreParallelVertices G u v := fun θ ↦ by
  rcases (G.areStronglyCospectral_def u v).mp h θ with hpos | hneg
  · exact Or.inl ⟨1, by simpa using hpos⟩
  · exact Or.inl ⟨-1, by simpa using hneg⟩

/-- Any pair of vertices admitting proper fractional revival is parallel. -/
theorem areParallelVertices_of_hasProperFractionalRevival {u v : V}
    (h : HasProperFractionalRevival G u v) : AreParallelVertices G u v := by
  obtain ⟨α, β, τ, ⟨hne, _, huu, huv, hsum⟩, hβ⟩ := h
  have hcol : G.quantumWalk τ *ᵥ Pi.single u 1 = α • Pi.single u 1 + β • Pi.single v 1 := by
    funext w; rw [Matrix.mulVec_single_one, Matrix.col_apply, G.quantumWalk_apply_comm τ w u]
    by_cases hwu : w = u
    · subst hwu; simp [huu, hne]
    · by_cases hwv : w = v
      · subst hwv; simp [huv, hwu]
      · simp [quantumWalk_apply_eq_zero_of_norm_sq_add_sq hne (by rwa [huu, huv]) hwu hwv,
          hwu, hwv]
  intro θ
  have hmul := congrArg (fun x ↦ (G.spectralProj θ).map Complex.ofRealHom *ᵥ x) hcol
  rw [Matrix.mulVec_mulVec, G.spectralProj_map_mul_quantumWalk, Matrix.smul_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at hmul
  by_cases hu0 : G.spectralProj θ *ᵥ Pi.single u 1 = 0
  · refine Or.inr ⟨0, funext fun w ↦ ?_⟩
    have hw := congrFun hmul w
    have hwu : G.spectralProj θ w u = 0 := by simpa using congrFun hu0 w
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.mulVec_single_one,
      Matrix.col_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe, hwu, Complex.ofReal_zero] at hw
    have hmul0 : (G.spectralProj θ w v : ℂ) * β = 0 := by linear_combination -hw
    simpa [hu0] using Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_right hβ)
  · obtain ⟨w₀, hw₀⟩ : ∃ w₀ : V, G.spectralProj θ w₀ u ≠ 0 := by
      by_contra hall; push Not at hall; exact hu0 (funext fun w ↦ by simpa using hall w)
    let c : ℂ := (Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) - α) / β
    have hvec (w : V) : (G.spectralProj θ w v : ℂ) = c * (G.spectralProj θ w u : ℂ) := by
      have hw := congrFun hmul w
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Matrix.mulVec_single_one,
        Matrix.col_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe] at hw
      exact (eq_div_of_mul_eq hβ (by linear_combination -hw :
        (G.spectralProj θ w v : ℂ) * β =
          (Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) - α) * (G.spectralProj θ w u : ℂ))).trans
        (by ring)
    have hcim : c.im = 0 := by
      have him := congrArg Complex.im (hvec w₀)
      simp only [Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add] at him
      exact (mul_eq_zero.mp him.symm).resolve_right hw₀
    refine Or.inr ⟨c.re, funext fun w ↦ ?_⟩
    have hw := hvec w
    rw [show c = (c.re : ℂ) from Complex.ext rfl hcim, ← Complex.ofReal_mul] at hw
    simpa using Complex.ofReal_inj.mp hw

/-- `Φ⁺_{u, v}` and `Φ⁻_{u, v}` are always disjoint. -/
theorem strongCospectralPlusSupport_disjoint_minusSupport (u v : V) :
    Disjoint (strongCospectralPlusSupport G u v) (strongCospectralMinusSupport G u v) := by
  rw [Finset.disjoint_left]
  intro θ hp hm
  rw [mem_strongCospectralPlusSupport_iff] at hp; rw [mem_strongCospectralMinusSupport_iff] at hm
  have hv0 : G.spectralProj θ *ᵥ Pi.single v 1 = 0 := funext fun w ↦ by
    have hw := congrFun (hp.2.symm.trans hm.2) w
    simp only [Pi.neg_apply, Pi.zero_apply] at hw ⊢; linarith
  exact (G.mem_eigenvalueSupport_iff u θ).mp hp.1 (hp.2.trans hv0)

/-- For strongly cospectral vertices `u` and `v`, `Φ⁺_{u, v} ∪ Φ⁻_{u, v} = σ_u`. -/
theorem strongCospectralPlusSupport_union_minusSupport {u v : V}
    (h : G.AreStronglyCospectral u v) :
    strongCospectralPlusSupport G u v ∪ strongCospectralMinusSupport G u v =
      G.eigenvalueSupport u := by
  ext θ
  simp only [Finset.mem_union, mem_strongCospectralPlusSupport_iff,
    mem_strongCospectralMinusSupport_iff]
  refine ⟨fun h0 ↦ h0.elim And.left And.left, fun hθ ↦ ?_⟩
  rcases (G.areStronglyCospectral_def u v).mp h θ with hpos | hneg
  · exact Or.inl ⟨hθ, hpos⟩
  · exact Or.inr ⟨hθ, hneg⟩

end FractionalRevivalProps

/-! ### 3. Twin Vertices, Twin Swap Automorphism, and Spectral Projections -/

section TwinDefs

variable {V : Type*} (G : SimpleGraph V)

/-- Distinct vertices `u` and `v` are **twins** if they have identical neighborhoods outside
`{u, v}`. -/
def AreTwins (u v : V) : Prop := u ≠ v ∧ ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)

theorem areTwins_def (u v : V) :
    AreTwins G u v = (u ≠ v ∧ ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)) := rfl

@[simp, grind =] theorem areTwins_iff (u v : V) :
    AreTwins G u v ↔ u ≠ v ∧ ∀ w : V, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w) := Iff.rfl

/-- **True twins** are adjacent twins. -/
def AreTrueTwins (u v : V) : Prop := AreTwins G u v ∧ G.Adj u v

theorem areTrueTwins_def (u v : V) : AreTrueTwins G u v = (AreTwins G u v ∧ G.Adj u v) := rfl

@[simp, grind =] theorem areTrueTwins_iff (u v : V) :
    AreTrueTwins G u v ↔ AreTwins G u v ∧ G.Adj u v := Iff.rfl

/-- **False twins** are nonadjacent twins. -/
def AreFalseTwins (u v : V) : Prop := AreTwins G u v ∧ ¬ G.Adj u v

theorem areFalseTwins_def (u v : V) : AreFalseTwins G u v = (AreTwins G u v ∧ ¬ G.Adj u v) := rfl

@[simp, grind =] theorem areFalseTwins_iff (u v : V) :
    AreFalseTwins G u v ↔ AreTwins G u v ∧ ¬ G.Adj u v := Iff.rfl

end TwinDefs

section TwinBasic

variable {V : Type*} {G : SimpleGraph V} {u v : V}

theorem AreTwins.ne (h : AreTwins G u v) : u ≠ v := h.1

theorem AreTwins.adj_iff (h : AreTwins G u v) {w : V} (hwu : w ≠ u) (hwv : w ≠ v) :
    G.Adj u w ↔ G.Adj v w := h.2 w hwu hwv

theorem AreTwins.symm (h : AreTwins G u v) : AreTwins G v u :=
  ⟨h.ne.symm, fun _ hwv hwu ↦ (h.adj_iff hwu hwv).symm⟩

/-- Swapping a pair of twin vertices defines a graph automorphism of `G`. -/
def twinSwapIso [DecidableEq V] (h : AreTwins G u v) : G ≃g G where
  toEquiv := Equiv.swap u v
  map_rel_iff' {x y} := by
    by_cases hxu : x = u
    · rw [hxu, Equiv.swap_apply_left]
      by_cases hyu : y = u
      · rw [hyu, Equiv.swap_apply_left]; simp
      · by_cases hyv : y = v
        · rw [hyv, Equiv.swap_apply_right]; simp [G.adj_comm]
        · rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]; exact (h.adj_iff hyu hyv).symm
    · by_cases hxv : x = v
      · rw [hxv, Equiv.swap_apply_right]
        by_cases hyu : y = u
        · rw [hyu, Equiv.swap_apply_left]; simp [G.adj_comm]
        · by_cases hyv : y = v
          · rw [hyv, Equiv.swap_apply_right]; simp
          · rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]; exact h.adj_iff hyu hyv
      · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]
        by_cases hyu : y = u
        · rw [hyu, Equiv.swap_apply_left, G.adj_comm x v, G.adj_comm x u]
          exact (h.adj_iff hxu hxv).symm
        · by_cases hyv : y = v
          · rw [hyv, Equiv.swap_apply_right, G.adj_comm x u, G.adj_comm x v]
            exact h.adj_iff hxu hxv
          · rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]

@[simp, grind =] theorem twinSwapIso_apply [DecidableEq V] (h : AreTwins G u v) (x : V) :
    twinSwapIso h x = Equiv.swap u v x := rfl

end TwinBasic

section TwinEigenvalue

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **twin eigenvalue** associated to vertices `u, v`: `-1` if adjacent, `0` otherwise. -/
def twinEigenvalue (u v : V) : ℝ := if G.Adj u v then -1 else 0

theorem twinEigenvalue_def (u v : V) : twinEigenvalue G u v = if G.Adj u v then -1 else 0 := rfl

theorem twinEigenvalue_comm (u v : V) : twinEigenvalue G u v = twinEigenvalue G v u := by
  simp only [twinEigenvalue_def, G.adj_comm]

theorem twinEigenvalue_of_adj {u v : V} (h : G.Adj u v) : twinEigenvalue G u v = -1 := by
  simp [twinEigenvalue_def, h]

theorem twinEigenvalue_of_not_adj {u v : V} (h : ¬ G.Adj u v) : twinEigenvalue G u v = 0 := by
  simp [twinEigenvalue_def, h]

end TwinEigenvalue

section TwinSpectralProps

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma spectralProj_apply_comm (θ : ℝ) (u v : V) :
    G.spectralProj θ u v = G.spectralProj θ v u :=
  congrArg (fun M : Matrix V V ℝ ↦ M v u) (G.spectralProj_transpose θ)

/-- Twin vertices have equal diagonal spectral projection entries. -/
theorem spectralProj_diag_eq_of_areTwins {u v : V} (h : AreTwins G u v) (θ : ℝ) :
    G.spectralProj θ u u = G.spectralProj θ v v := by
  simpa using ((twinSwapIso h).spectralProj_apply θ u u).symm

/-- Twin vertices have identical eigenvalue supports. -/
theorem eigenvalueSupport_eq_of_areTwins {u v : V} (h : AreTwins G u v) :
    G.eigenvalueSupport u = G.eigenvalueSupport v := by
  simpa using ((twinSwapIso h).eigenvalueSupport_apply u).symm

/-- Periodicity at time `τ` transfers between twin vertices. -/
theorem isPeriodicAt_iff_of_areTwins {u v : V} (h : AreTwins G u v) (τ : ℝ) :
    G.IsPeriodicAt u τ ↔ G.IsPeriodicAt v τ := by
  simpa using ((twinSwapIso h).isPeriodicAt_iff u τ).symm

/-- **Monterde (2023, Lemma 1)**: if `u` and `v` are twins in `G`, then `e_u - e_v` is an
eigenvector of `G.adjMatrix ℝ` with eigenvalue `twinEigenvalue G u v`. -/
theorem adjMatrix_mulVec_single_sub_single_of_areTwins {u v : V} (h : AreTwins G u v) :
    G.adjMatrix ℝ *ᵥ (Pi.single u 1 - Pi.single v 1) =
      twinEigenvalue G u v • (Pi.single u 1 - Pi.single v 1) := by
  funext w
  rw [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.mulVec_single_one, Pi.sub_apply,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Matrix.col_apply, Matrix.col_apply]
  by_cases hwu : w = u
  · rw [hwu]; simp [SimpleGraph.adjMatrix_apply, h.ne, twinEigenvalue_def]
    split_ifs <;> ring
  · by_cases hwv : w = v
    · rw [hwv]; simp [SimpleGraph.adjMatrix_apply, h.ne.symm, twinEigenvalue_def, G.adj_comm]
      split_ifs <;> ring
    · have hadj : G.Adj w u ↔ G.Adj w v := by
        rw [G.adj_comm w u, G.adj_comm w v]; exact h.adj_iff hwu hwv
      simp [SimpleGraph.adjMatrix_apply, hwu, hwv, hadj]

/-- For twins `u` and `v`, `E_μ (e_u - e_v) = e_u - e_v` at `μ = twinEigenvalue G u v`. -/
theorem spectralProj_twinEigenvalue_mulVec_single_sub {u v : V} (h : AreTwins G u v) :
    G.spectralProj (twinEigenvalue G u v) *ᵥ Pi.single u 1 -
      G.spectralProj (twinEigenvalue G u v) *ᵥ Pi.single v 1 = Pi.single u 1 - Pi.single v 1 := by
  rw [← Matrix.mulVec_sub]
  exact G.spectralProj_mulVec_eq_self (adjMatrix_mulVec_single_sub_single_of_areTwins h)

/-- Away from `twinEigenvalue G u v`, spectral projections agree on `e_u` and `e_v`. -/
theorem spectralProj_mulVec_single_eq_of_ne_twinEigenvalue {u v : V} (h : AreTwins G u v)
    {θ : ℝ} (hθ : θ ≠ twinEigenvalue G u v) :
    G.spectralProj θ *ᵥ Pi.single u 1 = G.spectralProj θ *ᵥ Pi.single v 1 := by
  have heig := G.spectralProj_mulVec_eq_self (adjMatrix_mulVec_single_sub_single_of_areTwins h)
  have hzero : G.spectralProj θ *ᵥ (Pi.single u 1 - Pi.single v 1) = 0 := by
    calc G.spectralProj θ *ᵥ (Pi.single u 1 - Pi.single v 1)
        = (G.spectralProj θ * G.spectralProj (twinEigenvalue G u v)) *ᵥ
            (Pi.single u 1 - Pi.single v 1) := by rw [← Matrix.mulVec_mulVec, heig]
      _ = 0 := by rw [G.spectralProj_mul_spectralProj_of_ne hθ, Matrix.zero_mulVec]
  rw [Matrix.mulVec_sub] at hzero; exact sub_eq_zero.mp hzero

/-- Away from `twinEigenvalue G u v`, `(E_θ)_{u, u} = (E_θ)_{u, v}` for twins `u, v`. -/
theorem spectralProj_diag_eq_apply_of_ne_twinEigenvalue {u v : V} (h : AreTwins G u v)
    {θ : ℝ} (hθ : θ ≠ twinEigenvalue G u v) :
    G.spectralProj θ u u = G.spectralProj θ u v := by
  simpa [Matrix.mulVec_single_one, Matrix.col_apply] using
    congrFun (spectralProj_mulVec_single_eq_of_ne_twinEigenvalue h hθ) u

/-! ### 4. Monterde Characterizations and Non-Existence Results -/

private lemma neg_one_of_parallel_entries {d a c : ℝ} (hdiff : d - a = 1)
    (h1 : d = c * a) (h2 : a = c * d) : c = -1 := by
  have hfac : (1 + c) * (d - a) = 0 := by linarith
  rw [hdiff, mul_one] at hfac; linarith

/-- **Monterde (2022, Corollary 3.8)**: twin vertices are parallel if and only if they are
strongly cospectral. -/
theorem areParallelVertices_iff_areStronglyCospectral_of_areTwins {u v : V} (h : AreTwins G u v) :
    AreParallelVertices G u v ↔ G.AreStronglyCospectral u v := by
  refine ⟨fun hp ↦ (G.areStronglyCospectral_def u v).mpr fun θ ↦ ?_,
    areParallelVertices_of_areStronglyCospectral⟩
  by_cases hθ : θ = twinEigenvalue G u v
  · subst hθ; set μ := twinEigenvalue G u v
    have hdiff_u : G.spectralProj μ u u - G.spectralProj μ u v = 1 := by
      simpa [Matrix.mulVec_single_one, Matrix.col_apply, h.ne] using
        congrFun (spectralProj_twinEigenvalue_mulVec_single_sub h) u
    have hdiag := spectralProj_diag_eq_of_areTwins h μ
    have hsym := spectralProj_apply_comm (G := G) μ v u
    rcases hp μ with ⟨c, hc⟩ | ⟨c, hc⟩
    · have h1 : G.spectralProj μ u u = c * G.spectralProj μ u v := by
        simpa [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun hc u
      have h2 : G.spectralProj μ v u = c * G.spectralProj μ v v := by
        simpa [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun hc v
      have hc_eq := neg_one_of_parallel_entries hdiff_u h1 (by rwa [hsym, ← hdiag] at h2)
      exact Or.inr (by simpa [hc_eq] using hc)
    · have h1 : G.spectralProj μ u v = c * G.spectralProj μ u u := by
        simpa [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun hc u
      have h2 : G.spectralProj μ v v = c * G.spectralProj μ v u := by
        simpa [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun hc v
      have hc_eq := neg_one_of_parallel_entries hdiff_u (by rwa [hsym, ← hdiag] at h2) h1
      rw [hc_eq, neg_one_smul] at hc
      exact Or.inr (neg_eq_iff_eq_neg.mp hc.symm)
  · exact Or.inl (spectralProj_mulVec_single_eq_of_ne_twinEigenvalue h hθ)

/-- **Monterde (2023, Lemma 4)**: twin vertices admitting proper fractional revival are strongly
cospectral. -/
theorem areStronglyCospectral_of_areTwins_of_hasProperFractionalRevival {u v : V}
    (h : AreTwins G u v) (hfr : HasProperFractionalRevival G u v) :
    G.AreStronglyCospectral u v :=
  (areParallelVertices_iff_areStronglyCospectral_of_areTwins h).mp
    (areParallelVertices_of_hasProperFractionalRevival hfr)

/-- **Monterde (2022, Theorem 3.4, part 1)**: for strongly cospectral twins `u, v`, the spectral
projection at `twinEigenvalue G u v` maps `e_u` to `(1 / 2) • (e_u - e_v)`. -/
theorem spectralProj_twinEigenvalue_mulVec_single {u v : V} (h : AreTwins G u v)
    (hsc : G.AreStronglyCospectral u v) :
    G.spectralProj (twinEigenvalue G u v) *ᵥ Pi.single u 1 =
      (1 / 2 : ℝ) • (Pi.single u 1 - Pi.single v 1) := by
  have hdiff := spectralProj_twinEigenvalue_mulVec_single_sub h
  rcases (G.areStronglyCospectral_def u v).mp hsc (twinEigenvalue G u v) with hpos | hneg
  · exfalso; rw [hpos, sub_self] at hdiff
    have hdiff_u := congrFun hdiff u
    simp [h.ne] at hdiff_u
  · have hneg' : G.spectralProj (twinEigenvalue G u v) *ᵥ Pi.single v 1 =
        -(G.spectralProj (twinEigenvalue G u v) *ᵥ Pi.single u 1) :=
      neg_eq_iff_eq_neg.mp hneg.symm
    rw [hneg', sub_neg_eq_add, ← two_smul ℝ] at hdiff
    calc G.spectralProj (twinEigenvalue G u v) *ᵥ Pi.single u 1
        = (1 / 2 : ℝ) • ((2 : ℝ) • (G.spectralProj (twinEigenvalue G u v) *ᵥ Pi.single u 1)) := by
          rw [smul_smul]; norm_num
      _ = (1 / 2 : ℝ) • (Pi.single u 1 - Pi.single v 1) := by rw [hdiff]

/-- Diagonal spectral weight `1 / 2` at `twinEigenvalue G u v` for strongly cospectral twins. -/
theorem spectralProj_twinEigenvalue_diag {u v : V} (h : AreTwins G u v)
    (hsc : G.AreStronglyCospectral u v) :
    G.spectralProj (twinEigenvalue G u v) u u = 1 / 2 := by
  simpa [Matrix.mulVec_single_one, Matrix.col_apply, h.ne] using
    congrFun (spectralProj_twinEigenvalue_mulVec_single h hsc) u

/-- Off-diagonal spectral weight `-1 / 2` at `twinEigenvalue G u v` for strongly cospectral
twins. -/
theorem spectralProj_twinEigenvalue_apply {u v : V} (h : AreTwins G u v)
    (hsc : G.AreStronglyCospectral u v) :
    G.spectralProj (twinEigenvalue G u v) u v = -(1 / 2) := by
  simpa [Matrix.mulVec_single_one, Matrix.col_apply, h.ne.symm,
    spectralProj_apply_comm (G := G) (twinEigenvalue G u v) v u] using
    congrFun (spectralProj_twinEigenvalue_mulVec_single h hsc) v

/-- For strongly cospectral twins `u, v`, `Φ⁻_{u, v} = {twinEigenvalue G u v}`. -/
theorem strongCospectralMinusSupport_eq_singleton_twinEigenvalue {u v : V} (h : AreTwins G u v)
    (hsc : G.AreStronglyCospectral u v) :
    strongCospectralMinusSupport G u v = {twinEigenvalue G u v} := by
  ext θ; rw [mem_strongCospectralMinusSupport_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hmem, hneg⟩; by_contra hne
    have heq := spectralProj_mulVec_single_eq_of_ne_twinEigenvalue h hne
    have hzero : G.spectralProj θ *ᵥ Pi.single u 1 = 0 := funext fun w ↦ by
      have hw := congrFun (heq.symm.trans hneg) w
      have hvw : G.spectralProj θ w v = G.spectralProj θ w u := by
        simpa [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun heq.symm w
      simp only [Pi.neg_apply, Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply] at hw ⊢
      linarith
    exact (G.mem_eigenvalueSupport_iff u θ).mp hmem hzero
  · rintro rfl
    refine ⟨(G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero u _).mpr ?_, funext fun w ↦ ?_⟩
    · rw [spectralProj_twinEigenvalue_diag h hsc]; norm_num
    · have hw1 := congrFun (spectralProj_twinEigenvalue_mulVec_single_sub h) w
      have hw2 := congrFun (spectralProj_twinEigenvalue_mulVec_single h hsc) w
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply] at hw1 hw2 ⊢; linarith

/-- For strongly cospectral twins `u, v`, `Φ⁺_{u, v} = σ_u \ {twinEigenvalue G u v}`. -/
theorem strongCospectralPlusSupport_eq_erase_twinEigenvalue {u v : V} (h : AreTwins G u v)
    (hsc : G.AreStronglyCospectral u v) :
    strongCospectralPlusSupport G u v =
      (G.eigenvalueSupport u).erase (twinEigenvalue G u v) := by
  have hunion := strongCospectralPlusSupport_union_minusSupport hsc
  have hdisj := strongCospectralPlusSupport_disjoint_minusSupport (G := G) u v
  rw [strongCospectralMinusSupport_eq_singleton_twinEigenvalue h hsc] at hunion hdisj
  ext θ
  have hmem := Finset.ext_iff.mp hunion θ
  simp only [Finset.mem_union, Finset.mem_singleton] at hmem
  rw [Finset.mem_erase]
  exact ⟨fun hp ↦ ⟨fun heq ↦ (Finset.disjoint_left.mp hdisj hp) (Finset.mem_singleton.mpr heq),
    hmem.mp (Or.inl hp)⟩, fun ⟨hne, hsupp⟩ ↦ (hmem.mpr hsupp).resolve_right hne⟩

/-- For strongly cospectral twins `u, v`, the diagonal weights over `Φ⁺_{u, v}` sum to `1 / 2`. -/
theorem sum_spectralProj_strongCospectralPlusSupport_diag {u v : V} (h : AreTwins G u v)
    (hsc : G.AreStronglyCospectral u v) :
    ∑ θ ∈ strongCospectralPlusSupport G u v, G.spectralProj θ u u = 1 / 2 := by
  have hmem : twinEigenvalue G u v ∈ G.eigenvalueSupport u := by
    rw [G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero,
      spectralProj_twinEigenvalue_diag h hsc]; norm_num
  have hsplit := Finset.add_sum_erase (G.eigenvalueSupport u) (fun θ ↦ G.spectralProj θ u u) hmem
  rw [G.sum_spectralProj_eigenvalueSupport_diag u, spectralProj_twinEigenvalue_diag h hsc,
    ← strongCospectralPlusSupport_eq_erase_twinEigenvalue h hsc] at hsplit
  linarith

/-- For strongly cospectral twins `u, v`, `Φ⁺_{u, v}` is nonempty. -/
theorem strongCospectralPlusSupport_nonempty {u v : V} (h : AreTwins G u v)
    (hsc : G.AreStronglyCospectral u v) : (strongCospectralPlusSupport G u v).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hsum := sum_spectralProj_strongCospectralPlusSupport_diag h hsc
  rw [hempty, Finset.sum_empty] at hsum; norm_num at hsum

private lemma exists_adj_of_walk_exit {W : Type*} {H : SimpleGraph W} {a b : W} :
    ∀ {x y : W}, H.Walk x y → (x = a ∨ x = b) → y ≠ a → y ≠ b →
      ∃ z : W, z ≠ a ∧ z ≠ b ∧ (H.Adj z a ∨ H.Adj z b)
  | _, _, .nil, hx, hya, hyb => by rcases hx with rfl | rfl <;> contradiction
  | _, _, .cons hadj p, hx, hya, hyb => by
    rename_i v'
    by_cases hva : v' = a
    · exact exists_adj_of_walk_exit p (Or.inl hva) hya hyb
    · by_cases hvb : v' = b
      · exact exists_adj_of_walk_exit p (Or.inr hvb) hya hyb
      · exact ⟨v', hva, hvb,
          hx.elim (fun h ↦ Or.inl (h ▸ hadj.symm)) (fun h ↦ Or.inr (h ▸ hadj.symm))⟩

/-- **Monterde (2022, Theorem 3.4, part 2)**: if `G` is connected with at least `3` vertices and
`u, v` are strongly cospectral twins, then `|Φ⁺_{u, v}| ≥ 2`. -/
theorem two_le_card_strongCospectralPlusSupport {u v : V} (hconn : G.Connected)
    (hcard : 3 ≤ Fintype.card V) (h : AreTwins G u v) (hsc : G.AreStronglyCospectral u v) :
    2 ≤ (strongCospectralPlusSupport G u v).card := by
  by_contra hlt
  have hcard1 : (strongCospectralPlusSupport G u v).card = 1 := by
    have := Finset.Nonempty.card_pos (strongCospectralPlusSupport_nonempty h hsc); omega
  obtain ⟨μ₁, hsing⟩ := Finset.card_eq_one.mp hcard1
  have hμ_mem : twinEigenvalue G u v ∈ G.eigenvalueSupport u := by
    rw [G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero,
      spectralProj_twinEigenvalue_diag h hsc]; norm_num
  have hμ₁_ne : μ₁ ≠ twinEigenvalue G u v := by
    have hmem : μ₁ ∈ strongCospectralPlusSupport G u v := by rw [hsing]; simp
    rw [strongCospectralPlusSupport_eq_erase_twinEigenvalue h hsc, Finset.mem_erase] at hmem
    exact hmem.1
  have hsupp_eq : G.eigenvalueSupport u = {twinEigenvalue G u v, μ₁} := by
    have heq := strongCospectralPlusSupport_eq_erase_twinEigenvalue h hsc
    rw [hsing] at heq
    have hins := Finset.insert_erase hμ_mem; rw [← heq] at hins; exact hins.symm
  have hsum := G.sum_spectralProj_eigenvalueSupport_mulVec_single u
  rw [hsupp_eq, Finset.sum_pair hμ₁_ne.symm,
    spectralProj_twinEigenvalue_mulVec_single h hsc] at hsum
  have hproj_μ₁ : G.spectralProj μ₁ *ᵥ Pi.single u 1 =
      (1 / 2 : ℝ) • (Pi.single u 1 + Pi.single v 1) := funext fun w ↦ by
    have hw := congrFun hsum w
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hw ⊢; linarith
  have heig : G.adjMatrix ℝ *ᵥ (Pi.single u 1 + Pi.single v 1) =
      μ₁ • (Pi.single u 1 + Pi.single v 1) := by
    have hsp := G.spectralProj_mulVec_eq_smul μ₁ (Pi.single u 1)
    rw [hproj_μ₁, Matrix.mulVec_smul, smul_comm] at hsp
    funext w; have hw := congrFun hsp w; simp only [Pi.smul_apply, smul_eq_mul] at hw ⊢; linarith
  have hno_adj : ∀ x : V, x ≠ u → x ≠ v → ¬ G.Adj x u ∧ ¬ G.Adj x v := fun x hxu hxv ↦ by
    have hx := congrFun heig x
    simp only [Matrix.mulVec_add, Matrix.mulVec_single_one, Pi.add_apply, Matrix.col_apply,
      SimpleGraph.adjMatrix_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hxu,
      Pi.single_eq_of_ne hxv, add_zero, mul_zero] at hx
    split_ifs at hx <;> simp_all
  have hsub : ({u, v} : Finset V).card < Fintype.card V :=
    lt_of_le_of_lt Finset.card_le_two (by omega)
  obtain ⟨w, hw⟩ : ∃ w : V, w ∉ ({u, v} : Finset V) := by
    by_contra hall; push Not at hall
    have hle := Finset.card_le_card (fun x _ ↦ hall x : Finset.univ ⊆ ({u, v} : Finset V))
    rw [Finset.card_univ] at hle; omega
  obtain ⟨p⟩ := hconn.preconnected u w
  obtain ⟨x, hxu, hxv, hax⟩ := exists_adj_of_walk_exit (a := u) (b := v) p (Or.inl rfl)
    (fun he ↦ hw (by simp [he])) (fun he ↦ hw (by simp [he]))
  exact hax.elim (hno_adj x hxu hxv).1 (hno_adj x hxu hxv).2

/-- **Monterde (2022, Corollary 3.10)**: in any twin set of size at least `3`, no two distinct
vertices are parallel. -/
theorem not_areParallelVertices_of_twinSet {T : Finset V} (hcard : 3 ≤ T.card)
    (hT : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → AreTwins G x y) {u v : V}
    (hu : u ∈ T) (hv : v ∈ T) (hne : u ≠ v) : ¬ AreParallelVertices G u v := by
  intro hp
  have huv := hT u hu v hv hne
  have hsc := (areParallelVertices_iff_areStronglyCospectral_of_areTwins huv).mp hp
  have hcard_pair : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
  obtain ⟨w, hwT, hwn⟩ : ∃ w ∈ T, w ∉ ({u, v} : Finset V) := by
    by_contra hall; push Not at hall
    have := Finset.card_le_card (fun x hx ↦ hall x hx : T ⊆ {u, v}); omega
  have hwu : w ≠ u := fun he ↦ hwn (by simp [he])
  have hwv : w ≠ v := fun he ↦ hwn (by simp [he])
  have huw := hT u hu w hwT hwu.symm
  have hvw := hT v hv w hwT hwv.symm
  have heig_eq : twinEigenvalue G u w = twinEigenvalue G u v := by
    simp only [twinEigenvalue_def]
    have hadj : G.Adj u w ↔ G.Adj u v := by
      rw [G.adj_comm u w, G.adj_comm u v]; exact (hvw.adj_iff hne hwu.symm).symm
    simp [hadj]
  set μ := twinEigenvalue G u v
  have hwu_entry : G.spectralProj μ w u = 0 := by
    simpa [Matrix.mulVec_single_one, Matrix.col_apply, hwu, hwv] using
      congrFun (spectralProj_twinEigenvalue_mulVec_single huv hsc) w
  have hww_entry : G.spectralProj μ w w = 1 / 2 := by
    rw [← spectralProj_diag_eq_of_areTwins huw μ, spectralProj_twinEigenvalue_diag huv hsc]
  have hsub := spectralProj_twinEigenvalue_mulVec_single_sub huw
  rw [heig_eq] at hsub
  have hw_sub := congrFun hsub w
  simp only [Pi.sub_apply, Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_eq_of_ne hwu,
    Pi.single_eq_same, zero_sub] at hw_sub
  rw [hwu_entry, hww_entry] at hw_sub; norm_num at hw_sub

/-- In any twin set of size at least `3`, no two distinct vertices are strongly cospectral. -/
theorem not_areStronglyCospectral_of_twinSet {T : Finset V} (hcard : 3 ≤ T.card)
    (hT : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → AreTwins G x y) {u v : V}
    (hu : u ∈ T) (hv : v ∈ T) (hne : u ≠ v) : ¬ G.AreStronglyCospectral u v :=
  fun hsc ↦ not_areParallelVertices_of_twinSet hcard hT hu hv hne
    (areParallelVertices_of_areStronglyCospectral hsc)

/-- **Monterde (2023, Corollary 2, part 1)**: in any twin set of size at least `3`, no two distinct
vertices exhibit proper fractional revival. -/
theorem not_hasProperFractionalRevival_of_twinSet {T : Finset V} (hcard : 3 ≤ T.card)
    (hT : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → AreTwins G x y) {u v : V}
    (hu : u ∈ T) (hv : v ∈ T) (hne : u ≠ v) : ¬ HasProperFractionalRevival G u v :=
  fun hfr ↦ not_areParallelVertices_of_twinSet hcard hT hu hv hne
    (areParallelVertices_of_hasProperFractionalRevival hfr)

/-- **Monterde (2023, Corollary 2, part 2)**: if `u` has a twin `v`, then `u` cannot exhibit
proper fractional revival with any vertex `w ∉ {u, v}`. -/
theorem not_hasProperFractionalRevival_of_areTwins_notMem {u v w : V} (h : AreTwins G u v)
    (hw : w ∉ ({u, v} : Set V)) : ¬ HasProperFractionalRevival G u w := by
  intro ⟨α, β, τ, ⟨huw, _, huu, h_uw, hsum⟩, hβ⟩
  have hwu : w ≠ u := fun he ↦ hw (by simp [he])
  have hwv : w ≠ v := fun he ↦ hw (by simp [he])
  have hcol_u : ∀ x : V, x ≠ u → x ≠ w → G.quantumWalk τ x u = 0 := fun x hxu hxw ↦ by
    rw [G.quantumWalk_apply_comm τ x u]
    exact quantumWalk_apply_eq_zero_of_norm_sq_add_sq huw (by rwa [huu, h_uw]) hxu hxw
  have h_uv : G.quantumWalk τ u v = 0 := by
    rw [G.quantumWalk_apply_comm τ u v]; exact hcol_u v h.ne.symm hwv.symm
  have h_wv : G.quantumWalk τ w v = β := by
    have hiso := (twinSwapIso h).quantumWalk_apply τ w u
    simp only [twinSwapIso_apply, Equiv.swap_apply_of_ne_of_ne hwu hwv,
      Equiv.swap_apply_left] at hiso
    rw [hiso, G.quantumWalk_apply_comm τ w u, h_uw]
  have hunit := congrArg (fun M : Matrix V V ℂ ↦ M u v) (G.quantumWalk_conjTranspose_mul τ)
  rw [Matrix.one_apply_ne h.ne, Matrix.mul_apply] at hunit
  have hsingle : star (G.quantumWalk τ w u) * G.quantumWalk τ w v = 0 := by
    rw [← hunit]; symm
    refine Finset.sum_eq_single w (fun x _ hxw ↦ ?_) (fun hwmem ↦ absurd (Finset.mem_univ w) hwmem)
    by_cases hxu : x = u
    · subst hxu; simp [Matrix.conjTranspose_apply, h_uv]
    · simp [Matrix.conjTranspose_apply, hcol_u x hxu hxw]
  rw [G.quantumWalk_apply_comm τ w u, h_uw, h_wv] at hsingle
  have hnorm_sq : ((‖β‖ ^ 2 : ℝ) : ℂ) = 0 := by
    simpa [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] using hsingle
  exact hβ (norm_eq_zero.mp (sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp hnorm_sq)))

/-! ### 5. Phase Alignment and Chan Trigonometric Amplitudes -/

private lemma norm_exp_I_mul_mul (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  rw [show Complex.I * (a : ℂ) * (b : ℂ) = ((a * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma star_mul_self_of_norm_eq_one {z : ℂ} (hn : ‖z‖ = 1) : star z * z = 1 := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num

private lemma quantumWalk_twin_split {u v : V} (h : AreTwins G u v)
    (hsc : G.AreStronglyCospectral u v) (τ : ℝ) :
    let P := ∑ θ ∈ strongCospectralPlusSupport G u v,
      Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) * (G.spectralProj θ u u : ℂ)
    G.quantumWalk τ u u =
        (1 / 2 : ℂ) * Complex.exp (Complex.I * (τ : ℂ) * (twinEigenvalue G u v : ℂ)) + P ∧
      G.quantumWalk τ u v =
        -(1 / 2 : ℂ) * Complex.exp (Complex.I * (τ : ℂ) * (twinEigenvalue G u v : ℂ)) + P := by
  intro P; set μ := twinEigenvalue G u v
  have hμ_mem : μ ∈ G.eigenvalueSupport u := by
    rw [G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero,
      spectralProj_twinEigenvalue_diag h hsc]
    norm_num
  have hsplit_uu := Finset.add_sum_erase (G.eigenvalueSupport u)
    (fun θ ↦ Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) * (G.spectralProj θ u u : ℂ)) hμ_mem
  have hsplit_uv := Finset.add_sum_erase (G.eigenvalueSupport u)
    (fun θ ↦ Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) * (G.spectralProj θ u v : ℂ)) hμ_mem
  rw [← strongCospectralPlusSupport_eq_erase_twinEigenvalue h hsc] at hsplit_uu hsplit_uv
  have huu_sum := G.quantumWalk_apply_eq_sum_eigenvalueSupport τ u u
  have huv_sum := G.quantumWalk_apply_eq_sum_eigenvalueSupport τ u v
  rw [← hsplit_uu, spectralProj_twinEigenvalue_diag h hsc] at huu_sum
  have huv_plus : ∑ θ ∈ strongCospectralPlusSupport G u v,
      Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) * (G.spectralProj θ u v : ℂ) = P :=
    Finset.sum_congr rfl fun θ hθ ↦ by
      rw [strongCospectralPlusSupport_eq_erase_twinEigenvalue h hsc, Finset.mem_erase] at hθ
      rw [spectralProj_diag_eq_apply_of_ne_twinEigenvalue h hθ.1]
  rw [← hsplit_uv, huv_plus, spectralProj_twinEigenvalue_apply h hsc] at huv_sum
  refine ⟨?_, ?_⟩ <;> push_cast at huu_sum huv_sum <;>
    first | (rw [huu_sum]; ring) | (rw [huv_sum]; ring)

private lemma sum_exp_mul_spectralProj_eq {u v : V} (h : AreTwins G u v)
    (hsc : G.AreStronglyCospectral u v) {τ μ₁ : ℝ}
    (halign : ∀ θ ∈ strongCospectralPlusSupport G u v,
      Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) = Complex.exp (Complex.I * (τ : ℂ) * (μ₁ : ℂ))) :
    ∑ θ ∈ strongCospectralPlusSupport G u v,
      Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) * (G.spectralProj θ u u : ℂ) =
        (1 / 2 : ℂ) * Complex.exp (Complex.I * (τ : ℂ) * (μ₁ : ℂ)) := by
  calc ∑ θ ∈ strongCospectralPlusSupport G u v,
        Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) * (G.spectralProj θ u u : ℂ)
      = ∑ θ ∈ strongCospectralPlusSupport G u v,
          Complex.exp (Complex.I * (τ : ℂ) * (μ₁ : ℂ)) * (G.spectralProj θ u u : ℂ) :=
        Finset.sum_congr rfl fun θ hθ ↦ by rw [halign θ hθ]
    _ = Complex.exp (Complex.I * (τ : ℂ) * (μ₁ : ℂ)) *
          ∑ θ ∈ strongCospectralPlusSupport G u v, (G.spectralProj θ u u : ℂ) := by
        rw [Finset.mul_sum]
    _ = (1 / 2 : ℂ) * Complex.exp (Complex.I * (τ : ℂ) * (μ₁ : ℂ)) := by
        rw [← Complex.ofReal_sum, sum_spectralProj_strongCospectralPlusSupport_diag h hsc]
        push_cast; ring

/-- Phase-alignment characterization of fractional revival between strongly cospectral twins. -/
theorem hasFractionalRevivalBetweenAt_iff_forall_exp_eq {u v : V} (h : AreTwins G u v)
    (hsc : G.AreStronglyCospectral u v) {τ : ℝ} (hτ : 0 < τ) :
    HasFractionalRevivalBetweenAt G u v τ ↔
      ∀ θ ∈ strongCospectralPlusSupport G u v, ∀ η ∈ strongCospectralPlusSupport G u v,
        Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) =
          Complex.exp (Complex.I * (τ : ℂ) * (η : ℂ)) := by
  rw [hasFractionalRevivalBetweenAt_iff_norm_sq]
  set S := strongCospectralPlusSupport G u v
  set μ := twinEigenvalue G u v
  set z₁ : ℂ := (1 / 2 : ℂ) * Complex.exp (Complex.I * (τ : ℂ) * (μ : ℂ))
  set P : ℂ := ∑ θ ∈ S, Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) * (G.spectralProj θ u u : ℂ)
  obtain ⟨huu, huv⟩ := quantumWalk_twin_split h hsc τ
  have hz₁_norm : ‖z₁‖ = 1 / 2 := by rw [norm_mul, norm_exp_I_mul_mul, mul_one]; norm_num
  have hpara : ‖G.quantumWalk τ u u‖ ^ 2 + ‖G.quantumWalk τ u v‖ ^ 2 = 2 * ‖P‖ ^ 2 + 1 / 2 := by
    rw [huu, huv,
      show -(1 / 2 : ℂ) * Complex.exp (Complex.I * (τ : ℂ) * (μ : ℂ)) + P = P - z₁ by ring,
      show (1 / 2 : ℂ) * Complex.exp (Complex.I * (τ : ℂ) * (μ : ℂ)) + P = P + z₁ by ring]
    have hid := parallelogram_law_with_norm ℝ P z₁; rw [hz₁_norm] at hid; linarith
  have hw_sum := sum_spectralProj_strongCospectralPlusSupport_diag h hsc
  constructor
  · rintro ⟨_, _, hsum⟩
    have hP_norm : ‖P‖ = 1 / 2 := by rw [hpara] at hsum; nlinarith [norm_nonneg P]
    set z₀ : ℂ := (2 : ℂ) * P
    have hz₀_norm : ‖z₀‖ = 1 := by rw [norm_mul, hP_norm]; norm_num
    have hprod : star z₀ * P = (1 / 2 : ℂ) := by
      linear_combination (1 / 2 : ℂ) * star_mul_self_of_norm_eq_one hz₀_norm
    have hre := congrArg Complex.re (show ∑ θ ∈ S, (G.spectralProj θ u u : ℂ) *
        (star z₀ * Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ))) = star z₀ * P by
      simp only [P, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [hprod, Complex.re_sum] at hre
    have hre_sum : ∑ θ ∈ S, G.spectralProj θ u u *
        (1 - (star z₀ * Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ))).re) = 0 := by
      simp_rw [mul_sub, mul_one]
      rw [Finset.sum_sub_distrib, hw_sum]
      have hre' : ∑ θ ∈ S, G.spectralProj θ u u *
          (star z₀ * Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ))).re = 1 / 2 := by
        simpa [Complex.mul_re] using hre
      rw [hre']; norm_num
    have hexp_n (θ : ℝ) : ‖star z₀ * Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ))‖ = 1 := by
      rw [norm_mul, norm_star, hz₀_norm, one_mul, norm_exp_I_mul_mul]
    have hnonneg : ∀ θ ∈ S, 0 ≤ G.spectralProj θ u u *
        (1 - (star z₀ * Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ))).re) := fun θ _ ↦
      mul_nonneg (G.spectralProj_diag_nonneg θ u)
        (sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (hexp_n θ)))
    have hall_eq : ∀ θ ∈ S, Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) = z₀ := fun θ hθ ↦ by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hre_sum θ hθ
      have hsupp : θ ∈ G.eigenvalueSupport u := by
        have hmem := hθ; dsimp only [S] at hmem
        rw [strongCospectralPlusSupport_eq_erase_twinEigenvalue h hsc, Finset.mem_erase] at hmem
        exact hmem.2
      have hre1 : (star z₀ * Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ))).re = 1 := by
        linarith [(mul_eq_zero.mp h0).resolve_left
          ((G.mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero u θ).mp hsupp)]
      have hsq : (star z₀ * Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ))).re ^ 2 +
          (star z₀ * Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ))).im ^ 2 = 1 := by
        have hns :=
          Complex.normSq_eq_norm_sq (star z₀ * Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)))
        rw [Complex.normSq_apply, ← sq, ← sq, hexp_n θ, one_pow] at hns; exact hns
      have hone : star z₀ * Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) = 1 :=
        Complex.ext hre1 (sq_eq_zero_iff.mp (by rw [hre1, one_pow] at hsq; linarith))
      have hz_mul : z₀ * star z₀ = 1 := by
        rw [mul_comm]; exact star_mul_self_of_norm_eq_one hz₀_norm
      calc Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ))
          = (z₀ * star z₀) * Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) := by rw [hz_mul, one_mul]
        _ = z₀ * (star z₀ * Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ))) := by ring
        _ = z₀ := by rw [hone, mul_one]
    exact fun θ hθ η hη ↦ by rw [hall_eq θ hθ, hall_eq η hη]
  · intro halign
    obtain ⟨μ₁, hμ₁⟩ := strongCospectralPlusSupport_nonempty h hsc
    have hP_eq := sum_exp_mul_spectralProj_eq h hsc (fun θ hθ ↦ halign θ hθ μ₁ hμ₁)
    have hP_norm : ‖P‖ = 1 / 2 := by
      dsimp only [S, P] at hP_eq ⊢; rw [hP_eq, norm_mul, norm_exp_I_mul_mul, mul_one]; norm_num
    exact ⟨h.ne, hτ, by rw [hpara, hP_norm]; norm_num⟩

/-- **Chan et al. (2019, Proposition 5.1)**: when all phases in `Φ⁺_{u, v}` align with `μ₁`,
the quantum walk amplitudes take the trigonometric form `exp (i ζ) cos γ` and
`i exp (i ζ) sin γ` for `ζ = τ (μ₁ + μ) / 2` and `γ = τ (μ₁ - μ) / 2`. -/
theorem quantumWalk_apply_eq_cos_sin_of_areTwins {u v : V} (h : AreTwins G u v)
    (hsc : G.AreStronglyCospectral u v) {τ μ₁ : ℝ}
    (halign : ∀ θ ∈ strongCospectralPlusSupport G u v,
      Complex.exp (Complex.I * (τ : ℂ) * (θ : ℂ)) = Complex.exp (Complex.I * (τ : ℂ) * (μ₁ : ℂ))) :
    let ζ := τ * (μ₁ + twinEigenvalue G u v) / 2
    let γ := τ * (μ₁ - twinEigenvalue G u v) / 2
    G.quantumWalk τ u u = Complex.exp (Complex.I * (ζ : ℂ)) * (Real.cos γ : ℂ) ∧
      G.quantumWalk τ u v = Complex.I * Complex.exp (Complex.I * (ζ : ℂ)) * (Real.sin γ : ℂ) := by
  intro ζ γ; set μ := twinEigenvalue G u v
  obtain ⟨huu, huv⟩ := quantumWalk_twin_split h hsc τ
  rw [sum_exp_mul_spectralProj_eq h hsc halign] at huu huv
  have hcos : (Real.cos γ : ℂ) =
      (Complex.exp (Complex.I * (γ : ℂ)) + Complex.exp (-(Complex.I * (γ : ℂ)))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]; simp [mul_comm]
  have hsin : Complex.I * (Real.sin γ : ℂ) =
      (Complex.exp (Complex.I * (γ : ℂ)) - Complex.exp (-(Complex.I * (γ : ℂ)))) / 2 := by
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : (γ : ℂ) * Complex.I = Complex.I * (γ : ℂ) := mul_comm _ _
    have h2 : -(γ : ℂ) * Complex.I = -(Complex.I * (γ : ℂ)) := by ring
    rw [h1, h2]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination
      ((Complex.exp (-(Complex.I * (γ : ℂ))) - Complex.exp (Complex.I * (γ : ℂ))) / 2) * hI2
  have hexp₁ : Complex.exp (Complex.I * (τ : ℂ) * (μ₁ : ℂ)) =
      Complex.exp (Complex.I * (ζ : ℂ)) * Complex.exp (Complex.I * (γ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; simp only [ζ, γ]; push_cast; ring
  have hexp₂ : Complex.exp (Complex.I * (τ : ℂ) * (μ : ℂ)) =
      Complex.exp (Complex.I * (ζ : ℂ)) * Complex.exp (-(Complex.I * (γ : ℂ))) := by
    rw [← Complex.exp_add]; congr 1; simp only [ζ, γ, μ]; push_cast; ring
  exact ⟨by rw [huu, hexp₁, hexp₂, hcos]; ring,
    by rw [huv, hexp₁, hexp₂, mul_right_comm Complex.I, hsin]; ring⟩

end TwinSpectralProps

end Papers.arxiv_2605_00518
