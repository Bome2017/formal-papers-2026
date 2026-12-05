/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Ariela Briani, Hitoshi
   Ishii, "Fully nonlinear elliptic PDEs in thin domains with oblique-Dirichlet mixed boundary
   conditions", arXiv:2604.05578v1, https://arxiv.org/abs/2604.05578v1, DOI:
   https://doi.org/10.3934/dcds.2026137. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_05578.LimitRegularity

/-!
# Homogeneous Limit Operator, Subadditivity, Ellipticity, and Continuity

Formalizes the homogeneous limit operator `G^0_{λμ}` and its joint supremum `G^{0,sup}`,
degenerate ellipticity (`TauCeti.PDE.IsDegenerateElliptic`), monotonicity in `r`, the subadditivity
inequality `\eqref{additive}`, and quantitative joint continuity of `limitBellmanIsaacsOp` from
Section 7.1 of `arXiv:2604.05578`.

## Main declarations

* `Papers.«arxiv-2604.05578».limitBellmanIsaacsOpHomTerm`,
  `Papers.«arxiv-2604.05578».limitBellmanIsaacsOpHom`,
  `Papers.«arxiv-2604.05578».limitBellmanIsaacsOpSupZero`: homogeneous limit operator `G^0_{λμ}`
  and supremum `G^{0,sup}`.
* `Papers.«arxiv-2604.05578».abs_limitBellmanIsaacsOpTerm_le`,
  `Papers.«arxiv-2604.05578».bddAbove_limitBellmanIsaacsOpTerm_range`,
  `Papers.«arxiv-2604.05578».bddBelow_limitBellmanIsaacsOp_outer_range`,
  `Papers.«arxiv-2604.05578».bddAbove_limitBellmanIsaacsOpHom_range`: uniform bounds for
  `limitBellmanIsaacsOp` and `limitBellmanIsaacsOpHom`.
* `Papers.«arxiv-2604.05578».limitBellmanIsaacsOp_antitone_op`,
  `Papers.«arxiv-2604.05578».isDegenerateElliptic_limitBellmanIsaacsOp`,
  `Papers.«arxiv-2604.05578».limitBellmanIsaacsOp_mono_r`,
  `Papers.«arxiv-2604.05578».limitBellmanIsaacsOp_sub_le`,
  `Papers.«arxiv-2604.05578».abs_limitBellmanIsaacsOp_sub_le`,
  `Papers.«arxiv-2604.05578».continuousOn_limitBellmanIsaacsOp`: ellipticity, monotonicity,
  `\eqref{additive}`, and continuity of `limitBellmanIsaacsOp`.

## Source correspondence

Corresponds to `Ver20bliqueDirchletJanuary2026DCDS.tex`
(`arXiv:2604.05578v1`), Section 7.1 (`\eqref{additive}`).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_05578

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient Matrix MatrixOrder Matrix.Norms.Frobenius RealInnerProductSpace

section HomogeneousLimitOperator

/-- Single homogeneous limit Bellman–Isaacs term
`G^0_{λμ}(x, r, p, X) = -tr(\tilde A_{λμ}(x) X) - ⟨\tilde b_{λμ}(x), p⟩ + \tilde c_{λμ}(x) r`. -/
def limitBellmanIsaacsOpHomTerm {N k : ℕ} (σtilde : Matrix (Fin k) (Fin N) ℝ)
    (btilde : SpatialVec N) (ctilde : ℝ)
    (r : ℝ) (p : SpatialVec N) (X : SpatialVec N →L[ℝ] SpatialVec N) : ℝ :=
  -matrixTraceSpatialOp (σtildeᵀ * σtilde) X - ⟪btilde, p⟫_ℝ + ctilde * r

/-- Unfolding equality for `limitBellmanIsaacsOpHomTerm`. -/
theorem limitBellmanIsaacsOpHomTerm_def {N k : ℕ} (σtilde : Matrix (Fin k) (Fin N) ℝ)
    (btilde : SpatialVec N) (ctilde : ℝ)
    (r : ℝ) (p : SpatialVec N) (X : SpatialVec N →L[ℝ] SpatialVec N) :
    limitBellmanIsaacsOpHomTerm σtilde btilde ctilde r p X =
      -matrixTraceSpatialOp (σtildeᵀ * σtilde) X - ⟪btilde, p⟫_ℝ + ctilde * r := by
  rw [limitBellmanIsaacsOpHomTerm]

@[simp, grind =]
theorem limitBellmanIsaacsOpHomTerm_apply {N k : ℕ} (σtilde : Matrix (Fin k) (Fin N) ℝ)
    (btilde : SpatialVec N) (ctilde : ℝ)
    (r : ℝ) (p : SpatialVec N) (X : SpatialVec N →L[ℝ] SpatialVec N) :
    limitBellmanIsaacsOpHomTerm σtilde btilde ctilde r p X =
      -matrixTraceSpatialOp (σtildeᵀ * σtilde) X - ⟪btilde, p⟫_ℝ + ctilde * r := by
  rw [limitBellmanIsaacsOpHomTerm]

/-- Homogeneous limit Bellman–Isaacs term `G^0_{λμ}(x, r, p, X)` from Section 7.1 of
`arXiv:2604.05578`. -/
def limitBellmanIsaacsOpHom {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (γ₀ kPlus kMinus : SpatialVec N → SpatialVec N)
    (lam : L) (mu : M)
    (x : SpatialVec N) (r : ℝ) (p : SpatialVec N) (X : SpatialVec N →L[ℝ] SpatialVec N) : ℝ :=
  limitBellmanIsaacsOpHomTerm (limitSigma σ γ₀ lam mu x)
    (limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x) (limitCoeffC c lam mu x) r p X

/-- Unfolding equality for `limitBellmanIsaacsOpHom`. -/
theorem limitBellmanIsaacsOpHom_def {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (γ₀ kPlus kMinus : SpatialVec N → SpatialVec N)
    (lam : L) (mu : M)
    (x : SpatialVec N) (r : ℝ) (p : SpatialVec N) (X : SpatialVec N →L[ℝ] SpatialVec N) :
    limitBellmanIsaacsOpHom σ b c gMinus gPlus γ₀ kPlus kMinus lam mu x r p X =
      limitBellmanIsaacsOpHomTerm (limitSigma σ γ₀ lam mu x)
        (limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x)
        (limitCoeffC c lam mu x) r p X := by
  rw [limitBellmanIsaacsOpHom]

/-- Joint supremum `sup_{(λ, μ) ∈ L × M} G^0_{λμ}(x, r, p, X)` appearing in `\eqref{additive}`. -/
def limitBellmanIsaacsOpSupZero {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (γ₀ kPlus kMinus : SpatialVec N → SpatialVec N)
    (x : SpatialVec N) (r : ℝ) (p : SpatialVec N) (X : SpatialVec N →L[ℝ] SpatialVec N) : ℝ :=
  sSup (Set.range fun q : L × M ↦
    limitBellmanIsaacsOpHom σ b c gMinus gPlus γ₀ kPlus kMinus q.1 q.2 x r p X)

/-- Unfolding equality for `limitBellmanIsaacsOpSupZero`. -/
theorem limitBellmanIsaacsOpSupZero_def {N k : ℕ} {L M : Type*}
    (σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ)
    (b : L → M → ThinVec N → ThinVec N) (c : L → M → ThinVec N → ℝ)
    (gMinus gPlus : SpatialVec N → ℝ) (γ₀ kPlus kMinus : SpatialVec N → SpatialVec N)
    (x : SpatialVec N) (r : ℝ) (p : SpatialVec N) (X : SpatialVec N →L[ℝ] SpatialVec N) :
    limitBellmanIsaacsOpSupZero σ b c gMinus gPlus γ₀ kPlus kMinus x r p X =
      sSup (Set.range fun q : L × M ↦
        limitBellmanIsaacsOpHom σ b c gMinus gPlus γ₀ kPlus kMinus q.1 q.2 x r p X) := by
  rw [limitBellmanIsaacsOpSupZero]

theorem abs_limitBellmanIsaacsOpTerm_le {N k : ℕ} {σtilde : Matrix (Fin k) (Fin N) ℝ}
    {btilde : SpatialVec N} {ctilde ftilde C_tilde : ℝ}
    (hσ : ‖σtilde‖ ≤ C_tilde) (hb : ‖btilde‖ ≤ C_tilde)
    (hc : |ctilde| ≤ C_tilde) (hf : |ftilde| ≤ C_tilde)
    (r : ℝ) (p : SpatialVec N) (X : SpatialVec N →L[ℝ] SpatialVec N) :
    |limitBellmanIsaacsOpTerm σtilde btilde ctilde ftilde r p X| ≤
      C_tilde ^ 2 * ‖X‖ + C_tilde * ‖p‖ + C_tilde * |r| + C_tilde := by
  rw [limitBellmanIsaacsOpTerm_def]
  have htr : |matrixTraceSpatialOp (σtildeᵀ * σtilde) X| ≤ C_tilde ^ 2 * ‖X‖ := by
    let zMat : Matrix (Fin k) (Fin N) ℝ := 0
    have h0 := abs_matrixTraceSpatialOp_transpose_mul_sub_le σtilde zMat X 0
    have htr0 : matrixTraceSpatialOp (zMatᵀ * zMat) 0 = 0 := by
      simp [zMat, matrixTraceSpatialOp_def]
    rw [htr0, sub_zero] at h0
    simp only [zMat, sub_zero, norm_zero, zero_mul, add_zero] at h0
    calc |matrixTraceSpatialOp (σtildeᵀ * σtilde) X| ≤ ‖X‖ * ‖σtilde‖ ^ 2 := h0
      _ ≤ ‖X‖ * C_tilde ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg σtilde) hσ 2) (norm_nonneg X)
      _ = C_tilde ^ 2 * ‖X‖ := mul_comm _ _
  have hbp : |⟪btilde, p⟫_ℝ| ≤ C_tilde * ‖p‖ :=
    (abs_real_inner_le_norm btilde p).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg p))
  have hcr : |ctilde * r| ≤ C_tilde * |r| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc (abs_nonneg r)
  have ha1 := abs_add_le (-matrixTraceSpatialOp (σtildeᵀ * σtilde) X - ⟪btilde, p⟫_ℝ + ctilde * r)
    (-ftilde)
  have ha2 := abs_add_le (-matrixTraceSpatialOp (σtildeᵀ * σtilde) X - ⟪btilde, p⟫_ℝ) (ctilde * r)
  have ha3 := abs_add_le (-matrixTraceSpatialOp (σtildeᵀ * σtilde) X) (-⟪btilde, p⟫_ℝ)
  simp only [abs_neg, ← sub_eq_add_neg] at ha1 ha2 ha3
  linarith

private lemma sInf_sSup_le_add_limit {L M : Type*} [Nonempty L] [Nonempty M]
    (u v : L → M → ℝ) (B : ℝ)
    (hbu : BddBelow (Set.range fun lam : L ↦ sSup (Set.range fun mu : M ↦ u lam mu)))
    (hbv : ∀ lam : L, BddAbove (Set.range fun mu : M ↦ v lam mu))
    (hle : ∀ lam mu, u lam mu ≤ v lam mu + B) :
    sInf (Set.range fun lam : L ↦ sSup (Set.range fun mu : M ↦ u lam mu)) ≤
      sInf (Set.range fun lam : L ↦ sSup (Set.range fun mu : M ↦ v lam mu)) + B := by
  rw [← sub_le_iff_le_add]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨lam, rfl⟩
  have h1 := csInf_le hbu ⟨lam, rfl⟩
  have h2 : sSup (Set.range fun mu : M ↦ u lam mu) ≤ sSup (Set.range fun mu : M ↦ v lam mu) + B :=
    csSup_le (Set.range_nonempty _) fun _ ⟨mu, hm⟩ ↦
      hm ▸ (hle lam mu).trans (add_le_add_left (le_csSup (hbv lam) ⟨mu, rfl⟩) B)
  dsimp only at h1; linarith

section LimitBounds

variable {N k : ℕ} {L M : Type*}
  {σ : L → M → ThinVec N → Matrix (Fin k) (Fin (N + 1)) ℝ}
  {b : L → M → ThinVec N → ThinVec N} {c f : L → M → ThinVec N → ℝ}
  {gMinus gPlus : SpatialVec N → ℝ} {γ₀ : SpatialVec N → SpatialVec N}
  {β₀ : SpatialVec N → ℝ} {kPlus kMinus : SpatialVec N → SpatialVec N}
  {lPlus lMinus : SpatialVec N → ℝ}

theorem bddAbove_limitBellmanIsaacsOpTerm_range {x : SpatialVec N} {C_tilde : ℝ}
    (hbound : ∀ (lam : L) (mu : M),
      ‖limitSigma σ γ₀ lam mu x‖ ≤ C_tilde ∧
      ‖limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x‖ ≤ C_tilde ∧
      |limitCoeffC c lam mu x| ≤ C_tilde ∧
      |limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x| ≤ C_tilde)
    (lam : L) (r : ℝ) (p : SpatialVec N) (X : SpatialVec N →L[ℝ] SpatialVec N) :
    BddAbove (Set.range fun mu : M ↦
      limitBellmanIsaacsOpTerm (limitSigma σ γ₀ lam mu x)
        (limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x) (limitCoeffC c lam mu x)
        (limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x) r p X) := by
  refine ⟨C_tilde ^ 2 * ‖X‖ + C_tilde * ‖p‖ + C_tilde * |r| + C_tilde, ?_⟩
  rintro _ ⟨mu, rfl⟩
  obtain ⟨hσ, hb, hc, hf⟩ := hbound lam mu
  exact (le_abs_self _).trans (abs_limitBellmanIsaacsOpTerm_le hσ hb hc hf r p X)

theorem bddBelow_limitBellmanIsaacsOp_outer_range [Nonempty M] {x : SpatialVec N} {C_tilde : ℝ}
    (hbound : ∀ (lam : L) (mu : M),
      ‖limitSigma σ γ₀ lam mu x‖ ≤ C_tilde ∧
      ‖limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x‖ ≤ C_tilde ∧
      |limitCoeffC c lam mu x| ≤ C_tilde ∧
      |limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x| ≤ C_tilde)
    (r : ℝ) (p : SpatialVec N) (X : SpatialVec N →L[ℝ] SpatialVec N) :
    BddBelow (Set.range fun lam : L ↦ sSup (Set.range fun mu : M ↦
      limitBellmanIsaacsOpTerm (limitSigma σ γ₀ lam mu x)
        (limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x) (limitCoeffC c lam mu x)
        (limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x) r p X)) := by
  obtain ⟨mu₀⟩ := ‹Nonempty M›
  refine ⟨-(C_tilde ^ 2 * ‖X‖ + C_tilde * ‖p‖ + C_tilde * |r| + C_tilde), ?_⟩
  rintro _ ⟨lam, rfl⟩
  obtain ⟨hσ, hb, hc, hf⟩ := hbound lam mu₀
  exact (neg_le_of_abs_le (abs_limitBellmanIsaacsOpTerm_le hσ hb hc hf r p X)).trans
    (le_csSup (bddAbove_limitBellmanIsaacsOpTerm_range hbound lam r p X) ⟨mu₀, rfl⟩)

theorem bddAbove_limitBellmanIsaacsOpHom_range {x : SpatialVec N} {C_tilde : ℝ}
    (hbound : ∀ (lam : L) (mu : M),
      ‖limitSigma σ γ₀ lam mu x‖ ≤ C_tilde ∧
      ‖limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x‖ ≤ C_tilde ∧
      |limitCoeffC c lam mu x| ≤ C_tilde)
    (r : ℝ) (p : SpatialVec N) (X : SpatialVec N →L[ℝ] SpatialVec N) :
    BddAbove (Set.range fun q : L × M ↦
      limitBellmanIsaacsOpHom σ b c gMinus gPlus γ₀ kPlus kMinus q.1 q.2 x r p X) := by
  refine ⟨C_tilde ^ 2 * ‖X‖ + C_tilde * ‖p‖ + C_tilde * |r| + C_tilde, ?_⟩
  rintro _ ⟨⟨lam, mu⟩, rfl⟩
  dsimp only
  obtain ⟨hσ, hb, hc⟩ := hbound lam mu
  rw [limitBellmanIsaacsOpHom_def]
  have heq : limitBellmanIsaacsOpHomTerm (limitSigma σ γ₀ lam mu x)
      (limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x) (limitCoeffC c lam mu x) r p X =
      limitBellmanIsaacsOpTerm (limitSigma σ γ₀ lam mu x)
        (limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x)
        (limitCoeffC c lam mu x) 0 r p X := by
    rw [limitBellmanIsaacsOpHomTerm_def, limitBellmanIsaacsOpTerm_def, sub_zero]
  rw [heq]
  have h0 : |(0 : ℝ)| ≤ C_tilde := by
    simpa [abs_zero] using le_trans (abs_nonneg (limitCoeffC c lam mu x)) hc
  exact (le_abs_self _).trans (abs_limitBellmanIsaacsOpTerm_le hσ hb hc h0 r p X)

/-- Degenerate ellipticity of `limitBellmanIsaacsOp` whenever coefficients are pointwise bounded. -/
theorem limitBellmanIsaacsOp_antitone_op [Nonempty L] [Nonempty M] {x : SpatialVec N} {C_tilde : ℝ}
    (hbound : ∀ (lam : L) (mu : M),
      ‖limitSigma σ γ₀ lam mu x‖ ≤ C_tilde ∧
      ‖limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x‖ ≤ C_tilde ∧
      |limitCoeffC c lam mu x| ≤ C_tilde ∧
      |limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x| ≤ C_tilde)
    (r : ℝ) (p : SpatialVec N) {X Y : SpatialVec N →L[ℝ] SpatialVec N}
    (hXY : ∀ v : SpatialVec N, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) :
    limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus x r p Y ≤
      limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus x r p X := by
  rw [limitBellmanIsaacsOp_def, limitBellmanIsaacsOp_def]
  have hle := sInf_sSup_le_add_limit
    (fun lam mu ↦ limitBellmanIsaacsOpTerm (limitSigma σ γ₀ lam mu x)
      (limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x) (limitCoeffC c lam mu x)
      (limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x) r p Y)
    (fun lam mu ↦ limitBellmanIsaacsOpTerm (limitSigma σ γ₀ lam mu x)
      (limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x) (limitCoeffC c lam mu x)
      (limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x) r p X) 0
    (bddBelow_limitBellmanIsaacsOp_outer_range hbound r p Y)
    (fun lam ↦ bddAbove_limitBellmanIsaacsOpTerm_range hbound lam r p X) fun lam mu ↦ by
      rw [limitBellmanIsaacsOpTerm_def, limitBellmanIsaacsOpTerm_def, add_zero]
      linarith [matrixTraceSpatialOp_transpose_mul_mono (limitSigma σ γ₀ lam mu x) hXY]
  simpa only [add_zero] using hle

/-- Global `TauCeti.PDE.IsDegenerateElliptic` for `limitBellmanIsaacsOp` under uniform coefficient
boundedness. -/
theorem isDegenerateElliptic_limitBellmanIsaacsOp [Nonempty L] [Nonempty M] {C_tilde : ℝ}
    (hbound : ∀ (x : SpatialVec N) (lam : L) (mu : M),
      ‖limitSigma σ γ₀ lam mu x‖ ≤ C_tilde ∧
      ‖limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x‖ ≤ C_tilde ∧
      |limitCoeffC c lam mu x| ≤ C_tilde ∧
      |limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x| ≤ C_tilde) :
    TauCeti.PDE.IsDegenerateElliptic
      (limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus) := by
  rw [TauCeti.PDE.isDegenerateElliptic_iff]
  exact fun x r p _ _ _ _ hXY ↦ limitBellmanIsaacsOp_antitone_op (hbound x) r p hXY

/-- Monotonicity of `limitBellmanIsaacsOp` in the scalar slot `r` when `\tilde c_{λμ}(x) ≥ 0`. -/
theorem limitBellmanIsaacsOp_mono_r [Nonempty L] [Nonempty M] {x : SpatialVec N} {C_tilde : ℝ}
    (hbound : ∀ (lam : L) (mu : M),
      ‖limitSigma σ γ₀ lam mu x‖ ≤ C_tilde ∧
      ‖limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x‖ ≤ C_tilde ∧
      |limitCoeffC c lam mu x| ≤ C_tilde ∧
      |limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x| ≤ C_tilde)
    (hc_nonneg : ∀ (lam : L) (mu : M), 0 ≤ limitCoeffC c lam mu x)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (p : SpatialVec N) (X : SpatialVec N →L[ℝ] SpatialVec N) :
    limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus x r₁ p X ≤
      limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus x r₂ p X := by
  rw [limitBellmanIsaacsOp_def, limitBellmanIsaacsOp_def]
  have hle := sInf_sSup_le_add_limit
    (fun lam mu ↦ limitBellmanIsaacsOpTerm (limitSigma σ γ₀ lam mu x)
      (limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x) (limitCoeffC c lam mu x)
      (limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x) r₁ p X)
    (fun lam mu ↦ limitBellmanIsaacsOpTerm (limitSigma σ γ₀ lam mu x)
      (limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x) (limitCoeffC c lam mu x)
      (limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x) r₂ p X) 0
    (bddBelow_limitBellmanIsaacsOp_outer_range hbound r₁ p X)
    (fun lam ↦ bddAbove_limitBellmanIsaacsOpTerm_range hbound lam r₂ p X) fun lam mu ↦ by
      rw [limitBellmanIsaacsOpTerm_def, limitBellmanIsaacsOpTerm_def, add_zero]
      linarith [mul_le_mul_of_nonneg_left hr (hc_nonneg lam mu)]
  simpa only [add_zero] using hle

/-- Subadditivity inequality `\eqref{additive}` from Section 7.1 of `arXiv:2604.05578`:
`G(x, r₁, p₁, X₁) - G(x, r₂, p₂, X₂) ≤ sup_{λ, μ} G^0_{λμ}(x, r₁ - r₂, p₁ - p₂, X₁ - X₂)`. -/
theorem limitBellmanIsaacsOp_sub_le [Nonempty L] [Nonempty M] {x : SpatialVec N} {C_tilde : ℝ}
    (hbound : ∀ (lam : L) (mu : M),
      ‖limitSigma σ γ₀ lam mu x‖ ≤ C_tilde ∧
      ‖limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x‖ ≤ C_tilde ∧
      |limitCoeffC c lam mu x| ≤ C_tilde ∧
      |limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x| ≤ C_tilde)
    (r₁ r₂ : ℝ) (p₁ p₂ : SpatialVec N) (X₁ X₂ : SpatialVec N →L[ℝ] SpatialVec N) :
    limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus x r₁ p₁ X₁ -
      limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus x r₂ p₂ X₂ ≤
        limitBellmanIsaacsOpSupZero σ b c gMinus gPlus γ₀ kPlus kMinus
          x (r₁ - r₂) (p₁ - p₂) (X₁ - X₂) := by
  set B := limitBellmanIsaacsOpSupZero σ b c gMinus gPlus γ₀ kPlus kMinus
    x (r₁ - r₂) (p₁ - p₂) (X₁ - X₂)
  have hhom_bdd := bddAbove_limitBellmanIsaacsOpHom_range (σ := σ) (b := b) (c := c)
    (gMinus := gMinus) (gPlus := gPlus) (γ₀ := γ₀) (kPlus := kPlus) (kMinus := kMinus)
    (fun lam mu ↦ ⟨(hbound lam mu).1, (hbound lam mu).2.1, (hbound lam mu).2.2.1⟩)
    (r₁ - r₂) (p₁ - p₂) (X₁ - X₂)
  rw [limitBellmanIsaacsOp_def, limitBellmanIsaacsOp_def, sub_le_iff_le_add']
  refine sInf_sSup_le_add_limit _ _ B
    (bddBelow_limitBellmanIsaacsOp_outer_range hbound r₁ p₁ X₁)
    (fun lam ↦ bddAbove_limitBellmanIsaacsOpTerm_range hbound lam r₂ p₂ X₂) fun lam mu ↦ ?_
  have hid : limitBellmanIsaacsOpTerm (limitSigma σ γ₀ lam mu x)
        (limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x) (limitCoeffC c lam mu x)
        (limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x) r₁ p₁ X₁ -
      limitBellmanIsaacsOpTerm (limitSigma σ γ₀ lam mu x)
        (limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x) (limitCoeffC c lam mu x)
        (limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x) r₂ p₂ X₂ =
      limitBellmanIsaacsOpHom σ b c gMinus gPlus γ₀ kPlus kMinus lam mu
        x (r₁ - r₂) (p₁ - p₂) (X₁ - X₂) := by
    rw [limitBellmanIsaacsOpTerm_def, limitBellmanIsaacsOpTerm_def,
      limitBellmanIsaacsOpHom_def, limitBellmanIsaacsOpHomTerm_def, matrixTraceSpatialOp_def,
      matrixTraceSpatialOp_def, matrixTraceSpatialOp_def, spatialOpToMatrix_sub]
    simp only [Matrix.mul_sub, Matrix.trace_sub, inner_sub_right]
    ring
  have hle : limitBellmanIsaacsOpHom σ b c gMinus gPlus γ₀ kPlus kMinus lam mu
      x (r₁ - r₂) (p₁ - p₂) (X₁ - X₂) ≤ B := by
    dsimp only [B]; rw [limitBellmanIsaacsOpSupZero_def]
    exact le_csSup hhom_bdd ⟨(lam, mu), rfl⟩
  linarith

/-- Quantitative difference bound for `limitBellmanIsaacsOp` on `closure Ω` under `\eqref{l.3}`. -/
theorem abs_limitBellmanIsaacsOp_sub_le [Nonempty L] [Nonempty M] {Ω : Set (SpatialVec N)}
    {C_tilde : ℝ} {ω_tilde : ℝ → ℝ}
    (hreg : IsLimitBellmanIsaacsRegular Ω σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
      C_tilde ω_tilde)
    {x₁ x₂ : SpatialVec N} (hx₁ : x₁ ∈ closure Ω) (hx₂ : x₂ ∈ closure Ω)
    (r₁ r₂ : ℝ) (p₁ p₂ : SpatialVec N) (X₁ X₂ : SpatialVec N →L[ℝ] SpatialVec N) :
    |limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus x₁ r₁ p₁ X₁ -
        limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus x₂ r₂ p₂ X₂| ≤
      C_tilde ^ 2 * ‖X₁ - X₂‖ + 2 * C_tilde ^ 2 * ‖X₂‖ * ‖x₁ - x₂‖ +
        C_tilde * ‖p₁ - p₂‖ + C_tilde * ‖p₂‖ * ‖x₁ - x₂‖ +
        C_tilde * |r₁ - r₂| + (|r₂| + 1) * ω_tilde ‖x₁ - x₂‖ := by
  rcases isLimitBellmanIsaacsRegular_iff.mp hreg with ⟨_, _, _, hbdd, hlip⟩
  let B : ℝ := C_tilde ^ 2 * ‖X₁ - X₂‖ + 2 * C_tilde ^ 2 * ‖X₂‖ * ‖x₁ - x₂‖ +
    C_tilde * ‖p₁ - p₂‖ + C_tilde * ‖p₂‖ * ‖x₁ - x₂‖ +
    C_tilde * |r₁ - r₂| + (|r₂| + 1) * ω_tilde ‖x₁ - x₂‖
  have hterm : ∀ (lam : L) (mu : M),
      |limitBellmanIsaacsOpTerm (limitSigma σ γ₀ lam mu x₁)
          (limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x₁) (limitCoeffC c lam mu x₁)
          (limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x₁) r₁ p₁ X₁ -
        limitBellmanIsaacsOpTerm (limitSigma σ γ₀ lam mu x₂)
          (limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x₂) (limitCoeffC c lam mu x₂)
          (limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x₂) r₂ p₂ X₂| ≤
        B := fun lam mu ↦ by
    obtain ⟨hσ1, hb1, hc1, _⟩ := hbdd x₁ hx₁ lam mu
    obtain ⟨hσ2, _, _, _⟩ := hbdd x₂ hx₂ lam mu
    obtain ⟨hlσ, hlb, hlc, hlf⟩ := hlip x₁ hx₁ x₂ hx₂ lam mu
    have htr := abs_matrixTraceSpatialOp_transpose_mul_sub_le
      (limitSigma σ γ₀ lam mu x₁) (limitSigma σ γ₀ lam mu x₂) X₁ X₂
    have htr1 : ‖X₁ - X₂‖ * ‖limitSigma σ γ₀ lam mu x₁‖ ^ 2 ≤ C_tilde ^ 2 * ‖X₁ - X₂‖ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hσ1 2) (norm_nonneg _)
    have htr2 : ‖X₂‖ * ‖limitSigma σ γ₀ lam mu x₁ - limitSigma σ γ₀ lam mu x₂‖ *
          (‖limitSigma σ γ₀ lam mu x₁‖ + ‖limitSigma σ γ₀ lam mu x₂‖) ≤
        2 * C_tilde ^ 2 * ‖X₂‖ * ‖x₁ - x₂‖ := by
      calc ‖X₂‖ * ‖limitSigma σ γ₀ lam mu x₁ - limitSigma σ γ₀ lam mu x₂‖ *
            (‖limitSigma σ γ₀ lam mu x₁‖ + ‖limitSigma σ γ₀ lam mu x₂‖)
          ≤ ‖X₂‖ * (C_tilde * ‖x₁ - x₂‖) * (2 * C_tilde) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hlσ (norm_nonneg _)) (by linarith)
              (by positivity) (by positivity)
        _ = 2 * C_tilde ^ 2 * ‖X₂‖ * ‖x₁ - x₂‖ := by ring
    have hbp : |⟪limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x₁, p₁⟫_ℝ -
          ⟪limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x₂, p₂⟫_ℝ| ≤
        C_tilde * ‖p₁ - p₂‖ + C_tilde * ‖p₂‖ * ‖x₁ - x₂‖ := by
      set b₁ := limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x₁
      set b₂ := limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x₂
      have hid : ⟪b₁, p₁⟫_ℝ - ⟪b₂, p₂⟫_ℝ = ⟪b₁, p₁ - p₂⟫_ℝ + ⟪b₁ - b₂, p₂⟫_ℝ := by
        rw [inner_sub_right, inner_sub_left]; ring
      have h1 : |⟪b₁, p₁ - p₂⟫_ℝ| ≤ C_tilde * ‖p₁ - p₂‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hb1 (norm_nonneg _))
      have h2 : |⟪b₁ - b₂, p₂⟫_ℝ| ≤ C_tilde * ‖p₂‖ * ‖x₁ - x₂‖ := by
        calc |⟪b₁ - b₂, p₂⟫_ℝ| ≤ ‖b₁ - b₂‖ * ‖p₂‖ := abs_real_inner_le_norm _ _
          _ ≤ (C_tilde * ‖x₁ - x₂‖) * ‖p₂‖ := mul_le_mul_of_nonneg_right hlb (norm_nonneg _)
          _ = C_tilde * ‖p₂‖ * ‖x₁ - x₂‖ := by ring
      rw [hid]; linarith [abs_add_le ⟪b₁, p₁ - p₂⟫_ℝ ⟪b₁ - b₂, p₂⟫_ℝ]
    have hcr : |limitCoeffC c lam mu x₁ * r₁ - limitCoeffC c lam mu x₂ * r₂| ≤
        C_tilde * |r₁ - r₂| + |r₂| * ω_tilde ‖x₁ - x₂‖ := by
      set c₁ := limitCoeffC c lam mu x₁; set c₂ := limitCoeffC c lam mu x₂
      have hid : c₁ * r₁ - c₂ * r₂ = c₁ * (r₁ - r₂) + (c₁ - c₂) * r₂ := by ring
      have h1 : |c₁ * (r₁ - r₂)| ≤ C_tilde * |r₁ - r₂| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)
      have h2 : |(c₁ - c₂) * r₂| ≤ |r₂| * ω_tilde ‖x₁ - x₂‖ := by
        rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hlc (abs_nonneg _)
      rw [hid]; linarith [abs_add_le (c₁ * (r₁ - r₂)) ((c₁ - c₂) * r₂)]
    rw [limitBellmanIsaacsOpTerm_def, limitBellmanIsaacsOpTerm_def]
    set t₁ := matrixTraceSpatialOp
        ((limitSigma σ γ₀ lam mu x₁)ᵀ * limitSigma σ γ₀ lam mu x₁) X₁ -
      matrixTraceSpatialOp ((limitSigma σ γ₀ lam mu x₂)ᵀ * limitSigma σ γ₀ lam mu x₂) X₂
    set t₂ := ⟪limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x₁, p₁⟫_ℝ -
      ⟪limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x₂, p₂⟫_ℝ
    set t₃ := limitCoeffC c lam mu x₁ * r₁ - limitCoeffC c lam mu x₂ * r₂
    set t₄ := limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x₁ -
      limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x₂
    have hsplit : (-matrixTraceSpatialOp
          ((limitSigma σ γ₀ lam mu x₁)ᵀ * limitSigma σ γ₀ lam mu x₁) X₁ -
          ⟪limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x₁, p₁⟫_ℝ +
          limitCoeffC c lam mu x₁ * r₁ -
          limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x₁) -
        (-matrixTraceSpatialOp
          ((limitSigma σ γ₀ lam mu x₂)ᵀ * limitSigma σ γ₀ lam mu x₂) X₂ -
          ⟪limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x₂, p₂⟫_ℝ +
          limitCoeffC c lam mu x₂ * r₂ -
          limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x₂) =
        (-t₁) + (-t₂) + t₃ + (-t₄) := by
      dsimp [t₁, t₂, t₃, t₄]; ring
    have ha1 := abs_add_le ((-t₁) + (-t₂) + t₃) (-t₄)
    have ha2 := abs_add_le ((-t₁) + (-t₂)) t₃
    have ha3 := abs_add_le (-t₁) (-t₂)
    simp only [abs_neg] at ha1 ha2 ha3
    rw [hsplit]; dsimp [B]; linarith
  rw [limitBellmanIsaacsOp_def, limitBellmanIsaacsOp_def, abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have h := sInf_sSup_le_add_limit
      (fun lam mu ↦ limitBellmanIsaacsOpTerm (limitSigma σ γ₀ lam mu x₁)
        (limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x₁) (limitCoeffC c lam mu x₁)
        (limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x₁) r₁ p₁ X₁)
      (fun lam mu ↦ limitBellmanIsaacsOpTerm (limitSigma σ γ₀ lam mu x₂)
        (limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x₂) (limitCoeffC c lam mu x₂)
        (limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x₂) r₂ p₂ X₂) B
      (bddBelow_limitBellmanIsaacsOp_outer_range (hbdd x₁ hx₁) r₁ p₁ X₁)
      (fun lam ↦ bddAbove_limitBellmanIsaacsOpTerm_range (hbdd x₂ hx₂) lam r₂ p₂ X₂)
      fun lam mu ↦ by linarith [(abs_sub_le_iff.mp (hterm lam mu)).1]
    exact sub_le_iff_le_add'.mpr h
  · have h := sInf_sSup_le_add_limit
      (fun lam mu ↦ limitBellmanIsaacsOpTerm (limitSigma σ γ₀ lam mu x₂)
        (limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x₂) (limitCoeffC c lam mu x₂)
        (limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x₂) r₂ p₂ X₂)
      (fun lam mu ↦ limitBellmanIsaacsOpTerm (limitSigma σ γ₀ lam mu x₁)
        (limitDriftVec σ b gMinus gPlus γ₀ kPlus kMinus lam mu x₁) (limitCoeffC c lam mu x₁)
        (limitForcing σ b f gMinus gPlus γ₀ β₀ lPlus lMinus lam mu x₁) r₁ p₁ X₁) B
      (bddBelow_limitBellmanIsaacsOp_outer_range (hbdd x₂ hx₂) r₂ p₂ X₂)
      (fun lam ↦ bddAbove_limitBellmanIsaacsOpTerm_range (hbdd x₁ hx₁) lam r₁ p₁ X₁)
      fun lam mu ↦ by linarith [(abs_sub_le_iff.mp (hterm lam mu)).2]
    exact sub_le_iff_le_add'.mpr h

/-- Joint continuity of `limitBellmanIsaacsOp` on `closure Ω × ℝ × SpatialVec N × L(SpatialVec N)`
under `\eqref{l.3}`. -/
theorem continuousOn_limitBellmanIsaacsOp [Nonempty L] [Nonempty M] {Ω : Set (SpatialVec N)}
    {C_tilde : ℝ} {ω_tilde : ℝ → ℝ}
    (hreg : IsLimitBellmanIsaacsRegular Ω σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
      C_tilde ω_tilde) :
    ContinuousOn
      (fun q : SpatialVec N × ℝ × SpatialVec N × (SpatialVec N →L[ℝ] SpatialVec N) ↦
        limitBellmanIsaacsOp σ b c f gMinus gPlus γ₀ β₀ kPlus kMinus lPlus lMinus
          q.1 q.2.1 q.2.2.1 q.2.2.2)
      (closure Ω ×ˢ univ) := by
  intro q₀ hq₀
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  rcases isLimitBellmanIsaacsRegular_iff.mp hreg with ⟨hCt, hmod, _, _, _⟩
  rcases isUniformModulus_iff.mp hmod with ⟨_, hmod_nn, _, hmod_lim⟩
  let Kω : ℝ := |q₀.2.1| + 1
  have hKω : 0 < Kω := by positivity
  obtain ⟨δ_ω, hδω_pos, hδω⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (hmod_lim.eventually (Metric.ball_mem_nhds 0 (show 0 < ε / (6 * Kω) by positivity))))
  let D : ℝ := max 1 (max (C_tilde ^ 2) (max (2 * C_tilde ^ 2 * ‖q₀.2.2.2‖ + 1)
    (max C_tilde (C_tilde * ‖q₀.2.2.1‖ + 1))))
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨min (δ_ω / 2) (ε / (6 * D)), lt_min (half_pos hδω_pos) (by positivity), fun q hq hd ↦ ?_⟩
  have hd_le : dist q q₀ < ε / (6 * D) := lt_of_lt_of_le hd (min_le_right _ _)
  have hdx : ‖q.1 - q₀.1‖ ≤ dist q q₀ := by rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
  have hd2 : dist q.2 q₀.2 ≤ dist q q₀ := by rw [Prod.dist_eq]; exact le_max_right _ _
  have hdr : |q.2.1 - q₀.2.1| ≤ dist q q₀ := by
    rw [← Real.dist_eq]
    exact ((by rw [Prod.dist_eq]; exact le_max_left _ _ :
      dist q.2.1 q₀.2.1 ≤ dist q.2 q₀.2)).trans hd2
  have hd22 : dist q.2.2 q₀.2.2 ≤ dist q q₀ :=
    ((by rw [Prod.dist_eq]; exact le_max_right _ _ : dist q.2.2 q₀.2.2 ≤ dist q.2 q₀.2)).trans hd2
  have hdp : ‖q.2.2.1 - q₀.2.2.1‖ ≤ dist q q₀ := by
    rw [← dist_eq_norm]
    exact ((by rw [Prod.dist_eq]; exact le_max_left _ _ :
      dist q.2.2.1 q₀.2.2.1 ≤ dist q.2.2 q₀.2.2)).trans hd22
  have hdX : ‖q.2.2.2 - q₀.2.2.2‖ ≤ dist q q₀ := by
    rw [← dist_eq_norm]
    exact ((by rw [Prod.dist_eq]; exact le_max_right _ _ :
      dist q.2.2.2 q₀.2.2.2 ≤ dist q.2.2 q₀.2.2)).trans hd22
  have hω_small : ω_tilde ‖q.1 - q₀.1‖ < ε / (6 * Kω) := by
    have hm := hδω (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg (q.1 - q₀.1))]
      exact hdx.trans_lt ((lt_of_lt_of_le hd (min_le_left _ _)).trans (half_lt_self hδω_pos)))
      (mem_Ici.mpr (norm_nonneg (q.1 - q₀.1)))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hmod_nn _ (norm_nonneg (q.1 - q₀.1)))] at hm
  have hmain := abs_limitBellmanIsaacsOp_sub_le hreg hq.1 hq₀.1 q.2.1 q₀.2.1 q.2.2.1 q₀.2.2.1
    q.2.2.2 q₀.2.2.2
  have hD1 : C_tilde ^ 2 ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hD2 : 2 * C_tilde ^ 2 * ‖q₀.2.2.2‖ ≤ D := by
    have : 2 * C_tilde ^ 2 * ‖q₀.2.2.2‖ + 1 ≤ D :=
      (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    linarith
  have hD3 : C_tilde ≤ D :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hD4 : C_tilde * ‖q₀.2.2.1‖ ≤ D := by
    have : C_tilde * ‖q₀.2.2.1‖ + 1 ≤ D := (le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    linarith
  have h6 : ∀ a b : ℝ, 0 ≤ b → a ≤ D → b < ε / (6 * D) → a * b < ε / 6 := fun a b hb ha hbl ↦ by
    calc a * b ≤ D * b := mul_le_mul_of_nonneg_right ha hb
      _ < D * (ε / (6 * D)) := mul_lt_mul_of_pos_left hbl hD
      _ = ε / 6 := by field_simp [hD.ne']
  have hb1 := h6 (C_tilde ^ 2) ‖q.2.2.2 - q₀.2.2.2‖ (norm_nonneg _) hD1 (hdX.trans_lt hd_le)
  have hb2 := h6 (2 * C_tilde ^ 2 * ‖q₀.2.2.2‖) ‖q.1 - q₀.1‖ (norm_nonneg _) hD2
    (hdx.trans_lt hd_le)
  have hb3 := h6 C_tilde ‖q.2.2.1 - q₀.2.2.1‖ (norm_nonneg _) hD3 (hdp.trans_lt hd_le)
  have hb4 := h6 (C_tilde * ‖q₀.2.2.1‖) ‖q.1 - q₀.1‖ (norm_nonneg _) hD4 (hdx.trans_lt hd_le)
  have hb5 := h6 C_tilde |q.2.1 - q₀.2.1| (abs_nonneg _) hD3 (hdr.trans_lt hd_le)
  have hb6 : (|q₀.2.1| + 1) * ω_tilde ‖q.1 - q₀.1‖ < ε / 6 := by
    calc Kω * ω_tilde ‖q.1 - q₀.1‖ < Kω * (ε / (6 * Kω)) := mul_lt_mul_of_pos_left hω_small hKω
      _ = ε / 6 := by field_simp [hKω.ne']
  rw [Real.dist_eq]; linarith

end LimitBounds

end HomogeneousLimitOperator

end Papers.arxiv_2604_05578
