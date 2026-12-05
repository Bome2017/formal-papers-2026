module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runlong Yu, "Finite-Window Computational
   Anti-Phantom Theorems for Scale-Critical Navier-Stokes Defects", arXiv:2606.15456 (v1),
   https://arxiv.org/abs/2606.15456. Original paper copyright (c) 2026 Runlong Yu, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Weighted Seven-Component Scale-Window Normed Spaces and Coordinate Extraction

This module formalizes general subspace quotient distances, the weighted seven-component
scale-window normed space (`ScaleSevenSpace`), and bounded coordinate extraction from intrinsic
localized packages to finite-dimensional Model A coordinate packages from Runlong Yu,
*Finite-Window Computational Anti-Phantom Theorems for Scale-Critical Navier-Stokes Defects*
(`arXiv:2606.15456v1`), proved under standard Lean axioms.

For any finite scale window $\Lambda \subset \mathbb{Z}$, positive seven-tuple of coordinate
weights `SevenWeights`, and seven scale-indexed families of real normed spaces without any
finite-dimensionality restriction, `ScaleSevenSpace` carries the weighted $\ell^2$ norm
$$\|D\|^2 = \sum_{k \in \Lambda} \bigl(w_U \|U_k\|^2 + w_P \|P_k\|^2 + w_R \|R_k\|^2 +
  w_\Pi \|\Pi_k\|^2 + w_\Phi \|\Phi_k\|^2 + w_T \|T_k\|^2 + w_s \|s_k\|^2\bigr),$$
serving simultaneously as the finite-dimensional Model A coordinate space (when the fibers are
finite-dimensional) and as the infinite-dimensional intrinsic localized norm space. We also prove
that bounded coordinate extraction $\mathcal{L}_A$ controls both the Model A baseline norm and the
Model A baseline quotient distance by the explicit constant $C_{A \leftarrow \mathrm{int}}$.

## Main declarations

- `Papers.«arxiv-2606.15456».subspaceQuotientDist`,
  `Papers.«arxiv-2606.15456».subspaceQuotientDist_eq_quotient_norm`: general subspace quotient
  distance $\inf_{\gamma \in \Gamma} \|x - \gamma\|$ on any real normed space and its equality with
  the quotient norm on $E / \Gamma$.
- `Papers.«arxiv-2606.15456».SevenWeights`, `Papers.«arxiv-2606.15456».ScaleSevenSpace`,
  `Papers.«arxiv-2606.15456».norm_scaleSevenSpace_sq`,
  `Papers.«arxiv-2606.15456».scaleSevenQuotientDist`: weighted seven-component scale-window normed
  space, continuous linear coordinate projections, finite-dimensionality preservation, and baseline
  quotient distance.
- `Papers.«arxiv-2606.15456».IsBoundedCoordExtraction`,
  `Papers.«arxiv-2606.15456».coordExtractConst`,
  `Papers.«arxiv-2606.15456».norm_coordExtract_le`,
  `Papers.«arxiv-2606.15456».scaleSevenQuotientDist_coordExtract_le`: bounded coordinate extraction
  and control of the Model A baseline norm and quotient distance by the intrinsic norm and quotient
  distance.

## Source correspondence

- `\label{def:abstract-localized-detector-package}`,
  `\label{def:intrinsic-clean-quotient-classes}`: `subspaceQuotientDist`,
  `subspaceQuotientDist_eq_quotient_norm`
- `\label{def:model-a-localized-coordinate-norm}`: `SevenWeights`, `ScaleSevenSpace`,
  `norm_scaleSevenSpace_sq`, `scaleSevenQuotientDist`
- `\label{def:intrinsic-localized-package-norm-candidate}`: `ScaleSevenSpace`,
  `norm_scaleSevenSpace_sq`, `scaleSevenQuotientDist`
- `\label{ass:bounded-coordinate-extraction}`: `IsBoundedCoordExtraction`
- `\label{lem:intrinsic-controls-model-a-baseline}`: `coordExtractConst`, `norm_coordExtract_le`,
  `scaleSevenQuotientDist_coordExtract_le`
-/

public section

noncomputable section

namespace Papers.arxiv_2606_15456

universe u v

/-! ### 1. General Subspace Quotient Distance -/

section SubspaceQuotientDist

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Subspace quotient distance $\mathrm{dist}(x, \Gamma) = \inf_{\gamma \in \Gamma} \|x - \gamma\|$
from `x : E` to an $\mathbb{R}$-linear submodule `Γ : Submodule ℝ E`. -/
def subspaceQuotientDist (Γ : Submodule ℝ E) (x : E) : ℝ :=
  sInf (Set.range fun γ : ↥Γ ↦ ‖x - (γ : E)‖)

/-- Unfolding identity for `subspaceQuotientDist`. -/
theorem subspaceQuotientDist_def (Γ : Submodule ℝ E) (x : E) :
    subspaceQuotientDist Γ x = sInf (Set.range fun γ : ↥Γ ↦ ‖x - (γ : E)‖) := by rfl

/-- `subspaceQuotientDist Γ x` coincides with the quotient norm of `[x]` in `E ⧸ Γ`. -/
theorem subspaceQuotientDist_eq_quotient_norm (Γ : Submodule ℝ E) (x : E) :
    subspaceQuotientDist Γ x = ‖(Submodule.Quotient.mk x : E ⧸ Γ)‖ := by
  have hq : ‖(Submodule.Quotient.mk x : E ⧸ Γ)‖ = sInf ((‖x + ·‖) '' (Γ : Set E)) :=
    quotient_norm_mk_eq Γ.toAddSubgroup x
  rw [subspaceQuotientDist_def, hq]
  congr 1; ext r; constructor
  · rintro ⟨γ, rfl⟩; exact ⟨-(γ : E), neg_mem γ.2, by simp [sub_eq_add_neg]⟩
  · rintro ⟨γ, hγ, rfl⟩; exact ⟨⟨-γ, neg_mem hγ⟩, by simp [sub_eq_add_neg]⟩

/-- Nonnegativity of `subspaceQuotientDist`. -/
theorem subspaceQuotientDist_nonneg (Γ : Submodule ℝ E) (x : E) :
    0 ≤ subspaceQuotientDist Γ x := by
  rw [subspaceQuotientDist_eq_quotient_norm]; exact norm_nonneg _

@[simp, grind =]
theorem subspaceQuotientDist_zero (Γ : Submodule ℝ E) :
    subspaceQuotientDist Γ 0 = 0 := by
  rw [subspaceQuotientDist_eq_quotient_norm]; simp

/-- Upper bound `subspaceQuotientDist Γ x ≤ ‖x - γ‖` for any `γ ∈ Γ`. -/
theorem subspaceQuotientDist_le_of_mem (Γ : Submodule ℝ E) (x : E) {γ : E} (hγ : γ ∈ Γ) :
    subspaceQuotientDist Γ x ≤ ‖x - γ‖ := by
  rw [subspaceQuotientDist_def]
  refine csInf_le ⟨0, ?_⟩ ⟨⟨γ, hγ⟩, rfl⟩
  rintro _ ⟨_, rfl⟩; exact norm_nonneg _

/-- Subtype-indexed upper bound `subspaceQuotientDist Γ x ≤ ‖x - γ‖` for `γ : ↥Γ`. -/
theorem subspaceQuotientDist_le (Γ : Submodule ℝ E) (x : E) (γ : ↥Γ) :
    subspaceQuotientDist Γ x ≤ ‖x - (γ : E)‖ :=
  subspaceQuotientDist_le_of_mem Γ x γ.2

/-- `subspaceQuotientDist Γ x = 0` whenever `x ∈ Γ`. -/
theorem subspaceQuotientDist_eq_zero_of_mem (Γ : Submodule ℝ E) {x : E} (hx : x ∈ Γ) :
    subspaceQuotientDist Γ x = 0 := by
  rw [subspaceQuotientDist_eq_quotient_norm, (Submodule.Quotient.mk_eq_zero Γ).mpr hx, norm_zero]

/-- Absolute scalar homogeneity of `subspaceQuotientDist`. -/
theorem subspaceQuotientDist_smul (Γ : Submodule ℝ E) (c : ℝ) (x : E) :
    subspaceQuotientDist Γ (c • x) = |c| * subspaceQuotientDist Γ x := by
  rw [subspaceQuotientDist_eq_quotient_norm, subspaceQuotientDist_eq_quotient_norm,
    Submodule.Quotient.mk_smul, norm_smul, Real.norm_eq_abs]

/-- Nonnegative scalar homogeneity of `subspaceQuotientDist`. -/
theorem subspaceQuotientDist_smul_nonneg (Γ : Submodule ℝ E) {c : ℝ} (hc : 0 ≤ c) (x : E) :
    subspaceQuotientDist Γ (c • x) = c * subspaceQuotientDist Γ x := by
  rw [subspaceQuotientDist_smul, abs_of_nonneg hc]

/-- Gauge-shift invariance under subtracting `γ ∈ Γ`. -/
theorem subspaceQuotientDist_sub_mem (Γ : Submodule ℝ E) (x : E) {γ : E} (hγ : γ ∈ Γ) :
    subspaceQuotientDist Γ (x - γ) = subspaceQuotientDist Γ x := by
  rw [subspaceQuotientDist_eq_quotient_norm, subspaceQuotientDist_eq_quotient_norm,
    Submodule.Quotient.mk_sub, (Submodule.Quotient.mk_eq_zero Γ).mpr hγ, sub_zero]

/-- Gauge-shift invariance under adding `γ ∈ Γ`. -/
theorem subspaceQuotientDist_add_mem (Γ : Submodule ℝ E) (x : E) {γ : E} (hγ : γ ∈ Γ) :
    subspaceQuotientDist Γ (x + γ) = subspaceQuotientDist Γ x := by
  rw [subspaceQuotientDist_eq_quotient_norm, subspaceQuotientDist_eq_quotient_norm,
    Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero Γ).mpr hγ, add_zero]

end SubspaceQuotientDist

/-! ### 2. Weighted Seven-Component Scale-Window Normed Space -/

/-- Positive weights `(wU, wP, wR, wPi, wPhi, wT, ws)` for the seven localized defect coordinates
across a finite scale window. -/
@[ext]
structure SevenWeights where
  /-- Weight on the localized velocity coordinate. -/
  wU : ℝ
  /-- Weight on the active pressure coordinate. -/
  wP : ℝ
  /-- Weight on the Reynolds or covariance coordinate. -/
  wR : ℝ
  /-- Weight on the flux coordinate. -/
  wPi : ℝ
  /-- Weight on the energy or trace coordinate. -/
  wPhi : ℝ
  /-- Weight on the selected trace coordinate. -/
  wT : ℝ
  /-- Weight on the ledger slack coordinate. -/
  ws : ℝ
  /-- Positivity of the velocity weight. -/
  wU_pos : 0 < wU
  /-- Positivity of the active pressure weight. -/
  wP_pos : 0 < wP
  /-- Positivity of the Reynolds weight. -/
  wR_pos : 0 < wR
  /-- Positivity of the flux weight. -/
  wPi_pos : 0 < wPi
  /-- Positivity of the energy or trace weight. -/
  wPhi_pos : 0 < wPhi
  /-- Positivity of the selected trace weight. -/
  wT_pos : 0 < wT
  /-- Positivity of the ledger slack weight. -/
  ws_pos : 0 < ws

/-- Canonical unit weights with every coordinate weight equal to `1`. -/
def unitSevenWeights : SevenWeights where
  wU := 1
  wP := 1
  wR := 1
  wPi := 1
  wPhi := 1
  wT := 1
  ws := 1
  wU_pos := zero_lt_one
  wP_pos := zero_lt_one
  wR_pos := zero_lt_one
  wPi_pos := zero_lt_one
  wPhi_pos := zero_lt_one
  wT_pos := zero_lt_one
  ws_pos := zero_lt_one

/-- Default inhabitation of `SevenWeights` via `unitSevenWeights`. -/
instance instInhabitedSevenWeights : Inhabited SevenWeights :=
  ⟨unitSevenWeights⟩

/-- Indexed family selecting one of the seven coordinate spaces at scale `k : ℤ`. -/
@[expose]
def ScaleSevenCoord (VU VP VR VPi VPhi VT Vs : ℤ → Type u) (i : Fin 7) (k : ℤ) : Type u :=
  match i.1 with
  | 0 => VU k
  | 1 => VP k
  | 2 => VR k
  | 3 => VPi k
  | 4 => VPhi k
  | 5 => VT k
  | _ => Vs k

instance instNormedAddCommGroupScaleSevenCoord
    {VU VP VR VPi VPhi VT Vs : ℤ → Type u}
    [∀ k, NormedAddCommGroup (VU k)] [∀ k, NormedAddCommGroup (VP k)]
    [∀ k, NormedAddCommGroup (VR k)] [∀ k, NormedAddCommGroup (VPi k)]
    [∀ k, NormedAddCommGroup (VPhi k)] [∀ k, NormedAddCommGroup (VT k)]
    [∀ k, NormedAddCommGroup (Vs k)] (i : Fin 7) (k : ℤ) :
    NormedAddCommGroup (ScaleSevenCoord VU VP VR VPi VPhi VT Vs i k) :=
  match i with
  | ⟨0, _⟩ => (inferInstance : NormedAddCommGroup (VU k))
  | ⟨1, _⟩ => (inferInstance : NormedAddCommGroup (VP k))
  | ⟨2, _⟩ => (inferInstance : NormedAddCommGroup (VR k))
  | ⟨3, _⟩ => (inferInstance : NormedAddCommGroup (VPi k))
  | ⟨4, _⟩ => (inferInstance : NormedAddCommGroup (VPhi k))
  | ⟨5, _⟩ => (inferInstance : NormedAddCommGroup (VT k))
  | ⟨_ + 6, _⟩ => (inferInstance : NormedAddCommGroup (Vs k))

instance instNormedSpaceScaleSevenCoord
    {VU VP VR VPi VPhi VT Vs : ℤ → Type u}
    [∀ k, NormedAddCommGroup (VU k)] [∀ k, NormedSpace ℝ (VU k)]
    [∀ k, NormedAddCommGroup (VP k)] [∀ k, NormedSpace ℝ (VP k)]
    [∀ k, NormedAddCommGroup (VR k)] [∀ k, NormedSpace ℝ (VR k)]
    [∀ k, NormedAddCommGroup (VPi k)] [∀ k, NormedSpace ℝ (VPi k)]
    [∀ k, NormedAddCommGroup (VPhi k)] [∀ k, NormedSpace ℝ (VPhi k)]
    [∀ k, NormedAddCommGroup (VT k)] [∀ k, NormedSpace ℝ (VT k)]
    [∀ k, NormedAddCommGroup (Vs k)] [∀ k, NormedSpace ℝ (Vs k)] (i : Fin 7) (k : ℤ) :
    NormedSpace ℝ (ScaleSevenCoord VU VP VR VPi VPhi VT Vs i k) :=
  match i with
  | ⟨0, _⟩ => (inferInstance : NormedSpace ℝ (VU k))
  | ⟨1, _⟩ => (inferInstance : NormedSpace ℝ (VP k))
  | ⟨2, _⟩ => (inferInstance : NormedSpace ℝ (VR k))
  | ⟨3, _⟩ => (inferInstance : NormedSpace ℝ (VPi k))
  | ⟨4, _⟩ => (inferInstance : NormedSpace ℝ (VPhi k))
  | ⟨5, _⟩ => (inferInstance : NormedSpace ℝ (VT k))
  | ⟨_ + 6, _⟩ => (inferInstance : NormedSpace ℝ (Vs k))

instance instFiniteDimensionalScaleSevenCoord
    {VU VP VR VPi VPhi VT Vs : ℤ → Type u}
    [∀ k, NormedAddCommGroup (VU k)] [∀ k, NormedSpace ℝ (VU k)] [∀ k, FiniteDimensional ℝ (VU k)]
    [∀ k, NormedAddCommGroup (VP k)] [∀ k, NormedSpace ℝ (VP k)] [∀ k, FiniteDimensional ℝ (VP k)]
    [∀ k, NormedAddCommGroup (VR k)] [∀ k, NormedSpace ℝ (VR k)] [∀ k, FiniteDimensional ℝ (VR k)]
    [∀ k, NormedAddCommGroup (VPi k)] [∀ k, NormedSpace ℝ (VPi k)]
    [∀ k, FiniteDimensional ℝ (VPi k)]
    [∀ k, NormedAddCommGroup (VPhi k)] [∀ k, NormedSpace ℝ (VPhi k)]
    [∀ k, FiniteDimensional ℝ (VPhi k)]
    [∀ k, NormedAddCommGroup (VT k)] [∀ k, NormedSpace ℝ (VT k)] [∀ k, FiniteDimensional ℝ (VT k)]
    [∀ k, NormedAddCommGroup (Vs k)] [∀ k, NormedSpace ℝ (Vs k)] [∀ k, FiniteDimensional ℝ (Vs k)]
    (i : Fin 7) (k : ℤ) :
    FiniteDimensional ℝ (ScaleSevenCoord VU VP VR VPi VPhi VT Vs i k) :=
  match i with
  | ⟨0, _⟩ => (inferInstance : FiniteDimensional ℝ (VU k))
  | ⟨1, _⟩ => (inferInstance : FiniteDimensional ℝ (VP k))
  | ⟨2, _⟩ => (inferInstance : FiniteDimensional ℝ (VR k))
  | ⟨3, _⟩ => (inferInstance : FiniteDimensional ℝ (VPi k))
  | ⟨4, _⟩ => (inferInstance : FiniteDimensional ℝ (VPhi k))
  | ⟨5, _⟩ => (inferInstance : FiniteDimensional ℝ (VT k))
  | ⟨_ + 6, _⟩ => (inferInstance : FiniteDimensional ℝ (Vs k))

/-- Weighted seven-component scale-window vector space over a finite scale set `Λ : Finset ℤ`,
carrying coordinates `(u_k, p_k, r_k, π_k, φ_k, τ_k, σ_k)_{k ∈ Λ}` in seven families of normed
spaces without assuming finite dimensionality. -/
structure ScaleSevenSpace (Λ : Finset ℤ) (w : SevenWeights)
    (VU VP VR VPi VPhi VT Vs : ℤ → Type u) where
  /-- Underlying flat weighted `ℓ²` coordinate vector over `Fin 7 × ↥Λ`. -/
  raw : PiLp 2 (fun idx : Fin 7 × ↥Λ ↦
    ScaleSevenCoord VU VP VR VPi VPhi VT Vs idx.1 idx.2.1)

section ScaleSevenNormed

variable {Λ : Finset ℤ} {w : SevenWeights} {VU VP VR VPi VPhi VT Vs : ℤ → Type u}
variable [∀ k, NormedAddCommGroup (VU k)] [∀ k, NormedSpace ℝ (VU k)]
  [∀ k, NormedAddCommGroup (VP k)] [∀ k, NormedSpace ℝ (VP k)]
  [∀ k, NormedAddCommGroup (VR k)] [∀ k, NormedSpace ℝ (VR k)]
  [∀ k, NormedAddCommGroup (VPi k)] [∀ k, NormedSpace ℝ (VPi k)]
  [∀ k, NormedAddCommGroup (VPhi k)] [∀ k, NormedSpace ℝ (VPhi k)]
  [∀ k, NormedAddCommGroup (VT k)] [∀ k, NormedSpace ℝ (VT k)]
  [∀ k, NormedAddCommGroup (Vs k)] [∀ k, NormedSpace ℝ (Vs k)]

/-- Weighted `ℓ²` normed additive commutative group structure on `ScaleSevenSpace`. -/
instance instNormedAddCommGroupScaleSevenSpace :
    NormedAddCommGroup (ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs) where
  norm x := ‖x.raw‖
  dist x y := dist x.raw y.raw
  zero := ⟨0⟩
  add x y := ⟨x.raw + y.raw⟩
  neg x := ⟨-x.raw⟩
  sub x y := ⟨x.raw - y.raw⟩
  nsmul n x := ⟨n • x.raw⟩
  zsmul n x := ⟨n • x.raw⟩
  add_assoc x y z := congrArg ScaleSevenSpace.mk (add_assoc x.raw y.raw z.raw)
  zero_add x := congrArg ScaleSevenSpace.mk (zero_add x.raw)
  add_zero x := congrArg ScaleSevenSpace.mk (add_zero x.raw)
  neg_add_cancel x := congrArg ScaleSevenSpace.mk (neg_add_cancel x.raw)
  add_comm x y := congrArg ScaleSevenSpace.mk (add_comm x.raw y.raw)
  sub_eq_add_neg x y := congrArg ScaleSevenSpace.mk (sub_eq_add_neg x.raw y.raw)
  nsmul_zero x := congrArg ScaleSevenSpace.mk (zero_smul ℕ x.raw)
  nsmul_succ n x := congrArg ScaleSevenSpace.mk (succ_nsmul x.raw n)
  zsmul_zero' x := congrArg ScaleSevenSpace.mk (zero_zsmul x.raw)
  zsmul_succ' n x := congrArg ScaleSevenSpace.mk (SubNegMonoid.zsmul_succ' n x.raw)
  zsmul_neg' n x := congrArg ScaleSevenSpace.mk (SubNegMonoid.zsmul_neg' n x.raw)
  dist_self x := dist_self x.raw
  dist_comm x y := dist_comm x.raw y.raw
  dist_triangle x y z := dist_triangle x.raw y.raw z.raw
  eq_of_dist_eq_zero {x y} h := by
    cases x; cases y
    exact congrArg ScaleSevenSpace.mk (eq_of_dist_eq_zero h)
  dist_eq x y := dist_eq_norm_neg_add x.raw y.raw

/-- Real normed space structure on `ScaleSevenSpace` for the weighted `ℓ²` norm. -/
instance instNormedSpaceScaleSevenSpace :
    NormedSpace ℝ (ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs) where
  smul c x := ⟨c • x.raw⟩
  one_smul x := congrArg ScaleSevenSpace.mk (one_smul ℝ x.raw)
  mul_smul c d x := congrArg ScaleSevenSpace.mk (mul_smul c d x.raw)
  smul_zero c := congrArg ScaleSevenSpace.mk (smul_zero c)
  smul_add c x y := congrArg ScaleSevenSpace.mk (smul_add c x.raw y.raw)
  add_smul c d x := congrArg ScaleSevenSpace.mk (add_smul c d x.raw)
  zero_smul x := congrArg ScaleSevenSpace.mk (zero_smul ℝ x.raw)
  norm_smul_le c x := norm_smul_le c x.raw

/-- Construct an element of `ScaleSevenSpace` from seven families of scale coordinates on `Λ`. -/
def mkScaleSeven (w : SevenWeights)
    (u : ∀ k ∈ Λ, VU k) (p : ∀ k ∈ Λ, VP k) (r : ∀ k ∈ Λ, VR k)
    (pi : ∀ k ∈ Λ, VPi k) (phi : ∀ k ∈ Λ, VPhi k) (tau : ∀ k ∈ Λ, VT k)
    (s : ∀ k ∈ Λ, Vs k) :
    ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs where
  raw := WithLp.toLp 2 fun ⟨i, k, hk⟩ ↦
    match i with
    | ⟨0, _⟩ => √w.wU • u k hk
    | ⟨1, _⟩ => √w.wP • p k hk
    | ⟨2, _⟩ => √w.wR • r k hk
    | ⟨3, _⟩ => √w.wPi • pi k hk
    | ⟨4, _⟩ => √w.wPhi • phi k hk
    | ⟨5, _⟩ => √w.wT • tau k hk
    | ⟨_ + 6, _⟩ => √w.ws • s k hk

private def scaleSevenRawLinearEquiv :
    ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs ≃ₗ[ℝ]
      PiLp 2 (fun idx : Fin 7 × ↥Λ ↦
        ScaleSevenCoord VU VP VR VPi VPhi VT Vs idx.1 idx.2.1) where
  toFun x := x.raw
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun r := ⟨r⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl

/-- Finite-dimensionality of `ScaleSevenSpace` whenever all seven fiber families are
finite-dimensional. -/
instance instFiniteDimensionalScaleSevenSpace
    [∀ k, FiniteDimensional ℝ (VU k)] [∀ k, FiniteDimensional ℝ (VP k)]
    [∀ k, FiniteDimensional ℝ (VR k)] [∀ k, FiniteDimensional ℝ (VPi k)]
    [∀ k, FiniteDimensional ℝ (VPhi k)] [∀ k, FiniteDimensional ℝ (VT k)]
    [∀ k, FiniteDimensional ℝ (Vs k)] :
    FiniteDimensional ℝ (ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs) := by
  let eWindow :
      (∀ idx : Fin 7 × ↥Λ, ScaleSevenCoord VU VP VR VPi VPhi VT Vs idx.1 idx.2.1) ≃ₗ[ℝ]
      PiLp 2 (fun idx : Fin 7 × ↥Λ ↦
        ScaleSevenCoord VU VP VR VPi VPhi VT Vs idx.1 idx.2.1) :=
    (WithLp.linearEquiv 2 ℝ _).symm
  have hWindow : FiniteDimensional ℝ
      (PiLp 2 (fun idx : Fin 7 × ↥Λ ↦
        ScaleSevenCoord VU VP VR VPi VPhi VT Vs idx.1 idx.2.1)) :=
    eWindow.finiteDimensional
  exact scaleSevenRawLinearEquiv.symm.finiteDimensional

private lemma norm_inv_sqrt_smul_raw_le (i : Fin 7) (k : ℤ) (hk : k ∈ Λ) (a : ℝ)
    (D : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs) :
    ‖(√a)⁻¹ • D.raw (i, ⟨k, hk⟩)‖ ≤ (√a)⁻¹ * ‖D‖ := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg a))]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le D.raw (i, ⟨k, hk⟩))
    (inv_nonneg.mpr (Real.sqrt_nonneg a))

/-- Continuous linear projection onto the velocity coordinate at scale `k ∈ Λ`. -/
def coordUCLM (k : ℤ) (hk : k ∈ Λ) :
    ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs →L[ℝ] VU k :=
  LinearMap.mkContinuous
    { toFun := fun D ↦ (√w.wU)⁻¹ • D.raw (0, ⟨k, hk⟩)
      map_add' := fun a b ↦ smul_add (√w.wU)⁻¹ (a.raw (0, ⟨k, hk⟩)) (b.raw (0, ⟨k, hk⟩))
      map_smul' := fun c a ↦ smul_comm (√w.wU)⁻¹ c (a.raw (0, ⟨k, hk⟩)) }
    (√w.wU)⁻¹
    (norm_inv_sqrt_smul_raw_le 0 k hk w.wU)

/-- Continuous linear projection onto the active pressure coordinate at scale `k ∈ Λ`. -/
def coordPCLM (k : ℤ) (hk : k ∈ Λ) :
    ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs →L[ℝ] VP k :=
  LinearMap.mkContinuous
    { toFun := fun D ↦ (√w.wP)⁻¹ • D.raw (1, ⟨k, hk⟩)
      map_add' := fun a b ↦ smul_add (√w.wP)⁻¹ (a.raw (1, ⟨k, hk⟩)) (b.raw (1, ⟨k, hk⟩))
      map_smul' := fun c a ↦ smul_comm (√w.wP)⁻¹ c (a.raw (1, ⟨k, hk⟩)) }
    (√w.wP)⁻¹
    (norm_inv_sqrt_smul_raw_le 1 k hk w.wP)

/-- Continuous linear projection onto the Reynolds or covariance coordinate at scale `k ∈ Λ`. -/
def coordRCLM (k : ℤ) (hk : k ∈ Λ) :
    ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs →L[ℝ] VR k :=
  LinearMap.mkContinuous
    { toFun := fun D ↦ (√w.wR)⁻¹ • D.raw (2, ⟨k, hk⟩)
      map_add' := fun a b ↦ smul_add (√w.wR)⁻¹ (a.raw (2, ⟨k, hk⟩)) (b.raw (2, ⟨k, hk⟩))
      map_smul' := fun c a ↦ smul_comm (√w.wR)⁻¹ c (a.raw (2, ⟨k, hk⟩)) }
    (√w.wR)⁻¹
    (norm_inv_sqrt_smul_raw_le 2 k hk w.wR)

/-- Continuous linear projection onto the flux coordinate at scale `k ∈ Λ`. -/
def coordPiCLM (k : ℤ) (hk : k ∈ Λ) :
    ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs →L[ℝ] VPi k :=
  LinearMap.mkContinuous
    { toFun := fun D ↦ (√w.wPi)⁻¹ • D.raw (3, ⟨k, hk⟩)
      map_add' := fun a b ↦ smul_add (√w.wPi)⁻¹ (a.raw (3, ⟨k, hk⟩)) (b.raw (3, ⟨k, hk⟩))
      map_smul' := fun c a ↦ smul_comm (√w.wPi)⁻¹ c (a.raw (3, ⟨k, hk⟩)) }
    (√w.wPi)⁻¹
    (norm_inv_sqrt_smul_raw_le 3 k hk w.wPi)

/-- Continuous linear projection onto the energy or trace coordinate at scale `k ∈ Λ`. -/
def coordPhiCLM (k : ℤ) (hk : k ∈ Λ) :
    ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs →L[ℝ] VPhi k :=
  LinearMap.mkContinuous
    { toFun := fun D ↦ (√w.wPhi)⁻¹ • D.raw (4, ⟨k, hk⟩)
      map_add' := fun a b ↦ smul_add (√w.wPhi)⁻¹ (a.raw (4, ⟨k, hk⟩)) (b.raw (4, ⟨k, hk⟩))
      map_smul' := fun c a ↦ smul_comm (√w.wPhi)⁻¹ c (a.raw (4, ⟨k, hk⟩)) }
    (√w.wPhi)⁻¹
    (norm_inv_sqrt_smul_raw_le 4 k hk w.wPhi)

/-- Continuous linear projection onto the selected trace coordinate at scale `k ∈ Λ`. -/
def coordTCLM (k : ℤ) (hk : k ∈ Λ) :
    ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs →L[ℝ] VT k :=
  LinearMap.mkContinuous
    { toFun := fun D ↦ (√w.wT)⁻¹ • D.raw (5, ⟨k, hk⟩)
      map_add' := fun a b ↦ smul_add (√w.wT)⁻¹ (a.raw (5, ⟨k, hk⟩)) (b.raw (5, ⟨k, hk⟩))
      map_smul' := fun c a ↦ smul_comm (√w.wT)⁻¹ c (a.raw (5, ⟨k, hk⟩)) }
    (√w.wT)⁻¹
    (norm_inv_sqrt_smul_raw_le 5 k hk w.wT)

/-- Continuous linear projection onto the ledger slack coordinate at scale `k ∈ Λ`. -/
def coordsCLM (k : ℤ) (hk : k ∈ Λ) :
    ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs →L[ℝ] Vs k :=
  LinearMap.mkContinuous
    { toFun := fun D ↦ (√w.ws)⁻¹ • D.raw (6, ⟨k, hk⟩)
      map_add' := fun a b ↦ smul_add (√w.ws)⁻¹ (a.raw (6, ⟨k, hk⟩)) (b.raw (6, ⟨k, hk⟩))
      map_smul' := fun c a ↦ smul_comm (√w.ws)⁻¹ c (a.raw (6, ⟨k, hk⟩)) }
    (√w.ws)⁻¹
    (norm_inv_sqrt_smul_raw_le 6 k hk w.ws)

private lemma eq_of_inv_sqrt_smul_eq {F : Type*} [AddCommGroup F] [Module ℝ F]
    {a : ℝ} (ha : 0 < a) {x y : F} (h : (√a)⁻¹ • x = (√a)⁻¹ • y) :
    x = y := by
  have hne : √a ≠ 0 := Real.sqrt_ne_zero'.mpr ha
  simpa [smul_inv_smul₀ hne] using congrArg (fun z : F ↦ √a • z) h

/-- Extensionality for `ScaleSevenSpace` via its seven continuous linear coordinate projections. -/
@[ext]
theorem ScaleSevenSpace.ext {D₁ D₂ : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs}
    (hu : ∀ k (hk : k ∈ Λ), coordUCLM k hk D₁ = coordUCLM k hk D₂)
    (hp : ∀ k (hk : k ∈ Λ), coordPCLM k hk D₁ = coordPCLM k hk D₂)
    (hr : ∀ k (hk : k ∈ Λ), coordRCLM k hk D₁ = coordRCLM k hk D₂)
    (hpi : ∀ k (hk : k ∈ Λ), coordPiCLM k hk D₁ = coordPiCLM k hk D₂)
    (hphi : ∀ k (hk : k ∈ Λ), coordPhiCLM k hk D₁ = coordPhiCLM k hk D₂)
    (htau : ∀ k (hk : k ∈ Λ), coordTCLM k hk D₁ = coordTCLM k hk D₂)
    (hs : ∀ k (hk : k ∈ Λ), coordsCLM k hk D₁ = coordsCLM k hk D₂) :
    D₁ = D₂ := by
  cases D₁ with | mk r₁ =>
  cases D₂ with | mk r₂ =>
  congr 1
  ext ⟨i, k, hk⟩ : 1
  match i with
  | ⟨0, _⟩ => exact eq_of_inv_sqrt_smul_eq w.wU_pos (hu k hk)
  | ⟨1, _⟩ => exact eq_of_inv_sqrt_smul_eq w.wP_pos (hp k hk)
  | ⟨2, _⟩ => exact eq_of_inv_sqrt_smul_eq w.wR_pos (hr k hk)
  | ⟨3, _⟩ => exact eq_of_inv_sqrt_smul_eq w.wPi_pos (hpi k hk)
  | ⟨4, _⟩ => exact eq_of_inv_sqrt_smul_eq w.wPhi_pos (hphi k hk)
  | ⟨5, _⟩ => exact eq_of_inv_sqrt_smul_eq w.wT_pos (htau k hk)
  | ⟨n + 6, hlt⟩ =>
    have hn : n = 0 := by omega
    subst hn
    exact eq_of_inv_sqrt_smul_eq w.ws_pos (hs k hk)

@[simp, grind =]
theorem coordUCLM_mkScaleSeven (k : ℤ) (hk : k ∈ Λ)
    (u : ∀ k ∈ Λ, VU k) (p : ∀ k ∈ Λ, VP k) (r : ∀ k ∈ Λ, VR k)
    (pi : ∀ k ∈ Λ, VPi k) (phi : ∀ k ∈ Λ, VPhi k) (tau : ∀ k ∈ Λ, VT k)
    (s : ∀ k ∈ Λ, Vs k) :
    coordUCLM k hk (mkScaleSeven w u p r pi phi tau s) = u k hk := by
  have hne : √w.wU ≠ 0 := Real.sqrt_ne_zero'.mpr w.wU_pos
  change (√w.wU)⁻¹ • (√w.wU • u k hk) = u k hk
  exact inv_smul_smul₀ hne (u k hk)

@[simp, grind =]
theorem coordPCLM_mkScaleSeven (k : ℤ) (hk : k ∈ Λ)
    (u : ∀ k ∈ Λ, VU k) (p : ∀ k ∈ Λ, VP k) (r : ∀ k ∈ Λ, VR k)
    (pi : ∀ k ∈ Λ, VPi k) (phi : ∀ k ∈ Λ, VPhi k) (tau : ∀ k ∈ Λ, VT k)
    (s : ∀ k ∈ Λ, Vs k) :
    coordPCLM k hk (mkScaleSeven w u p r pi phi tau s) = p k hk := by
  have hne : √w.wP ≠ 0 := Real.sqrt_ne_zero'.mpr w.wP_pos
  change (√w.wP)⁻¹ • (√w.wP • p k hk) = p k hk
  exact inv_smul_smul₀ hne (p k hk)

@[simp, grind =]
theorem coordRCLM_mkScaleSeven (k : ℤ) (hk : k ∈ Λ)
    (u : ∀ k ∈ Λ, VU k) (p : ∀ k ∈ Λ, VP k) (r : ∀ k ∈ Λ, VR k)
    (pi : ∀ k ∈ Λ, VPi k) (phi : ∀ k ∈ Λ, VPhi k) (tau : ∀ k ∈ Λ, VT k)
    (s : ∀ k ∈ Λ, Vs k) :
    coordRCLM k hk (mkScaleSeven w u p r pi phi tau s) = r k hk := by
  have hne : √w.wR ≠ 0 := Real.sqrt_ne_zero'.mpr w.wR_pos
  change (√w.wR)⁻¹ • (√w.wR • r k hk) = r k hk
  exact inv_smul_smul₀ hne (r k hk)

@[simp, grind =]
theorem coordPiCLM_mkScaleSeven (k : ℤ) (hk : k ∈ Λ)
    (u : ∀ k ∈ Λ, VU k) (p : ∀ k ∈ Λ, VP k) (r : ∀ k ∈ Λ, VR k)
    (pi : ∀ k ∈ Λ, VPi k) (phi : ∀ k ∈ Λ, VPhi k) (tau : ∀ k ∈ Λ, VT k)
    (s : ∀ k ∈ Λ, Vs k) :
    coordPiCLM k hk (mkScaleSeven w u p r pi phi tau s) = pi k hk := by
  have hne : √w.wPi ≠ 0 := Real.sqrt_ne_zero'.mpr w.wPi_pos
  change (√w.wPi)⁻¹ • (√w.wPi • pi k hk) = pi k hk
  exact inv_smul_smul₀ hne (pi k hk)

@[simp, grind =]
theorem coordPhiCLM_mkScaleSeven (k : ℤ) (hk : k ∈ Λ)
    (u : ∀ k ∈ Λ, VU k) (p : ∀ k ∈ Λ, VP k) (r : ∀ k ∈ Λ, VR k)
    (pi : ∀ k ∈ Λ, VPi k) (phi : ∀ k ∈ Λ, VPhi k) (tau : ∀ k ∈ Λ, VT k)
    (s : ∀ k ∈ Λ, Vs k) :
    coordPhiCLM k hk (mkScaleSeven w u p r pi phi tau s) = phi k hk := by
  have hne : √w.wPhi ≠ 0 := Real.sqrt_ne_zero'.mpr w.wPhi_pos
  change (√w.wPhi)⁻¹ • (√w.wPhi • phi k hk) = phi k hk
  exact inv_smul_smul₀ hne (phi k hk)

@[simp, grind =]
theorem coordTCLM_mkScaleSeven (k : ℤ) (hk : k ∈ Λ)
    (u : ∀ k ∈ Λ, VU k) (p : ∀ k ∈ Λ, VP k) (r : ∀ k ∈ Λ, VR k)
    (pi : ∀ k ∈ Λ, VPi k) (phi : ∀ k ∈ Λ, VPhi k) (tau : ∀ k ∈ Λ, VT k)
    (s : ∀ k ∈ Λ, Vs k) :
    coordTCLM k hk (mkScaleSeven w u p r pi phi tau s) = tau k hk := by
  have hne : √w.wT ≠ 0 := Real.sqrt_ne_zero'.mpr w.wT_pos
  change (√w.wT)⁻¹ • (√w.wT • tau k hk) = tau k hk
  exact inv_smul_smul₀ hne (tau k hk)

@[simp, grind =]
theorem coordsCLM_mkScaleSeven (k : ℤ) (hk : k ∈ Λ)
    (u : ∀ k ∈ Λ, VU k) (p : ∀ k ∈ Λ, VP k) (r : ∀ k ∈ Λ, VR k)
    (pi : ∀ k ∈ Λ, VPi k) (phi : ∀ k ∈ Λ, VPhi k) (tau : ∀ k ∈ Λ, VT k)
    (s : ∀ k ∈ Λ, Vs k) :
    coordsCLM k hk (mkScaleSeven w u p r pi phi tau s) = s k hk := by
  have hne : √w.ws ≠ 0 := Real.sqrt_ne_zero'.mpr w.ws_pos
  change (√w.ws)⁻¹ • (√w.ws • s k hk) = s k hk
  exact inv_smul_smul₀ hne (s k hk)

private lemma weight_mul_inv_sqrt_smul_sq {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {a : ℝ} (ha : 0 < a) (v : F) :
    a * ‖(√a)⁻¹ • v‖ ^ 2 = ‖v‖ ^ 2 := by
  have hne : a ≠ 0 := ha.ne'
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg a)),
    mul_pow, inv_pow, Real.sq_sqrt ha.le, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Squared norm identity on `ScaleSevenSpace`: the squared norm equals the sum over `k ∈ Λ`
of the seven weighted squared coordinate norms. -/
theorem norm_scaleSevenSpace_sq (D : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs) :
    ‖D‖ ^ 2 = ∑ k ∈ Λ.attach,
      (w.wU * ‖coordUCLM k.1 k.2 D‖ ^ 2 +
       w.wP * ‖coordPCLM k.1 k.2 D‖ ^ 2 +
       w.wR * ‖coordRCLM k.1 k.2 D‖ ^ 2 +
       w.wPi * ‖coordPiCLM k.1 k.2 D‖ ^ 2 +
       w.wPhi * ‖coordPhiCLM k.1 k.2 D‖ ^ 2 +
       w.wT * ‖coordTCLM k.1 k.2 D‖ ^ 2 +
       w.ws * ‖coordsCLM k.1 k.2 D‖ ^ 2) := by
  change ‖D.raw‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type_right, Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fin.sum_univ_seven]
  have h0 : w.wU * ‖coordUCLM k.1 k.2 D‖ ^ 2 = ‖D.raw.ofLp (0, k)‖ ^ 2 :=
    weight_mul_inv_sqrt_smul_sq w.wU_pos (D.raw.ofLp (0, k))
  have h1 : w.wP * ‖coordPCLM k.1 k.2 D‖ ^ 2 = ‖D.raw.ofLp (1, k)‖ ^ 2 :=
    weight_mul_inv_sqrt_smul_sq w.wP_pos (D.raw.ofLp (1, k))
  have h2 : w.wR * ‖coordRCLM k.1 k.2 D‖ ^ 2 = ‖D.raw.ofLp (2, k)‖ ^ 2 :=
    weight_mul_inv_sqrt_smul_sq w.wR_pos (D.raw.ofLp (2, k))
  have h3 : w.wPi * ‖coordPiCLM k.1 k.2 D‖ ^ 2 = ‖D.raw.ofLp (3, k)‖ ^ 2 :=
    weight_mul_inv_sqrt_smul_sq w.wPi_pos (D.raw.ofLp (3, k))
  have h4 : w.wPhi * ‖coordPhiCLM k.1 k.2 D‖ ^ 2 = ‖D.raw.ofLp (4, k)‖ ^ 2 :=
    weight_mul_inv_sqrt_smul_sq w.wPhi_pos (D.raw.ofLp (4, k))
  have h5 : w.wT * ‖coordTCLM k.1 k.2 D‖ ^ 2 = ‖D.raw.ofLp (5, k)‖ ^ 2 :=
    weight_mul_inv_sqrt_smul_sq w.wT_pos (D.raw.ofLp (5, k))
  have h6 : w.ws * ‖coordsCLM k.1 k.2 D‖ ^ 2 = ‖D.raw.ofLp (6, k)‖ ^ 2 :=
    weight_mul_inv_sqrt_smul_sq w.ws_pos (D.raw.ofLp (6, k))
  rw [h0, h1, h2, h3, h4, h5, h6]

/-- Operator norm bound for `coordUCLM`. -/
theorem norm_coordUCLM_le (k : ℤ) (hk : k ∈ Λ) :
    ‖(coordUCLM k hk : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs →L[ℝ] VU k)‖ ≤ (√w.wU)⁻¹ :=
  LinearMap.mkContinuous_norm_le _ (inv_nonneg.mpr (Real.sqrt_nonneg _)) _

/-- Norm bound for `coordUCLM` in terms of the weighted norm on `ScaleSevenSpace`. -/
theorem norm_coordUCLM_apply_le (k : ℤ) (hk : k ∈ Λ)
    (D : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs) :
    ‖coordUCLM k hk D‖ ≤ (√w.wU)⁻¹ * ‖D‖ :=
  (coordUCLM k hk).le_opNorm D |>.trans
    (mul_le_mul_of_nonneg_right (norm_coordUCLM_le k hk) (norm_nonneg D))

/-- Subspace quotient distance `inf_{γ ∈ Γ} ‖D - γ‖` on `ScaleSevenSpace`. -/
abbrev scaleSevenQuotientDist
    (Γ : Submodule ℝ (ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs))
    (D : ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs) : ℝ :=
  subspaceQuotientDist Γ D

end ScaleSevenNormed

/-! ### 3. Bounded Coordinate Extraction from Intrinsic Norm to Model A -/

section CoordinateExtraction

variable {Λ : Finset ℤ} {w a : SevenWeights}
  {VU VP VR VPi VPhi VT Vs : ℤ → Type u}
  {UU PP RR FF EE TT SS : ℤ → Type v}
  [∀ k, NormedAddCommGroup (VU k)] [∀ k, NormedSpace ℝ (VU k)]
  [∀ k, NormedAddCommGroup (VP k)] [∀ k, NormedSpace ℝ (VP k)]
  [∀ k, NormedAddCommGroup (VR k)] [∀ k, NormedSpace ℝ (VR k)]
  [∀ k, NormedAddCommGroup (VPi k)] [∀ k, NormedSpace ℝ (VPi k)]
  [∀ k, NormedAddCommGroup (VPhi k)] [∀ k, NormedSpace ℝ (VPhi k)]
  [∀ k, NormedAddCommGroup (VT k)] [∀ k, NormedSpace ℝ (VT k)]
  [∀ k, NormedAddCommGroup (Vs k)] [∀ k, NormedSpace ℝ (Vs k)]
  [∀ k, NormedAddCommGroup (UU k)] [∀ k, NormedSpace ℝ (UU k)]
  [∀ k, NormedAddCommGroup (PP k)] [∀ k, NormedSpace ℝ (PP k)]
  [∀ k, NormedAddCommGroup (RR k)] [∀ k, NormedSpace ℝ (RR k)]
  [∀ k, NormedAddCommGroup (FF k)] [∀ k, NormedSpace ℝ (FF k)]
  [∀ k, NormedAddCommGroup (EE k)] [∀ k, NormedSpace ℝ (EE k)]
  [∀ k, NormedAddCommGroup (TT k)] [∀ k, NormedSpace ℝ (TT k)]
  [∀ k, NormedAddCommGroup (SS k)] [∀ k, NormedSpace ℝ (SS k)]

/-- Bounded coordinate extraction hypothesis from an intrinsic seven-component scale-window space
into a Model A seven-component coordinate space, preserving gauge subspaces and bounding each scale
coordinate norm with constants `βU, βP, βR, βPi, βPhi, βT, βs`. -/
structure IsBoundedCoordExtraction
    (LA : ScaleSevenSpace Λ a UU PP RR FF EE TT SS →ₗ[ℝ]
      ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs)
    (Γint : Submodule ℝ (ScaleSevenSpace Λ a UU PP RR FF EE TT SS))
    (Γloc : Submodule ℝ (ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs))
    (βU βP βR βPi βPhi βT βs : ℤ → ℝ) : Prop where
  /-- Coordinate bound on velocity extraction at each scale in `Λ`. -/
  bound_U : ∀ k (hk : k ∈ Λ) D, ‖coordUCLM k hk (LA D)‖ ≤ βU k * ‖coordUCLM k hk D‖
  /-- Coordinate bound on active pressure extraction at each scale in `Λ`. -/
  bound_P : ∀ k (hk : k ∈ Λ) D, ‖coordPCLM k hk (LA D)‖ ≤ βP k * ‖coordPCLM k hk D‖
  /-- Coordinate bound on Reynolds/covariance extraction at each scale in `Λ`. -/
  bound_R : ∀ k (hk : k ∈ Λ) D, ‖coordRCLM k hk (LA D)‖ ≤ βR k * ‖coordRCLM k hk D‖
  /-- Coordinate bound on flux extraction at each scale in `Λ`. -/
  bound_Pi : ∀ k (hk : k ∈ Λ) D, ‖coordPiCLM k hk (LA D)‖ ≤ βPi k * ‖coordPiCLM k hk D‖
  /-- Coordinate bound on energy/trace extraction at each scale in `Λ`. -/
  bound_Phi : ∀ k (hk : k ∈ Λ) D, ‖coordPhiCLM k hk (LA D)‖ ≤ βPhi k * ‖coordPhiCLM k hk D‖
  /-- Coordinate bound on selected trace extraction at each scale in `Λ`. -/
  bound_T : ∀ k (hk : k ∈ Λ) D, ‖coordTCLM k hk (LA D)‖ ≤ βT k * ‖coordTCLM k hk D‖
  /-- Coordinate bound on slack extraction at each scale in `Λ`. -/
  bound_s : ∀ k (hk : k ∈ Λ) D, ‖coordsCLM k hk (LA D)‖ ≤ βs k * ‖coordsCLM k hk D‖
  /-- Intrinsic gauge elements map into Model A localized gauge elements. -/
  maps_gauge : ∀ ζ ∈ Γint, LA ζ ∈ Γloc

private def scaleRatioMax (w a : SevenWeights) (βU βP βR βPi βPhi βT βs : ℤ → ℝ) (k : ℤ) : ℝ :=
  max (w.wU * (βU k) ^ 2 / a.wU)
    (max (w.wP * (βP k) ^ 2 / a.wP)
      (max (w.wR * (βR k) ^ 2 / a.wR)
        (max (w.wPi * (βPi k) ^ 2 / a.wPi)
          (max (w.wPhi * (βPhi k) ^ 2 / a.wPhi)
            (max (w.wT * (βT k) ^ 2 / a.wT)
              (w.ws * (βs k) ^ 2 / a.ws))))))

/-- Explicit sharp finite-window norm-comparison constant $C_{A \leftarrow \mathrm{int}} \ge 0$
defined as the square root of the maximum over $k \in \Lambda$ of the seven weighted ratio bounds
(defaulting to `0` on an empty window). -/
def coordExtractConst (Λ : Finset ℤ) (w a : SevenWeights)
    (βU βP βR βPi βPhi βT βs : ℤ → ℝ) : ℝ :=
  Real.sqrt
    (((Λ.sup fun k ↦ Real.toNNReal (scaleRatioMax w a βU βP βR βPi βPhi βT βs k)) : NNReal) : ℝ)

/-- Nonnegativity of `coordExtractConst`. -/
theorem coordExtractConst_nonneg (Λ : Finset ℤ) (w a : SevenWeights)
    (βU βP βR βPi βPhi βT βs : ℤ → ℝ) :
    0 ≤ coordExtractConst Λ w a βU βP βR βPi βPhi βT βs :=
  Real.sqrt_nonneg _

private lemma sq_le_of_norm_le_mul {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {x : X} {y : Y} {β : ℝ} (h : ‖x‖ ≤ β * ‖y‖) :
    ‖x‖ ^ 2 ≤ β ^ 2 * ‖y‖ ^ 2 := by
  have hsq : ‖x‖ ^ 2 ≤ (β * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg x) h 2
  simpa [mul_pow] using hsq

private lemma weighted_sq_le_ratio {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {wk ak β C : ℝ} (hwk : 0 < wk) (hak : 0 < ak)
    (hC : wk * β ^ 2 / ak ≤ C) {x : X} {y : Y} (hxy : ‖x‖ ≤ β * ‖y‖) :
    wk * ‖x‖ ^ 2 ≤ C * (ak * ‖y‖ ^ 2) := by
  have h1 : wk * ‖x‖ ^ 2 ≤ wk * (β ^ 2 * ‖y‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (sq_le_of_norm_le_mul hxy) hwk.le
  have h2 : wk * β ^ 2 ≤ C * ak := (div_le_iff₀ hak).mp hC
  have h3 : wk * (β ^ 2 * ‖y‖ ^ 2) ≤ C * (ak * ‖y‖ ^ 2) := by
    calc wk * (β ^ 2 * ‖y‖ ^ 2) = (wk * β ^ 2) * ‖y‖ ^ 2 := by ring
      _ ≤ (C * ak) * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = C * (ak * ‖y‖ ^ 2) := by ring
  exact h1.trans h3

/-- Under `IsBoundedCoordExtraction`, the Model A coordinate norm `‖LA D‖` is bounded by
`coordExtractConst ... * ‖D‖`. -/
theorem norm_coordExtract_le
    {LA : ScaleSevenSpace Λ a UU PP RR FF EE TT SS →ₗ[ℝ]
      ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs}
    {Γint : Submodule ℝ (ScaleSevenSpace Λ a UU PP RR FF EE TT SS)}
    {Γloc : Submodule ℝ (ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs)}
    {βU βP βR βPi βPhi βT βs : ℤ → ℝ}
    (hext : IsBoundedCoordExtraction LA Γint Γloc βU βP βR βPi βPhi βT βs)
    (D : ScaleSevenSpace Λ a UU PP RR FF EE TT SS) :
    ‖LA D‖ ≤ coordExtractConst Λ w a βU βP βR βPi βPhi βT βs * ‖D‖ := by
  let S : ℝ :=
    ((Λ.sup fun k ↦ Real.toNNReal (scaleRatioMax w a βU βP βR βPi βPhi βT βs k) : NNReal) : ℝ)
  have hS_nonneg : 0 ≤ S := NNReal.coe_nonneg _
  have hsq : ‖LA D‖ ^ 2 ≤ S * ‖D‖ ^ 2 := by
    rw [norm_scaleSevenSpace_sq, norm_scaleSevenSpace_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    let Rk := scaleRatioMax w a βU βP βR βPi βPhi βT βs k.1
    have hRk_nonneg : 0 ≤ Rk :=
      le_trans (div_nonneg (mul_nonneg w.wU_pos.le (sq_nonneg _)) a.wU_pos.le) (le_max_left _ _)
    have hRk_le_S : Rk ≤ S :=
      (Real.coe_toNNReal Rk hRk_nonneg).symm.trans_le
        (NNReal.coe_le_coe.mpr
          (Finset.le_sup (f := fun j ↦
            Real.toNNReal (scaleRatioMax w a βU βP βR βPi βPhi βT βs j)) k.2))
    have hU := weighted_sq_le_ratio w.wU_pos a.wU_pos
      ((le_max_left _ _).trans hRk_le_S) (hext.bound_U k.1 k.2 D)
    have hP := weighted_sq_le_ratio w.wP_pos a.wP_pos
      ((le_max_left _ _).trans ((le_max_right _ _).trans hRk_le_S)) (hext.bound_P k.1 k.2 D)
    have hR := weighted_sq_le_ratio w.wR_pos a.wR_pos
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hRk_le_S)))
      (hext.bound_R k.1 k.2 D)
    have hPi := weighted_sq_le_ratio w.wPi_pos a.wPi_pos
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans hRk_le_S)))) (hext.bound_Pi k.1 k.2 D)
    have hPhi := weighted_sq_le_ratio w.wPhi_pos a.wPhi_pos
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans hRk_le_S)))))
      (hext.bound_Phi k.1 k.2 D)
    have hT := weighted_sq_le_ratio w.wT_pos a.wT_pos
      ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans hRk_le_S)))))) (hext.bound_T k.1 k.2 D)
    have hs := weighted_sq_le_ratio w.ws_pos a.ws_pos
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans hRk_le_S)))))) (hext.bound_s k.1 k.2 D)
    linarith
  have hsq2 : ‖LA D‖ ^ 2 ≤ (coordExtractConst Λ w a βU βP βR βPi βPhi βT βs * ‖D‖) ^ 2 := by
    rw [mul_pow, coordExtractConst, Real.sq_sqrt hS_nonneg]
    exact hsq
  have hrhs_nonneg : 0 ≤ coordExtractConst Λ w a βU βP βR βPi βPhi βT βs * ‖D‖ :=
    mul_nonneg (coordExtractConst_nonneg Λ w a βU βP βR βPi βPhi βT βs) (norm_nonneg D)
  exact (le_abs_self _).trans ((sq_le_sq.mp hsq2).trans_eq (abs_of_nonneg hrhs_nonneg))

/-- Under `IsBoundedCoordExtraction`, the Model A baseline quotient distance is controlled by the
intrinsic quotient distance with constant `coordExtractConst`. -/
theorem scaleSevenQuotientDist_coordExtract_le
    {LA : ScaleSevenSpace Λ a UU PP RR FF EE TT SS →ₗ[ℝ]
      ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs}
    {Γint : Submodule ℝ (ScaleSevenSpace Λ a UU PP RR FF EE TT SS)}
    {Γloc : Submodule ℝ (ScaleSevenSpace Λ w VU VP VR VPi VPhi VT Vs)}
    {βU βP βR βPi βPhi βT βs : ℤ → ℝ}
    (hext : IsBoundedCoordExtraction LA Γint Γloc βU βP βR βPi βPhi βT βs)
    (D : ScaleSevenSpace Λ a UU PP RR FF EE TT SS) :
    scaleSevenQuotientDist Γloc (LA D) ≤
      coordExtractConst Λ w a βU βP βR βPi βPhi βT βs * scaleSevenQuotientDist Γint D := by
  change subspaceQuotientDist Γloc (LA D) ≤
    coordExtractConst Λ w a βU βP βR βPi βPhi βT βs * subspaceQuotientDist Γint D
  let C := coordExtractConst Λ w a βU βP βR βPi βPhi βT βs
  have hC : 0 ≤ C := coordExtractConst_nonneg Λ w a βU βP βR βPi βPhi βT βs
  rcases eq_or_lt_of_le hC with hC0 | hCpos
  · have hC_eq : coordExtractConst Λ w a βU βP βR βPi βPhi βT βs = 0 := hC0.symm
    have hzero : ‖LA D‖ = 0 := le_antisymm
      ((norm_coordExtract_le hext D).trans_eq (by rw [hC_eq, zero_mul])) (norm_nonneg _)
    have hLA0 : LA D = 0 := norm_eq_zero.mp hzero
    rw [hLA0, subspaceQuotientDist_zero, hC_eq, zero_mul]
  · change subspaceQuotientDist Γloc (LA D) ≤ C * subspaceQuotientDist Γint D
    rw [← div_le_iff₀' hCpos, subspaceQuotientDist_def]
    refine le_csInf ⟨‖D - (0 : ↥Γint)‖, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨ζ, rfl⟩
    rw [div_le_iff₀' hCpos]
    calc subspaceQuotientDist Γloc (LA D)
        ≤ ‖LA D - LA ζ.1‖ := subspaceQuotientDist_le_of_mem Γloc (LA D) (hext.maps_gauge ζ.1 ζ.2)
      _ = ‖LA (D - ζ.1)‖ := by rw [← map_sub]
      _ ≤ C * ‖D - ζ.1‖ := norm_coordExtract_le hext (D - ζ.1)

end CoordinateExtraction

end Papers.arxiv_2606_15456

end
