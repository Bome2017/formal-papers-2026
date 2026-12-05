module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Albach, Jean-François Barraud,
   Misha Bialy, Johanna Bimmermann, Ana Chávez Cáliz, Mihai Damian, Lina Deschamps, Umberto
   Hryniewicz, Vincent Humilière, Boris Khesin, Levin Maier, Agustin Moreno, Alexandru Oancea,
   Olga Paris-Romaskevich, Alfonso Sorrentino, Serge Tabachnikov, "Open problems in billiards
   and quantitative symplectic geometry", arXiv:2602.12896, https://arxiv.org/abs/2602.12896v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Symplectic.LocallyConformal
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Conformal and Locally Conformal Symplectic Dynamics (`Sorrentino.tex`)

Lean 4 formalization of the definitions, lemmas, and coordinate equations of motion in Alfonso
Sorrentino's contribution (`Contributions/Sorrentino.tex`,
lines 29–349) to *Open problems in billiards and quantitative symplectic geometry*
(`arXiv:2602.12896v1`):

1. **Conformal symplectic dynamics on `T*M` (`Sorrentino.tex`, Section 1, lines 29–75)**:
   - Reversing the sign of a conformal symplectic vector field `X` (`L_X σ = c • σ`) negates the
     conformal factor (`isConformalSymplecticVectorField_neg`).
   - On `T*ℝⁿ = EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`, the exact conformal
     symplectic Hamiltonian relation `ι_X ω - c λ = dH` (`isExactCSHamiltonianCoord`) is
     equivalent to the dissipative Hamilton equations `xDot = ∂_p H`, `pDot = -∂_x H - c p`
     (`isExactCSHamiltonianCoord_iff`), along which `H` dissipates at rate `-c ⟪p, ∂_p H⟫`
     (`hamiltonian_dissipation_rate`).
2. **Locally conformal symplectic (LCS) calculus (`Sorrentino.tex`, Section 2.1, lines 102–260)**:
   - Connects Sorrentino's Lemmas 1–4 and exact cotangent LCS structure directly to
     `PaperLib.Geometry.Symplectic.LocallyConformal` (`lichnerowiczDerivₗ_sq_zero_iff_isClosed`,
     `lichnerowiczDerivₗ_add_mextDeriv`, `lieDeriv_eq_lichnerowiczDeriv_interior_add`,
     `isLCSVectorFieldWith_iff_exists_const`,
     `isLocallyConformalSymplectic_twistedSymplecticForm_mpullback_proj`).
3. **LCS cotangent bundle equations of motion (`Sorrentino.tex`, Section 2.2, lines 274–349)**:
   - For an LCS vector field `X` on `(T*M, η, ω_η)` (`ω_η = -d_η λ`, `d_η(ι_X ω_η) = c • ω_η`),
     the one-form `ι_X ω_η + c • λ` is `d_η`-closed
     (`lichnerowiczDeriv_interior_add_smul_liouvilleForm_eq_zero`).
   - In local coordinates `(x, p) ∈ ℝⁿ × ℝⁿ` with `η = η_x · dx + η_p · dp` and `f - η(X) = c`,
     the exact LCS Hamiltonian relation `ι_X ω_η + c λ = d_η H` (`isExactLCSHamiltonianCoord`) is
     equivalent to Sorrentino's equations of motion (`isExactLCSHamiltonianCoord_iff`):
     `xDot = ∂_p H + (⟪p, xDot⟫ - H) η_p`, `pDot = -∂_x H + f p - (⟪p, xDot⟫ - H) η_x`,
     specializing when `η_p = 0` (`isExactLCSHamiltonianCoord_baseLee_iff`) and substituting
     `L(x, xDot) = ⟪p, xDot⟫ - H(x, p)` (`isExactLCSHamiltonianCoord_tonelli_iff`).

## Main declarations

- `Papers.arxiv_2602_12896.isConformalSymplecticVectorField_neg`,
  `Papers.arxiv_2602_12896.isExactCSHamiltonianCoord`,
  `Papers.arxiv_2602_12896.isExactCSHamiltonianCoord_iff`,
  `Papers.arxiv_2602_12896.hamiltonian_dissipation_rate`.
- `Papers.arxiv_2602_12896.lichnerowiczDeriv_interior_add_smul_liouvilleForm_eq_zero`,
  `Papers.arxiv_2602_12896.isExactLCSHamiltonianCoord`,
  `Papers.arxiv_2602_12896.isExactLCSHamiltonianCoord_iff`,
  `Papers.arxiv_2602_12896.isExactLCSHamiltonianCoord_baseLee_iff`,
  `Papers.arxiv_2602_12896.isExactLCSHamiltonianCoord_tonelli_iff`.

## Source correspondence

- `Contributions/Sorrentino.tex` (lines 29–349).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Bundle TauCeti
open scoped ContDiff Manifold InnerProductSpace

namespace Papers.arxiv_2602_12896

/-! ### Section 1: Global conformal symplectic dynamics on `T*M` -/

section GlobalCS

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Time-reversal symmetry (`Sorrentino.tex`, Remark 2(ii)): if `X` is a smooth conformal
symplectic vector field with scale `c`, then `-X` is conformal symplectic with scale `-c`. -/
theorem isConformalSymplecticVectorField_neg {σ : SmoothTwoForm I M} {c : ℝ}
    {X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    (hX : σ.IsConformalSymplecticVectorField c X) :
    σ.IsConformalSymplecticVectorField (-c) (-X) :=
  hX.neg (X.contMDiff.mdifferentiable (by decide))

end GlobalCS

section GlobalCSCoordinates

variable {n : ℕ}

/-- Coordinate form of the exact conformal symplectic Hamiltonian equation `ι_X ω - c λ = dH`
on `T*ℝⁿ = EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`:
`-pDot - c p = d_x H` and `xDot = d_p H`. -/
def isExactCSHamiltonianCoord (c : ℝ)
    (dHx dHp xDot pDot p : EuclideanSpace ℝ (Fin n)) : Prop :=
  -pDot - c • p = dHx ∧ xDot = dHp

/-- **Dissipative Hamilton equations (`Sorrentino.tex`, eq. (4))**:
`ι_X ω - c λ = dH` holds in coordinates if and only if `xDot = d_p H` and
`pDot = -d_x H - c p`. -/
theorem isExactCSHamiltonianCoord_iff (c : ℝ)
    (dHx dHp xDot pDot p : EuclideanSpace ℝ (Fin n)) :
    isExactCSHamiltonianCoord c dHx dHp xDot pDot p ↔
      xDot = dHp ∧ pDot = -dHx - c • p := by
  unfold isExactCSHamiltonianCoord
  constructor
  · rintro ⟨hp, hx⟩
    refine ⟨hx, ?_⟩
    rw [← hp]
    abel
  · rintro ⟨hx, hp⟩
    refine ⟨?_, hx⟩
    rw [hp]
    abel

/-- Along the dissipative Hamilton equations `xDot = d_p H`, `pDot = -d_x H - c p`, the directional
derivative `⟪d_x H, xDot⟫ + ⟪d_p H, pDot⟫` of `H` equals `-c ⟪p, d_p H⟫`. -/
theorem hamiltonian_dissipation_rate {c : ℝ}
    {dHx dHp xDot pDot p : EuclideanSpace ℝ (Fin n)}
    (h : isExactCSHamiltonianCoord c dHx dHp xDot pDot p) :
    ⟪dHx, xDot⟫_ℝ + ⟪dHp, pDot⟫_ℝ = -c * ⟪p, dHp⟫_ℝ := by
  obtain ⟨hx, hp⟩ := (isExactCSHamiltonianCoord_iff c dHx dHp xDot pDot p).1 h
  rw [hx, hp, inner_sub_right, inner_neg_right, inner_smul_right, real_inner_comm dHp dHx,
    real_inner_comm p dHp]
  ring

end GlobalCSCoordinates

/-! ### Section 2.2: Exact LCS cotangent bundles and equations of motion -/

section CotangentLCSForm

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **`d_η`-closedness of `ι_X ω_η + c λ` (`Sorrentino.tex`, eq. (11))**:
on `(T*M, η, ω_η)` with `ω_η = -d_η λ`, any vector field `X` satisfying
`d_η(ι_X ω_η) = c • ω_η` has `d_η(ι_X ω_η + c • λ) = 0`. -/
theorem lichnerowiczDeriv_interior_add_smul_liouvilleForm_eq_zero
    {η : SmoothForm (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (CotangentBundle I M) ℝ 1}
    {c : ℝ} {X : Cₛ^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ); E × (E →L[ℝ] ℝ),
      (TangentSpace (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) : CotangentBundle I M → Type _)⟯}
    (hX : SmoothForm.lichnerowiczDerivₗ η 1
        ((CotangentBundle.twistedSymplecticForm η).interior X) =
      c • CotangentBundle.twistedSymplecticForm η) :
    SmoothForm.lichnerowiczDerivₗ η 1
        ((CotangentBundle.twistedSymplecticForm η).interior X +
          c • CotangentBundle.liouvilleForm I M) = 0 := by
  rw [map_add, map_smul, hX, CotangentBundle.twistedSymplecticForm_def, smul_neg, neg_add_cancel]

end CotangentLCSForm

section LCSCoordinates

variable {n : ℕ}

/-- Coordinate form of the exact LCS Hamiltonian equation `ι_X ω_η + c λ = d_η H` on `T*ℝⁿ`
(`Sorrentino.tex`, eqs. (12)–(14)), where `f - η(X) = c`, `η = η_x · dx + η_p · dp`, and
`ω_η = -d_η λ = dx ∧ dp + η ∧ (p · dx)`:
`-pDot + f p - ⟪p, xDot⟫ η_x = d_x H - H η_x` and `xDot - ⟪p, xDot⟫ η_p = d_p H - H η_p`. -/
def isExactLCSHamiltonianCoord (f Hval : ℝ)
    (ηx ηp dHx dHp xDot pDot p : EuclideanSpace ℝ (Fin n)) : Prop :=
  -pDot + f • p - ⟪p, xDot⟫_ℝ • ηx = dHx - Hval • ηx ∧
    xDot - ⟪p, xDot⟫_ℝ • ηp = dHp - Hval • ηp

/-- **Complete coordinate equations of motion on an exact LCS cotangent bundle
(`Sorrentino.tex`, eq. (15))**: `ι_X ω_η + c λ = d_η H` holds if and only if
`xDot = d_p H + (⟪p, xDot⟫ - H) η_p` and `pDot = -d_x H + f p - (⟪p, xDot⟫ - H) η_x`. -/
theorem isExactLCSHamiltonianCoord_iff (f Hval : ℝ)
    (ηx ηp dHx dHp xDot pDot p : EuclideanSpace ℝ (Fin n)) :
    isExactLCSHamiltonianCoord f Hval ηx ηp dHx dHp xDot pDot p ↔
      xDot = dHp + (⟪p, xDot⟫_ℝ - Hval) • ηp ∧
        pDot = -dHx + f • p - (⟪p, xDot⟫_ℝ - Hval) • ηx := by
  unfold isExactLCSHamiltonianCoord
  constructor
  · rintro ⟨hp, hx⟩
    refine ⟨?_, ?_⟩
    · calc xDot = (xDot - ⟪p, xDot⟫_ℝ • ηp) + ⟪p, xDot⟫_ℝ • ηp := by abel
        _ = (dHp - Hval • ηp) + ⟪p, xDot⟫_ℝ • ηp := by rw [hx]
        _ = dHp + (⟪p, xDot⟫_ℝ - Hval) • ηp := by rw [sub_smul]; abel
    · calc pDot = -(-pDot + f • p - ⟪p, xDot⟫_ℝ • ηx) + f • p - ⟪p, xDot⟫_ℝ • ηx := by abel
        _ = -(dHx - Hval • ηx) + f • p - ⟪p, xDot⟫_ℝ • ηx := by rw [hp]
        _ = -dHx + f • p - (⟪p, xDot⟫_ℝ - Hval) • ηx := by rw [sub_smul]; abel
  · rintro ⟨hx, hp⟩
    refine ⟨?_, ?_⟩
    · rw [hp, sub_smul]; abel
    · calc xDot - ⟪p, xDot⟫_ℝ • ηp
          = (dHp + (⟪p, xDot⟫_ℝ - Hval) • ηp) - ⟪p, xDot⟫_ℝ • ηp :=
            congrArg (· - ⟪p, xDot⟫_ℝ • ηp) hx
        _ = dHp - Hval • ηp := by rw [sub_smul]; abel

/-- **Base-pullback specialization (`Sorrentino.tex`, eq. (16))**: when `η = π^* η₀` is pulled
back from the base (`η_p = 0`), the equations simplify to `xDot = d_p H` and
`pDot = -d_x H + f p - (⟪p, xDot⟫ - H) η_x`. -/
theorem isExactLCSHamiltonianCoord_baseLee_iff (f Hval : ℝ)
    (ηx dHx dHp xDot pDot p : EuclideanSpace ℝ (Fin n)) :
    isExactLCSHamiltonianCoord f Hval ηx 0 dHx dHp xDot pDot p ↔
      xDot = dHp ∧ pDot = -dHx + f • p - (⟪p, xDot⟫_ℝ - Hval) • ηx := by
  rw [isExactLCSHamiltonianCoord_iff]
  simp

/-- **Tonelli Lagrangian form (`Sorrentino.tex`, eq. (17))**: substituting the Legendre identity
`L = ⟪p, xDot⟫ - H` when `η_p = 0` yields `xDot = d_p H` and `pDot = -d_x H + f p - L η_x`. -/
theorem isExactLCSHamiltonianCoord_tonelli_iff (f Hval Lval : ℝ)
    (ηx dHx dHp xDot pDot p : EuclideanSpace ℝ (Fin n))
    (hL : Lval = ⟪p, xDot⟫_ℝ - Hval) :
    isExactLCSHamiltonianCoord f Hval ηx 0 dHx dHp xDot pDot p ↔
      xDot = dHp ∧ pDot = -dHx + f • p - Lval • ηx := by
  rw [isExactLCSHamiltonianCoord_baseLee_iff, hL]

end LCSCoordinates

end Papers.arxiv_2602_12896
