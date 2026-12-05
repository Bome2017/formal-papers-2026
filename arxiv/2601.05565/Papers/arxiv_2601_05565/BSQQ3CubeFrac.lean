module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pengyu Sun, Cheng Zhang, Frank Nijhoff, "On
   consistency around a $3 \times 3\times 3$ cube and Q3 analogue of the lattice Boussinesq
   equation", arXiv:2601.05565 (v1), https://arxiv.org/abs/2601.05565. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_05565.Defs
public import Papers.arxiv_2601_05565.BSQQ3
public import Papers.arxiv_2601_05565.BSQQ3Properties

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generic Fraction-Field Cube Consistency for Lattice BSQ-Q3

Fraction-field (`FracPoly 15`) and rational-localization (`RatLoc`) infrastructure for Theorem 4.1
(`main.tex:1792–1798`) of Sun–Zhang–Nijhoff (`arXiv:2601.05565v1`), establishing the `3 × 3` Lax
gauge cube consistency identity `frac_bsqQ3_cube_consistency` in `FracPoly 15` over an explicit
nondegenerate `ℚ` seed `bsqCubeSeed`.

## Main declarations

* `bsqSideDen`, `bsqUVDen`, `bsqZDen`: polynomial denominators of `\eqref{eq:tz}`, `\eqref{eq:hz}`,
  `\eqref{eq:thuu}`, `\eqref{eq:thv}`, and `\eqref{eq:thzz}`.
* `bsqFracX`, `bsqVarLoc`, `sideZLoc`, `stepULoc`, `stepVLoc`, `stepZLoc`: `RatLoc` constructors
  and ring-homomorphism transport lemmas.
* `frac_bsqQ3_cube_consistency`: unconditional 3D consistency of the BSQ-Q3 evolution maps in
  `FracPoly 15`.

## Source correspondence

* `main.tex` (`arXiv:2601.05565v1`):
  - Theorem 4.1 (lines 1792–1798): algebraic fraction-field identity `frac_bsqQ3_cube_consistency`.
-/

public section

namespace Papers.arxiv_2601_05565

/-! ### 1. Cube denominators and `RatLoc` constructors -/

section Denominators

variable {R : Type*} [CommRing R]

/-- Denominator of the side equation `bsqQ3SideZT` (`\eqref{eq:tz}`). -/
def bsqSideDen (p q α Δ u ut v vt z : R) : R :=
  let fu := bsqFu (bsqSig3 q α) (bsqS3 p α) u ut
  let fv := bsqFv (bsqSig3 q α) (bsqS3 p α) v vt
  let r := bsqR p q
  (-fu ^ 2 - r * (u * fu + fv) - r ^ 2 * v) * z - fu * fv - r * u * fv - r ^ 2 * Δ

theorem bsqSideDen_def (p q α Δ u ut v vt z : R) :
    bsqSideDen p q α Δ u ut v vt z =
      let fu := bsqFu (bsqSig3 q α) (bsqS3 p α) u ut
      let fv := bsqFv (bsqSig3 q α) (bsqS3 p α) v vt
      let r := bsqR p q
      (-fu ^ 2 - r * (u * fu + fv) - r ^ 2 * v) * z - fu * fv - r * u * fv - r ^ 2 * Δ := by
  rfl

/-- Denominator of `bsqQ3StepU` and `bsqQ3StepV` (`\eqref{eq:thuu}`, `\eqref{eq:thv}`). -/
def bsqUVDen (p q α β u ut uh v vt vh z : R) : R :=
  let fu := bsqFu (bsqSig3 q α) (bsqS3 p α) u ut
  let fv := bsqFv (bsqSig3 q α) (bsqS3 p α) v vt
  let gu := bsqGu (bsqTau3 q β) (bsqT3 p β) u uh
  let gv := bsqGv (bsqTau3 q β) (bsqT3 p β) v vh
  bsqS3 p α * bsqT3 p β * ((gu - fu) * z + gv - fv)

theorem bsqUVDen_def (p q α β u ut uh v vt vh z : R) :
    bsqUVDen p q α β u ut uh v vt vh z =
      let fu := bsqFu (bsqSig3 q α) (bsqS3 p α) u ut
      let fv := bsqFv (bsqSig3 q α) (bsqS3 p α) v vt
      let gu := bsqGu (bsqTau3 q β) (bsqT3 p β) u uh
      let gv := bsqGv (bsqTau3 q β) (bsqT3 p β) v vh
      bsqS3 p α * bsqT3 p β * ((gu - fu) * z + gv - fv) := by
  rfl

/-- Denominator of `bsqQ3StepZ` (`\eqref{eq:thzz}`). -/
def bsqZDen (p q α β Δ u ut uh v vt vh : R) : R :=
  let fu := bsqFu (bsqSig3 q α) (bsqS3 p α) u ut
  let fv := bsqFv (bsqSig3 q α) (bsqS3 p α) v vt
  let gu := bsqGu (bsqTau3 q β) (bsqT3 p β) u uh
  let gv := bsqGv (bsqTau3 q β) (bsqT3 p β) v vh
  let s3 := bsqS3 p α; let t3 := bsqT3 p β; let r := bsqR p q; let rho := bsqRho α β
  s3 * gu * (fv * gu - fu * gv) + t3 * fu * (fu * gv - fv * gu) -
    r ^ 2 * rho * (gu - fu) * Δ + r * rho * u * (fu * gv - fv * gu) -
    r * s3 * t3 * (vh - vt) * (fv - gv)

theorem bsqZDen_def (p q α β Δ u ut uh v vt vh : R) :
    bsqZDen p q α β Δ u ut uh v vt vh =
      let fu := bsqFu (bsqSig3 q α) (bsqS3 p α) u ut
      let fv := bsqFv (bsqSig3 q α) (bsqS3 p α) v vt
      let gu := bsqGu (bsqTau3 q β) (bsqT3 p β) u uh
      let gv := bsqGv (bsqTau3 q β) (bsqT3 p β) v vh
      let s3 := bsqS3 p α; let t3 := bsqT3 p β; let r := bsqR p q; let rho := bsqRho α β
      s3 * gu * (fv * gu - fu * gv) + t3 * fu * (fu * gv - fv * gu) -
        r ^ 2 * rho * (gu - fu) * Δ + r * rho * u * (fu * gv - fv * gu) -
        r * s3 * t3 * (vh - vt) * (fv - gv) := by
  rfl

end Denominators

section RatLocBSQ

/-- Coordinate generator `X_i` in the `15`-variable fraction field `FracPoly 15`. -/
noncomputable def bsqFracX (i : Fin 15) : FracPoly 15 :=
  algebraMap (RatPoly 15) (FracPoly 15) (MvPolynomial.X i)

theorem bsqFracX_def (i : Fin 15) :
    bsqFracX i = algebraMap (RatPoly 15) (FracPoly 15) (MvPolynomial.X i) := by
  rfl

/-- Coordinate generator `X_i` in the rational localization `RatLoc vals`. -/
noncomputable def bsqVarLoc {K : Type*} [Field K] {n : ℕ} (vals : Fin n → K) (i : Fin n) :
    RatLoc vals :=
  algebraMap (RatPoly n) (RatLoc vals) (MvPolynomial.X i)

theorem bsqVarLoc_π {K : Type*} [Field K] {n : ℕ} (vals : Fin n → K) (i : Fin n) :
    ratLiftπ vals (bsqVarLoc vals i) = vals i := by
  simp [bsqVarLoc]

theorem bsqVarLoc_ι {K : Type*} [Field K] {n : ℕ} (vals : Fin n → K) (i : Fin n) :
    ratLiftι vals (bsqVarLoc vals i) = algebraMap (RatPoly n) (FracPoly n) (MvPolynomial.X i) := by
  simp [bsqVarLoc]

theorem ratLiftπ_ne_zero_imp_ratLiftι_ne_zero {K : Type*} [Field K] {n : ℕ}
    (vals : Fin n → K) {b : RatLoc vals} (hb : ratLiftπ vals b ≠ 0) :
    ratLiftι vals b ≠ 0 := fun h ↦
  hb (by have := ratLiftι_injective vals (h.trans (map_zero _).symm); rw [this, map_zero])

theorem bsqSideZT_eq_num_div_den {F : Type*} [Field F] (p q α Δ u ut v vt z : F) :
    let fu := bsqFu (bsqSig3 q α) (bsqS3 p α) u ut
    let fv := bsqFv (bsqSig3 q α) (bsqS3 p α) v vt
    let r := bsqR p q
    bsqQ3SideZT p q α Δ u ut v vt z =
      ((fu * fv + r * u * fv + r ^ 2 * Δ) * z + fv ^ 2 + r * (v * fv - fu * Δ)) /
        bsqSideDen p q α Δ u ut v vt z := by
  simp only [bsqQ3SideZT_def, bsqQ3SideZTVal_def, bsqSideZMap_def, bsqSideDen_def]

theorem bsqSideZH_eq_bsqSideZT {R : Type*} [Field R] (p q β Δ u uh v vh z : R) :
    bsqQ3SideZH p q β Δ u uh v vh z = bsqQ3SideZT p q β Δ u uh v vh z := by
  simp only [bsqQ3SideZH_def, bsqQ3SideZT_def, bsqQ3SideZHVal_def, bsqQ3SideZTVal_def,
    bsqT3_eq_bsqS3, bsqTau3_eq_bsqSig3, bsqGu_eq_bsqFu, bsqGv_eq_bsqFv]

variable {K : Type*} [Field K] {n : ℕ} (vals : Fin n → K)

/-- `RatLoc` lift of `bsqQ3SideZT`. -/
noncomputable def sideZLoc (p q α Δ u ut v vt z : RatLoc vals) : RatLoc vals :=
  let fu := bsqFu (bsqSig3 q α) (bsqS3 p α) u ut
  let fv := bsqFv (bsqSig3 q α) (bsqS3 p α) v vt
  let r := bsqR p q
  ratDiv vals ((fu * fv + r * u * fv + r ^ 2 * Δ) * z + fv ^ 2 + r * (v * fv - fu * Δ))
    (bsqSideDen p q α Δ u ut v vt z)

theorem sideZLoc_map {F : Type*} [Field F] (f : RatLoc vals →+* F)
    (hf : ∀ a b, ratLiftπ vals b ≠ 0 → f (ratDiv vals a b) = f a / f b)
    {p q α Δ u ut v vt z : RatLoc vals}
    (hd : ratLiftπ vals (bsqSideDen p q α Δ u ut v vt z) ≠ 0) :
    f (sideZLoc vals p q α Δ u ut v vt z) =
      bsqQ3SideZT (f p) (f q) (f α) (f Δ) (f u) (f ut) (f v) (f vt) (f z) := by
  dsimp only [sideZLoc]
  rw [hf _ _ hd, bsqSideZT_eq_num_div_den]
  simp only [bsqSideDen_def, bsqFu_def, bsqFv_def, bsqSig3_def, bsqS3_def, bsqR_def,
    map_sub, map_add, map_mul, map_neg, map_pow]

/-- `RatLoc` lift of `bsqQ3StepU`. -/
noncomputable def stepULoc (p q α β Δ u ut uh v vt vh z : RatLoc vals) : RatLoc vals :=
  let s3 := bsqS3 p α; let sig3 := bsqSig3 q α
  let t3 := bsqT3 p β; let tau3 := bsqTau3 q β
  let r := bsqR p q; let rho := bsqRho α β
  let fu := bsqFu sig3 s3 u ut; let fv := bsqFv sig3 s3 v vt
  let gu := bsqGu tau3 t3 u uh; let gv := bsqGv tau3 t3 v vh
  ratDiv vals (s3 * t3 * (ut * gu - uh * fu - r * (vh - vt)) * z +
    s3 * t3 * (ut * gv - uh * fv) - rho * r ^ 2 * Δ)
    (bsqUVDen p q α β u ut uh v vt vh z)

theorem stepULoc_map {F : Type*} [Field F] (f : RatLoc vals →+* F)
    (hf : ∀ a b, ratLiftπ vals b ≠ 0 → f (ratDiv vals a b) = f a / f b)
    {p q α β Δ u ut uh v vt vh z : RatLoc vals}
    (hd : ratLiftπ vals (bsqUVDen p q α β u ut uh v vt vh z) ≠ 0) :
    f (stepULoc vals p q α β Δ u ut uh v vt vh z) =
      bsqQ3StepU (f p) (f q) (f α) (f β) (f Δ) (f u) (f ut) (f uh)
        (f v) (f vt) (f vh) (f z) := by
  dsimp only [stepULoc]
  rw [hf _ _ hd, bsqQ3StepU_def, bsqQ3StepUVal_def]
  simp only [bsqUVDen_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def,
    bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def,
    map_sub, map_add, map_mul, map_pow]

/-- `RatLoc` lift of `bsqQ3StepV`. -/
noncomputable def stepVLoc (p q α β Δ u ut uh v vt vh z : RatLoc vals) : RatLoc vals :=
  let s3 := bsqS3 p α; let sig3 := bsqSig3 q α
  let t3 := bsqT3 p β; let tau3 := bsqTau3 q β
  let r := bsqR p q; let rho := bsqRho α β
  let fu := bsqFu sig3 s3 u ut; let fv := bsqFv sig3 s3 v vt
  let gu := bsqGu tau3 t3 u uh; let gv := bsqGv tau3 t3 v vh
  ratDiv vals ((s3 * t3 * (sig3 * vh * (ut - u) - tau3 * vt * (uh - u)) - rho * r ^ 2 * Δ) * z +
    s3 * t3 * (vt * gv - vh * fv) + r * (tau3 * fu - sig3 * gu) * Δ)
    (bsqUVDen p q α β u ut uh v vt vh z)

theorem stepVLoc_map {F : Type*} [Field F] (f : RatLoc vals →+* F)
    (hf : ∀ a b, ratLiftπ vals b ≠ 0 → f (ratDiv vals a b) = f a / f b)
    {p q α β Δ u ut uh v vt vh z : RatLoc vals}
    (hd : ratLiftπ vals (bsqUVDen p q α β u ut uh v vt vh z) ≠ 0) :
    f (stepVLoc vals p q α β Δ u ut uh v vt vh z) =
      bsqQ3StepV (f p) (f q) (f α) (f β) (f Δ) (f u) (f ut) (f uh)
        (f v) (f vt) (f vh) (f z) := by
  dsimp only [stepVLoc]
  rw [hf _ _ hd, bsqQ3StepV_def, bsqQ3StepVVal_def]
  simp only [bsqUVDen_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def,
    bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def,
    map_sub, map_add, map_mul, map_pow]

/-- `RatLoc` lift of `bsqQ3StepZ`. -/
noncomputable def stepZLoc (p q α β Δ u ut uh v vt vh : RatLoc vals) : RatLoc vals :=
  let s3 := bsqS3 p α; let sig3 := bsqSig3 q α
  let t3 := bsqT3 p β; let tau3 := bsqTau3 q β
  let r := bsqR p q; let rho := bsqRho α β
  let fu := bsqFu sig3 s3 u ut; let fv := bsqFv sig3 s3 v vt
  let gu := bsqGu tau3 t3 u uh; let gv := bsqGv tau3 t3 v vh
  ratDiv vals ((tau3 * fv - sig3 * gv) *
      (fv * gu - gv * fu + r * ((fv - gv) * u - (fu - gu) * v)) -
    (r * (sig3 * gu - tau3 * fu) * (fu - gu) + r ^ 2 * rho * (gv - fv)) * Δ)
    (bsqZDen p q α β Δ u ut uh v vt vh)

theorem stepZLoc_map {F : Type*} [Field F] (f : RatLoc vals →+* F)
    (hf : ∀ a b, ratLiftπ vals b ≠ 0 → f (ratDiv vals a b) = f a / f b)
    {p q α β Δ u ut uh v vt vh : RatLoc vals}
    (hd : ratLiftπ vals (bsqZDen p q α β Δ u ut uh v vt vh) ≠ 0) :
    f (stepZLoc vals p q α β Δ u ut uh v vt vh) =
      bsqQ3StepZ (f p) (f q) (f α) (f β) (f Δ) (f u) (f ut) (f uh)
        (f v) (f vt) (f vh) := by
  dsimp only [stepZLoc]
  rw [hf _ _ hd, bsqQ3StepZ_def, bsqQ3StepZVal_def]
  simp only [bsqZDen_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def,
    bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def,
    map_sub, map_add, map_mul, map_pow]

end RatLocBSQ

/-! ### 2. Gauge step helpers and nondegenerate `ℚ` seed -/

section GaugeCubeFrac

private def bsqCubeSeed : Fin 15 → ℚ :=
  ![2, 1, 0, -1, -2, 1, 1, 2, 0, -1, 1, 0, 3, 2, 2]

private lemma bsqSeedLoc_π (i : Fin 15) :
    ratLiftπ bsqCubeSeed (bsqVarLoc bsqCubeSeed i) = bsqCubeSeed i :=
  bsqVarLoc_π bsqCubeSeed i

private lemma bsqSeedLoc_ι (i : Fin 15) :
    ratLiftι bsqCubeSeed (bsqVarLoc bsqCubeSeed i) = bsqFracX i :=
  bsqVarLoc_ι bsqCubeSeed i

private lemma gaugeStep_02_ne_zero {F : Type*} [Field F] (w y w' x' p q α : F)
    (G : Matrix (Fin 3) (Fin 3) F) (hs : bsqS3 p α ≠ 0) (hg02 : G 0 2 ≠ 0)
    (hden : bsqSideDen p q α G.det (gaugeU G)
      (gaugeU (gaugeStep (bsqGaugeLaxMat w y w' x' p α) (bsqGaugeLaxMat w y w' x' q α) G))
      (gaugeV G)
      (gaugeV (gaugeStep (bsqGaugeLaxMat w y w' x' p α) (bsqGaugeLaxMat w y w' x' q α) G))
      (gaugeZ G) ≠ 0) :
    gaugeStep (bsqGaugeLaxMat w y w' x' p α) (bsqGaugeLaxMat w y w' x' q α) G 0 2 ≠ 0 := by
  let Gt := gaugeStep (bsqGaugeLaxMat w y w' x' p α) (bsqGaugeLaxMat w y w' x' q α) G
  have h02 : bsqS3 p α * Gt 0 2 =
      -G 0 0 * w' - G 0 1 * w' ^ 2 - G 0 2 * w' * x' + G 1 0 + G 1 1 * w' + G 1 2 * x' := by
    dsimp only [Gt]
    rw [gaugeStep_def, bsqGaugeLaxMat_inv, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hs, one_mul]
    simp only [Matrix.mul_apply, Fin.sum_univ_three, bsqGaugeLaxMat_def, Matrix.adjugate_fin_three,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  have hfu := gaugeU_gaugeStep w y w' x' p q α G hs
  have hfv := gaugeV_gaugeStep w y w' x' p q α G hs
  have hz : G 0 2 * gaugeZ G = minor3 G 2 0 := by rw [gaugeZ_def]; field_simp
  have hfac : G 0 2 * bsqSideDen p q α G.det (gaugeU G) (gaugeU Gt) (gaugeV G) (gaugeV Gt)
      (gaugeZ G) = bsqR p q ^ 2 * (G 0 1 * minor3 G 2 0 + G 0 2 * minor3 G 1 0) *
      (bsqS3 p α * Gt 0 2) := by
    rw [bsqSideDen_def]
    dsimp only
    calc G 0 2 * ((-bsqFu (bsqSig3 q α) (bsqS3 p α) (gaugeU G) (gaugeU Gt) ^ 2 -
            bsqR p q * (gaugeU G * bsqFu (bsqSig3 q α) (bsqS3 p α) (gaugeU G) (gaugeU Gt) +
              bsqFv (bsqSig3 q α) (bsqS3 p α) (gaugeV G) (gaugeV Gt)) -
            bsqR p q ^ 2 * gaugeV G) * gaugeZ G -
          bsqFu (bsqSig3 q α) (bsqS3 p α) (gaugeU G) (gaugeU Gt) *
            bsqFv (bsqSig3 q α) (bsqS3 p α) (gaugeV G) (gaugeV Gt) -
          bsqR p q * gaugeU G * bsqFv (bsqSig3 q α) (bsqS3 p α) (gaugeV G) (gaugeV Gt) -
          bsqR p q ^ 2 * G.det)
        = (-bsqFu (bsqSig3 q α) (bsqS3 p α) (gaugeU G) (gaugeU Gt) ^ 2 -
              bsqR p q * (gaugeU G * bsqFu (bsqSig3 q α) (bsqS3 p α) (gaugeU G) (gaugeU Gt) +
                bsqFv (bsqSig3 q α) (bsqS3 p α) (gaugeV G) (gaugeV Gt)) -
              bsqR p q ^ 2 * gaugeV G) * (G 0 2 * gaugeZ G) -
            G 0 2 * (bsqFu (bsqSig3 q α) (bsqS3 p α) (gaugeU G) (gaugeU Gt) *
                bsqFv (bsqSig3 q α) (bsqS3 p α) (gaugeV G) (gaugeV Gt) +
              bsqR p q * gaugeU G * bsqFv (bsqSig3 q α) (bsqS3 p α) (gaugeV G) (gaugeV Gt) +
              bsqR p q ^ 2 * G.det) := by ring
      _ = _ := by
          rw [hz, hfu, hfv, h02, gaugeU_apply, gaugeV_apply, Matrix.det_fin_three]
          simp only [minor3_zero_zero, minor3_one_zero, minor3_two_zero]; ring
  intro hgt0
  have h0 : G 0 2 * bsqSideDen p q α G.det (gaugeU G) (gaugeU Gt) (gaugeV G) (gaugeV Gt)
      (gaugeZ G) = 0 := by
    rw [hfac, show Gt 0 2 = 0 from hgt0, mul_zero, mul_zero]
  exact mul_ne_zero hg02 hden h0

private lemma gaugeCompatTransfer {F : Type*} [Field F]
    {U_a0p U_a0q U_b0p U_b0q U_a1p U_a1q U_b1p U_b1q
      G0 Ga Gb Gab : Matrix (Fin 3) (Fin 3) F}
    (hGa : Ga * U_a0p = U_a0q * G0) (hGb : Gb * U_b0p = U_b0q * G0)
    (hGab : Gab * U_b1p = U_b1q * Ga)
    (hcP : U_b1p * U_a0p = U_a1p * U_b0p) (hcQ : U_b1q * U_a0q = U_a1q * U_b0q)
    (hUa0 : U_a0p.det ≠ 0) (hUb1 : U_b1p.det ≠ 0) :
    Gab * U_a1p = U_a1q * Gb := by
  have hmul : (Gab * U_a1p) * U_b0p = (U_a1q * Gb) * U_b0p := by
    calc (Gab * U_a1p) * U_b0p
        = Gab * (U_a1p * U_b0p) := Matrix.mul_assoc _ _ _
      _ = Gab * (U_b1p * U_a0p) := by rw [hcP]
      _ = (Gab * U_b1p) * U_a0p := (Matrix.mul_assoc _ _ _).symm
      _ = (U_b1q * Ga) * U_a0p := by rw [hGab]
      _ = U_b1q * (Ga * U_a0p) := Matrix.mul_assoc _ _ _
      _ = U_b1q * (U_a0q * G0) := by rw [hGa]
      _ = (U_b1q * U_a0q) * G0 := (Matrix.mul_assoc _ _ _).symm
      _ = (U_a1q * U_b0q) * G0 := by rw [hcQ]
      _ = U_a1q * (U_b0q * G0) := Matrix.mul_assoc _ _ _
      _ = U_a1q * (Gb * U_b0p) := by rw [← hGb]
      _ = (U_a1q * Gb) * U_b0p := (Matrix.mul_assoc _ _ _).symm
  have hUb0_ne : U_b0p.det ≠ 0 := by
    have hdet : U_b1p.det * U_a0p.det = U_a1p.det * U_b0p.det := by
      simpa [Matrix.det_mul] using congrArg Matrix.det hcP
    intro h0; rw [h0, mul_zero] at hdet; exact mul_ne_zero hUb1 hUa0 hdet
  calc Gab * U_a1p
      = (Gab * U_a1p) * (U_b0p * U_b0p⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hUb0_ne.isUnit, Matrix.mul_one]
    _ = ((Gab * U_a1p) * U_b0p) * U_b0p⁻¹ := (Matrix.mul_assoc _ _ _).symm
    _ = ((U_a1q * Gb) * U_b0p) * U_b0p⁻¹ := by rw [hmul]
    _ = (U_a1q * Gb) * (U_b0p * U_b0p⁻¹) := Matrix.mul_assoc _ _ _
    _ = U_a1q * Gb := by rw [Matrix.mul_nonsing_inv _ hUb0_ne.isUnit, Matrix.mul_one]

private lemma lpBSQ_cube_top_edges_eq {F : Type*} [Field F]
    (wt xt wh xh wb xb α β γ : F)
    (hwh_wt : wh - wt ≠ 0) (hwb_wt : wb - wt ≠ 0) (hwb_wh : wb - wh ≠ 0) :
    let wth := (xh - xt) / (wh - wt); let xth := (β ^ 3 - α ^ 3) / (wh - wt)
    let wtb := (xb - xt) / (wb - wt); let xtb := (γ ^ 3 - α ^ 3) / (wb - wt)
    let whb := (xb - xh) / (wb - wh); let xhb := (γ ^ 3 - β ^ 3) / (wb - wh)
    let wthb_L := (xtb - xth) / (wtb - wth)
    let xthb_L := wt * wthb_L - 0 + (γ ^ 3 - β ^ 3) / (wtb - wth)
    let wthb_M := (xhb - xth) / (whb - wth)
    let xthb_M := wh * wthb_M - 0 + (γ ^ 3 - α ^ 3) / (whb - wth)
    let wthb_N := (xhb - xtb) / (whb - wtb)
    let xthb_N := wb * wthb_N - 0 + (β ^ 3 - α ^ 3) / (whb - wtb)
    wthb_M = wthb_L ∧ xthb_M = xthb_L ∧
    wthb_N = wthb_L ∧ xthb_N = xthb_L ∧
    wh * (whb - wth) - wt * (wtb - wth) = wb * (whb - wtb) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (field_simp [hwh_wt, hwb_wt, hwb_wh]; ring)

section SeedNonvanishing

private lemma hseed_s3_π :
    ratLiftπ bsqCubeSeed (bsqS3 (bsqVarLoc bsqCubeSeed 0) (bsqVarLoc bsqCubeSeed 2)) ≠ 0 := by
  simp only [bsqS3_def, map_sub, map_pow, bsqSeedLoc_π]; dsimp only [bsqCubeSeed]; norm_num

private lemma hseed_t3_π :
    ratLiftπ bsqCubeSeed (bsqT3 (bsqVarLoc bsqCubeSeed 0) (bsqVarLoc bsqCubeSeed 3)) ≠ 0 := by
  simp only [bsqT3_def, map_sub, map_pow, bsqSeedLoc_π]; dsimp only [bsqCubeSeed]; norm_num

private lemma hseed_g3_π :
    ratLiftπ bsqCubeSeed (bsqS3 (bsqVarLoc bsqCubeSeed 0) (bsqVarLoc bsqCubeSeed 4)) ≠ 0 := by
  simp only [bsqS3_def, map_sub, map_pow, bsqSeedLoc_π]; dsimp only [bsqCubeSeed]; norm_num

private lemma hseed_r_π :
    ratLiftπ bsqCubeSeed (bsqR (bsqVarLoc bsqCubeSeed 0) (bsqVarLoc bsqCubeSeed 1)) ≠ 0 := by
  simp only [bsqR_def, map_sub, map_pow, bsqSeedLoc_π]; dsimp only [bsqCubeSeed]; norm_num

private lemma hseed_uv_ab_π :
    ratLiftπ bsqCubeSeed (bsqUVDen (bsqVarLoc bsqCubeSeed 0) (bsqVarLoc bsqCubeSeed 1)
      (bsqVarLoc bsqCubeSeed 2) (bsqVarLoc bsqCubeSeed 3) (bsqVarLoc bsqCubeSeed 6)
      (bsqVarLoc bsqCubeSeed 7) (bsqVarLoc bsqCubeSeed 8) (bsqVarLoc bsqCubeSeed 10)
      (bsqVarLoc bsqCubeSeed 11) (bsqVarLoc bsqCubeSeed 12) (bsqVarLoc bsqCubeSeed 14)) ≠ 0 := by
  rw [bsqUVDen_def]; dsimp only
  simp only [bsqS3_def, bsqT3_def, bsqGu_def, bsqFu_def, bsqGv_def, bsqFv_def, bsqTau3_def,
    bsqSig3_def, map_mul, map_sub, map_add, map_pow, bsqSeedLoc_π]
  dsimp only [bsqCubeSeed]; norm_num

private lemma hseed_uv_ag_π :
    ratLiftπ bsqCubeSeed (bsqUVDen (bsqVarLoc bsqCubeSeed 0) (bsqVarLoc bsqCubeSeed 1)
      (bsqVarLoc bsqCubeSeed 2) (bsqVarLoc bsqCubeSeed 4) (bsqVarLoc bsqCubeSeed 6)
      (bsqVarLoc bsqCubeSeed 7) (bsqVarLoc bsqCubeSeed 9) (bsqVarLoc bsqCubeSeed 10)
      (bsqVarLoc bsqCubeSeed 11) (bsqVarLoc bsqCubeSeed 13) (bsqVarLoc bsqCubeSeed 14)) ≠ 0 := by
  rw [bsqUVDen_def]; dsimp only
  simp only [bsqS3_def, bsqT3_def, bsqGu_def, bsqFu_def, bsqGv_def, bsqFv_def, bsqTau3_def,
    bsqSig3_def, map_mul, map_sub, map_add, map_pow, bsqSeedLoc_π]
  dsimp only [bsqCubeSeed]; norm_num

private lemma hseed_uv_bg_π :
    ratLiftπ bsqCubeSeed (bsqUVDen (bsqVarLoc bsqCubeSeed 0) (bsqVarLoc bsqCubeSeed 1)
      (bsqVarLoc bsqCubeSeed 3) (bsqVarLoc bsqCubeSeed 4) (bsqVarLoc bsqCubeSeed 6)
      (bsqVarLoc bsqCubeSeed 8) (bsqVarLoc bsqCubeSeed 9) (bsqVarLoc bsqCubeSeed 10)
      (bsqVarLoc bsqCubeSeed 12) (bsqVarLoc bsqCubeSeed 13) (bsqVarLoc bsqCubeSeed 14)) ≠ 0 := by
  rw [bsqUVDen_def]; dsimp only
  simp only [bsqS3_def, bsqT3_def, bsqGu_def, bsqFu_def, bsqGv_def, bsqFv_def, bsqTau3_def,
    bsqSig3_def, map_mul, map_sub, map_add, map_pow, bsqSeedLoc_π]
  dsimp only [bsqCubeSeed]; norm_num

private lemma hseed_sideT_π :
    ratLiftπ bsqCubeSeed (bsqSideDen (bsqVarLoc bsqCubeSeed 0) (bsqVarLoc bsqCubeSeed 1)
      (bsqVarLoc bsqCubeSeed 2) (bsqVarLoc bsqCubeSeed 5) (bsqVarLoc bsqCubeSeed 6)
      (bsqVarLoc bsqCubeSeed 7) (bsqVarLoc bsqCubeSeed 10) (bsqVarLoc bsqCubeSeed 11)
      (bsqVarLoc bsqCubeSeed 14)) ≠ 0 := by
  rw [bsqSideDen_def]; dsimp only
  simp only [bsqFu_def, bsqFv_def, bsqSig3_def, bsqS3_def, bsqR_def, map_sub, map_add, map_mul,
    map_neg, map_pow, bsqSeedLoc_π]
  dsimp only [bsqCubeSeed]; norm_num

private lemma hseed_sideH_π :
    ratLiftπ bsqCubeSeed (bsqSideDen (bsqVarLoc bsqCubeSeed 0) (bsqVarLoc bsqCubeSeed 1)
      (bsqVarLoc bsqCubeSeed 3) (bsqVarLoc bsqCubeSeed 5) (bsqVarLoc bsqCubeSeed 6)
      (bsqVarLoc bsqCubeSeed 8) (bsqVarLoc bsqCubeSeed 10) (bsqVarLoc bsqCubeSeed 12)
      (bsqVarLoc bsqCubeSeed 14)) ≠ 0 := by
  rw [bsqSideDen_def]; dsimp only
  simp only [bsqFu_def, bsqFv_def, bsqSig3_def, bsqS3_def, bsqR_def, map_sub, map_add, map_mul,
    map_neg, map_pow, bsqSeedLoc_π]
  dsimp only [bsqCubeSeed]; norm_num

private lemma hseed_sideB_π :
    ratLiftπ bsqCubeSeed (bsqSideDen (bsqVarLoc bsqCubeSeed 0) (bsqVarLoc bsqCubeSeed 1)
      (bsqVarLoc bsqCubeSeed 4) (bsqVarLoc bsqCubeSeed 5) (bsqVarLoc bsqCubeSeed 6)
      (bsqVarLoc bsqCubeSeed 9) (bsqVarLoc bsqCubeSeed 10) (bsqVarLoc bsqCubeSeed 13)
      (bsqVarLoc bsqCubeSeed 14)) ≠ 0 := by
  rw [bsqSideDen_def]; dsimp only
  simp only [bsqFu_def, bsqFv_def, bsqSig3_def, bsqS3_def, bsqR_def, map_sub, map_add, map_mul,
    map_neg, map_pow, bsqSeedLoc_π]
  dsimp only [bsqCubeSeed]; norm_num

private lemma hseed_z_ab_π :
    ratLiftπ bsqCubeSeed (bsqZDen (bsqVarLoc bsqCubeSeed 0) (bsqVarLoc bsqCubeSeed 1)
      (bsqVarLoc bsqCubeSeed 2) (bsqVarLoc bsqCubeSeed 3) (bsqVarLoc bsqCubeSeed 5)
      (bsqVarLoc bsqCubeSeed 6) (bsqVarLoc bsqCubeSeed 7) (bsqVarLoc bsqCubeSeed 8)
      (bsqVarLoc bsqCubeSeed 10) (bsqVarLoc bsqCubeSeed 11) (bsqVarLoc bsqCubeSeed 12)) ≠ 0 := by
  rw [bsqZDen_def]; dsimp only
  simp only [bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def, bsqS3_def, bsqSig3_def, bsqT3_def,
    bsqTau3_def, bsqR_def, bsqRho_def, map_sub, map_add, map_mul, map_pow, bsqSeedLoc_π]
  dsimp only [bsqCubeSeed]; norm_num

private lemma hseed_z_bg_π :
    ratLiftπ bsqCubeSeed (bsqZDen (bsqVarLoc bsqCubeSeed 0) (bsqVarLoc bsqCubeSeed 1)
      (bsqVarLoc bsqCubeSeed 3) (bsqVarLoc bsqCubeSeed 4) (bsqVarLoc bsqCubeSeed 5)
      (bsqVarLoc bsqCubeSeed 6) (bsqVarLoc bsqCubeSeed 8) (bsqVarLoc bsqCubeSeed 9)
      (bsqVarLoc bsqCubeSeed 10) (bsqVarLoc bsqCubeSeed 12) (bsqVarLoc bsqCubeSeed 13)) ≠ 0 := by
  rw [bsqZDen_def]; dsimp only
  simp only [bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def, bsqS3_def, bsqSig3_def, bsqT3_def,
    bsqTau3_def, bsqR_def, bsqRho_def, map_sub, map_add, map_mul, map_pow, bsqSeedLoc_π]
  dsimp only [bsqCubeSeed]; norm_num

private lemma seed_nz_part1 :
    let p := bsqFracX 0; let q := bsqFracX 1; let α := bsqFracX 2
    let β := bsqFracX 3; let γ := bsqFracX 4; let Δ := bsqFracX 5
    let u := bsqFracX 6; let ut := bsqFracX 7; let uh := bsqFracX 8; let ub := bsqFracX 9
    let v := bsqFracX 10; let vt := bsqFracX 11; let vh := bsqFracX 12; let vb := bsqFracX 13
    let z := bsqFracX 14
    let fu := bsqFu (bsqSig3 q α) (bsqS3 p α) u ut
    let fv := bsqFv (bsqSig3 q α) (bsqS3 p α) v vt
    let gu := bsqGu (bsqTau3 q β) (bsqT3 p β) u uh
    let gv := bsqGv (bsqTau3 q β) (bsqT3 p β) v vh
    let bu := bsqFu (bsqSig3 q γ) (bsqS3 p γ) u ub
    let bv := bsqFv (bsqSig3 q γ) (bsqS3 p γ) v vb
    let r := bsqR p q
    let xt := fu / r - z; let wt := -fv / r - z * xt
    let xh := gu / r - z; let wh := -gv / r - z * xh
    let xb := bu / r - z; let wb := -bv / r - z * xb
    let wth := (xh - xt) / (wh - wt); let wtb := (xb - xt) / (wb - wt)
    let whb := (xb - xh) / (wb - wh)
    bsqS3 p α ≠ 0 ∧ bsqT3 p β ≠ 0 ∧ bsqS3 p γ ≠ 0 ∧ bsqR p q ≠ 0 ∧
    (gu - fu) * z + gv - fv ≠ 0 ∧ (bu - fu) * z + bv - fv ≠ 0 ∧
    (bu - gu) * z + bv - gv ≠ 0 ∧
    wh - wt ≠ 0 ∧ wb - wt ≠ 0 ∧ wb - wh ≠ 0 ∧
    wtb - wth ≠ 0 ∧ whb - wth ≠ 0 ∧ whb - wtb ≠ 0 ∧
    bsqSideDen p q α Δ u ut v vt z ≠ 0 ∧ bsqSideDen p q β Δ u uh v vh z ≠ 0 ∧
    bsqSideDen p q γ Δ u ub v vb z ≠ 0 := by
  intro p q α β γ Δ u ut uh ub v vt vh vb z fu fv gu gv bu bv r
    xt wt xh wh xb wb wth wtb whb
  let x := bsqVarLoc bsqCubeSeed
  have hs3 : bsqS3 p α ≠ 0 := by
    rw [← show ratLiftι bsqCubeSeed (bsqS3 (x 0) (x 2)) = bsqS3 p α from by
      simp only [x, bsqS3_def, map_sub, map_pow, bsqSeedLoc_ι]; rfl]
    exact ratLiftπ_ne_zero_imp_ratLiftι_ne_zero bsqCubeSeed hseed_s3_π
  have ht3 : bsqT3 p β ≠ 0 := by
    rw [← show ratLiftι bsqCubeSeed (bsqT3 (x 0) (x 3)) = bsqT3 p β from by
      simp only [x, bsqT3_def, map_sub, map_pow, bsqSeedLoc_ι]; rfl]
    exact ratLiftπ_ne_zero_imp_ratLiftι_ne_zero bsqCubeSeed hseed_t3_π
  have hg3 : bsqS3 p γ ≠ 0 := by
    rw [← show ratLiftι bsqCubeSeed (bsqS3 (x 0) (x 4)) = bsqS3 p γ from by
      simp only [x, bsqS3_def, map_sub, map_pow, bsqSeedLoc_ι]; rfl]
    exact ratLiftπ_ne_zero_imp_ratLiftι_ne_zero bsqCubeSeed hseed_g3_π
  have hr : r ≠ 0 := by
    rw [← show ratLiftι bsqCubeSeed (bsqR (x 0) (x 1)) = r from by
      simp only [x, r, bsqR_def, map_sub, map_pow, bsqSeedLoc_ι]; rfl]
    exact ratLiftπ_ne_zero_imp_ratLiftι_ne_zero bsqCubeSeed hseed_r_π
  have hUV_ab : bsqUVDen p q α β u ut uh v vt vh z ≠ 0 := by
    rw [← show ratLiftι bsqCubeSeed (bsqUVDen (x 0) (x 1) (x 2) (x 3) (x 6) (x 7) (x 8)
        (x 10) (x 11) (x 12) (x 14)) = bsqUVDen p q α β u ut uh v vt vh z from by
      rw [bsqUVDen_def, bsqUVDen_def]; dsimp only [x]
      simp only [bsqS3_def, bsqT3_def, bsqGu_def, bsqFu_def, bsqGv_def, bsqFv_def, bsqTau3_def,
        bsqSig3_def, map_mul, map_sub, map_add, map_pow, bsqSeedLoc_ι]; rfl]
    exact ratLiftπ_ne_zero_imp_ratLiftι_ne_zero bsqCubeSeed hseed_uv_ab_π
  have hUV_ag : bsqUVDen p q α γ u ut ub v vt vb z ≠ 0 := by
    rw [← show ratLiftι bsqCubeSeed (bsqUVDen (x 0) (x 1) (x 2) (x 4) (x 6) (x 7) (x 9)
        (x 10) (x 11) (x 13) (x 14)) = bsqUVDen p q α γ u ut ub v vt vb z from by
      rw [bsqUVDen_def, bsqUVDen_def]; dsimp only [x]
      simp only [bsqS3_def, bsqT3_def, bsqGu_def, bsqFu_def, bsqGv_def, bsqFv_def, bsqTau3_def,
        bsqSig3_def, map_mul, map_sub, map_add, map_pow, bsqSeedLoc_ι]; rfl]
    exact ratLiftπ_ne_zero_imp_ratLiftι_ne_zero bsqCubeSeed hseed_uv_ag_π
  have hUV_bg : bsqUVDen p q β γ u uh ub v vh vb z ≠ 0 := by
    rw [← show ratLiftι bsqCubeSeed (bsqUVDen (x 0) (x 1) (x 3) (x 4) (x 6) (x 8) (x 9)
        (x 10) (x 12) (x 13) (x 14)) = bsqUVDen p q β γ u uh ub v vh vb z from by
      rw [bsqUVDen_def, bsqUVDen_def]; dsimp only [x]
      simp only [bsqS3_def, bsqT3_def, bsqGu_def, bsqFu_def, bsqGv_def, bsqFv_def, bsqTau3_def,
        bsqSig3_def, map_mul, map_sub, map_add, map_pow, bsqSeedLoc_ι]; rfl]
    exact ratLiftπ_ne_zero_imp_ratLiftι_ne_zero bsqCubeSeed hseed_uv_bg_π
  have hKw_ab : (gu - fu) * z + gv - fv ≠ 0 := by
    rw [bsqUVDen_def] at hUV_ab; exact right_ne_zero_of_mul hUV_ab
  have hKw_ag : (bu - fu) * z + bv - fv ≠ 0 := by
    rw [bsqUVDen_def] at hUV_ag; dsimp only at hUV_ag
    simpa only [bsqGu_eq_bsqFu, bsqGv_eq_bsqFv, bsqTau3_eq_bsqSig3, bsqT3_eq_bsqS3] using
      right_ne_zero_of_mul hUV_ag
  have hKw_bg : (bu - gu) * z + bv - gv ≠ 0 := by
    rw [bsqUVDen_def] at hUV_bg; dsimp only [bu, gu, bv, gv] at hUV_bg ⊢
    simpa only [bsqGu_eq_bsqFu, bsqGv_eq_bsqFv, bsqTau3_eq_bsqSig3, bsqT3_eq_bsqS3] using
      right_ne_zero_of_mul hUV_bg
  have hwh_wt : wh - wt ≠ 0 := by
    rw [show wh - wt = -(((gu - fu) * z + gv - fv) / r) by
      dsimp only [wh, wt, xh, xt]; field_simp [hr]; ring]
    exact neg_ne_zero.mpr (div_ne_zero hKw_ab hr)
  have hwb_wt : wb - wt ≠ 0 := by
    rw [show wb - wt = -(((bu - fu) * z + bv - fv) / r) by
      dsimp only [wb, wt, xb, xt]; field_simp [hr]; ring]
    exact neg_ne_zero.mpr (div_ne_zero hKw_ag hr)
  have hwb_wh : wb - wh ≠ 0 := by
    rw [show wb - wh = -(((bu - gu) * z + bv - gv) / r) by
      dsimp only [wb, wh, xb, xh]; field_simp [hr]; ring]
    exact neg_ne_zero.mpr (div_ne_zero hKw_bg hr)
  let rL := bsqR (x 0) (x 1)
  let fuL := bsqFu (bsqSig3 (x 1) (x 2)) (bsqS3 (x 0) (x 2)) (x 6) (x 7)
  let fvL := bsqFv (bsqSig3 (x 1) (x 2)) (bsqS3 (x 0) (x 2)) (x 10) (x 11)
  let guL := bsqGu (bsqTau3 (x 1) (x 3)) (bsqT3 (x 0) (x 3)) (x 6) (x 8)
  let gvL := bsqGv (bsqTau3 (x 1) (x 3)) (bsqT3 (x 0) (x 3)) (x 10) (x 12)
  let buL := bsqFu (bsqSig3 (x 1) (x 4)) (bsqS3 (x 0) (x 4)) (x 6) (x 9)
  let bvL := bsqFv (bsqSig3 (x 1) (x 4)) (bsqS3 (x 0) (x 4)) (x 10) (x 13)
  let xtL := ratDiv bsqCubeSeed fuL rL - x 14; let wtL := ratDiv bsqCubeSeed (-fvL) rL - x 14 * xtL
  let xhL := ratDiv bsqCubeSeed guL rL - x 14; let whL := ratDiv bsqCubeSeed (-gvL) rL - x 14 * xhL
  let xbL := ratDiv bsqCubeSeed buL rL - x 14; let wbL := ratDiv bsqCubeSeed (-bvL) rL - x 14 * xbL
  have hxt_π : ratLiftπ bsqCubeSeed xtL = -29 / 7 := by
    dsimp only [xtL]; rw [map_sub, ratLiftπ_ratDiv _ _ _ hseed_r_π]; dsimp only [fuL, rL, x]
    simp only [bsqFu_def, bsqSig3_def, bsqS3_def, bsqR_def, map_sub, map_mul, map_pow,
      bsqSeedLoc_π]; dsimp only [bsqCubeSeed]; norm_num
  have hwt_π : ratLiftπ bsqCubeSeed wtL = 57 / 7 := by
    dsimp only [wtL]; rw [map_sub, map_mul, ratLiftπ_ratDiv _ _ _ hseed_r_π, hxt_π]
    dsimp only [fvL, rL, x]; simp only [bsqFv_def, bsqSig3_def, bsqS3_def, bsqR_def, map_neg,
      map_sub, map_mul, map_pow, bsqSeedLoc_π]; dsimp only [bsqCubeSeed]; norm_num
  have hxh_π : ratLiftπ bsqCubeSeed xhL = -12 / 7 := by
    dsimp only [xhL]; rw [map_sub, ratLiftπ_ratDiv _ _ _ hseed_r_π]; dsimp only [guL, rL, x]
    simp only [bsqGu_def, bsqTau3_def, bsqT3_def, bsqR_def, map_sub, map_mul, map_pow,
      bsqSeedLoc_π]; dsimp only [bsqCubeSeed]; norm_num
  have hwh_π : ratLiftπ bsqCubeSeed whL = 7 := by
    dsimp only [whL]; rw [map_sub, map_mul, ratLiftπ_ratDiv _ _ _ hseed_r_π, hxh_π]
    dsimp only [gvL, rL, x]; simp only [bsqGv_def, bsqTau3_def, bsqT3_def, bsqR_def, map_neg,
      map_sub, map_mul, map_pow, bsqSeedLoc_π]; dsimp only [bsqCubeSeed]; norm_num
  have hxb_π : ratLiftπ bsqCubeSeed xbL = 11 / 7 := by
    dsimp only [xbL]; rw [map_sub, ratLiftπ_ratDiv _ _ _ hseed_r_π]; dsimp only [buL, rL, x]
    simp only [bsqFu_def, bsqSig3_def, bsqS3_def, bsqR_def, map_sub, map_mul, map_pow,
      bsqSeedLoc_π]; dsimp only [bsqCubeSeed]; norm_num
  have hwb_π : ratLiftπ bsqCubeSeed wbL = 1 / 7 := by
    dsimp only [wbL]; rw [map_sub, map_mul, ratLiftπ_ratDiv _ _ _ hseed_r_π, hxb_π]
    dsimp only [bvL, rL, x]; simp only [bsqFv_def, bsqSig3_def, bsqS3_def, bsqR_def, map_neg,
      map_sub, map_mul, map_pow, bsqSeedLoc_π]; dsimp only [bsqCubeSeed]; norm_num
  have hwh_wtπ : ratLiftπ bsqCubeSeed (whL - wtL) ≠ 0 := by rw [map_sub, hwh_π, hwt_π]; norm_num
  have hwb_wtπ : ratLiftπ bsqCubeSeed (wbL - wtL) ≠ 0 := by rw [map_sub, hwb_π, hwt_π]; norm_num
  have hwb_whπ : ratLiftπ bsqCubeSeed (wbL - whL) ≠ 0 := by rw [map_sub, hwb_π, hwh_π]; norm_num
  let wthL := ratDiv bsqCubeSeed (xhL - xtL) (whL - wtL)
  let wtbL := ratDiv bsqCubeSeed (xbL - xtL) (wbL - wtL)
  let whbL := ratDiv bsqCubeSeed (xbL - xhL) (wbL - whL)
  have hxt_ι : ratLiftι bsqCubeSeed xtL = xt := by
    dsimp only [xtL, fuL, rL, xt, fu, r, x]; rw [map_sub, ratLiftι_ratDiv _ _ _ hseed_r_π]
    simp only [bsqFu_def, bsqSig3_def, bsqS3_def, bsqR_def, map_sub, map_mul, map_pow,
      bsqSeedLoc_ι]; rfl
  have hwt_ι : ratLiftι bsqCubeSeed wtL = wt := by
    dsimp only [wtL, fvL, rL, wt, fv, r, x]; rw [map_sub, map_mul, ratLiftι_ratDiv _ _ _ hseed_r_π]
    simp only [bsqFv_def, bsqSig3_def, bsqS3_def, bsqR_def, map_neg, map_sub, map_mul, map_pow,
      bsqSeedLoc_ι, neg_div]; rw [← hxt_ι]
  have hxh_ι : ratLiftι bsqCubeSeed xhL = xh := by
    dsimp only [xhL, guL, rL, xh, gu, r, x]; rw [map_sub, ratLiftι_ratDiv _ _ _ hseed_r_π]
    simp only [bsqGu_def, bsqTau3_def, bsqT3_def, bsqR_def, map_sub, map_mul, map_pow,
      bsqSeedLoc_ι]; rfl
  have hwh_ι : ratLiftι bsqCubeSeed whL = wh := by
    dsimp only [whL, gvL, rL, wh, gv, r, x]; rw [map_sub, map_mul, ratLiftι_ratDiv _ _ _ hseed_r_π]
    simp only [bsqGv_def, bsqTau3_def, bsqT3_def, bsqR_def, map_neg, map_sub, map_mul, map_pow,
      bsqSeedLoc_ι, neg_div]; rw [← hxh_ι]
  have hxb_ι : ratLiftι bsqCubeSeed xbL = xb := by
    dsimp only [xbL, buL, rL, xb, bu, r, x]; rw [map_sub, ratLiftι_ratDiv _ _ _ hseed_r_π]
    simp only [bsqFu_def, bsqSig3_def, bsqS3_def, bsqR_def, map_sub, map_mul, map_pow,
      bsqSeedLoc_ι]; rfl
  have hwb_ι : ratLiftι bsqCubeSeed wbL = wb := by
    dsimp only [wbL, bvL, rL, wb, bv, r, x]; rw [map_sub, map_mul, ratLiftι_ratDiv _ _ _ hseed_r_π]
    simp only [bsqFv_def, bsqSig3_def, bsqS3_def, bsqR_def, map_neg, map_sub, map_mul, map_pow,
      bsqSeedLoc_ι, neg_div]; rw [← hxb_ι]
  have hwth_π : ratLiftπ bsqCubeSeed wthL = -17 / 8 := by
    dsimp only [wthL]; rw [ratLiftπ_ratDiv _ _ _ hwh_wtπ]
    simp only [map_sub, hxh_π, hxt_π, hwh_π, hwt_π]; norm_num
  have hwtb_π : ratLiftπ bsqCubeSeed wtbL = -5 / 7 := by
    dsimp only [wtbL]; rw [ratLiftπ_ratDiv _ _ _ hwb_wtπ]
    simp only [map_sub, hxb_π, hxt_π, hwb_π, hwt_π]; norm_num
  have hwhb_π : ratLiftπ bsqCubeSeed whbL = -23 / 48 := by
    dsimp only [whbL]; rw [ratLiftπ_ratDiv _ _ _ hwb_whπ]
    simp only [map_sub, hxb_π, hxh_π, hwb_π, hwh_π]; norm_num
  have hwtb_th : wtb - wth ≠ 0 := by
    rw [← show ratLiftι bsqCubeSeed (wtbL - wthL) = wtb - wth from by
      dsimp only [wtbL, wthL]; simp only [map_sub, ratLiftι_ratDiv _ _ _ hwb_wtπ,
        ratLiftι_ratDiv _ _ _ hwh_wtπ, hxb_ι, hxt_ι, hwb_ι, hwt_ι, hxh_ι, hwh_ι]; rfl]
    refine ratLiftπ_ne_zero_imp_ratLiftι_ne_zero bsqCubeSeed ?_
    rw [map_sub, hwtb_π, hwth_π]; norm_num
  have hwhb_th : whb - wth ≠ 0 := by
    rw [← show ratLiftι bsqCubeSeed (whbL - wthL) = whb - wth from by
      dsimp only [whbL, wthL]; simp only [map_sub, ratLiftι_ratDiv _ _ _ hwb_whπ,
        ratLiftι_ratDiv _ _ _ hwh_wtπ, hxb_ι, hxh_ι, hwb_ι, hwh_ι, hxt_ι, hwt_ι]; rfl]
    refine ratLiftπ_ne_zero_imp_ratLiftι_ne_zero bsqCubeSeed ?_
    rw [map_sub, hwhb_π, hwth_π]; norm_num
  have hwhb_tb : whb - wtb ≠ 0 := by
    rw [← show ratLiftι bsqCubeSeed (whbL - wtbL) = whb - wtb from by
      dsimp only [whbL, wtbL]; simp only [map_sub, ratLiftι_ratDiv _ _ _ hwb_whπ,
        ratLiftι_ratDiv _ _ _ hwb_wtπ, hxb_ι, hxh_ι, hwb_ι, hwh_ι, hxt_ι, hwt_ι]; rfl]
    refine ratLiftπ_ne_zero_imp_ratLiftι_ne_zero bsqCubeSeed ?_
    rw [map_sub, hwhb_π, hwtb_π]; norm_num
  have hSideT : bsqSideDen p q α Δ u ut v vt z ≠ 0 := by
    rw [← show ratLiftι bsqCubeSeed (bsqSideDen (x 0) (x 1) (x 2) (x 5) (x 6) (x 7) (x 10)
        (x 11) (x 14)) = bsqSideDen p q α Δ u ut v vt z from by
      rw [bsqSideDen_def, bsqSideDen_def]; dsimp only [x]; simp only [bsqFu_def, bsqFv_def,
        bsqSig3_def, bsqS3_def, bsqR_def, map_sub, map_add, map_mul, map_neg, map_pow,
        bsqSeedLoc_ι]; rfl]
    exact ratLiftπ_ne_zero_imp_ratLiftι_ne_zero bsqCubeSeed hseed_sideT_π
  have hSideH : bsqSideDen p q β Δ u uh v vh z ≠ 0 := by
    rw [← show ratLiftι bsqCubeSeed (bsqSideDen (x 0) (x 1) (x 3) (x 5) (x 6) (x 8) (x 10)
        (x 12) (x 14)) = bsqSideDen p q β Δ u uh v vh z from by
      rw [bsqSideDen_def, bsqSideDen_def]; dsimp only [x]; simp only [bsqFu_def, bsqFv_def,
        bsqSig3_def, bsqS3_def, bsqR_def, map_sub, map_add, map_mul, map_neg, map_pow,
        bsqSeedLoc_ι]; rfl]
    exact ratLiftπ_ne_zero_imp_ratLiftι_ne_zero bsqCubeSeed hseed_sideH_π
  have hSideB : bsqSideDen p q γ Δ u ub v vb z ≠ 0 := by
    rw [← show ratLiftι bsqCubeSeed (bsqSideDen (x 0) (x 1) (x 4) (x 5) (x 6) (x 9) (x 10)
        (x 13) (x 14)) = bsqSideDen p q γ Δ u ub v vb z from by
      rw [bsqSideDen_def, bsqSideDen_def]; dsimp only [x]; simp only [bsqFu_def, bsqFv_def,
        bsqSig3_def, bsqS3_def, bsqR_def, map_sub, map_add, map_mul, map_neg, map_pow,
        bsqSeedLoc_ι]; rfl]
    exact ratLiftπ_ne_zero_imp_ratLiftι_ne_zero bsqCubeSeed hseed_sideB_π
  exact ⟨hs3, ht3, hg3, hr, hKw_ab, hKw_ag, hKw_bg, hwh_wt, hwb_wt, hwb_wh,
    hwtb_th, hwhb_th, hwhb_tb, hSideT, hSideH, hSideB⟩

private lemma seed_nz_part2 :
    let p := bsqFracX 0; let q := bsqFracX 1; let α := bsqFracX 2; let β := bsqFracX 3
    let γ := bsqFracX 4; let Δ := bsqFracX 5; let u := bsqFracX 6; let ut := bsqFracX 7
    let uh := bsqFracX 8; let ub := bsqFracX 9; let v := bsqFracX 10; let vt := bsqFracX 11
    let vh := bsqFracX 12; let vb := bsqFracX 13; let z := bsqFracX 14
    let zt := bsqQ3SideZT p q α Δ u ut v vt z; let zh := bsqQ3SideZH p q β Δ u uh v vh z
    let zb := bsqQ3SideZT p q γ Δ u ub v vb z
    let uth := bsqQ3StepU p q α β Δ u ut uh v vt vh z
    let vth := bsqQ3StepV p q α β Δ u ut uh v vt vh z
    let zth := bsqQ3StepZ p q α β Δ u ut uh v vt vh
    let utb := bsqQ3StepU p q α γ Δ u ut ub v vt vb z
    let vtb := bsqQ3StepV p q α γ Δ u ut ub v vt vb z
    let uhb := bsqQ3StepU p q β γ Δ u uh ub v vh vb z
    let vhb := bsqQ3StepV p q β γ Δ u uh ub v vh vb z
    let zhb := bsqQ3StepZ p q β γ Δ u uh ub v vh vb
    let Δ_a := (bsqSig3 q α / bsqS3 p α) * Δ; let Δ_b := (bsqTau3 q β / bsqT3 p β) * Δ
    let Δ_g := (bsqSig3 q γ / bsqS3 p γ) * Δ; let Δ_ab := (bsqTau3 q β / bsqT3 p β) * Δ_a
    let Δ_bg := (bsqSig3 q γ / bsqS3 p γ) * Δ_b
    let u123_L := bsqQ3StepU p q β γ Δ_a ut uth utb vt vth vtb zt
    let v123_L := bsqQ3StepV p q β γ Δ_a ut uth utb vt vth vtb zt
    let u123_N := bsqQ3StepU p q α β Δ_g ub utb uhb vb vtb vhb zb
    let v123_N := bsqQ3StepV p q α β Δ_g ub utb uhb vb vtb vhb zb
    bsqZDen p q α β Δ u ut uh v vt vh ≠ 0 ∧ bsqZDen p q β γ Δ u uh ub v vh vb ≠ 0 ∧
    bsqSideDen p q α Δ_b uh uth vh vth zh ≠ 0 ∧ bsqSideDen p q γ Δ_b uh uhb vh vhb zh ≠ 0 ∧
    bsqSideDen p q β Δ_a ut uth vt vth zt ≠ 0 ∧ bsqSideDen p q β Δ_g ub uhb vb vhb zb ≠ 0 ∧
    bsqUVDen p q β γ ut uth utb vt vth vtb zt ≠ 0 ∧
    bsqZDen p q β γ Δ_a ut uth utb vt vth vtb ≠ 0 ∧
    bsqUVDen p q α γ uh uth uhb vh vth vhb zh ≠ 0 ∧
    bsqZDen p q α γ Δ_b uh uth uhb vh vth vhb ≠ 0 ∧
    bsqUVDen p q α β ub utb uhb vb vtb vhb zb ≠ 0 ∧
    bsqZDen p q α β Δ_g ub utb uhb vb vtb vhb ≠ 0 ∧
    bsqSideDen p q γ Δ_ab uth u123_L vth v123_L zth ≠ 0 ∧
    bsqSideDen p q α Δ_bg uhb u123_N vhb v123_N zhb ≠ 0 := by
  intro p q α β γ Δ u ut uh ub v vt vh vb z zt zh zb uth vth zth utb vtb uhb vhb zhb
    Δ_a Δ_b Δ_g Δ_ab Δ_bg u123_L v123_L u123_N v123_N
  let x := bsqVarLoc bsqCubeSeed
  let ztL := sideZLoc bsqCubeSeed (x 0) (x 1) (x 2) (x 5) (x 6) (x 7) (x 10) (x 11) (x 14)
  let zhL := sideZLoc bsqCubeSeed (x 0) (x 1) (x 3) (x 5) (x 6) (x 8) (x 10) (x 12) (x 14)
  let zbL := sideZLoc bsqCubeSeed (x 0) (x 1) (x 4) (x 5) (x 6) (x 9) (x 10) (x 13) (x 14)
  let Δ_aL := ratDiv bsqCubeSeed (bsqSig3 (x 1) (x 2) * x 5) (bsqS3 (x 0) (x 2))
  let Δ_bL := ratDiv bsqCubeSeed (bsqTau3 (x 1) (x 3) * x 5) (bsqT3 (x 0) (x 3))
  let Δ_gL := ratDiv bsqCubeSeed (bsqSig3 (x 1) (x 4) * x 5) (bsqS3 (x 0) (x 4))
  let uthL := stepULoc bsqCubeSeed (x 0) (x 1) (x 2) (x 3) (x 5) (x 6) (x 7) (x 8)
    (x 10) (x 11) (x 12) (x 14)
  let vthL := stepVLoc bsqCubeSeed (x 0) (x 1) (x 2) (x 3) (x 5) (x 6) (x 7) (x 8)
    (x 10) (x 11) (x 12) (x 14)
  let zthL := stepZLoc bsqCubeSeed (x 0) (x 1) (x 2) (x 3) (x 5) (x 6) (x 7) (x 8)
    (x 10) (x 11) (x 12)
  let utbL := stepULoc bsqCubeSeed (x 0) (x 1) (x 2) (x 4) (x 5) (x 6) (x 7) (x 9)
    (x 10) (x 11) (x 13) (x 14)
  let vtbL := stepVLoc bsqCubeSeed (x 0) (x 1) (x 2) (x 4) (x 5) (x 6) (x 7) (x 9)
    (x 10) (x 11) (x 13) (x 14)
  let uhbL := stepULoc bsqCubeSeed (x 0) (x 1) (x 3) (x 4) (x 5) (x 6) (x 8) (x 9)
    (x 10) (x 12) (x 13) (x 14)
  let vhbL := stepVLoc bsqCubeSeed (x 0) (x 1) (x 3) (x 4) (x 5) (x 6) (x 8) (x 9)
    (x 10) (x 12) (x 13) (x 14)
  let zhbL := stepZLoc bsqCubeSeed (x 0) (x 1) (x 3) (x 4) (x 5) (x 6) (x 8) (x 9)
    (x 10) (x 12) (x 13)
  let Δ_abL := ratDiv bsqCubeSeed (bsqTau3 (x 1) (x 3) * Δ_aL) (bsqT3 (x 0) (x 3))
  let Δ_bgL := ratDiv bsqCubeSeed (bsqSig3 (x 1) (x 4) * Δ_bL) (bsqS3 (x 0) (x 4))
  let u123_LL := stepULoc bsqCubeSeed (x 0) (x 1) (x 3) (x 4) Δ_aL (x 7) uthL utbL
    (x 11) vthL vtbL ztL
  let v123_LL := stepVLoc bsqCubeSeed (x 0) (x 1) (x 3) (x 4) Δ_aL (x 7) uthL utbL
    (x 11) vthL vtbL ztL
  let u123_NL := stepULoc bsqCubeSeed (x 0) (x 1) (x 2) (x 3) Δ_gL (x 9) utbL uhbL
    (x 13) vtbL vhbL zbL
  let v123_NL := stepVLoc bsqCubeSeed (x 0) (x 1) (x 2) (x 3) Δ_gL (x 9) utbL uhbL
    (x 13) vtbL vhbL zbL
  have hzt_π : ratLiftπ bsqCubeSeed ztL = -65 / 131 := by
    dsimp only [ztL, x]; rw [sideZLoc_map bsqCubeSeed _ (ratLiftπ_ratDiv _) hseed_sideT_π,
      bsqSideZT_eq_num_div_den]; simp only [bsqSideDen_def, bsqFu_def, bsqFv_def, bsqSig3_def,
      bsqS3_def, bsqR_def, bsqSeedLoc_π]; dsimp only [bsqCubeSeed]; norm_num
  have hzh_π : ratLiftπ bsqCubeSeed zhL = 3 / 14 := by
    dsimp only [zhL, x]; rw [sideZLoc_map bsqCubeSeed _ (ratLiftπ_ratDiv _) hseed_sideH_π,
      bsqSideZT_eq_num_div_den]; simp only [bsqSideDen_def, bsqFu_def, bsqFv_def, bsqSig3_def,
      bsqS3_def, bsqR_def, bsqSeedLoc_π]; dsimp only [bsqCubeSeed]; norm_num
  have hzb_π : ratLiftπ bsqCubeSeed zbL = 1181 / 689 := by
    dsimp only [zbL, x]; rw [sideZLoc_map bsqCubeSeed _ (ratLiftπ_ratDiv _) hseed_sideB_π,
      bsqSideZT_eq_num_div_den]; simp only [bsqSideDen_def, bsqFu_def, bsqFv_def, bsqSig3_def,
      bsqS3_def, bsqR_def, bsqSeedLoc_π]; dsimp only [bsqCubeSeed]; norm_num
  have hΔa_π : ratLiftπ bsqCubeSeed Δ_aL = 1 / 8 := by
    dsimp only [Δ_aL, x]; rw [ratLiftπ_ratDiv _ _ _ hseed_s3_π, map_mul]
    simp only [bsqSig3_def, bsqS3_def, map_sub, map_pow, bsqSeedLoc_π]
    dsimp only [bsqCubeSeed]; norm_num
  have hΔb_π : ratLiftπ bsqCubeSeed Δ_bL = 2 / 9 := by
    dsimp only [Δ_bL, x]; rw [ratLiftπ_ratDiv _ _ _ hseed_t3_π, map_mul]
    simp only [bsqTau3_def, bsqT3_def, map_sub, map_pow, bsqSeedLoc_π]
    dsimp only [bsqCubeSeed]; norm_num
  have hΔg_π : ratLiftπ bsqCubeSeed Δ_gL = 9 / 16 := by
    dsimp only [Δ_gL, x]; rw [ratLiftπ_ratDiv _ _ _ hseed_g3_π, map_mul]
    simp only [bsqSig3_def, bsqS3_def, map_sub, map_pow, bsqSeedLoc_π]
    dsimp only [bsqCubeSeed]; norm_num
  have huth_π : ratLiftπ bsqCubeSeed uthL = -6097 / 576 := by
    dsimp only [uthL, x]; rw [stepULoc_map bsqCubeSeed _ (ratLiftπ_ratDiv _) hseed_uv_ab_π]
    simp only [bsqQ3StepU_def, bsqQ3StepUVal_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def,
      bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def, bsqSeedLoc_π]
    dsimp only [bsqCubeSeed]; norm_num
  have hvth_π : ratLiftπ bsqCubeSeed vthL = -53 / 288 := by
    dsimp only [vthL, x]; rw [stepVLoc_map bsqCubeSeed _ (ratLiftπ_ratDiv _) hseed_uv_ab_π]
    simp only [bsqQ3StepV_def, bsqQ3StepVVal_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def,
      bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def, bsqSeedLoc_π]
    dsimp only [bsqCubeSeed]; norm_num
  have hzth_π : ratLiftπ bsqCubeSeed zthL = -3138 / 93857 := by
    dsimp only [zthL, x]; rw [stepZLoc_map bsqCubeSeed _ (ratLiftπ_ratDiv _) hseed_z_ab_π]
    simp only [bsqQ3StepZ_def, bsqQ3StepZVal_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def,
      bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def, bsqSeedLoc_π]
    dsimp only [bsqCubeSeed]; norm_num
  have hutb_π : ratLiftπ bsqCubeSeed utbL = -97 / 896 := by
    dsimp only [utbL, x]; rw [stepULoc_map bsqCubeSeed _ (ratLiftπ_ratDiv _) hseed_uv_ag_π]
    simp only [bsqQ3StepU_def, bsqQ3StepUVal_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def,
      bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def, bsqSeedLoc_π]
    dsimp only [bsqCubeSeed]; norm_num
  have hvtb_π : ratLiftπ bsqCubeSeed vtbL = -103 / 448 := by
    dsimp only [vtbL, x]; rw [stepVLoc_map bsqCubeSeed _ (ratLiftπ_ratDiv _) hseed_uv_ag_π]
    simp only [bsqQ3StepV_def, bsqQ3StepVVal_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def,
      bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def, bsqSeedLoc_π]
    dsimp only [bsqCubeSeed]; norm_num
  have huhb_π : ratLiftπ bsqCubeSeed uhbL = -1351 / 6912 := by
    dsimp only [uhbL, x]; rw [stepULoc_map bsqCubeSeed _ (ratLiftπ_ratDiv _) hseed_uv_bg_π]
    simp only [bsqQ3StepU_def, bsqQ3StepUVal_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def,
      bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def, bsqSeedLoc_π]
    dsimp only [bsqCubeSeed]; norm_num
  have hvhb_π : ratLiftπ bsqCubeSeed vhbL = 5377 / 3456 := by
    dsimp only [vhbL, x]; rw [stepVLoc_map bsqCubeSeed _ (ratLiftπ_ratDiv _) hseed_uv_bg_π]
    simp only [bsqQ3StepV_def, bsqQ3StepVVal_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def,
      bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def, bsqSeedLoc_π]
    dsimp only [bsqCubeSeed]; norm_num
  have hzhb_π : ratLiftπ bsqCubeSeed zhbL = -81794 / 93281 := by
    dsimp only [zhbL, x]; rw [stepZLoc_map bsqCubeSeed _ (ratLiftπ_ratDiv _) hseed_z_bg_π]
    simp only [bsqQ3StepZ_def, bsqQ3StepZVal_def, bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def,
      bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def, bsqSeedLoc_π]
    dsimp only [bsqCubeSeed]; norm_num
  have hΔab_π : ratLiftπ bsqCubeSeed Δ_abL = 1 / 36 := by
    dsimp only [Δ_abL, x]; rw [ratLiftπ_ratDiv _ _ _ hseed_t3_π, map_mul, hΔa_π]
    simp only [bsqTau3_def, bsqT3_def, map_sub, map_pow, bsqSeedLoc_π]
    dsimp only [bsqCubeSeed]; norm_num
  have hΔbg_π : ratLiftπ bsqCubeSeed Δ_bgL = 1 / 8 := by
    dsimp only [Δ_bgL, x]; rw [ratLiftπ_ratDiv _ _ _ hseed_g3_π, map_mul, hΔb_π]
    simp only [bsqSig3_def, bsqS3_def, map_sub, map_pow, bsqSeedLoc_π]
    dsimp only [bsqCubeSeed]; norm_num
  have hπ_uv_L : ratLiftπ bsqCubeSeed (bsqUVDen (x 0) (x 1) (x 3) (x 4) (x 7) uthL utbL
      (x 11) vthL vtbL ztL) ≠ 0 := by
    rw [bsqUVDen_def]; dsimp only [x]; simp only [bsqS3_def, bsqT3_def, bsqGu_def, bsqFu_def,
      bsqGv_def, bsqFv_def, bsqTau3_def, bsqSig3_def, map_mul, map_sub, map_add, map_pow, huth_π,
      hutb_π, hvth_π, hvtb_π, hzt_π, bsqSeedLoc_π]; dsimp only [bsqCubeSeed]; norm_num
  have hπ_uv_M : ratLiftπ bsqCubeSeed (bsqUVDen (x 0) (x 1) (x 2) (x 4) (x 8) uthL uhbL
      (x 12) vthL vhbL zhL) ≠ 0 := by
    rw [bsqUVDen_def]; dsimp only [x]; simp only [bsqS3_def, bsqT3_def, bsqGu_def, bsqFu_def,
      bsqGv_def, bsqFv_def, bsqTau3_def, bsqSig3_def, map_mul, map_sub, map_add, map_pow, huth_π,
      huhb_π, hvth_π, hvhb_π, hzh_π, bsqSeedLoc_π]; dsimp only [bsqCubeSeed]; norm_num
  have hπ_uv_N : ratLiftπ bsqCubeSeed (bsqUVDen (x 0) (x 1) (x 2) (x 3) (x 9) utbL uhbL
      (x 13) vtbL vhbL zbL) ≠ 0 := by
    rw [bsqUVDen_def]; dsimp only [x]; simp only [bsqS3_def, bsqT3_def, bsqGu_def, bsqFu_def,
      bsqGv_def, bsqFv_def, bsqTau3_def, bsqSig3_def, map_mul, map_sub, map_add, map_pow, hutb_π,
      huhb_π, hvtb_π, hvhb_π, hzb_π, bsqSeedLoc_π]; dsimp only [bsqCubeSeed]; norm_num
  have hu123L_π : ratLiftπ bsqCubeSeed u123_LL = 129623 / 91008 := by
    dsimp only [u123_LL]; rw [stepULoc_map bsqCubeSeed _ (ratLiftπ_ratDiv _) hπ_uv_L]
    dsimp only [x]; simp only [bsqQ3StepU_def, bsqQ3StepUVal_def, bsqFu_def, bsqFv_def, bsqGu_def,
      bsqGv_def, bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def, hΔa_π,
      huth_π, hutb_π, hvth_π, hvtb_π, hzt_π, bsqSeedLoc_π]; dsimp only [bsqCubeSeed]; norm_num
  have hv123L_π : ratLiftπ bsqCubeSeed v123_LL = 951 / 10112 := by
    dsimp only [v123_LL]; rw [stepVLoc_map bsqCubeSeed _ (ratLiftπ_ratDiv _) hπ_uv_L]
    dsimp only [x]; simp only [bsqQ3StepV_def, bsqQ3StepVVal_def, bsqFu_def, bsqFv_def, bsqGu_def,
      bsqGv_def, bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def, hΔa_π,
      huth_π, hutb_π, hvth_π, hvtb_π, hzt_π, bsqSeedLoc_π]; dsimp only [bsqCubeSeed]; norm_num
  have hu123N_π : ratLiftπ bsqCubeSeed u123_NL = 129623 / 91008 := by
    dsimp only [u123_NL]; rw [stepULoc_map bsqCubeSeed _ (ratLiftπ_ratDiv _) hπ_uv_N]
    dsimp only [x]; simp only [bsqQ3StepU_def, bsqQ3StepUVal_def, bsqFu_def, bsqFv_def, bsqGu_def,
      bsqGv_def, bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def, hΔg_π,
      hutb_π, huhb_π, hvtb_π, hvhb_π, hzb_π, bsqSeedLoc_π]; dsimp only [bsqCubeSeed]; norm_num
  have hv123N_π : ratLiftπ bsqCubeSeed v123_NL = 951 / 10112 := by
    dsimp only [v123_NL]; rw [stepVLoc_map bsqCubeSeed _ (ratLiftπ_ratDiv _) hπ_uv_N]
    dsimp only [x]; simp only [bsqQ3StepV_def, bsqQ3StepVVal_def, bsqFu_def, bsqFv_def, bsqGu_def,
      bsqGv_def, bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def, hΔg_π,
      hutb_π, huhb_π, hvtb_π, hvhb_π, hzb_π, bsqSeedLoc_π]; dsimp only [bsqCubeSeed]; norm_num
  have hzt_ι : ratLiftι bsqCubeSeed ztL = zt := by
    dsimp only [ztL, x]; rw [sideZLoc_map bsqCubeSeed _ (ratLiftι_ratDiv _) hseed_sideT_π]
    simp only [bsqSeedLoc_ι]; rfl
  have hzh_ι : ratLiftι bsqCubeSeed zhL = zh := by
    dsimp only [zhL, x]; rw [sideZLoc_map bsqCubeSeed _ (ratLiftι_ratDiv _) hseed_sideH_π,
      ← bsqSideZH_eq_bsqSideZT]; simp only [bsqSeedLoc_ι]; rfl
  have hzb_ι : ratLiftι bsqCubeSeed zbL = zb := by
    dsimp only [zbL, x]; rw [sideZLoc_map bsqCubeSeed _ (ratLiftι_ratDiv _) hseed_sideB_π]
    simp only [bsqSeedLoc_ι]; rfl
  have hΔa_ι : ratLiftι bsqCubeSeed Δ_aL = Δ_a := by
    dsimp only [Δ_aL, x, Δ_a]; rw [ratLiftι_ratDiv _ _ _ hseed_s3_π, map_mul]
    simp only [bsqSig3_def, bsqS3_def, map_sub, map_pow, bsqSeedLoc_ι]; ring
  have hΔb_ι : ratLiftι bsqCubeSeed Δ_bL = Δ_b := by
    dsimp only [Δ_bL, x, Δ_b]; rw [ratLiftι_ratDiv _ _ _ hseed_t3_π, map_mul]
    simp only [bsqTau3_def, bsqT3_def, map_sub, map_pow, bsqSeedLoc_ι]; ring
  have hΔg_ι : ratLiftι bsqCubeSeed Δ_gL = Δ_g := by
    dsimp only [Δ_gL, x, Δ_g]; rw [ratLiftι_ratDiv _ _ _ hseed_g3_π, map_mul]
    simp only [bsqSig3_def, bsqS3_def, map_sub, map_pow, bsqSeedLoc_ι]; ring
  have huth_ι : ratLiftι bsqCubeSeed uthL = uth := by
    dsimp only [uthL, x]; rw [stepULoc_map bsqCubeSeed _ (ratLiftι_ratDiv _) hseed_uv_ab_π]
    simp only [bsqSeedLoc_ι]; rfl
  have hvth_ι : ratLiftι bsqCubeSeed vthL = vth := by
    dsimp only [vthL, x]; rw [stepVLoc_map bsqCubeSeed _ (ratLiftι_ratDiv _) hseed_uv_ab_π]
    simp only [bsqSeedLoc_ι]; rfl
  have hzth_ι : ratLiftι bsqCubeSeed zthL = zth := by
    dsimp only [zthL, x]; rw [stepZLoc_map bsqCubeSeed _ (ratLiftι_ratDiv _) hseed_z_ab_π]
    simp only [bsqSeedLoc_ι]; rfl
  have hutb_ι : ratLiftι bsqCubeSeed utbL = utb := by
    dsimp only [utbL, x]; rw [stepULoc_map bsqCubeSeed _ (ratLiftι_ratDiv _) hseed_uv_ag_π]
    simp only [bsqSeedLoc_ι]; rfl
  have hvtb_ι : ratLiftι bsqCubeSeed vtbL = vtb := by
    dsimp only [vtbL, x]; rw [stepVLoc_map bsqCubeSeed _ (ratLiftι_ratDiv _) hseed_uv_ag_π]
    simp only [bsqSeedLoc_ι]; rfl
  have huhb_ι : ratLiftι bsqCubeSeed uhbL = uhb := by
    dsimp only [uhbL, x]; rw [stepULoc_map bsqCubeSeed _ (ratLiftι_ratDiv _) hseed_uv_bg_π]
    simp only [bsqSeedLoc_ι]; rfl
  have hvhb_ι : ratLiftι bsqCubeSeed vhbL = vhb := by
    dsimp only [vhbL, x]; rw [stepVLoc_map bsqCubeSeed _ (ratLiftι_ratDiv _) hseed_uv_bg_π]
    simp only [bsqSeedLoc_ι]; rfl
  have hzhb_ι : ratLiftι bsqCubeSeed zhbL = zhb := by
    dsimp only [zhbL, x]; rw [stepZLoc_map bsqCubeSeed _ (ratLiftι_ratDiv _) hseed_z_bg_π]
    simp only [bsqSeedLoc_ι]; rfl
  have hΔab_ι : ratLiftι bsqCubeSeed Δ_abL = Δ_ab := by
    dsimp only [Δ_abL, x, Δ_ab]; rw [ratLiftι_ratDiv _ _ _ hseed_t3_π, map_mul, hΔa_ι]
    simp only [bsqTau3_def, bsqT3_def, map_sub, map_pow, bsqSeedLoc_ι]; ring
  have hΔbg_ι : ratLiftι bsqCubeSeed Δ_bgL = Δ_bg := by
    dsimp only [Δ_bgL, x, Δ_bg]; rw [ratLiftι_ratDiv _ _ _ hseed_g3_π, map_mul, hΔb_ι]
    simp only [bsqSig3_def, bsqS3_def, map_sub, map_pow, bsqSeedLoc_ι]; ring
  have hu123L_ι : ratLiftι bsqCubeSeed u123_LL = u123_L := by
    dsimp only [u123_LL, x]; rw [stepULoc_map bsqCubeSeed _ (ratLiftι_ratDiv _) hπ_uv_L]
    dsimp only [x]; rw [hΔa_ι, huth_ι, hutb_ι, hvth_ι, hvtb_ι, hzt_ι]; simp only [bsqSeedLoc_ι]; rfl
  have hv123L_ι : ratLiftι bsqCubeSeed v123_LL = v123_L := by
    dsimp only [v123_LL, x]; rw [stepVLoc_map bsqCubeSeed _ (ratLiftι_ratDiv _) hπ_uv_L]
    dsimp only [x]; rw [hΔa_ι, huth_ι, hutb_ι, hvth_ι, hvtb_ι, hzt_ι]; simp only [bsqSeedLoc_ι]; rfl
  have hu123N_ι : ratLiftι bsqCubeSeed u123_NL = u123_N := by
    dsimp only [u123_NL, x]; rw [stepULoc_map bsqCubeSeed _ (ratLiftι_ratDiv _) hπ_uv_N]
    dsimp only [x]; rw [hΔg_ι, hutb_ι, huhb_ι, hvtb_ι, hvhb_ι, hzb_ι]; simp only [bsqSeedLoc_ι]; rfl
  have hv123N_ι : ratLiftι bsqCubeSeed v123_NL = v123_N := by
    dsimp only [v123_NL, x]; rw [stepVLoc_map bsqCubeSeed _ (ratLiftι_ratDiv _) hπ_uv_N]
    dsimp only [x]; rw [hΔg_ι, hutb_ι, huhb_ι, hvtb_ι, hvhb_ι, hzb_ι]; simp only [bsqSeedLoc_ι]; rfl
  have hz_ab : bsqZDen p q α β Δ u ut uh v vt vh ≠ 0 := by
    rw [← show ratLiftι bsqCubeSeed (bsqZDen (x 0) (x 1) (x 2) (x 3) (x 5) (x 6) (x 7) (x 8)
        (x 10) (x 11) (x 12)) = bsqZDen p q α β Δ u ut uh v vt vh from by
      rw [bsqZDen_def, bsqZDen_def]; dsimp only [x]; simp only [bsqFu_def, bsqFv_def, bsqGu_def,
        bsqGv_def, bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def, map_sub,
        map_add, map_mul, map_pow, bsqSeedLoc_ι]; rfl]
    exact ratLiftπ_ne_zero_imp_ratLiftι_ne_zero bsqCubeSeed hseed_z_ab_π
  have hz_bg : bsqZDen p q β γ Δ u uh ub v vh vb ≠ 0 := by
    rw [← show ratLiftι bsqCubeSeed (bsqZDen (x 0) (x 1) (x 3) (x 4) (x 5) (x 6) (x 8) (x 9)
        (x 10) (x 12) (x 13)) = bsqZDen p q β γ Δ u uh ub v vh vb from by
      rw [bsqZDen_def, bsqZDen_def]; dsimp only [x]; simp only [bsqFu_def, bsqFv_def, bsqGu_def,
        bsqGv_def, bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def, map_sub,
        map_add, map_mul, map_pow, bsqSeedLoc_ι]; rfl]
    exact ratLiftπ_ne_zero_imp_ratLiftι_ne_zero bsqCubeSeed hseed_z_bg_π
  have hS_aDb : bsqSideDen p q α Δ_b uh uth vh vth zh ≠ 0 := by
    rw [← show ratLiftι bsqCubeSeed (bsqSideDen (x 0) (x 1) (x 2) Δ_bL (x 8) uthL (x 12)
        vthL zhL) = bsqSideDen p q α Δ_b uh uth vh vth zh from by
      rw [bsqSideDen_def, bsqSideDen_def]; dsimp only [x]; simp only [bsqFu_def, bsqFv_def,
        bsqSig3_def, bsqS3_def, bsqR_def, map_sub, map_add, map_mul, map_neg, map_pow, hΔb_ι,
        huth_ι, hvth_ι, hzh_ι, bsqSeedLoc_ι]; rfl]
    refine ratLiftπ_ne_zero_imp_ratLiftι_ne_zero bsqCubeSeed ?_; rw [bsqSideDen_def]; dsimp only [x]
    simp only [bsqFu_def, bsqFv_def, bsqSig3_def, bsqS3_def, bsqR_def, map_sub, map_add, map_mul,
      map_neg, map_pow, hΔb_π, huth_π, hvth_π, hzh_π, bsqSeedLoc_π]
    dsimp only [bsqCubeSeed]; norm_num
  have hS_gDb : bsqSideDen p q γ Δ_b uh uhb vh vhb zh ≠ 0 := by
    rw [← show ratLiftι bsqCubeSeed (bsqSideDen (x 0) (x 1) (x 4) Δ_bL (x 8) uhbL (x 12)
        vhbL zhL) = bsqSideDen p q γ Δ_b uh uhb vh vhb zh from by
      rw [bsqSideDen_def, bsqSideDen_def]; dsimp only [x]; simp only [bsqFu_def, bsqFv_def,
        bsqSig3_def, bsqS3_def, bsqR_def, map_sub, map_add, map_mul, map_neg, map_pow, hΔb_ι,
        huhb_ι, hvhb_ι, hzh_ι, bsqSeedLoc_ι]; rfl]
    refine ratLiftπ_ne_zero_imp_ratLiftι_ne_zero bsqCubeSeed ?_; rw [bsqSideDen_def]; dsimp only [x]
    simp only [bsqFu_def, bsqFv_def, bsqSig3_def, bsqS3_def, bsqR_def, map_sub, map_add, map_mul,
      map_neg, map_pow, hΔb_π, huhb_π, hvhb_π, hzh_π, bsqSeedLoc_π]
    dsimp only [bsqCubeSeed]; norm_num
  have hS_bDa : bsqSideDen p q β Δ_a ut uth vt vth zt ≠ 0 := by
    rw [← show ratLiftι bsqCubeSeed (bsqSideDen (x 0) (x 1) (x 3) Δ_aL (x 7) uthL (x 11)
        vthL ztL) = bsqSideDen p q β Δ_a ut uth vt vth zt from by
      rw [bsqSideDen_def, bsqSideDen_def]; dsimp only [x]; simp only [bsqFu_def, bsqFv_def,
        bsqSig3_def, bsqS3_def, bsqR_def, map_sub, map_add, map_mul, map_neg, map_pow, hΔa_ι,
        huth_ι, hvth_ι, hzt_ι, bsqSeedLoc_ι]; rfl]
    refine ratLiftπ_ne_zero_imp_ratLiftι_ne_zero bsqCubeSeed ?_; rw [bsqSideDen_def]; dsimp only [x]
    simp only [bsqFu_def, bsqFv_def, bsqSig3_def, bsqS3_def, bsqR_def, map_sub, map_add, map_mul,
      map_neg, map_pow, hΔa_π, huth_π, hvth_π, hzt_π, bsqSeedLoc_π]
    dsimp only [bsqCubeSeed]; norm_num
  have hS_bDg : bsqSideDen p q β Δ_g ub uhb vb vhb zb ≠ 0 := by
    rw [← show ratLiftι bsqCubeSeed (bsqSideDen (x 0) (x 1) (x 3) Δ_gL (x 9) uhbL (x 13)
        vhbL zbL) = bsqSideDen p q β Δ_g ub uhb vb vhb zb from by
      rw [bsqSideDen_def, bsqSideDen_def]; dsimp only [x]; simp only [bsqFu_def, bsqFv_def,
        bsqSig3_def, bsqS3_def, bsqR_def, map_sub, map_add, map_mul, map_neg, map_pow, hΔg_ι,
        huhb_ι, hvhb_ι, hzb_ι, bsqSeedLoc_ι]; rfl]
    refine ratLiftπ_ne_zero_imp_ratLiftι_ne_zero bsqCubeSeed ?_; rw [bsqSideDen_def]; dsimp only [x]
    simp only [bsqFu_def, bsqFv_def, bsqSig3_def, bsqS3_def, bsqR_def, map_sub, map_add, map_mul,
      map_neg, map_pow, hΔg_π, huhb_π, hvhb_π, hzb_π, bsqSeedLoc_π]
    dsimp only [bsqCubeSeed]; norm_num
  have huv_L : bsqUVDen p q β γ ut uth utb vt vth vtb zt ≠ 0 := by
    rw [← show ratLiftι bsqCubeSeed (bsqUVDen (x 0) (x 1) (x 3) (x 4) (x 7) uthL utbL
        (x 11) vthL vtbL ztL) = bsqUVDen p q β γ ut uth utb vt vth vtb zt from by
      rw [bsqUVDen_def, bsqUVDen_def]; dsimp only [x]; simp only [bsqS3_def, bsqT3_def, bsqGu_def,
        bsqFu_def, bsqGv_def, bsqFv_def, bsqTau3_def, bsqSig3_def, map_mul, map_sub, map_add,
        map_pow, huth_ι, hutb_ι, hvth_ι, hvtb_ι, hzt_ι, bsqSeedLoc_ι]; rfl]
    exact ratLiftπ_ne_zero_imp_ratLiftι_ne_zero bsqCubeSeed hπ_uv_L
  have hz_L : bsqZDen p q β γ Δ_a ut uth utb vt vth vtb ≠ 0 := by
    rw [← show ratLiftι bsqCubeSeed (bsqZDen (x 0) (x 1) (x 3) (x 4) Δ_aL (x 7) uthL utbL
        (x 11) vthL vtbL) = bsqZDen p q β γ Δ_a ut uth utb vt vth vtb from by
      rw [bsqZDen_def, bsqZDen_def]; dsimp only [x]; simp only [bsqFu_def, bsqFv_def, bsqGu_def,
        bsqGv_def, bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def, map_sub,
        map_add, map_mul, map_pow, hΔa_ι, huth_ι, hutb_ι, hvth_ι, hvtb_ι, bsqSeedLoc_ι]; rfl]
    refine ratLiftπ_ne_zero_imp_ratLiftι_ne_zero bsqCubeSeed ?_; rw [bsqZDen_def]; dsimp only [x]
    simp only [bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def, bsqS3_def, bsqSig3_def, bsqT3_def,
      bsqTau3_def, bsqR_def, bsqRho_def, map_sub, map_add, map_mul, map_pow, hΔa_π, huth_π,
      hutb_π, hvth_π, hvtb_π, bsqSeedLoc_π]; dsimp only [bsqCubeSeed]; norm_num
  have huv_M : bsqUVDen p q α γ uh uth uhb vh vth vhb zh ≠ 0 := by
    rw [← show ratLiftι bsqCubeSeed (bsqUVDen (x 0) (x 1) (x 2) (x 4) (x 8) uthL uhbL
        (x 12) vthL vhbL zhL) = bsqUVDen p q α γ uh uth uhb vh vth vhb zh from by
      rw [bsqUVDen_def, bsqUVDen_def]; dsimp only [x]; simp only [bsqS3_def, bsqT3_def, bsqGu_def,
        bsqFu_def, bsqGv_def, bsqFv_def, bsqTau3_def, bsqSig3_def, map_mul, map_sub, map_add,
        map_pow, huth_ι, huhb_ι, hvth_ι, hvhb_ι, hzh_ι, bsqSeedLoc_ι]; rfl]
    exact ratLiftπ_ne_zero_imp_ratLiftι_ne_zero bsqCubeSeed hπ_uv_M
  have hz_M : bsqZDen p q α γ Δ_b uh uth uhb vh vth vhb ≠ 0 := by
    rw [← show ratLiftι bsqCubeSeed (bsqZDen (x 0) (x 1) (x 2) (x 4) Δ_bL (x 8) uthL uhbL
        (x 12) vthL vhbL) = bsqZDen p q α γ Δ_b uh uth uhb vh vth vhb from by
      rw [bsqZDen_def, bsqZDen_def]; dsimp only [x]; simp only [bsqFu_def, bsqFv_def, bsqGu_def,
        bsqGv_def, bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def, map_sub,
        map_add, map_mul, map_pow, hΔb_ι, huth_ι, huhb_ι, hvth_ι, hvhb_ι, bsqSeedLoc_ι]; rfl]
    refine ratLiftπ_ne_zero_imp_ratLiftι_ne_zero bsqCubeSeed ?_; rw [bsqZDen_def]; dsimp only [x]
    simp only [bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def, bsqS3_def, bsqSig3_def, bsqT3_def,
      bsqTau3_def, bsqR_def, bsqRho_def, map_sub, map_add, map_mul, map_pow, hΔb_π, huth_π,
      huhb_π, hvth_π, hvhb_π, bsqSeedLoc_π]; dsimp only [bsqCubeSeed]; norm_num
  have huv_N : bsqUVDen p q α β ub utb uhb vb vtb vhb zb ≠ 0 := by
    rw [← show ratLiftι bsqCubeSeed (bsqUVDen (x 0) (x 1) (x 2) (x 3) (x 9) utbL uhbL
        (x 13) vtbL vhbL zbL) = bsqUVDen p q α β ub utb uhb vb vtb vhb zb from by
      rw [bsqUVDen_def, bsqUVDen_def]; dsimp only [x]; simp only [bsqS3_def, bsqT3_def, bsqGu_def,
        bsqFu_def, bsqGv_def, bsqFv_def, bsqTau3_def, bsqSig3_def, map_mul, map_sub, map_add,
        map_pow, hutb_ι, huhb_ι, hvtb_ι, hvhb_ι, hzb_ι, bsqSeedLoc_ι]; rfl]
    exact ratLiftπ_ne_zero_imp_ratLiftι_ne_zero bsqCubeSeed hπ_uv_N
  have hz_N : bsqZDen p q α β Δ_g ub utb uhb vb vtb vhb ≠ 0 := by
    rw [← show ratLiftι bsqCubeSeed (bsqZDen (x 0) (x 1) (x 2) (x 3) Δ_gL (x 9) utbL uhbL
        (x 13) vtbL vhbL) = bsqZDen p q α β Δ_g ub utb uhb vb vtb vhb from by
      rw [bsqZDen_def, bsqZDen_def]; dsimp only [x]; simp only [bsqFu_def, bsqFv_def, bsqGu_def,
        bsqGv_def, bsqS3_def, bsqSig3_def, bsqT3_def, bsqTau3_def, bsqR_def, bsqRho_def, map_sub,
        map_add, map_mul, map_pow, hΔg_ι, hutb_ι, huhb_ι, hvtb_ι, hvhb_ι, bsqSeedLoc_ι]; rfl]
    refine ratLiftπ_ne_zero_imp_ratLiftι_ne_zero bsqCubeSeed ?_; rw [bsqZDen_def]; dsimp only [x]
    simp only [bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def, bsqS3_def, bsqSig3_def, bsqT3_def,
      bsqTau3_def, bsqR_def, bsqRho_def, map_sub, map_add, map_mul, map_pow, hΔg_π, hutb_π,
      huhb_π, hvtb_π, hvhb_π, bsqSeedLoc_π]; dsimp only [bsqCubeSeed]; norm_num
  have hS_abgL : bsqSideDen p q γ Δ_ab uth u123_L vth v123_L zth ≠ 0 := by
    rw [← show ratLiftι bsqCubeSeed (bsqSideDen (x 0) (x 1) (x 4) Δ_abL uthL u123_LL
        vthL v123_LL zthL) = bsqSideDen p q γ Δ_ab uth u123_L vth v123_L zth from by
      rw [bsqSideDen_def, bsqSideDen_def]; dsimp only [x]; simp only [bsqFu_def, bsqFv_def,
        bsqSig3_def, bsqS3_def, bsqR_def, map_sub, map_add, map_mul, map_neg, map_pow, hΔab_ι,
        huth_ι, hu123L_ι, hvth_ι, hv123L_ι, hzth_ι, bsqSeedLoc_ι]; rfl]
    refine ratLiftπ_ne_zero_imp_ratLiftι_ne_zero bsqCubeSeed ?_; rw [bsqSideDen_def]; dsimp only [x]
    simp only [bsqFu_def, bsqFv_def, bsqSig3_def, bsqS3_def, bsqR_def, map_sub, map_add, map_mul,
      map_neg, map_pow, hΔab_π, huth_π, hu123L_π, hvth_π, hv123L_π, hzth_π, bsqSeedLoc_π]
    dsimp only [bsqCubeSeed]; norm_num
  have hS_bgaN : bsqSideDen p q α Δ_bg uhb u123_N vhb v123_N zhb ≠ 0 := by
    rw [← show ratLiftι bsqCubeSeed (bsqSideDen (x 0) (x 1) (x 2) Δ_bgL uhbL u123_NL
        vhbL v123_NL zhbL) = bsqSideDen p q α Δ_bg uhb u123_N vhb v123_N zhb from by
      rw [bsqSideDen_def, bsqSideDen_def]; dsimp only [x]; simp only [bsqFu_def, bsqFv_def,
        bsqSig3_def, bsqS3_def, bsqR_def, map_sub, map_add, map_mul, map_neg, map_pow, hΔbg_ι,
        huhb_ι, hu123N_ι, hvhb_ι, hv123N_ι, hzhb_ι, bsqSeedLoc_ι]; rfl]
    refine ratLiftπ_ne_zero_imp_ratLiftι_ne_zero bsqCubeSeed ?_; rw [bsqSideDen_def]; dsimp only [x]
    simp only [bsqFu_def, bsqFv_def, bsqSig3_def, bsqS3_def, bsqR_def, map_sub, map_add, map_mul,
      map_neg, map_pow, hΔbg_π, huhb_π, hu123N_π, hvhb_π, hv123N_π, hzhb_π, bsqSeedLoc_π]
    dsimp only [bsqCubeSeed]; norm_num
  exact ⟨hz_ab, hz_bg, hS_aDb, hS_gDb, hS_bDa, hS_bDg, huv_L, hz_L, huv_M, hz_M,
    huv_N, hz_N, hS_abgL, hS_bgaN⟩

end SeedNonvanishing

/-! ### 3. Generic 3D consistency identity in `FracPoly 15` -/

private lemma g0_gaugeStep_uv {F : Type*} [Field F] (p q α Δ u ut v vt z : F)
    (hs : bsqS3 p α ≠ 0) (hr : bsqR p q ≠ 0) :
    let fu := bsqFu (bsqSig3 q α) (bsqS3 p α) u ut
    let fv := bsqFv (bsqSig3 q α) (bsqS3 p α) v vt
    let r := bsqR p q; let xt := fu / r - z; let wt := -fv / r - z * xt
    let Gt := gaugeStep (bsqGaugeLaxMat 0 0 wt xt p α) (bsqGaugeLaxMat 0 0 wt xt q α)
      (g0Matrix Δ u v z)
    gaugeU Gt = ut ∧ gaugeV Gt = vt := by
  intro fu fv r xt wt Gt
  let G₀ := g0Matrix Δ u v z; let s3 := bsqS3 p α
  have hu : gaugeU Gt = ut := by
    have h := gaugeU_gaugeStep 0 0 wt xt p q α G₀ hs; dsimp only at h
    have hrhs : r * (G₀ 0 1 * wt + G₀ 0 2 * xt - (G₀ 1 1 + G₀ 2 2)) = fu := by
      dsimp only [G₀, xt, r]; simp only [g0Matrix_def, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      field_simp [hr]; ring
    dsimp only [G₀] at h hrhs; rw [gaugeU_g0Matrix] at h; rw [hrhs] at h
    have hdiff : s3 * (gaugeU Gt - ut) = 0 := by
      have hfu' : fu = bsqSig3 q α * u - s3 * ut := by dsimp only [fu, s3]; rw [bsqFu_def]
      rw [bsqFu_def, hfu'] at h; dsimp only [s3, Gt] at h ⊢; linear_combination -h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hs)
  have hv : gaugeV Gt = vt := by
    have h := gaugeV_gaugeStep 0 0 wt xt p q α G₀ hs; dsimp only at h
    have hrhs : r * (minor3 G₀ 1 0 * wt - minor3 G₀ 2 0 * xt - minor3 G₀ 0 0) = fv := by
      dsimp only [G₀, wt, xt, r]; simp only [minor3_one_zero, minor3_two_zero, minor3_zero_zero,
        g0Matrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      field_simp [hr]; ring
    dsimp only [G₀] at h hrhs; rw [gaugeV_g0Matrix] at h; rw [hrhs] at h
    have hdiff : s3 * (gaugeV Gt - vt) = 0 := by
      have hfv' : fv = bsqSig3 q α * v - s3 * vt := by dsimp only [fv, s3]; rw [bsqFv_def]
      rw [bsqFv_def, hfv'] at h; dsimp only [s3, Gt] at h ⊢; linear_combination -h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hs)
  exact ⟨hu, hv⟩

/-- Generic 3D consistency identity for the BSQ-Q3 evolution maps in `FracPoly 15`. -/
theorem frac_bsqQ3_cube_consistency :
    let p := bsqFracX 0; let q := bsqFracX 1
    let α := bsqFracX 2; let β := bsqFracX 3; let γ := bsqFracX 4; let Δ := bsqFracX 5
    let u := bsqFracX 6; let ut := bsqFracX 7; let uh := bsqFracX 8; let ub := bsqFracX 9
    let v := bsqFracX 10; let vt := bsqFracX 11; let vh := bsqFracX 12; let vb := bsqFracX 13
    let z := bsqFracX 14
    let zt := bsqQ3SideZT p q α Δ u ut v vt z
    let zh := bsqQ3SideZH p q β Δ u uh v vh z
    let zb := bsqQ3SideZT p q γ Δ u ub v vb z
    let uth := bsqQ3StepU p q α β Δ u ut uh v vt vh z
    let vth := bsqQ3StepV p q α β Δ u ut uh v vt vh z
    let utb := bsqQ3StepU p q α γ Δ u ut ub v vt vb z
    let vtb := bsqQ3StepV p q α γ Δ u ut ub v vt vb z
    let uhb := bsqQ3StepU p q β γ Δ u uh ub v vh vb z
    let vhb := bsqQ3StepV p q β γ Δ u uh ub v vh vb z
    let Δ_a := (bsqSig3 q α / bsqS3 p α) * Δ
    let Δ_b := (bsqTau3 q β / bsqT3 p β) * Δ
    let Δ_g := (bsqSig3 q γ / bsqS3 p γ) * Δ
    let u123_L := bsqQ3StepU p q β γ Δ_a ut uth utb vt vth vtb zt
    let v123_L := bsqQ3StepV p q β γ Δ_a ut uth utb vt vth vtb zt
    let z123_L := bsqQ3StepZ p q β γ Δ_a ut uth utb vt vth vtb
    let u123_M := bsqQ3StepU p q α γ Δ_b uh uth uhb vh vth vhb zh
    let v123_M := bsqQ3StepV p q α γ Δ_b uh uth uhb vh vth vhb zh
    let z123_M := bsqQ3StepZ p q α γ Δ_b uh uth uhb vh vth vhb
    let u123_N := bsqQ3StepU p q α β Δ_g ub utb uhb vb vtb vhb zb
    let v123_N := bsqQ3StepV p q α β Δ_g ub utb uhb vb vtb vhb zb
    let z123_N := bsqQ3StepZ p q α β Δ_g ub utb uhb vb vtb vhb
    u123_L = u123_M ∧ u123_M = u123_N ∧
    v123_L = v123_M ∧ v123_M = v123_N ∧
    z123_L = z123_M ∧ z123_M = z123_N := by
  intro p q α β γ Δ u ut uh ub v vt vh vb z zt zh zb uth vth utb vtb uhb vhb
    Δ_a Δ_b Δ_g u123_L v123_L z123_L u123_M v123_M z123_M u123_N v123_N z123_N
  let zth := bsqQ3StepZ p q α β Δ u ut uh v vt vh
  let zhb := bsqQ3StepZ p q β γ Δ u uh ub v vh vb
  obtain ⟨hs3, ht3, hg3, hr, hKw_ab, hKw_ag, hKw_bg, hwh_wt, hwb_wt, hwb_wh,
    hwtb_th, hwhb_th, hwhb_tb, hSideT, hSideH, hSideB⟩ := seed_nz_part1
  obtain ⟨hz_ab, hz_bg, hS_aDb, hS_gDb, hS_bDa, hS_bDg, huv_L, hz_L, huv_M, hz_M,
    huv_N, hz_N, hS_abgL, hS_bgaN⟩ := seed_nz_part2
  let fu := bsqFu (bsqSig3 q α) (bsqS3 p α) u ut
  let fv := bsqFv (bsqSig3 q α) (bsqS3 p α) v vt
  let gu := bsqGu (bsqTau3 q β) (bsqT3 p β) u uh
  let gv := bsqGv (bsqTau3 q β) (bsqT3 p β) v vh
  let bu := bsqFu (bsqSig3 q γ) (bsqS3 p γ) u ub
  let bv := bsqFv (bsqSig3 q γ) (bsqS3 p γ) v vb
  let r := bsqR p q
  let xt := fu / r - z; let wt := -fv / r - z * xt
  let xh := gu / r - z; let wh := -gv / r - z * xh
  let xb := bu / r - z; let wb := -bv / r - z * xb
  let wth := (xh - xt) / (wh - wt); let xth := (β ^ 3 - α ^ 3) / (wh - wt)
  let wtb := (xb - xt) / (wb - wt); let xtb := (γ ^ 3 - α ^ 3) / (wb - wt)
  let whb := (xb - xh) / (wb - wh); let xhb := (γ ^ 3 - β ^ 3) / (wb - wh)
  let wthb := (xtb - xth) / (wtb - wth)
  let xthb := wt * wthb - 0 + (γ ^ 3 - β ^ 3) / (wtb - wth)
  let ytb := wt * (wtb - wth); let yhb := wh * (whb - wth)
  let G₀ := g0Matrix Δ u v z
  let Gt := gaugeStep (bsqGaugeLaxMat 0 0 wt xt p α) (bsqGaugeLaxMat 0 0 wt xt q α) G₀
  let Gh := gaugeStep (bsqGaugeLaxMat 0 0 wh xh p β) (bsqGaugeLaxMat 0 0 wh xh q β) G₀
  let Gb := gaugeStep (bsqGaugeLaxMat 0 0 wb xb p γ) (bsqGaugeLaxMat 0 0 wb xb q γ) G₀
  let Gth := gaugeStep (bsqGaugeLaxMat wh 0 wth xth p α) (bsqGaugeLaxMat wh 0 wth xth q α) Gh
  let Gtb := gaugeStep (bsqGaugeLaxMat wb 0 wtb xtb p α) (bsqGaugeLaxMat wb 0 wtb xtb q α) Gb
  let Ghb := gaugeStep (bsqGaugeLaxMat wb 0 whb xhb p β) (bsqGaugeLaxMat wb 0 whb xhb q β) Gb
  let Gthb := gaugeStep (bsqGaugeLaxMat wth 0 wthb xthb p γ)
    (bsqGaugeLaxMat wth 0 wthb xthb q γ) Gth
  have hGt_mul : Gt * bsqGaugeLaxMat 0 0 wt xt p α = bsqGaugeLaxMat 0 0 wt xt q α * G₀ :=
    gaugeStep_mul _ _ _ (by rw [det_bsqGaugeLaxMat]; exact hs3)
  have hGh_mul : Gh * bsqGaugeLaxMat 0 0 wh xh p β = bsqGaugeLaxMat 0 0 wh xh q β * G₀ :=
    gaugeStep_mul _ _ _ (by rw [det_bsqGaugeLaxMat, ← bsqT3_eq_bsqS3]; exact ht3)
  have hGb_mul : Gb * bsqGaugeLaxMat 0 0 wb xb p γ = bsqGaugeLaxMat 0 0 wb xb q γ * G₀ :=
    gaugeStep_mul _ _ _ (by rw [det_bsqGaugeLaxMat]; exact hg3)
  have hGth_h : Gth * bsqGaugeLaxMat wh 0 wth xth p α = bsqGaugeLaxMat wh 0 wth xth q α * Gh :=
    gaugeStep_mul _ _ _ (by rw [det_bsqGaugeLaxMat]; exact hs3)
  have hGtb_b : Gtb * bsqGaugeLaxMat wb 0 wtb xtb p α = bsqGaugeLaxMat wb 0 wtb xtb q α * Gb :=
    gaugeStep_mul _ _ _ (by rw [det_bsqGaugeLaxMat]; exact hs3)
  have hGhb_b : Ghb * bsqGaugeLaxMat wb 0 whb xhb p β = bsqGaugeLaxMat wb 0 whb xhb q β * Gb :=
    gaugeStep_mul _ _ _ (by rw [det_bsqGaugeLaxMat, ← bsqT3_eq_bsqS3]; exact ht3)
  have hGthb_th : Gthb * bsqGaugeLaxMat wth 0 wthb xthb p γ =
      bsqGaugeLaxMat wth 0 wthb xthb q γ * Gth :=
    gaugeStep_mul _ _ _ (by rw [det_bsqGaugeLaxMat]; exact hg3)
  have hG02 : G₀ 0 2 ≠ 0 := by dsimp only [G₀]; rw [g0Matrix_02]; exact one_ne_zero
  have hG0u : gaugeU G₀ = u := gaugeU_g0Matrix _ _ _ _
  have hG0v : gaugeV G₀ = v := gaugeV_g0Matrix _ _ _ _
  have hG0z : gaugeZ G₀ = z := gaugeZ_g0Matrix _ _ _ _
  have hG0det : G₀.det = Δ := g0Matrix_det _ _ _ _
  have huv_t : gaugeU Gt = ut ∧ gaugeV Gt = vt := by
    have h := g0_gaugeStep_uv p q α Δ u ut v vt z hs3 hr
    dsimp only at h
    exact h
  have huv_h : gaugeU Gh = uh ∧ gaugeV Gh = vh := by
    have h := g0_gaugeStep_uv p q β Δ u uh v vh z (by rwa [← bsqT3_eq_bsqS3]) hr
    dsimp only at h
    dsimp only [Gh, wh, xh, gu, gv, r]
    simpa only [bsqT3_eq_bsqS3, bsqTau3_eq_bsqSig3, bsqGu_eq_bsqFu, bsqGv_eq_bsqFv] using h
  have huv_b : gaugeU Gb = ub ∧ gaugeV Gb = vb := by
    have h := g0_gaugeStep_uv p q γ Δ u ub v vb z hg3 hr
    dsimp only at h
    exact h
  have hzt : gaugeZ Gt = zt := by
    have h := gaugeZ_gaugeStep 0 0 wt xt p q α G₀ Gt hs3 hG02 hGt_mul (by
      rw [hG0u, hG0v, hG0z, hG0det, huv_t.1, huv_t.2]
      rw [bsqSideDen_def] at hSideT; exact hSideT)
    rwa [hG0u, hG0v, hG0z, hG0det, huv_t.1, huv_t.2] at h
  have hzh : gaugeZ Gh = zh := by
    have h := gaugeZ_gaugeStep 0 0 wh xh p q β G₀ Gh (by rwa [← bsqT3_eq_bsqS3]) hG02 hGh_mul (by
      rw [hG0u, hG0v, hG0z, hG0det, huv_h.1, huv_h.2]
      rw [bsqSideDen_def] at hSideH; exact hSideH)
    dsimp only [zh]; rw [bsqSideZH_eq_bsqSideZT]
    rwa [hG0u, hG0v, hG0z, hG0det, huv_h.1, huv_h.2] at h
  have hzb : gaugeZ Gb = zb := by
    have h := gaugeZ_gaugeStep 0 0 wb xb p q γ G₀ Gb hg3 hG02 hGb_mul (by
      rw [hG0u, hG0v, hG0z, hG0det, huv_b.1, huv_b.2]
      rw [bsqSideDen_def] at hSideB; exact hSideB)
    rwa [hG0u, hG0v, hG0z, hG0det, huv_b.1, huv_b.2] at h
  have hGth_t : Gth * bsqGaugeLaxMat wt 0 wth xth p β = bsqGaugeLaxMat wt 0 wth xth q β * Gt := by
    refine gaugeCompatTransfer hGh_mul hGt_mul hGth_h ?_ ?_
      (by rw [det_bsqGaugeLaxMat, ← bsqT3_eq_bsqS3]; exact ht3)
      (by rw [det_bsqGaugeLaxMat]; exact hs3)
    · dsimp only [wth, xth]; simpa only [zero_mul, sub_zero, zero_add] using
        (bsqGaugeLaxCompat (0 : FracPoly 15) 0 wt xt wh xh 0 0 p α β hwh_wt (by ring)).symm
    · dsimp only [wth, xth]; simpa only [zero_mul, sub_zero, zero_add] using
        (bsqGaugeLaxCompat (0 : FracPoly 15) 0 wt xt wh xh 0 0 q α β hwh_wt (by ring)).symm
  have hGtb_t : Gtb * bsqGaugeLaxMat wt 0 wtb xtb p γ = bsqGaugeLaxMat wt 0 wtb xtb q γ * Gt := by
    refine gaugeCompatTransfer hGb_mul hGt_mul hGtb_b ?_ ?_
      (by rw [det_bsqGaugeLaxMat]; exact hg3) (by rw [det_bsqGaugeLaxMat]; exact hs3)
    · dsimp only [wtb, xtb]; simpa only [zero_mul, sub_zero, zero_add] using
        (bsqGaugeLaxCompat (0 : FracPoly 15) 0 wt xt wb xb 0 0 p α γ hwb_wt (by ring)).symm
    · dsimp only [wtb, xtb]; simpa only [zero_mul, sub_zero, zero_add] using
        (bsqGaugeLaxCompat (0 : FracPoly 15) 0 wt xt wb xb 0 0 q α γ hwb_wt (by ring)).symm
  have hGhb_h : Ghb * bsqGaugeLaxMat wh 0 whb xhb p γ = bsqGaugeLaxMat wh 0 whb xhb q γ * Gh := by
    refine gaugeCompatTransfer hGb_mul hGh_mul hGhb_b ?_ ?_
      (by rw [det_bsqGaugeLaxMat]; exact hg3)
      (by rw [det_bsqGaugeLaxMat, ← bsqT3_eq_bsqS3]; exact ht3)
    · dsimp only [whb, xhb]; simpa only [zero_mul, sub_zero, zero_add] using
        (bsqGaugeLaxCompat (0 : FracPoly 15) 0 wh xh wb xb 0 0 p β γ hwb_wh (by ring)).symm
    · dsimp only [whb, xhb]; simpa only [zero_mul, sub_zero, zero_add] using
        (bsqGaugeLaxCompat (0 : FracPoly 15) 0 wh xh wb xb 0 0 q β γ hwb_wh (by ring)).symm
  have huv_th : gaugeU Gth = uth ∧ gaugeV Gth = vth := by
    have h := gauge_eq_bsqQ3StepUV 0 0 wt xt wh xh 0 p q α β Δ G₀ Gt Gh Gth hs3 ht3
      hG02 hG0det hGt_mul hGh_mul
      (by rwa [hG0u, hG0v, hG0z, huv_t.1, huv_t.2, huv_h.1, huv_h.2])
      (fun _ ↦ by simpa only [zero_mul, sub_zero, zero_add] using hGth_h)
    rwa [hG0u, hG0v, hG0z, huv_t.1, huv_t.2, huv_h.1, huv_h.2] at h
  have huv_tb : gaugeU Gtb = utb ∧ gaugeV Gtb = vtb := by
    have h := gauge_eq_bsqQ3StepUV 0 0 wt xt wb xb 0 p q α γ Δ G₀ Gt Gb Gtb hs3
      (by rw [bsqT3_eq_bsqS3]; exact hg3) hG02 hG0det hGt_mul hGb_mul
      (by
        rw [hG0u, hG0v, hG0z, huv_t.1, huv_t.2, huv_b.1, huv_b.2,
          bsqGu_eq_bsqFu, bsqGv_eq_bsqFv, bsqTau3_eq_bsqSig3, bsqT3_eq_bsqS3]
        exact hKw_ag)
      (fun _ ↦ by simpa only [zero_mul, sub_zero, zero_add] using hGtb_b)
    rwa [hG0u, hG0v, hG0z, huv_t.1, huv_t.2, huv_b.1, huv_b.2] at h
  have huv_hb : gaugeU Ghb = uhb ∧ gaugeV Ghb = vhb := by
    have h := gauge_eq_bsqQ3StepUV 0 0 wh xh wb xb 0 p q β γ Δ G₀ Gh Gb Ghb
      (by rwa [← bsqT3_eq_bsqS3]) (by rw [bsqT3_eq_bsqS3]; exact hg3)
      hG02 hG0det hGh_mul hGb_mul
      (by
        rw [hG0u, hG0v, hG0z, huv_h.1, huv_h.2, huv_b.1, huv_b.2]
        simpa only [bsqGu_eq_bsqFu, bsqGv_eq_bsqFv, bsqTau3_eq_bsqSig3, bsqT3_eq_bsqS3] using
          hKw_bg)
      (fun _ ↦ by simpa only [zero_mul, sub_zero, zero_add] using hGhb_b)
    rwa [hG0u, hG0v, hG0z, huv_h.1, huv_h.2, huv_b.1, huv_b.2] at h
  obtain ⟨hwthb_M, hxthb_M, hwthb_N, hxthb_N, hyhb_tb⟩ :=
    lpBSQ_cube_top_edges_eq wt xt wh xh wb xb α β γ hwh_wt hwb_wt hwb_wh
  have hwthb_M' : wthb = (xhb - xth) / (whb - wth) := hwthb_M.symm
  have hxthb_M' : xthb = wh * ((xhb - xth) / (whb - wth)) - 0 +
      (γ ^ 3 - α ^ 3) / (whb - wth) := hxthb_M.symm
  have hwthb_N' : wthb = (xhb - xtb) / (whb - wtb) := hwthb_N.symm
  have hxthb_N' : xthb = wb * ((xhb - xtb) / (whb - wtb)) - 0 +
      (β ^ 3 - α ^ 3) / (whb - wtb) := hxthb_N.symm
  have hGthb_tb : Gthb * bsqGaugeLaxMat wtb ytb wthb xthb p β =
      bsqGaugeLaxMat wtb ytb wthb xthb q β * Gtb := by
    refine gaugeCompatTransfer hGth_t hGtb_t hGthb_th ?_ ?_
      (by rw [det_bsqGaugeLaxMat, ← bsqT3_eq_bsqS3]; exact ht3)
      (by rw [det_bsqGaugeLaxMat]; exact hg3)
    · exact bsqGaugeLaxCompat wt 0 wth xth wtb xtb 0 ytb p β γ hwtb_th (by dsimp only [ytb]; ring)
    · exact bsqGaugeLaxCompat wt 0 wth xth wtb xtb 0 ytb q β γ hwtb_th (by dsimp only [ytb]; ring)
  have hGthb_hb : Gthb * bsqGaugeLaxMat whb yhb wthb xthb p α =
      bsqGaugeLaxMat whb yhb wthb xthb q α * Ghb := by
    refine gaugeCompatTransfer hGth_h hGhb_h hGthb_th ?_ ?_
      (by rw [det_bsqGaugeLaxMat]; exact hs3) (by rw [det_bsqGaugeLaxMat]; exact hg3)
    · rw [hxthb_M', hwthb_M']
      exact bsqGaugeLaxCompat wh 0 wth xth whb xhb 0 yhb p α γ hwhb_th (by dsimp only [yhb]; ring)
    · rw [hxthb_M', hwthb_M']
      exact bsqGaugeLaxCompat wh 0 wth xth whb xhb 0 yhb q α γ hwhb_th (by dsimp only [yhb]; ring)
  have hGt02 : Gt 0 2 ≠ 0 := gaugeStep_02_ne_zero 0 0 wt xt p q α G₀ hs3 hG02 (by
    rw [hG0u, hG0v, hG0z, hG0det, huv_t.1, huv_t.2]
    rw [bsqSideDen_def] at hSideT; exact hSideT)
  have hGh02 : Gh 0 2 ≠ 0 := gaugeStep_02_ne_zero 0 0 wh xh p q β G₀
    (by rwa [← bsqT3_eq_bsqS3]) hG02 (by
      rw [hG0u, hG0v, hG0z, hG0det, huv_h.1, huv_h.2]
      rw [bsqSideDen_def] at hSideH; exact hSideH)
  have hGb02 : Gb 0 2 ≠ 0 := gaugeStep_02_ne_zero 0 0 wb xb p q γ G₀ hg3 hG02 (by
    rw [hG0u, hG0v, hG0z, hG0det, huv_b.1, huv_b.2]
    rw [bsqSideDen_def] at hSideB; exact hSideB)
  have hdetGt : Gt.det = Δ_a := by dsimp only [Gt, Δ_a]; rw [det_gaugeStep, hG0det]
  have hdetGh : Gh.det = Δ_b := by
    dsimp only [Gh, Δ_b]; rw [det_gaugeStep, hG0det, bsqTau3_eq_bsqSig3, bsqT3_eq_bsqS3]
  have hdetGb : Gb.det = Δ_g := by dsimp only [Gb, Δ_g]; rw [det_gaugeStep, hG0det]
  rw [bsqUVDen_def] at huv_L huv_M huv_N
  have huv_L_g : gaugeU Gthb = u123_L ∧ gaugeV Gthb = v123_L := by
    have h := gauge_eq_bsqQ3StepUV wt 0 wth xth wtb xtb ytb p q β γ Δ_a Gt Gth Gtb Gthb
      (by rwa [← bsqT3_eq_bsqS3]) (by rw [bsqT3_eq_bsqS3]; exact hg3) hGt02 hdetGt hGth_t hGtb_t
      (by
        rw [huv_t.1, huv_t.2, hzt, huv_th.1, huv_th.2, huv_tb.1, huv_tb.2]
        dsimp only at huv_L; exact right_ne_zero_of_mul huv_L)
      (fun _ ↦ hGthb_tb)
    rwa [huv_t.1, huv_t.2, hzt, huv_th.1, huv_th.2, huv_tb.1, huv_tb.2] at h
  have huv_M_g : gaugeU Gthb = u123_M ∧ gaugeV Gthb = v123_M := by
    have h := gauge_eq_bsqQ3StepUV wh 0 wth xth whb xhb yhb p q α γ Δ_b Gh Gth Ghb Gthb hs3
      (by rw [bsqT3_eq_bsqS3]; exact hg3) hGh02 hdetGh hGth_h hGhb_h
      (by
        rw [huv_h.1, huv_h.2, hzh, huv_th.1, huv_th.2, huv_hb.1, huv_hb.2]
        dsimp only at huv_M; exact right_ne_zero_of_mul huv_M)
      (fun _ ↦ by dsimp only; rw [← hxthb_M', ← hwthb_M']; exact hGthb_hb)
    rwa [huv_h.1, huv_h.2, hzh, huv_th.1, huv_th.2, huv_hb.1, huv_hb.2] at h
  have huv_N_g : gaugeU Gthb = u123_N ∧ gaugeV Gthb = v123_N := by
    have h := gauge_eq_bsqQ3StepUV wb 0 wtb xtb whb xhb yhb p q α β Δ_g Gb Gtb Ghb Gthb hs3 ht3
      hGb02 hdetGb hGtb_b hGhb_b
      (by
        rw [huv_b.1, huv_b.2, hzb, huv_tb.1, huv_tb.2, huv_hb.1, huv_hb.2]
        dsimp only at huv_N; exact right_ne_zero_of_mul huv_N)
      (fun _ ↦ by dsimp only; rw [← hxthb_N', ← hwthb_N']; exact hGthb_hb)
    rwa [huv_b.1, huv_b.2, hzb, huv_tb.1, huv_tb.2, huv_hb.1, huv_hb.2] at h
  have huLM : u123_L = u123_M := huv_L_g.1.symm.trans huv_M_g.1
  have huMN : u123_M = u123_N := huv_M_g.1.symm.trans huv_N_g.1
  have hvLM : v123_L = v123_M := huv_L_g.2.symm.trans huv_M_g.2
  have hvMN : v123_M = v123_N := huv_M_g.2.symm.trans huv_N_g.2
  have hUV_ab : bsqS3 p α * bsqT3 p β *
      ((bsqGu (bsqTau3 q β) (bsqT3 p β) u uh - bsqFu (bsqSig3 q α) (bsqS3 p α) u ut) * z +
        bsqGv (bsqTau3 q β) (bsqT3 p β) v vh - bsqFv (bsqSig3 q α) (bsqS3 p α) v vt) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hs3 ht3) hKw_ab
  have hUV_bg : bsqS3 p β * bsqT3 p γ *
      ((bsqGu (bsqTau3 q γ) (bsqT3 p γ) u ub - bsqFu (bsqSig3 q β) (bsqS3 p β) u uh) * z +
        bsqGv (bsqTau3 q γ) (bsqT3 p γ) v vb - bsqFv (bsqSig3 q β) (bsqS3 p β) v vh) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by rwa [← bsqT3_eq_bsqS3]) (by rw [bsqT3_eq_bsqS3]; exact hg3))
      ?_
    simpa only [bsqGu_eq_bsqFu, bsqGv_eq_bsqFv, bsqTau3_eq_bsqSig3, bsqT3_eq_bsqS3] using hKw_bg
  have hST_ne : let fu := bsqFu (bsqSig3 q α) (bsqS3 p α) u ut
      let fv := bsqFv (bsqSig3 q α) (bsqS3 p α) v vt; let r := bsqR p q
      (-fu ^ 2 - r * (u * fu + fv) - r ^ 2 * v) * z - fu * fv - r * u * fv - r ^ 2 * Δ ≠ 0 := by
    rw [bsqSideDen_def] at hSideT; exact hSideT
  have hSH_ne : let gu := bsqGu (bsqTau3 q β) (bsqT3 p β) u uh
      let gv := bsqGv (bsqTau3 q β) (bsqT3 p β) v vh; let r := bsqR p q
      (-gu ^ 2 - r * (u * gu + gv) - r ^ 2 * v) * z - gu * gv - r * u * gv - r ^ 2 * Δ ≠ 0 := by
    rw [bsqSideDen_def] at hSideH
    simpa only [bsqGu_eq_bsqFu, bsqGv_eq_bsqFv, bsqTau3_eq_bsqSig3, bsqT3_eq_bsqS3] using hSideH
  have hSB_ne : let gu := bsqGu (bsqTau3 q γ) (bsqT3 p γ) u ub
      let gv := bsqGv (bsqTau3 q γ) (bsqT3 p γ) v vb; let r := bsqR p q
      (-gu ^ 2 - r * (u * gu + gv) - r ^ 2 * v) * z - gu * gv - r * u * gv - r ^ 2 * Δ ≠ 0 := by
    rw [bsqSideDen_def] at hSideB
    simpa only [bsqGu_eq_bsqFu, bsqGv_eq_bsqFv, bsqTau3_eq_bsqSig3, bsqT3_eq_bsqS3] using hSideB
  have hS_aDb_ne : let fu' := bsqFu (bsqSig3 q α) (bsqS3 p α) uh uth
      let fv' := bsqFv (bsqSig3 q α) (bsqS3 p α) vh vth; let r := bsqR p q
      (-fu' ^ 2 - r * (uh * fu' + fv') - r ^ 2 * vh) * zh - fu' * fv' - r * uh * fv' -
        r ^ 2 * ((bsqTau3 q β / bsqT3 p β) * Δ) ≠ 0 := by
    rw [bsqSideDen_def] at hS_aDb; exact hS_aDb
  have hS_gDb_ne : let gu' := bsqGu (bsqTau3 q γ) (bsqT3 p γ) uh uhb
      let gv' := bsqGv (bsqTau3 q γ) (bsqT3 p γ) vh vhb; let r := bsqR p q
      (-gu' ^ 2 - r * (uh * gu' + gv') - r ^ 2 * vh) * zh - gu' * gv' - r * uh * gv' -
        r ^ 2 * ((bsqTau3 q β / bsqT3 p β) * Δ) ≠ 0 := by
    rw [bsqSideDen_def] at hS_gDb
    simpa only [bsqGu_eq_bsqFu, bsqGv_eq_bsqFv, bsqTau3_eq_bsqSig3, bsqT3_eq_bsqS3] using hS_gDb
  have hS_bDa_ne : let gu' := bsqGu (bsqTau3 q β) (bsqT3 p β) ut uth
      let gv' := bsqGv (bsqTau3 q β) (bsqT3 p β) vt vth; let r := bsqR p q
      (-gu' ^ 2 - r * (ut * gu' + gv') - r ^ 2 * vt) * zt - gu' * gv' - r * ut * gv' -
        r ^ 2 * ((bsqSig3 q α / bsqS3 p α) * Δ) ≠ 0 := by
    rw [bsqSideDen_def] at hS_bDa
    simpa only [bsqGu_eq_bsqFu, bsqGv_eq_bsqFv, bsqTau3_eq_bsqSig3, bsqT3_eq_bsqS3] using hS_bDa
  have hS_bDg_ne : let fu' := bsqFu (bsqSig3 q β) (bsqS3 p β) ub uhb
      let fv' := bsqFv (bsqSig3 q β) (bsqS3 p β) vb vhb; let r := bsqR p q
      (-fu' ^ 2 - r * (ub * fu' + fv') - r ^ 2 * vb) * zb - fu' * fv' - r * ub * fv' -
        r ^ 2 * ((bsqTau3 q γ / bsqT3 p γ) * Δ) ≠ 0 := by
    rw [bsqSideDen_def] at hS_bDg
    simpa only [bsqTau3_eq_bsqSig3, bsqT3_eq_bsqS3] using hS_bDg
  have hz_ab' : let fu := bsqFu (bsqSig3 q α) (bsqS3 p α) u ut
      let fv := bsqFv (bsqSig3 q α) (bsqS3 p α) v vt
      let gu := bsqGu (bsqTau3 q β) (bsqT3 p β) u uh
      let gv := bsqGv (bsqTau3 q β) (bsqT3 p β) v vh
      let s3 := bsqS3 p α; let t3 := bsqT3 p β; let r := bsqR p q; let rho := bsqRho α β
      s3 * gu * (fv * gu - fu * gv) + t3 * fu * (fu * gv - fv * gu) -
        r ^ 2 * rho * (gu - fu) * Δ + r * rho * u * (fu * gv - fv * gu) -
        r * s3 * t3 * (vh - vt) * (fv - gv) ≠ 0 := by
    rw [bsqZDen_def] at hz_ab; exact hz_ab
  have hz_bg' : let fu := bsqFu (bsqSig3 q β) (bsqS3 p β) u uh
      let fv := bsqFv (bsqSig3 q β) (bsqS3 p β) v vh
      let gu := bsqGu (bsqTau3 q γ) (bsqT3 p γ) u ub
      let gv := bsqGv (bsqTau3 q γ) (bsqT3 p γ) v vb
      let s3 := bsqS3 p β; let t3 := bsqT3 p γ; let r := bsqR p q; let rho := bsqRho β γ
      s3 * gu * (fv * gu - fu * gv) + t3 * fu * (fu * gv - fv * gu) -
        r ^ 2 * rho * (gu - fu) * Δ + r * rho * u * (fu * gv - fv * gu) -
        r * s3 * t3 * (vb - vh) * (fv - gv) ≠ 0 := by
    rw [bsqZDen_def] at hz_bg
    simpa only [bsqGu_eq_bsqFu, bsqGv_eq_bsqFv, bsqTau3_eq_bsqSig3, bsqT3_eq_bsqS3] using hz_bg
  have hzth_eq : gaugeZ Gth = zth := by
    have h1 := gaugeZ_gaugeStep wh 0 wth xth p q α Gh Gth hs3 hGh02 hGth_h (by
      rw [huv_h.1, huv_h.2, hzh, hdetGh, huv_th.1, huv_th.2]; exact hS_aDb_ne)
    rw [huv_h.1, huv_h.2, hzh, hdetGh, huv_th.1, huv_th.2] at h1
    have h2 := bsqQ3SideZT_shiftM_eq_bsqQ3StepZ p q α β Δ u ut uh v vt vh z
      hUV_ab hSH_ne hS_aDb_ne hz_ab'
    exact h1.trans h2
  have hzhb_eq : gaugeZ Ghb = zhb := by
    have h1 := gaugeZ_gaugeStep wh 0 whb xhb p q γ Gh Ghb hg3 hGh02 hGhb_h (by
      rw [huv_h.1, huv_h.2, hzh, hdetGh, huv_hb.1, huv_hb.2]
      rw [bsqSideDen_def] at hS_gDb; exact hS_gDb)
    rw [huv_h.1, huv_h.2, hzh, hdetGh, huv_hb.1, huv_hb.2] at h1
    have h2 := bsqQ3SideZH_shiftN_eq_bsqQ3StepZ p q β γ Δ u uh ub v vh vb z
      hUV_bg (by rw [bsqSideDen_def] at hSideH; exact hSideH)
      (by
        dsimp only; have hs := hS_gDb_ne; dsimp only [zh] at hs
        rwa [bsqSideZH_eq_bsqSideZT, bsqTau3_eq_bsqSig3 q β, bsqT3_eq_bsqS3 p β] at hs)
      hz_bg'
    dsimp only at h2
    have hzh' : bsqQ3SideZT p q β Δ u uh v vh z = zh :=
      (bsqSideZH_eq_bsqSideZT p q β Δ u uh v vh z).symm
    rw [bsqSideZH_eq_bsqSideZT, hzh', ← bsqTau3_eq_bsqSig3, ← bsqT3_eq_bsqS3] at h2
    exact h1.trans h2
  have hGth02 : Gth 0 2 ≠ 0 := gaugeStep_02_ne_zero wh 0 wth xth p q α Gh hs3 hGh02 (by
    rw [huv_h.1, huv_h.2, hzh, hdetGh, huv_th.1, huv_th.2]; exact hS_aDb_ne)
  have hGhb_eq : Ghb = gaugeStep (bsqGaugeLaxMat wh 0 whb xhb p γ)
      (bsqGaugeLaxMat wh 0 whb xhb q γ) Gh :=
    eq_gaugeStep_of_mul _ _ _ _ (by rw [det_bsqGaugeLaxMat]; exact hg3) hGhb_h
  have hGhb02 : Ghb 0 2 ≠ 0 := by
    rw [hGhb_eq]; refine gaugeStep_02_ne_zero wh 0 whb xhb p q γ Gh hg3 hGh02 ?_
    rw [← hGhb_eq, huv_h.1, huv_h.2, hzh, hdetGh, huv_hb.1, huv_hb.2]
    rw [bsqSideDen_def] at hS_gDb; exact hS_gDb
  have hdetGth : Gth.det = (bsqTau3 q β / bsqT3 p β) * Δ_a := by
    dsimp only [Gth, Δ_a]; rw [det_gaugeStep, hdetGh]; dsimp only [Δ_b]
    rw [bsqTau3_eq_bsqSig3, bsqT3_eq_bsqS3]; ring
  have hdetGhb : Ghb.det = (bsqSig3 q γ / bsqS3 p γ) * Δ_b := by
    rw [hGhb_eq, det_gaugeStep, hdetGh]
  have hzth_side : bsqQ3SideZT p q β Δ_a ut uth vt vth zt = zth := by
    have h := bsqQ3SideZH_shiftN_eq_bsqQ3StepZ p q α β Δ u ut uh v vt vh z
      hUV_ab hST_ne hS_bDa_ne hz_ab'
    dsimp only at h; rwa [bsqSideZH_eq_bsqSideZT] at h
  have hz123_L : gaugeZ Gthb = z123_L := by
    have h1 := gaugeZ_gaugeStep wth 0 wthb xthb p q γ Gth Gthb hg3 hGth02 hGthb_th (by
      rw [huv_th.1, huv_th.2, hzth_eq, hdetGth, huv_L_g.1, huv_L_g.2]
      rw [bsqSideDen_def] at hS_abgL
      exact hS_abgL)
    rw [huv_th.1, huv_th.2, hzth_eq, hdetGth, huv_L_g.1, huv_L_g.2] at h1
    have h2 := bsqQ3SideZH_shiftN_eq_bsqQ3StepZ p q β γ Δ_a ut uth utb vt vth vtb zt
      (by dsimp only at huv_L; exact huv_L)
      (by
        rw [bsqSideDen_def] at hS_bDa
        simpa only [bsqGu_eq_bsqFu, bsqGv_eq_bsqFv, bsqTau3_eq_bsqSig3, bsqT3_eq_bsqS3] using
          hS_bDa)
      (by
        dsimp only; rw [hzth_side, bsqTau3_eq_bsqSig3, bsqT3_eq_bsqS3]
        rw [bsqSideDen_def] at hS_abgL
        simpa only [bsqGu_eq_bsqFu, bsqGv_eq_bsqFv, bsqTau3_eq_bsqSig3, bsqT3_eq_bsqS3] using
          hS_abgL)
      (by
        rw [bsqZDen_def] at hz_L
        simpa only [bsqGu_eq_bsqFu, bsqGv_eq_bsqFv, bsqTau3_eq_bsqSig3, bsqT3_eq_bsqS3] using hz_L)
    dsimp only at h2
    rw [bsqSideZH_eq_bsqSideZT, hzth_side, ← bsqTau3_eq_bsqSig3, ← bsqT3_eq_bsqS3] at h2
    exact h1.trans h2
  have hz123_N : gaugeZ Gthb = z123_N := by
    have h1 := gaugeZ_gaugeStep whb yhb wthb xthb p q α Ghb Gthb hs3 hGhb02 hGthb_hb (by
      rw [huv_hb.1, huv_hb.2, hzhb_eq, hdetGhb, huv_N_g.1, huv_N_g.2]
      rw [bsqSideDen_def] at hS_bgaN; exact hS_bgaN)
    rw [huv_hb.1, huv_hb.2, hzhb_eq, hdetGhb, huv_N_g.1, huv_N_g.2] at h1
    have hzhb_side : bsqQ3SideZH p q β Δ_g ub uhb vb vhb zb = zhb := by
      have h := bsqQ3SideZT_shiftM_eq_bsqQ3StepZ p q β γ Δ u uh ub v vh vb z hUV_bg hSB_ne
        (by dsimp only; rw [bsqSideZH_eq_bsqSideZT]; exact hS_bDg_ne) hz_bg'
      dsimp only at h; rw [bsqSideZH_eq_bsqSideZT] at h; rw [bsqSideZH_eq_bsqSideZT]
      rwa [bsqTau3_eq_bsqSig3, bsqT3_eq_bsqS3] at h
    have h2 := bsqQ3SideZT_shiftM_eq_bsqQ3StepZ p q α β Δ_g ub utb uhb vb vtb vhb zb
      (by dsimp only at huv_N; exact huv_N)
      (by
        rw [bsqSideDen_def] at hS_bDg
        simpa only [bsqGu_eq_bsqFu, bsqGv_eq_bsqFv, bsqTau3_eq_bsqSig3, bsqT3_eq_bsqS3] using
          hS_bDg)
      (by
        dsimp only; rw [hzhb_side]
        rw [show (bsqTau3 q β / bsqT3 p β) * Δ_g = (bsqSig3 q γ / bsqS3 p γ) * Δ_b by
          dsimp only [Δ_g, Δ_b]; rw [bsqTau3_eq_bsqSig3, bsqT3_eq_bsqS3]; ring]
        rw [bsqSideDen_def] at hS_bgaN; exact hS_bgaN)
      (by rw [bsqZDen_def] at hz_N; exact hz_N)
    dsimp only at h2
    rw [hzhb_side, show (bsqTau3 q β / bsqT3 p β) * Δ_g = (bsqSig3 q γ / bsqS3 p γ) * Δ_b by
      dsimp only [Δ_g, Δ_b]; rw [bsqTau3_eq_bsqSig3, bsqT3_eq_bsqS3]; ring] at h2
    exact h1.trans h2
  have hz123_M : gaugeZ Gthb = z123_M := by
    have h1 := gaugeZ_gaugeStep wth 0 wthb xthb p q γ Gth Gthb hg3 hGth02 hGthb_th (by
      rw [huv_th.1, huv_th.2, hzth_eq, hdetGth, huv_L_g.1, huv_L_g.2]
      rw [bsqSideDen_def] at hS_abgL; exact hS_abgL)
    rw [huv_th.1, huv_th.2, hzth_eq, hdetGth, huv_L_g.1, huv_L_g.2, huLM, hvLM] at h1
    have hzth_M : bsqQ3SideZT p q α Δ_b uh uth vh vth zh = zth :=
      bsqQ3SideZT_shiftM_eq_bsqQ3StepZ p q α β Δ u ut uh v vt vh z hUV_ab hSH_ne hS_aDb_ne hz_ab'
    have h2 := bsqQ3SideZH_shiftN_eq_bsqQ3StepZ p q α γ Δ_b uh uth uhb vh vth vhb zh
      (by dsimp only at huv_M; exact huv_M)
      (by rw [bsqSideDen_def] at hS_aDb; exact hS_aDb)
      (by
        dsimp only; rw [hzth_M,
          show bsqQ3StepU p q α γ Δ_b uh uth uhb vh vth vhb zh = u123_L from huLM.symm,
          show bsqQ3StepV p q α γ Δ_b uh uth uhb vh vth vhb zh = v123_L from hvLM.symm]
        rw [bsqSideDen_def] at hS_abgL
        simpa only [bsqGu_eq_bsqFu, bsqGv_eq_bsqFv, bsqTau3_eq_bsqSig3, bsqT3_eq_bsqS3,
          show (bsqSig3 q α / bsqS3 p α) * Δ_b = (bsqTau3 q β / bsqT3 p β) * Δ_a by
            dsimp only [Δ_a, Δ_b]; ring] using hS_abgL)
      (by rw [bsqZDen_def] at hz_M; exact hz_M)
    dsimp only at h2
    rw [bsqSideZH_eq_bsqSideZT, hzth_M, show (bsqSig3 q α / bsqS3 p α) * Δ_b =
      (bsqTau3 q β / bsqT3 p β) * Δ_a by dsimp only [Δ_a, Δ_b]; ring] at h2
    exact h1.trans h2
  exact ⟨huLM, huMN, hvLM, hvMN, hz123_L.symm.trans hz123_M, hz123_M.symm.trans hz123_N⟩

end GaugeCubeFrac

end Papers.arxiv_2601_05565
