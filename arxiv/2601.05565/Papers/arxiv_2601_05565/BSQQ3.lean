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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lattice BSQ-Q3 System: Gauge Derivation, Eigenfunctions, Autonomous Form, and Consistency

Formalizes the lattice BSQ-Q3 system `\eqref{eq:fuvz}` from Sections 1 and 4.1 of
Sun–Zhang–Nijhoff (`arXiv:2601.05565v1`): parameters `\eqref{sstt}`, differences `\eqref{eq:fguv}`,
gauge invariants `\eqref{eq:bsquvz}`, and Lax gauge derivation of `(4.8)–(4.9)`, `(4.10)`,
`(1.7a-d)`, and `GL_3` determinant scaling `(4.12)`. Eigenfunctions `(4.14a,b,c)`, autonomous
form `(4.19a-d)`, internal consistency `(4.20)–(4.21)`, and literal Section 1/4.1 errata
counterexamples live in `Papers/arxiv_2601_05565/BSQQ3Properties.lean`.
-/

public section

namespace Papers.arxiv_2601_05565

/-! ### 1. Parameters, lattice differences, and gauge invariants -/

section Parameters
variable {R K : Type*} [CommRing R] [Field K]

/-- Dispersion parameter `s^3 = p^3 - α^3` from `\eqref{sstt}`. -/
def bsqS3 (p α : R) : R := p ^ 3 - α ^ 3
/-- Dispersion parameter `σ^3 = q^3 - α^3` from `\eqref{sstt}`. -/
def bsqSig3 (q α : R) : R := q ^ 3 - α ^ 3
/-- Dispersion parameter `t^3 = p^3 - β^3` from `\eqref{sstt}`. -/
def bsqT3 (p β : R) : R := p ^ 3 - β ^ 3
/-- Dispersion parameter `τ^3 = q^3 - β^3` from `\eqref{sstt}`. -/
def bsqTau3 (q β : R) : R := q ^ 3 - β ^ 3
/-- Spectral difference `r = p^3 - q^3`. -/
def bsqR (p q : R) : R := p ^ 3 - q ^ 3
/-- Lattice parameter difference `ρ = α^3 - β^3`. -/
def bsqRho (α β : R) : R := α ^ 3 - β ^ 3
/-- Non-autonomous factor `Δ(n, m) = (σ^{3n} τ^{3m} / (s^{3n} t^{3m})) * δ`. -/
def bsqDelta (p q α β δ : K) (n m : ℤ) : K :=
  (bsqSig3 q α ^ n * bsqTau3 q β ^ m / (bsqS3 p α ^ n * bsqT3 p β ^ m)) * δ

theorem bsqS3_def (p α : R) : bsqS3 p α = p ^ 3 - α ^ 3 := by rfl
theorem bsqSig3_def (q α : R) : bsqSig3 q α = q ^ 3 - α ^ 3 := by rfl
theorem bsqT3_def (p β : R) : bsqT3 p β = p ^ 3 - β ^ 3 := by rfl
theorem bsqTau3_def (q β : R) : bsqTau3 q β = q ^ 3 - β ^ 3 := by rfl
theorem bsqR_def (p q : R) : bsqR p q = p ^ 3 - q ^ 3 := by rfl
theorem bsqRho_def (α β : R) : bsqRho α β = α ^ 3 - β ^ 3 := by rfl
theorem bsqT3_eq_bsqS3 (p β : R) : bsqT3 p β = bsqS3 p β := by rw [bsqT3_def, bsqS3_def]
theorem bsqTau3_eq_bsqSig3 (q β : R) : bsqTau3 q β = bsqSig3 q β := by
  rw [bsqTau3_def, bsqSig3_def]
theorem bsqDelta_def (p q α β δ : K) (n m : ℤ) : bsqDelta p q α β δ n m =
    (bsqSig3 q α ^ n * bsqTau3 q β ^ m / (bsqS3 p α ^ n * bsqT3 p β ^ m)) * δ := by rfl
@[simp] theorem bsqDelta_zero_zero (p q α β δ : K) : bsqDelta p q α β δ 0 0 = δ := by
  simp [bsqDelta_def]
theorem bsqDelta_shiftN (p q α β δ : K) (hs : bsqS3 p α ≠ 0) (hsig : bsqSig3 q α ≠ 0)
    (n m : ℤ) : bsqDelta p q α β δ (n + 1) m =
      (bsqSig3 q α / bsqS3 p α) * bsqDelta p q α β δ n m := by
  rw [bsqDelta_def, bsqDelta_def, zpow_add_one₀ hsig, zpow_add_one₀ hs]; field_simp
theorem bsqDelta_shiftM (p q α β δ : K) (ht : bsqT3 p β ≠ 0) (htau : bsqTau3 q β ≠ 0)
    (n m : ℤ) : bsqDelta p q α β δ n (m + 1) =
      (bsqTau3 q β / bsqT3 p β) * bsqDelta p q α β δ n m := by
  rw [bsqDelta_def, bsqDelta_def, zpow_add_one₀ htau, zpow_add_one₀ ht]; field_simp

/-- Auxiliary difference `f_u = σ^3 u - s^3 \wt{u}` from `\eqref{eq:fguv}`. -/
def bsqFu (sig3 s3 u ut : R) : R := sig3 * u - s3 * ut
/-- Auxiliary difference `f_v = σ^3 v - s^3 \wt{v}` from `\eqref{eq:fguv}`. -/
def bsqFv (sig3 s3 v vt : R) : R := sig3 * v - s3 * vt
/-- Auxiliary difference `g_u = τ^3 u - t^3 \wh{u}` from `\eqref{eq:fguv}`. -/
def bsqGu (tau3 t3 u uh : R) : R := tau3 * u - t3 * uh
/-- Auxiliary difference `g_v = τ^3 v - t^3 \wh{v}` from `\eqref{eq:fguv}`. -/
def bsqGv (tau3 t3 v vh : R) : R := tau3 * v - t3 * vh

theorem bsqFu_def (sig3 s3 u ut : R) : bsqFu sig3 s3 u ut = sig3 * u - s3 * ut := by rfl
theorem bsqFv_def (sig3 s3 v vt : R) : bsqFv sig3 s3 v vt = sig3 * v - s3 * vt := by rfl
theorem bsqGu_def (tau3 t3 u uh : R) : bsqGu tau3 t3 u uh = tau3 * u - t3 * uh := by rfl
theorem bsqGv_def (tau3 t3 v vh : R) : bsqGv tau3 t3 v vh = tau3 * v - t3 * vh := by rfl
theorem bsqGu_eq_bsqFu (a b c d : R) : bsqGu a b c d = bsqFu a b c d := by
  rw [bsqGu_def, bsqFu_def]
theorem bsqGv_eq_bsqFv (a b c d : R) : bsqGv a b c d = bsqFv a b c d := by
  rw [bsqGv_def, bsqFv_def]
end Parameters

section GaugeVars
variable {R K : Type*} [CommRing R] [Field K]

/-- First gauge invariant `u = tr(G)` from `\eqref{eq:bsquvz}`. -/
def gaugeU (G : Matrix (Fin 3) (Fin 3) R) : R := G.trace
/-- Second gauge invariant `v = tr(adjugate G)` from `\eqref{eq:bsquvz}`. -/
def gaugeV (G : Matrix (Fin 3) (Fin 3) R) : R := G.adjugate.trace
/-- Third gauge invariant `z = G^{31} / g_{13}` from `\eqref{eq:bsquvz}`. -/
def gaugeZ (G : Matrix (Fin 3) (Fin 3) K) : K := minor3 G 2 0 / G 0 2

theorem gaugeU_def (G : Matrix (Fin 3) (Fin 3) R) : gaugeU G = G.trace := by rfl
theorem gaugeV_def (G : Matrix (Fin 3) (Fin 3) R) : gaugeV G = G.adjugate.trace := by rfl
theorem gaugeZ_def (G : Matrix (Fin 3) (Fin 3) K) : gaugeZ G = minor3 G 2 0 / G 0 2 := by rfl
theorem gaugeU_apply (G : Matrix (Fin 3) (Fin 3) R) : gaugeU G = G 0 0 + G 1 1 + G 2 2 := by
  rw [gaugeU_def, Matrix.trace, Fin.sum_univ_three]; simp [Matrix.diag, add_assoc]
theorem gaugeV_eq_sum_minor3 (G : Matrix (Fin 3) (Fin 3) R) :
    gaugeV G = minor3 G 0 0 + minor3 G 1 1 + minor3 G 2 2 := by
  rw [gaugeV_def, trace_adjugate_fin_three]
theorem gaugeV_apply (G : Matrix (Fin 3) (Fin 3) R) :
    gaugeV G = G 0 0 * G 1 1 + G 0 0 * G 2 2 + G 1 1 * G 2 2 -
      G 0 1 * G 1 0 - G 0 2 * G 2 0 - G 1 2 * G 2 1 := by
  rw [gaugeV_eq_sum_minor3, minor3_zero_zero, minor3_one_one, minor3_two_two]; ring
theorem two_mul_gaugeV (G : Matrix (Fin 3) (Fin 3) R) :
    2 * gaugeV G = G.trace ^ 2 - (G * G).trace := by
  rw [gaugeV_def, two_mul_trace_adjugate_fin_three]
theorem gaugeV_eq_div_two [NeZero (2 : K)] (G : Matrix (Fin 3) (Fin 3) K) :
    gaugeV G = (G.trace ^ 2 - (G * G).trace) / 2 := by
  rw [gaugeV_def, trace_adjugate_eq_div_two]
theorem gaugeV_eq_det_mul_trace_inv (G : Matrix (Fin 3) (Fin 3) K) (hdet : G.det ≠ 0) :
    gaugeV G = G.det * G⁻¹.trace := by
  rw [gaugeV_def, trace_adjugate_eq_det_mul_trace_inv G hdet]
theorem gaugeZ_eq (G : Matrix (Fin 3) (Fin 3) K) :
    gaugeZ G = (G 0 1 * G 1 2 - G 0 2 * G 1 1) / G 0 2 := by
  rw [gaugeZ_def, minor3_two_zero]
end GaugeVars

/-! ### 2. BSQ-Q3 system maps (`\eqref{eq:fuvz}`, `\eqref{eq:thzz}`) and literal variants -/

section SystemMaps
variable {K : Type*} [Field K]

/-- Repaired `\wh{\wt{u}}` RHS `\eqref{eq:thuu}` parameterized by `(s3, sig3, t3, tau3, r, ρ)`. -/
def bsqQ3StepUVal (s3 sig3 t3 tau3 r rho Δ u ut uh v vt vh z : K) : K :=
  let fu := bsqFu sig3 s3 u ut; let fv := bsqFv sig3 s3 v vt
  let gu := bsqGu tau3 t3 u uh; let gv := bsqGv tau3 t3 v vh
  (s3 * t3 * (ut * gu - uh * fu - r * (vh - vt)) * z +
    s3 * t3 * (ut * gv - uh * fv) - rho * r ^ 2 * Δ) / (s3 * t3 * ((gu - fu) * z + gv - fv))

/-- Repaired `\wh{\wt{u}}` RHS `\eqref{eq:thuu}` in terms of `(p, q, α, β)`. -/
def bsqQ3StepU (p q α β Δ u ut uh v vt vh z : K) : K :=
  bsqQ3StepUVal (bsqS3 p α) (bsqSig3 q α) (bsqT3 p β) (bsqTau3 q β)
    (bsqR p q) (bsqRho α β) Δ u ut uh v vt vh z

/-- Literal (erroneous) `\wh{\wt{u}}` RHS (`main.tex:318-321`). -/
def bsqQ3StepULit (p q α β Δ u ut uh v vt vh z : K) : K :=
  let s3 := bsqS3 p α; let t3 := bsqT3 p β
  let fu := bsqFu (bsqSig3 q α) s3 u ut; let fv := bsqFv (bsqSig3 q α) s3 v vt
  let gu := bsqGu (bsqTau3 q β) t3 u uh; let gv := bsqGv (bsqTau3 q β) t3 v vh
  (s3 * t3 * (ut * gu - uh * fu + bsqR p q * (vh - vt)) * z + s3 * t3 * (ut * gv - uh * fv) +
    bsqRho α β * bsqR p q ^ 2 * Δ) / (s3 * t3 * ((gu - fu) * z + gv - fv))

/-- Repaired `\wh{\wt{v}}` RHS `\eqref{eq:thv}` parameterized by `(s3, sig3, t3, tau3, r, ρ)`. -/
def bsqQ3StepVVal (s3 sig3 t3 tau3 r rho Δ u ut uh v vt vh z : K) : K :=
  let fu := bsqFu sig3 s3 u ut; let fv := bsqFv sig3 s3 v vt
  let gu := bsqGu tau3 t3 u uh; let gv := bsqGv tau3 t3 v vh
  ((s3 * t3 * (sig3 * vh * (ut - u) - tau3 * vt * (uh - u)) - rho * r ^ 2 * Δ) * z +
    s3 * t3 * (vt * gv - vh * fv) + r * (tau3 * fu - sig3 * gu) * Δ) /
    (s3 * t3 * ((gu - fu) * z + gv - fv))

/-- Repaired `\wh{\wt{v}}` RHS `\eqref{eq:thv}` in terms of `(p, q, α, β)`. -/
def bsqQ3StepV (p q α β Δ u ut uh v vt vh z : K) : K :=
  bsqQ3StepVVal (bsqS3 p α) (bsqSig3 q α) (bsqT3 p β) (bsqTau3 q β)
    (bsqR p q) (bsqRho α β) Δ u ut uh v vt vh z

/-- Literal (erroneous) `\wh{\wt{v}}` RHS (`main.tex:322-328`). -/
def bsqQ3StepVLit (p q α β Δ u ut uh v vt vh z : K) : K :=
  let s3 := bsqS3 p α; let sig3 := bsqSig3 q α; let t3 := bsqT3 p β; let tau3 := bsqTau3 q β
  let fu := bsqFu sig3 s3 u ut; let fv := bsqFv sig3 s3 v vt
  let gu := bsqGu tau3 t3 u uh; let gv := bsqGv tau3 t3 v vh
  ((s3 * t3 * (sig3 * vh * (ut - u) - tau3 * vt * (uh - u)) +
      bsqRho α β * bsqR p q ^ 2 * Δ) * z + s3 * t3 * (vt * gv - vh * fv) +
    bsqR p q * (tau3 * fu - sig3 * gu) * Δ) / (s3 * t3 * ((gu - fu) * z + gv - fv))

/-- Shared Möbius side-equation RHS appearing in `\eqref{eq:tz}` and `\eqref{eq:hz}`. -/
def bsqSideZMap (r Δ u v fu fv z : K) : K :=
  ((fu * fv + r * u * fv + r ^ 2 * Δ) * z + fv ^ 2 + r * (v * fv - fu * Δ)) /
    ((-fu ^ 2 - r * (u * fu + fv) - r ^ 2 * v) * z - fu * fv - r * u * fv - r ^ 2 * Δ)

/-- Side equation `\wt{z}` RHS `\eqref{eq:tz}` parameterized by `(s3, sig3, r)`. -/
def bsqQ3SideZTVal (s3 sig3 r Δ u ut v vt z : K) : K :=
  bsqSideZMap r Δ u v (bsqFu sig3 s3 u ut) (bsqFv sig3 s3 v vt) z
/-- Side equation `\wt{z}` RHS `\eqref{eq:tz}`. -/
def bsqQ3SideZT (p q α Δ u ut v vt z : K) : K :=
  bsqQ3SideZTVal (bsqS3 p α) (bsqSig3 q α) (bsqR p q) Δ u ut v vt z
/-- Side equation `\wh{z}` RHS `\eqref{eq:hz}` parameterized by `(t3, tau3, r)`. -/
def bsqQ3SideZHVal (t3 tau3 r Δ u uh v vh z : K) : K :=
  bsqSideZMap r Δ u v (bsqGu tau3 t3 u uh) (bsqGv tau3 t3 v vh) z
/-- Side equation `\wh{z}` RHS `\eqref{eq:hz}`. -/
def bsqQ3SideZH (p q β Δ u uh v vh z : K) : K :=
  bsqQ3SideZHVal (bsqT3 p β) (bsqTau3 q β) (bsqR p q) Δ u uh v vh z

/-- Repaired evolutionary `\wh{\wt{z}}` RHS `\eqref{eq:thzz}` (`(4.20)–(4.21)`). -/
def bsqQ3StepZVal (s3 sig3 t3 tau3 r rho Δ u ut uh v vt vh : K) : K :=
  let fu := bsqFu sig3 s3 u ut; let fv := bsqFv sig3 s3 v vt
  let gu := bsqGu tau3 t3 u uh; let gv := bsqGv tau3 t3 v vh
  ((tau3 * fv - sig3 * gv) * (fv * gu - gv * fu + r * ((fv - gv) * u - (fu - gu) * v)) -
    (r * (sig3 * gu - tau3 * fu) * (fu - gu) + r ^ 2 * rho * (gv - fv)) * Δ) /
    (s3 * gu * (fv * gu - fu * gv) + t3 * fu * (fu * gv - fv * gu) -
      r ^ 2 * rho * (gu - fu) * Δ + r * rho * u * (fu * gv - fv * gu) -
      r * s3 * t3 * (vh - vt) * (fv - gv))

/-- Repaired evolutionary `\wh{\wt{z}}` RHS `\eqref{eq:thzz}` in terms of `(p, q, α, β)`. -/
def bsqQ3StepZ (p q α β Δ u ut uh v vt vh : K) : K :=
  bsqQ3StepZVal (bsqS3 p α) (bsqSig3 q α) (bsqT3 p β) (bsqTau3 q β)
    (bsqR p q) (bsqRho α β) Δ u ut uh v vt vh

/-- Literal (erroneous) `\wh{\wt{z}}` RHS (`main.tex:1780-1788`, dropping stray `(`). -/
def bsqQ3StepZLit (s3 sig3 t3 tau3 sig tau r rho δ Δ u ut uh v vt vh : K) : K :=
  let fu := bsqFu sig3 s3 u ut; let fv := bsqFv sig3 s3 v vt
  let gu := bsqGu tau3 t3 u uh; let gv := bsqGv tau3 t3 v vh
  let E1 := r * (sig * gu - tau * fu) * (fu - gu) + r ^ 2 * rho * (gv - fv) * δ * Δ
  let E2 := r * rho * u * (fu * gv - fv * gu) + r * s3 * t3 * (vh - vt) * (fv - gv)
  ((tau3 * fv - sig3 * gv) * (fv * gu - gv * fu + r * ((fv - gv) * u - (fu - gu) * v)) + E1) /
    (s3 * gu * (fv * gu - fu * gv) + t3 * fu * (fu * gv - fv * gu) +
      r ^ 2 * rho * (gu - fu) * δ * Δ + E2)

/-- The repaired 2D non-autonomous lattice BSQ-Q3 system `\eqref{eq:fuvz}`. -/
def BSQQ3System (p q α β δ : K) (u v z : ℤ × ℤ → K) : Prop :=
  ∀ n m : ℤ, let Δ := bsqDelta p q α β δ n m
    shift2N (shift2M u) (n, m) = bsqQ3StepU p q α β Δ (u (n, m)) (shift2N u (n, m))
      (shift2M u (n, m)) (v (n, m)) (shift2N v (n, m)) (shift2M v (n, m)) (z (n, m)) ∧
    shift2N (shift2M v) (n, m) = bsqQ3StepV p q α β Δ (u (n, m)) (shift2N u (n, m))
      (shift2M u (n, m)) (v (n, m)) (shift2N v (n, m)) (shift2M v (n, m)) (z (n, m)) ∧
    shift2N z (n, m) = bsqQ3SideZT p q α Δ (u (n, m)) (shift2N u (n, m)) (v (n, m))
      (shift2N v (n, m)) (z (n, m)) ∧
    shift2M z (n, m) = bsqQ3SideZH p q β Δ (u (n, m)) (shift2M u (n, m)) (v (n, m))
      (shift2M v (n, m)) (z (n, m))

theorem bsqQ3StepUVal_def (s3 sig3 t3 tau3 r rho Δ u ut uh v vt vh z : K) :
    bsqQ3StepUVal s3 sig3 t3 tau3 r rho Δ u ut uh v vt vh z =
      let fu := bsqFu sig3 s3 u ut; let fv := bsqFv sig3 s3 v vt
      let gu := bsqGu tau3 t3 u uh; let gv := bsqGv tau3 t3 v vh
      (s3 * t3 * (ut * gu - uh * fu - r * (vh - vt)) * z + s3 * t3 * (ut * gv - uh * fv) -
        rho * r ^ 2 * Δ) / (s3 * t3 * ((gu - fu) * z + gv - fv)) := by rfl
theorem bsqQ3StepU_def (p q α β Δ u ut uh v vt vh z : K) :
    bsqQ3StepU p q α β Δ u ut uh v vt vh z = bsqQ3StepUVal (bsqS3 p α) (bsqSig3 q α)
      (bsqT3 p β) (bsqTau3 q β) (bsqR p q) (bsqRho α β) Δ u ut uh v vt vh z := by rfl
theorem bsqQ3StepULit_def (p q α β Δ u ut uh v vt vh z : K) :
    bsqQ3StepULit p q α β Δ u ut uh v vt vh z =
      let s3 := bsqS3 p α; let t3 := bsqT3 p β
      let fu := bsqFu (bsqSig3 q α) s3 u ut; let fv := bsqFv (bsqSig3 q α) s3 v vt
      let gu := bsqGu (bsqTau3 q β) t3 u uh; let gv := bsqGv (bsqTau3 q β) t3 v vh
      (s3 * t3 * (ut * gu - uh * fu + bsqR p q * (vh - vt)) * z + s3 * t3 * (ut * gv - uh * fv) +
        bsqRho α β * bsqR p q ^ 2 * Δ) / (s3 * t3 * ((gu - fu) * z + gv - fv)) := by rfl
theorem bsqQ3StepVVal_def (s3 sig3 t3 tau3 r rho Δ u ut uh v vt vh z : K) :
    bsqQ3StepVVal s3 sig3 t3 tau3 r rho Δ u ut uh v vt vh z =
      let fu := bsqFu sig3 s3 u ut; let fv := bsqFv sig3 s3 v vt
      let gu := bsqGu tau3 t3 u uh; let gv := bsqGv tau3 t3 v vh
      ((s3 * t3 * (sig3 * vh * (ut - u) - tau3 * vt * (uh - u)) - rho * r ^ 2 * Δ) * z +
        s3 * t3 * (vt * gv - vh * fv) + r * (tau3 * fu - sig3 * gu) * Δ) /
        (s3 * t3 * ((gu - fu) * z + gv - fv)) := by rfl
theorem bsqQ3StepV_def (p q α β Δ u ut uh v vt vh z : K) :
    bsqQ3StepV p q α β Δ u ut uh v vt vh z = bsqQ3StepVVal (bsqS3 p α) (bsqSig3 q α)
      (bsqT3 p β) (bsqTau3 q β) (bsqR p q) (bsqRho α β) Δ u ut uh v vt vh z := by rfl
theorem bsqQ3StepVLit_def (p q α β Δ u ut uh v vt vh z : K) :
    bsqQ3StepVLit p q α β Δ u ut uh v vt vh z =
      let s3 := bsqS3 p α; let sig3 := bsqSig3 q α; let t3 := bsqT3 p β; let tau3 := bsqTau3 q β
      let fu := bsqFu sig3 s3 u ut; let fv := bsqFv sig3 s3 v vt
      let gu := bsqGu tau3 t3 u uh; let gv := bsqGv tau3 t3 v vh
      ((s3 * t3 * (sig3 * vh * (ut - u) - tau3 * vt * (uh - u)) +
          bsqRho α β * bsqR p q ^ 2 * Δ) * z + s3 * t3 * (vt * gv - vh * fv) +
        bsqR p q * (tau3 * fu - sig3 * gu) * Δ) / (s3 * t3 * ((gu - fu) * z + gv - fv)) := by rfl
theorem bsqSideZMap_def (r Δ u v fu fv z : K) : bsqSideZMap r Δ u v fu fv z =
    ((fu * fv + r * u * fv + r ^ 2 * Δ) * z + fv ^ 2 + r * (v * fv - fu * Δ)) /
      ((-fu ^ 2 - r * (u * fu + fv) - r ^ 2 * v) * z - fu * fv - r * u * fv -
        r ^ 2 * Δ) := by rfl
theorem bsqQ3SideZTVal_def (s3 sig3 r Δ u ut v vt z : K) :
    bsqQ3SideZTVal s3 sig3 r Δ u ut v vt z =
      bsqSideZMap r Δ u v (bsqFu sig3 s3 u ut) (bsqFv sig3 s3 v vt) z := by rfl
theorem bsqQ3SideZT_def (p q α Δ u ut v vt z : K) : bsqQ3SideZT p q α Δ u ut v vt z =
    bsqQ3SideZTVal (bsqS3 p α) (bsqSig3 q α) (bsqR p q) Δ u ut v vt z := by rfl
theorem bsqQ3SideZHVal_def (t3 tau3 r Δ u uh v vh z : K) :
    bsqQ3SideZHVal t3 tau3 r Δ u uh v vh z =
      bsqSideZMap r Δ u v (bsqGu tau3 t3 u uh) (bsqGv tau3 t3 v vh) z := by rfl
theorem bsqQ3SideZH_def (p q β Δ u uh v vh z : K) : bsqQ3SideZH p q β Δ u uh v vh z =
    bsqQ3SideZHVal (bsqT3 p β) (bsqTau3 q β) (bsqR p q) Δ u uh v vh z := by rfl
theorem bsqQ3StepZVal_def (s3 sig3 t3 tau3 r rho Δ u ut uh v vt vh : K) :
    bsqQ3StepZVal s3 sig3 t3 tau3 r rho Δ u ut uh v vt vh =
      let fu := bsqFu sig3 s3 u ut; let fv := bsqFv sig3 s3 v vt
      let gu := bsqGu tau3 t3 u uh; let gv := bsqGv tau3 t3 v vh
      ((tau3 * fv - sig3 * gv) * (fv * gu - gv * fu + r * ((fv - gv) * u - (fu - gu) * v)) -
        (r * (sig3 * gu - tau3 * fu) * (fu - gu) + r ^ 2 * rho * (gv - fv)) * Δ) /
        (s3 * gu * (fv * gu - fu * gv) + t3 * fu * (fu * gv - fv * gu) -
          r ^ 2 * rho * (gu - fu) * Δ + r * rho * u * (fu * gv - fv * gu) -
          r * s3 * t3 * (vh - vt) * (fv - gv)) := by rfl
theorem bsqQ3StepZ_def (p q α β Δ u ut uh v vt vh : K) :
    bsqQ3StepZ p q α β Δ u ut uh v vt vh = bsqQ3StepZVal (bsqS3 p α) (bsqSig3 q α)
      (bsqT3 p β) (bsqTau3 q β) (bsqR p q) (bsqRho α β) Δ u ut uh v vt vh := by rfl
theorem bsqQ3StepZLit_def (s3 sig3 t3 tau3 sig tau r rho δ Δ u ut uh v vt vh : K) :
    bsqQ3StepZLit s3 sig3 t3 tau3 sig tau r rho δ Δ u ut uh v vt vh =
      let fu := bsqFu sig3 s3 u ut; let fv := bsqFv sig3 s3 v vt
      let gu := bsqGu tau3 t3 u uh; let gv := bsqGv tau3 t3 v vh
      let E1 := r * (sig * gu - tau * fu) * (fu - gu) + r ^ 2 * rho * (gv - fv) * δ * Δ
      let E2 := r * rho * u * (fu * gv - fv * gu) + r * s3 * t3 * (vh - vt) * (fv - gv)
      ((tau3 * fv - sig3 * gv) * (fv * gu - gv * fu + r * ((fv - gv) * u - (fu - gu) * v)) +
        E1) / (s3 * gu * (fv * gu - fu * gv) + t3 * fu * (fu * gv - fv * gu) +
          r ^ 2 * rho * (gu - fu) * δ * Δ + E2) := by rfl
theorem bsqQ3System_iff (p q α β δ : K) (u v z : ℤ × ℤ → K) :
    BSQQ3System p q α β δ u v z ↔
      ∀ n m : ℤ, let Δ := bsqDelta p q α β δ n m
        shift2N (shift2M u) (n, m) = bsqQ3StepU p q α β Δ (u (n, m)) (shift2N u (n, m))
          (shift2M u (n, m)) (v (n, m)) (shift2N v (n, m)) (shift2M v (n, m)) (z (n, m)) ∧
        shift2N (shift2M v) (n, m) = bsqQ3StepV p q α β Δ (u (n, m)) (shift2N u (n, m))
          (shift2M u (n, m)) (v (n, m)) (shift2N v (n, m)) (shift2M v (n, m)) (z (n, m)) ∧
        shift2N z (n, m) = bsqQ3SideZT p q α Δ (u (n, m)) (shift2N u (n, m)) (v (n, m))
          (shift2N v (n, m)) (z (n, m)) ∧
        shift2M z (n, m) = bsqQ3SideZH p q β Δ (u (n, m)) (shift2M u (n, m)) (v (n, m))
          (shift2M v (n, m)) (z (n, m)) := by rfl
end SystemMaps

/-! ### 3. Discrete Lax gauge derivation (Steps 1–5, `\eqref{eq:BSQUV1}`–`\eqref{eq:g3a}`) -/

section LaxGauge
variable {R K : Type*} [CommRing R] [Field K]

/-- `3 × 3` lpBSQ Lax matrix (`main.tex:628`). -/
def bsqGaugeLaxMat (w y w' x' p α : R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![![-w', 1, 0], ![-x', 0, 1], ![p ^ 3 - α ^ 3 + y * w' - w * x', -y, w]]
theorem bsqGaugeLaxMat_def (w y w' x' p α : R) : bsqGaugeLaxMat w y w' x' p α =
    Matrix.of ![![-w', 1, 0], ![-x', 0, 1], ![p ^ 3 - α ^ 3 + y * w' - w * x', -y, w]] := by rfl
theorem det_bsqGaugeLaxMat (w y w' x' p α : R) :
    (bsqGaugeLaxMat w y w' x' p α).det = bsqS3 p α := by
  rw [bsqGaugeLaxMat_def, Matrix.det_fin_three, bsqS3_def]
  simp; ring
private lemma adjugate_bsqGaugeLaxMat (w y w' x' p α : R) :
    (bsqGaugeLaxMat w y w' x' p α).adjugate = Matrix.of
      ![![y, -w, 1], ![bsqS3 p α + w' * y, -w * w', w'], ![x' * y, bsqS3 p α - w * x', x']] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_three, bsqGaugeLaxMat_def, bsqS3_def] <;> ring
theorem bsqGaugeLaxMat_inv (w y w' x' p α : K) :
    (bsqGaugeLaxMat w y w' x' p α)⁻¹ = (bsqS3 p α)⁻¹ • (bsqGaugeLaxMat w y w' x' p α).adjugate := by
  rw [Matrix.inv_def, det_bsqGaugeLaxMat, Ring.inverse_eq_inv']
private lemma adjugate_inv_fin_three (A : Matrix (Fin 3) (Fin 3) K) (hdet : A.det ≠ 0) :
    A⁻¹.adjugate = A.det⁻¹ • A := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.adjugate_smul, Fintype.card_fin,
    Matrix.adjugate_adjugate' A, Fintype.card_fin, smul_smul]; simp [sq, hdet]

/-- Compatibility `\wt{V}_p U_p = \wh{U}_p V_p` under 3-component lpBSQ `\eqref{eq:3csyst}`. -/
theorem bsqGaugeLaxCompat (w y wt xt wh xh yt yh p α β : K) (hw : wh - wt ≠ 0)
    (hy : yh - yt = w * (wh - wt)) :
    let wth := (xh - xt) / (wh - wt); let xth := w * wth - y + (β ^ 3 - α ^ 3) / (wh - wt)
    bsqGaugeLaxMat wt yt wth xth p β * bsqGaugeLaxMat w y wt xt p α =
      bsqGaugeLaxMat wh yh wth xth p α * bsqGaugeLaxMat w y wh xh p β := by
  intro wth xth; have hy' : yt = yh - w * (wh - wt) := by rw [← hy]; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [bsqGaugeLaxMat_def, Matrix.mul_apply, Fin.sum_univ_three, wth, xth, hy'] <;>
    · field_simp; ring

/-- One-step gauge transformation `G' = U_q * G * U_p⁻¹` solving `G' * U_p = U_q * G`. -/
noncomputable def gaugeStep (U_p U_q G : Matrix (Fin 3) (Fin 3) K) :
    Matrix (Fin 3) (Fin 3) K := U_q * G * U_p⁻¹
theorem gaugeStep_def (U_p U_q G : Matrix (Fin 3) (Fin 3) K) :
    gaugeStep U_p U_q G = U_q * G * U_p⁻¹ := by rfl
theorem gaugeStep_mul (U_p U_q G : Matrix (Fin 3) (Fin 3) K) (hdet : U_p.det ≠ 0) :
    gaugeStep U_p U_q G * U_p = U_q * G := by
  rw [gaugeStep_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet.isUnit, Matrix.mul_one]
theorem eq_gaugeStep_of_mul (U_p U_q G G' : Matrix (Fin 3) (Fin 3) K) (hdet : U_p.det ≠ 0)
    (h : G' * U_p = U_q * G) : G' = gaugeStep U_p U_q G := by
  rw [gaugeStep_def, ← h, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet.isUnit, Matrix.mul_one]
theorem det_gaugeStep (w y w' x' p q α : K) (G : Matrix (Fin 3) (Fin 3) K) :
    (gaugeStep (bsqGaugeLaxMat w y w' x' p α) (bsqGaugeLaxMat w y w' x' q α) G).det =
      (bsqSig3 q α / bsqS3 p α) * G.det := by
  rw [gaugeStep_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv,
    det_bsqGaugeLaxMat, det_bsqGaugeLaxMat, Ring.inverse_eq_inv', bsqS3_def, bsqSig3_def]; ring

/-- Step 5 (`GL_3` action `\Phi_q ↦ \Phi_q M`, `\eqref{eq:g3a}`): `\det(\Phi_q M \Phi_p⁻¹) =
\Delta(n, m)` with `δ = \det M`. -/
theorem det_gl3_gauge_eq_bsqDelta (Φ_p Φ_q M : Matrix (Fin 3) (Fin 3) K) (p q α β : K)
    (n m : ℤ) (hp : Φ_p.det = bsqS3 p α ^ n * bsqT3 p β ^ m)
    (hq : Φ_q.det = bsqSig3 q α ^ n * bsqTau3 q β ^ m) :
    (Φ_q * M * Φ_p⁻¹).det = bsqDelta p q α β M.det n m := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
    hp, hq, bsqDelta_def, div_eq_mul_inv]; ring

/-- Coefficient matrix `\mathcal{G}` from `\eqref{eq:bsqfg}` (`(4.9)`). -/
def bsqMatG (G : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![G 0 1, G 0 2], ![minor3 G 1 0, -minor3 G 2 0]]
/-- Vector `\mathcal{F}` from `\eqref{eq:bsqfg}` (`(4.9)`). -/
def bsqVecF (G : Matrix (Fin 3) (Fin 3) R) : Fin 2 → R := ![G 1 1 + G 2 2, minor3 G 0 0]
theorem bsqMatG_def (G : Matrix (Fin 3) (Fin 3) R) :
    bsqMatG G = Matrix.of ![![G 0 1, G 0 2], ![minor3 G 1 0, -minor3 G 2 0]] := by rfl
theorem bsqVecF_def (G : Matrix (Fin 3) (Fin 3) R) :
    bsqVecF G = ![G 1 1 + G 2 2, minor3 G 0 0] := by rfl

private lemma adj_bsqGaugeLaxMat_mul (w y w' x' p q α : R) :
    (bsqGaugeLaxMat w y w' x' p α).adjugate * bsqGaugeLaxMat w y w' x' q α = Matrix.of
      ![![bsqSig3 q α, 0, 0], ![-bsqR p q * w', bsqS3 p α, 0],
        ![-bsqR p q * x', 0, bsqS3 p α]] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [bsqGaugeLaxMat_def, Matrix.mul_apply, Fin.sum_univ_three,
      bsqS3_def, bsqSig3_def, bsqR_def] <;> ring

private lemma gaugeStep_entries (w y w' x' p q α : K) (G : Matrix (Fin 3) (Fin 3) K)
    (hs : bsqS3 p α ≠ 0) :
    let Gt := gaugeStep (bsqGaugeLaxMat w y w' x' p α) (bsqGaugeLaxMat w y w' x' q α) G
    (bsqS3 p α * Gt 0 2 =
        -G 0 0 * w' - G 0 1 * w' ^ 2 - G 0 2 * w' * x' + G 1 0 + G 1 1 * w' + G 1 2 * x') ∧
    (bsqS3 p α * Gt 0 1 = -(w * (bsqS3 p α * Gt 0 2)) + bsqS3 p α * (G 1 2 - G 0 2 * w')) ∧
    (bsqS3 p α * (Gt 1 1 + Gt 2 2) = -(y * (bsqS3 p α * Gt 0 2)) +
        bsqSig3 q α * (G 0 0 + G 0 1 * w') - bsqR p q * G 0 2 * x' + bsqS3 p α * G 2 2) := by
  intro Gt
  have hs' : p ^ 3 - α ^ 3 ≠ 0 := by rwa [← bsqS3_def]
  have h02 : bsqS3 p α * Gt 0 2 =
      -G 0 0 * w' - G 0 1 * w' ^ 2 - G 0 2 * w' * x' + G 1 0 + G 1 1 * w' + G 1 2 * x' := by
    dsimp only [Gt]; rw [gaugeStep_def, bsqGaugeLaxMat_inv, adjugate_bsqGaugeLaxMat]
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      bsqGaugeLaxMat_def, bsqS3_def]
    field_simp [hs']; ring
  refine ⟨h02, ?_, ?_⟩ <;> rw [h02] <;> dsimp only [Gt] <;>
    rw [gaugeStep_def, bsqGaugeLaxMat_inv, adjugate_bsqGaugeLaxMat] <;>
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, bsqGaugeLaxMat_def,
      bsqS3_def, bsqSig3_def, bsqR_def] <;> · field_simp [hs']; ring

private lemma gaugeStep_minors (w y w' x' p q α : K) (G : Matrix (Fin 3) (Fin 3) K)
    (hs : bsqS3 p α ≠ 0) :
    let Gt := gaugeStep (bsqGaugeLaxMat w y w' x' p α) (bsqGaugeLaxMat w y w' x' q α) G
    (bsqS3 p α * minor3 Gt 2 0 =
        -(G 0 0 * G 1 2 * x') + G 0 0 * G 2 2 * w' - G 0 1 * G 1 2 * w' * x' +
          G 0 1 * G 2 2 * w' ^ 2 + G 0 2 * G 1 0 * x' + G 0 2 * G 1 1 * w' * x' -
          G 0 2 * G 2 0 * w' - G 0 2 * G 2 1 * w' ^ 2 - G 1 0 * G 2 2 - G 1 1 * G 2 2 * w' +
          G 1 2 * G 2 0 + G 1 2 * G 2 1 * w') ∧
    (bsqS3 p α * minor3 Gt 1 0 = w * (bsqS3 p α * minor3 Gt 2 0) + bsqSig3 q α *
        (G 0 0 * G 1 2 + G 0 1 * G 1 2 * w' - G 0 2 * G 1 0 - G 0 2 * G 1 1 * w')) ∧
    (bsqS3 p α * minor3 Gt 0 0 = y * (bsqS3 p α * minor3 Gt 2 0) + bsqSig3 q α *
        (G 0 0 * G 2 2 + G 0 1 * G 2 2 * w' - G 0 2 * G 2 0 - G 0 2 * G 2 1 * w')) := by
  intro Gt
  have hs' : p ^ 3 - α ^ 3 ≠ 0 := by rwa [← bsqS3_def]
  have h31 : bsqS3 p α * minor3 Gt 2 0 =
      -(G 0 0 * G 1 2 * x') + G 0 0 * G 2 2 * w' - G 0 1 * G 1 2 * w' * x' +
        G 0 1 * G 2 2 * w' ^ 2 + G 0 2 * G 1 0 * x' + G 0 2 * G 1 1 * w' * x' -
        G 0 2 * G 2 0 * w' - G 0 2 * G 2 1 * w' ^ 2 - G 1 0 * G 2 2 - G 1 1 * G 2 2 * w' +
        G 1 2 * G 2 0 + G 1 2 * G 2 1 * w' := by
    dsimp only [Gt]
    rw [minor3_two_zero, gaugeStep_def, bsqGaugeLaxMat_inv, adjugate_bsqGaugeLaxMat]
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three,
      bsqGaugeLaxMat_def, bsqS3_def]
    field_simp [hs']; ring
  refine ⟨h31, ?_, ?_⟩ <;> rw [h31] <;> dsimp only [Gt]
  · rw [minor3_one_zero, gaugeStep_def, bsqGaugeLaxMat_inv, adjugate_bsqGaugeLaxMat]
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, bsqGaugeLaxMat_def,
      bsqS3_def, bsqSig3_def]; field_simp [hs']; ring
  · rw [minor3_zero_zero, gaugeStep_def, bsqGaugeLaxMat_inv, adjugate_bsqGaugeLaxMat]
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, bsqGaugeLaxMat_def,
      bsqS3_def, bsqSig3_def]; field_simp [hs']; ring

/-- 1-step `f_u` formula. -/
theorem gaugeU_gaugeStep (w y w' x' p q α : K) (G : Matrix (Fin 3) (Fin 3) K)
    (hs : bsqS3 p α ≠ 0) :
    let Gt := gaugeStep (bsqGaugeLaxMat w y w' x' p α) (bsqGaugeLaxMat w y w' x' q α) G
    bsqFu (bsqSig3 q α) (bsqS3 p α) (gaugeU G) (gaugeU Gt) =
      bsqR p q * (G 0 1 * w' + G 0 2 * x' - (G 1 1 + G 2 2)) := by
  intro Gt; rw [bsqFu_def, gaugeU_def, gaugeU_def]
  have htr : bsqS3 p α * Gt.trace = ((bsqGaugeLaxMat w y w' x' p α).adjugate *
      bsqGaugeLaxMat w y w' x' q α * G).trace := by
    dsimp only [Gt]; rw [gaugeStep_def, bsqGaugeLaxMat_inv, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs, one_mul, Matrix.trace_mul_cycle,
      Matrix.mul_assoc]
  have hGt : bsqS3 p α * Gt.trace = bsqSig3 q α * G 0 0 - bsqR p q * w' * G 0 1 -
      bsqR p q * x' * G 0 2 + bsqS3 p α * G 1 1 + bsqS3 p α * G 2 2 := by
    rw [htr, adj_bsqGaugeLaxMat_mul]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply]; ring
  have hG : G.trace = G 0 0 + G 1 1 + G 2 2 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, add_assoc]
  rw [hGt, hG, bsqS3_def, bsqSig3_def, bsqR_def]; ring

/-- 1-step `f_v` formula. -/
theorem gaugeV_gaugeStep (w y w' x' p q α : K) (G : Matrix (Fin 3) (Fin 3) K)
    (hs : bsqS3 p α ≠ 0) :
    let Gt := gaugeStep (bsqGaugeLaxMat w y w' x' p α) (bsqGaugeLaxMat w y w' x' q α) G
    bsqFv (bsqSig3 q α) (bsqS3 p α) (gaugeV G) (gaugeV Gt) =
      bsqR p q * (minor3 G 1 0 * w' - minor3 G 2 0 * x' - minor3 G 0 0) := by
  intro Gt; rw [bsqFv_def, gaugeV_def, gaugeV_def]
  have hdetp : (bsqGaugeLaxMat w y w' x' p α).det ≠ 0 := by rw [det_bsqGaugeLaxMat]; exact hs
  have htr : bsqS3 p α * Gt.adjugate.trace = ((bsqGaugeLaxMat w y w' x' q α).adjugate *
      bsqGaugeLaxMat w y w' x' p α * G.adjugate).trace := by
    dsimp only [Gt]; rw [gaugeStep_def, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib,
      adjugate_inv_fin_three _ hdetp, det_bsqGaugeLaxMat, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hs, one_mul, Matrix.trace_mul_comm,
      Matrix.mul_assoc, Matrix.trace_mul_comm]
  have hGt : bsqS3 p α * Gt.adjugate.trace = bsqS3 p α * G.adjugate 0 0 +
      bsqR p q * w' * G.adjugate 0 1 + bsqR p q * x' * G.adjugate 0 2 +
      bsqSig3 q α * G.adjugate 1 1 + bsqSig3 q α * G.adjugate 2 2 := by
    rw [htr, adj_bsqGaugeLaxMat_mul, show bsqR q p = -bsqR p q by rw [bsqR_def, bsqR_def]; ring]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, Matrix.mul_apply]
    simp only [bsqS3_def, bsqSig3_def]; ring
  rw [hGt, ← gaugeV_def, gaugeV_eq_sum_minor3]
  have hm00 : minor3 G 0 0 = G.adjugate 0 0 := by simp [minor3_eq_sign_mul_adjugate]
  have hm10 : minor3 G 1 0 = -G.adjugate 0 1 := by simp [minor3_eq_sign_mul_adjugate]
  have hm20 : minor3 G 2 0 = G.adjugate 0 2 := by simp [minor3_eq_sign_mul_adjugate]
  have hm11 : minor3 G 1 1 = G.adjugate 1 1 := by simp [minor3_eq_sign_mul_adjugate]
  have hm22 : minor3 G 2 2 = G.adjugate 2 2 := by simp [minor3_eq_sign_mul_adjugate]; norm_num
  rw [hm00, hm10, hm20, hm11, hm22, bsqS3_def, bsqSig3_def, bsqR_def]; ring

/-- Explicit `(4.8)` `\eqref{eq:bsqfg}` (`\mathcal{G}, \mathcal{F}` vector form `(4.9)`). -/
theorem gauge_eq_bsqfg (w y wt xt wh xh p q α β : K) (G Gt Gh : Matrix (Fin 3) (Fin 3) K)
    (hs : bsqS3 p α ≠ 0) (ht : bsqT3 p β ≠ 0) (hr : bsqR p q ≠ 0)
    (hGt : Gt * bsqGaugeLaxMat w y wt xt p α = bsqGaugeLaxMat w y wt xt q α * G)
    (hGh : Gh * bsqGaugeLaxMat w y wh xh p β = bsqGaugeLaxMat w y wh xh q β * G) :
    let fu := bsqFu (bsqSig3 q α) (bsqS3 p α) (gaugeU G) (gaugeU Gt)
    let fv := bsqFv (bsqSig3 q α) (bsqS3 p α) (gaugeV G) (gaugeV Gt)
    let gu := bsqGu (bsqTau3 q β) (bsqT3 p β) (gaugeU G) (gaugeU Gh)
    let gv := bsqGv (bsqTau3 q β) (bsqT3 p β) (gaugeV G) (gaugeV Gh)
    (bsqR p q)⁻¹ • ![fu, fv] = (bsqMatG G).mulVec ![wt, xt] - bsqVecF G ∧
    (bsqR p q)⁻¹ • ![gu, gv] = (bsqMatG G).mulVec ![wh, xh] - bsqVecF G := by
  have hGt' := eq_gaugeStep_of_mul _ _ _ _ (by rw [det_bsqGaugeLaxMat]; exact hs) hGt
  have hGh' := eq_gaugeStep_of_mul _ _ _ _ (by rw [det_bsqGaugeLaxMat]; exact ht) hGh
  subst hGt' hGh'
  have hfu := gaugeU_gaugeStep w y wt xt p q α G hs
  have hfv := gaugeV_gaugeStep w y wt xt p q α G hs
  have hgu := gaugeU_gaugeStep w y wh xh p q β G (by rwa [← bsqT3_eq_bsqS3])
  have hgv := gaugeV_gaugeStep w y wh xh p q β G (by rwa [← bsqT3_eq_bsqS3])
  dsimp only at hfu hfv hgu hgv
  constructor
  · ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul,
        Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, bsqMatG_def, bsqVecF_def,
        Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [hfu, inv_mul_cancel_left₀ hr]
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul, Pi.sub_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, bsqMatG_def, bsqVecF_def, Matrix.of_apply, Matrix.cons_val_zero]
      rw [hfv, inv_mul_cancel_left₀ hr]
      simp only [minor3_zero_zero, minor3_one_zero, minor3_two_zero]; ring
  · ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul,
        Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, bsqMatG_def, bsqVecF_def,
        Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, bsqGu_eq_bsqFu,
        bsqT3_eq_bsqS3, bsqTau3_eq_bsqSig3]
      rw [hgu, inv_mul_cancel_left₀ hr]
    · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, smul_eq_mul, Pi.sub_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, bsqMatG_def, bsqVecF_def, Matrix.of_apply, Matrix.cons_val_zero,
        bsqGv_eq_bsqFv, bsqT3_eq_bsqS3, bsqTau3_eq_bsqSig3]
      rw [hgv, inv_mul_cancel_left₀ hr]
      simp only [minor3_zero_zero, minor3_one_zero, minor3_two_zero]; ring

/-- Explicit `(4.10)` `\eqref{eq:dwdx}` Miura differences `\wh{w} - \wt{w}` & `\wh{x} - \wt{x}`. -/
theorem gauge_miura_diff (w y wt xt wh xh p q α β : K) (G Gt Gh : Matrix (Fin 3) (Fin 3) K)
    (hs : bsqS3 p α ≠ 0) (ht : bsqT3 p β ≠ 0) (hr : bsqR p q ≠ 0)
    (hdetG : G 0 1 * minor3 G 2 0 + G 0 2 * minor3 G 1 0 ≠ 0)
    (hGt : Gt * bsqGaugeLaxMat w y wt xt p α = bsqGaugeLaxMat w y wt xt q α * G)
    (hGh : Gh * bsqGaugeLaxMat w y wh xh p β = bsqGaugeLaxMat w y wh xh q β * G) :
    let fu := bsqFu (bsqSig3 q α) (bsqS3 p α) (gaugeU G) (gaugeU Gt)
    let fv := bsqFv (bsqSig3 q α) (bsqS3 p α) (gaugeV G) (gaugeV Gt)
    let gu := bsqGu (bsqTau3 q β) (bsqT3 p β) (gaugeU G) (gaugeU Gh)
    let gv := bsqGv (bsqTau3 q β) (bsqT3 p β) (gaugeV G) (gaugeV Gh)
    let denom := bsqR p q * (G 0 1 * minor3 G 2 0 + G 0 2 * minor3 G 1 0)
    wh - wt = (minor3 G 2 0 * (gu - fu) + G 0 2 * (gv - fv)) / denom ∧
    xh - xt = (minor3 G 1 0 * (gu - fu) - G 0 1 * (gv - fv)) / denom := by
  obtain ⟨hf, hg⟩ := gauge_eq_bsqfg w y wt xt wh xh p q α β G Gt Gh hs ht hr hGt hGh
  have hf0 := congrFun hf 0; have hf1 := congrFun hf 1
  have hg0 := congrFun hg 0; have hg1 := congrFun hg 1
  simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, bsqMatG_def, bsqVecF_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue] at hf0 hf1 hg0 hg1
  have hgu_fu : bsqGu (bsqTau3 q β) (bsqT3 p β) (gaugeU G) (gaugeU Gh) -
      bsqFu (bsqSig3 q α) (bsqS3 p α) (gaugeU G) (gaugeU Gt) =
      bsqR p q * (G 0 1 * (wh - wt) + G 0 2 * (xh - xt)) := by
    have hsub := congrArg₂ (· - ·) hg0 hf0
    have hsub' : (bsqR p q)⁻¹ * (bsqGu (bsqTau3 q β) (bsqT3 p β) (gaugeU G) (gaugeU Gh) -
        bsqFu (bsqSig3 q α) (bsqS3 p α) (gaugeU G) (gaugeU Gt)) =
        G 0 1 * (wh - wt) + G 0 2 * (xh - xt) := by linear_combination hsub
    exact (inv_mul_eq_iff_eq_mul₀ hr).mp hsub'
  have hgv_fv : bsqGv (bsqTau3 q β) (bsqT3 p β) (gaugeV G) (gaugeV Gh) -
      bsqFv (bsqSig3 q α) (bsqS3 p α) (gaugeV G) (gaugeV Gt) =
      bsqR p q * (minor3 G 1 0 * (wh - wt) - minor3 G 2 0 * (xh - xt)) := by
    have hsub := congrArg₂ (· - ·) hg1 hf1
    have hsub' : (bsqR p q)⁻¹ * (bsqGv (bsqTau3 q β) (bsqT3 p β) (gaugeV G) (gaugeV Gh) -
        bsqFv (bsqSig3 q α) (bsqS3 p α) (gaugeV G) (gaugeV Gt)) =
        minor3 G 1 0 * (wh - wt) - minor3 G 2 0 * (xh - xt) := by linear_combination hsub
    exact (inv_mul_eq_iff_eq_mul₀ hr).mp hsub'
  constructor <;> rw [eq_div_iff (mul_ne_zero hr hdetG), hgu_fu, hgv_fv] <;> ring

private lemma sideZ_num_rw (r Δ u v fu fv z g02 : K) :
    g02 * ((fu * fv + r * u * fv + r ^ 2 * Δ) * z + fv ^ 2 + r * (v * fv - fu * Δ)) =
      (fu * fv + r * u * fv + r ^ 2 * Δ) * (g02 * z) +
        g02 * (fv ^ 2 + r * (v * fv - fu * Δ)) := by ring

private lemma sideZ_den_rw (r Δ u v fu fv z g02 : K) :
    g02 * ((-fu ^ 2 - r * (u * fu + fv) - r ^ 2 * v) * z - fu * fv - r * u * fv - r ^ 2 * Δ) =
      (-fu ^ 2 - r * (u * fu + fv) - r ^ 2 * v) * (g02 * z) -
        g02 * (fu * fv + r * u * fv + r ^ 2 * Δ) := by ring

private lemma gaugeStep_sideZ_factor (w y w' x' p q α : K) (G : Matrix (Fin 3) (Fin 3) K)
    (hs : bsqS3 p α ≠ 0) (hg13 : G 0 2 ≠ 0) :
    let Gt := gaugeStep (bsqGaugeLaxMat w y w' x' p α) (bsqGaugeLaxMat w y w' x' q α) G
    let fu := bsqFu (bsqSig3 q α) (bsqS3 p α) (gaugeU G) (gaugeU Gt)
    let fv := bsqFv (bsqSig3 q α) (bsqS3 p α) (gaugeV G) (gaugeV Gt)
    let K_g := G 0 1 * minor3 G 2 0 + G 0 2 * minor3 G 1 0
    let r := bsqR p q
    (G 0 2 * ((fu * fv + r * gaugeU G * fv + r ^ 2 * G.det) * gaugeZ G +
        fv ^ 2 + r * (gaugeV G * fv - fu * G.det)) = r ^ 2 * K_g * (bsqS3 p α * minor3 Gt 2 0)) ∧
    (G 0 2 * ((-fu ^ 2 - r * (gaugeU G * fu + fv) - r ^ 2 * gaugeV G) * gaugeZ G -
        fu * fv - r * gaugeU G * fv - r ^ 2 * G.det) = r ^ 2 * K_g * (bsqS3 p α * Gt 0 2)) := by
  intro Gt fu fv K_g r
  have hfu : fu = r * (G 0 1 * w' + G 0 2 * x' - (G 1 1 + G 2 2)) :=
    gaugeU_gaugeStep w y w' x' p q α G hs
  have hfv : fv = r * (minor3 G 1 0 * w' - minor3 G 2 0 * x' - minor3 G 0 0) :=
    gaugeV_gaugeStep w y w' x' p q α G hs
  obtain ⟨h02, _, _⟩ := gaugeStep_entries w y w' x' p q α G hs
  obtain ⟨h31, _, _⟩ := gaugeStep_minors w y w' x' p q α G hs
  have hz : G 0 2 * gaugeZ G = minor3 G 2 0 := by rw [gaugeZ_def]; field_simp
  refine ⟨?_, ?_⟩
  · rw [sideZ_num_rw, hz, hfu, hfv, h31, gaugeU_apply, gaugeV_apply, Matrix.det_fin_three]
    dsimp only [K_g]; simp only [minor3_zero_zero, minor3_one_zero, minor3_two_zero]; ring
  · rw [sideZ_den_rw, hz, hfu, hfv, h02, gaugeU_apply, gaugeV_apply, Matrix.det_fin_three]
    dsimp only [K_g]; simp only [minor3_zero_zero, minor3_one_zero, minor3_two_zero]; ring

/-- 1-step side equation `\eqref{eq:tz}` / `\eqref{eq:hz}` from `G' U_p = U_q G`. -/
theorem gaugeZ_gaugeStep (w y w' x' p q α : K) (G Gt : Matrix (Fin 3) (Fin 3) K)
    (hs : bsqS3 p α ≠ 0) (hg13 : G 0 2 ≠ 0)
    (hGt : Gt * bsqGaugeLaxMat w y w' x' p α = bsqGaugeLaxMat w y w' x' q α * G)
    (hden : let fu := bsqFu (bsqSig3 q α) (bsqS3 p α) (gaugeU G) (gaugeU Gt)
      let fv := bsqFv (bsqSig3 q α) (bsqS3 p α) (gaugeV G) (gaugeV Gt)
      (-fu ^ 2 - bsqR p q * (gaugeU G * fu + fv) - bsqR p q ^ 2 * gaugeV G) * gaugeZ G -
        fu * fv - bsqR p q * gaugeU G * fv - bsqR p q ^ 2 * G.det ≠ 0) :
    gaugeZ Gt = bsqQ3SideZT p q α G.det (gaugeU G) (gaugeU Gt) (gaugeV G) (gaugeV Gt)
      (gaugeZ G) := by
  have hGt' := eq_gaugeStep_of_mul _ _ _ _ (by rw [det_bsqGaugeLaxMat]; exact hs) hGt
  subst hGt'
  obtain ⟨hnum, hden_eq⟩ := gaugeStep_sideZ_factor w y w' x' p q α G hs hg13
  dsimp only at hnum hden_eq hden
  have hprod_ne : bsqR p q ^ 2 * (G 0 1 * minor3 G 2 0 + G 0 2 * minor3 G 1 0) *
      (bsqS3 p α *
        gaugeStep (bsqGaugeLaxMat w y w' x' p α) (bsqGaugeLaxMat w y w' x' q α) G 0 2) ≠ 0 := by
    rw [← hden_eq]; exact mul_ne_zero hg13 hden
  have hgt02_ne :
      gaugeStep (bsqGaugeLaxMat w y w' x' p α) (bsqGaugeLaxMat w y w' x' q α) G 0 2 ≠ 0 :=
    fun h0 ↦ hprod_ne (by rw [h0, mul_zero, mul_zero])
  rw [gaugeZ_def, bsqQ3SideZT_def, bsqQ3SideZTVal_def, bsqSideZMap_def,
    div_eq_div_iff hgt02_ne hden, ← mul_right_inj' hg13, ← mul_right_inj' hs]
  linear_combination (bsqS3 p α * minor3 (gaugeStep (bsqGaugeLaxMat w y w' x' p α)
    (bsqGaugeLaxMat w y w' x' q α) G) 2 0) * hden_eq -
    (bsqS3 p α *
      gaugeStep (bsqGaugeLaxMat w y w' x' p α) (bsqGaugeLaxMat w y w' x' q α) G 0 2) * hnum

/-- Side equations `(1.7c)` `\eqref{eq:tz}` and `(1.7d)` `\eqref{eq:hz}` from `\eqref{eq:gbsq}`. -/
theorem gauge_eq_bsqSideZT_bsqSideZH (w y wt xt wh xh p q α β Δ : K)
    (G Gt Gh : Matrix (Fin 3) (Fin 3) K) (hs : bsqS3 p α ≠ 0) (ht : bsqT3 p β ≠ 0)
    (hg13 : G 0 2 ≠ 0) (hdet : G.det = Δ)
    (hGt : Gt * bsqGaugeLaxMat w y wt xt p α = bsqGaugeLaxMat w y wt xt q α * G)
    (hGh : Gh * bsqGaugeLaxMat w y wh xh p β = bsqGaugeLaxMat w y wh xh q β * G)
    (hdenT : let fu := bsqFu (bsqSig3 q α) (bsqS3 p α) (gaugeU G) (gaugeU Gt)
      let fv := bsqFv (bsqSig3 q α) (bsqS3 p α) (gaugeV G) (gaugeV Gt)
      (-fu ^ 2 - bsqR p q * (gaugeU G * fu + fv) - bsqR p q ^ 2 * gaugeV G) * gaugeZ G -
        fu * fv - bsqR p q * gaugeU G * fv - bsqR p q ^ 2 * Δ ≠ 0)
    (hdenH : let gu := bsqGu (bsqTau3 q β) (bsqT3 p β) (gaugeU G) (gaugeU Gh)
      let gv := bsqGv (bsqTau3 q β) (bsqT3 p β) (gaugeV G) (gaugeV Gh)
      (-gu ^ 2 - bsqR p q * (gaugeU G * gu + gv) - bsqR p q ^ 2 * gaugeV G) * gaugeZ G -
        gu * gv - bsqR p q * gaugeU G * gv - bsqR p q ^ 2 * Δ ≠ 0) :
    gaugeZ Gt = bsqQ3SideZT p q α Δ (gaugeU G) (gaugeU Gt) (gaugeV G) (gaugeV Gt) (gaugeZ G) ∧
    gaugeZ Gh = bsqQ3SideZH p q β Δ (gaugeU G) (gaugeU Gh) (gaugeV G) (gaugeV Gh) (gaugeZ G) := by
  subst hdet
  refine ⟨gaugeZ_gaugeStep w y wt xt p q α G Gt hs hg13 hGt hdenT, ?_⟩
  simpa [bsqQ3SideZT_def, bsqQ3SideZH_def, bsqQ3SideZTVal_def, bsqQ3SideZHVal_def,
    bsqFu_def, bsqFv_def, bsqGu_def, bsqGv_def, bsqS3_def, bsqSig3_def, bsqT3_def,
    bsqTau3_def] using gaugeZ_gaugeStep w y wh xh p q β G Gh ht hg13 hGh hdenH

private lemma bsq_stepU_poly_id (s3 r rho wt xt wh xh g11 g12 g13 g21 g22 g23 g31 g32 g33 : K) :
    let sig3 := s3 - r; let t3 := s3 + rho; let tau3 := s3 - r + rho
    let u := g11 + g22 + g33
    let v := g11 * g22 + g11 * g33 + g22 * g33 - g12 * g21 - g13 * g31 - g23 * g32
    let G21 := g12 * g33 - g13 * g32; let G31 := g12 * g23 - g13 * g22
    let G11 := g22 * g33 - g23 * g32; let Kg := g12 * G31 + g13 * G21
    let fu := r * (g12 * wt + g13 * xt - (g22 + g33)); let fv := r * (G21 * wt - G31 * xt - G11)
    let gu := r * (g12 * wh + g13 * xh - (g22 + g33)); let gv := r * (G21 * wh - G31 * xh - G11)
    let gh02 := -g11 * wh - g12 * wh ^ 2 - g13 * wh * xh + g21 + g22 * wh + g23 * xh
    let gh1122 := tau3 * (g11 + g12 * wh) - r * g13 * xh + t3 * g33
    let Δ := g11 * g22 * g33 - g11 * g23 * g32 - g12 * g21 * g33 +
      g12 * g23 * g31 + g13 * g21 * g32 - g13 * g22 * g31
    let P_uth := (wh - wt) * sig3 * (tau3 * u - gu) -
      r * (t3 * (g23 - g13 * wh) * (xh - xt) - rho * gh02 - (wh - wt) * gh1122)
    r * Kg * P_uth = ((sig3 * u - fu) * t3 * gu - (tau3 * u - gu) * s3 * fu -
        r * (s3 * (tau3 * v - gv) - t3 * (sig3 * v - fv))) * G31 +
      ((sig3 * u - fu) * t3 * gv - (tau3 * u - gu) * s3 * fv - rho * r ^ 2 * Δ) * g13 := by
  ring

private lemma bsq_stepV_poly_id (s3 r rho wt xt wh xh g11 g12 g13 g21 g22 g23 g31 g32 g33 : K) :
    let sig3 := s3 - r; let t3 := s3 + rho; let tau3 := s3 - r + rho
    let u := g11 + g22 + g33
    let v := g11 * g22 + g11 * g33 + g22 * g33 - g12 * g21 - g13 * g31 - g23 * g32
    let G21 := g12 * g33 - g13 * g32; let G31 := g12 * g23 - g13 * g22
    let G11 := g22 * g33 - g23 * g32; let Kg := g12 * G31 + g13 * G21
    let fu := r * (g12 * wt + g13 * xt - (g22 + g33)); let fv := r * (G21 * wt - G31 * xt - G11)
    let gu := r * (g12 * wh + g13 * xh - (g22 + g33)); let gv := r * (G21 * wh - G31 * xh - G11)
    let M31 := -(g11 * g23 * xh) + g11 * g33 * wh - g12 * g23 * wh * xh +
      g12 * g33 * wh ^ 2 + g13 * g21 * xh + g13 * g22 * wh * xh - g13 * g31 * wh -
      g13 * g32 * wh ^ 2 - g21 * g33 - g22 * g33 * wh + g23 * g31 + g23 * g32 * wh
    let M21 := tau3 * (g11 * g23 + g12 * g23 * wh - g13 * g21 - g13 * g22 * wh)
    let M11 := tau3 * (g11 * g33 + g12 * g33 * wh - g13 * g31 - g13 * g32 * wh)
    let Δ := g11 * g22 * g33 - g11 * g23 * g32 - g12 * g21 * g33 +
      g12 * g23 * g31 + g13 * g21 * g32 - g13 * g22 * g31
    let P_vth := (wh - wt) * sig3 * (tau3 * v - gv) -
      r * (M21 * (xh - xt) + rho * M31 - (wh - wt) * M11)
    r * Kg * P_vth = (sig3 * (tau3 * v - gv) * (sig3 * u - fu - s3 * u) -
        tau3 * (sig3 * v - fv) * (tau3 * u - gu - t3 * u) - rho * r ^ 2 * Δ) * G31 +
      ((sig3 * v - fv) * t3 * gv - (tau3 * v - gv) * s3 * fv +
        r * (tau3 * fu - sig3 * gu) * Δ) * g13 := by
  ring

private lemma stepU_rhs_rw (s3 t3 r rho Δ ut uh vt vh z g02 fu fv gu gv : K) :
    g02 * (s3 * t3 * (ut * gu - uh * fu - r * (vh - vt)) * z +
      s3 * t3 * (ut * gv - uh * fv) - rho * r ^ 2 * Δ) =
      ((s3 * ut) * t3 * gu - (t3 * uh) * s3 * fu - r * (s3 * (t3 * vh) - t3 * (s3 * vt))) *
        (g02 * z) + ((s3 * ut) * t3 * gv - (t3 * uh) * s3 * fv - rho * r ^ 2 * Δ) * g02 := by
  ring

private lemma stepV_rhs_rw (s3 sig3 t3 tau3 r rho Δ u ut uh vt vh z g02 fu fv gu gv : K) :
    g02 * ((s3 * t3 * (sig3 * vh * (ut - u) - tau3 * vt * (uh - u)) - rho * r ^ 2 * Δ) * z +
      s3 * t3 * (vt * gv - vh * fv) + r * (tau3 * fu - sig3 * gu) * Δ) =
      (sig3 * (t3 * vh) * (s3 * ut - s3 * u) - tau3 * (s3 * vt) * (t3 * uh - t3 * u) -
        rho * r ^ 2 * Δ) * (g02 * z) +
      ((s3 * vt) * t3 * gv - (t3 * vh) * s3 * fv + r * (tau3 * fu - sig3 * gu) * Δ) * g02 := by
  ring

/-- Derivation of repaired `\eqref{eq:thuu}` (`(1.7a)`) and `\eqref{eq:thv}` (`(1.7b)`) from
the `3 × 3` Lax gauge system (`\det G = \Delta`). -/
theorem gauge_eq_bsqQ3StepUV (w y wt xt wh xh yh p q α β Δ : K)
    (G Gt Gh Gth : Matrix (Fin 3) (Fin 3) K)
    (hs : bsqS3 p α ≠ 0) (ht : bsqT3 p β ≠ 0) (hg13 : G 0 2 ≠ 0) (hdet : G.det = Δ)
    (hGt : Gt * bsqGaugeLaxMat w y wt xt p α = bsqGaugeLaxMat w y wt xt q α * G)
    (hGh : Gh * bsqGaugeLaxMat w y wh xh p β = bsqGaugeLaxMat w y wh xh q β * G)
    (hden : let fu := bsqFu (bsqSig3 q α) (bsqS3 p α) (gaugeU G) (gaugeU Gt)
      let fv := bsqFv (bsqSig3 q α) (bsqS3 p α) (gaugeV G) (gaugeV Gt)
      let gu := bsqGu (bsqTau3 q β) (bsqT3 p β) (gaugeU G) (gaugeU Gh)
      let gv := bsqGv (bsqTau3 q β) (bsqT3 p β) (gaugeV G) (gaugeV Gh)
      (gu - fu) * gaugeZ G + gv - fv ≠ 0)
    (hGth : wh - wt ≠ 0 →
      let wth := (xh - xt) / (wh - wt)
      let xth := w * wth - y + (β ^ 3 - α ^ 3) / (wh - wt)
      Gth * bsqGaugeLaxMat wh yh wth xth p α = bsqGaugeLaxMat wh yh wth xth q α * Gh) :
    gaugeU Gth = bsqQ3StepU p q α β Δ (gaugeU G) (gaugeU Gt) (gaugeU Gh)
      (gaugeV G) (gaugeV Gt) (gaugeV Gh) (gaugeZ G) ∧
    gaugeV Gth = bsqQ3StepV p q α β Δ (gaugeU G) (gaugeU Gt) (gaugeU Gh)
      (gaugeV G) (gaugeV Gt) (gaugeV Gh) (gaugeZ G) := by
  have hGt' := eq_gaugeStep_of_mul _ _ _ _ (by rw [det_bsqGaugeLaxMat]; exact hs) hGt
  have hGh' := eq_gaugeStep_of_mul _ _ _ _ (by rw [det_bsqGaugeLaxMat]; exact ht) hGh
  subst hGt' hGh'; subst hdet
  let Gt := gaugeStep (bsqGaugeLaxMat w y wt xt p α) (bsqGaugeLaxMat w y wt xt q α) G
  let Gh := gaugeStep (bsqGaugeLaxMat w y wh xh p β) (bsqGaugeLaxMat w y wh xh q β) G
  have hfu : bsqFu (bsqSig3 q α) (bsqS3 p α) (gaugeU G) (gaugeU Gt) =
      bsqR p q * (G 0 1 * wt + G 0 2 * xt - (G 1 1 + G 2 2)) :=
    gaugeU_gaugeStep w y wt xt p q α G hs
  have hfv : bsqFv (bsqSig3 q α) (bsqS3 p α) (gaugeV G) (gaugeV Gt) =
      bsqR p q * (minor3 G 1 0 * wt - minor3 G 2 0 * xt - minor3 G 0 0) :=
    gaugeV_gaugeStep w y wt xt p q α G hs
  have hgu : bsqGu (bsqTau3 q β) (bsqT3 p β) (gaugeU G) (gaugeU Gh) =
      bsqR p q * (G 0 1 * wh + G 0 2 * xh - (G 1 1 + G 2 2)) := by
    rw [bsqGu_eq_bsqFu, bsqT3_eq_bsqS3, bsqTau3_eq_bsqSig3]
    exact gaugeU_gaugeStep w y wh xh p q β G (by rwa [← bsqT3_eq_bsqS3])
  have hgv : bsqGv (bsqTau3 q β) (bsqT3 p β) (gaugeV G) (gaugeV Gh) =
      bsqR p q * (minor3 G 1 0 * wh - minor3 G 2 0 * xh - minor3 G 0 0) := by
    rw [bsqGv_eq_bsqFv, bsqT3_eq_bsqS3, bsqTau3_eq_bsqSig3]
    exact gaugeV_gaugeStep w y wh xh p q β G (by rwa [← bsqT3_eq_bsqS3])
  have hz : G 0 2 * gaugeZ G = minor3 G 2 0 := by rw [gaugeZ_def]; field_simp
  have hK_eq : G 0 2 * ((bsqGu (bsqTau3 q β) (bsqT3 p β) (gaugeU G) (gaugeU Gh) -
        bsqFu (bsqSig3 q α) (bsqS3 p α) (gaugeU G) (gaugeU Gt)) * gaugeZ G +
        bsqGv (bsqTau3 q β) (bsqT3 p β) (gaugeV G) (gaugeV Gh) -
        bsqFv (bsqSig3 q α) (bsqS3 p α) (gaugeV G) (gaugeV Gt)) =
      bsqR p q * (G 0 1 * minor3 G 2 0 + G 0 2 * minor3 G 1 0) * (wh - wt) := by
    calc G 0 2 * ((bsqGu (bsqTau3 q β) (bsqT3 p β) (gaugeU G) (gaugeU Gh) -
            bsqFu (bsqSig3 q α) (bsqS3 p α) (gaugeU G) (gaugeU Gt)) * gaugeZ G +
            bsqGv (bsqTau3 q β) (bsqT3 p β) (gaugeV G) (gaugeV Gh) -
            bsqFv (bsqSig3 q α) (bsqS3 p α) (gaugeV G) (gaugeV Gt))
        = (bsqGu (bsqTau3 q β) (bsqT3 p β) (gaugeU G) (gaugeU Gh) -
            bsqFu (bsqSig3 q α) (bsqS3 p α) (gaugeU G) (gaugeU Gt)) * (G 0 2 * gaugeZ G) +
            G 0 2 * (bsqGv (bsqTau3 q β) (bsqT3 p β) (gaugeV G) (gaugeV Gh) -
              bsqFv (bsqSig3 q α) (bsqS3 p α) (gaugeV G) (gaugeV Gt)) := by ring
      _ = _ := by rw [hz, hgu, hfu, hgv, hfv]; ring
  have hprod_ne : bsqR p q * (G 0 1 * minor3 G 2 0 + G 0 2 * minor3 G 1 0) * (wh - wt) ≠ 0 := by
    rw [← hK_eq]; exact mul_ne_zero hg13 hden
  have hw_ne : wh - wt ≠ 0 := fun h0 ↦ hprod_ne (by simp [h0])
  have hGth' := eq_gaugeStep_of_mul _ _ _ _ (by rw [det_bsqGaugeLaxMat]; exact hs) (hGth hw_ne)
  subst hGth'
  let wth := (xh - xt) / (wh - wt); let xth := w * wth - y + (β ^ 3 - α ^ 3) / (wh - wt)
  let Gth := gaugeStep (bsqGaugeLaxMat wh yh wth xth p α) (bsqGaugeLaxMat wh yh wth xth q α) Gh
  have hfu2 := gaugeU_gaugeStep wh yh wth xth p q α Gh hs
  have hfv2 := gaugeV_gaugeStep wh yh wth xth p q α Gh hs
  simp only [bsqFu_def] at hfu2; simp only [bsqFv_def] at hfv2
  obtain ⟨h02, h01, h1122⟩ := gaugeStep_entries w y wh xh p q β G (by rwa [← bsqT3_eq_bsqS3])
  obtain ⟨h31, h21, h00⟩ := gaugeStep_minors w y wh xh p q β G (by rwa [← bsqT3_eq_bsqS3])
  have huh : bsqT3 p β * gaugeU Gh = bsqTau3 q β * gaugeU G -
      bsqR p q * (G 0 1 * wh + G 0 2 * xh - (G 1 1 + G 2 2)) := by
    have := hgu; rw [bsqGu_def] at this; linear_combination -this
  have hvh : bsqT3 p β * gaugeV Gh = bsqTau3 q β * gaugeV G -
      bsqR p q * (minor3 G 1 0 * wh - minor3 G 2 0 * xh - minor3 G 0 0) := by
    have := hgv; rw [bsqGv_def] at this; linear_combination -this
  have hut : bsqS3 p α * gaugeU Gt = bsqSig3 q α * gaugeU G -
      bsqR p q * (G 0 1 * wt + G 0 2 * xt - (G 1 1 + G 2 2)) := by
    have := hfu; rw [bsqFu_def] at this; linear_combination -this
  have hvt : bsqS3 p α * gaugeV Gt = bsqSig3 q α * gaugeV G -
      bsqR p q * (minor3 G 1 0 * wt - minor3 G 2 0 * xt - minor3 G 0 0) := by
    have := hfv; rw [bsqFv_def] at this; linear_combination -this
  have hPuth : bsqS3 p α * bsqT3 p β * (wh - wt) * gaugeU Gth = (wh - wt) * bsqSig3 q α *
      (bsqTau3 q β * gaugeU G - bsqR p q * (G 0 1 * wh + G 0 2 * xh - (G 1 1 + G 2 2))) -
      bsqR p q * (bsqT3 p β * (G 1 2 - G 0 2 * wh) * (xh - xt) - bsqRho α β * (-G 0 0 * wh -
        G 0 1 * wh ^ 2 - G 0 2 * wh * xh + G 1 0 + G 1 1 * wh + G 1 2 * xh) - (wh - wt) *
        (bsqTau3 q β * (G 0 0 + G 0 1 * wh) - bsqR p q * G 0 2 * xh + bsqT3 p β * G 2 2)) := by
    have hs1 : bsqS3 p α * gaugeU Gth = bsqSig3 q α * gaugeU Gh -
        bsqR p q * (Gh 0 1 * wth + Gh 0 2 * xth - (Gh 1 1 + Gh 2 2)) := by
      linear_combination -hfu2
    simp only [← bsqT3_eq_bsqS3, ← bsqTau3_eq_bsqSig3] at h01 h02 h1122
    calc _ = bsqT3 p β * (wh - wt) * (bsqS3 p α * gaugeU Gth) := by ring
      _ = (wh - wt) * bsqSig3 q α * (bsqT3 p β * gaugeU Gh) - bsqR p q * ((xh - xt) *
            (bsqT3 p β * Gh 0 1) + ((xh - xt) * w - (wh - wt) * y + (β ^ 3 - α ^ 3)) *
            (bsqT3 p β * Gh 0 2) - (wh - wt) * (bsqT3 p β * (Gh 1 1 + Gh 2 2))) := by
          rw [hs1]; dsimp only [wth, xth]; field_simp
      _ = _ := by rw [huh, h01, h1122, h02, bsqRho_def]; ring
  have hPvth : bsqS3 p α * bsqT3 p β * (wh - wt) * gaugeV Gth = (wh - wt) * bsqSig3 q α *
      (bsqTau3 q β * gaugeV G - bsqR p q * (minor3 G 1 0 * wh - minor3 G 2 0 * xh -
        minor3 G 0 0)) - bsqR p q * (bsqTau3 q β * (G 0 0 * G 1 2 + G 0 1 * G 1 2 * wh -
        G 0 2 * G 1 0 - G 0 2 * G 1 1 * wh) * (xh - xt) + bsqRho α β * (-(G 0 0 * G 1 2 * xh) +
        G 0 0 * G 2 2 * wh - G 0 1 * G 1 2 * wh * xh + G 0 1 * G 2 2 * wh ^ 2 +
        G 0 2 * G 1 0 * xh + G 0 2 * G 1 1 * wh * xh - G 0 2 * G 2 0 * wh -
        G 0 2 * G 2 1 * wh ^ 2 - G 1 0 * G 2 2 - G 1 1 * G 2 2 * wh + G 1 2 * G 2 0 +
        G 1 2 * G 2 1 * wh) - (wh - wt) * (bsqTau3 q β * (G 0 0 * G 2 2 + G 0 1 * G 2 2 * wh -
        G 0 2 * G 2 0 - G 0 2 * G 2 1 * wh))) := by
    have hs1 : bsqS3 p α * gaugeV Gth = bsqSig3 q α * gaugeV Gh -
        bsqR p q * (minor3 Gh 1 0 * wth - minor3 Gh 2 0 * xth - minor3 Gh 0 0) := by
      linear_combination -hfv2
    simp only [← bsqT3_eq_bsqS3, ← bsqTau3_eq_bsqSig3] at h21 h31 h00
    calc _ = bsqT3 p β * (wh - wt) * (bsqS3 p α * gaugeV Gth) := by ring
      _ = (wh - wt) * bsqSig3 q α * (bsqT3 p β * gaugeV Gh) - bsqR p q * ((xh - xt) *
            (bsqT3 p β * minor3 Gh 1 0) - ((xh - xt) * w - (wh - wt) * y + (β ^ 3 - α ^ 3)) *
            (bsqT3 p β * minor3 Gh 2 0) - (wh - wt) * (bsqT3 p β * minor3 Gh 0 0)) := by
          rw [hs1]; dsimp only [wth, xth]; field_simp
      _ = _ := by rw [hvh, h21, h00, h31, bsqRho_def]; ring
  have hden_ne : G 0 2 * (bsqS3 p α * bsqT3 p β * ((bsqGu (bsqTau3 q β) (bsqT3 p β) (gaugeU G)
        (gaugeU Gh) - bsqFu (bsqSig3 q α) (bsqS3 p α) (gaugeU G) (gaugeU Gt)) * gaugeZ G +
      bsqGv (bsqTau3 q β) (bsqT3 p β) (gaugeV G) (gaugeV Gh) -
      bsqFv (bsqSig3 q α) (bsqS3 p α) (gaugeV G) (gaugeV Gt))) ≠ 0 :=
    mul_ne_zero hg13 (mul_ne_zero (mul_ne_zero hs ht) hden)
  have hsig3 : bsqSig3 q α = bsqS3 p α - bsqR p q := by rw [bsqSig3_def, bsqS3_def, bsqR_def]; ring
  have ht3 : bsqT3 p β = bsqS3 p α + bsqRho α β := by rw [bsqT3_def, bsqS3_def, bsqRho_def]; ring
  have htau3 : bsqTau3 q β = bsqS3 p α - bsqR p q + bsqRho α β := by
    rw [bsqTau3_def, bsqS3_def, bsqR_def, bsqRho_def]; ring
  constructor
  · rw [bsqQ3StepU_def, bsqQ3StepUVal_def, eq_div_iff (fun h0 ↦ hden_ne (by rw [h0, mul_zero])),
      ← mul_right_inj' hg13]
    calc _ = bsqR p q * (G 0 1 * minor3 G 2 0 + G 0 2 * minor3 G 1 0) *
          (bsqS3 p α * bsqT3 p β * (wh - wt) * gaugeU Gth) := by
          linear_combination (bsqS3 p α * bsqT3 p β * gaugeU Gth) * hK_eq
      _ = _ := by
          rw [hPuth, stepU_rhs_rw, hz, hut, huh, hvt, hvh, hfu, hfv, hgu, hgv, gaugeU_apply,
            gaugeV_apply, Matrix.det_fin_three, minor3_zero_zero, minor3_one_zero,
            minor3_two_zero, hsig3, ht3, htau3]
          exact bsq_stepU_poly_id (bsqS3 p α) (bsqR p q) (bsqRho α β) wt xt wh xh
            (G 0 0) (G 0 1) (G 0 2) (G 1 0) (G 1 1) (G 1 2) (G 2 0) (G 2 1) (G 2 2)
  · rw [bsqQ3StepV_def, bsqQ3StepVVal_def, eq_div_iff (fun h0 ↦ hden_ne (by rw [h0, mul_zero])),
      ← mul_right_inj' hg13]
    calc _ = bsqR p q * (G 0 1 * minor3 G 2 0 + G 0 2 * minor3 G 1 0) *
          (bsqS3 p α * bsqT3 p β * (wh - wt) * gaugeV Gth) := by
          linear_combination (bsqS3 p α * bsqT3 p β * gaugeV Gth) * hK_eq
      _ = _ := by
          rw [hPvth, stepV_rhs_rw, hz, hut, huh, hvt, hvh, hfu, hfv, hgu, hgv, gaugeU_apply,
            gaugeV_apply, Matrix.det_fin_three, minor3_zero_zero, minor3_one_zero,
            minor3_two_zero, hsig3, ht3, htau3]
          exact bsq_stepV_poly_id (bsqS3 p α) (bsqR p q) (bsqRho α β) wt xt wh xh
            (G 0 0) (G 0 1) (G 0 2) (G 1 0) (G 1 1) (G 1 2) (G 2 0) (G 2 1) (G 2 2)

end LaxGauge

end Papers.arxiv_2601_05565
