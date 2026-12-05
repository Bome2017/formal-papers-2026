module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Warda, "Weakly nonlinear dynamics
   of follower-force-induced oscillations in Cosserat rods", arXiv:2605.14702 (v2),
   https://arxiv.org/abs/2605.14702v2, DOI: https://doi.org/10.1103/h38f-7zr1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14702.CubicDefs
public import Papers.arxiv_2605_14702.ExpSum
public import Papers.arxiv_2605_14702.HopfBrouwer
public import Papers.arxiv_2605_14702.QuadModes

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Symbolic Green's-Function Enclosures and Landau Coefficient Pipeline

This module extends `ExpSum` with exact `PureEncloses` symbolic ball enclosures for the
antiderivative operator $\int_1^u$, trigonometric Green's-function kernels (`cosOneSub`, `sinMul`,
`cosMul`), and the inhomogeneous second-harmonic Duhamel operators `greenSin` and `greenCos`,
and packages the end-to-end verified `CBall` pipeline computing the $\Gamma$-normalization
$\mathcal{N}$ and Landau coefficients $\alpha, \beta$ for both shear-stretch isotropic and
anisotropic Cosserat Hopf eigenpairs under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_14702.ExpBall.cosMul`, `Papers.arxiv_2605_14702.ExpBall.sinMul`,
  `Papers.arxiv_2605_14702.ExpBall.cosOneSub`,
  `Papers.arxiv_2605_14702.ExpBall.fourTermBall`: symbolic `PureEncloses` enclosures for
  $\cos(\lambda u)$, $\sin(\lambda u)$, $\cos(\lambda(1 - \zeta))$, and four-term hyperbolic modes.
* `Papers.arxiv_2605_14702.ExpBall.int1u`, `Papers.arxiv_2605_14702.ExpBall.greenSin`,
  `Papers.arxiv_2605_14702.ExpBall.greenCos`: verified exact integration and Duhamel
  Green's-function operators preserving `PureEncloses`.
* `Papers.arxiv_2605_14702.HopfCBallInput`, `Papers.arxiv_2605_14702.HopfCBallOutput`,
  `Papers.arxiv_2605_14702.HopfCBallInput.run`,
  `Papers.arxiv_2605_14702.HopfCBallInput.run_sound`: computable pipeline and end-to-end
  soundness theorem certifying `adjointNorm 1 gt3 ΨY ΨΘ Y Θ`, `landauAlpha`, and `landauBeta`
  in shear-stretch anisotropic generality.

## Source correspondence

* Analytical evaluation of $X_0'(u)$, $X_2(u)$, $P_0(u)$, $P_2(u)$, $\mathcal{N}$, $\alpha$, and
  $\beta$ (`eq:longitudinalODE`, `eq:ODEBCs`, `eq:pdefinitions`, `eq:alphabetaformulas`,
  `sec:weaklynonlinear` of `manuscript.tex` (`v2`)).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2605_14702

/-! ### Section 1: Computable `ExpBall` Green's-Function Operators and Landau Pipeline -/

@[expose] public section

namespace ExpBall

/-- Four-term hyperbolic linear combination `c₁ cosh(k₁ u) + s₁ sinh(k₁ u) + c₂ cosh(k₂ u) +
s₂ sinh(k₂ u)` represented as a sorted-merged `ExpBall`. -/
def fourTermBall (k1 nk1 k2 nk2 : ExpKey) (c1 s1 c2 s2 : CBall) : ExpBall :=
  let t1 := (cosh k1 nk1).smul c1
  let t2 := (sinh k1 nk1).smul s1
  let t3 := (cosh k2 nk2).smul c2
  let t4 := (sinh k2 nk2).smul s2
  ((t1.add t2).add t3).add t4

/-- `ExpBall` representing `u ↦ Complex.cos (lam * u)` when `E.ilam = Complex.I * lam`. -/
def cosMul : ExpBall :=
  let half := CBall.one.divNat 2
  [⟨ExpKey.knil, half, CBall.zero⟩, ⟨ExpKey.kil, half, CBall.zero⟩]

/-- `ExpBall` representing `u ↦ Complex.sin (lam * u)` when `E.ilam = Complex.I * lam`. -/
def sinMul : ExpBall :=
  let halfI := (CBall.one.divNat 2).mulI
  [⟨ExpKey.knil, halfI, CBall.zero⟩, ⟨ExpKey.kil, halfI.neg, CBall.zero⟩]

/-- `ExpBall` representing `ζ ↦ Complex.cos (lam * (1 - ζ))` when `E.ilam = Complex.I * lam`. -/
def cosOneSub (Benv : ExpEnvBall) : ExpBall :=
  let half := CBall.one.divNat 2
  [⟨ExpKey.knil, half.mul Benv.ilam.exp, CBall.zero⟩,
   ⟨ExpKey.kil, half.mul Benv.ilam.neg.exp, CBall.zero⟩]

/-- Guard check for exact primitive integration `∫ ζ in 1..u, f ζ`. -/
def int1uSafe (Benv : ExpEnvBall) (B : ExpBall) : Bool :=
  B.all fun t ↦
    let mu := Benv.evalKey t.key
    mu.canInv && mu.expSafe

/-- Exact primitive `u ↦ ∫ ζ in 1..u, f ζ` on pure-exponential `ExpBall`s with `int1uSafe`. -/
def int1u (Benv : ExpEnvBall) (B : ExpBall) : ExpBall :=
  let body : ExpBall := B.map fun t ↦
    { key := t.key, c0 := t.c0.div (Benv.evalKey t.key), c1 := CBall.zero }
  let negSum := body.foldl
    (fun acc t ↦ acc.sub (t.c0.mul (Benv.evalKey t.key).exp))
    CBall.zero
  ExpBall.add body (const negSum)

/-- Guard check for exact Duhamel integration `greenSin` and `greenCos`. -/
def greenSafe (Benv : ExpEnvBall) (B : ExpBall) : Bool :=
  let lamB := Benv.ilam.mulI.neg
  let two := CBall.ofInt 2
  lamB.canInv &&
    B.all fun t ↦
      let mu := Benv.evalKey t.key
      let p := mu.add Benv.ilam
      let m := mu.sub Benv.ilam
      let pm := p.mul m
      p.canInv && m.canInv && pm.canInv &&
        (p.scaleNat 2).canInv && (m.scaleNat 2).canInv &&
        ((two.mul lamB).mul p).canInv && ((two.mul lamB).mul m).canInv

/-- Exact Duhamel sine integral `u ↦ (1 / lam) * ∫ ζ in 0..u, sin(lam*(u - ζ)) * f ζ`. -/
def greenSin (Benv : ExpEnvBall) (B : ExpBall) : ExpBall :=
  let lamB := Benv.ilam.mulI.neg
  let two := CBall.ofInt 2
  let body : ExpBall := B.map fun t ↦
    let mu := Benv.evalKey t.key
    let p := mu.add Benv.ilam
    let m := mu.sub Benv.ilam
    { key := t.key, c0 := t.c0.div (p.mul m), c1 := CBall.zero }
  let cKn := B.foldl
    (fun acc t ↦
      let p := (Benv.evalKey t.key).add Benv.ilam
      acc.add (t.c0.mulI.neg.div ((two.mul lamB).mul p)))
    CBall.zero
  let cKp := B.foldl
    (fun acc t ↦
      let m := (Benv.evalKey t.key).sub Benv.ilam
      acc.add (t.c0.mulI.div ((two.mul lamB).mul m)))
    CBall.zero
  ExpBall.add body [⟨ExpKey.knil, cKn, CBall.zero⟩, ⟨ExpKey.kil, cKp, CBall.zero⟩]

/-- Exact Duhamel cosine integral `u ↦ ∫ ζ in 0..u, cos(lam*(u - ζ)) * f ζ`. -/
def greenCos (Benv : ExpEnvBall) (B : ExpBall) : ExpBall :=
  let body : ExpBall := B.map fun t ↦
    let mu := Benv.evalKey t.key
    let p := mu.add Benv.ilam
    let m := mu.sub Benv.ilam
    { key := t.key, c0 := (t.c0.mul mu).div (p.mul m), c1 := CBall.zero }
  let cKn := B.foldl
    (fun acc t ↦
      let p := (Benv.evalKey t.key).add Benv.ilam
      acc.sub (t.c0.div (p.scaleNat 2)))
    CBall.zero
  let cKp := B.foldl
    (fun acc t ↦
      let m := (Benv.evalKey t.key).sub Benv.ilam
      acc.sub (t.c0.div (m.scaleNat 2)))
    CBall.zero
  ExpBall.add body [⟨ExpKey.knil, cKn, CBall.zero⟩, ⟨ExpKey.kil, cKp, CBall.zero⟩]

end ExpBall

/-- Input ball bundle for the verified symbolic Cosserat Hopf Landau coefficient pipeline. -/
structure HopfCBallInput where
  /-- Frequency environment `(r₁, r₂, I * λ)`. -/
  Benv : ExpEnvBall
  /-- Longitudinal stretch stiffness `kt1`. -/
  kt1 : CBall
  /-- Transverse shear stiffness `kt2`. -/
  kt2 : CBall
  /-- Longitudinal drag ratio `gt1`. -/
  gt1 : CBall
  /-- Rotational drag ratio `gt3`. -/
  gt3 : CBall
  /-- Base compression `ν = 1 - Fc / kt1`. -/
  nu : CBall
  /-- Critical follower force `Fc`. -/
  Fc : CBall
  /-- Critical Hopf frequency `ωc`. -/
  ωc : CBall
  /-- Primal transverse mode `Y`. -/
  yBall : ExpBall
  /-- Primal angular mode `Θ`. -/
  thetaBall : ExpBall
  /-- Adjoint transverse mode `ΨY`. -/
  psiYBall : ExpBall
  /-- Adjoint angular mode `ΨΘ`. -/
  psiThetaBall : ExpBall

/-- Output ball bundle produced by `HopfCBallInput.run`. -/
structure HopfCBallOutput where
  /-- Safety flag certifying all preconditions (`canInv`, `expSafe`, `allIntSafe`, `k5 = 0`). -/
  safe : Bool
  /-- Enclosure for `adjointNorm 1 gt3 ΨY ΨΘ Y Θ`. -/
  norm : CBall
  /-- Enclosure for cubic Landau coefficient `landauAlpha`. -/
  alpha : CBall
  /-- Enclosure for detuning Landau coefficient `landauBeta`. -/
  beta : CBall

/-- Computable symbolic ball evaluation of `adjointNorm`, `landauAlpha`, and `landauBeta`. -/
def HopfCBallInput.run (I : HopfCBallInput) : HopfCBallOutput :=
  let dyBall := I.yBall.deriv I.Benv
  let d2yBall := dyBall.deriv I.Benv
  let dthetaBall := I.thetaBall.deriv I.Benv
  let theta1Ball := I.thetaBall.evalAt1 I.Benv
  let h2Ball := dyBall.sub (I.thetaBall.smul I.nu)
  let thetaConjBall := I.thetaBall.conj
  let Iωcγ1 := CBall.i.mul (I.ωc.mul I.gt1)
  let rhs1 := (I.yBall.smul Iωcγ1).sub (d2yBall.smul I.kt1)
  let r0Ball := (thetaConjBall.mul rhs1).add
    ((dthetaBall.smul (I.kt2.sub I.kt1)).mul h2Ball.conj)
  let half := CBall.one.divNat 2
  let c0Tip := (half.neg.mul I.nu).mul (theta1Ball.mul theta1Ball.conj)
  let derivX0Ball := (ExpBall.const c0Tip).add ((r0Ball.int1u I.Benv).smul I.kt1.inv)
  let thetaNormSq := I.thetaBall.mul thetaConjBall
  let p0Ball := ((derivX0Ball.add (thetaConjBall.mul h2Ball)).add
    (thetaNormSq.smul (half.mul I.nu))).smul I.kt1
  let r2Ball := (I.thetaBall.mul rhs1).add
    ((dthetaBall.smul (I.kt2.sub I.kt1)).mul h2Ball)
  let lamB := I.Benv.ilam.mulI.neg
  let cosLamB := (I.Benv.ilam.exp.add I.Benv.ilam.neg.exp).divNat 2
  let cosR2 := (ExpBall.cosOneSub I.Benv).mul r2Ball
  let intCosR2 := cosR2.integrate01 I.Benv
  let cTipB := ((half.neg.mul I.nu).mul (theta1Ball.mul theta1Ball)).sub
    (I.kt1.inv.mul intCosR2)
  let x2Ball := (ExpBall.sinMul.smul (cTipB.div (lamB.mul cosLamB))).add
    ((r2Ball.greenSin I.Benv).smul I.kt1.inv)
  let derivX2Ball := (ExpBall.cosMul.smul (cTipB.div cosLamB)).add
    ((r2Ball.greenCos I.Benv).smul I.kt1.inv)
  let thetaSq := I.thetaBall.mul I.thetaBall
  let p2Ball := ((derivX2Ball.add (I.thetaBall.mul h2Ball)).add
    (thetaSq.smul (half.mul I.nu))).smul I.kt1
  let two := CBall.ofInt 2
  let ratioKt := I.kt2.div I.kt1
  let oneSubRatio := CBall.one.sub ratioKt
  let c1 := CBall.i.mul (I.ωc.mul (CBall.one.sub (ratioKt.mul I.gt1)))
  let yConjBall := I.yBall.conj
  let part1 := ((((x2Ball.smul two).mul thetaConjBall).sub (yConjBall.mul thetaSq)).add
    ((I.yBall.smul two).mul thetaNormSq)).smul c1
  let p2Plus := p2Ball.add ((I.thetaBall.mul h2Ball).smul I.kt2)
  let p0Plus := p0Ball.add ((thetaConjBall.mul h2Ball).smul I.kt2)
  let dthetaConjBall := dthetaBall.conj
  let part2 := ((dthetaConjBall.mul p2Plus).add
    ((dthetaBall.smul two).mul p0Plus.rePart)).smul oneSubRatio
  let anisoG1Ball := part1.add part2
  let cG2 := ((CBall.i.mul I.ωc).div I.kt1).mul theta1Ball
  let anisoG2Ball := (ExpBall.linear cG2).sub (dthetaBall.smul oneSubRatio)
  let muB := (I.kt2.mul I.nu).add I.Fc
  let rMuKt1 := muB.div I.kt1
  let dthSq := dthetaBall.mul dthetaBall
  let dthNormSq := dthetaBall.mul dthetaConjBall
  let t1 := thetaConjBall.mul (dthSq.sub (p2Ball.smul rMuKt1))
  let t2 := (I.thetaBall.smul two).mul (dthNormSq.sub (p0Ball.rePart.smul rMuKt1))
  let t3 := ((p2Ball.mul h2Ball.conj).add
    ((h2Ball.smul two).mul p0Ball.rePart)).smul oneSubRatio
  let anisoG3Ball := (t1.add t2).sub t3
  let anisoG4Ball := ((I.thetaBall.sub (ExpBall.const theta1Ball)).smul rMuKt1).add
    (h2Ball.smul oneSubRatio)
  let psiYConjBall := I.psiYBall.conj
  let psiThetaConjBall := I.psiThetaBall.conj
  let normIntBall := (psiYConjBall.mul I.yBall).add
    ((psiThetaConjBall.mul I.thetaBall).smul I.gt3)
  let normB := normIntBall.integrate01 I.Benv
  let alphaIntBall := (psiYConjBall.mul anisoG1Ball).add (psiThetaConjBall.mul anisoG3Ball)
  let betaIntBall := (psiYConjBall.mul anisoG2Ball).add (psiThetaConjBall.mul anisoG4Ball)
  let k5z (B : ExpBall) : Bool := B.all fun t ↦ t.key.k5 == 0
  let safe :=
    I.kt1.canInv && I.gt1.canInv && I.ωc.canInv &&
    I.Benv.ilam.expSafe && I.Benv.ilam.neg.expSafe &&
    cosLamB.canInv && (lamB.mul cosLamB).canInv &&
    k5z I.yBall && k5z I.thetaBall && k5z I.psiYBall && k5z I.psiThetaBall &&
    k5z dthetaBall && k5z h2Ball && k5z p0Ball && k5z p0Plus &&
    I.thetaBall.allExpSafe I.Benv &&
    r0Ball.int1uSafe I.Benv &&
    cosR2.allIntSafe I.Benv &&
    r2Ball.greenSafe I.Benv &&
    normIntBall.allIntSafe I.Benv &&
    normB.canInv &&
    alphaIntBall.allIntSafe I.Benv &&
    betaIntBall.allIntSafe I.Benv
  ⟨safe, normB, normB.inv.mul (alphaIntBall.integrate01 I.Benv),
    normB.inv.mul (betaIntBall.integrate01 I.Benv)⟩

end

/-! ### Section 2: Key Lemmas, Integral Operators, and Pipeline Soundness Proofs -/

public section

private theorem ExpEnv.evalKey_kr1 (E : ExpEnv) : E.evalKey ExpKey.kr1 = E.r1 := by
  rw [ExpEnv.evalKey_def, ExpKey.kr1_def]; simp

private theorem ExpEnv.evalKey_knr1 (E : ExpEnv) : E.evalKey ExpKey.knr1 = -E.r1 := by
  rw [ExpEnv.evalKey_def, ExpKey.knr1_def]; simp

private theorem ExpEnv.evalKey_kr2 (E : ExpEnv) : E.evalKey ExpKey.kr2 = E.r2 := by
  rw [ExpEnv.evalKey_def, ExpKey.kr2_def]; simp

private theorem ExpEnv.evalKey_knr2 (E : ExpEnv) : E.evalKey ExpKey.knr2 = -E.r2 := by
  rw [ExpEnv.evalKey_def, ExpKey.knr2_def]; simp

private theorem ExpEnv.evalKey_ks1 (E : ExpEnv) : E.evalKey ExpKey.ks1 = star E.r1 := by
  rw [ExpEnv.evalKey_def, ExpKey.ks1_def]; simp

private theorem ExpEnv.evalKey_kns1 (E : ExpEnv) : E.evalKey ExpKey.kns1 = -star E.r1 := by
  rw [ExpEnv.evalKey_def, ExpKey.kns1_def]; simp

private theorem ExpEnv.evalKey_ks2 (E : ExpEnv) : E.evalKey ExpKey.ks2 = star E.r2 := by
  rw [ExpEnv.evalKey_def, ExpKey.ks2_def]; simp

private theorem ExpEnv.evalKey_kns2 (E : ExpEnv) : E.evalKey ExpKey.kns2 = -star E.r2 := by
  rw [ExpEnv.evalKey_def, ExpKey.kns2_def]; simp

private theorem ExpEnv.evalKey_kil (E : ExpEnv) : E.evalKey ExpKey.kil = E.ilam := by
  rw [ExpEnv.evalKey_def, ExpKey.kil_def]; simp

private theorem ExpEnv.evalKey_knil (E : ExpEnv) : E.evalKey ExpKey.knil = -E.ilam := by
  rw [ExpEnv.evalKey_def, ExpKey.knil_def]; simp

private theorem contDiff_evalTerm' (E : ExpEnv) (t : ExpTerm ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ E.evalTerm t u) := by
  simp only [ExpEnv.evalTerm_def]
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ (u : ℂ)) := Complex.ofRealCLM.contDiff
  have hexpC : ContDiff ℂ (⊤ : ℕ∞) Complex.exp := Complex.contDiff_exp
  have hexp : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ Complex.exp (E.evalKey t.key * (u : ℂ))) :=
    (hexpC.restrict_scalars ℝ).comp ((contDiff_const (c := E.evalKey t.key)).mul hlin)
  exact ((contDiff_const (c := t.c0)).add ((contDiff_const (c := t.c1)).mul hlin)).mul hexp

private theorem contDiff_eval' (E : ExpEnv) (L : List (ExpTerm ℂ)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ E.eval L u) := by
  induction L with
  | nil =>
    rw [show (fun u ↦ E.eval [] u) = fun _ ↦ 0 from funext (E.eval_nil)]
    exact contDiff_const
  | cons t ts ih =>
    rw [show (fun u ↦ E.eval (t :: ts) u) = fun u ↦ E.evalTerm t u + E.eval ts u from
      funext (E.eval_cons t ts)]
    exact (contDiff_evalTerm' E t).add ih

private theorem integral_mul_eval_sum (E : ExpEnv) (w : ℝ → ℂ) (hw : Continuous w)
    (L : List (ExpTerm ℂ)) (a b : ℝ) :
    ∫ ζ in a..b, w ζ * E.eval L ζ =
      (L.map fun t ↦ ∫ ζ in a..b, w ζ * E.evalTerm t ζ).sum := by
  induction L with
  | nil => simp [E.eval_nil]
  | cons t ts ih =>
    have h1 : IntervalIntegrable (fun ζ ↦ w ζ * E.evalTerm t ζ) MeasureTheory.volume a b :=
      (hw.mul (contDiff_evalTerm' E t).continuous).intervalIntegrable a b
    have h2 : IntervalIntegrable (fun ζ ↦ w ζ * E.eval ts ζ) MeasureTheory.volume a b :=
      (hw.mul (contDiff_eval' E ts).continuous).intervalIntegrable a b
    rw [show (fun ζ ↦ w ζ * E.eval (t :: ts) ζ) =
        fun ζ ↦ w ζ * E.evalTerm t ζ + w ζ * E.eval ts ζ from
      funext fun ζ ↦ by simp only [E.eval_cons, mul_add]]
    rw [intervalIntegral.integral_add h1 h2, ih, List.map_cons, List.sum_cons]

private theorem PolyContains.foldl_acc_of_all {P : ExpTerm CBall → Bool}
    {fB : CBall → ExpTerm CBall → CBall} {fC : ℂ → ExpTerm ℂ → ℂ}
    (hf : ∀ {aB aC} {tB : ExpTerm CBall} {tC : ExpTerm ℂ}, P tB = true →
      aB.contains aC → (tB.key = tC.key ∧ tB.c0.contains tC.c0 ∧ tB.c1.contains tC.c1) →
      (fB aB tB).contains (fC aC tC))
    {aB : CBall} {aC : ℂ} (ha : aB.contains aC)
    {B : ExpBall} {L : List (ExpTerm ℂ)} (hBL : PolyContains B L) (hP : B.all P = true) :
    (B.foldl fB aB).contains (L.foldl fC aC) := by
  rw [polyContains_iff] at hBL
  induction hBL generalizing aB aC with
  | nil => exact ha
  | @cons b c bs cs hbc _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hP
    rw [List.foldl_cons, List.foldl_cons]
    exact ih (hf hP.1 ha hbc) hP.2

private theorem polyContains_map_pure_of_all {P : ExpTerm CBall → Bool}
    {B : ExpBall} {L : List (ExpTerm ℂ)} (hBL : PolyContains B L) (hP : B.all P = true)
    {fB : ExpTerm CBall → CBall} {fC : ExpTerm ℂ → ℂ}
    (hf : ∀ {tB : ExpTerm CBall} {tC : ExpTerm ℂ}, P tB = true →
      (tB.key = tC.key ∧ tB.c0.contains tC.c0 ∧ tB.c1.contains tC.c1) →
      (fB tB).contains (fC tC)) :
    PolyContains (B.map fun t ↦ { key := t.key, c0 := fB t, c1 := CBall.zero })
      (L.map fun t ↦ { key := t.key, c0 := fC t, c1 := (0 : ℂ) }) := by
  rw [polyContains_iff] at hBL ⊢
  induction hBL with
  | nil => exact List.Forall₂.nil
  | @cons b c bs cs hbc _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hP
    exact List.Forall₂.cons ⟨hbc.1, hf hP.1 hbc, CBall.zero_contains⟩ (ih hP.2)

private theorem foldl_add_eq_sum {α : Type*} [AddCommMonoid α] (g : ExpTerm ℂ → α)
    (L : List (ExpTerm ℂ)) (a : α) :
    L.foldl (fun acc t ↦ acc + g t) a = a + (L.map g).sum := by
  induction L generalizing a with
  | nil => simp
  | cons t ts ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]

private theorem foldl_sub_eq_neg_sum {α : Type*} [AddCommGroup α] (g : ExpTerm ℂ → α)
    (L : List (ExpTerm ℂ)) (a : α) :
    L.foldl (fun acc t ↦ acc - g t) a = a - (L.map g).sum := by
  induction L generalizing a with
  | nil => simp
  | cons t ts ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; abel

private theorem pureEncloses_of_map {E : ExpEnv} {B1 : ExpBall} {L1 : List (ExpTerm ℂ)}
    (hBL1 : PolyContains B1 L1) (hc1 : ∀ t ∈ L1, t.c1 = 0) :
    PureEncloses E B1 (E.eval L1) := by
  rw [pureEncloses_iff]
  exact ⟨L1, hBL1, hc1, fun _ ↦ rfl⟩

private theorem poly_all_prop {B : ExpBall} {L : List (ExpTerm ℂ)} (hBL : PolyContains B L)
    {P : ExpTerm CBall → Bool} {pC : ExpKey → Prop}
    (hp : ∀ t : ExpTerm CBall, P t = true → pC t.key) (hall : B.all P = true) :
    ∀ t ∈ L, pC t.key := by
  rw [polyContains_iff] at hBL
  induction hBL with
  | nil => intro _ h; simp at h
  | @cons b c bs cs hbc _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hall
    intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact hbc.1 ▸ hp b hall.1
    · exact ih hall.2 t ht

/-- Soundness of `ExpBall.fourTermBall` for primal roots `(r₁, r₂)`. -/
theorem ExpBall.fourTermBall_primal_pureEncloses (E : ExpEnv) {c1B s1B c2B s2B : CBall}
    {c1 s1 c2 s2 : ℂ} (hc1 : c1B.contains c1) (hs1 : s1B.contains s1)
    (hc2 : c2B.contains c2) (hs2 : s2B.contains s2) :
    PureEncloses E (fourTermBall ExpKey.kr1 ExpKey.knr1 ExpKey.kr2 ExpKey.knr2 c1B s1B c2B s2B)
      (fourTerm E.r1 E.r2 c1 s1 c2 s2) := by
  have h1 := smul_pureEncloses hc1
    (cosh_pureEncloses E ExpKey.kr1 ExpKey.knr1 (by rw [E.evalKey_knr1, E.evalKey_kr1]))
  have h2 := smul_pureEncloses hs1
    (sinh_pureEncloses E ExpKey.kr1 ExpKey.knr1 (by rw [E.evalKey_knr1, E.evalKey_kr1]))
  have h3 := smul_pureEncloses hc2
    (cosh_pureEncloses E ExpKey.kr2 ExpKey.knr2 (by rw [E.evalKey_knr2, E.evalKey_kr2]))
  have h4 := smul_pureEncloses hs2
    (sinh_pureEncloses E ExpKey.kr2 ExpKey.knr2 (by rw [E.evalKey_knr2, E.evalKey_kr2]))
  refine (add_pureEncloses (add_pureEncloses (add_pureEncloses h1 h2) h3) h4).congr fun u ↦ ?_
  simp only [fourTerm_def, E.evalKey_kr1, E.evalKey_kr2]

/-- Soundness of `ExpBall.fourTermBall` for conjugate roots `(star r₁, star r₂)`. -/
theorem ExpBall.fourTermBall_adjoint_pureEncloses (E : ExpEnv) {c1B s1B c2B s2B : CBall}
    {c1 s1 c2 s2 : ℂ} (hc1 : c1B.contains c1) (hs1 : s1B.contains s1)
    (hc2 : c2B.contains c2) (hs2 : s2B.contains s2) :
    PureEncloses E (fourTermBall ExpKey.ks1 ExpKey.kns1 ExpKey.ks2 ExpKey.kns2 c1B s1B c2B s2B)
      (fourTerm (star E.r1) (star E.r2) c1 s1 c2 s2) := by
  have h1 := smul_pureEncloses hc1
    (cosh_pureEncloses E ExpKey.ks1 ExpKey.kns1 (by rw [E.evalKey_kns1, E.evalKey_ks1]))
  have h2 := smul_pureEncloses hs1
    (sinh_pureEncloses E ExpKey.ks1 ExpKey.kns1 (by rw [E.evalKey_kns1, E.evalKey_ks1]))
  have h3 := smul_pureEncloses hc2
    (cosh_pureEncloses E ExpKey.ks2 ExpKey.kns2 (by rw [E.evalKey_kns2, E.evalKey_ks2]))
  have h4 := smul_pureEncloses hs2
    (sinh_pureEncloses E ExpKey.ks2 ExpKey.kns2 (by rw [E.evalKey_kns2, E.evalKey_ks2]))
  refine (add_pureEncloses (add_pureEncloses (add_pureEncloses h1 h2) h3) h4).congr fun u ↦ ?_
  simp only [fourTerm_def, E.evalKey_ks1, E.evalKey_ks2]

private theorem cmp_knil_kil : ExpKey.cmp ExpKey.knil ExpKey.kil = .lt := by decide

/-- Soundness of `ExpBall.cosMul`. -/
theorem ExpBall.cosMul_pureEncloses (E : ExpEnv) (lam : ℂ) (hil : E.ilam = Complex.I * lam) :
    PureEncloses E cosMul (fun u ↦ Complex.cos (lam * (u : ℂ))) := by
  have hhalf : (CBall.one.divNat 2).contains ((1 : ℂ) / 2) :=
    CBall.divNat_contains (d := 2) (by decide) CBall.one_contains
  have h1 := expKey_pureEncloses E ExpKey.knil hhalf
  have h2 := expKey_pureEncloses E ExpKey.kil hhalf
  have heq : cosMul =
      ExpBall.add [⟨ExpKey.knil, CBall.one.divNat 2, CBall.zero⟩]
        [⟨ExpKey.kil, CBall.one.divNat 2, CBall.zero⟩] :=
    (ExpBall.add_singleton_lt cmp_knil_kil).symm
  rw [heq]
  refine (add_pureEncloses h1 h2).congr fun u ↦ ?_
  simp only [E.evalKey_knil, E.evalKey_kil, hil, Complex.cos]
  have ha : -(Complex.I * lam) * (u : ℂ) = -(lam * (u : ℂ)) * Complex.I := by ring
  have hb : Complex.I * lam * (u : ℂ) = lam * (u : ℂ) * Complex.I := by ring
  rw [ha, hb]; ring

/-- Soundness of `ExpBall.sinMul`. -/
theorem ExpBall.sinMul_pureEncloses (E : ExpEnv) (lam : ℂ) (hil : E.ilam = Complex.I * lam) :
    PureEncloses E sinMul (fun u ↦ Complex.sin (lam * (u : ℂ))) := by
  have hhalfI : ((CBall.one.divNat 2).mulI).contains (Complex.I * ((1 : ℂ) / 2)) :=
    CBall.mulI_contains (CBall.divNat_contains (d := 2) (by decide) CBall.one_contains)
  have h1 := expKey_pureEncloses E ExpKey.knil hhalfI
  have h2 := expKey_pureEncloses E ExpKey.kil (CBall.neg_contains hhalfI)
  have heq : sinMul =
      ExpBall.add [⟨ExpKey.knil, (CBall.one.divNat 2).mulI, CBall.zero⟩]
        [⟨ExpKey.kil, (CBall.one.divNat 2).mulI.neg, CBall.zero⟩] :=
    (ExpBall.add_singleton_lt cmp_knil_kil).symm
  rw [heq]
  refine (add_pureEncloses h1 h2).congr fun u ↦ ?_
  simp only [E.evalKey_knil, E.evalKey_kil, hil, Complex.sin]
  have ha : -(Complex.I * lam) * (u : ℂ) = -(lam * (u : ℂ)) * Complex.I := by ring
  have hb : Complex.I * lam * (u : ℂ) = lam * (u : ℂ) * Complex.I := by ring
  rw [ha, hb]; ring

/-- Soundness of `ExpBall.cosOneSub`. -/
theorem ExpBall.cosOneSub_pureEncloses {E : ExpEnv} {Benv : ExpEnvBall} (hBE : Benv.contains E)
    (lam : ℂ) (hil : E.ilam = Complex.I * lam)
    (hs1 : Benv.ilam.expSafe = true) (hs2 : Benv.ilam.neg.expSafe = true) :
    PureEncloses E (cosOneSub Benv) (fun ζ ↦ Complex.cos (lam * ((1 : ℂ) - (ζ : ℂ)))) := by
  have hBEil : Benv.ilam.contains E.ilam := ((ExpEnvBall.contains_iff Benv E).mp hBE).2.2
  have hhalf : (CBall.one.divNat 2).contains ((1 : ℂ) / 2) :=
    CBall.divNat_contains (d := 2) (by decide) CBall.one_contains
  have hexp1 : Benv.ilam.exp.contains (Complex.exp E.ilam) :=
    CBall.exp_contains_of_expSafe hs1 hBEil
  have hexp2 : Benv.ilam.neg.exp.contains (Complex.exp (-E.ilam)) :=
    CBall.exp_contains_of_expSafe hs2 (CBall.neg_contains hBEil)
  have h1 := expKey_pureEncloses E ExpKey.knil (CBall.mul_contains hhalf hexp1)
  have h2 := expKey_pureEncloses E ExpKey.kil (CBall.mul_contains hhalf hexp2)
  have heq : cosOneSub Benv =
      ExpBall.add [⟨ExpKey.knil, (CBall.one.divNat 2).mul Benv.ilam.exp, CBall.zero⟩]
        [⟨ExpKey.kil, (CBall.one.divNat 2).mul Benv.ilam.neg.exp, CBall.zero⟩] :=
    (ExpBall.add_singleton_lt cmp_knil_kil).symm
  rw [heq]
  refine (add_pureEncloses h1 h2).congr fun ζ ↦ ?_
  have ha : lam * ((1 : ℂ) - (ζ : ℂ)) * Complex.I =
      E.ilam + E.evalKey ExpKey.knil * (ζ : ℂ) := by
    rw [E.evalKey_knil, hil]; ring
  have hc : -(lam * ((1 : ℂ) - (ζ : ℂ))) * Complex.I =
      -E.ilam + E.evalKey ExpKey.kil * (ζ : ℂ) := by
    rw [E.evalKey_kil, hil]; ring
  rw [Complex.cos]; simp only [ha, hc, Complex.exp_add]; ring

private theorem integral_exp_1u {μ : ℂ} (hμ : μ ≠ 0) (c0 : ℂ) (u : ℝ) :
    ∫ ζ in (1 : ℝ)..u, c0 * Complex.exp (μ * (ζ : ℂ)) =
      (c0 / μ) * Complex.exp (μ * (u : ℂ)) - (c0 / μ) * Complex.exp μ := by
  have hd : ∀ ζ ∈ Set.uIcc (1 : ℝ) u,
      HasDerivAt (fun s : ℝ ↦ (c0 / μ) * Complex.exp (μ * (s : ℂ)))
        (c0 * Complex.exp (μ * (ζ : ℂ))) ζ := fun ζ _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ μ * (s : ℂ)) μ ζ := by
      simpa using (hasDerivAt_id ζ).ofReal_comp.const_mul μ
    refine (((Complex.hasDerivAt_exp _).comp ζ hlin).const_mul (c0 / μ)).congr_deriv ?_
    field_simp [hμ]
  have hint : IntervalIntegrable (fun ζ : ℝ ↦ c0 * Complex.exp (μ * (ζ : ℂ)))
      MeasureTheory.volume 1 u := by
    have : Continuous (fun ζ : ℝ ↦ c0 * Complex.exp (μ * (ζ : ℂ))) := by fun_prop
    exact this.intervalIntegrable 1 u
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp only [Complex.ofReal_one, mul_one]

/-- Soundness of `ExpBall.int1u`. -/
theorem ExpBall.int1u_pureEncloses {E : ExpEnv} {Benv : ExpEnvBall} (hBE : Benv.contains E)
    {B : ExpBall} {f : ℝ → ℂ} (h : PureEncloses E B f) (hsafe : B.int1uSafe Benv = true) :
    PureEncloses E (B.int1u Benv) (fun u ↦ ∫ ζ in (1 : ℝ)..u, f ζ) := by
  rw [pureEncloses_iff] at h
  rcases h with ⟨L, hBL, hc1, hf⟩
  let bodyB : ExpBall := B.map fun t ↦
    { key := t.key, c0 := t.c0.div (Benv.evalKey t.key), c1 := CBall.zero }
  let bodyL : List (ExpTerm ℂ) := L.map fun t ↦
    { key := t.key, c0 := t.c0 / E.evalKey t.key, c1 := (0 : ℂ) }
  have hsafe' : B.all (fun t ↦ (Benv.evalKey t.key).canInv && (Benv.evalKey t.key).expSafe) =
      true := hsafe
  have hbody_c : PolyContains bodyB bodyL := by
    refine polyContains_map_pure_of_all hBL hsafe' fun {tB tC} hP ht ↦ ?_
    simp only [Bool.and_eq_true] at hP
    rw [← ht.1]
    exact CBall.div_contains hP.1 ht.2.1 (ExpEnvBall.evalKey_contains hBE tB.key)
  have hbody_c1 : ∀ t ∈ bodyL, t.c1 = 0 := by
    intro t ht; simp only [bodyL, List.mem_map] at ht
    rcases ht with ⟨s, _, rfl⟩; rfl
  have hbody_pe : PureEncloses E bodyB (E.eval bodyL) := pureEncloses_of_map hbody_c hbody_c1
  have hbody_safe : bodyB.all (fun t ↦ (Benv.evalKey t.key).expSafe) = true := by
    rw [List.all_eq_true] at hsafe' ⊢
    intro t ht
    simp only [bodyB, List.mem_map] at ht
    rcases ht with ⟨s, hs, rfl⟩
    exact ((Bool.and_eq_true _ _).mp (hsafe' s hs)).2
  have hneg_c : (bodyB.foldl (fun acc t ↦ acc.sub (t.c0.mul (Benv.evalKey t.key).exp))
      CBall.zero).contains
      (bodyL.foldl (fun acc t ↦ acc - t.c0 * Complex.exp (E.evalKey t.key)) 0) :=
    PolyContains.foldl_acc_of_all
      (hf := fun {aB aC tB tC} hP ha ht ↦ by
        have hmu : (Benv.evalKey tB.key).contains (E.evalKey tC.key) := by
          rw [ht.1]; exact ExpEnvBall.evalKey_contains hBE tC.key
        have hexp := CBall.exp_contains_of_expSafe hP hmu
        exact CBall.sub_contains ha (CBall.mul_contains ht.2.1 hexp))
      CBall.zero_contains hbody_c hbody_safe
  have hmu_ne_L : ∀ t ∈ L, E.evalKey t.key ≠ 0 :=
    poly_all_prop (pC := fun k ↦ E.evalKey k ≠ 0) hBL (fun t hk ↦ by
      simp only [Bool.and_eq_true] at hk
      exact CBall.neZero_spec (CBall.neZero_of_canInv hk.1)
        (ExpEnvBall.evalKey_contains hBE t.key))
      hsafe'
  refine (add_pureEncloses hbody_pe (const_pureEncloses E hneg_c)).congr fun u ↦ ?_
  have hsum := integral_mul_eval_sum E (fun _ ↦ 1) continuous_const L 1 u
  simp only [one_mul] at hsum
  rw [funext hf, hsum, foldl_sub_eq_neg_sum, zero_sub]
  have hmap_eq : (L.map fun t ↦ ∫ ζ in (1 : ℝ)..u, E.evalTerm t ζ) =
      L.map fun t ↦ E.evalTerm ⟨t.key, t.c0 / E.evalKey t.key, 0⟩ u -
        (t.c0 / E.evalKey t.key) * Complex.exp (E.evalKey t.key) := by
    refine List.map_congr_left fun t ht ↦ ?_
    simp only [ExpEnv.evalTerm_def, hc1 t ht, zero_mul, add_zero]
    exact integral_exp_1u (hmu_ne_L t ht) t.c0 u
  rw [hmap_eq]
  clear hBL hsafe' hbody_c hbody_c1 hbody_pe hbody_safe hneg_c hmu_ne_L hsum hmap_eq hf hc1
  induction L with
  | nil => simp [bodyL, ExpEnv.eval_nil]
  | cons t ts ih =>
    simp only [bodyL, List.map_cons, List.sum_cons, ExpEnv.eval_cons, ExpEnv.evalTerm_def] at ih ⊢
    linear_combination ih

private theorem integral_sin_sub_exp {lam μ : ℂ} (hlam : lam ≠ 0)
    (hp : μ + Complex.I * lam ≠ 0) (hm : μ - Complex.I * lam ≠ 0) (c0 : ℂ) (u : ℝ) :
    (1 / lam) * ∫ ζ in (0 : ℝ)..u,
        Complex.sin (lam * ((u : ℂ) - (ζ : ℂ))) * (c0 * Complex.exp (μ * (ζ : ℂ))) =
      (c0 / ((μ + Complex.I * lam) * (μ - Complex.I * lam))) * Complex.exp (μ * (u : ℂ)) +
        (-(Complex.I * c0) / ((2 * lam) * (μ + Complex.I * lam))) *
          Complex.exp (-(Complex.I * lam) * (u : ℂ)) +
        (Complex.I * c0 / ((2 * lam) * (μ - Complex.I * lam))) *
          Complex.exp ((Complex.I * lam) * (u : ℂ)) := by
  set pm := (μ + Complex.I * lam) * (μ - Complex.I * lam)
  have hpm : pm ≠ 0 := mul_ne_zero hp hm
  have hpm_eq : μ ^ 2 + lam ^ 2 = pm := by simp only [pm]; ring_nf; rw [Complex.I_sq]; ring
  let a : ℂ := lam / pm
  let b : ℂ := μ / pm
  let F : ℝ → ℂ := fun ζ ↦ c0 * Complex.exp (μ * (ζ : ℂ)) *
    (a * Complex.cos (lam * ((u : ℂ) - (ζ : ℂ))) + b * Complex.sin (lam * ((u : ℂ) - (ζ : ℂ))))
  have hd : ∀ ζ ∈ Set.uIcc (0 : ℝ) u, HasDerivAt F
      (Complex.sin (lam * ((u : ℂ) - (ζ : ℂ))) * (c0 * Complex.exp (μ * (ζ : ℂ)))) ζ :=
    fun ζ _ ↦ by
      have harg : HasDerivAt (fun s : ℝ ↦ lam * ((u : ℂ) - (s : ℂ))) (-lam) ζ := by
        simpa using (((hasDerivAt_id ζ).ofReal_comp.const_sub (u : ℂ)).const_mul lam)
      have hexp : HasDerivAt (fun s : ℝ ↦ c0 * Complex.exp (μ * (s : ℂ)))
          (c0 * (Complex.exp (μ * (ζ : ℂ)) * μ)) ζ :=
        ((Complex.hasDerivAt_exp _).comp ζ
          (by simpa using (hasDerivAt_id ζ).ofReal_comp.const_mul μ)).const_mul c0
      have htrig : HasDerivAt (fun s : ℝ ↦
          a * Complex.cos (lam * ((u : ℂ) - (s : ℂ))) +
            b * Complex.sin (lam * ((u : ℂ) - (s : ℂ))))
          (a * (-Complex.sin (lam * ((u : ℂ) - (ζ : ℂ))) * (-lam)) +
            b * (Complex.cos (lam * ((u : ℂ) - (ζ : ℂ))) * (-lam))) ζ :=
        (((Complex.hasDerivAt_cos _).comp ζ harg).const_mul a).add
          (((Complex.hasDerivAt_sin _).comp ζ harg).const_mul b)
      refine (hexp.mul htrig).congr_deriv ?_
      have hc1 : μ * a - lam * b = 0 := by simp only [a, b]; field_simp [hpm]; ring
      have hc2 : μ * b + lam * a = 1 := by
        simp only [a, b]; field_simp [hpm]; exact hpm_eq
      linear_combination
        c0 * Complex.exp (μ * (ζ : ℂ)) * Complex.cos (lam * ((u : ℂ) - (ζ : ℂ))) * hc1 +
        c0 * Complex.exp (μ * (ζ : ℂ)) * Complex.sin (lam * ((u : ℂ) - (ζ : ℂ))) * hc2
  have hint : IntervalIntegrable (fun ζ : ℝ ↦
      Complex.sin (lam * ((u : ℂ) - (ζ : ℂ))) * (c0 * Complex.exp (μ * (ζ : ℂ))))
      MeasureTheory.volume 0 u := by
    have : Continuous (fun ζ : ℝ ↦
        Complex.sin (lam * ((u : ℂ) - (ζ : ℂ))) * (c0 * Complex.exp (μ * (ζ : ℂ)))) := by fun_prop
    exact this.intervalIntegrable 0 u
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp only [F, sub_self, mul_zero, Complex.cos_zero, Complex.sin_zero, mul_one, add_zero,
    Complex.ofReal_zero, sub_zero, Complex.exp_zero]
  rw [Complex.cos, Complex.sin]
  have ha1 : lam * (u : ℂ) * Complex.I = (Complex.I * lam) * (u : ℂ) := by ring
  have ha2 : -(lam * (u : ℂ)) * Complex.I = -(Complex.I * lam) * (u : ℂ) := by ring
  simp only [ha1, ha2]
  dsimp only [a, b]
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  have hK : 2 * lam * pm ≠ 0 := mul_ne_zero (mul_ne_zero h2 hlam) hpm
  apply mul_left_cancel₀ hK
  have htL : (2 * lam * pm) * ((1 / lam) * (c0 * Complex.exp (μ * (u : ℂ)) * (lam / pm) -
      c0 * (lam / pm * ((Complex.exp (Complex.I * lam * (u : ℂ)) +
        Complex.exp (-(Complex.I * lam) * (u : ℂ))) / 2) +
        μ / pm * ((Complex.exp (-(Complex.I * lam) * (u : ℂ)) -
        Complex.exp (Complex.I * lam * (u : ℂ))) * Complex.I / 2)))) =
      2 * lam * c0 * Complex.exp (μ * (u : ℂ)) -
        lam * c0 * (Complex.exp (Complex.I * lam * (u : ℂ)) +
          Complex.exp (-(Complex.I * lam) * (u : ℂ))) -
        μ * Complex.I * c0 * (Complex.exp (-(Complex.I * lam) * (u : ℂ)) -
          Complex.exp (Complex.I * lam * (u : ℂ))) := by
    have hp1 : lam / pm * pm = lam := div_mul_cancel₀ lam hpm
    have hp2 : μ / pm * pm = μ := div_mul_cancel₀ μ hpm
    calc (2 * lam * pm) * ((1 / lam) * (c0 * Complex.exp (μ * (u : ℂ)) * (lam / pm) -
          c0 * (lam / pm * ((Complex.exp (Complex.I * lam * (u : ℂ)) +
            Complex.exp (-(Complex.I * lam) * (u : ℂ))) / 2) +
            μ / pm * ((Complex.exp (-(Complex.I * lam) * (u : ℂ)) -
            Complex.exp (Complex.I * lam * (u : ℂ))) * Complex.I / 2))))
      _ = (2 * (lam * (1 / lam))) * (c0 * Complex.exp (μ * (u : ℂ)) * (lam / pm * pm) -
            c0 * ((lam / pm * pm) * ((Complex.exp (Complex.I * lam * (u : ℂ)) +
              Complex.exp (-(Complex.I * lam) * (u : ℂ))) / 2) +
              (μ / pm * pm) * ((Complex.exp (-(Complex.I * lam) * (u : ℂ)) -
              Complex.exp (Complex.I * lam * (u : ℂ))) * Complex.I / 2))) := by ring
      _ = 2 * (c0 * Complex.exp (μ * (u : ℂ)) * lam -
            c0 * (lam * ((Complex.exp (Complex.I * lam * (u : ℂ)) +
              Complex.exp (-(Complex.I * lam) * (u : ℂ))) / 2) +
              μ * ((Complex.exp (-(Complex.I * lam) * (u : ℂ)) -
              Complex.exp (Complex.I * lam * (u : ℂ))) * Complex.I / 2))) := by
          rw [mul_one_div_cancel hlam, mul_one, hp1, hp2]
      _ = _ := by ring
  have htR1 : (2 * lam * pm) * ((c0 / pm) * Complex.exp (μ * (u : ℂ))) =
      2 * lam * c0 * Complex.exp (μ * (u : ℂ)) := by
    calc (2 * lam * pm) * ((c0 / pm) * Complex.exp (μ * (u : ℂ)))
      _ = 2 * lam * ((c0 / pm) * pm) * Complex.exp (μ * (u : ℂ)) := by ring
      _ = 2 * lam * c0 * Complex.exp (μ * (u : ℂ)) := by rw [div_mul_cancel₀ c0 hpm]
  have htR2 : (2 * lam * pm) * ((-(Complex.I * c0) / ((2 * lam) * (μ + Complex.I * lam))) *
      Complex.exp (-(Complex.I * lam) * (u : ℂ))) =
      -(Complex.I * c0) * (μ - Complex.I * lam) * Complex.exp (-(Complex.I * lam) * (u : ℂ)) := by
    have hden : 2 * lam * (μ + Complex.I * lam) ≠ 0 := mul_ne_zero (mul_ne_zero h2 hlam) hp
    dsimp only [pm]
    calc (2 * lam * ((μ + Complex.I * lam) * (μ - Complex.I * lam))) *
          ((-(Complex.I * c0) / (2 * lam * (μ + Complex.I * lam))) *
            Complex.exp (-(Complex.I * lam) * (u : ℂ)))
      _ = (-(Complex.I * c0) / (2 * lam * (μ + Complex.I * lam)) *
            (2 * lam * (μ + Complex.I * lam))) * (μ - Complex.I * lam) *
            Complex.exp (-(Complex.I * lam) * (u : ℂ)) := by ring
      _ = -(Complex.I * c0) * (μ - Complex.I * lam) *
            Complex.exp (-(Complex.I * lam) * (u : ℂ)) := by
          rw [div_mul_cancel₀ _ hden]
  have htR3 : (2 * lam * pm) * ((Complex.I * c0 / ((2 * lam) * (μ - Complex.I * lam))) *
      Complex.exp ((Complex.I * lam) * (u : ℂ))) =
      (Complex.I * c0) * (μ + Complex.I * lam) * Complex.exp ((Complex.I * lam) * (u : ℂ)) := by
    have hden : 2 * lam * (μ - Complex.I * lam) ≠ 0 := mul_ne_zero (mul_ne_zero h2 hlam) hm
    dsimp only [pm]
    calc (2 * lam * ((μ + Complex.I * lam) * (μ - Complex.I * lam))) *
          ((Complex.I * c0 / (2 * lam * (μ - Complex.I * lam))) *
            Complex.exp ((Complex.I * lam) * (u : ℂ)))
      _ = (Complex.I * c0 / (2 * lam * (μ - Complex.I * lam)) *
            (2 * lam * (μ - Complex.I * lam))) * (μ + Complex.I * lam) *
            Complex.exp ((Complex.I * lam) * (u : ℂ)) := by ring
      _ = (Complex.I * c0) * (μ + Complex.I * lam) *
            Complex.exp ((Complex.I * lam) * (u : ℂ)) := by
          rw [div_mul_cancel₀ _ hden]
  rw [htL, mul_add (2 * lam * pm), mul_add (2 * lam * pm), htR1, htR2, htR3]
  linear_combination
    -lam * c0 * (Complex.exp (-(Complex.I * lam) * (u : ℂ)) +
      Complex.exp ((Complex.I * lam) * (u : ℂ))) * Complex.I_sq

private theorem integral_cos_sub_exp {lam μ : ℂ} (hp : μ + Complex.I * lam ≠ 0)
    (hm : μ - Complex.I * lam ≠ 0) (c0 : ℂ) (u : ℝ) :
    ∫ ζ in (0 : ℝ)..u,
        Complex.cos (lam * ((u : ℂ) - (ζ : ℂ))) * (c0 * Complex.exp (μ * (ζ : ℂ))) =
      (c0 * μ / ((μ + Complex.I * lam) * (μ - Complex.I * lam))) * Complex.exp (μ * (u : ℂ)) +
        (-(c0 / (2 * (μ + Complex.I * lam)))) * Complex.exp (-(Complex.I * lam) * (u : ℂ)) +
        (-(c0 / (2 * (μ - Complex.I * lam)))) * Complex.exp ((Complex.I * lam) * (u : ℂ)) := by
  set pm := (μ + Complex.I * lam) * (μ - Complex.I * lam)
  have hpm : pm ≠ 0 := mul_ne_zero hp hm
  have hpm_eq : μ ^ 2 + lam ^ 2 = pm := by simp only [pm]; ring_nf; rw [Complex.I_sq]; ring
  let a : ℂ := μ / pm
  let b : ℂ := -lam / pm
  let F : ℝ → ℂ := fun ζ ↦ c0 * Complex.exp (μ * (ζ : ℂ)) *
    (a * Complex.cos (lam * ((u : ℂ) - (ζ : ℂ))) + b * Complex.sin (lam * ((u : ℂ) - (ζ : ℂ))))
  have hd : ∀ ζ ∈ Set.uIcc (0 : ℝ) u, HasDerivAt F
      (Complex.cos (lam * ((u : ℂ) - (ζ : ℂ))) * (c0 * Complex.exp (μ * (ζ : ℂ)))) ζ :=
    fun ζ _ ↦ by
      have harg : HasDerivAt (fun s : ℝ ↦ lam * ((u : ℂ) - (s : ℂ))) (-lam) ζ := by
        simpa using (((hasDerivAt_id ζ).ofReal_comp.const_sub (u : ℂ)).const_mul lam)
      have hexp : HasDerivAt (fun s : ℝ ↦ c0 * Complex.exp (μ * (s : ℂ)))
          (c0 * (Complex.exp (μ * (ζ : ℂ)) * μ)) ζ :=
        ((Complex.hasDerivAt_exp _).comp ζ
          (by simpa using (hasDerivAt_id ζ).ofReal_comp.const_mul μ)).const_mul c0
      have htrig : HasDerivAt (fun s : ℝ ↦
          a * Complex.cos (lam * ((u : ℂ) - (s : ℂ))) +
            b * Complex.sin (lam * ((u : ℂ) - (s : ℂ))))
          (a * (-Complex.sin (lam * ((u : ℂ) - (ζ : ℂ))) * (-lam)) +
            b * (Complex.cos (lam * ((u : ℂ) - (ζ : ℂ))) * (-lam))) ζ :=
        (((Complex.hasDerivAt_cos _).comp ζ harg).const_mul a).add
          (((Complex.hasDerivAt_sin _).comp ζ harg).const_mul b)
      refine (hexp.mul htrig).congr_deriv ?_
      have hc1 : μ * a - lam * b = 1 := by
        simp only [a, b]; field_simp [hpm]; linear_combination hpm_eq
      have hc2 : μ * b + lam * a = 0 := by simp only [a, b]; field_simp [hpm]; ring
      linear_combination
        c0 * Complex.exp (μ * (ζ : ℂ)) * Complex.cos (lam * ((u : ℂ) - (ζ : ℂ))) * hc1 +
        c0 * Complex.exp (μ * (ζ : ℂ)) * Complex.sin (lam * ((u : ℂ) - (ζ : ℂ))) * hc2
  have hint : IntervalIntegrable (fun ζ : ℝ ↦
      Complex.cos (lam * ((u : ℂ) - (ζ : ℂ))) * (c0 * Complex.exp (μ * (ζ : ℂ))))
      MeasureTheory.volume 0 u := by
    have : Continuous (fun ζ : ℝ ↦
        Complex.cos (lam * ((u : ℂ) - (ζ : ℂ))) * (c0 * Complex.exp (μ * (ζ : ℂ)))) := by fun_prop
    exact this.intervalIntegrable 0 u
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp only [F, sub_self, mul_zero, Complex.cos_zero, Complex.sin_zero, mul_one, add_zero,
    Complex.ofReal_zero, sub_zero, Complex.exp_zero]
  rw [Complex.cos, Complex.sin]
  have ha1 : lam * (u : ℂ) * Complex.I = (Complex.I * lam) * (u : ℂ) := by ring
  have ha2 : -(lam * (u : ℂ)) * Complex.I = -(Complex.I * lam) * (u : ℂ) := by ring
  simp only [ha1, ha2]
  dsimp only [a, b, pm]
  have hp' : lam * Complex.I + μ ≠ 0 := fun h ↦ hp (by linear_combination h)
  have hm' : -(lam * Complex.I) + μ ≠ 0 := fun h ↦ hm (by linear_combination h)
  field_simp [hp, hm, hp', hm', Complex.I_ne_zero]
  ring_nf

private theorem greenSafe_term_ne {E : ExpEnv} {Benv : ExpEnvBall} (hBE : Benv.contains E)
    (lam : ℂ) (hil : E.ilam = Complex.I * lam)
    {B : ExpBall} {L : List (ExpTerm ℂ)} (hBL : PolyContains B L)
    (hsafe : B.greenSafe Benv = true) :
    lam ≠ 0 ∧ ∀ t ∈ L,
      E.evalKey t.key + Complex.I * lam ≠ 0 ∧ E.evalKey t.key - Complex.I * lam ≠ 0 := by
  have hBEil : Benv.ilam.contains E.ilam := ((ExpEnvBall.contains_iff Benv E).mp hBE).2.2
  simp only [ExpBall.greenSafe, Bool.and_eq_true] at hsafe
  have hlamB : Benv.ilam.mulI.neg.contains lam := by
    have h := CBall.neg_contains (CBall.mulI_contains hBEil)
    rwa [hil, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg] at h
  have hlam_ne : lam ≠ 0 := CBall.neZero_spec (CBall.neZero_of_canInv hsafe.1) hlamB
  refine ⟨hlam_ne, poly_all_prop
    (pC := fun k ↦ E.evalKey k + Complex.I * lam ≠ 0 ∧ E.evalKey k - Complex.I * lam ≠ 0)
    hBL (fun t hk ↦ ?_) hsafe.2⟩
  simp only [Bool.and_eq_true] at hk
  have hk_c := ExpEnvBall.evalKey_contains hBE t.key
  have hp_c := CBall.add_contains hk_c hBEil
  have hm_c := CBall.sub_contains hk_c hBEil
  rw [hil] at hp_c hm_c
  exact ⟨CBall.neZero_spec (CBall.neZero_of_canInv hk.1.1.1.1.1.1) hp_c,
    CBall.neZero_spec (CBall.neZero_of_canInv hk.1.1.1.1.1.2) hm_c⟩

/-- Soundness of `ExpBall.greenSin`. -/
theorem ExpBall.greenSin_pureEncloses {E : ExpEnv} {Benv : ExpEnvBall} (hBE : Benv.contains E)
    (lam : ℂ) (hil : E.ilam = Complex.I * lam)
    {B : ExpBall} {f : ℝ → ℂ} (h : PureEncloses E B f) (hsafe : B.greenSafe Benv = true) :
    PureEncloses E (B.greenSin Benv)
      (fun u ↦ (1 / lam) * ∫ ζ in (0 : ℝ)..u, Complex.sin (lam * ((u : ℂ) - (ζ : ℂ))) * f ζ) := by
  rw [pureEncloses_iff] at h
  rcases h with ⟨L, hBL, hc1, hf⟩
  have hBEil : Benv.ilam.contains E.ilam := ((ExpEnvBall.contains_iff Benv E).mp hBE).2.2
  obtain ⟨hlam_ne, hpm_ne⟩ := greenSafe_term_ne hBE lam hil hBL hsafe
  simp only [greenSafe, Bool.and_eq_true] at hsafe
  have hlamB : Benv.ilam.mulI.neg.contains lam := by
    have h := CBall.neg_contains (CBall.mulI_contains hBEil)
    rwa [hil, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg] at h
  have htwo : (CBall.ofInt 2).contains (2 : ℂ) := CBall.ofInt_contains 2
  have h2lam : ((CBall.ofInt 2).mul Benv.ilam.mulI.neg).contains (2 * lam) :=
    CBall.mul_contains htwo hlamB
  let bodyB : ExpBall := B.map fun t ↦
    { key := t.key,
      c0 := t.c0.div
        (((Benv.evalKey t.key).add Benv.ilam).mul ((Benv.evalKey t.key).sub Benv.ilam)),
      c1 := CBall.zero }
  let bodyL : List (ExpTerm ℂ) := L.map fun t ↦
    { key := t.key,
      c0 := t.c0 / ((E.evalKey t.key + E.ilam) * (E.evalKey t.key - E.ilam)),
      c1 := (0 : ℂ) }
  have hbody_c : PolyContains bodyB bodyL := by
    refine polyContains_map_pure_of_all hBL hsafe.2 fun {tB tC} hP ht ↦ ?_
    simp only [Bool.and_eq_true] at hP
    rw [← ht.1]
    have hmu := ExpEnvBall.evalKey_contains hBE tB.key
    exact CBall.div_contains hP.1.1.1.1.2 ht.2.1
      (CBall.mul_contains (CBall.add_contains hmu hBEil) (CBall.sub_contains hmu hBEil))
  have hbody_pe : PureEncloses E bodyB (E.eval bodyL) :=
    pureEncloses_of_map hbody_c fun t ht ↦ by
      simp only [bodyL, List.mem_map] at ht; rcases ht with ⟨s, _, rfl⟩; rfl
  have hcKn : (B.foldl (fun acc t ↦ acc.add (t.c0.mulI.neg.div
      (((CBall.ofInt 2).mul Benv.ilam.mulI.neg).mul ((Benv.evalKey t.key).add Benv.ilam))))
      CBall.zero).contains (L.foldl (fun acc t ↦
      acc + -(Complex.I * t.c0) / ((2 * lam) * (E.evalKey t.key + E.ilam))) 0) :=
    PolyContains.foldl_acc_of_all
      (hf := fun {aB aC tB tC} hP ha ht ↦ by
        simp only [Bool.and_eq_true] at hP
        have hmu : (Benv.evalKey tB.key).contains (E.evalKey tC.key) := by
          rw [ht.1]; exact ExpEnvBall.evalKey_contains hBE tC.key
        exact CBall.add_contains ha (CBall.div_contains hP.1.2
          (CBall.neg_contains (CBall.mulI_contains ht.2.1))
          (CBall.mul_contains h2lam (CBall.add_contains hmu hBEil))))
      CBall.zero_contains hBL hsafe.2
  have hcKp : (B.foldl (fun acc t ↦ acc.add (t.c0.mulI.div
      (((CBall.ofInt 2).mul Benv.ilam.mulI.neg).mul ((Benv.evalKey t.key).sub Benv.ilam))))
      CBall.zero).contains (L.foldl (fun acc t ↦
      acc + (Complex.I * t.c0) / ((2 * lam) * (E.evalKey t.key - E.ilam))) 0) :=
    PolyContains.foldl_acc_of_all
      (hf := fun {aB aC tB tC} hP ha ht ↦ by
        simp only [Bool.and_eq_true] at hP
        have hmu : (Benv.evalKey tB.key).contains (E.evalKey tC.key) := by
          rw [ht.1]; exact ExpEnvBall.evalKey_contains hBE tC.key
        exact CBall.add_contains ha (CBall.div_contains hP.2
          (CBall.mulI_contains ht.2.1)
          (CBall.mul_contains h2lam (CBall.sub_contains hmu hBEil))))
      CBall.zero_contains hBL hsafe.2
  let sKnB := B.foldl (fun acc t ↦ acc.add (t.c0.mulI.neg.div
      (((CBall.ofInt 2).mul Benv.ilam.mulI.neg).mul ((Benv.evalKey t.key).add Benv.ilam))))
      CBall.zero
  let sKpB := B.foldl (fun acc t ↦ acc.add (t.c0.mulI.div
      (((CBall.ofInt 2).mul Benv.ilam.mulI.neg).mul ((Benv.evalKey t.key).sub Benv.ilam))))
      CBall.zero
  have htail : PureEncloses E [⟨ExpKey.knil, sKnB, CBall.zero⟩, ⟨ExpKey.kil, sKpB, CBall.zero⟩]
      (fun u ↦ (L.foldl (fun acc t ↦
          acc + -(Complex.I * t.c0) / ((2 * lam) * (E.evalKey t.key + E.ilam))) 0) *
          Complex.exp (E.evalKey ExpKey.knil * (u : ℂ)) +
        (L.foldl (fun acc t ↦
          acc + (Complex.I * t.c0) / ((2 * lam) * (E.evalKey t.key - E.ilam))) 0) *
          Complex.exp (E.evalKey ExpKey.kil * (u : ℂ))) := by
    have heq : ([⟨ExpKey.knil, sKnB, CBall.zero⟩, ⟨ExpKey.kil, sKpB, CBall.zero⟩] : ExpBall) =
        ExpBall.add [⟨ExpKey.knil, sKnB, CBall.zero⟩] [⟨ExpKey.kil, sKpB, CBall.zero⟩] :=
      (ExpBall.add_singleton_lt cmp_knil_kil).symm
    rw [heq]
    exact add_pureEncloses (expKey_pureEncloses E ExpKey.knil hcKn)
      (expKey_pureEncloses E ExpKey.kil hcKp)
  refine (add_pureEncloses hbody_pe htail).congr fun u ↦ ?_
  have hw : Continuous fun ζ : ℝ ↦ Complex.sin (lam * ((u : ℂ) - (ζ : ℂ))) := by fun_prop
  have hsum := integral_mul_eval_sum E (fun ζ ↦ Complex.sin (lam * ((u : ℂ) - (ζ : ℂ)))) hw L 0 u
  have hdist : (1 / lam) * (L.map fun t ↦ ∫ ζ in (0 : ℝ)..u,
        Complex.sin (lam * ((u : ℂ) - (ζ : ℂ))) * E.evalTerm t ζ).sum =
      (L.map fun t ↦ (1 / lam) * ∫ ζ in (0 : ℝ)..u,
        Complex.sin (lam * ((u : ℂ) - (ζ : ℂ))) * E.evalTerm t ζ).sum := by
    clear hsum hf htail hbody_pe hbody_c hcKn hcKp hsafe hBL hc1 hpm_ne
    induction L with
    | nil => simp
    | cons t ts ih => simp only [List.map_cons, List.sum_cons, mul_add]; rw [ih]
  rw [funext hf, hsum, hdist, foldl_add_eq_sum, foldl_add_eq_sum, zero_add, zero_add,
    E.evalKey_knil, E.evalKey_kil, hil]
  have hmap_eq : (L.map fun t ↦ (1 / lam) * ∫ ζ in (0 : ℝ)..u,
        Complex.sin (lam * ((u : ℂ) - (ζ : ℂ))) * E.evalTerm t ζ) =
      L.map fun t ↦ E.evalTerm ⟨t.key, t.c0 / ((E.evalKey t.key + Complex.I * lam) *
          (E.evalKey t.key - Complex.I * lam)), 0⟩ u +
        (-(Complex.I * t.c0) / ((2 * lam) * (E.evalKey t.key + Complex.I * lam))) *
          Complex.exp (-(Complex.I * lam) * (u : ℂ)) +
        (Complex.I * t.c0 / ((2 * lam) * (E.evalKey t.key - Complex.I * lam))) *
          Complex.exp ((Complex.I * lam) * (u : ℂ)) := by
    refine List.map_congr_left fun t ht ↦ ?_
    simp only [ExpEnv.evalTerm_def, hc1 t ht, zero_mul, add_zero]
    exact integral_sin_sub_exp hlam_ne (hpm_ne t ht).1 (hpm_ne t ht).2 t.c0 u
  rw [hmap_eq]
  clear hBL hsafe hc1 hf hlam_ne hpm_ne hlamB htwo h2lam hbody_c hbody_pe hcKn hcKp htail hw
    hsum hdist hmap_eq
  induction L with
  | nil => simp [bodyL, ExpEnv.eval_nil]
  | cons t ts ih =>
    simp only [bodyL, List.map_cons, List.sum_cons, ExpEnv.eval_cons, ExpEnv.evalTerm_def,
      hil] at ih ⊢
    linear_combination ih

/-- Soundness of `ExpBall.greenCos`. -/
theorem ExpBall.greenCos_pureEncloses {E : ExpEnv} {Benv : ExpEnvBall} (hBE : Benv.contains E)
    (lam : ℂ) (hil : E.ilam = Complex.I * lam)
    {B : ExpBall} {f : ℝ → ℂ} (h : PureEncloses E B f) (hsafe : B.greenSafe Benv = true) :
    PureEncloses E (B.greenCos Benv)
      (fun u ↦ ∫ ζ in (0 : ℝ)..u, Complex.cos (lam * ((u : ℂ) - (ζ : ℂ))) * f ζ) := by
  rw [pureEncloses_iff] at h
  rcases h with ⟨L, hBL, hc1, hf⟩
  have hBEil : Benv.ilam.contains E.ilam := ((ExpEnvBall.contains_iff Benv E).mp hBE).2.2
  obtain ⟨_, hpm_ne⟩ := greenSafe_term_ne hBE lam hil hBL hsafe
  simp only [greenSafe, Bool.and_eq_true] at hsafe
  let bodyB : ExpBall := B.map fun t ↦
    { key := t.key,
      c0 := (t.c0.mul (Benv.evalKey t.key)).div (((Benv.evalKey t.key).add Benv.ilam).mul
        ((Benv.evalKey t.key).sub Benv.ilam)),
      c1 := CBall.zero }
  let bodyL : List (ExpTerm ℂ) := L.map fun t ↦
    { key := t.key,
      c0 := (t.c0 * E.evalKey t.key) /
        ((E.evalKey t.key + E.ilam) * (E.evalKey t.key - E.ilam)),
      c1 := (0 : ℂ) }
  have hbody_c : PolyContains bodyB bodyL := by
    refine polyContains_map_pure_of_all hBL hsafe.2 fun {tB tC} hP ht ↦ ?_
    simp only [Bool.and_eq_true] at hP
    rw [← ht.1]
    have hmu := ExpEnvBall.evalKey_contains hBE tB.key
    exact CBall.div_contains hP.1.1.1.1.2 (CBall.mul_contains ht.2.1 hmu)
      (CBall.mul_contains (CBall.add_contains hmu hBEil) (CBall.sub_contains hmu hBEil))
  have hbody_pe : PureEncloses E bodyB (E.eval bodyL) :=
    pureEncloses_of_map hbody_c fun t ht ↦ by
      simp only [bodyL, List.mem_map] at ht; rcases ht with ⟨s, _, rfl⟩; rfl
  have hcKn : (B.foldl (fun acc t ↦
      acc.sub (t.c0.div (((Benv.evalKey t.key).add Benv.ilam).scaleNat 2))) CBall.zero).contains
      (L.foldl (fun acc t ↦ acc - t.c0 / (2 * (E.evalKey t.key + E.ilam))) 0) :=
    PolyContains.foldl_acc_of_all
      (hf := fun {aB aC tB tC} hP ha ht ↦ by
        simp only [Bool.and_eq_true] at hP
        have hmu : (Benv.evalKey tB.key).contains (E.evalKey tC.key) := by
          rw [ht.1]; exact ExpEnvBall.evalKey_contains hBE tC.key
        have hden := CBall.scaleNat_contains 2 (CBall.add_contains hmu hBEil)
        rw [Nat.cast_ofNat] at hden
        exact CBall.sub_contains ha (CBall.div_contains hP.1.1.1.2 ht.2.1 hden))
      CBall.zero_contains hBL hsafe.2
  have hcKp : (B.foldl (fun acc t ↦
      acc.sub (t.c0.div (((Benv.evalKey t.key).sub Benv.ilam).scaleNat 2))) CBall.zero).contains
      (L.foldl (fun acc t ↦ acc - t.c0 / (2 * (E.evalKey t.key - E.ilam))) 0) :=
    PolyContains.foldl_acc_of_all
      (hf := fun {aB aC tB tC} hP ha ht ↦ by
        simp only [Bool.and_eq_true] at hP
        have hmu : (Benv.evalKey tB.key).contains (E.evalKey tC.key) := by
          rw [ht.1]; exact ExpEnvBall.evalKey_contains hBE tC.key
        have hden := CBall.scaleNat_contains 2 (CBall.sub_contains hmu hBEil)
        rw [Nat.cast_ofNat] at hden
        exact CBall.sub_contains ha (CBall.div_contains hP.1.1.2 ht.2.1 hden))
      CBall.zero_contains hBL hsafe.2
  let sKnB := B.foldl (fun acc t ↦
      acc.sub (t.c0.div (((Benv.evalKey t.key).add Benv.ilam).scaleNat 2))) CBall.zero
  let sKpB := B.foldl (fun acc t ↦
      acc.sub (t.c0.div (((Benv.evalKey t.key).sub Benv.ilam).scaleNat 2))) CBall.zero
  have htail : PureEncloses E [⟨ExpKey.knil, sKnB, CBall.zero⟩, ⟨ExpKey.kil, sKpB, CBall.zero⟩]
      (fun u ↦ (L.foldl (fun acc t ↦ acc - t.c0 / (2 * (E.evalKey t.key + E.ilam))) 0) *
          Complex.exp (E.evalKey ExpKey.knil * (u : ℂ)) +
        (L.foldl (fun acc t ↦ acc - t.c0 / (2 * (E.evalKey t.key - E.ilam))) 0) *
          Complex.exp (E.evalKey ExpKey.kil * (u : ℂ))) := by
    have heq : ([⟨ExpKey.knil, sKnB, CBall.zero⟩, ⟨ExpKey.kil, sKpB, CBall.zero⟩] : ExpBall) =
        ExpBall.add [⟨ExpKey.knil, sKnB, CBall.zero⟩] [⟨ExpKey.kil, sKpB, CBall.zero⟩] :=
      (ExpBall.add_singleton_lt cmp_knil_kil).symm
    rw [heq]
    exact add_pureEncloses (expKey_pureEncloses E ExpKey.knil hcKn)
      (expKey_pureEncloses E ExpKey.kil hcKp)
  refine (add_pureEncloses hbody_pe htail).congr fun u ↦ ?_
  have hw : Continuous fun ζ : ℝ ↦ Complex.cos (lam * ((u : ℂ) - (ζ : ℂ))) := by fun_prop
  have hsum := integral_mul_eval_sum E (fun ζ ↦ Complex.cos (lam * ((u : ℂ) - (ζ : ℂ)))) hw L 0 u
  rw [funext hf, hsum, foldl_sub_eq_neg_sum, foldl_sub_eq_neg_sum, zero_sub, zero_sub,
    E.evalKey_knil, E.evalKey_kil, hil]
  have hmap_eq : (L.map fun t ↦ ∫ ζ in (0 : ℝ)..u,
        Complex.cos (lam * ((u : ℂ) - (ζ : ℂ))) * E.evalTerm t ζ) =
      L.map fun t ↦ E.evalTerm ⟨t.key, (t.c0 * E.evalKey t.key) /
          ((E.evalKey t.key + Complex.I * lam) * (E.evalKey t.key - Complex.I * lam)), 0⟩ u +
        (-(t.c0 / (2 * (E.evalKey t.key + Complex.I * lam)))) *
          Complex.exp (-(Complex.I * lam) * (u : ℂ)) +
        (-(t.c0 / (2 * (E.evalKey t.key - Complex.I * lam)))) *
          Complex.exp ((Complex.I * lam) * (u : ℂ)) := by
    refine List.map_congr_left fun t ht ↦ ?_
    simp only [ExpEnv.evalTerm_def, hc1 t ht, zero_mul, add_zero]
    exact integral_cos_sub_exp (hpm_ne t ht).1 (hpm_ne t ht).2 t.c0 u
  rw [hmap_eq]
  clear hBL hsafe hc1 hf hpm_ne hbody_c hbody_pe hcKn hcKp htail hw hsum hmap_eq
  induction L with
  | nil => simp [bodyL, ExpEnv.eval_nil]
  | cons t ts ih =>
    simp only [bodyL, List.map_cons, List.sum_cons, ExpEnv.eval_cons, ExpEnv.evalTerm_def,
      hil] at ih ⊢
    linear_combination ih

private theorem mul_star_self_eq_norm_sq' (z : ℂ) : z * star z = (‖z‖ ^ 2 : ℂ) := by
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
  apply Complex.ext <;> simp [Complex.normSq_apply]; ring

/-- End-to-end soundness of `HopfCBallInput.run`: whenever `I.run.safe = true`, `I.Benv.contains E`,
all parameter balls contain their exact real values, `E.ilam = I * quadLambda kt1 gt1 ωc`, and the
four mode `ExpBall`s purely enclose `(Y, Θ, ΨY, ΨΘ)`, the output balls enclose
`adjointNorm 1 gt3 ΨY ΨΘ Y Θ ≠ 0`, `landauAlpha`, and `landauBeta` for the exact Green's-function
modes `quadModeX0` and `quadModeX2`. -/
theorem HopfCBallInput.run_sound (I : HopfCBallInput) {E : ExpEnv} (hBE : I.Benv.contains E)
    {kt1 kt2 gt1 gt3 nu Fc ωc : ℝ} {Y Θ ΨY ΨΘ : ℝ → ℂ}
    (hSafe : I.run.safe = true)
    (hkt1 : I.kt1.contains (kt1 : ℂ)) (hkt2 : I.kt2.contains (kt2 : ℂ))
    (hgt1 : I.gt1.contains (gt1 : ℂ)) (hgt3 : I.gt3.contains (gt3 : ℂ))
    (hnu : I.nu.contains (nu : ℂ)) (hFc : I.Fc.contains (Fc : ℂ))
    (hωc : I.ωc.contains (ωc : ℂ))
    (hil : E.ilam = Complex.I * quadLambda kt1 gt1 ωc)
    (hY : PureEncloses E I.yBall Y) (hΘ : PureEncloses E I.thetaBall Θ)
    (hΨY : PureEncloses E I.psiYBall ΨY) (hΨΘ : PureEncloses E I.psiThetaBall ΨΘ) :
    let X0 := quadModeX0 kt1 kt2 gt1 ωc nu Y Θ
    let X2 := quadModeX2 kt1 kt2 gt1 ωc nu Y Θ
    let P0 := quadStressP0 kt1 nu Y Θ X0
    let P2 := quadStressP2 kt1 nu Y Θ X2
    let N := adjointNorm 1 gt3 ΨY ΨΘ Y Θ
    N ≠ 0 ∧ I.run.norm.contains N ∧
      I.run.alpha.contains (landauAlpha kt1 kt2 gt1 gt3 ωc nu Fc ΨY ΨΘ Y Θ X2 P0 P2) ∧
      I.run.beta.contains (landauBeta kt1 kt2 gt3 ωc nu Fc ΨY ΨΘ Y Θ) := by
  dsimp only
  dsimp only [HopfCBallInput.run] at hSafe ⊢
  simp only [Bool.and_eq_true] at hSafe
  rcases hSafe with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs_kt1, hs_gt1⟩, hs_ωc⟩, hs_il1⟩, hs_il2⟩, hs_cos⟩, hs_lamcos⟩,
      hk5_Y⟩, hk5_Θ⟩, hk5_ΨY⟩, hk5_ΨΘ⟩, hk5_dΘ⟩, hk5_H2⟩, hk5_P0⟩, hk5_P0p⟩,
      hs_th1⟩, hs_r0⟩, hs_cosR2⟩, hs_green⟩, hs_normInt⟩, hs_normInv⟩, hs_alpha⟩, hs_beta⟩
  have hBEil : I.Benv.ilam.contains E.ilam := ((ExpEnvBall.contains_iff I.Benv E).mp hBE).2.2
  have hkt1_ne : kt1 ≠ 0 := by
    intro h0; subst h0
    exact CBall.neZero_spec (CBall.neZero_of_canInv hs_kt1) hkt1 (by simp)
  have hgt1_ne : gt1 ≠ 0 := by
    intro h0; subst h0
    exact CBall.neZero_spec (CBall.neZero_of_canInv hs_gt1) hgt1 (by simp)
  have hωc_ne : ωc ≠ 0 := by
    intro h0; subst h0
    exact CBall.neZero_spec (CBall.neZero_of_canInv hs_ωc) hωc (by simp)
  have hY_cd : ContDiff ℝ 2 Y := hY.contDiff.of_le (by decide)
  have hΘ_cd : ContDiff ℝ 1 Θ := hΘ.contDiff.of_le (by decide)
  have hhalf : (CBall.one.divNat 2).contains ((1 / 2 : ℝ) : ℂ) := by
    simpa [one_div] using CBall.divNat_contains (d := 2) (by decide) CBall.one_contains
  have htwo : (CBall.ofInt 2).contains (2 : ℂ) := CBall.ofInt_contains 2
  have hdy := ExpBall.deriv_pureEncloses hBE hY
  have hd2y : PureEncloses E ((I.yBall.deriv I.Benv).deriv I.Benv) (iteratedDeriv 2 Y) :=
    (ExpBall.deriv_pureEncloses hBE hdy).congr fun u ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hdΘ := ExpBall.deriv_pureEncloses hBE hΘ
  have hΘ1 : (I.thetaBall.evalAt1 I.Benv).contains (Θ 1) :=
    ExpBall.evalAt1_contains hBE hΘ.encloses hs_th1
  have hH2 := (ExpBall.sub_pureEncloses hdy
    (ExpBall.smul_pureEncloses hnu hΘ)).congr (g := anisoH2 nu Y Θ) fun u ↦
      anisoH2_apply nu Y Θ u
  have hΘc := ExpBall.conj_pureEncloses hΘ hk5_Θ
  have hIωcγ1 := CBall.mul_contains CBall.i_contains (CBall.mul_contains hωc hgt1)
  have hrhs1 := ExpBall.sub_pureEncloses (ExpBall.smul_pureEncloses hIωcγ1 hY)
    (ExpBall.smul_pureEncloses hkt1 hd2y)
  have hkt2sub : (I.kt2.sub I.kt1).contains (((kt2 - kt1 : ℝ) : ℂ)) := by
    simpa using CBall.sub_contains hkt2 hkt1
  have hH2c := ExpBall.conj_pureEncloses hH2 hk5_H2
  let X0 := quadModeX0 kt1 kt2 gt1 ωc nu Y Θ
  let X2 := quadModeX2 kt1 kt2 gt1 ωc nu Y Θ
  let P0 := quadStressP0 kt1 nu Y Θ X0
  let P2 := quadStressP2 kt1 nu Y Θ X2
  have hR0 := (ExpBall.add_pureEncloses (ExpBall.mul_pureEncloses hΘc hrhs1)
    (ExpBall.mul_pureEncloses (ExpBall.smul_pureEncloses hkt2sub hdΘ) hH2c)).congr
      (g := quadForcingR0 kt1 kt2 gt1 ωc nu Y Θ) fun u ↦ by
        simp only [quadForcingR0_apply, anisoH2_apply]; ring
  have hc0Tip : ((CBall.one.divNat 2).neg.mul I.nu |>.mul
      ((I.thetaBall.evalAt1 I.Benv).mul (I.thetaBall.evalAt1 I.Benv).conj)).contains
      (-((1 / 2 : ℝ) : ℂ) * (nu : ℂ) * (‖Θ 1‖ ^ 2 : ℂ)) := by
    rw [← mul_star_self_eq_norm_sq' (Θ 1)]
    simpa using CBall.mul_contains (CBall.mul_contains (CBall.neg_contains hhalf) hnu)
      (CBall.mul_contains hΘ1 (CBall.conj_contains hΘ1))
  have hdX0 := (ExpBall.add_pureEncloses (ExpBall.const_pureEncloses E hc0Tip)
    (ExpBall.smul_pureEncloses (CBall.inv_contains hs_kt1 hkt1)
      (ExpBall.int1u_pureEncloses hBE hR0 hs_r0))).congr (g := deriv X0) fun u ↦ by
        dsimp only [X0]
        simp only [deriv_quadModeX0 hY_cd hΘ_cd u, one_div]
  have hΘnsq := (ExpBall.mul_pureEncloses hΘ hΘc).congr
    (g := fun u ↦ (‖Θ u‖ ^ 2 : ℂ)) fun u ↦ by
      rw [mul_star_self_eq_norm_sq']
  have hP0 := (ExpBall.smul_pureEncloses hkt1
    (ExpBall.add_pureEncloses (ExpBall.add_pureEncloses hdX0
      (ExpBall.mul_pureEncloses hΘc hH2))
      (ExpBall.smul_pureEncloses (CBall.mul_contains hhalf hnu) hΘnsq))).congr
        (g := P0) fun u ↦ by
          simp only [P0, quadStressP0_apply, anisoH2_apply]
  have hR2 := (ExpBall.add_pureEncloses (ExpBall.mul_pureEncloses hΘ hrhs1)
    (ExpBall.mul_pureEncloses (ExpBall.smul_pureEncloses hkt2sub hdΘ) hH2)).congr
      (g := quadForcingR2 kt1 kt2 gt1 ωc nu Y Θ) fun u ↦ by
        simp only [quadForcingR2_apply, anisoH2_apply]; ring
  set lam := quadLambda kt1 gt1 ωc
  have hlamB : I.Benv.ilam.mulI.neg.contains lam := by
    have h := CBall.neg_contains (CBall.mulI_contains hBEil)
    rwa [hil, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg] at h
  have hcosLamB : ((I.Benv.ilam.exp.add I.Benv.ilam.neg.exp).divNat 2).contains
      (Complex.cos lam) := by
    have hex1 := CBall.exp_contains_of_expSafe hs_il1 hBEil
    have hex2 := CBall.exp_contains_of_expSafe hs_il2 (CBall.neg_contains hBEil)
    have h := CBall.divNat_contains (d := 2) (by decide) (CBall.add_contains hex1 hex2)
    have heq : (Complex.exp E.ilam + Complex.exp (-E.ilam)) / (2 : ℕ) = Complex.cos lam := by
      rw [Complex.cos, hil]; simp [mul_comm]
    rwa [heq] at h
  have hcos1sub := ExpBall.cosOneSub_pureEncloses hBE lam hil hs_il1 hs_il2
  have hintCosR2 := ExpBall.integrate01_contains hBE
    ((ExpBall.mul_pureEncloses hcos1sub hR2).encloses) hs_cosR2
  have hcTipB := CBall.sub_contains
    (CBall.mul_contains (CBall.mul_contains (CBall.neg_contains hhalf) hnu)
      (by simpa [sq] using CBall.mul_contains hΘ1 hΘ1))
    (CBall.mul_contains (CBall.inv_contains hs_kt1 hkt1) hintCosR2)
  have hX2 := (ExpBall.add_pureEncloses
    (ExpBall.smul_pureEncloses
      (CBall.div_contains hs_lamcos hcTipB (CBall.mul_contains hlamB hcosLamB))
      (ExpBall.sinMul_pureEncloses E lam hil))
    (ExpBall.smul_pureEncloses (CBall.inv_contains hs_kt1 hkt1)
      (ExpBall.greenSin_pureEncloses hBE lam hil hR2 hs_green))).congr
        (g := X2) fun u ↦ by
          dsimp only [X2]
          rw [quadModeX2_def]
          simp only [lam, one_div, mul_inv_rev, sq]
          ring
  have hdX2 := (ExpBall.add_pureEncloses
    (ExpBall.smul_pureEncloses
      (CBall.div_contains hs_cos hcTipB hcosLamB)
      (ExpBall.cosMul_pureEncloses E lam hil))
    (ExpBall.smul_pureEncloses (CBall.inv_contains hs_kt1 hkt1)
      (ExpBall.greenCos_pureEncloses hBE lam hil hR2 hs_green))).congr
        (g := deriv X2) fun u ↦ by
          rw [deriv_quadModeX2 hkt1_ne hgt1_ne hωc_ne hY_cd hΘ_cd u]
          simp only [lam]; ring
  have hΘsq := (ExpBall.mul_pureEncloses hΘ hΘ).congr
    (g := fun u ↦ Θ u ^ 2) fun u ↦ by simp [sq]
  have hP2 := (ExpBall.smul_pureEncloses hkt1
    (ExpBall.add_pureEncloses (ExpBall.add_pureEncloses hdX2
      (ExpBall.mul_pureEncloses hΘ hH2))
      (ExpBall.smul_pureEncloses (CBall.mul_contains hhalf hnu) hΘsq))).congr
        (g := P2) fun u ↦ by
          simp only [P2, quadStressP2_apply, anisoH2_apply]
  have hratioKt := CBall.div_contains hs_kt1 hkt2 hkt1
  have honeSubRatio := CBall.sub_contains CBall.one_contains hratioKt
  have hc1 := CBall.mul_contains CBall.i_contains
    (CBall.mul_contains hωc (CBall.sub_contains CBall.one_contains
      (CBall.mul_contains hratioKt hgt1)))
  have hYc := ExpBall.conj_pureEncloses hY hk5_Y
  have hdΘc := ExpBall.conj_pureEncloses hdΘ hk5_dΘ
  have hP2plus := ExpBall.add_pureEncloses hP2
    (ExpBall.smul_pureEncloses hkt2 (ExpBall.mul_pureEncloses hΘ hH2))
  have hP0plus := ExpBall.add_pureEncloses hP0
    (ExpBall.smul_pureEncloses hkt2 (ExpBall.mul_pureEncloses hΘc hH2))
  have hG1 := (ExpBall.add_pureEncloses
    (ExpBall.smul_pureEncloses hc1 (ExpBall.add_pureEncloses
      (ExpBall.sub_pureEncloses
        (ExpBall.mul_pureEncloses (ExpBall.smul_pureEncloses htwo hX2) hΘc)
        (ExpBall.mul_pureEncloses hYc hΘsq))
      (ExpBall.mul_pureEncloses (ExpBall.smul_pureEncloses htwo hY) hΘnsq)))
    (ExpBall.smul_pureEncloses honeSubRatio (ExpBall.add_pureEncloses
      (ExpBall.mul_pureEncloses hdΘc hP2plus)
      (ExpBall.mul_pureEncloses (ExpBall.smul_pureEncloses htwo hdΘ)
        (ExpBall.rePart_pureEncloses hP0plus hk5_P0p))))).congr
      (g := anisoG1 kt1 kt2 gt1 ωc nu Y Θ X2 P0 P2) fun u ↦ by
        simp only [anisoG1_apply, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
          Complex.ofReal_div, mul_assoc]
  have hcG2 := CBall.mul_contains
    (CBall.div_contains hs_kt1 (CBall.mul_contains CBall.i_contains hωc) hkt1) hΘ1
  have hG2 := (ExpBall.sub_encloses (ExpBall.linear_encloses E hcG2)
    (ExpBall.smul_pureEncloses honeSubRatio hdΘ).encloses).congr
      (g := anisoG2 kt1 kt2 ωc Θ) fun u ↦ by
        simp only [anisoG2_apply, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div]
  have hmu := CBall.add_contains (CBall.mul_contains hkt2 hnu) hFc
  have hrMuKt1 := CBall.div_contains hs_kt1 hmu hkt1
  have hdΘsq := (ExpBall.mul_pureEncloses hdΘ hdΘ).congr
    (g := fun u ↦ deriv Θ u ^ 2) fun u ↦ by simp [sq]
  have hdΘnsq := (ExpBall.mul_pureEncloses hdΘ hdΘc).congr
    (g := fun u ↦ (‖deriv Θ u‖ ^ 2 : ℂ)) fun u ↦ by
      rw [mul_star_self_eq_norm_sq']
  have hP0re := ExpBall.rePart_pureEncloses hP0 hk5_P0
  have hG3 := (ExpBall.sub_pureEncloses
    (ExpBall.add_pureEncloses
      (ExpBall.mul_pureEncloses hΘc
        (ExpBall.sub_pureEncloses hdΘsq (ExpBall.smul_pureEncloses hrMuKt1 hP2)))
      (ExpBall.mul_pureEncloses (ExpBall.smul_pureEncloses htwo hΘ)
        (ExpBall.sub_pureEncloses hdΘnsq (ExpBall.smul_pureEncloses hrMuKt1 hP0re))))
    (ExpBall.smul_pureEncloses honeSubRatio
      (ExpBall.add_pureEncloses
        (ExpBall.mul_pureEncloses hP2 hH2c)
        (ExpBall.mul_pureEncloses (ExpBall.smul_pureEncloses htwo hH2) hP0re)))).congr
      (g := anisoG3 kt1 kt2 nu Fc Y Θ P0 P2) fun u ↦ by
        simp only [anisoG3_apply, anisoMu_def, Complex.ofReal_sub, Complex.ofReal_one,
          Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul]
  have hG4 := (ExpBall.add_pureEncloses
    (ExpBall.smul_pureEncloses hrMuKt1
      (ExpBall.sub_pureEncloses hΘ (ExpBall.const_pureEncloses E hΘ1)))
    (ExpBall.smul_pureEncloses honeSubRatio hH2)).congr
      (g := anisoG4 kt1 kt2 nu Fc Y Θ) fun u ↦ by
        simp only [anisoG4_apply, anisoMu_def, Complex.ofReal_sub, Complex.ofReal_one,
          Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul]
  have hΨYc := ExpBall.conj_pureEncloses hΨY hk5_ΨY
  have hΨΘc := ExpBall.conj_pureEncloses hΨΘ hk5_ΨΘ
  have hN_int := ExpBall.integrate01_contains hBE
    ((ExpBall.add_pureEncloses (ExpBall.mul_pureEncloses hΨYc hY)
      (ExpBall.smul_pureEncloses hgt3 (ExpBall.mul_pureEncloses hΨΘc hΘ))).congr
        (g := fun u ↦ (1 : ℝ) * star (ΨY u) * Y u + (gt3 : ℂ) * star (ΨΘ u) * Θ u)
        fun u ↦ by simp only [Complex.ofReal_one, one_mul]; ring).encloses
    hs_normInt
  rw [← adjointNorm_def] at hN_int
  have hN_ne : adjointNorm 1 gt3 ΨY ΨΘ Y Θ ≠ 0 :=
    CBall.neZero_spec (CBall.neZero_of_canInv hs_normInv) hN_int
  have hA_int := ExpBall.integrate01_contains hBE
    ((ExpBall.add_pureEncloses (ExpBall.mul_pureEncloses hΨYc hG1)
      (ExpBall.mul_pureEncloses hΨΘc hG3)).encloses) hs_alpha
  have hB_int := ExpBall.integrate01_contains hBE
    (ExpBall.add_encloses (ExpBall.mul_encloses hΨYc hG2)
      (ExpBall.mul_pureEncloses hΨΘc hG4).encloses) hs_beta
  refine ⟨hN_ne, hN_int, ?_, ?_⟩
  · rw [landauAlpha_def]
    exact CBall.mul_contains (CBall.inv_contains hs_normInv hN_int) hA_int
  · rw [landauBeta_def]
    exact CBall.mul_contains (CBall.inv_contains hs_normInv hN_int) hB_int

end

end Papers.arxiv_2605_14702
