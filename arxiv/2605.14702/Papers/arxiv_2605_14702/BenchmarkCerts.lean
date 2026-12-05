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

public import Papers.arxiv_2605_14702.BenchmarkExpIlam

import Mathlib.Analysis.Complex.Trigonometric

/-!
# Checkpointed Exponential-Tree Certificates for Benchmark Landau Signs

This module uses the checkpointed exponential lookup trees (`BenchmarkExpBase`, `BenchmarkExpIlam`)
to certify adjoint nondegeneracy ($\Psi_Y(1) \neq 0$) and supercritical Stuart-Landau signs
($\mathrm{Re}\,\alpha < 0$, $\mathrm{Re}\,\beta > 0$) on both the isotropic Brouwer benchmark
($\kappa = 20, \tilde{\gamma}_3 = 1/20, \tilde{\gamma}_1 \in \{1, 1/2\}$) and its shear-stretch
anisotropic rescaling ($c = 2, \tilde{\gamma}_1 = 1$) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_14702.benchmark_balls_psiY1_ne`: kernel-certified adjoint nondegeneracy
  $\Psi_Y(1) \neq 0$ on the Brouwer enclosure box.
* `Papers.arxiv_2605_14702.benchmark_iso_landau_certified`: certified supercritical signs
  $\mathrm{Re}\,\alpha < 0$ and $\mathrm{Re}\,\beta > 0$ at $\tilde{\gamma}_1 \in \{1, 1/2\}$.
* `Papers.arxiv_2605_14702.benchmark_aniso_landau_certified`: certified supercritical signs
  $\mathrm{Re}\,\alpha < 0$ and $\mathrm{Re}\,\beta > 0$ on the anisotropic rescaling $c = 2$.

## Source correspondence

* Sections III–VI (`eq:alphabetaformulas`, `eq:stuart_landau`) and Appendix B.2–B.4 of
  `manuscript.tex` (`v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_14702

/-! ### Section 1: Checkpointed `ExpTree` Evaluators for `HopfCBallInput.run` -/

private def int1uFast (t0 t1 : ExpTree) (Benv : ExpEnvBall) (B : ExpBall) : ExpBall :=
  let body : ExpBall := B.map fun t ↦
    { key := t.key, c0 := t.c0.div (Benv.evalKey t.key), c1 := CBall.zero }
  let negSum := body.foldl
    (fun acc t ↦ acc.sub (t.c0.mul (getExp t0 t1 t.key)))
    CBall.zero
  ExpBall.add body (ExpBall.const negSum)

private def cosOneSubFast (t0 t1 : ExpTree) : ExpBall :=
  let half := CBall.one.divNat 2
  [⟨ExpKey.knil, half.mul (getExp t0 t1 ExpKey.kil), CBall.zero⟩,
   ⟨ExpKey.kil, half.mul (getExp t0 t1 ExpKey.knil), CBall.zero⟩]

private def integrate01Fast (t0 t1 : ExpTree) (Benv : ExpEnvBall) (A : ExpBall) : CBall :=
  A.foldl
    (fun acc t ↦
      let contrib :=
        if t.key == ExpKey.zero then
          t.c0.add (t.c1.divNat 2)
        else
          let mu := Benv.evalKey t.key
          let mu2 := mu.mul mu
          let c1m2 := t.c1.div mu2
          let term1 := ((t.c0.add t.c1).div mu).sub c1m2
          let term0 := (t.c0.div mu).sub c1m2
          (term1.mul (getExp t0 t1 t.key)).sub term0
      acc.add contrib)
    CBall.zero

private def HopfCBallInput.runFastWithCov (t0 t1 : ExpTree) (I : HopfCBallInput) :
    Bool × HopfCBallOutput :=
  let covKey (B : ExpBall) : Bool :=
    B.all fun t ↦ t.key == ExpKey.zero || hasExp t0 t1 t.key
  let dyBall := I.yBall.deriv I.Benv
  let d2yBall := dyBall.deriv I.Benv
  let dthetaBall := I.thetaBall.deriv I.Benv
  let theta1Ball := evalAt1Fast t0 t1 I.thetaBall
  let h2Ball := dyBall.sub (I.thetaBall.smul I.nu)
  let thetaConjBall := I.thetaBall.conj
  let Iωcγ1 := CBall.i.mul (I.ωc.mul I.gt1)
  let rhs1 := (I.yBall.smul Iωcγ1).sub (d2yBall.smul I.kt1)
  let r0Ball := (thetaConjBall.mul rhs1).add
    ((dthetaBall.smul (I.kt2.sub I.kt1)).mul h2Ball.conj)
  let half := CBall.one.divNat 2
  let c0Tip := (half.neg.mul I.nu).mul (theta1Ball.mul theta1Ball.conj)
  let derivX0Ball := (ExpBall.const c0Tip).add ((int1uFast t0 t1 I.Benv r0Ball).smul I.kt1.inv)
  let thetaNormSq := I.thetaBall.mul thetaConjBall
  let p0Ball := ((derivX0Ball.add (thetaConjBall.mul h2Ball)).add
    (thetaNormSq.smul (half.mul I.nu))).smul I.kt1
  let r2Ball := (I.thetaBall.mul rhs1).add
    ((dthetaBall.smul (I.kt2.sub I.kt1)).mul h2Ball)
  let lamB := I.Benv.ilam.mulI.neg
  let cosLamB := ((getExp t0 t1 ExpKey.kil).add (getExp t0 t1 ExpKey.knil)).divNat 2
  let cosR2 := (cosOneSubFast t0 t1).mul r2Ball
  let intCosR2 := integrate01Fast t0 t1 I.Benv cosR2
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
  let t1_g3 := thetaConjBall.mul (dthSq.sub (p2Ball.smul rMuKt1))
  let t2_g3 := (I.thetaBall.smul two).mul (dthNormSq.sub (p0Ball.rePart.smul rMuKt1))
  let t3_g3 := ((p2Ball.mul h2Ball.conj).add
    ((h2Ball.smul two).mul p0Ball.rePart)).smul oneSubRatio
  let anisoG3Ball := (t1_g3.add t2_g3).sub t3_g3
  let anisoG4Ball := ((I.thetaBall.sub (ExpBall.const theta1Ball)).smul rMuKt1).add
    (h2Ball.smul oneSubRatio)
  let psiYConjBall := I.psiYBall.conj
  let psiThetaConjBall := I.psiThetaBall.conj
  let normIntBall := (psiYConjBall.mul I.yBall).add
    ((psiThetaConjBall.mul I.thetaBall).smul I.gt3)
  let normB := integrate01Fast t0 t1 I.Benv normIntBall
  let alphaIntBall := (psiYConjBall.mul anisoG1Ball).add (psiThetaConjBall.mul anisoG3Ball)
  let betaIntBall := (psiYConjBall.mul anisoG2Ball).add (psiThetaConjBall.mul anisoG4Ball)
  let k5z (B : ExpBall) : Bool := B.all fun t ↦ t.key.k5 == 0
  let cov :=
    hasExp t0 t1 ExpKey.kil && hasExp t0 t1 ExpKey.knil &&
    covKey I.thetaBall &&
    r0Ball.all (fun t ↦ hasExp t0 t1 t.key) &&
    covKey cosR2 && covKey normIntBall && covKey alphaIntBall && covKey betaIntBall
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
  (cov, ⟨safe, normB, normB.inv.mul (integrate01Fast t0 t1 I.Benv alphaIntBall),
    normB.inv.mul (integrate01Fast t0 t1 I.Benv betaIntBall)⟩)

private theorem CBall_add_eq (a b : CBall) :
    a.add b = ⟨a.re + b.re, a.im + b.im, a.rad + b.rad⟩ := rfl
private theorem CBall_zero_eq : CBall.zero = ⟨0, 0, 0⟩ := rfl
private theorem CBall_scaleInt_eq (k : ℤ) (a : CBall) :
    a.scaleInt k = ⟨k * a.re, k * a.im, k.natAbs * a.rad⟩ := rfl
private theorem ExpTree_get_eq (t : ExpTree) (k : ExpKey) :
    t.get k = (t.lookup k).getD CBall.zero := rfl

private theorem evalKey_kil_eq (r1 r2 ilam : CBall) :
    (ExpEnvBall.mk r1 r2 ilam).evalKey ExpKey.kil = ilam := by
  have hdef : (ExpEnvBall.mk r1 r2 ilam).evalKey ExpKey.kil =
      CBall.zero.add (ilam.scaleInt 1) := rfl
  rw [hdef, CBall_zero_eq, CBall_scaleInt_eq, CBall_add_eq]
  cases ilam; simp

private theorem evalKey_knil_eq (r1 r2 ilam : CBall) :
    (ExpEnvBall.mk r1 r2 ilam).evalKey ExpKey.knil = ilam.neg := by
  have hdef : (ExpEnvBall.mk r1 r2 ilam).evalKey ExpKey.knil =
      CBall.zero.add (ilam.scaleInt (-1)) := rfl
  have hneg : ilam.neg = ⟨-ilam.re, -ilam.im, ilam.rad⟩ := rfl
  rw [hdef, hneg, CBall_zero_eq, CBall_scaleInt_eq, CBall_add_eq]
  cases ilam; simp

private theorem ExpBall_int1u_eq (Benv : ExpEnvBall) (B : ExpBall) :
    B.int1u Benv =
      let body : ExpBall := B.map fun t ↦
        { key := t.key, c0 := t.c0.div (Benv.evalKey t.key), c1 := CBall.zero }
      let negSum := body.foldl
        (fun acc t ↦ acc.sub (t.c0.mul (Benv.evalKey t.key).exp))
        CBall.zero
      ExpBall.add body (ExpBall.const negSum) := rfl

private theorem int1u_eq_fast {r1 r2 ilam : CBall} {t0 t1 : ExpTree}
    (h0 : t0.ok ⟨r1, r2, CBall.zero⟩ = true) (h1 : t1.ok ⟨r1, r2, ilam⟩ = true)
    {B : ExpBall} (hcov : B.all (fun t ↦ hasExp t0 t1 t.key) = true) :
    B.int1u ⟨r1, r2, ilam⟩ = int1uFast t0 t1 ⟨r1, r2, ilam⟩ B := by
  rw [ExpBall_int1u_eq, int1uFast]
  dsimp only
  let body : ExpBall := B.map fun t ↦
    ExpTerm.mk t.key (t.c0.div ((ExpEnvBall.mk r1 r2 ilam).evalKey t.key)) CBall.zero
  have hbody : body.all (fun t ↦ hasExp t0 t1 t.key) = true := by
    clear h0 h1
    induction B with
    | nil => rfl
    | cons s ss ih =>
      simp only [body, List.map_cons, List.all_cons, Bool.and_eq_true] at hcov ⊢
      exact ⟨hcov.1, ih hcov.2⟩
  have hfold : ∀ (acc : CBall) (L : ExpBall),
      L.all (fun t ↦ hasExp t0 t1 t.key) = true →
      L.foldl (fun a t ↦ a.sub (t.c0.mul ((ExpEnvBall.mk r1 r2 ilam).evalKey t.key).exp)) acc =
      L.foldl (fun a t ↦ a.sub (t.c0.mul (getExp t0 t1 t.key))) acc := by
    intro acc L hL
    induction L generalizing acc with
    | nil => simp only [List.foldl_nil]
    | cons t ts ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hL
      rw [List.foldl_cons, List.foldl_cons, evalKey_exp_eq_getExp h0 h1 hL.1]
      exact ih _ hL.2
  rw [show (B.map fun t ↦ ExpTerm.mk t.key
      (t.c0.div ((ExpEnvBall.mk r1 r2 ilam).evalKey t.key)) CBall.zero) = body from rfl]
  rw [hfold CBall.zero body hbody]

private theorem ExpBall_cosOneSub_eq (Benv : ExpEnvBall) :
    ExpBall.cosOneSub Benv =
      let half := CBall.one.divNat 2
      [⟨ExpKey.knil, half.mul Benv.ilam.exp, CBall.zero⟩,
       ⟨ExpKey.kil, half.mul Benv.ilam.neg.exp, CBall.zero⟩] := rfl

private theorem cosOneSub_eq_fast {r1 r2 ilam : CBall} {t0 t1 : ExpTree}
    (h0 : t0.ok ⟨r1, r2, CBall.zero⟩ = true) (h1 : t1.ok ⟨r1, r2, ilam⟩ = true)
    (hk1 : hasExp t0 t1 ExpKey.kil = true) (hk2 : hasExp t0 t1 ExpKey.knil = true) :
    ExpBall.cosOneSub ⟨r1, r2, ilam⟩ = cosOneSubFast t0 t1 := by
  rw [ExpBall_cosOneSub_eq]; unfold cosOneSubFast
  have e1 : ilam.exp = getExp t0 t1 ExpKey.kil := by
    rw [← evalKey_kil_eq r1 r2 ilam]; exact evalKey_exp_eq_getExp h0 h1 hk1
  have e2 : ilam.neg.exp = getExp t0 t1 ExpKey.knil := by
    rw [← evalKey_knil_eq r1 r2 ilam]; exact evalKey_exp_eq_getExp h0 h1 hk2
  rw [e1, e2]

private theorem ExpBall_integrate01_eq (Benv : ExpEnvBall) (A : ExpBall) :
    A.integrate01 Benv =
      A.foldl
        (fun acc t ↦
          let contrib :=
            if t.key == ExpKey.zero then
              t.c0.add (t.c1.divNat 2)
            else
              let mu := Benv.evalKey t.key
              let mu2 := mu.mul mu
              let c1m2 := t.c1.div mu2
              let term1 := ((t.c0.add t.c1).div mu).sub c1m2
              let term0 := (t.c0.div mu).sub c1m2
              (term1.mul mu.exp).sub term0
          acc.add contrib)
        CBall.zero := rfl

private theorem integrate01_eq_fast {r1 r2 ilam : CBall} {t0 t1 : ExpTree}
    (h0 : t0.ok ⟨r1, r2, CBall.zero⟩ = true) (h1 : t1.ok ⟨r1, r2, ilam⟩ = true)
    {A : ExpBall}
    (hcov : A.all (fun t ↦ t.key == ExpKey.zero || hasExp t0 t1 t.key) = true) :
    A.integrate01 ⟨r1, r2, ilam⟩ = integrate01Fast t0 t1 ⟨r1, r2, ilam⟩ A := by
  rw [ExpBall_integrate01_eq, integrate01Fast]
  dsimp only
  have gen : ∀ (acc : CBall) (L : ExpBall),
      L.all (fun t ↦ t.key == ExpKey.zero || hasExp t0 t1 t.key) = true →
      L.foldl (fun a t ↦ a.add (if t.key == ExpKey.zero then t.c0.add (t.c1.divNat 2)
        else
          let mu := (ExpEnvBall.mk r1 r2 ilam).evalKey t.key
          let mu2 := mu.mul mu
          let c1m2 := t.c1.div mu2
          ((((t.c0.add t.c1).div mu).sub c1m2).mul mu.exp).sub ((t.c0.div mu).sub c1m2))) acc =
      L.foldl (fun a t ↦ a.add (if t.key == ExpKey.zero then t.c0.add (t.c1.divNat 2)
        else
          let mu := (ExpEnvBall.mk r1 r2 ilam).evalKey t.key
          let mu2 := mu.mul mu
          let c1m2 := t.c1.div mu2
          ((((t.c0.add t.c1).div mu).sub c1m2).mul (getExp t0 t1 t.key)).sub
            ((t.c0.div mu).sub c1m2))) acc := by
    intro acc L hL
    induction L generalizing acc with
    | nil => simp only [List.foldl_nil]
    | cons t ts ih =>
      simp only [List.all_cons, Bool.and_eq_true, Bool.or_eq_true] at hL
      rw [List.foldl_cons, List.foldl_cons]
      have hterm :
          (if t.key == ExpKey.zero then t.c0.add (t.c1.divNat 2)
           else
             let mu := (ExpEnvBall.mk r1 r2 ilam).evalKey t.key
             let mu2 := mu.mul mu
             let c1m2 := t.c1.div mu2
             ((((t.c0.add t.c1).div mu).sub c1m2).mul mu.exp).sub ((t.c0.div mu).sub c1m2)) =
          (if t.key == ExpKey.zero then t.c0.add (t.c1.divNat 2)
           else
             let mu := (ExpEnvBall.mk r1 r2 ilam).evalKey t.key
             let mu2 := mu.mul mu
             let c1m2 := t.c1.div mu2
             ((((t.c0.add t.c1).div mu).sub c1m2).mul (getExp t0 t1 t.key)).sub
               ((t.c0.div mu).sub c1m2)) := by
        split_ifs with h0k
        · rfl
        · dsimp only
          rw [evalKey_exp_eq_getExp h0 h1 (hL.1.resolve_left h0k)]
      rw [hterm]
      exact ih _ hL.2
  exact gen CBall.zero A hcov

private theorem HopfCBallInput_run_eq (I : HopfCBallInput) :
    I.run =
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
      let t1_g3 := thetaConjBall.mul (dthSq.sub (p2Ball.smul rMuKt1))
      let t2_g3 := (I.thetaBall.smul two).mul (dthNormSq.sub (p0Ball.rePart.smul rMuKt1))
      let t3_g3 := ((p2Ball.mul h2Ball.conj).add
        ((h2Ball.smul two).mul p0Ball.rePart)).smul oneSubRatio
      let anisoG3Ball := (t1_g3.add t2_g3).sub t3_g3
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
        normB.inv.mul (betaIntBall.integrate01 I.Benv)⟩ := rfl

private theorem run_eq_runFast {r1 r2 ilam : CBall} {t0 t1 : ExpTree}
    (h0 : t0.ok ⟨r1, r2, CBall.zero⟩ = true) (h1 : t1.ok ⟨r1, r2, ilam⟩ = true)
    (I : HopfCBallInput) (hB : I.Benv = ⟨r1, r2, ilam⟩)
    (hcov : (I.runFastWithCov t0 t1).1 = true) :
    I.run = (I.runFastWithCov t0 t1).2 := by
  cases I with
  | mk Benv kt1 kt2 gt1 gt3 nu Fc ωc yBall thetaBall psiYBall psiThetaBall =>
    dsimp only at hB
    subst hB
    rw [HopfCBallInput_run_eq]
    dsimp only [HopfCBallInput.runFastWithCov] at hcov ⊢
    simp only [Bool.and_eq_true] at hcov
    rcases hcov with ⟨⟨⟨⟨⟨⟨⟨hkil, hknil⟩, hcTh⟩, hcR0⟩, hcCos⟩, hcNorm⟩, hcAlpha⟩, hcBeta⟩
    have hth : thetaBall.evalAt1 ⟨r1, r2, ilam⟩ = evalAt1Fast t0 t1 thetaBall :=
      evalAt1_eq_fast h0 h1 hcTh
    have hr0 : (((thetaBall.conj.mul ((yBall.smul (CBall.i.mul (ωc.mul gt1))).sub
        (((yBall.deriv ⟨r1, r2, ilam⟩).deriv ⟨r1, r2, ilam⟩).smul kt1))).add
        (((thetaBall.deriv ⟨r1, r2, ilam⟩).smul (kt2.sub kt1)).mul
          ((yBall.deriv ⟨r1, r2, ilam⟩).sub (thetaBall.smul nu)).conj)).int1u ⟨r1, r2, ilam⟩) =
        int1uFast t0 t1 ⟨r1, r2, ilam⟩
          ((thetaBall.conj.mul ((yBall.smul (CBall.i.mul (ωc.mul gt1))).sub
            (((yBall.deriv ⟨r1, r2, ilam⟩).deriv ⟨r1, r2, ilam⟩).smul kt1))).add
            (((thetaBall.deriv ⟨r1, r2, ilam⟩).smul (kt2.sub kt1)).mul
              ((yBall.deriv ⟨r1, r2, ilam⟩).sub (thetaBall.smul nu)).conj)) :=
      int1u_eq_fast h0 h1 hcR0
    have hil1 : ilam.exp = getExp t0 t1 ExpKey.kil := by
      rw [← evalKey_kil_eq r1 r2 ilam]; exact evalKey_exp_eq_getExp h0 h1 hkil
    have hil2 : ilam.neg.exp = getExp t0 t1 ExpKey.knil := by
      rw [← evalKey_knil_eq r1 r2 ilam]; exact evalKey_exp_eq_getExp h0 h1 hknil
    have hcos : ExpBall.cosOneSub ⟨r1, r2, ilam⟩ = cosOneSubFast t0 t1 :=
      cosOneSub_eq_fast h0 h1 hkil hknil
    rw [hth, hr0, hil1, hil2, hcos]
    rw [integrate01_eq_fast h0 h1 hcCos]
    rw [integrate01_eq_fast h0 h1 hcNorm]
    rw [integrate01_eq_fast h0 h1 hcAlpha, integrate01_eq_fast h0 h1 hcBeta]

/-! ### Section 2: Base Mode Construction, Box Containment, and Certified Signs -/

private def cballCosh (a : CBall) : CBall :=
  (a.exp.add a.neg.exp).divNat 2

private theorem cballCosh_contains {a : CBall} (hs1 : a.expSafe = true)
    (hs2 : a.neg.expSafe = true) {z : ℂ} (hz : a.contains z) :
    (cballCosh a).contains (Complex.cosh z) := by
  have heq : (Complex.exp z + Complex.exp (-z)) / (2 : ℕ) = Complex.cosh z := by
    rw [Complex.cosh]; norm_cast
  rw [cballCosh, ← heq]
  exact CBall.divNat_contains (d := 2) (by decide)
    (CBall.add_contains (CBall.exp_contains_of_expSafe hs1 hz)
      (CBall.exp_contains_of_expSafe hs2 (CBall.neg_contains hz)))

private def cballSinh (a : CBall) : CBall :=
  (a.exp.sub a.neg.exp).divNat 2

private theorem cballSinh_contains {a : CBall} (hs1 : a.expSafe = true)
    (hs2 : a.neg.expSafe = true) {z : ℂ} (hz : a.contains z) :
    (cballSinh a).contains (Complex.sinh z) := by
  have heq : (Complex.exp z - Complex.exp (-z)) / (2 : ℕ) = Complex.sinh z := by
    rw [Complex.sinh]; norm_cast
  rw [cballSinh, ← heq]
  exact CBall.divNat_contains (d := 2) (by decide)
    (CBall.sub_contains (CBall.exp_contains_of_expSafe hs1 hz)
      (CBall.exp_contains_of_expSafe hs2 (CBall.neg_contains hz)))

private theorem baseTree_exp_eq {k : ExpKey} {x : CBall}
    (hx : baseEnvLit.evalKey k = x) (hlook : (baseTree.lookup k).isSome = true) :
    x.exp = baseTree.get k := by
  rcases Option.isSome_iff_exists.mp hlook with ⟨v, hv⟩
  have hget : baseTree.get k = v := by rw [ExpTree_get_eq, hv]; rfl
  rw [← hx, hget]
  exact baseTree.evalKey_exp_eq baseTree_ok hv

private def expLitR1 : CBall := baseTree.get ExpKey.kr1
private def expLitNR1 : CBall := baseTree.get ExpKey.knr1
private def expLitR2 : CBall := baseTree.get ExpKey.kr2
private def expLitNR2 : CBall := baseTree.get ExpKey.knr2
private def expLitS1 : CBall := baseTree.get ExpKey.ks1
private def expLitNS1 : CBall := baseTree.get ExpKey.kns1
private def expLitS2 : CBall := baseTree.get ExpKey.ks2
private def expLitNS2 : CBall := baseTree.get ExpKey.kns2

private theorem expLit_r1_eq : r1Lit.exp = expLitR1 :=
  baseTree_exp_eq (by decide) (by decide)
private theorem expLit_nr1_eq : r1Lit.neg.exp = expLitNR1 :=
  baseTree_exp_eq (by decide) (by decide)
private theorem expLit_r2_eq : r2Lit.exp = expLitR2 :=
  baseTree_exp_eq (by decide) (by decide)
private theorem expLit_nr2_eq : r2Lit.neg.exp = expLitNR2 :=
  baseTree_exp_eq (by decide) (by decide)
private theorem expLit_s1_eq : r1Lit.conj.exp = expLitS1 :=
  baseTree_exp_eq (by decide) (by decide)
private theorem expLit_ns1_eq : r1Lit.conj.neg.exp = expLitNS1 :=
  baseTree_exp_eq (by decide) (by decide)
private theorem expLit_s2_eq : r2Lit.conj.exp = expLitS2 :=
  baseTree_exp_eq (by decide) (by decide)
private theorem expLit_ns2_eq : r2Lit.conj.neg.exp = expLitNS2 :=
  baseTree_exp_eq (by decide) (by decide)

private def ch1Ball : CBall := cballCosh r1Ball
private def sh1Ball : CBall := cballSinh r1Ball
private def ch2Ball : CBall := cballCosh r2Ball
private def sh2Ball : CBall := cballSinh r2Ball
private def ch1cBall : CBall := cballCosh r1Ball.conj
private def sh1cBall : CBall := cballSinh r1Ball.conj
private def ch2cBall : CBall := cballCosh r2Ball.conj
private def sh2cBall : CBall := cballSinh r2Ball.conj
private def m11Ball : CBall := (r1Ball.mul sh1Ball).sub (r2Ball.mul sh2Ball)
private def m12Ball : CBall := (b2Ball.mul ch1Ball).sub (b1Ball.mul ch2Ball)
private def ma11Ball : CBall := (b1Ball.conj.mul ch1cBall).sub (b2Ball.conj.mul ch2cBall)
private def ma12Ball : CBall :=
  (b1Ball.conj.mul b2Ball.conj).mul
    ((sh1cBall.div r1Ball.conj).sub (sh2cBall.div r2Ball.conj))

private def thetaRawBall : ExpBall :=
  ExpBall.fourTermBall ExpKey.kr1 ExpKey.knr1 ExpKey.kr2 ExpKey.knr2
    m12Ball ((m11Ball.mul b2Ball).div r1Ball).neg m12Ball.neg ((m11Ball.mul b1Ball).div r2Ball)

private def yRawBall : ExpBall :=
  let muDivK := muBall.div k20Ball
  let iwmu := (wcBall.mulI).mul muBall
  ExpBall.fourTermBall ExpKey.kr1 ExpKey.knr1 ExpKey.kr2 ExpKey.knr2
    (m11Ball.mul muDivK).neg
    ((((m12Ball.mul k20Ball).mul b1Ball).mul r1Ball).div iwmu)
    (m11Ball.mul muDivK)
    (((((m12Ball.mul k20Ball).mul b2Ball).mul r2Ball).div iwmu).neg)

private def psiThetaBall : ExpBall :=
  ExpBall.fourTermBall ExpKey.ks1 ExpKey.kns1 ExpKey.ks2 ExpKey.kns2
    ma12Ball ((ma11Ball.mul b2Ball.conj).div r1Ball.conj).neg
    ma12Ball.neg ((ma11Ball.mul b1Ball.conj).div r2Ball.conj)

private def psiYBall : ExpBall :=
  let muDivK := muBall.div k20Ball
  let niwmu := ((wcBall.mulI).mul muBall).neg
  ExpBall.fourTermBall ExpKey.ks1 ExpKey.kns1 ExpKey.ks2 ExpKey.kns2
    (ma11Ball.mul muDivK).neg
    ((((ma12Ball.mul k20Ball).mul b1Ball.conj).mul r1Ball.conj).div niwmu)
    (ma11Ball.mul muDivK)
    (((((ma12Ball.mul k20Ball).mul b2Ball.conj).mul r2Ball.conj).div niwmu).neg)

private def ch1Fast : CBall := (expLitR1.add expLitNR1).divNat 2
private def sh1Fast : CBall := (expLitR1.sub expLitNR1).divNat 2
private def ch2Fast : CBall := (expLitR2.add expLitNR2).divNat 2
private def sh2Fast : CBall := (expLitR2.sub expLitNR2).divNat 2
private def ch1cFast : CBall := (expLitS1.add expLitNS1).divNat 2
private def sh1cFast : CBall := (expLitS1.sub expLitNS1).divNat 2
private def ch2cFast : CBall := (expLitS2.add expLitNS2).divNat 2
private def sh2cFast : CBall := (expLitS2.sub expLitNS2).divNat 2
private def m11Fast : CBall := (r1Lit.mul sh1Fast).sub (r2Lit.mul sh2Fast)
private def m12Fast : CBall := (b2Lit.mul ch1Fast).sub (b1Lit.mul ch2Fast)
private def ma11Fast : CBall := (b1Lit.conj.mul ch1cFast).sub (b2Lit.conj.mul ch2cFast)
private def ma12Fast : CBall :=
  (b1Lit.conj.mul b2Lit.conj).mul
    ((sh1cFast.div r1Lit.conj).sub (sh2cFast.div r2Lit.conj))

private def thetaRawFast : ExpBall :=
  ExpBall.fourTermBall ExpKey.kr1 ExpKey.knr1 ExpKey.kr2 ExpKey.knr2
    m12Fast ((m11Fast.mul b2Lit).div r1Lit).neg m12Fast.neg ((m11Fast.mul b1Lit).div r2Lit)

private def yRawFast : ExpBall :=
  let muDivK := muLit.div k20Ball
  let iwmu := (wcBall.mulI).mul muLit
  ExpBall.fourTermBall ExpKey.kr1 ExpKey.knr1 ExpKey.kr2 ExpKey.knr2
    (m11Fast.mul muDivK).neg
    ((((m12Fast.mul k20Ball).mul b1Lit).mul r1Lit).div iwmu)
    (m11Fast.mul muDivK)
    (((((m12Fast.mul k20Ball).mul b2Lit).mul r2Lit).div iwmu).neg)

private def psiThetaFast : ExpBall :=
  ExpBall.fourTermBall ExpKey.ks1 ExpKey.kns1 ExpKey.ks2 ExpKey.kns2
    ma12Fast ((ma11Fast.mul b2Lit.conj).div r1Lit.conj).neg
    ma12Fast.neg ((ma11Fast.mul b1Lit.conj).div r2Lit.conj)

private def psiYFast : ExpBall :=
  let muDivK := muLit.div k20Ball
  let niwmu := ((wcBall.mulI).mul muLit).neg
  ExpBall.fourTermBall ExpKey.ks1 ExpKey.kns1 ExpKey.ks2 ExpKey.kns2
    (ma11Fast.mul muDivK).neg
    ((((ma12Fast.mul k20Ball).mul b1Lit.conj).mul r1Lit.conj).div niwmu)
    (ma11Fast.mul muDivK)
    (((((ma12Fast.mul k20Ball).mul b2Lit.conj).mul r2Lit.conj).div niwmu).neg)

private theorem ch1Ball_eq : ch1Ball = ch1Fast := by
  rw [ch1Ball, cballCosh, r1Ball_eq, expLit_r1_eq, expLit_nr1_eq]; rfl
private theorem sh1Ball_eq : sh1Ball = sh1Fast := by
  rw [sh1Ball, cballSinh, r1Ball_eq, expLit_r1_eq, expLit_nr1_eq]; rfl
private theorem ch2Ball_eq : ch2Ball = ch2Fast := by
  rw [ch2Ball, cballCosh, r2Ball_eq, expLit_r2_eq, expLit_nr2_eq]; rfl
private theorem sh2Ball_eq : sh2Ball = sh2Fast := by
  rw [sh2Ball, cballSinh, r2Ball_eq, expLit_r2_eq, expLit_nr2_eq]; rfl
private theorem ch1cBall_eq : ch1cBall = ch1cFast := by
  rw [ch1cBall, cballCosh, r1Ball_eq, expLit_s1_eq, expLit_ns1_eq]; rfl
private theorem sh1cBall_eq : sh1cBall = sh1cFast := by
  rw [sh1cBall, cballSinh, r1Ball_eq, expLit_s1_eq, expLit_ns1_eq]; rfl
private theorem ch2cBall_eq : ch2cBall = ch2cFast := by
  rw [ch2cBall, cballCosh, r2Ball_eq, expLit_s2_eq, expLit_ns2_eq]; rfl
private theorem sh2cBall_eq : sh2cBall = sh2cFast := by
  rw [sh2cBall, cballSinh, r2Ball_eq, expLit_s2_eq, expLit_ns2_eq]; rfl
private theorem m11Ball_eq : m11Ball = m11Fast := by
  rw [m11Ball, r1Ball_eq, r2Ball_eq, sh1Ball_eq, sh2Ball_eq]; rfl
private theorem m12Ball_eq : m12Ball = m12Fast := by
  rw [m12Ball, b1Ball_eq, b2Ball_eq, ch1Ball_eq, ch2Ball_eq]; rfl
private theorem ma11Ball_eq : ma11Ball = ma11Fast := by
  rw [ma11Ball, b1Ball_eq, b2Ball_eq, ch1cBall_eq, ch2cBall_eq]; rfl
private theorem ma12Ball_eq : ma12Ball = ma12Fast := by
  rw [ma12Ball, b1Ball_eq, b2Ball_eq, r1Ball_eq, r2Ball_eq, sh1cBall_eq, sh2cBall_eq]; rfl

private theorem thetaRawBall_eq : thetaRawBall = thetaRawFast := by
  rw [thetaRawBall, m11Ball_eq, m12Ball_eq, b1Ball_eq, b2Ball_eq, r1Ball_eq, r2Ball_eq]; rfl
private theorem yRawBall_eq : yRawBall = yRawFast := by
  rw [yRawBall, m11Ball_eq, m12Ball_eq, muBall_eq, b1Ball_eq, b2Ball_eq, r1Ball_eq, r2Ball_eq]
  rfl
private theorem psiThetaBall_eq : psiThetaBall = psiThetaFast := by
  rw [psiThetaBall, ma11Ball_eq, ma12Ball_eq, b1Ball_eq, b2Ball_eq, r1Ball_eq, r2Ball_eq]; rfl
private theorem psiYBall_eq : psiYBall = psiYFast := by
  rw [psiYBall, ma11Ball_eq, ma12Ball_eq, muBall_eq, b1Ball_eq, b2Ball_eq, r1Ball_eq, r2Ball_eq]
  rfl

private def baseEnvBall : ExpEnvBall := ⟨r1Ball, r2Ball, CBall.zero⟩
private def y1InvBall : CBall := (yRawBall.evalAt1 baseEnvBall).inv
private def yBall : ExpBall := yRawBall.smul y1InvBall
private def thetaBall : ExpBall := thetaRawBall.smul y1InvBall

private theorem baseEnvBall_eq : baseEnvBall = baseEnvLit := by
  rw [baseEnvBall, r1Ball_eq, r2Ball_eq]; rfl

private theorem ExpBall_evalAt1_eq (B : ExpEnvBall) (A : ExpBall) :
    A.evalAt1 B =
      A.foldl
        (fun acc t ↦
          let val := t.c0.add t.c1
          let term := if t.key == ExpKey.zero then val else val.mul (B.evalKey t.key).exp
          acc.add term)
        CBall.zero := rfl

private theorem ExpEnvBall_evalKey_k5_eq (r1 r2 ilam : CBall) (k : ExpKey) :
    (ExpEnvBall.mk r1 r2 ilam).evalKey k =
      let a1 := ExpEnvBall.addTermIf CBall.zero k.k1 r1
      let a2 := ExpEnvBall.addTermIf a1 k.k2 r2
      let a3 := ExpEnvBall.addTermIf a2 k.k3 r1.conj
      let a4 := ExpEnvBall.addTermIf a3 k.k4 r2.conj
      if k.k5 = 0 then a4 else a4.add (ilam.scaleInt k.k5) := rfl

private theorem evalAt1_zero_ilam {r1 r2 ilam : CBall} {A : ExpBall}
    (hk5 : A.all (fun t ↦ t.key.k5 == 0) = true) :
    A.evalAt1 ⟨r1, r2, CBall.zero⟩ = A.evalAt1 ⟨r1, r2, ilam⟩ := by
  rw [ExpBall_evalAt1_eq, ExpBall_evalAt1_eq]
  dsimp only
  have gen : ∀ (acc : CBall) (L : ExpBall),
      L.all (fun t ↦ t.key.k5 == 0) = true →
      L.foldl (fun a t ↦ a.add (if t.key == ExpKey.zero then t.c0.add t.c1
        else (t.c0.add t.c1).mul ((ExpEnvBall.mk r1 r2 CBall.zero).evalKey t.key).exp)) acc =
      L.foldl (fun a t ↦ a.add (if t.key == ExpKey.zero then t.c0.add t.c1
        else (t.c0.add t.c1).mul ((ExpEnvBall.mk r1 r2 ilam).evalKey t.key).exp)) acc := by
    intro acc L hL
    induction L generalizing acc with
    | nil => simp only [List.foldl_nil]
    | cons t ts ih =>
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hL
      have hevk : (ExpEnvBall.mk r1 r2 CBall.zero).evalKey t.key =
          (ExpEnvBall.mk r1 r2 ilam).evalKey t.key := by
        rw [ExpEnvBall_evalKey_k5_eq, ExpEnvBall_evalKey_k5_eq]
        simp only [hL.1, ↓reduceIte]
      rw [List.foldl_cons, List.foldl_cons]
      have harg :
          acc.add (if t.key == ExpKey.zero then t.c0.add t.c1
            else (t.c0.add t.c1).mul ((ExpEnvBall.mk r1 r2 CBall.zero).evalKey t.key).exp) =
          acc.add (if t.key == ExpKey.zero then t.c0.add t.c1
            else (t.c0.add t.c1).mul ((ExpEnvBall.mk r1 r2 ilam).evalKey t.key).exp) := by
        rw [hevk]
      rw [harg]
      exact ih _ hL.2
  exact gen CBall.zero A hk5

private theorem evalAt1_base_fast {A : ExpBall}
    (hk5 : A.all (fun t ↦ t.key.k5 == 0) = true)
    (hcov : A.all (fun t ↦ t.key == ExpKey.zero || hasExp baseTree iso1IlamTree t.key) = true) :
    A.evalAt1 baseEnvLit = evalAt1Fast baseTree iso1IlamTree A := by
  have hbase : baseEnvLit = ⟨r1Lit, r2Lit, CBall.zero⟩ := rfl
  rw [hbase, evalAt1_zero_ilam hk5]
  exact evalAt1_eq_fast baseTree_ok iso1IlamTree_ok hcov

private def y1InvFast : CBall := (evalAt1Fast baseTree iso1IlamTree yRawFast).inv
private def yFast : ExpBall := yRawFast.smul y1InvFast
private def thetaFast : ExpBall := thetaRawFast.smul y1InvFast

private theorem yRaw_evalAt1_eq :
    yRawBall.evalAt1 baseEnvBall = evalAt1Fast baseTree iso1IlamTree yRawFast := by
  rw [yRawBall_eq, baseEnvBall_eq]
  exact evalAt1_base_fast (by decide) (by decide)

private theorem psiY_evalAt1_eq :
    psiYBall.evalAt1 baseEnvBall = evalAt1Fast baseTree iso1IlamTree psiYFast := by
  rw [psiYBall_eq, baseEnvBall_eq]
  exact evalAt1_base_fast (by decide) (by decide)

private theorem y1InvBall_eq : y1InvBall = y1InvFast := by
  rw [y1InvBall, yRaw_evalAt1_eq]; rfl
private theorem yBall_eq : yBall = yFast := by
  rw [yBall, yRawBall_eq, y1InvBall_eq]; rfl
private theorem thetaBall_eq : thetaBall = thetaFast := by
  rw [thetaBall, thetaRawBall_eq, y1InvBall_eq]; rfl

private def isoInput (gt1B : CBall) : HopfCBallInput where
  Benv := ⟨r1Ball, r2Ball, ilamIsoBall gt1B⟩
  kt1 := k20Ball
  kt2 := k20Ball
  gt1 := gt1B
  gt3 := gt3Ball
  nu := nuBall
  Fc := fcBall
  ωc := wcBall
  yBall := yBall
  thetaBall := thetaBall
  psiYBall := psiYBall
  psiThetaBall := psiThetaBall

private def anisoInput (gt1B : CBall) : HopfCBallInput where
  Benv := ⟨r1Ball, r2Ball, ilamAnisoBall gt1B⟩
  kt1 := kt1AnisoBall
  kt2 := CBall.ofInt 80
  gt1 := gt1B
  gt3 := CBall.one.divNat 80
  nu := nuAnisoBall
  Fc := fcAnisoBall
  ωc := wcAnisoBall
  yBall := yBall
  thetaBall := thetaBall.smul (CBall.ofInt 2)
  psiYBall := psiYBall
  psiThetaBall := psiThetaBall.smul (CBall.ofInt 2)

private def iso1FastInput : HopfCBallInput where
  Benv := ⟨r1Lit, r2Lit, iso1IlamLit⟩
  kt1 := k20Ball
  kt2 := k20Ball
  gt1 := CBall.one
  gt3 := gt3Ball
  nu := nuLit
  Fc := fcBall
  ωc := wcBall
  yBall := yFast
  thetaBall := thetaFast
  psiYBall := psiYFast
  psiThetaBall := psiThetaFast

private def isoHalfFastInput : HopfCBallInput where
  Benv := ⟨r1Lit, r2Lit, isoHalfIlamLit⟩
  kt1 := k20Ball
  kt2 := k20Ball
  gt1 := CBall.one.divNat 2
  gt3 := gt3Ball
  nu := nuLit
  Fc := fcBall
  ωc := wcBall
  yBall := yFast
  thetaBall := thetaFast
  psiYBall := psiYFast
  psiThetaBall := psiThetaFast

private def aniso1FastInput : HopfCBallInput where
  Benv := ⟨r1Lit, r2Lit, aniso1IlamLit⟩
  kt1 := kt1AnisoLit
  kt2 := CBall.ofInt 80
  gt1 := CBall.one
  gt3 := CBall.one.divNat 80
  nu := nuAnisoLit
  Fc := fcAnisoBall
  ωc := wcAnisoBall
  yBall := yFast
  thetaBall := thetaFast.smul (CBall.ofInt 2)
  psiYBall := psiYFast
  psiThetaBall := psiThetaFast.smul (CBall.ofInt 2)

private theorem isoInput_1_eq : isoInput CBall.one = iso1FastInput := by
  rw [isoInput, r1Ball_eq, r2Ball_eq, iso1Ilam_eq, nuBall_eq, yBall_eq, thetaBall_eq,
    psiYBall_eq, psiThetaBall_eq]
  rfl

private theorem isoInput_half_eq : isoInput (CBall.one.divNat 2) = isoHalfFastInput := by
  rw [isoInput, r1Ball_eq, r2Ball_eq, isoHalfIlam_eq, nuBall_eq, yBall_eq, thetaBall_eq,
    psiYBall_eq, psiThetaBall_eq]
  rfl

private theorem anisoInput_1_eq : anisoInput CBall.one = aniso1FastInput := by
  rw [anisoInput, r1Ball_eq, r2Ball_eq, aniso1Ilam_eq, kt1AnisoBall_eq, nuAnisoBall_eq,
    yBall_eq, thetaBall_eq, psiYBall_eq, psiThetaBall_eq]
  rfl

private theorem ball_guards_lit :
    discBall.canRhpSqrt = true ∧
    z1Ball.canRhpSqrt = true ∧
    z2Ball.canRhpSqrt = true ∧
    k20Ball.canInv = true ∧
    r1Lit.expSafe = true ∧
    r1Lit.neg.expSafe = true ∧
    r2Lit.expSafe = true ∧
    r2Lit.neg.expSafe = true ∧
    r1Lit.conj.expSafe = true ∧
    r1Lit.conj.neg.expSafe = true ∧
    r2Lit.conj.expSafe = true ∧
    r2Lit.conj.neg.expSafe = true ∧
    r1Lit.conj.canInv = true ∧
    r2Lit.conj.canInv = true ∧
    ((wcBall.mulI).mul muLit).canInv = true ∧
    ((wcBall.mulI).mul muLit).neg.canInv = true ∧
    r1Lit.canInv = true ∧
    r2Lit.canInv = true ∧
    yRawFast.allExpSafe baseEnvLit = true ∧
    (evalAt1Fast baseTree iso1IlamTree yRawFast).canInv = true ∧
    psiYFast.allExpSafe baseEnvLit = true ∧
    (evalAt1Fast baseTree iso1IlamTree psiYFast).neZero = true := by
  decide

private theorem ball_guards_1 :
    discBall.canRhpSqrt = true ∧
    z1Ball.canRhpSqrt = true ∧
    z2Ball.canRhpSqrt = true ∧
    k20Ball.canInv = true ∧
    r1Ball.expSafe = true ∧
    r1Ball.neg.expSafe = true ∧
    r2Ball.expSafe = true ∧
    r2Ball.neg.expSafe = true ∧
    r1Ball.conj.expSafe = true ∧
    r1Ball.conj.neg.expSafe = true ∧
    r2Ball.conj.expSafe = true ∧
    r2Ball.conj.neg.expSafe = true ∧
    r1Ball.conj.canInv = true ∧
    r2Ball.conj.canInv = true ∧
    ((wcBall.mulI).mul muBall).canInv = true ∧
    ((wcBall.mulI).mul muBall).neg.canInv = true ∧
    r1Ball.canInv = true ∧
    r2Ball.canInv = true ∧
    yRawBall.allExpSafe baseEnvBall = true ∧
    (yRawBall.evalAt1 baseEnvBall).canInv = true ∧
    psiYBall.allExpSafe baseEnvBall = true ∧
    (psiYBall.evalAt1 baseEnvBall).neZero = true := by
  rw [r1Ball_eq, r2Ball_eq, muBall_eq, yRawBall_eq, baseEnvBall_eq, psiYBall_eq]
  rw [← yRawBall_eq, ← baseEnvBall_eq, yRaw_evalAt1_eq, ← psiYBall_eq, psiY_evalAt1_eq]
  exact ball_guards_lit

private theorem fcBall_eq : fcBall = ⟨19730712081136, 0, 1099513⟩ := rfl
private theorem wcBall_eq : wcBall = ⟨77233202417860, 0, 1099513⟩ := rfl
private theorem k20Ball_eq : k20Ball = CBall.ofInt 20 := rfl
private theorem gt3Ball_eq : gt3Ball = CBall.one.divNat 20 := rfl
private theorem nuBall_def_eq : nuBall = CBall.one.sub (fcBall.divNat 20) := rfl
private theorem discBall_eq : discBall = (fcBall.mul fcBall).sub ((wcBall.scaleNat 4).mulI) := rfl
private theorem sqrtDiscBall_eq' : sqrtDiscBall = discBall.rhpSqrt := rfl
private theorem sumBall_eq : sumBall = fcBall.neg.add (wcBall.divNat 10).mulI := rfl
private theorem z1Ball_eq' : z1Ball = (sumBall.add sqrtDiscBall).divNat 2 := rfl
private theorem z2Ball_eq' : z2Ball = (sumBall.sub sqrtDiscBall).divNat 2 := rfl
private theorem r1Ball_def_eq : r1Ball = z1Ball.rhpSqrt := rfl
private theorem r2Ball_def_eq : r2Ball = z2Ball.rhpSqrt := rfl
private theorem muBall_def_eq : muBall = (k20Ball.mul nuBall).add fcBall := rfl
private theorem zBall_eq : zBall = (muBall.mul nuBall).add ((wcBall.mul gt3Ball).mulI) := rfl
private theorem shiftBall_eq' : shiftBall = zBall.sub ((muBall.mul muBall).div k20Ball) := rfl
private theorem b1Ball_def_eq : b1Ball = shiftBall.sub (r1Ball.mul r1Ball) := rfl
private theorem b2Ball_def_eq : b2Ball = shiftBall.sub (r2Ball.mul r2Ball) := rfl
private theorem cballScale_eq : cballScale = 1099511627776 := rfl

private theorem fcBall_contains {Fc : ℝ} (h : |Fc - hopfFcCenter| < hopfBallRho) :
    fcBall.contains (Fc : ℂ) := by
  rw [CBall.contains_def, fcBall_eq, CBall.center_def, CBall.radius_def]
  have hsub : (Fc : ℂ) - (((19730712081136 : ℤ) : ℂ) + Complex.I * ((0 : ℤ) : ℂ)) /
      (cballScale : ℂ) = ((Fc - (19730712081136 : ℝ) / (cballScale : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsub, Complex.norm_real, Real.norm_eq_abs]
  have herr : |hopfFcCenter - (19730712081136 : ℝ) / (cballScale : ℝ)| + hopfBallRho ≤
      ((1099513 : ℕ) : ℝ) / (cballScale : ℝ) := by
    rw [hopfFcCenter_def, hopfBallRho_def, cballScale_eq]; norm_num
  have htri : |Fc - (19730712081136 : ℝ) / (cballScale : ℝ)| ≤
      |Fc - hopfFcCenter| + |hopfFcCenter - (19730712081136 : ℝ) / (cballScale : ℝ)| := by
    simpa [sub_add_sub_cancel] using
      abs_add_le (Fc - hopfFcCenter) (hopfFcCenter - (19730712081136 : ℝ) / (cballScale : ℝ))
  linarith

private theorem wcBall_contains {ωc : ℝ} (h : |ωc - hopfWcCenter| < hopfBallRho) :
    wcBall.contains (ωc : ℂ) := by
  rw [CBall.contains_def, wcBall_eq, CBall.center_def, CBall.radius_def]
  have hsub : (ωc : ℂ) - (((77233202417860 : ℤ) : ℂ) + Complex.I * ((0 : ℤ) : ℂ)) /
      (cballScale : ℂ) = ((ωc - (77233202417860 : ℝ) / (cballScale : ℝ) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsub, Complex.norm_real, Real.norm_eq_abs]
  have herr : |hopfWcCenter - (77233202417860 : ℝ) / (cballScale : ℝ)| + hopfBallRho ≤
      ((1099513 : ℕ) : ℝ) / (cballScale : ℝ) := by
    rw [hopfWcCenter_def, hopfBallRho_def, cballScale_eq]; norm_num
  have htri : |ωc - (77233202417860 : ℝ) / (cballScale : ℝ)| ≤
      |ωc - hopfWcCenter| + |hopfWcCenter - (77233202417860 : ℝ) / (cballScale : ℝ)| := by
    simpa [sub_add_sub_cancel] using
      abs_add_le (ωc - hopfWcCenter) (hopfWcCenter - (77233202417860 : ℝ) / (cballScale : ℝ))
  linarith

private theorem benchmark_balls_sound {Fc ωc : ℝ}
    (hFcB : |Fc - hopfFcCenter| < hopfBallRho) (hωcB : |ωc - hopfWcCenter| < hopfBallRho) :
    fcBall.contains (Fc : ℂ) ∧ wcBall.contains (ωc : ℂ) ∧
      nuBall.contains ((1 - Fc / 20 : ℝ) : ℂ) ∧
      r1Ball.contains (hopfRootR1 Fc ωc) ∧ r2Ball.contains (hopfRootR2 Fc ωc) ∧
      adjointPsiYRaw 20 (1 / 20) (1 - Fc / 20) Fc ωc (hopfRootR1 Fc ωc) (hopfRootR2 Fc ωc) 1 ≠
        0 ∧
      (∀ (il : ℂ),
        PureEncloses ⟨hopfRootR1 Fc ωc, hopfRootR2 Fc ωc, il⟩ yBall
          (fun u ↦ primalYRaw 20 (1 / 20) (1 - Fc / 20) Fc ωc
            (hopfRootR1 Fc ωc) (hopfRootR2 Fc ωc) u /
            primalYRaw 20 (1 / 20) (1 - Fc / 20) Fc ωc
              (hopfRootR1 Fc ωc) (hopfRootR2 Fc ωc) 1) ∧
        PureEncloses ⟨hopfRootR1 Fc ωc, hopfRootR2 Fc ωc, il⟩ thetaBall
          (fun u ↦ primalThetaRaw 20 (1 / 20) (1 - Fc / 20) Fc ωc
            (hopfRootR1 Fc ωc) (hopfRootR2 Fc ωc) u /
            primalYRaw 20 (1 / 20) (1 - Fc / 20) Fc ωc
              (hopfRootR1 Fc ωc) (hopfRootR2 Fc ωc) 1) ∧
        PureEncloses ⟨hopfRootR1 Fc ωc, hopfRootR2 Fc ωc, il⟩ psiYBall
          (adjointPsiYRaw 20 (1 / 20) (1 - Fc / 20) Fc ωc
            (hopfRootR1 Fc ωc) (hopfRootR2 Fc ωc)) ∧
        PureEncloses ⟨hopfRootR1 Fc ωc, hopfRootR2 Fc ωc, il⟩ psiThetaBall
          (adjointPsiThetaRaw 20 (1 / 20) (1 - Fc / 20) Fc ωc
            (hopfRootR1 Fc ωc) (hopfRootR2 Fc ωc))) := by
  set nu := 1 - Fc / 20
  set r1 := hopfRootR1 Fc ωc
  set r2 := hopfRootR2 Fc ωc
  set Yraw := primalYRaw 20 (1 / 20) nu Fc ωc r1 r2
  set Θraw := primalThetaRaw 20 (1 / 20) nu Fc ωc r1 r2
  set Y : ℝ → ℂ := fun u ↦ Yraw u / Yraw 1
  set Θ : ℝ → ℂ := fun u ↦ Θraw u / Yraw 1
  set ΨY := adjointPsiYRaw 20 (1 / 20) nu Fc ωc r1 r2
  set ΨΘ := adjointPsiThetaRaw 20 (1 / 20) nu Fc ωc r1 r2
  have hguards := ball_guards_1
  rcases hguards with
    ⟨hg_disc, hg_z1, hg_z2, hg_k20, hg_r1e, hg_r1ne, hg_r2e, hg_r2ne, hg_r1ce, hg_r1cne,
      hg_r2ce, hg_r2cne, hg_r1ci, hg_r2ci, hg_iwmu, hg_niwmu, hg_r1i, hg_r2i, hg_ysafe,
      hg_y1i, hg_psisafe, hg_psinz⟩
  have hFcb := fcBall_contains hFcB
  have hWcb := wcBall_contains hωcB
  have h20 : k20Ball.contains (20 : ℂ) := by
    rw [k20Ball_eq, show (20 : ℂ) = ((20 : ℤ) : ℂ) by norm_num]
    exact CBall.ofInt_contains 20
  have h20_r : k20Ball.contains ((20 : ℝ) : ℂ) := by simpa using h20
  have hgt3b : gt3Ball.contains ((1 / 20 : ℝ) : ℂ) := by
    rw [gt3Ball_eq, show ((1 / 20 : ℝ) : ℂ) = 1 / ((20 : ℕ) : ℂ) by norm_num]
    exact CBall.divNat_contains (d := 20) (by decide) CBall.one_contains
  have hnub : nuBall.contains (nu : ℂ) := by
    rw [nuBall_def_eq, show (nu : ℂ) = 1 - (Fc : ℂ) / ((20 : ℕ) : ℂ) by
      simp only [nu]; push_cast; rfl]
    exact CBall.sub_contains CBall.one_contains
      (CBall.divNat_contains (d := 20) (by decide) hFcb)
  have hdisc : discBall.contains (((Fc ^ 2 : ℝ) : ℂ) - 4 * Complex.I * (ωc : ℂ)) := by
    rw [discBall_eq, show ((Fc ^ 2 : ℝ) : ℂ) - 4 * Complex.I * (ωc : ℂ) =
        (Fc : ℂ) * (Fc : ℂ) - Complex.I * (((4 : ℕ) : ℂ) * (ωc : ℂ)) by push_cast; ring]
    exact CBall.sub_contains (CBall.mul_contains hFcb hFcb)
      (CBall.mulI_contains (CBall.scaleNat_contains 4 hWcb))
  have hsd : sqrtDiscBall.contains (sqrtDisc Fc ωc) := by
    rw [sqrtDiscBall_eq', sqrtDisc_def]
    exact (CBall.rhpSqrt_contains hg_disc hdisc).2
  have hsum : sumBall.contains (hopfSpectralSum Fc ωc) := by
    rw [sumBall_eq, hopfSpectralSum_def,
      show ((-Fc : ℝ) : ℂ) + Complex.I * ((ωc / 10 : ℝ) : ℂ) =
        -(Fc : ℂ) + Complex.I * ((ωc : ℂ) / ((10 : ℕ) : ℂ)) by push_cast; ring]
    exact CBall.add_contains (CBall.neg_contains hFcb)
      (CBall.mulI_contains (CBall.divNat_contains (d := 10) (by decide) hWcb))
  have hr1b : r1Ball.contains r1 := by
    rw [r1Ball_def_eq]; dsimp only [r1]; rw [hopfRootR1_def]
    rw [show (hopfSpectralSum Fc ωc + sqrtDisc Fc ωc) / 2 =
        (hopfSpectralSum Fc ωc + sqrtDisc Fc ωc) / ((2 : ℕ) : ℂ) by norm_num]
    exact (CBall.rhpSqrt_contains hg_z1
      (CBall.divNat_contains (d := 2) (by decide) (CBall.add_contains hsum hsd))).2
  have hr2b : r2Ball.contains r2 := by
    rw [r2Ball_def_eq]; dsimp only [r2]; rw [hopfRootR2_def]
    rw [show (hopfSpectralSum Fc ωc - sqrtDisc Fc ωc) / 2 =
        (hopfSpectralSum Fc ωc - sqrtDisc Fc ωc) / ((2 : ℕ) : ℂ) by norm_num]
    exact (CBall.rhpSqrt_contains hg_z2
      (CBall.divNat_contains (d := 2) (by decide) (CBall.sub_contains hsum hsd))).2
  have hmub : muBall.contains (anisoMu 20 nu Fc : ℂ) := by
    rw [muBall_def_eq, anisoMu_def, Complex.ofReal_add, Complex.ofReal_mul]
    exact CBall.add_contains (CBall.mul_contains h20_r hnub) hFcb
  have hzb : zBall.contains (primalSpectralZ 20 (1 / 20) nu Fc ωc) := by
    rw [zBall_eq, primalSpectralZ_def,
      show ((anisoMu 20 nu Fc * nu : ℝ) : ℂ) + Complex.I * ((ωc * (1 / 20) : ℝ) : ℂ) =
        (anisoMu 20 nu Fc : ℂ) * (nu : ℂ) + Complex.I * ((ωc : ℂ) * ((1 / 20 : ℝ) : ℂ)) by
        push_cast; rfl]
    exact CBall.add_contains (CBall.mul_contains hmub hnub)
      (CBall.mulI_contains (CBall.mul_contains hWcb hgt3b))
  have hshb : shiftBall.contains
      (primalSpectralZ 20 (1 / 20) nu Fc ωc - ((anisoMu 20 nu Fc ^ 2 / 20 : ℝ) : ℂ)) := by
    rw [shiftBall_eq', show ((anisoMu 20 nu Fc ^ 2 / 20 : ℝ) : ℂ) =
        ((anisoMu 20 nu Fc : ℂ) * (anisoMu 20 nu Fc : ℂ)) / (20 : ℂ) by push_cast; ring]
    exact CBall.sub_contains hzb (CBall.div_contains hg_k20 (CBall.mul_contains hmub hmub) h20)
  have hb1b : b1Ball.contains (primalSpectralB1 20 (1 / 20) nu Fc ωc r1) := by
    rw [b1Ball_def_eq, primalSpectralB1_def, pow_two r1]
    exact CBall.sub_contains hshb (CBall.mul_contains hr1b hr1b)
  have hb2b : b2Ball.contains (primalSpectralB2 20 (1 / 20) nu Fc ωc r2) := by
    rw [b2Ball_def_eq, primalSpectralB2_def, pow_two r2]
    exact CBall.sub_contains hshb (CBall.mul_contains hr2b hr2b)
  have hch1b : ch1Ball.contains (Complex.cosh r1) := by
    rw [ch1Ball]; exact cballCosh_contains hg_r1e hg_r1ne hr1b
  have hsh1b : sh1Ball.contains (Complex.sinh r1) := by
    rw [sh1Ball]; exact cballSinh_contains hg_r1e hg_r1ne hr1b
  have hch2b : ch2Ball.contains (Complex.cosh r2) := by
    rw [ch2Ball]; exact cballCosh_contains hg_r2e hg_r2ne hr2b
  have hsh2b : sh2Ball.contains (Complex.sinh r2) := by
    rw [sh2Ball]; exact cballSinh_contains hg_r2e hg_r2ne hr2b
  have hch1cb : ch1cBall.contains (Complex.cosh (star r1)) := by
    rw [ch1cBall]; exact cballCosh_contains hg_r1ce hg_r1cne (CBall.conj_contains hr1b)
  have hsh1cb : sh1cBall.contains (Complex.sinh (star r1)) := by
    rw [sh1cBall]; exact cballSinh_contains hg_r1ce hg_r1cne (CBall.conj_contains hr1b)
  have hch2cb : ch2cBall.contains (Complex.cosh (star r2)) := by
    rw [ch2cBall]; exact cballCosh_contains hg_r2ce hg_r2cne (CBall.conj_contains hr2b)
  have hsh2cb : sh2cBall.contains (Complex.sinh (star r2)) := by
    rw [sh2cBall]; exact cballSinh_contains hg_r2ce hg_r2cne (CBall.conj_contains hr2b)
  have hm11b : m11Ball.contains (primalMatrix11 r1 r2) := by
    rw [m11Ball, primalMatrix11_def]
    exact CBall.sub_contains (CBall.mul_contains hr1b hsh1b) (CBall.mul_contains hr2b hsh2b)
  have hm12b : m12Ball.contains (primalMatrix12 20 (1 / 20) nu Fc ωc r1 r2) := by
    rw [m12Ball, primalMatrix12_def]
    exact CBall.sub_contains (CBall.mul_contains hb2b hch1b) (CBall.mul_contains hb1b hch2b)
  have hma11b : ma11Ball.contains (adjointMatrix11 20 (1 / 20) nu Fc ωc r1 r2) := by
    rw [ma11Ball, adjointMatrix11_def]
    exact CBall.sub_contains (CBall.mul_contains (CBall.conj_contains hb1b) hch1cb)
      (CBall.mul_contains (CBall.conj_contains hb2b) hch2cb)
  have hma12b : ma12Ball.contains (adjointMatrix12 20 (1 / 20) nu Fc ωc r1 r2) := by
    rw [ma12Ball, adjointMatrix12_def]
    exact CBall.mul_contains
      (CBall.mul_contains (CBall.conj_contains hb1b) (CBall.conj_contains hb2b))
      (CBall.sub_contains (CBall.div_contains hg_r1ci hsh1cb (CBall.conj_contains hr1b))
        (CBall.div_contains hg_r2ci hsh2cb (CBall.conj_contains hr2b)))
  have hyRaw_pe : ∀ il : ℂ, PureEncloses ⟨r1, r2, il⟩ yRawBall Yraw := fun il ↦ by
    have hiwmu : ((wcBall.mulI).mul muBall).contains
        (Complex.I * (ωc : ℂ) * (anisoMu 20 nu Fc : ℂ)) :=
      CBall.mul_contains (CBall.mulI_contains hWcb) hmub
    have hmudiv : (muBall.div k20Ball).contains ((anisoMu 20 nu Fc : ℂ) / (20 : ℂ)) :=
      CBall.div_contains hg_k20 hmub h20
    have h20c : k20Ball.contains ((20 : ℝ) : ℂ) := h20_r
    have hc1 := CBall.neg_contains (CBall.mul_contains hm11b hmudiv)
    have hc2 := CBall.div_contains hg_iwmu
      (CBall.mul_contains (CBall.mul_contains (CBall.mul_contains hm12b h20c) hb1b) hr1b) hiwmu
    have hc3 := CBall.mul_contains hm11b hmudiv
    have hc4 := CBall.neg_contains (CBall.div_contains hg_iwmu
      (CBall.mul_contains (CBall.mul_contains (CBall.mul_contains hm12b h20c) hb2b) hr2b) hiwmu)
    rw [yRawBall]
    exact (ExpBall.fourTermBall_primal_pureEncloses ⟨r1, r2, il⟩ hc1 hc2 hc3 hc4).congr
      fun u ↦ by simp only [Yraw, primalYRaw_eq_fourTerm, Complex.ofReal_ofNat]
  have hΘRaw_pe : ∀ il : ℂ, PureEncloses ⟨r1, r2, il⟩ thetaRawBall Θraw := fun il ↦ by
    have hc2 := CBall.neg_contains (CBall.div_contains hg_r1i (CBall.mul_contains hm11b hb2b) hr1b)
    have hc3 := CBall.neg_contains hm12b
    have hc4 := CBall.div_contains hg_r2i (CBall.mul_contains hm11b hb1b) hr2b
    rw [thetaRawBall]
    exact (ExpBall.fourTermBall_primal_pureEncloses ⟨r1, r2, il⟩ hm12b hc2 hc3 hc4).congr
      fun u ↦ by simp only [Θraw, primalThetaRaw_eq_fourTerm]
  have hΨY_pe : ∀ il : ℂ, PureEncloses ⟨r1, r2, il⟩ psiYBall ΨY := fun il ↦ by
    have hiwmu : (((wcBall.mulI).mul muBall).neg).contains
        (-(Complex.I * (ωc : ℂ) * (anisoMu 20 nu Fc : ℂ))) :=
      CBall.neg_contains (CBall.mul_contains (CBall.mulI_contains hWcb) hmub)
    have hmudiv : (muBall.div k20Ball).contains ((anisoMu 20 nu Fc : ℂ) / (20 : ℂ)) :=
      CBall.div_contains hg_k20 hmub h20
    have h20c : k20Ball.contains ((20 : ℝ) : ℂ) := h20_r
    have hc1 := CBall.neg_contains (CBall.mul_contains hma11b hmudiv)
    have hc2 := CBall.div_contains hg_niwmu
      (CBall.mul_contains (CBall.mul_contains (CBall.mul_contains hma12b h20c)
        (CBall.conj_contains hb1b)) (CBall.conj_contains hr1b)) hiwmu
    have hc3 := CBall.mul_contains hma11b hmudiv
    have hc4 := CBall.neg_contains (CBall.div_contains hg_niwmu
      (CBall.mul_contains (CBall.mul_contains (CBall.mul_contains hma12b h20c)
        (CBall.conj_contains hb2b)) (CBall.conj_contains hr2b)) hiwmu)
    rw [psiYBall]
    exact (ExpBall.fourTermBall_adjoint_pureEncloses ⟨r1, r2, il⟩ hc1 hc2 hc3 hc4).congr
      fun u ↦ by simp only [ΨY, adjointPsiYRaw_eq_fourTerm, Complex.ofReal_ofNat]
  have hΨΘ_pe : ∀ il : ℂ, PureEncloses ⟨r1, r2, il⟩ psiThetaBall ΨΘ := fun il ↦ by
    have hc2 := CBall.neg_contains (CBall.div_contains hg_r1ci
      (CBall.mul_contains hma11b (CBall.conj_contains hb2b)) (CBall.conj_contains hr1b))
    have hc3 := CBall.neg_contains hma12b
    have hc4 := CBall.div_contains hg_r2ci
      (CBall.mul_contains hma11b (CBall.conj_contains hb1b)) (CBall.conj_contains hr2b)
    rw [psiThetaBall]
    exact (ExpBall.fourTermBall_adjoint_pureEncloses ⟨r1, r2, il⟩ hma12b hc2 hc3 hc4).congr
      fun u ↦ by simp only [ΨΘ, adjointPsiThetaRaw_eq_fourTerm]
  have hBE0 : baseEnvBall.contains ⟨r1, r2, 0⟩ := by
    rw [ExpEnvBall.contains_iff]
    exact ⟨hr1b, hr2b, CBall.zero_contains⟩
  have hy1b : (yRawBall.evalAt1 baseEnvBall).contains (Yraw 1) :=
    ExpBall.evalAt1_contains hBE0 (hyRaw_pe 0).encloses hg_ysafe
  have hy1invb : y1InvBall.contains (Yraw 1)⁻¹ := by
    rw [y1InvBall]; exact CBall.inv_contains hg_y1i hy1b
  have hpsiY1b : (psiYBall.evalAt1 baseEnvBall).contains (ΨY 1) :=
    ExpBall.evalAt1_contains hBE0 (hΨY_pe 0).encloses hg_psisafe
  have hpsiY1_ne : ΨY 1 ≠ 0 := CBall.neZero_spec hg_psinz hpsiY1b
  refine ⟨hFcb, hWcb, hnub, hr1b, hr2b, hpsiY1_ne, fun il ↦ ?_⟩
  refine ⟨?_, ?_, hΨY_pe il, hΨΘ_pe il⟩
  · rw [yBall]
    exact (ExpBall.smul_pureEncloses hy1invb (hyRaw_pe il)).congr fun u ↦ by
      simp only [Y, div_eq_inv_mul]
  · rw [thetaBall]
    exact (ExpBall.smul_pureEncloses hy1invb (hΘRaw_pe il)).congr fun u ↦ by
      simp only [Θ, div_eq_inv_mul]

/-- Certified adjoint nondegeneracy $\Psi_Y(1) \neq 0$ on the Brouwer benchmark enclosure box. -/
theorem benchmark_balls_psiY1_ne {Fc ωc : ℝ}
    (hFcB : |Fc - hopfFcCenter| < hopfBallRho) (hωcB : |ωc - hopfWcCenter| < hopfBallRho) :
    adjointPsiYRaw 20 (1 / 20) (1 - Fc / 20) Fc ωc (hopfRootR1 Fc ωc) (hopfRootR2 Fc ωc) 1 ≠ 0 :=
  (benchmark_balls_sound hFcB hωcB).2.2.2.2.2.1

private def checkIsoFast (gt1B : CBall) (t1 : ExpTree) (I : HopfCBallInput) : Bool :=
  let res := I.runFastWithCov baseTree t1
  (((((wcBall.mul (CBall.ofInt 2)).mul gt1B).div k20Ball).mulI).neg).canRhpSqrt &&
    res.1 && res.2.safe && res.2.alpha.negRe && res.2.beta.posRe

private def checkAnisoFast (t1 : ExpTree) (I : HopfCBallInput) : Bool :=
  let res := I.runFastWithCov baseTree t1
  (CBall.one.sub nuAnisoBall).canInv && kt1AnisoBall.canInv &&
    (((((wcAnisoBall.mul (CBall.ofInt 2)).mul CBall.one).div
      kt1AnisoBall).mulI).neg).canRhpSqrt &&
    res.1 && res.2.safe && res.2.alpha.negRe && res.2.beta.posRe

private theorem iso_cert_1_bool :
    checkIsoFast CBall.one iso1IlamTree iso1FastInput = true := by decide +kernel

private theorem iso_cert_half_bool :
    checkIsoFast (CBall.one.divNat 2) isoHalfIlamTree isoHalfFastInput = true := by decide +kernel

private theorem aniso_cert_1_bool :
    checkAnisoFast aniso1IlamTree aniso1FastInput = true := by decide +kernel

private theorem iso_cert_1 :
    (((((wcBall.mul (CBall.ofInt 2)).mul CBall.one).div k20Ball).mulI).neg).canRhpSqrt = true ∧
      (isoInput CBall.one).run.safe = true ∧
      (isoInput CBall.one).run.alpha.negRe = true ∧
      (isoInput CBall.one).run.beta.posRe = true := by
  have hb := iso_cert_1_bool
  simp only [checkIsoFast, Bool.and_eq_true] at hb
  rcases hb with ⟨⟨⟨⟨hcan, hcov⟩, hsafe⟩, ha⟩, hb⟩
  have heq : (isoInput CBall.one).run = (iso1FastInput.runFastWithCov baseTree iso1IlamTree).2 := by
    rw [isoInput_1_eq]
    exact run_eq_runFast baseTree_ok iso1IlamTree_ok iso1FastInput rfl hcov
  rw [heq]
  exact ⟨hcan, hsafe, ha, hb⟩

private theorem iso_cert_half :
    (((((wcBall.mul (CBall.ofInt 2)).mul (CBall.one.divNat 2)).div
        k20Ball).mulI).neg).canRhpSqrt = true ∧
      (isoInput (CBall.one.divNat 2)).run.safe = true ∧
      (isoInput (CBall.one.divNat 2)).run.alpha.negRe = true ∧
      (isoInput (CBall.one.divNat 2)).run.beta.posRe = true := by
  have hb := iso_cert_half_bool
  simp only [checkIsoFast, Bool.and_eq_true] at hb
  rcases hb with ⟨⟨⟨⟨hcan, hcov⟩, hsafe⟩, ha⟩, hb⟩
  have heq : (isoInput (CBall.one.divNat 2)).run =
      (isoHalfFastInput.runFastWithCov baseTree isoHalfIlamTree).2 := by
    rw [isoInput_half_eq]
    exact run_eq_runFast baseTree_ok isoHalfIlamTree_ok isoHalfFastInput rfl hcov
  rw [heq]
  exact ⟨hcan, hsafe, ha, hb⟩

private theorem aniso_cert_1 :
    (CBall.one.sub nuAnisoBall).canInv = true ∧
      kt1AnisoBall.canInv = true ∧
      (((((wcAnisoBall.mul (CBall.ofInt 2)).mul CBall.one).div
          kt1AnisoBall).mulI).neg).canRhpSqrt = true ∧
      (anisoInput CBall.one).run.safe = true ∧
      (anisoInput CBall.one).run.alpha.negRe = true ∧
      (anisoInput CBall.one).run.beta.posRe = true := by
  have hb := aniso_cert_1_bool
  simp only [checkAnisoFast, Bool.and_eq_true] at hb
  rcases hb with ⟨⟨⟨⟨⟨⟨hnu, hkt1⟩, hcan⟩, hcov⟩, hsafe⟩, ha⟩, hb⟩
  have heq : (anisoInput CBall.one).run =
      (aniso1FastInput.runFastWithCov baseTree aniso1IlamTree).2 := by
    rw [anisoInput_1_eq]
    exact run_eq_runFast baseTree_ok aniso1IlamTree_ok aniso1FastInput rfl hcov
  rw [heq]
  exact ⟨hnu, hkt1, hcan, hsafe, ha, hb⟩

private theorem ilamIsoBall_eq (gt1B : CBall) :
    ilamIsoBall gt1B =
      (((((wcBall.mul (CBall.ofInt 2)).mul gt1B).div k20Ball).mulI).neg).rhpSqrt.mulI := rfl

private theorem ilamAnisoBall_eq (gt1B : CBall) :
    ilamAnisoBall gt1B =
      (((((wcAnisoBall.mul (CBall.ofInt 2)).mul gt1B).div
        kt1AnisoBall).mulI).neg).rhpSqrt.mulI := rfl

private theorem nuAnisoBall_def_eq : nuAnisoBall = nuBall.divNat 2 := rfl
private theorem fcAnisoBall_eq : fcAnisoBall = fcBall.scaleNat 2 := rfl
private theorem wcAnisoBall_eq : wcAnisoBall = wcBall.scaleNat 4 := rfl
private theorem kt1AnisoBall_def_eq :
    kt1AnisoBall = fcAnisoBall.div (CBall.one.sub nuAnisoBall) := rfl

private theorem benchmark_iso_landau_certified_ball (gt1B : CBall) (gt1 : ℝ)
    (hgt1b : gt1B.contains (gt1 : ℂ))
    (hlam_can :
      (((((wcBall.mul (CBall.ofInt 2)).mul gt1B).div k20Ball).mulI).neg).canRhpSqrt = true)
    (hsafe : (isoInput gt1B).run.safe = true)
    (hneg : (isoInput gt1B).run.alpha.negRe = true)
    (hpos : (isoInput gt1B).run.beta.posRe = true)
    {Fc ωc : ℝ}
    (hFcB : |Fc - hopfFcCenter| < hopfBallRho) (hωcB : |ωc - hopfWcCenter| < hopfBallRho)
    (nu : ℝ) (hnu : nu = 1 - Fc / 20)
    (r1 r2 : ℂ) (hr1 : r1 = hopfRootR1 Fc ωc) (hr2 : r2 = hopfRootR2 Fc ωc)
    (Y Θ ΨY ΨΘ : ℝ → ℂ)
    (hY : Y = fun u ↦ primalYRaw 20 (1 / 20) nu Fc ωc r1 r2 u /
      primalYRaw 20 (1 / 20) nu Fc ωc r1 r2 1)
    (hΘ : Θ = fun u ↦ primalThetaRaw 20 (1 / 20) nu Fc ωc r1 r2 u /
      primalYRaw 20 (1 / 20) nu Fc ωc r1 r2 1)
    (hΨY : ΨY = adjointPsiYRaw 20 (1 / 20) nu Fc ωc r1 r2)
    (hΨΘ : ΨΘ = adjointPsiThetaRaw 20 (1 / 20) nu Fc ωc r1 r2) :
    let X0 := quadModeX0 20 20 gt1 ωc nu Y Θ
    let X2 := quadModeX2 20 20 gt1 ωc nu Y Θ
    let P0 := quadStressP0 20 nu Y Θ X0
    let P2 := quadStressP2 20 nu Y Θ X2
    (landauAlpha 20 20 gt1 (1 / 20) ωc nu Fc ΨY ΨΘ Y Θ X2 P0 P2).re < 0 ∧
      0 < (landauBeta 20 20 (1 / 20) ωc nu Fc ΨY ΨΘ Y Θ).re := by
  subst hnu hr1 hr2 hY hΘ hΨY hΨΘ
  intro X0 X2 P0 P2
  obtain ⟨hFcb, hWcb, hnub, hr1b, hr2b, _, hpe⟩ := benchmark_balls_sound hFcB hωcB
  have h20 : k20Ball.contains ((20 : ℝ) : ℂ) := by
    rw [k20Ball_eq, show ((20 : ℝ) : ℂ) = ((20 : ℤ) : ℂ) by norm_num]
    exact CBall.ofInt_contains 20
  have hgt3b : gt3Ball.contains ((1 / 20 : ℝ) : ℂ) := by
    rw [gt3Ball_eq, show ((1 / 20 : ℝ) : ℂ) = 1 / ((20 : ℕ) : ℂ) by norm_num]
    exact CBall.divNat_contains (d := 20) (by decide) CBall.one_contains
  have hk20_can : k20Ball.canInv = true := ball_guards_1.2.2.2.1
  have hlamSq :
      (((((wcBall.mul (CBall.ofInt 2)).mul gt1B).div k20Ball).mulI).neg).contains
        (-(2 * Complex.I * (ωc : ℂ) * (gt1 : ℂ) / (20 : ℂ))) := by
    have h2 : (CBall.ofInt 2).contains ((2 : ℤ) : ℂ) := CBall.ofInt_contains 2
    have h1 := CBall.mul_contains (CBall.mul_contains hWcb h2) hgt1b
    have h2' := CBall.neg_contains (CBall.mulI_contains
      (CBall.div_contains hk20_can h1 h20))
    rwa [show -(Complex.I * ((ωc : ℂ) * ((2 : ℤ) : ℂ) * (gt1 : ℂ) / ((20 : ℝ) : ℂ))) =
        -(2 * Complex.I * (ωc : ℂ) * (gt1 : ℂ) / (20 : ℂ)) by norm_num; ring] at h2'
  obtain ⟨hz_slit, hrhp⟩ := CBall.rhpSqrt_contains hlam_can hlamSq
  have hilam_eq :
      Complex.I * quadLambda 20 gt1 ωc =
        Complex.I * rhpSqrt (-(2 * Complex.I * (ωc : ℂ) * (gt1 : ℂ) / (20 : ℂ))) := by
    rw [quadLambda_def, Complex.ofReal_ofNat, cpow_half_eq_rhpSqrt hz_slit]
  have hilamB : (ilamIsoBall gt1B).contains (Complex.I * quadLambda 20 gt1 ωc) := by
    rw [hilam_eq, ilamIsoBall_eq]; exact CBall.mulI_contains hrhp
  let E : ExpEnv := ⟨hopfRootR1 Fc ωc, hopfRootR2 Fc ωc, Complex.I * quadLambda 20 gt1 ωc⟩
  have hBE : (isoInput gt1B).Benv.contains E := by
    rw [ExpEnvBall.contains_iff]
    exact ⟨hr1b, hr2b, hilamB⟩
  obtain ⟨hY_pe, hΘ_pe, hΨY_pe, hΨΘ_pe⟩ := hpe (Complex.I * quadLambda 20 gt1 ωc)
  obtain ⟨_, _, halphaC, hbetaC⟩ := HopfCBallInput.run_sound (isoInput gt1B) hBE hsafe
    h20 h20 hgt1b hgt3b hnub hFcb hWcb rfl hY_pe hΘ_pe hΨY_pe hΨΘ_pe
  exact ⟨CBall.negRe_spec hneg halphaC, CBall.posRe_spec hpos hbetaC⟩

/-- Certified supercritical Stuart-Landau signs $\mathrm{Re}\,\alpha < 0$ and
$\mathrm{Re}\,\beta > 0$ on the isotropic Brouwer benchmark box ($\kappa = 20$, $\tilde{\gamma}_3 =
1/20$, $\tilde{\gamma}_1 \in \{1, 1/2\}$). -/
theorem benchmark_iso_landau_certified {Fc ωc gt1 : ℝ}
    (hFcB : |Fc - hopfFcCenter| < hopfBallRho) (hωcB : |ωc - hopfWcCenter| < hopfBallRho)
    (hgt1 : gt1 = 1 ∨ gt1 = 1 / 2) :
    let nu := 1 - Fc / 20
    let r1 := hopfRootR1 Fc ωc
    let r2 := hopfRootR2 Fc ωc
    let Yraw := primalYRaw 20 (1 / 20) nu Fc ωc r1 r2
    let Θraw := primalThetaRaw 20 (1 / 20) nu Fc ωc r1 r2
    let Y : ℝ → ℂ := fun u ↦ Yraw u / Yraw 1
    let Θ : ℝ → ℂ := fun u ↦ Θraw u / Yraw 1
    let ΨY := adjointPsiYRaw 20 (1 / 20) nu Fc ωc r1 r2
    let ΨΘ := adjointPsiThetaRaw 20 (1 / 20) nu Fc ωc r1 r2
    let X0 := quadModeX0 20 20 gt1 ωc nu Y Θ
    let X2 := quadModeX2 20 20 gt1 ωc nu Y Θ
    let P0 := quadStressP0 20 nu Y Θ X0
    let P2 := quadStressP2 20 nu Y Θ X2
    (landauAlpha 20 20 gt1 (1 / 20) ωc nu Fc ΨY ΨΘ Y Θ X2 P0 P2).re < 0 ∧
      0 < (landauBeta 20 20 (1 / 20) ωc nu Fc ΨY ΨΘ Y Θ).re := by
  intro nu r1 r2 Yraw Θraw Y Θ ΨY ΨΘ
  rcases hgt1 with rfl | rfl
  · obtain ⟨hc1, hs1, ha1, hb1⟩ := iso_cert_1
    exact benchmark_iso_landau_certified_ball CBall.one 1
      (by simpa using CBall.one_contains) hc1 hs1 ha1 hb1 hFcB hωcB
      nu rfl r1 r2 rfl rfl Y Θ ΨY ΨΘ rfl rfl rfl rfl
  · obtain ⟨hc2, hs2, ha2, hb2⟩ := iso_cert_half
    have hhalfB : (CBall.one.divNat 2).contains ((1 / 2 : ℝ) : ℂ) := by
      rw [show ((1 / 2 : ℝ) : ℂ) = 1 / ((2 : ℕ) : ℂ) by norm_num]
      exact CBall.divNat_contains (d := 2) (by decide) CBall.one_contains
    exact benchmark_iso_landau_certified_ball (CBall.one.divNat 2) (1 / 2) hhalfB hc2 hs2 ha2 hb2
      hFcB hωcB nu rfl r1 r2 rfl rfl Y Θ ΨY ΨΘ rfl rfl rfl rfl

/-- Certified supercritical Stuart-Landau signs $\mathrm{Re}\,\alpha < 0$ and
$\mathrm{Re}\,\beta > 0$ on the shear-stretch anisotropic rescaling ($c = 2$,
$\tilde{\gamma}_1 = 1$, $\tilde{k}_2 = 80$, $\tilde{\gamma}_3' = 1/80$) of the Brouwer benchmark
box. -/
theorem benchmark_aniso_landau_certified {Fc ωc : ℝ}
    (hFcB : |Fc - hopfFcCenter| < hopfBallRho) (hωcB : |ωc - hopfWcCenter| < hopfBallRho) :
    let nu := 1 - Fc / 20
    let r1 := hopfRootR1 Fc ωc
    let r2 := hopfRootR2 Fc ωc
    let Yraw := primalYRaw 20 (1 / 20) nu Fc ωc r1 r2
    let Θraw := primalThetaRaw 20 (1 / 20) nu Fc ωc r1 r2
    let Y : ℝ → ℂ := fun u ↦ Yraw u / Yraw 1
    let Θ : ℝ → ℂ := fun u ↦ Θraw u / Yraw 1
    let ΨY := adjointPsiYRaw 20 (1 / 20) nu Fc ωc r1 r2
    let ΨΘ := adjointPsiThetaRaw 20 (1 / 20) nu Fc ωc r1 r2
    let ωc' := (2 : ℝ) ^ 2 * ωc
    let kt2' := (2 : ℝ) ^ 2 * 20
    let gt3' := (1 / 20 : ℝ) / (2 : ℝ) ^ 2
    let nu' := nu / 2
    let Fc' := 2 * Fc
    let kt1' := Fc' / (1 - nu')
    let Y' := Y
    let Θ' := fun u ↦ ((2 : ℝ) : ℂ) * Θ u
    let ΨY' := ΨY
    let ΨΘ' := fun u ↦ ((2 : ℝ) : ℂ) * ΨΘ u
    let X0' := quadModeX0 kt1' kt2' 1 ωc' nu' Y' Θ'
    let X2' := quadModeX2 kt1' kt2' 1 ωc' nu' Y' Θ'
    let P0' := quadStressP0 kt1' nu' Y' Θ' X0'
    let P2' := quadStressP2 kt1' nu' Y' Θ' X2'
    (landauAlpha kt1' kt2' 1 gt3' ωc' nu' Fc' ΨY' ΨΘ' Y' Θ' X2' P0' P2').re < 0 ∧
      0 < (landauBeta kt1' kt2' gt3' ωc' nu' Fc' ΨY' ΨΘ' Y' Θ').re := by
  intro nu r1 r2 Yraw Θraw Y Θ ΨY ΨΘ ωc' kt2' gt3' nu' Fc' kt1' Y' Θ' ΨY' ΨΘ' X0' X2' P0' P2'
  obtain ⟨hg_1nu, hg_kt1, hg_lam, hg_safe, hg_neg, hg_pos⟩ := aniso_cert_1
  obtain ⟨hFcb, hWcb, hnub, hr1b, hr2b, _, hpe⟩ := benchmark_balls_sound hFcB hωcB
  have hnu'b : nuAnisoBall.contains (nu' : ℂ) := by
    rw [nuAnisoBall_def_eq, show (nu' : ℂ) = (nu : ℂ) / ((2 : ℕ) : ℂ) by
      simp only [nu']; push_cast; rfl]
    exact CBall.divNat_contains (d := 2) (by decide) hnub
  have hFc'b : fcAnisoBall.contains (Fc' : ℂ) := by
    rw [fcAnisoBall_eq, show (Fc' : ℂ) = ((2 : ℕ) : ℂ) * (Fc : ℂ) by
      simp only [Fc']; push_cast; rfl]
    exact CBall.scaleNat_contains 2 hFcb
  have hωc'b : wcAnisoBall.contains (ωc' : ℂ) := by
    rw [wcAnisoBall_eq, show (ωc' : ℂ) = ((4 : ℕ) : ℂ) * (ωc : ℂ) by
      simp only [ωc']; push_cast; ring]
    exact CBall.scaleNat_contains 4 hWcb
  have hkt1'b : kt1AnisoBall.contains (kt1' : ℂ) := by
    rw [kt1AnisoBall_def_eq, show (kt1' : ℂ) = (Fc' : ℂ) / (1 - (nu' : ℂ)) by
      simp only [kt1']; push_cast; rfl]
    exact CBall.div_contains hg_1nu hFc'b (CBall.sub_contains CBall.one_contains hnu'b)
  have hkt2'b : (CBall.ofInt 80).contains (kt2' : ℂ) := by
    rw [show (kt2' : ℂ) = ((80 : ℤ) : ℂ) by simp only [kt2']; norm_num]
    exact CBall.ofInt_contains 80
  have hgt1b : CBall.one.contains ((1 : ℝ) : ℂ) := by simpa using CBall.one_contains
  have hgt3'b : (CBall.one.divNat 80).contains (gt3' : ℂ) := by
    rw [show (gt3' : ℂ) = 1 / ((80 : ℕ) : ℂ) by simp only [gt3']; norm_num]
    exact CBall.divNat_contains (d := 80) (by decide) CBall.one_contains
  have hlamSq' :
      (((((wcAnisoBall.mul (CBall.ofInt 2)).mul CBall.one).div
          kt1AnisoBall).mulI).neg).contains
        (-(2 * Complex.I * (ωc' : ℂ) * ((1 : ℝ) : ℂ) / (kt1' : ℂ))) := by
    have h2 : (CBall.ofInt 2).contains ((2 : ℤ) : ℂ) := CBall.ofInt_contains 2
    have h1 := CBall.mul_contains (CBall.mul_contains hωc'b h2) hgt1b
    have h2' := CBall.neg_contains (CBall.mulI_contains (CBall.div_contains hg_kt1 h1 hkt1'b))
    rwa [show -(Complex.I * ((ωc' : ℂ) * ((2 : ℤ) : ℂ) * ((1 : ℝ) : ℂ) / (kt1' : ℂ))) =
        -(2 * Complex.I * (ωc' : ℂ) * ((1 : ℝ) : ℂ) / (kt1' : ℂ)) by norm_num; ring] at h2'
  obtain ⟨hz_slit, hrhp⟩ := CBall.rhpSqrt_contains hg_lam hlamSq'
  have hilam'_eq :
      Complex.I * quadLambda kt1' 1 ωc' =
        Complex.I * rhpSqrt (-(2 * Complex.I * (ωc' : ℂ) * ((1 : ℝ) : ℂ) / (kt1' : ℂ))) := by
    rw [quadLambda_def, cpow_half_eq_rhpSqrt hz_slit]
  have hilamB' : (ilamAnisoBall CBall.one).contains (Complex.I * quadLambda kt1' 1 ωc') := by
    rw [hilam'_eq, ilamAnisoBall_eq]; exact CBall.mulI_contains hrhp
  let E' : ExpEnv := ⟨r1, r2, Complex.I * quadLambda kt1' 1 ωc'⟩
  have hBE' : (anisoInput CBall.one).Benv.contains E' := by
    rw [ExpEnvBall.contains_iff]
    exact ⟨hr1b, hr2b, hilamB'⟩
  obtain ⟨hY_pe, hΘ_pe, hΨY_pe, hΨΘ_pe⟩ := hpe (Complex.I * quadLambda kt1' 1 ωc')
  have h2c : (CBall.ofInt 2).contains ((2 : ℝ) : ℂ) := by
    rw [show ((2 : ℝ) : ℂ) = ((2 : ℤ) : ℂ) by norm_num]
    exact CBall.ofInt_contains 2
  have hΘ'_pe : PureEncloses E' (anisoInput CBall.one).thetaBall Θ' :=
    ExpBall.smul_pureEncloses h2c hΘ_pe
  have hΨΘ'_pe : PureEncloses E' (anisoInput CBall.one).psiThetaBall ΨΘ' :=
    ExpBall.smul_pureEncloses h2c hΨΘ_pe
  obtain ⟨_, _, halphaC, hbetaC⟩ := HopfCBallInput.run_sound (anisoInput CBall.one) hBE' hg_safe
    hkt1'b hkt2'b hgt1b hgt3'b hnu'b hFc'b hωc'b rfl hY_pe hΘ'_pe hΨY_pe hΨΘ'_pe
  exact ⟨CBall.negRe_spec hg_neg halphaC, CBall.posRe_spec hg_pos hbetaC⟩

end Papers.arxiv_2605_14702

end
