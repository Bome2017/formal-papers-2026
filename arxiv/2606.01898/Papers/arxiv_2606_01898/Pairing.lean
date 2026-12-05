module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Coquand, "Auto formalisation of
   Goedel's Second Incompleteness Theorem in Binary Recursive Arithmetic", arXiv:2606.01898,
   https://arxiv.org/abs/2606.01898. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01898.Arithmetic

/-!
# Cantor Pairing, Projections, `pairWith`, and Combinator Dispatch in BRA

This module implements Church's pairing functor `pair(x, y) = tri(x + y) + y + 1` with unary
projections `fst` and `snd`, proving internally in BRA:
- `fst_pair`: `⊢ fst(pair(x, y)) = x`,
- `snd_pair`: `⊢ snd(pair(x, y)) = y`,
- `sub_left_cantorJ`, `sub_right_cantorJ`: `x ≤ pred(pair(x, y))` and `y ≤ pred(pair(x, y))`,
- `pairWith_eq`: `⊢ pairWith F (x, y) = F(pair(x, y))` for every unary `F : Fun₁`.

Using `pairWith`, we also define `dist`, `eqb`, `ifEq₁`, `and₁`, and `switch₁` for uniform
multi-way tag dispatch in `sbt`, `sbf`, `isFun`, `isTerm`, `isFormula`, and `thmT`.
-/

public section

namespace Papers.arxiv_2606_01898

/-! ### Triangular numbers `tri(n) = n * (n + 1) / 2` -/

/-- Auxiliary binary triangular sum `triAux(x, k) = 1 + 2 + ... + k`. -/
@[expose] def triAux : Fun₂ := .R .o add (snd₁ .s)

/-- Triangular number functor `tri(k) = k * (k + 1) / 2`. -/
@[expose] def tri : Fun₁ := .C triAux .o .u

/-- Internal invariance: `triAux(x, k) = triAux(O, k)`. -/
def triAux_eq_zero (x k : Term) : Deriv (.eq (.ap₂ triAux x k) (.ap₂ triAux .O k)) :=
  let a := freshVarT x
  have hax : occursT a x = false := occursT_eq_false_of_freshVarT_le (Nat.le_refl _)
  have hsub (r : Term) : substT a r x = x := substT_of_not_occursT hax r
  let A : Formula := .eq (.ap₂ triAux x (.var a)) (.ap₂ triAux .O (.var a))
  let hBase : Deriv (substF a .O A) := by
    have h₁ := eqTrans (.ax_R_base .o add (snd₁ .s) x) (.ax_o x)
    have h₂ := eqTrans (.ax_R_base .o add (snd₁ .s) .O) (.ax_o .O)
    simpa [A, triAux, hsub] using eqTrans h₁ (eqSymm h₂)
  let hStep : Deriv (.imp A (substF a (.ap₁ .s (.var a)) A)) := by
    have hL₁ : Deriv (.eq (.ap₂ triAux x (.ap₁ .s (.var a)))
        (.ap₂ add (.ap₁ .s (.var a)) (.ap₂ triAux x (.var a)))) :=
      eqTrans (.ax_R_step .o add (snd₁ .s) x (.var a))
        (eqCongL add _ (snd₁_eq .s x (.var a)))
    have hR₁ : Deriv (.eq (.ap₂ triAux .O (.ap₁ .s (.var a)))
        (.ap₂ add (.ap₁ .s (.var a)) (.ap₂ triAux .O (.var a)))) :=
      eqTrans (.ax_R_step .o add (snd₁ .s) .O (.var a))
        (eqCongL add _ (snd₁_eq .s .O (.var a)))
    have hRes := impEqTrans (impEqTrans (impLift A hL₁)
      (impCongR add (.ap₁ .s (.var a)) (impRefl A))) (impLift A (eqSymm hR₁))
    simpa [A, hsub] using hRes
  by simpa [A, hsub] using
    Deriv.ruleInst a k (.ruleIndNat a hBase hStep)

/-- Internal equation `tri(k) = triAux(O, k)`. -/
def tri_eq_triAux (k : Term) : Deriv (.eq (.ap₁ tri k) (.ap₂ triAux .O k)) :=
  eqTrans (.ax_C triAux .o .u k) (eqCong₂ triAux (.ax_o k) (.ax_u k))

/-- Internal base equation `tri(O) = O`. -/
def tri_zero : Deriv (.eq (.ap₁ tri .O) .O) :=
  eqTrans (tri_eq_triAux .O) (eqTrans (.ax_R_base .o add (snd₁ .s) .O) (.ax_o .O))

/-- Internal step equation `tri(s(k)) = add(s(k), tri(k))`. -/
def tri_succ (k : Term) : Deriv (.eq (.ap₁ tri (.ap₁ .s k)) (.ap₂ add (.ap₁ .s k) (.ap₁ tri k))) :=
  let h₁ := tri_eq_triAux (.ap₁ .s k)
  let h₂ := eqTrans (.ax_R_step .o add (snd₁ .s) .O k)
    (eqCongL add (.ap₂ triAux .O k) (snd₁_eq .s .O k))
  let h₃ := eqCongR add (.ap₁ .s k) (eqSymm (tri_eq_triAux k))
  eqTrans (eqTrans h₁ h₂) h₃

/-- Standard-model evaluation of `tri` at `0`. -/
@[simp] theorem eval₁_tri_zero : eval₁ tri 0 = 0 := by
  simp only [tri, triAux, eval₁, eval₂]

/-- Standard-model evaluation of `tri` at `k + 1`. -/
@[simp] theorem eval₁_tri_succ (k : ℕ) : eval₁ tri (k + 1) = (k + 1) + eval₁ tri k := by
  have h := bra_sound (tri_succ (.var 0)) (fun _ ↦ k)
  simpa [eval₁] using h

/-- Standard-model lower bound `k ≤ eval₁ tri k`. -/
theorem le_eval₁_tri (k : ℕ) : k ≤ eval₁ tri k := by
  cases k with
  | zero => simp only [eval₁_tri_zero, Nat.le_refl]
  | succ k => simp only [eval₁_tri_succ]; omega

/-- Standard-model monotonicity of `tri`. -/
theorem eval₁_tri_mono {a b : ℕ} (h : a ≤ b) : eval₁ tri a ≤ eval₁ tri b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih => rw [eval₁_tri_succ]; omega

/-- Internal bound `sub(k, tri(k)) = O` (`k ≤ tri(k)`). -/
def sub_tri_self (k : Term) : Deriv (.eq (.ap₂ sub k (.ap₁ tri k)) .O) :=
  let A : Formula := .eq (.ap₂ sub (.var 0) (.ap₁ tri (.var 0))) .O
  let h0 : Deriv (substF 0 .O A) :=
    eqTrans (eqCongR sub .O tri_zero) (sub_zero .O)
  let hS : Deriv (substF 0 (.ap₁ .s (.var 0)) A) :=
    eqTrans (eqCongR sub (.ap₁ .s (.var 0)) (tri_succ (.var 0)))
      (sub_add_right_zero (.ap₁ .s (.var 0)) (.ap₁ tri (.var 0)))
  by simpa [A] using
    Deriv.ruleInst 0 k (ruleCasesNat 0 h0 hS)

/-- Internal monotonicity: `tri(a) ≤ tri(add(a, c))`, i.e., `sub(tri(a), tri(add(a, c))) = O`. -/
def sub_tri_add_zero (a c : Term) :
    Deriv (.eq (.ap₂ sub (.ap₁ tri a) (.ap₁ tri (.ap₂ add a c))) .O) :=
  let k := freshVarT a
  have hka : occursT k a = false := occursT_eq_false_of_freshVarT_le (Nat.le_refl _)
  have hsub (r : Term) : substT k r a = a := substT_of_not_occursT hka r
  let A : Formula := .eq (.ap₂ sub (.ap₁ tri a) (.ap₁ tri (.ap₂ add a (.var k)))) .O
  let hBase : Deriv (substF k .O A) := by
    have h₁ := eqCongR sub (.ap₁ tri a) (eqCong₁ tri (add_zero a))
    simpa [A, hsub] using eqTrans h₁ (sub_self (.ap₁ tri a))
  let hStep : Deriv (.imp A (substF k (.ap₁ .s (.var k)) A)) := by
    have hLeStep : Deriv (.eq (.ap₂ sub (.ap₁ tri (.ap₂ add a (.var k)))
        (.ap₁ tri (.ap₂ add a (.ap₁ .s (.var k))))) .O) := by
      have h1 := eqCong₁ tri (add_succ a (.var k))
      have h2 := tri_succ (.ap₂ add a (.var k))
      exact eqTrans (eqCongR sub _ (eqTrans h1 h2)) (sub_add_left_zero _ _)
    have hRes : Deriv (.imp A
        (.eq (.ap₂ sub (.ap₁ tri a) (.ap₁ tri (.ap₂ add a (.ap₁ .s (.var k))))) .O)) :=
      impMp (impMp (impLift A (sub_eq_zero_trans (.ap₁ tri a)
        (.ap₁ tri (.ap₂ add a (.var k))) (.ap₁ tri (.ap₂ add a (.ap₁ .s (.var k))))))
        (impRefl A)) (impLift A hLeStep)
    simpa [A, hsub] using hRes
  by simpa [A, hsub] using
    Deriv.ruleInst k c (.ruleIndNat k hBase hStep)

/-! ### Cantor pairing `pair(x, y) = tri(x + y) + y + 1` and `pairWith` -/

/-- Helper `addPlus2(x, y) = s(s(add(x, y)))`. -/
@[expose] def addPlus2 : Fun₂ := .R (comp₁ .s (comp₁ .s .u)) (snd₁ .s) .v

/-- Helper `addPlus3(x, y) = s(s(s(add(x, y))))`. -/
@[expose] def addPlus3 : Fun₂ := .R (comp₁ .s (comp₁ .s (comp₁ .s .u))) (snd₁ .s) .v

/-- Cantor pairing `cantorJ(x, y) = tri(x + y) + y`. -/
@[expose] def cantorJ : Fun₂ := .R tri add addPlus2

/-- Positive Cantor pairing `pair(x, y) = s(cantorJ(x, y)) = tri(x + y) + y + 1`. -/
@[expose] def pair : Fun₂ := .R (comp₁ .s tri) add addPlus2

/-- Shifted pairing `pairSucc(x, y) = pair(x, s(y))`. -/
@[expose] def pairSucc : Fun₂ := .R (comp₁ .s (comp₁ .s (comp₁ tri .s))) add addPlus3

/-- Universal binary lift `pairWith F (x, y) = F(pair(x, y))` for any unary `F : Fun₁`. -/
@[expose] def pairWith (F : Fun₁) : Fun₂ :=
  .R (comp₁ F (comp₁ .s tri)) (fst₁ F) pairSucc

/-- Internal equation `addPlus2(x, y) = s(s(add(x, y)))`. -/
def addPlus2_eq (x y : Term) :
    Deriv (.eq (.ap₂ addPlus2 x y) (.ap₁ .s (.ap₁ .s (.ap₂ add x y)))) :=
  let k := freshVarT x
  have hkx : occursT k x = false := occursT_eq_false_of_freshVarT_le (Nat.le_refl _)
  have hsub (r : Term) : substT k r x = x := substT_of_not_occursT hkx r
  let A : Formula := .eq (.ap₂ addPlus2 x (.var k)) (.ap₁ .s (.ap₁ .s (.ap₂ add x (.var k))))
  let hBase : Deriv (substF k .O A) := by
    have h₁ := Deriv.ax_R_base (comp₁ .s (comp₁ .s .u)) (snd₁ .s) .v x
    have h₂ := eqTrans (comp₁_eq .s (comp₁ .s .u) x)
      (eqCong₁ .s (eqTrans (comp₁_eq .s .u x) (eqCong₁ .s (.ax_u x))))
    have h₃ := eqCong₁ .s (eqCong₁ .s (eqSymm (add_zero x)))
    simpa [A, addPlus2, hsub] using eqTrans (eqTrans h₁ h₂) h₃
  let hStep : Deriv (.imp A (substF k (.ap₁ .s (.var k)) A)) := by
    have hR : Deriv (.eq (.ap₂ addPlus2 x (.ap₁ .s (.var k)))
        (.ap₁ .s (.ap₂ addPlus2 x (.var k)))) :=
      eqTrans (.ax_R_step (comp₁ .s (comp₁ .s .u)) (snd₁ .s) .v x (.var k))
        (snd₁_eq .s (.ap₂ .v x (.var k)) _)
    have hRes := impEqTrans (impEqTrans (impLift A hR) (impCong₁ .s (impRefl A)))
      (impLift A (eqCong₁ .s (eqCong₁ .s (eqSymm (add_succ x (.var k))))))
    simpa [A, hsub] using hRes
  by simpa [A, hsub] using
    Deriv.ruleInst k y (.ruleIndNat k hBase hStep)

/-- Internal equation `addPlus3(x, y) = s(s(s(add(x, y))))`. -/
def addPlus3_eq (x y : Term) :
    Deriv (.eq (.ap₂ addPlus3 x y) (.ap₁ .s (.ap₁ .s (.ap₁ .s (.ap₂ add x y))))) :=
  let k := freshVarT x
  have hkx : occursT k x = false := occursT_eq_false_of_freshVarT_le (Nat.le_refl _)
  have hsub (r : Term) : substT k r x = x := substT_of_not_occursT hkx r
  let A : Formula :=
    .eq (.ap₂ addPlus3 x (.var k)) (.ap₁ .s (.ap₁ .s (.ap₁ .s (.ap₂ add x (.var k)))))
  let hBase : Deriv (substF k .O A) := by
    have h₁ := Deriv.ax_R_base (comp₁ .s (comp₁ .s (comp₁ .s .u))) (snd₁ .s) .v x
    have h₂ := eqTrans (comp₁_eq .s _ x) (eqCong₁ .s (eqTrans (comp₁_eq .s (comp₁ .s .u) x)
      (eqCong₁ .s (eqTrans (comp₁_eq .s .u x) (eqCong₁ .s (.ax_u x))))))
    have h₃ := eqCong₁ .s (eqCong₁ .s (eqCong₁ .s (eqSymm (add_zero x))))
    simpa [A, addPlus3, hsub] using eqTrans (eqTrans h₁ h₂) h₃
  let hStep : Deriv (.imp A (substF k (.ap₁ .s (.var k)) A)) := by
    have hR : Deriv (.eq (.ap₂ addPlus3 x (.ap₁ .s (.var k)))
        (.ap₁ .s (.ap₂ addPlus3 x (.var k)))) :=
      eqTrans (.ax_R_step (comp₁ .s (comp₁ .s (comp₁ .s .u))) (snd₁ .s) .v x (.var k))
        (snd₁_eq .s (.ap₂ .v x (.var k)) _)
    have hRes := impEqTrans (impEqTrans (impLift A hR) (impCong₁ .s (impRefl A)))
      (impLift A (eqCong₁ .s (eqCong₁ .s (eqCong₁ .s (eqSymm (add_succ x (.var k)))))))
    simpa [A, hsub] using hRes
  by simpa [A, hsub] using
    Deriv.ruleInst k y (.ruleIndNat k hBase hStep)

/-- Internal identity `cantorJ(x, y) = add(tri(add(x, y)), y)`. -/
def cantorJ_eq (x y : Term) :
    Deriv (.eq (.ap₂ cantorJ x y) (.ap₂ add (.ap₁ tri (.ap₂ add x y)) y)) :=
  let k := freshVarT x
  have hkx : occursT k x = false := occursT_eq_false_of_freshVarT_le (Nat.le_refl _)
  have hsub (r : Term) : substT k r x = x := substT_of_not_occursT hkx r
  let A : Formula :=
    .eq (.ap₂ cantorJ x (.var k)) (.ap₂ add (.ap₁ tri (.ap₂ add x (.var k))) (.var k))
  let hBase : Deriv (substF k .O A) := by
    have h₁ := Deriv.ax_R_base tri add addPlus2 x
    have h₂ := eqCong₁ tri (eqSymm (add_zero x))
    have h₃ := eqSymm (add_zero (.ap₁ tri (.ap₂ add x .O)))
    simpa [A, cantorJ, hsub] using eqTrans (eqTrans h₁ h₂) h₃
  let hStep : Deriv (.imp A (substF k (.ap₁ .s (.var k)) A)) := by
    let s := Term.ap₂ add x (.var k)
    have hR : Deriv (.eq (.ap₂ cantorJ x (.ap₁ .s (.var k)))
        (.ap₂ add (.ap₁ .s (.ap₁ .s s)) (.ap₂ cantorJ x (.var k)))) :=
      eqTrans (.ax_R_step tri add addPlus2 x (.var k))
        (eqCongL add (.ap₂ cantorJ x (.var k)) (addPlus2_eq x (.var k)))
    -- Algebraic step: `s(s(s)) + (tri(s) + k) = tri(x + s(k)) + s(k)`.
    have hAlg : Deriv (.eq (.ap₂ add (.ap₁ .s (.ap₁ .s s)) (.ap₂ add (.ap₁ tri s) (.var k)))
        (.ap₂ add (.ap₁ tri (.ap₂ add x (.ap₁ .s (.var k)))) (.ap₁ .s (.var k)))) := by
      have e₁ := succ_add (.ap₁ .s s) (.ap₂ add (.ap₁ tri s) (.var k))
      have e₂ := eqCong₁ .s (eqSymm (add_assoc (.ap₁ .s s) (.ap₁ tri s) (.var k)))
      have e₃ := eqSymm (add_succ (.ap₂ add (.ap₁ .s s) (.ap₁ tri s)) (.var k))
      have e₄ := eqCongL add (.ap₁ .s (.var k)) (eqSymm (tri_succ s))
      have e₅ := eqCongL add (.ap₁ .s (.var k)) (eqCong₁ tri (eqSymm (add_succ x (.var k))))
      exact eqTrans (eqTrans (eqTrans (eqTrans e₁ e₂) e₃) e₄) e₅
    have hRes := impEqTrans (impEqTrans (impLift A hR)
      (impCongR add (.ap₁ .s (.ap₁ .s s)) (impRefl A))) (impLift A hAlg)
    simpa [A, hsub] using hRes
  by simpa [A, hsub] using
    Deriv.ruleInst k y (.ruleIndNat k hBase hStep)

/-- Internal identity `pair(x, y) = s(cantorJ(x, y))`. -/
def pair_eq_succ (x y : Term) : Deriv (.eq (.ap₂ pair x y) (.ap₁ .s (.ap₂ cantorJ x y))) :=
  let k := freshVarT x
  have hkx : occursT k x = false := occursT_eq_false_of_freshVarT_le (Nat.le_refl _)
  have hsub (r : Term) : substT k r x = x := substT_of_not_occursT hkx r
  let A : Formula := .eq (.ap₂ pair x (.var k)) (.ap₁ .s (.ap₂ cantorJ x (.var k)))
  let hBase : Deriv (substF k .O A) := by
    have h₁ := eqTrans (.ax_R_base (comp₁ .s tri) add addPlus2 x) (comp₁_eq .s tri x)
    have h₂ := eqCong₁ .s (eqSymm (.ax_R_base tri add addPlus2 x))
    simpa [A, pair, cantorJ, hsub] using eqTrans h₁ h₂
  let hStep : Deriv (.imp A (substF k (.ap₁ .s (.var k)) A)) := by
    have hR : Deriv (.eq (.ap₂ pair x (.ap₁ .s (.var k)))
        (.ap₂ add (.ap₂ addPlus2 x (.var k)) (.ap₂ pair x (.var k)))) :=
      .ax_R_step (comp₁ .s tri) add addPlus2 x (.var k)
    have hJ : Deriv (.eq (.ap₂ cantorJ x (.ap₁ .s (.var k)))
        (.ap₂ add (.ap₂ addPlus2 x (.var k)) (.ap₂ cantorJ x (.var k)))) :=
      .ax_R_step tri add addPlus2 x (.var k)
    have hRes := impEqTrans (impEqTrans (impEqTrans (impLift A hR)
      (impCongR add (.ap₂ addPlus2 x (.var k)) (impRefl A)))
      (impLift A (add_succ (.ap₂ addPlus2 x (.var k)) (.ap₂ cantorJ x (.var k)))))
      (impLift A (eqCong₁ .s (eqSymm hJ)))
    simpa [A, hsub] using hRes
  by simpa [A, hsub] using
    Deriv.ruleInst k y (.ruleIndNat k hBase hStep)

/-- Internal identity `pairSucc(x, y) = pair(x, s(y))`. -/
def pairSucc_eq (x y : Term) : Deriv (.eq (.ap₂ pairSucc x y) (.ap₂ pair x (.ap₁ .s y))) :=
  let k := freshVarT x
  have hkx : occursT k x = false := occursT_eq_false_of_freshVarT_le (Nat.le_refl _)
  have hsub (r : Term) : substT k r x = x := substT_of_not_occursT hkx r
  let A : Formula := .eq (.ap₂ pairSucc x (.var k)) (.ap₂ pair x (.ap₁ .s (.var k)))
  let hBase : Deriv (substF k .O A) := by
    have h₁ : Deriv (.eq (.ap₂ pairSucc x .O) (.ap₁ .s (.ap₁ .s (.ap₁ tri (.ap₁ .s x))))) :=
      eqTrans (.ax_R_base (comp₁ .s (comp₁ .s (comp₁ tri .s))) add addPlus3 x)
        (eqTrans (comp₁_eq .s _ x) (eqCong₁ .s (eqTrans (comp₁_eq .s _ x)
          (eqCong₁ .s (comp₁_eq tri .s x)))))
    have h₂ :
        Deriv (.eq (.ap₂ pair x (.ap₁ .s .O)) (.ap₁ .s (.ap₁ .s (.ap₁ tri (.ap₁ .s x))))) := by
      have p1 := pair_eq_succ x (.ap₁ .s .O)
      have p2 := eqCong₁ .s (cantorJ_eq x (.ap₁ .s .O))
      have p3 := eqCong₁ .s (add_succ (.ap₁ tri (.ap₂ add x (.ap₁ .s .O))) .O)
      have p4 := eqCong₁ .s (eqCong₁ .s (add_zero (.ap₁ tri (.ap₂ add x (.ap₁ .s .O)))))
      have p5 := eqCong₁ .s (eqCong₁ .s (eqCong₁ tri (eqTrans (add_succ x .O)
        (eqCong₁ .s (add_zero x)))))
      exact eqTrans (eqTrans (eqTrans (eqTrans p1 p2) p3) p4) p5
    simpa [A, hsub] using eqTrans h₁ (eqSymm h₂)
  let hStep : Deriv (.imp A (substF k (.ap₁ .s (.var k)) A)) := by
    have hR : Deriv (.eq (.ap₂ pairSucc x (.ap₁ .s (.var k)))
        (.ap₂ add (.ap₂ addPlus3 x (.var k)) (.ap₂ pairSucc x (.var k)))) :=
      .ax_R_step (comp₁ .s (comp₁ .s (comp₁ tri .s))) add addPlus3 x (.var k)
    have hP : Deriv (.eq (.ap₂ pair x (.ap₁ .s (.ap₁ .s (.var k))))
        (.ap₂ add (.ap₂ addPlus2 x (.ap₁ .s (.var k))) (.ap₂ pair x (.ap₁ .s (.var k))))) :=
      .ax_R_step (comp₁ .s tri) add addPlus2 x (.ap₁ .s (.var k))
    have hA32 : Deriv (.eq (.ap₂ addPlus3 x (.var k)) (.ap₂ addPlus2 x (.ap₁ .s (.var k)))) :=
      eqTrans (addPlus3_eq x (.var k))
        (eqTrans (eqCong₁ .s (eqCong₁ .s (eqSymm (add_succ x (.var k)))))
          (eqSymm (addPlus2_eq x (.ap₁ .s (.var k)))))
    have hRes := impEqTrans (impEqTrans (impEqTrans (impLift A hR)
      (impLift A (eqCongL add (.ap₂ pairSucc x (.var k)) hA32)))
      (impCongR add (.ap₂ addPlus2 x (.ap₁ .s (.var k))) (impRefl A)))
      (impLift A (eqSymm hP))
    simpa [A, hsub] using hRes
  by simpa [A, hsub] using
    Deriv.ruleInst k y (.ruleIndNat k hBase hStep)

/-- Internal equation `pairWith F (x, y) = F(pair(x, y))` for every unary `F : Fun₁`. -/
def pairWith_eq (F : Fun₁) (x y : Term) :
    Deriv (.eq (.ap₂ (pairWith F) x y) (.ap₁ F (.ap₂ pair x y))) :=
  let k := freshVarT x
  have hkx : occursT k x = false := occursT_eq_false_of_freshVarT_le (Nat.le_refl _)
  have hsub (r : Term) : substT k r x = x := substT_of_not_occursT hkx r
  let A : Formula := .eq (.ap₂ (pairWith F) x (.var k)) (.ap₁ F (.ap₂ pair x (.var k)))
  let h0 : Deriv (substF k .O A) := by
    have h₁ := eqTrans (.ax_R_base (comp₁ F (comp₁ .s tri)) (fst₁ F) pairSucc x)
      (comp₁_eq F (comp₁ .s tri) x)
    have h₂ := eqCong₁ F (eqSymm (.ax_R_base (comp₁ .s tri) add addPlus2 x))
    simpa [A, pairWith, pair, hsub] using eqTrans h₁ h₂
  let hS : Deriv (substF k (.ap₁ .s (.var k)) A) := by
    have h₁ := eqTrans (.ax_R_step (comp₁ F (comp₁ .s tri)) (fst₁ F) pairSucc x (.var k))
      (fst₁_eq F (.ap₂ pairSucc x (.var k)) _)
    have h₂ := eqCong₁ F (pairSucc_eq x (.var k))
    simpa [A, pairWith, hsub] using eqTrans h₁ h₂
  by simpa [A, hsub] using
    Deriv.ruleInst k y (ruleCasesNat k h0 hS)

/-- Standard-model evaluation of `cantorJ`. -/
@[simp] theorem eval₂_cantorJ (x y : ℕ) : eval₂ cantorJ x y = eval₁ tri (x + y) + y := by
  have h := bra_sound (cantorJ_eq (.var 0) (.var 1)) (fun k ↦ if k = 0 then x else y)
  simpa [show (1 : ℕ) ≠ 0 by omega] using h

/-- Standard-model evaluation of `pair`. -/
theorem eval₂_pair (x y : ℕ) : eval₂ pair x y = eval₁ tri (x + y) + y + 1 := by
  have h := bra_sound (pair_eq_succ (.var 0) (.var 1)) (fun k ↦ if k = 0 then x else y)
  simpa [eval₁, show (1 : ℕ) ≠ 0 by omega] using h

/-- Standard-model evaluation of `pairWith`. -/
@[simp] theorem eval₂_pairWith (F : Fun₁) (x y : ℕ) :
    eval₂ (pairWith F) x y = eval₁ F (eval₂ pair x y) := by
  have h := bra_sound (pairWith_eq F (.var 0) (.var 1)) (fun k ↦ if k = 0 then x else y)
  simpa [show (1 : ℕ) ≠ 0 by omega] using h

/-- Standard-model strict monotonicity of `pair` in its first argument. -/
theorem lt_eval₂_pair_left (x y : ℕ) : x < eval₂ pair x y := by
  rw [eval₂_pair]
  have h := le_eval₁_tri (x + y)
  omega

/-- Standard-model strict monotonicity of `pair` in its second argument. -/
theorem lt_eval₂_pair_right (x y : ℕ) : y < eval₂ pair x y := by
  rw [eval₂_pair]
  omega

/-- Standard-model injectivity of `pair`. -/
theorem eval₂_pair_inj {x₁ y₁ x₂ y₂ : ℕ} (h : eval₂ pair x₁ y₁ = eval₂ pair x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  simp only [eval₂_pair] at h
  have hsum : x₁ + y₁ = x₂ + y₂ := by
    apply Classical.byContradiction
    intro hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : x₁ + y₁ + 1 ≤ x₂ + y₂ := hlt
      have ht := eval₁_tri_mono hle
      rw [eval₁_tri_succ] at ht
      omega
    · have hle : x₂ + y₂ + 1 ≤ x₁ + y₁ := hgt
      have ht := eval₁_tri_mono hle
      rw [eval₁_tri_succ] at ht
      omega
  rw [hsum] at h
  omega

/-- Internal bound `sub(x, cantorJ(x, y)) = O` (`x ≤ pred(pair(x, y))`). -/
def sub_left_cantorJ (x y : Term) : Deriv (.eq (.ap₂ sub x (.ap₂ cantorJ x y)) .O) :=
  let h1 := sub_add_right_zero x y
  let h2 := sub_tri_self (.ap₂ add x y)
  let h3 := sub_add_right_zero (.ap₁ tri (.ap₂ add x y)) y
  let h12 := .mp (.mp (sub_eq_zero_trans x (.ap₂ add x y) (.ap₁ tri (.ap₂ add x y))) h1) h2
  let h123 := .mp (.mp (sub_eq_zero_trans x (.ap₁ tri (.ap₂ add x y))
    (.ap₂ add (.ap₁ tri (.ap₂ add x y)) y)) h12) h3
  eqTrans (eqCongR sub x (cantorJ_eq x y)) h123

/-- Internal bound `sub(y, cantorJ(x, y)) = O` (`y ≤ pred(pair(x, y))`). -/
def sub_right_cantorJ (x y : Term) : Deriv (.eq (.ap₂ sub y (.ap₂ cantorJ x y)) .O) :=
  eqTrans (eqCongR sub y (cantorJ_eq x y)) (sub_add_left_zero (.ap₁ tri (.ap₂ add x y)) y)

/-! ### Diagonal inverse `diag` and projections `fst`, `snd` -/

/-- Auxiliary `subTri1(n, k) = s(n) - tri(s(k))`. -/
@[expose] def subTri1 : Fun₂ := .R .u rsub (snd₁ (comp₁ .s .s))

/-- Count of `j ∈ {1, ..., k}` with `tri(j) ≤ n`. -/
@[expose] def countTri : Fun₂ := .R .o addPos subTri1

/-- Diagonal index `diag(n) = x + y` for `n = cantorJ(x, y)`. -/
@[expose] def diag : Fun₁ := .C countTri .u .u

/-- Second Cantor projection `sndJ(cantorJ(x, y)) = y`. -/
@[expose] def sndJ : Fun₁ := .C sub .u (comp₁ tri diag)

/-- First Cantor projection `fstJ(cantorJ(x, y)) = x`. -/
@[expose] def fstJ : Fun₁ := .C sub diag sndJ

/-- First projection of `pair`: `fst(pair(x, y)) = x`. -/
@[expose] def fst : Fun₁ := comp₁ fstJ pred

/-- Second projection of `pair`: `snd(pair(x, y)) = y`. -/
@[expose] def snd : Fun₁ := comp₁ sndJ pred

/-- Internal identity `subTri1(n, k) = sub(s(n), tri(s(k)))`. -/
def subTri1_eq (n k : Term) :
    Deriv (.eq (.ap₂ subTri1 n k) (.ap₂ sub (.ap₁ .s n) (.ap₁ tri (.ap₁ .s k)))) :=
  let a := freshVarT n
  have han : occursT a n = false := occursT_eq_false_of_freshVarT_le (Nat.le_refl _)
  have hsub (r : Term) : substT a r n = n := substT_of_not_occursT han r
  let A : Formula :=
    .eq (.ap₂ subTri1 n (.var a)) (.ap₂ sub (.ap₁ .s n) (.ap₁ tri (.ap₁ .s (.var a))))
  let hBase : Deriv (substF a .O A) := by
    have h₁ := eqTrans (.ax_R_base .u rsub (snd₁ (comp₁ .s .s)) n) (.ax_u n)
    have hTri1 : Deriv (.eq (.ap₁ tri (.ap₁ .s .O)) (.ap₁ .s .O)) :=
      eqTrans (tri_succ .O) (eqTrans (eqCongR add (.ap₁ .s .O) tri_zero) (add_zero (.ap₁ .s .O)))
    have h₂ := eqTrans (eqSymm (sub_zero n)) (eqSymm (succ_sub_succ n .O))
    have h₃ := eqCongR sub (.ap₁ .s n) (eqSymm hTri1)
    simpa [A, subTri1, hsub] using eqTrans (eqTrans h₁ h₂) h₃
  let hStep : Deriv (.imp A (substF a (.ap₁ .s (.var a)) A)) := by
    let ss := Term.ap₁ .s (.ap₁ .s (.var a))
    have hR : Deriv (.eq (.ap₂ subTri1 n (.ap₁ .s (.var a)))
        (.ap₂ rsub ss (.ap₂ subTri1 n (.var a)))) :=
      eqTrans (.ax_R_step .u rsub (snd₁ (comp₁ .s .s)) n (.var a))
        (eqCongL rsub _ (eqTrans (snd₁_eq (comp₁ .s .s) n (.var a)) (comp₁_eq .s .s (.var a))))
    have hStepEq : Deriv (.eq (.ap₂ rsub ss (.ap₂ sub (.ap₁ .s n) (.ap₁ tri (.ap₁ .s (.var a)))))
        (.ap₂ sub (.ap₁ .s n) (.ap₁ tri ss))) := by
      have e₁ := rsub_eq_sub ss (.ap₂ sub (.ap₁ .s n) (.ap₁ tri (.ap₁ .s (.var a))))
      have e₂ := sub_sub (.ap₁ .s n) (.ap₁ tri (.ap₁ .s (.var a))) ss
      have e₃ := eqCongR sub (.ap₁ .s n) (add_comm (.ap₁ tri (.ap₁ .s (.var a))) ss)
      have e₄ := eqCongR sub (.ap₁ .s n) (eqSymm (tri_succ (.ap₁ .s (.var a))))
      exact eqTrans (eqTrans (eqTrans e₁ e₂) e₃) e₄
    have hRes := impEqTrans (impEqTrans (impLift A hR) (impCongR rsub ss (impRefl A)))
      (impLift A hStepEq)
    simpa [A, ss, hsub] using hRes
  by simpa [A, hsub] using
    Deriv.ruleInst a k (.ruleIndNat a hBase hStep)

/-- Internal step `countTri(n, s(k)) = add(isPos(sub(s(n), tri(s(k)))), countTri(n, k))`. -/
def countTri_succ (n k : Term) :
    Deriv (.eq (.ap₂ countTri n (.ap₁ .s k))
      (.ap₂ add (.ap₁ isPos (.ap₂ sub (.ap₁ .s n) (.ap₁ tri (.ap₁ .s k)))) (.ap₂ countTri n k))) :=
  eqTrans (eqTrans (.ax_R_step .o addPos subTri1 n k) (addPos_eq (.ap₂ subTri1 n k) _))
    (eqCongL add (.ap₂ countTri n k) (eqCong₁ isPos (subTri1_eq n k)))

/-- Internal base equation `countTri(n, O) = O`. -/
def countTri_zero (n : Term) : Deriv (.eq (.ap₂ countTri n .O) .O) :=
  eqTrans (.ax_R_base .o addPos subTri1 n) (.ax_o n)

/-- Helper: if `sub(a, b) = O` then `isPos(sub(s(b), a)) = s(O)`. -/
def isPos_succ_sub_of_sub_eq_zero (a b : Term) :
    Deriv (.imp (.eq (.ap₂ sub a b) .O) (.eq (.ap₁ isPos (.ap₂ sub (.ap₁ .s b) a)) (numeral 1))) :=
  let P := Formula.eq (.ap₂ sub a b) .O
  have h1 : Deriv (.imp P (.eq (.ap₂ add a (.ap₂ sub b a)) b)) := add_sub_of_sub_eq_zero a b
  have h2 : Deriv (.imp P (.eq (.ap₂ sub (.ap₁ .s b) a) (.ap₁ .s (.ap₂ sub b a)))) :=
    impEqTrans (impCongL sub a (impCong₁ .s (impEqSymm h1)))
      (impEqTrans (impLift P (eqCongL sub a (eqSymm (add_succ a (.ap₂ sub b a)))))
        (impLift P (sub_add_cancel_left a (.ap₁ .s (.ap₂ sub b a)))))
  impEqTrans (impCong₁ isPos h2) (impLift P (isPos_succ (.ap₂ sub b a)))

/-- First half of `diag`: for `k ≤ d`, `countTri(tri(d) + y, k) = k`. -/
private def countTri_le_diag (d y k : Term) :
    Deriv (.imp (.eq (.ap₂ sub k d) .O)
      (.eq (.ap₂ countTri (.ap₂ add (.ap₁ tri d) y) k) k)) :=
  let a := max (freshVarT d) (freshVarT y)
  have had : occursT a d = false := occursT_eq_false_of_freshVarT_le (Nat.le_max_left _ _)
  have hay : occursT a y = false := occursT_eq_false_of_freshVarT_le (Nat.le_max_right _ _)
  have hsubd (r : Term) : substT a r d = d := substT_of_not_occursT had r
  have hsuby (r : Term) : substT a r y = y := substT_of_not_occursT hay r
  let n := Term.ap₂ add (.ap₁ tri d) y
  let A : Formula := .imp (.eq (.ap₂ sub (.var a) d) .O) (.eq (.ap₂ countTri n (.var a)) (.var a))
  let hBase : Deriv (substF a .O A) := by
    simpa [A, n, hsubd, hsuby] using
      impLift (.eq (.ap₂ sub .O d) .O) (countTri_zero n)
  let hStep : Deriv (.imp A (substF a (.ap₁ .s (.var a)) A)) := by
    let Q := Formula.eq (.ap₂ sub (.ap₁ .s (.var a)) d) .O
    -- Under `Q : s(a) ≤ d`: `a ≤ d` and `tri(s(a)) ≤ tri(d) + y = n`.
    have hLePrev : Deriv (.imp Q (.eq (.ap₂ sub (.var a) d) .O)) :=
      sub_eq_zero_of_succ_sub_eq_zero (.var a) d
    have hIH : Deriv (.imp A (.imp Q (.eq (.ap₂ countTri n (.var a)) (.var a)))) :=
      impCompUnder (impRefl A) (impLift A hLePrev)
    have hTriLeD : Deriv (.imp Q (.eq (.ap₂ sub (.ap₁ tri (.ap₁ .s (.var a))) (.ap₁ tri d)) .O)) :=
      impEqTrans (impCongR sub (.ap₁ tri (.ap₁ .s (.var a)))
        (impCong₁ tri (impEqSymm (add_sub_of_sub_eq_zero (.ap₁ .s (.var a)) d))))
        (impLift Q (sub_tri_add_zero (.ap₁ .s (.var a)) (.ap₂ sub d (.ap₁ .s (.var a)))))
    have hTriLeN : Deriv (.imp Q (.eq (.ap₂ sub (.ap₁ tri (.ap₁ .s (.var a))) n) .O)) :=
      impMp (impMp (impLift Q (sub_eq_zero_trans (.ap₁ tri (.ap₁ .s (.var a))) (.ap₁ tri d) n))
        hTriLeD) (impLift Q (sub_add_right_zero (.ap₁ tri d) y))
    have hPos1 : Deriv (.imp Q
        (.eq (.ap₁ isPos (.ap₂ sub (.ap₁ .s n) (.ap₁ tri (.ap₁ .s (.var a))))) (numeral 1))) :=
      impComp (isPos_succ_sub_of_sub_eq_zero (.ap₁ tri (.ap₁ .s (.var a))) n) hTriLeN
    have h1 : Deriv (.imp A (.imp Q (.eq (.ap₂ countTri n (.ap₁ .s (.var a)))
        (.ap₂ add (.ap₁ isPos (.ap₂ sub (.ap₁ .s n) (.ap₁ tri (.ap₁ .s (.var a)))))
          (.ap₂ countTri n (.var a)))))) :=
      imp2Lift A Q (countTri_succ n (.var a))
    have h2 : Deriv (.imp A (.imp Q
        (.eq (.ap₂ add (.ap₁ isPos (.ap₂ sub (.ap₁ .s n) (.ap₁ tri (.ap₁ .s (.var a)))))
          (.ap₂ countTri n (.var a))) (.ap₂ add (numeral 1) (.ap₂ countTri n (.var a)))))) :=
      imp2CongL add (.ap₂ countTri n (.var a)) (impLift A hPos1)
    have h3 : Deriv (.imp A (.imp Q
        (.eq (.ap₂ add (numeral 1) (.ap₂ countTri n (.var a)))
          (.ap₂ add (numeral 1) (.var a))))) :=
      imp2CongR add (numeral 1) hIH
    have h4 : Deriv (.imp A (.imp Q (.eq (.ap₂ add (numeral 1) (.var a)) (.ap₁ .s (.var a))))) :=
      imp2Lift A Q (eqTrans (succ_add .O (.var a)) (eqCong₁ .s (zero_add (.var a))))
    have hRes := imp2EqTrans (imp2EqTrans (imp2EqTrans h1 h2) h3) h4
    simpa [A, n, Q, hsubd, hsuby] using hRes
  by simpa [A, n, hsubd, hsuby] using
    Deriv.ruleInst a k (.ruleIndNat a hBase hStep)

/-- Second half of `diag`: for `d = x + y` and any `m`, `countTri(tri(d) + y, d + m) = d`. -/
private def countTri_add_ge_diag (x y m : Term) :
    Deriv (.eq (.ap₂ countTri (.ap₂ add (.ap₁ tri (.ap₂ add x y)) y)
      (.ap₂ add (.ap₂ add x y) m)) (.ap₂ add x y)) :=
  let a := max (freshVarT x) (freshVarT y)
  have hax : occursT a x = false := occursT_eq_false_of_freshVarT_le (Nat.le_max_left _ _)
  have hay : occursT a y = false := occursT_eq_false_of_freshVarT_le (Nat.le_max_right _ _)
  have hsubx (r : Term) : substT a r x = x := substT_of_not_occursT hax r
  have hsuby (r : Term) : substT a r y = y := substT_of_not_occursT hay r
  let d := Term.ap₂ add x y
  let n := Term.ap₂ add (.ap₁ tri d) y
  let A : Formula := .eq (.ap₂ countTri n (.ap₂ add d (.var a))) d
  let hBase : Deriv (substF a .O A) := by
    have h0 := eqCongR countTri n (add_zero d)
    have h1 := Deriv.mp (countTri_le_diag d y d) (sub_self d)
    simpa [A, d, n, hsubx, hsuby] using eqTrans h0 h1
  let hStep : Deriv (.imp A (substF a (.ap₁ .s (.var a)) A)) := by
    -- Show `s(n) ≤ tri(s(d + a))` via `s(n) + x = tri(s(d)) ≤ tri(s(d) + a) = tri(s(d + a))`.
    have hSnEq : Deriv (.eq (.ap₁ tri (.ap₁ .s d)) (.ap₂ add (.ap₁ .s n) x)) := by
      have e1 := tri_succ d
      have e2 := succ_add d (.ap₁ tri d)
      have e3 := eqCong₁ .s (add_comm d (.ap₁ tri d))
      have e4 := eqCong₁ .s (eqCongR add (.ap₁ tri d) (add_comm x y))
      have e5 := eqCong₁ .s (eqSymm (add_assoc (.ap₁ tri d) y x))
      have e6 := eqSymm (succ_add n x)
      exact eqTrans (eqTrans (eqTrans (eqTrans (eqTrans e1 e2) e3) e4) e5) e6
    have hSnLeSd : Deriv (.eq (.ap₂ sub (.ap₁ .s n) (.ap₁ tri (.ap₁ .s d))) .O) :=
      eqTrans (eqCongR sub (.ap₁ .s n) hSnEq) (sub_add_right_zero (.ap₁ .s n) x)
    have hSdLe : Deriv (.eq (.ap₂ sub (.ap₁ tri (.ap₁ .s d))
        (.ap₁ tri (.ap₁ .s (.ap₂ add d (.var a))))) .O) :=
      eqTrans (eqCongR sub (.ap₁ tri (.ap₁ .s d))
        (eqCong₁ tri (eqSymm (succ_add d (.var a)))))
        (sub_tri_add_zero (.ap₁ .s d) (.var a))
    have hSubZero : Deriv (.eq (.ap₂ sub (.ap₁ .s n)
        (.ap₁ tri (.ap₁ .s (.ap₂ add d (.var a))))) .O) :=
      .mp (.mp (sub_eq_zero_trans (.ap₁ .s n) (.ap₁ tri (.ap₁ .s d))
        (.ap₁ tri (.ap₁ .s (.ap₂ add d (.var a))))) hSnLeSd) hSdLe
    have hIsPos0 : Deriv (.eq (.ap₁ isPos (.ap₂ sub (.ap₁ .s n)
        (.ap₁ tri (.ap₁ .s (.ap₂ add d (.var a)))))) .O) :=
      eqTrans (eqCong₁ isPos hSubZero) isPos_zero
    have hStepEq : Deriv (.eq (.ap₂ countTri n (.ap₂ add d (.ap₁ .s (.var a))))
        (.ap₂ countTri n (.ap₂ add d (.var a)))) :=
      eqTrans (eqCongR countTri n (add_succ d (.var a)))
        (eqTrans (countTri_succ n (.ap₂ add d (.var a)))
          (eqTrans (eqCongL add (.ap₂ countTri n (.ap₂ add d (.var a))) hIsPos0)
            (zero_add _)))
    have hRes := impEqTrans (impLift A hStepEq) (impRefl A)
    simpa [A, d, n, hsubx, hsuby] using hRes
  by simpa [A, d, n, hsubx, hsuby] using
    Deriv.ruleInst a m (.ruleIndNat a hBase hStep)

/-- Internal diagonal inverse: `diag(cantorJ(x, y)) = add(x, y)`. -/
def diag_cantorJ (x y : Term) : Deriv (.eq (.ap₁ diag (.ap₂ cantorJ x y)) (.ap₂ add x y)) :=
  let d := Term.ap₂ add x y
  let n := Term.ap₂ add (.ap₁ tri d) y
  have hDLeN : Deriv (.eq (.ap₂ sub d n) .O) :=
    .mp (.mp (sub_eq_zero_trans d (.ap₁ tri d) n) (sub_tri_self d))
      (sub_add_right_zero (.ap₁ tri d) y)
  have hNEq : Deriv (.eq n (.ap₂ add d (.ap₂ sub n d))) :=
    eqSymm (.mp (add_sub_of_sub_eq_zero d n) hDLeN)
  have h1 := eqCong₁ diag (cantorJ_eq x y)
  have h2 := eqTrans (.ax_C countTri .u .u n) (eqCong₂ countTri (.ax_u n) (.ax_u n))
  have h3 := eqCongR countTri n hNEq
  have h4 := countTri_add_ge_diag x y (.ap₂ sub n d)
  eqTrans (eqTrans (eqTrans h1 h2) h3) h4

/-- Internal second Cantor projection: `sndJ(cantorJ(x, y)) = y`. -/
def sndJ_cantorJ (x y : Term) : Deriv (.eq (.ap₁ sndJ (.ap₂ cantorJ x y)) y) :=
  let j := Term.ap₂ cantorJ x y
  have h1 := eqTrans (.ax_C sub .u (comp₁ tri diag) j)
    (eqCong₂ sub (.ax_u j) (comp₁_eq tri diag j))
  have h2 := eqCong₂ sub (cantorJ_eq x y) (eqCong₁ tri (diag_cantorJ x y))
  have h3 := sub_add_cancel_left (.ap₁ tri (.ap₂ add x y)) y
  eqTrans (eqTrans h1 h2) h3

/-- Internal first Cantor projection: `fstJ(cantorJ(x, y)) = x`. -/
def fstJ_cantorJ (x y : Term) : Deriv (.eq (.ap₁ fstJ (.ap₂ cantorJ x y)) x) :=
  let j := Term.ap₂ cantorJ x y
  have h1 := Deriv.ax_C sub diag sndJ j
  have h2 := eqCong₂ sub (diag_cantorJ x y) (sndJ_cantorJ x y)
  have h3 := sub_add_cancel_right x y
  eqTrans (eqTrans h1 h2) h3

/-- Internal first projection of `pair`: `fst(pair(x, y)) = x`. -/
def fst_pair (x y : Term) : Deriv (.eq (.ap₁ fst (.ap₂ pair x y)) x) :=
  let h1 := comp₁_eq fstJ pred (.ap₂ pair x y)
  let h2 := eqCong₁ fstJ (eqTrans (eqCong₁ pred (pair_eq_succ x y)) (pred_succ (.ap₂ cantorJ x y)))
  eqTrans (eqTrans h1 h2) (fstJ_cantorJ x y)

/-- Internal second projection of `pair`: `snd(pair(x, y)) = y`. -/
def snd_pair (x y : Term) : Deriv (.eq (.ap₁ snd (.ap₂ pair x y)) y) :=
  let h1 := comp₁_eq sndJ pred (.ap₂ pair x y)
  let h2 := eqCong₁ sndJ (eqTrans (eqCong₁ pred (pair_eq_succ x y)) (pred_succ (.ap₂ cantorJ x y)))
  eqTrans (eqTrans h1 h2) (sndJ_cantorJ x y)

/-- Standard-model evaluation of `fst (pair x y)`. -/
@[simp] theorem eval₁_fst_pair (x y : ℕ) : eval₁ fst (eval₂ pair x y) = x := by
  have h := bra_sound (fst_pair (.var 0) (.var 1)) (fun k ↦ if k = 0 then x else y)
  simpa [show (1 : ℕ) ≠ 0 by omega] using h

/-- Standard-model evaluation of `snd (pair x y)`. -/
@[simp] theorem eval₁_snd_pair (x y : ℕ) : eval₁ snd (eval₂ pair x y) = y := by
  have h := bra_sound (snd_pair (.var 0) (.var 1)) (fun k ↦ if k = 0 then x else y)
  simpa [show (1 : ℕ) ≠ 0 by omega] using h

/-- Standard-model evaluation of `fst 0`. -/
@[simp] theorem eval₁_fst_zero : eval₁ fst 0 = 0 := by
  have h : eval₁ fst 0 = eval₁ fst (eval₂ pair 0 0) := by
    simp only [fst, eval₁_comp₁, eval₁_pred, eval₂_pair, Nat.add_zero, eval₁_tri_zero]
  rw [h, eval₁_fst_pair]

/-- Standard-model evaluation of `snd 0`. -/
@[simp] theorem eval₁_snd_zero : eval₁ snd 0 = 0 := by
  have h : eval₁ snd 0 = eval₁ snd (eval₂ pair 0 0) := by
    simp only [snd, eval₁_comp₁, eval₁_pred, eval₂_pair, Nat.add_zero, eval₁_tri_zero]
  rw [h, eval₁_snd_pair]

/-- Every positive natural number is a `pair` of strictly smaller naturals. -/
theorem exists_eval₂_pair_of_pos {n : ℕ} (hn : 0 < n) :
    ∃ x y : ℕ, eval₂ pair x y = n := by
  -- Find the largest `d` such that `eval₁ tri d ≤ n - 1` by induction on `m = n - 1`.
  have hSurj : ∀ m : ℕ, ∃ x y : ℕ, eval₁ tri (x + y) + y = m := by
    intro m
    induction m with
    | zero => exact ⟨0, 0, by simp only [Nat.add_zero, eval₁_tri_zero]⟩
    | succ m ih =>
      rcases ih with ⟨x, y, hxy⟩
      cases x with
      | zero =>
        refine ⟨y + 1, 0, ?_⟩
        simp only [Nat.add_zero, eval₁_tri_succ]
        simp only [Nat.zero_add] at hxy
        omega
      | succ x =>
        refine ⟨x, y + 1, ?_⟩
        rw [show x + (y + 1) = (x + 1) + y by omega]
        omega
  rcases hSurj (n - 1) with ⟨x, y, hxy⟩
  exact ⟨x, y, by rw [eval₂_pair, hxy]; omega⟩

/-- Surjective round-trip: `pair (fst n) (snd n) = n` for every `n > 0`. -/
theorem eval₂_pair_fst_snd {n : ℕ} (hn : 0 < n) :
    eval₂ pair (eval₁ fst n) (eval₁ snd n) = n := by
  rcases exists_eval₂_pair_of_pos hn with ⟨x, y, rfl⟩
  rw [eval₁_fst_pair, eval₁_snd_pair]

/-- Strict decrease `eval₁ fst n < n` for every `n > 0`. -/
theorem eval₁_fst_lt {n : ℕ} (hn : 0 < n) : eval₁ fst n < n := by
  rcases exists_eval₂_pair_of_pos hn with ⟨x, y, rfl⟩
  rw [eval₁_fst_pair]
  exact lt_eval₂_pair_left x y

/-- Strict decrease `eval₁ snd n < n` for every `n > 0`. -/
theorem eval₁_snd_lt {n : ℕ} (hn : 0 < n) : eval₁ snd n < n := by
  rcases exists_eval₂_pair_of_pos hn with ⟨x, y, rfl⟩
  rw [eval₁_snd_pair]
  exact lt_eval₂_pair_right x y

/-! ### Equality, conditionals, and `switch₁` dispatch combinators -/

/-- Symmetric distance `dist(x, y) = (x - y) + (y - x)`. -/
@[expose] def dist : Fun₂ :=
  pairWith (.C add (.C sub fst snd) (.C sub snd fst))

/-- Boolean equality test `eqb(x, y) = 1` if `x = y` else `0`. -/
@[expose] def eqb : Fun₂ :=
  pairWith (comp₁ isZero (.C add (.C sub fst snd) (.C sub snd fst)))

/-- Unary equality conditional `ifEq₁ a b t e (x) = if a(x) = b(x) then t(x) else e(x)`. -/
@[expose] def ifEq₁ (a b t e : Fun₁) : Fun₁ :=
  ifZero₁ (.C dist a b) t e

/-- Conjunction of `{0, 1}`-valued unary predicates `and₁ p q (x) = p(x) * q(x)`. -/
@[expose] def and₁ (p q : Fun₁) : Fun₁ :=
  .C mul p q

/-- Multi-way tag dispatch `switch₁ disc deflt cases`: returns the first matching branch or
    `deflt`. -/
@[expose] def switch₁ (disc deflt : Fun₁) : List (ℕ × Fun₁) → Fun₁
  | [] => deflt
  | (k, f) :: rest => ifEq₁ disc (const₁ k) f (switch₁ disc deflt rest)

/-- Internal equation `dist(x, y) = add(sub(x, y), sub(y, x))`. -/
def dist_eq (x y : Term) :
    Deriv (.eq (.ap₂ dist x y) (.ap₂ add (.ap₂ sub x y) (.ap₂ sub y x))) :=
  let p := Term.ap₂ pair x y
  let h1 := pairWith_eq (.C add (.C sub fst snd) (.C sub snd fst)) x y
  let h2 := Deriv.ax_C add (.C sub fst snd) (.C sub snd fst) p
  let hL := eqTrans (.ax_C sub fst snd p) (eqCong₂ sub (fst_pair x y) (snd_pair x y))
  let hR := eqTrans (.ax_C sub snd fst p) (eqCong₂ sub (snd_pair x y) (fst_pair x y))
  eqTrans (eqTrans h1 h2) (eqCong₂ add hL hR)

/-- Internal equation `dist(x, x) = O`. -/
def dist_self (x : Term) : Deriv (.eq (.ap₂ dist x x) .O) :=
  eqTrans (dist_eq x x) (eqTrans (eqCong₂ add (sub_self x) (sub_self x)) (add_zero .O))

/-- Internal soundness of `dist`: `dist(x, y) = O ⊃ x = y`. -/
def eq_of_dist_eq_zero (x y : Term) :
    Deriv (.imp (.eq (.ap₂ dist x y) .O) (.eq x y)) :=
  impComp (eq_of_distTerm_eq_zero x y)
    (impEqTrans (impLift (.eq (.ap₂ dist x y) .O) (eqSymm (dist_eq x y))) (impRefl _))

/-- Internal equation `eqb(x, y) = isZero(dist(x, y))`. -/
def eqb_eq (x y : Term) : Deriv (.eq (.ap₂ eqb x y) (.ap₁ isZero (.ap₂ dist x y))) :=
  let p := Term.ap₂ pair x y
  let body := Fun₁.C add (.C sub fst snd) (.C sub snd fst)
  let h1 := pairWith_eq (comp₁ isZero body) x y
  let h2 := comp₁_eq isZero body p
  let h3 := eqCong₁ isZero (eqSymm (pairWith_eq body x y))
  eqTrans (eqTrans h1 h2) h3

/-- Internal equation `eqb(x, x) = numeral 1`. -/
def eqb_self (x : Term) : Deriv (.eq (.ap₂ eqb x x) (numeral 1)) :=
  eqTrans (eqb_eq x x) (eqTrans (eqCong₁ isZero (dist_self x)) isZero_zero)

/-- Standard-model evaluation of `dist`. -/
@[simp] theorem eval₂_dist (x y : ℕ) : eval₂ dist x y = (x - y) + (y - x) := by
  have h := bra_sound (dist_eq (.var 0) (.var 1)) (fun k ↦ if k = 0 then x else y)
  simpa [show (1 : ℕ) ≠ 0 by omega] using h

/-- Standard-model evaluation of `eqb`. -/
@[simp] theorem eval₂_eqb (x y : ℕ) : eval₂ eqb x y = if x = y then 1 else 0 := by
  have h := bra_sound (eqb_eq (.var 0) (.var 1)) (fun k ↦ if k = 0 then x else y)
  simp only [evalFormula_eq, evalTerm_var, evalTerm_ap₁, evalTerm_ap₂, eval₁_isZero, eval₂_dist,
    ↓reduceIte, show (1 : ℕ) ≠ 0 by omega] at h
  rw [h]
  split <;> split <;> omega

/-- Standard-model evaluation of `ifEq₁`. -/
@[simp] theorem eval₁_ifEq₁ (a b t e : Fun₁) (x : ℕ) :
    eval₁ (ifEq₁ a b t e) x = if eval₁ a x = eval₁ b x then eval₁ t x else eval₁ e x := by
  simp only [ifEq₁, eval₁_ifZero₁, eval₁, eval₂_dist]
  split <;> split <;> omega

/-- Standard-model evaluation of `and₁`. -/
@[simp] theorem eval₁_and₁ (p q : Fun₁) (x : ℕ) :
    eval₁ (and₁ p q) x = eval₁ p x * eval₁ q x := by
  simp only [and₁, eval₁, eval₂_mul]

/-- Standard-model evaluation of `switch₁` on the empty branch list. -/
@[simp] theorem eval₁_switch₁_nil (disc deflt : Fun₁) (x : ℕ) :
    eval₁ (switch₁ disc deflt []) x = eval₁ deflt x := rfl

/-- Standard-model evaluation of `switch₁` on a cons branch. -/
@[simp] theorem eval₁_switch₁_cons (disc deflt : Fun₁) (k : ℕ) (f : Fun₁)
    (rest : List (ℕ × Fun₁)) (x : ℕ) :
    eval₁ (switch₁ disc deflt ((k, f) :: rest)) x =
      if eval₁ disc x = k then eval₁ f x else eval₁ (switch₁ disc deflt rest) x := by
  simp only [switch₁, eval₁_ifEq₁, eval₁_const₁]

/-- Standard-model evaluation of `switch₁`. -/
theorem eval₁_switch₁ (disc deflt : Fun₁) (cases : List (ℕ × Fun₁)) (x : ℕ) :
    eval₁ (switch₁ disc deflt cases) x =
      match cases.find? (fun p ↦ decide (eval₁ disc x = p.1)) with
      | some (_, f) => eval₁ f x
      | none => eval₁ deflt x := by
  induction cases with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, f⟩
    simp only [switch₁, eval₁_ifEq₁, eval₁_const₁, List.find?_cons]
    by_cases h : eval₁ disc x = k
    · simp only [h, decide_true, ↓reduceIte]
    · simp only [h, decide_false, ↓reduceIte, ih]

/-- Concrete numeral subtraction: `sub(k_m, k_n) = k_{m - n}`. -/
def sub_numeral : (m n : ℕ) → Deriv (.eq (.ap₂ sub (numeral m) (numeral n)) (numeral (m - n)))
  | m, 0 => sub_zero (numeral m)
  | 0, n + 1 => by simpa only [numeral, Nat.zero_sub] using zero_sub (numeral (n + 1))
  | m + 1, n + 1 => by
    simpa only [numeral, Nat.add_sub_add_right] using
      eqTrans (succ_sub_succ (numeral m) (numeral n)) (sub_numeral m n)

/-- Concrete numeral addition: `add(k_m, k_n) = k_{m + n}`. -/
def add_numeral : (m n : ℕ) → Deriv (.eq (.ap₂ add (numeral m) (numeral n)) (numeral (m + n)))
  | m, 0 => add_zero (numeral m)
  | m, n + 1 =>
    eqTrans (add_succ (numeral m) (numeral n)) (eqCong₁ .s (add_numeral m n))

/-- Concrete numeral distance: for `m ≠ n`, `dist(k_m, k_n) = s(k_w)` for an explicit `w`. -/
def dist_numeral_ne {m n : ℕ} (hne : m ≠ n) :
    Σ w : ℕ, Deriv (.eq (.ap₂ dist (numeral m) (numeral n)) (.ap₁ .s (numeral w))) :=
  let w := ((m - n) + (n - m)) - 1
  have hw : (m - n) + (n - m) = w + 1 := by omega
  let h : Deriv (.eq (.ap₂ dist (numeral m) (numeral n)) (numeral ((m - n) + (n - m)))) :=
    eqTrans (dist_eq (numeral m) (numeral n))
      (eqTrans (eqCong₂ add (sub_numeral m n) (sub_numeral n m)) (add_numeral (m - n) (n - m)))
  ⟨w, by simpa only [hw, numeral_succ] using h⟩

/-- Internal `ifEq₁` true branch under hypothesis `P`. -/
def imp_ifEq₁_eq (a b t e : Fun₁) {P : Formula} {x : Term}
    (h : Deriv (.imp P (.eq (.ap₁ a x) (.ap₁ b x)))) :
    Deriv (.imp P (.eq (.ap₁ (ifEq₁ a b t e) x) (.ap₁ t x))) :=
  let hc : Deriv (.imp P (.eq (.ap₁ (.C dist a b) x) .O)) :=
    impEqTrans (impLift P (.ax_C dist a b x))
      (impEqTrans (impCongL dist (.ap₁ b x) h) (impLift P (dist_self (.ap₁ b x))))
  imp_ifZero₁_zero (.C dist a b) t e hc

/-- Internal `ifEq₁` false branch when `a(x) = k_m` and `b(x) = k_n` with `m ≠ n`. -/
def imp_ifEq₁_ne_numeral (a b t e : Fun₁) {P : Formula} {x : Term} {m n : ℕ} (hne : m ≠ n)
    (ha : Deriv (.imp P (.eq (.ap₁ a x) (numeral m))))
    (hb : Deriv (.imp P (.eq (.ap₁ b x) (numeral n)))) :
    Deriv (.imp P (.eq (.ap₁ (ifEq₁ a b t e) x) (.ap₁ e x))) :=
  let ⟨w, hw⟩ := dist_numeral_ne hne
  let hc : Deriv (.imp P (.eq (.ap₁ (.C dist a b) x) (.ap₁ .s (numeral w)))) :=
    impEqTrans (impLift P (.ax_C dist a b x))
      (impEqTrans (impCong₂ dist ha hb) (impLift P hw))
  imp_ifZero₁_succ (.C dist a b) t e hc

/-- Internal `switch₁` lookup under hypothesis `P`: if `disc(x) = k_m` and the first matching
    entry in `cases` is `(m, f)`, then `switch₁ disc deflt cases (x) = f(x)`. -/
def imp_switch₁_eq (disc deflt : Fun₁) : (cases : List (ℕ × Fun₁)) →
    {P : Formula} → {x : Term} → {m : ℕ} →
    Deriv (.imp P (.eq (.ap₁ disc x) (numeral m))) →
    ∀ {f : Fun₁},
      cases.find? (fun p ↦ decide (m = p.1)) = some (m, f) →
      Deriv (.imp P (.eq (.ap₁ (switch₁ disc deflt cases) x) (.ap₁ f x)))
  | [], _, _, _, _, _, h => by simp only [List.find?_nil, reduceCtorEq] at h
  | (k, g) :: rest, P, x, m, hdisc, f, hfind =>
    if hmk : m = k then
      have hgf : g = f := by
        subst hmk
        simp only [List.find?_cons, decide_true, Option.some.injEq, Prod.mk.injEq,
          true_and] at hfind
        exact hfind
      have hEq : Deriv (.imp P (.eq (.ap₁ disc x) (.ap₁ (const₁ k) x))) :=
        impEqTrans hdisc (impLift P (eqSymm (hmk ▸ const₁_eq k x)))
      hgf ▸ imp_ifEq₁_eq disc (const₁ k) g (switch₁ disc deflt rest) hEq
    else
      have hfind' : rest.find? (fun p ↦ decide (m = p.1)) = some (m, f) := by
        simpa only [List.find?_cons, hmk, decide_false] using hfind
      let hStep := imp_ifEq₁_ne_numeral disc (const₁ k) g (switch₁ disc deflt rest) hmk
        hdisc (impLift P (const₁_eq k x))
      impEqTrans hStep (imp_switch₁_eq disc deflt rest hdisc hfind')

/-- Unconditional `switch₁` lookup when `⊢ disc(x) = k_m`. -/
def switch₁_eq (disc deflt : Fun₁) (cases : List (ℕ × Fun₁)) {x : Term} {m : ℕ}
    (hdisc : Deriv (.eq (.ap₁ disc x) (numeral m))) {f : Fun₁}
    (hfind : cases.find? (fun p ↦ decide (m = p.1)) = some (m, f)) :
    Deriv (.eq (.ap₁ (switch₁ disc deflt cases) x) (.ap₁ f x)) :=
  .mp (imp_switch₁_eq disc deflt cases (impLift (.eq .O .O) hdisc) hfind) (eqRefl .O)

end Papers.arxiv_2606_01898
