module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florin Felix Nichita, "Meeting Solomon
   Marcus", arXiv:2605.18061 (v1), https://arxiv.org/abs/2605.18061. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LeftBrace.YangBaxter
public import PaperLib.Algebra.Quandle.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2605_18061.RackTrigonometry

/-!
# Euler Formulas and Yang--Baxter Systems in Racks

This module formalizes dual racks (`DualRack`), self-dual projection racks (`sndRack`), the
product rack operation `prodDualBox` on `S × S` corresponding to `S × DualRack S`, the rack
exponential `rackExp`, the diagonal rack homomorphism `diagShelfHom`, the Euler formula and
Euler identity in racks and weak racks, the comparison with the classical complex Euler formula
(`classical_euler_formula`) and identity (`classical_euler_identity`), the hyperbolic rack
operators `rackCosh` and `rackSinh`
together with the hyperbolic Euler decomposition, and solutions to the quantum Yang--Baxter
equation and Brzeziński--Nichita Yang--Baxter systems arising from `rackExp`, `rackCosh`,
`rackSinh`, `rackLeftQYBE`, and `rackRightQYBE` in Florin Felix Nichita's *Meeting Solomon Marcus*.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_18061

open scoped Quandles

/-! ### Dual Rack and Self-Dual Rack -/

/-- Type wrapper equipping a rack or weak rack `S` with the opposite operations
`a * b = b ◇ a` and `a • b = b · a`. -/
@[ext]
structure DualRack (S : Type*) where
  /-- Wraps an element of `S` as an element of `DualRack S`. -/
  ofVal ::
  /-- Extracts the underlying element of `S`. -/
  val : S

namespace DualRack

/-- Canonical bijection between `DualRack S` and `S`. -/
def equiv (S : Type*) : DualRack S ≃ S :=
  ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp]
theorem equiv_apply {S : Type*} (x : DualRack S) :
    equiv S x = x.val := by
  rfl

@[simp]
theorem equiv_symm_apply {S : Type*} (x : S) :
    (equiv S).symm x = ofVal x := by
  rfl

/-- Dual rack structure on `DualRack S` with main operation `a * b = b ◇ a = a ◃⁻¹ b`
and second operation `a • b = b · a = b ◃ a` (so `invAct a b = a ◃ b`). -/
instance instRackDualRack {S : Type*} [Rack S] : Rack (DualRack S) where
  act a b := ofVal (a.val ◃⁻¹ b.val)
  self_distrib := by
    intro a b c
    exact congrArg ofVal Rack.self_distrib_inv
  invAct a b := ofVal (a.val ◃ b.val)
  left_inv a b := congrArg ofVal (Rack.act_invAct_eq a.val b.val)
  right_inv a b := congrArg ofVal (Rack.invAct_act_eq a.val b.val)

@[simp]
theorem act_eq {S : Type*} [Rack S] (a b : DualRack S) :
    a ◃ b = ofVal (a.val ◃⁻¹ b.val) := by
  rfl

@[simp]
theorem invAct_eq {S : Type*} [Rack S] (a b : DualRack S) :
    a ◃⁻¹ b = ofVal (a.val ◃ b.val) := by
  rfl

end DualRack

/-- Dual weak-rack structure on `DualRack S` with opposite operations
`a * b = b ◇ a` and `a • b = b · a`. -/
@[instance_reducible]
def dualWeakRack {S : Type*} [WeakRack S] : WeakRack (DualRack S) where
  wmul a b := DualRack.ofVal (WeakRack.wdiamond b.val a.val)
  wdiamond a b := DualRack.ofVal (WeakRack.wmul b.val a.val)
  wmul_self_distrib a b c :=
    congrArg DualRack.ofVal (WeakRack.wdiamond_self_distrib a.val b.val c.val)
  wdiamond_wmul_self a b :=
    congrArg DualRack.ofVal (WeakRack.wdiamond_wmul_self a.val b.val).symm
  wdiamond_self_distrib a b c :=
    congrArg DualRack.ofVal (WeakRack.wmul_self_distrib a.val b.val c.val)

instance DualRack.instWeakRack {S : Type*} [WeakRack S] : WeakRack (DualRack S) :=
  dualWeakRack

@[simp]
theorem dualWeakRack_wmul {S : Type*} [WeakRack S] (a b : DualRack S) :
    (dualWeakRack (S := S)).wmul a b = DualRack.ofVal (WeakRack.wdiamond b.val a.val) := by
  rfl

@[simp]
theorem dualWeakRack_wdiamond {S : Type*} [WeakRack S] (a b : DualRack S) :
    (dualWeakRack (S := S)).wdiamond a b = DualRack.ofVal (WeakRack.wmul b.val a.val) := by
  rfl

/-- The self-dual projection rack on any type `X`, with `a · b = b` and `a ◇ b = a`. -/
@[instance_reducible]
def sndRack (X : Type*) : Rack X :=
  rackOfTwoOps
    (fun _ b ↦ b)
    (fun a _ ↦ a)
    (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl)

theorem sndRack_act (X : Type*) (a b : X) :
    (sndRack X).act a b = b :=
  rackOfTwoOps_act _ _ _ _ _ _ a b

theorem sndRack_invAct (X : Type*) (a b : X) :
    (sndRack X).invAct a b = b :=
  rackOfTwoOps_invAct (fun _ y ↦ y) (fun x _ ↦ x) _ _ _ _ a b

/-- The rack `sndRack X` is self-dual: its dual operations `a * b = b ◇ a` and `a • b = b · a`
coincide with `a · b` and `a ◇ b`, respectively. -/
theorem sndRack_self_dual (X : Type*) (a b : X) :
    (sndRack X).invAct a b = (sndRack X).act a b ∧
      (sndRack X).act b a = (sndRack X).invAct b a :=
  ⟨by simp, by simp⟩

/-! ### Product with the Dual Rack, Exponential Map, and Diagonal Morphism -/

/-- The product rack operation `(x, y) □ (u, v) = (x ◃ u, v ◇ y) = (x ◃ u, y * v)` on `S × S`
induced by `S × DualRack S`. -/
def prodDualBox {S : Type*} [Rack S] (p q : S × S) : S × S :=
  (p.1 ◃ q.1, p.2 ◃⁻¹ q.2)

theorem prodDualBox_def {S : Type*} [Rack S] :
    (prodDualBox : S × S → S × S → S × S) = fun p q ↦ (p.1 ◃ q.1, p.2 ◃⁻¹ q.2) := by
  rfl

@[simp]
theorem prodDualBox_apply {S : Type*} [Rack S] (x y u v : S) :
    prodDualBox (x, y) (u, v) = (x ◃ u, y ◃⁻¹ v) := by
  rfl

/-- `prodDualBox` agrees under `id × DualRack.ofVal` with the canonical product rack action
on `S × DualRack S` from `Rack.instProd`. -/
theorem prodDualBox_eq_dualRack_act {S : Type*} [Rack S] (p q : S × S) :
    Prod.map id DualRack.ofVal (prodDualBox p q) =
      (p.1, DualRack.ofVal p.2) ◃ (q.1, DualRack.ofVal q.2) := by
  rfl

/-- The rack exponential `exp_a (x, y) = (a ◃ x, a * y) = (a ◃ x, a ◃⁻¹ y)` on `S × S`. -/
def rackExp {S : Type*} [Rack S] (a : S) (p : S × S) : S × S :=
  (a ◃ p.1, a ◃⁻¹ p.2)

theorem rackExp_def {S : Type*} [Rack S] (a : S) :
    rackExp a = fun p ↦ (a ◃ p.1, a ◃⁻¹ p.2) := by
  rfl

@[simp]
theorem rackExp_apply {S : Type*} [Rack S] (a x y : S) :
    rackExp a (x, y) = (a ◃ x, a ◃⁻¹ y) := by
  rfl

/-- The rack exponential `rackExp a` is an endomorphism of `(S × S, prodDualBox)`:
`a^{(x, y) □ (u, v)} = a^{(x, y)} □ a^{(u, v)}`. -/
theorem rackExp_prodDualBox {S : Type*} [Rack S] (a : S) (p q : S × S) :
    rackExp a (prodDualBox p q) = prodDualBox (rackExp a p) (rackExp a q) :=
  Prod.ext Shelf.self_distrib Rack.self_distrib_inv

/-- The diagonal map `Δ : S → S × S` sending `x ↦ (x, x)`. -/
def diagMap (S : Type*) (x : S) : S × S :=
  (x, x)

theorem diagMap_def (S : Type*) :
    diagMap S = fun x ↦ (x, x) := by
  rfl

@[simp]
theorem diagMap_apply (S : Type*) (x : S) :
    diagMap S x = (x, x) := by
  rfl

/-- The diagonal map `x ↦ (x, x)` bundled as a rack morphism `S →◃ S × S` for the
componentwise product rack `S × S`. -/
def diagShelfHom (S : Type*) [Rack S] : S →◃ S × S where
  toFun := diagMap S
  map_act' := rfl

@[simp]
theorem diagShelfHom_apply (S : Type*) [Rack S] (x : S) :
    diagShelfHom S x = (x, x) := by
  rfl

/-! ### Euler Formula and Euler Identity in Racks and Weak Racks -/

/-- Euler formula in racks: `exp_e ∘ Δ = (cos × sin) ∘ Δ`. -/
theorem rack_euler_formula {S : Type*} [Rack S] (e : S) :
    rackExp e ∘ diagMap S = Prod.map (rackCos e) (rackSin e) ∘ diagMap S := by
  funext _
  simp

/-- Pointwise Euler formula in racks: `exp_e (x, x) = (cos x, sin x)`. -/
theorem rack_euler_formula_apply {S : Type*} [Rack S] (e x : S) :
    rackExp e (x, x) = (rackCos e x, rackSin e x) := by
  simp

/-- Euler identity in racks: `exp_e (Δ Π) = (U, O)`. -/
theorem rack_euler_identity {S : Type*} [Rack S] (e O : S) :
    rackExp e (diagMap S (rackPi e O)) = (rackUnit e O, O) := by
  simp [rackPi_def, rackUnit_def, Rack.invAct_act_eq]

/-- Weak-rack analogue of the pointwise Euler formula:
`(wmul e x, wdiamond x e) = (weakRackCos e x, weakRackSin e x)`. -/
theorem weakRack_euler_formula_apply {S : Type*} [WeakRack S] (e x : S) :
    (WeakRack.wmul e x, WeakRack.wdiamond x e) = (weakRackCos e x, weakRackSin e x) := by
  simp

/-! ### Classical Euler Formula and Hyperbolic Rack Functions -/

/-- Classical Euler's formula `exp (i * x) = cos x + i * sin x` for all `x : ℝ`. -/
theorem classical_euler_formula (x : ℝ) :
    Complex.exp (Complex.I * x) = Complex.cos x + Complex.I * Complex.sin x := by
  rw [mul_comm Complex.I (x : ℂ), Complex.exp_mul_I, mul_comm Complex.I]

/-- Embedding `j : ℝ → ℝ × ℝ` of the imaginary axis `x ↦ (0, x)`. -/
def imagAxisEmbed (x : ℝ) : ℝ × ℝ :=
  (0, x)

theorem imagAxisEmbed_def :
    imagAxisEmbed = fun x ↦ (0, x) := by
  rfl

@[simp]
theorem imagAxisEmbed_apply (x : ℝ) :
    imagAxisEmbed x = (0, x) := by
  rfl

/-- Pair form of the classical Euler formula along `imagAxisEmbed`:
`(Re (exp (i * (j x).2)), Im (exp (i * (j x).2))) = ((Real.cos × Real.sin) ∘ Δ) x`. -/
theorem classical_euler_pair_formula (x : ℝ) :
    ((Complex.exp (Complex.I * (imagAxisEmbed x).2)).re,
      (Complex.exp (Complex.I * (imagAxisEmbed x).2)).im) =
      (Prod.map Real.cos Real.sin ∘ diagMap ℝ) x := by
  simp [imagAxisEmbed, diagMap, mul_comm Complex.I (x : ℂ), Complex.exp_mul_I,
    Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-- Classical Euler's identity `exp (i * π) = -1`. -/
theorem classical_euler_identity :
    Complex.exp (Complex.I * Real.pi) = -1 := by
  rw [mul_comm, Complex.exp_pi_mul_I]

/-- The rack hyperbolic cosine operator `cosh (x, y) = (e ◃ x, y)` on `S × S`. -/
def rackCosh {S : Type*} [Rack S] (e : S) (p : S × S) : S × S :=
  (e ◃ p.1, p.2)

theorem rackCosh_def {S : Type*} [Rack S] (e : S) :
    rackCosh e = fun p ↦ (e ◃ p.1, p.2) := by
  rfl

@[simp]
theorem rackCosh_apply {S : Type*} [Rack S] (e x y : S) :
    rackCosh e (x, y) = (e ◃ x, y) := by
  rfl

/-- The rack hyperbolic sine operator `sinh (x, y) = (x, e ◃⁻¹ y)` on `S × S`. -/
def rackSinh {S : Type*} [Rack S] (e : S) (p : S × S) : S × S :=
  (p.1, e ◃⁻¹ p.2)

theorem rackSinh_def {S : Type*} [Rack S] (e : S) :
    rackSinh e = fun p ↦ (p.1, e ◃⁻¹ p.2) := by
  rfl

@[simp]
theorem rackSinh_apply {S : Type*} [Rack S] (e x y : S) :
    rackSinh e (x, y) = (x, e ◃⁻¹ y) := by
  rfl

/-- Hyperbolic Euler decomposition in racks: `exp_e = cosh ∘ sinh = sinh ∘ cosh`. -/
theorem rack_hyperbolic_euler_formula {S : Type*} [Rack S] (e : S) :
    rackExp e = rackCosh e ∘ rackSinh e ∧ rackExp e = rackSinh e ∘ rackCosh e :=
  ⟨rfl, rfl⟩

/-! ### Quantum Yang--Baxter Equation and Yang--Baxter Systems -/

/-- For a map `R : X × X → X × X`, `map13 R` acts on the first and third components of
`X × X × X` by `R` while fixing the middle component. -/
def map13 {X : Type*} (R : X × X → X × X) (t : X × X × X) : X × X × X :=
  ((R (t.1, t.2.2)).1, t.2.1, (R (t.1, t.2.2)).2)

theorem map13_def {X : Type*} (R : X × X → X × X) :
    map13 R = fun t ↦ ((R (t.1, t.2.2)).1, t.2.1, (R (t.1, t.2.2)).2) := by
  rfl

@[simp]
theorem map13_apply {X : Type*} (R : X × X → X × X) (x y z : X) :
    map13 R (x, y, z) = ((R (x, z)).1, y, (R (x, z)).2) := by
  rfl

/-- A map `R : X × X → X × X` solves the Quantum Yang--Baxter Equation
`R¹² ∘ R¹³ ∘ R²³ = R²³ ∘ R¹³ ∘ R¹²`. -/
def IsQuantumYBESolution {X : Type*} (R : X × X → X × X) : Prop :=
  YangBaxter.map12 R ∘ map13 R ∘ YangBaxter.map23 R =
    YangBaxter.map23 R ∘ map13 R ∘ YangBaxter.map12 R

theorem isQuantumYBESolution_def {X : Type*} (R : X × X → X × X) :
    IsQuantumYBESolution R =
      (YangBaxter.map12 R ∘ map13 R ∘ YangBaxter.map23 R =
        YangBaxter.map23 R ∘ map13 R ∘ YangBaxter.map12 R) := by
  rfl

@[simp]
theorem isQuantumYBESolution_iff {X : Type*} (R : X × X → X × X) :
    IsQuantumYBESolution R ↔
      YangBaxter.map12 R ∘ map13 R ∘ YangBaxter.map23 R =
        YangBaxter.map23 R ∘ map13 R ∘ YangBaxter.map12 R :=
  Iff.rfl

/-- A pair `(W, R)` of maps `X × X → X × X` forms a two-operator Yang--Baxter system when
`W` and `R` solve the Quantum Yang--Baxter Equation and satisfy
`R²³ ∘ R¹³ ∘ W¹² = W¹² ∘ R¹³ ∘ R²³`. -/
def IsTwoYangBaxterSystem {X : Type*} (W R : X × X → X × X) : Prop :=
  IsQuantumYBESolution W ∧ IsQuantumYBESolution R ∧
    YangBaxter.map23 R ∘ map13 R ∘ YangBaxter.map12 W =
      YangBaxter.map12 W ∘ map13 R ∘ YangBaxter.map23 R

theorem isTwoYangBaxterSystem_def {X : Type*} (W R : X × X → X × X) :
    IsTwoYangBaxterSystem W R =
      (IsQuantumYBESolution W ∧ IsQuantumYBESolution R ∧
        YangBaxter.map23 R ∘ map13 R ∘ YangBaxter.map12 W =
          YangBaxter.map12 W ∘ map13 R ∘ YangBaxter.map23 R) := by
  rfl

@[simp]
theorem isTwoYangBaxterSystem_iff {X : Type*} (W R : X × X → X × X) :
    IsTwoYangBaxterSystem W R ↔
      IsQuantumYBESolution W ∧ IsQuantumYBESolution R ∧
        YangBaxter.map23 R ∘ map13 R ∘ YangBaxter.map12 W =
          YangBaxter.map12 W ∘ map13 R ∘ YangBaxter.map23 R :=
  Iff.rfl

/-- A triple `(W, R, Z)` of maps `X × X → X × X` forms a Brzeziński--Nichita Yang--Baxter
system when `W`, `R`, `Z` solve the Quantum Yang--Baxter Equation together with the four
compatibility identities relating `(W, R)`, `(R, Z)`, and `(W, Z)`. -/
def IsYangBaxterSystem {X : Type*} (W R Z : X × X → X × X) : Prop :=
  IsQuantumYBESolution W ∧ IsQuantumYBESolution R ∧ IsQuantumYBESolution Z ∧
    YangBaxter.map23 R ∘ map13 R ∘ YangBaxter.map12 W =
      YangBaxter.map12 W ∘ map13 R ∘ YangBaxter.map23 R ∧
    YangBaxter.map12 R ∘ map13 R ∘ YangBaxter.map23 Z =
      YangBaxter.map23 Z ∘ map13 R ∘ YangBaxter.map12 R ∧
    YangBaxter.map23 Z ∘ map13 W ∘ YangBaxter.map12 W =
      YangBaxter.map12 W ∘ map13 W ∘ YangBaxter.map23 Z ∧
    YangBaxter.map12 W ∘ map13 Z ∘ YangBaxter.map23 Z =
      YangBaxter.map23 Z ∘ map13 Z ∘ YangBaxter.map12 W

theorem isYangBaxterSystem_def {X : Type*} (W R Z : X × X → X × X) :
    IsYangBaxterSystem W R Z =
      (IsQuantumYBESolution W ∧ IsQuantumYBESolution R ∧ IsQuantumYBESolution Z ∧
        YangBaxter.map23 R ∘ map13 R ∘ YangBaxter.map12 W =
          YangBaxter.map12 W ∘ map13 R ∘ YangBaxter.map23 R ∧
        YangBaxter.map12 R ∘ map13 R ∘ YangBaxter.map23 Z =
          YangBaxter.map23 Z ∘ map13 R ∘ YangBaxter.map12 R ∧
        YangBaxter.map23 Z ∘ map13 W ∘ YangBaxter.map12 W =
          YangBaxter.map12 W ∘ map13 W ∘ YangBaxter.map23 Z ∧
        YangBaxter.map12 W ∘ map13 Z ∘ YangBaxter.map23 Z =
          YangBaxter.map23 Z ∘ map13 Z ∘ YangBaxter.map12 W) := by
  rfl

@[simp]
theorem isYangBaxterSystem_iff {X : Type*} (W R Z : X × X → X × X) :
    IsYangBaxterSystem W R Z ↔
      IsQuantumYBESolution W ∧ IsQuantumYBESolution R ∧ IsQuantumYBESolution Z ∧
        YangBaxter.map23 R ∘ map13 R ∘ YangBaxter.map12 W =
          YangBaxter.map12 W ∘ map13 R ∘ YangBaxter.map23 R ∧
        YangBaxter.map12 R ∘ map13 R ∘ YangBaxter.map23 Z =
          YangBaxter.map23 Z ∘ map13 R ∘ YangBaxter.map12 R ∧
        YangBaxter.map23 Z ∘ map13 W ∘ YangBaxter.map12 W =
          YangBaxter.map12 W ∘ map13 W ∘ YangBaxter.map23 Z ∧
        YangBaxter.map12 W ∘ map13 Z ∘ YangBaxter.map23 Z =
          YangBaxter.map23 Z ∘ map13 Z ∘ YangBaxter.map12 W :=
  Iff.rfl

/-- `rackExp e` is a solution to the Quantum Yang--Baxter Equation. -/
theorem isQuantumYBESolution_rackExp {S : Type*} [Rack S] (e : S) :
    IsQuantumYBESolution (rackExp e) := by
  funext ⟨x, y, z⟩
  simp [Rack.invAct_act_eq, Rack.act_invAct_eq]

/-- `rackCosh e` is a solution to the Quantum Yang--Baxter Equation. -/
theorem isQuantumYBESolution_rackCosh {S : Type*} [Rack S] (e : S) :
    IsQuantumYBESolution (rackCosh e) := by
  funext ⟨x, y, z⟩
  rfl

/-- `rackSinh e` is a solution to the Quantum Yang--Baxter Equation. -/
theorem isQuantumYBESolution_rackSinh {S : Type*} [Rack S] (e : S) :
    IsQuantumYBESolution (rackSinh e) := by
  funext ⟨x, y, z⟩
  rfl

/-- The standard left rack solution `W(x, y) = (x, x ◃ y)` to the Quantum Yang--Baxter
Equation. -/
def rackLeftQYBE (S : Type*) [Rack S] (p : S × S) : S × S :=
  (p.1, p.1 ◃ p.2)

theorem rackLeftQYBE_def (S : Type*) [Rack S] :
    rackLeftQYBE S = fun p ↦ (p.1, p.1 ◃ p.2) := by
  rfl

@[simp]
theorem rackLeftQYBE_apply (S : Type*) [Rack S] (x y : S) :
    rackLeftQYBE S (x, y) = (x, x ◃ y) := by
  rfl

/-- `rackLeftQYBE S` solves the Quantum Yang--Baxter Equation. -/
theorem isQuantumYBESolution_rackLeftQYBE (S : Type*) [Rack S] :
    IsQuantumYBESolution (rackLeftQYBE S) := by
  funext ⟨x, y, z⟩
  simp only [Function.comp_apply, YangBaxter.map12_apply, map13_apply,
    YangBaxter.map23_apply, rackLeftQYBE_apply]
  rw [Shelf.self_distrib]

/-- Compatibility between `rackExp e` and `rackLeftQYBE S`:
`exp_e²³ ∘ exp_e¹³ ∘ W¹² = W¹² ∘ exp_e¹³ ∘ exp_e²³`. -/
theorem rackExp_comm_rackLeftQYBE {S : Type*} [Rack S] (e : S) :
    YangBaxter.map23 (rackExp e) ∘ map13 (rackExp e) ∘ YangBaxter.map12 (rackLeftQYBE S) =
      YangBaxter.map12 (rackLeftQYBE S) ∘ map13 (rackExp e) ∘ YangBaxter.map23 (rackExp e) := by
  funext ⟨x, y, z⟩
  simp only [Function.comp_apply, YangBaxter.map12_apply, map13_apply,
    YangBaxter.map23_apply, rackLeftQYBE_apply, rackExp_apply]
  rw [Shelf.self_distrib]

/-- `(rackLeftQYBE S, rackExp e)` forms a two-operator Yang--Baxter system. -/
theorem isTwoYangBaxterSystem_rackLeftQYBE_rackExp {S : Type*} [Rack S] (e : S) :
    IsTwoYangBaxterSystem (rackLeftQYBE S) (rackExp e) :=
  ⟨isQuantumYBESolution_rackLeftQYBE S, isQuantumYBESolution_rackExp e,
    rackExp_comm_rackLeftQYBE e⟩

/-- The right rack solution `Z(x, y) = (x ◇ y, y) = (y ◃⁻¹ x, y)` to the Quantum Yang--Baxter
Equation. -/
def rackRightQYBE (S : Type*) [Rack S] (p : S × S) : S × S :=
  (p.2 ◃⁻¹ p.1, p.2)

theorem rackRightQYBE_def (S : Type*) [Rack S] :
    rackRightQYBE S = fun p ↦ (p.2 ◃⁻¹ p.1, p.2) := by
  rfl

@[simp]
theorem rackRightQYBE_apply (S : Type*) [Rack S] (x y : S) :
    rackRightQYBE S (x, y) = (y ◃⁻¹ x, y) := by
  rfl

/-- `rackRightQYBE S` solves the Quantum Yang--Baxter Equation. -/
theorem isQuantumYBESolution_rackRightQYBE (S : Type*) [Rack S] :
    IsQuantumYBESolution (rackRightQYBE S) := by
  funext ⟨x, y, z⟩
  simp only [Function.comp_apply, YangBaxter.map12_apply, map13_apply,
    YangBaxter.map23_apply, rackRightQYBE_apply]
  rw [← Rack.self_distrib_inv]

/-- `(rackLeftQYBE S, rackExp e, rackRightQYBE S)` forms a Yang--Baxter system. -/
theorem isYangBaxterSystem_rackLeftQYBE_rackExp_rackRightQYBE {S : Type*} [Rack S] (e : S) :
    IsYangBaxterSystem (rackLeftQYBE S) (rackExp e) (rackRightQYBE S) := by
  refine ⟨isQuantumYBESolution_rackLeftQYBE S, isQuantumYBESolution_rackExp e,
    isQuantumYBESolution_rackRightQYBE S, rackExp_comm_rackLeftQYBE e, ?_, ?_, ?_⟩
  · funext ⟨x, y, z⟩
    simp only [Function.comp_apply, YangBaxter.map12_apply, map13_apply,
      YangBaxter.map23_apply, rackRightQYBE_apply, rackExp_apply]
    rw [← Rack.self_distrib_inv]
  · funext ⟨x, y, z⟩
    simp only [Function.comp_apply, YangBaxter.map12_apply, map13_apply,
      YangBaxter.map23_apply, rackLeftQYBE_apply, rackRightQYBE_apply]
    exact Prod.ext rfl
      (Prod.ext (ShelfHom.map_invAct (Rack.innerAut x).toShelfHom z y).symm rfl)
  · funext ⟨x, y, z⟩
    simp only [Function.comp_apply, YangBaxter.map12_apply, map13_apply,
      YangBaxter.map23_apply, rackLeftQYBE_apply, rackRightQYBE_apply]
    exact Prod.ext rfl
      (Prod.ext ((Rack.innerAut z).symm.toShelfHom.map_act).symm rfl)

end Papers.arxiv_2605_18061
