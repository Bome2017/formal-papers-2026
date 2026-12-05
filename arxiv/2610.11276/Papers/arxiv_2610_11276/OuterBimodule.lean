module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shigeo Koshitani and Taro Sakurai,
"Reciprocity for projective and injective direct summands", arXiv:2610.11276 (v1),
https://arxiv.org/abs/2610.11276.
Original paper copyright (c) 2026 Shigeo Koshitani and Taro Sakurai, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2610_11276/README.md.
-/

public import Papers.arxiv_2610_11276.MainResults

/-!
# External Tensor Bimodules and Example 4.1

This module formalizes external tensor-product $(A, B)$-bimodules $L \otimes_F R$, the Section 1
perfect/skew example $A \otimes_F B$, closure of skew bimodules under finite direct sums, and
Example 4.1 ($M = P(U)^\vee \otimes_F P(V)$) of `arXiv:2610.11276v1` (*Reciprocity for projective
and injective direct summands*, by Shigeo Koshitani and Taro Sakurai).

## Main declarations

- `Papers.arxiv_2610_11276.OuterBimodule`: external tensor product $L \otimes_F R$ equipped with
  left $A$-action on $L$ and commuting right $B$-action on $R$.
- `Papers.arxiv_2610_11276.leftTensorOuterBimoduleEquiv`,
  `Papers.arxiv_2610_11276.rightTensorOuterBimoduleEquiv`,
  `Papers.arxiv_2610_11276.rightHomOuterBimoduleCurry`: associativity and currying equivalences.
- `Papers.arxiv_2610_11276.isPerfectBimodule_outerBimodule_self`,
  `Papers.arxiv_2610_11276.isSkewBimodule_outerBimodule_self`: $A \otimes_F B$ is perfect and
  skew (`st-cat.tex`, line 172).
- `Papers.arxiv_2610_11276.isSkewBimodule_prod`: direct sum of skew bimodules is skew.
- `Papers.arxiv_2610_11276.example41Bimodule`,
  `Papers.arxiv_2610_11276.isSkewBimodule_example41Bimodule`,
  `Papers.arxiv_2610_11276.example41RightTensorEquiv`,
  `Papers.arxiv_2610_11276.reciprocity_example41Bimodule`: **Example 4.1** (`st-cat.tex`,
  lines 551–585).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_11276

open MulOpposite TauCeti

universe u

/-! ### External tensor-product `(A, B)`-bimodules $L \otimes_F R$ -/

/-- External tensor product $L \otimes_F R$ over `F`, equipped with a left `A`-action on `L` and a
commuting right `B`-action on `R`. -/
def OuterBimodule (F L R : Type u) [CommRing F] [AddCommGroup L] [Module F L]
    [AddCommGroup R] [Module F R] : Type u :=
  TensorProduct F L R

namespace OuterBimodule

section Base

variable {F L R : Type u} [CommRing F] [AddCommGroup L] [Module F L] [AddCommGroup R] [Module F R]

instance instAddCommGroup : AddCommGroup (OuterBimodule F L R) :=
  inferInstanceAs (AddCommGroup (TensorProduct F L R))

instance instModuleBase : Module F (OuterBimodule F L R) :=
  inferInstanceAs (Module F (TensorProduct F L R))

instance instSubsingletonLeft [Subsingleton L] : Subsingleton (OuterBimodule F L R) :=
  inferInstanceAs (Subsingleton (TensorProduct F L R))

instance instSubsingletonRight [Subsingleton R] : Subsingleton (OuterBimodule F L R) :=
  inferInstanceAs (Subsingleton (TensorProduct F L R))

variable (F L R) in
/-- Underlying `F`-linear identification with `TensorProduct F L R`. -/
def equivTensor : OuterBimodule F L R ≃ₗ[F] TensorProduct F L R := LinearEquiv.refl F _

variable (F) in
/-- Pure tensor $l \otimes_F r$ in `OuterBimodule F L R`. -/
def tmul (l : L) (r : R) : OuterBimodule F L R := TensorProduct.tmul F l r

@[simp] theorem zero_tmul (r : R) : tmul F (0 : L) r = 0 := by simp [tmul]; rfl
@[simp] theorem tmul_zero (l : L) : tmul F l (0 : R) = 0 := by simp [tmul]; rfl
theorem add_tmul (l₁ l₂ : L) (r : R) : tmul F (l₁ + l₂) r = tmul F l₁ r + tmul F l₂ r :=
  TensorProduct.add_tmul l₁ l₂ r
theorem tmul_add (l : L) (r₁ r₂ : R) : tmul F l (r₁ + r₂) = tmul F l r₁ + tmul F l r₂ :=
  TensorProduct.tmul_add l r₁ r₂
@[simp] theorem smul_tmul_base (c : F) (l : L) (r : R) : tmul F (c • l) r = c • tmul F l r :=
  TensorProduct.smul_tmul' c l r
@[simp] theorem tmul_smul_base (c : F) (l : L) (r : R) : tmul F l (c • r) = c • tmul F l r :=
  TensorProduct.tmul_smul c l r

/-- Induction principle on `OuterBimodule F L R` preserving `OuterBimodule` typing. -/
@[elab_as_elim]
theorem induction_on {motive : OuterBimodule F L R → Prop} (z : OuterBimodule F L R)
    (tmul : ∀ l r, motive (tmul F l r))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.inductionOn z tmul add

/-- Universal property of `OuterBimodule F L R` for `F`-bilinear maps. -/
def lift {P : Type u} [AddCommGroup P] [Module F P] (f : L →ₗ[F] R →ₗ[F] P) :
    OuterBimodule F L R →ₗ[F] P :=
  TensorProduct.lift f

@[simp] theorem lift_tmul {P : Type u} [AddCommGroup P] [Module F P]
    (f : L →ₗ[F] R →ₗ[F] P) (l : L) (r : R) :
    lift f (tmul F l r) = f l r :=
  TensorProduct.lift.tmul l r

/-- Extensionality of `F`-linear maps out of `OuterBimodule F L R`. -/
theorem hom_ext {P : Type u} [AddCommGroup P] [Module F P]
    {f g : OuterBimodule F L R →ₗ[F] P}
    (h : ∀ l r, f (tmul F l r) = g (tmul F l r)) : f = g :=
  TensorProduct.ext' h

end Base

section Bimodule

variable {F A B L R : Type u} [CommRing F] [Semiring A] [Algebra F A] [Semiring B] [Algebra F B]
  [AddCommGroup L] [Module F L] [AddCommGroup R] [Module F R]

instance (priority := low) instModuleLeft [Module A L] [IsScalarTower F A L] :
    Module A (OuterBimodule F L R) :=
  inferInstanceAs (Module A (TensorProduct F L R))

instance instIsScalarTowerLeft [Module A L] [IsScalarTower F A L] :
    IsScalarTower F A (OuterBimodule F L R) :=
  inferInstanceAs (IsScalarTower F A (TensorProduct F L R))

@[simp] theorem smul_left_tmul [Module A L] [IsScalarTower F A L] (a : A) (l : L) (r : R) :
    a • tmul F l r = tmul F (a • l) r := TensorProduct.smul_tmul' a l r

/-- Right `B`-action endomorphism on `OuterBimodule F L R` acting on the second factor. -/
def rightActEnd [Module Bᵐᵒᵖ R] [IsScalarTower F Bᵐᵒᵖ R] (b : Bᵐᵒᵖ) :
    OuterBimodule F L R →ₗ[F] OuterBimodule F L R :=
  have : SMulCommClass Bᵐᵒᵖ F R := SMulCommClass.symm F Bᵐᵒᵖ R
  TensorProduct.map (LinearMap.id : L →ₗ[F] L)
    { toFun := (b • ·), map_add' := smul_add b, map_smul' := fun c r ↦ smul_comm b c r }

@[simp] theorem rightActEnd_tmul [Module Bᵐᵒᵖ R] [IsScalarTower F Bᵐᵒᵖ R]
    (b : Bᵐᵒᵖ) (l : L) (r : R) : rightActEnd b (tmul F l r) = tmul F l (b • r) :=
  TensorProduct.map_tmul _ _ l r

instance (priority := low) instModuleRight [Module Bᵐᵒᵖ R] [IsScalarTower F Bᵐᵒᵖ R] :
    Module Bᵐᵒᵖ (OuterBimodule F L R) where
  smul b z := rightActEnd b z
  one_smul z := LinearMap.congr_fun
    (hom_ext (f := rightActEnd 1) (g := LinearMap.id) fun l r ↦ by simp) z
  mul_smul b₁ b₂ z := LinearMap.congr_fun
    (hom_ext (f := rightActEnd (b₁ * b₂)) (g := rightActEnd b₁ ∘ₗ rightActEnd b₂)
      fun l r ↦ by simp [mul_smul]) z
  smul_zero b := map_zero (rightActEnd b)
  smul_add b z₁ z₂ := map_add (rightActEnd b) z₁ z₂
  add_smul b₁ b₂ z := LinearMap.congr_fun
    (hom_ext (f := rightActEnd (b₁ + b₂)) (g := rightActEnd b₁ + rightActEnd b₂)
      fun l r ↦ by simp [add_smul, tmul_add]) z
  zero_smul z := LinearMap.congr_fun
    (hom_ext (f := rightActEnd 0) (g := 0) fun l r ↦ by simp) z

@[simp] theorem smul_right_tmul [Module Bᵐᵒᵖ R] [IsScalarTower F Bᵐᵒᵖ R]
    (b : Bᵐᵒᵖ) (l : L) (r : R) : b • tmul F l r = tmul F l (b • r) :=
  rightActEnd_tmul (F := F) b l r

instance instIsScalarTowerRight [Module Bᵐᵒᵖ R] [IsScalarTower F Bᵐᵒᵖ R] :
    IsScalarTower F Bᵐᵒᵖ (OuterBimodule F L R) :=
  IsScalarTower.of_algebraMap_smul fun c z ↦
    induction_on z
      (fun l r ↦ by rw [smul_right_tmul, IsScalarTower.algebraMap_smul, tmul_smul_base])
      (fun x y hx hy ↦ by rw [smul_add, smul_add, hx, hy])

instance instSMulCommClassBimodule [Module A L] [IsScalarTower F A L]
    [Module Bᵐᵒᵖ R] [IsScalarTower F Bᵐᵒᵖ R] :
    SMulCommClass A Bᵐᵒᵖ (OuterBimodule F L R) where
  smul_comm a b z :=
    induction_on z (fun l r ↦ by simp)
      (fun x y hx hy ↦ by rw [smul_add, smul_add, smul_add, smul_add, hx, hy])

end Bimodule

section FieldFiniteness

instance instFiniteDimensional (F L R : Type u) [Field F] [AddCommGroup L] [Module F L]
    [FiniteDimensional F L] [AddCommGroup R] [Module F R] [FiniteDimensional F R] :
    FiniteDimensional F (OuterBimodule F L R) :=
  inferInstanceAs (FiniteDimensional F (TensorProduct F L R))

instance instFiniteRight (F B L R : Type u) [Field F] [Ring B] [Algebra F B]
    [FiniteDimensional F B] [AddCommGroup L] [Module F L] [FiniteDimensional F L]
    [AddCommGroup R] [Module F R] [Module Bᵐᵒᵖ R] [IsScalarTower F Bᵐᵒᵖ R] [Module.Finite Bᵐᵒᵖ R] :
    Module.Finite Bᵐᵒᵖ (OuterBimodule F L R) := by
  have : FiniteDimensional F Bᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := B))
  have : FiniteDimensional F R := Module.Finite.trans Bᵐᵒᵖ R
  exact Module.Finite.of_restrictScalars_finite F Bᵐᵒᵖ (OuterBimodule F L R)

instance instIsArtinianRight (F B L R : Type u) [Field F] [Ring B] [Algebra F B]
    [FiniteDimensional F B] [AddCommGroup L] [Module F L] [FiniteDimensional F L]
    [AddCommGroup R] [Module F R] [Module Bᵐᵒᵖ R] [IsScalarTower F Bᵐᵒᵖ R] [Module.Finite Bᵐᵒᵖ R] :
    IsArtinian Bᵐᵒᵖ (OuterBimodule F L R) := isArtinian_right_of_finite F B _

instance instIsNoetherianRight (F B L R : Type u) [Field F] [Ring B] [Algebra F B]
    [FiniteDimensional F B] [AddCommGroup L] [Module F L] [FiniteDimensional F L]
    [AddCommGroup R] [Module F R] [Module Bᵐᵒᵖ R] [IsScalarTower F Bᵐᵒᵖ R] [Module.Finite Bᵐᵒᵖ R] :
    IsNoetherian Bᵐᵒᵖ (OuterBimodule F L R) := isNoetherian_right_of_finite F B _

end FieldFiniteness

end OuterBimodule

section OuterBimoduleEquivs

/-- Associativity $(L \otimes_F R) \otimes_B N \simeq_A L \otimes_F (R \otimes_B N)$ as left
`A`-modules. -/
noncomputable def leftTensorOuterBimoduleEquiv (F A B L R N : Type u) [CommRing F]
    [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    [AddCommGroup L] [Module F L] [Module A L] [IsScalarTower F A L]
    [AddCommGroup R] [Module F R] [Module Bᵐᵒᵖ R] [IsScalarTower F Bᵐᵒᵖ R]
    [AddCommGroup N] [Module F N] [Module B N] :
    LeftTensor F B (OuterBimodule F L R) N ≃ₗ[A]
      OuterBimodule F L (BalancedTensorProduct F B R N) := by
  have : SMulCommClass A F (OuterBimodule F L R) := SMulCommClass.symm F A _
  let fwdMap : OuterBimodule F L R →ₗ[F] N →ₗ[F]
      OuterBimodule F L (BalancedTensorProduct F B R N) :=
    OuterBimodule.lift
      { toFun := fun l ↦
          { toFun := fun r ↦
              { toFun := fun n ↦ OuterBimodule.tmul F l (BalancedTensorProduct.tmul F B r n)
                map_add' := fun n₁ n₂ ↦ by
                  rw [BalancedTensorProduct.tmul_add, OuterBimodule.tmul_add]
                map_smul' := fun c n ↦ by simp }
            map_add' := fun r₁ r₂ ↦ LinearMap.ext fun n ↦ by
              simp [BalancedTensorProduct.add_tmul, OuterBimodule.tmul_add]
            map_smul' := fun c r ↦ LinearMap.ext fun n ↦ by simp }
        map_add' := fun l₁ l₂ ↦ LinearMap.ext fun r ↦ LinearMap.ext fun n ↦ by
          simp [OuterBimodule.add_tmul]
        map_smul' := fun c l ↦ LinearMap.ext fun r ↦ LinearMap.ext fun n ↦ by simp }
  have hfwd : ∀ (b : B) (z : OuterBimodule F L R) (n : N),
      fwdMap (op b • z) n = fwdMap z (b • n) := fun b z n ↦
    OuterBimodule.induction_on z
      (fun l r ↦ by simp [fwdMap, BalancedTensorProduct.balance])
      (fun z₁ z₂ ih₁ ih₂ ↦ by simp [smul_add, map_add, ih₁, ih₂])
  let fwd : LeftTensor F B (OuterBimodule F L R) N →ₗ[A]
      OuterBimodule F L (BalancedTensorProduct F B R N) :=
    { toFun := BalancedTensorProduct.lift fwdMap hfwd
      map_add' := map_add _
      map_smul' := fun a w ↦
        BalancedTensorProduct.lift_smul_left A fwdMap hfwd
          (fun a' z n ↦ OuterBimodule.induction_on z (fun l r ↦ by simp [fwdMap])
            (fun z₁ z₂ ih₁ ih₂ ↦ by simp [smul_add, map_add, ih₁, ih₂])) a w }
  let bwdInner (l : L) : BalancedTensorProduct F B R N →ₗ[F]
      LeftTensor F B (OuterBimodule F L R) N :=
    BalancedTensorProduct.lift
      { toFun := fun r ↦
          { toFun := fun n ↦ LeftTensor.tmul F B (OuterBimodule.tmul F l r) n
            map_add' := fun n₁ n₂ ↦ BalancedTensorProduct.tmul_add F B _ n₁ n₂
            map_smul' := fun c n ↦ BalancedTensorProduct.tmul_smul F B c _ n }
        map_add' := fun r₁ r₂ ↦ LinearMap.ext fun n ↦ by
          change BalancedTensorProduct.tmul F B (OuterBimodule.tmul F l (r₁ + r₂)) n =
            BalancedTensorProduct.tmul F B (OuterBimodule.tmul F l r₁) n +
              BalancedTensorProduct.tmul F B (OuterBimodule.tmul F l r₂) n
          rw [OuterBimodule.tmul_add, BalancedTensorProduct.add_tmul]
        map_smul' := fun c r ↦ LinearMap.ext fun n ↦ by
          change BalancedTensorProduct.tmul F B (OuterBimodule.tmul F l (c • r)) n =
            c • BalancedTensorProduct.tmul F B (OuterBimodule.tmul F l r) n
          rw [OuterBimodule.tmul_smul_base, BalancedTensorProduct.smul_tmul] }
      (fun b r n ↦ LeftTensor.balance b (OuterBimodule.tmul F l r) n)
  have hbwdInner : ∀ l r n, bwdInner l (BalancedTensorProduct.tmul F B r n) =
      LeftTensor.tmul F B (OuterBimodule.tmul F l r) n :=
    fun l r n ↦ BalancedTensorProduct.lift_tmul _ _ r n
  let bwdF : OuterBimodule F L (BalancedTensorProduct F B R N) →ₗ[F]
      LeftTensor F B (OuterBimodule F L R) N :=
    OuterBimodule.lift
      { toFun := bwdInner
        map_add' := fun l₁ l₂ ↦ BalancedTensorProduct.hom_ext fun r n ↦ by
          simp only [LinearMap.add_apply, hbwdInner]
          change BalancedTensorProduct.tmul F B (OuterBimodule.tmul F (l₁ + l₂) r) n = _
          rw [OuterBimodule.add_tmul, BalancedTensorProduct.add_tmul]; rfl
        map_smul' := fun c l ↦ BalancedTensorProduct.hom_ext fun r n ↦ by
          simp only [RingHom.id_apply, LinearMap.smul_apply, hbwdInner]
          change BalancedTensorProduct.tmul F B (OuterBimodule.tmul F (c • l) r) n = _
          rw [OuterBimodule.smul_tmul_base, BalancedTensorProduct.smul_tmul]; rfl }
  have hleft : Function.LeftInverse bwdF fwd := fun w ↦ by
    induction w using BalancedTensorProduct.induction_on with
    | ht z n =>
      exact OuterBimodule.induction_on z
        (fun l r ↦ by
          change bwdF (BalancedTensorProduct.lift fwdMap hfwd
            (BalancedTensorProduct.tmul F B (OuterBimodule.tmul F l r) n)) = _
          rw [BalancedTensorProduct.lift_tmul]
          simp [fwdMap, bwdF, hbwdInner]; rfl)
        (fun z₁ z₂ ih₁ ih₂ ↦ by
          let t₁ : LeftTensor F B (OuterBimodule F L R) N := BalancedTensorProduct.tmul F B z₁ n
          let t₂ : LeftTensor F B (OuterBimodule F L R) N := BalancedTensorProduct.tmul F B z₂ n
          have hadd : (BalancedTensorProduct.tmul F B (z₁ + z₂) n :
              LeftTensor F B (OuterBimodule F L R) N) = t₁ + t₂ :=
            BalancedTensorProduct.add_tmul F B z₁ z₂ n
          change bwdF (fwd (BalancedTensorProduct.tmul F B (z₁ + z₂) n :
              LeftTensor F B (OuterBimodule F L R) N)) =
            (BalancedTensorProduct.tmul F B (z₁ + z₂) n : LeftTensor F B (OuterBimodule F L R) N)
          rw [hadd, map_add, map_add]
          exact congrArg₂ (· + ·) ih₁ ih₂)
    | ha x y hx hy =>
      let x' : LeftTensor F B (OuterBimodule F L R) N := x
      let y' : LeftTensor F B (OuterBimodule F L R) N := y
      change bwdF (fwd (x' + y')) = x' + y'
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) hx hy
  have hright : Function.RightInverse bwdF fwd := fun u ↦
    OuterBimodule.induction_on u
      (fun l w ↦ by
        induction w using BalancedTensorProduct.induction_on with
        | ht r n =>
          simp only [bwdF, OuterBimodule.lift_tmul, LinearMap.coe_mk, AddHom.coe_mk, hbwdInner]
          change BalancedTensorProduct.lift fwdMap hfwd
            (BalancedTensorProduct.tmul F B (OuterBimodule.tmul F l r) n) = _
          rw [BalancedTensorProduct.lift_tmul]
          simp [fwdMap]
        | ha x y hx hy =>
          rw [OuterBimodule.tmul_add, map_add, map_add, hx, hy])
      (fun u₁ u₂ ih₁ ih₂ ↦ by rw [map_add, map_add, ih₁, ih₂])
  exact LinearEquiv.ofBijective fwd ⟨hleft.injective, hright.surjective⟩

/-- Associativity $X \otimes_A (L \otimes_F R) \simeq_B (X \otimes_A L) \otimes_F R$ as right
`B`-modules. -/
noncomputable def rightTensorOuterBimoduleEquiv (F A B X L R : Type u) [CommRing F]
    [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    [AddCommGroup X] [Module F X] [Module Aᵐᵒᵖ X]
    [AddCommGroup L] [Module F L] [Module A L] [IsScalarTower F A L]
    [AddCommGroup R] [Module F R] [Module Bᵐᵒᵖ R] [IsScalarTower F Bᵐᵒᵖ R] :
    RightTensor F A X (OuterBimodule F L R) ≃ₗ[Bᵐᵒᵖ]
      OuterBimodule F (BalancedTensorProduct F A X L) R := by
  let fwdInner (x : X) : OuterBimodule F L R →ₗ[F]
      OuterBimodule F (BalancedTensorProduct F A X L) R :=
    OuterBimodule.lift
      { toFun := fun l ↦
          { toFun := fun r ↦ OuterBimodule.tmul F (BalancedTensorProduct.tmul F A x l) r
            map_add' := fun r₁ r₂ ↦ OuterBimodule.tmul_add _ r₁ r₂
            map_smul' := fun c r ↦ by simp }
        map_add' := fun l₁ l₂ ↦ LinearMap.ext fun r ↦ by
          simp [BalancedTensorProduct.tmul_add, OuterBimodule.add_tmul]
        map_smul' := fun c l ↦ LinearMap.ext fun r ↦ by simp }
  let fwdB (x : X) : OuterBimodule F L R →ₗ[Bᵐᵒᵖ]
      OuterBimodule F (BalancedTensorProduct F A X L) R :=
    { toFun := fwdInner x
      map_add' := map_add (fwdInner x)
      map_smul' := fun b z ↦
        OuterBimodule.induction_on z (fun l r ↦ by simp [fwdInner])
          (fun z₁ z₂ ih₁ ih₂ ↦ by rw [smul_add, map_add, map_add, smul_add, ih₁, ih₂]) }
  let fwd : RightTensor F A X (OuterBimodule F L R) →ₗ[Bᵐᵒᵖ]
      OuterBimodule F (BalancedTensorProduct F A X L) R :=
    RightTensor.lift
      { toFun := fwdB
        map_add' := fun x₁ x₂ ↦ LinearMap.ext fun z ↦
          OuterBimodule.induction_on z
            (fun l r ↦ by simp [fwdB, fwdInner, BalancedTensorProduct.add_tmul,
              OuterBimodule.add_tmul])
            (fun z₁ z₂ ih₁ ih₂ ↦ by simp only [map_add] at ih₁ ih₂ ⊢; rw [ih₁, ih₂])
        map_smul' := fun c x ↦ LinearMap.ext fun z ↦
          OuterBimodule.induction_on z
            (fun l r ↦ by simp [fwdB, fwdInner])
            (fun z₁ z₂ ih₁ ih₂ ↦ by simp only [map_add] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]) }
      (fun a x z ↦
        OuterBimodule.induction_on z
          (fun l r ↦ by simp [fwdB, fwdInner, BalancedTensorProduct.balance])
          (fun z₁ z₂ ih₁ ih₂ ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_add, map_add] at ih₁ ih₂ ⊢
            rw [ih₁, ih₂]))
  let bwdInner (r : R) : BalancedTensorProduct F A X L →ₗ[F]
      RightTensor F A X (OuterBimodule F L R) :=
    BalancedTensorProduct.lift
      { toFun := fun x ↦
          { toFun := fun l ↦ RightTensor.tmul F A x (OuterBimodule.tmul F l r)
            map_add' := fun l₁ l₂ ↦ by rw [OuterBimodule.add_tmul, RightTensor.tmul_add]
            map_smul' := fun c l ↦ by simp }
        map_add' := fun x₁ x₂ ↦ LinearMap.ext fun l ↦ RightTensor.add_tmul x₁ x₂ _
        map_smul' := fun c x ↦ LinearMap.ext fun l ↦ by simp }
      (fun a x l ↦ RightTensor.balance a x (OuterBimodule.tmul F l r))
  have hbwdInner : ∀ r x l, bwdInner r (BalancedTensorProduct.tmul F A x l) =
      RightTensor.tmul F A x (OuterBimodule.tmul F l r) :=
    fun r x l ↦ BalancedTensorProduct.lift_tmul _ _ x l
  let bwdByR : R →ₗ[F] BalancedTensorProduct F A X L →ₗ[F]
      RightTensor F A X (OuterBimodule F L R) :=
    { toFun := bwdInner
      map_add' := fun r₁ r₂ ↦ BalancedTensorProduct.hom_ext fun x l ↦ by
        simp only [LinearMap.add_apply, hbwdInner]
        rw [OuterBimodule.tmul_add, RightTensor.tmul_add]
      map_smul' := fun c r ↦ BalancedTensorProduct.hom_ext fun x l ↦ by
        simp only [RingHom.id_apply, LinearMap.smul_apply, hbwdInner]
        rw [OuterBimodule.tmul_smul_base, RightTensor.tmul_smul_base] }
  let bwdF : OuterBimodule F (BalancedTensorProduct F A X L) R →ₗ[F]
      RightTensor F A X (OuterBimodule F L R) :=
    OuterBimodule.lift bwdByR.flip
  have hleft : Function.LeftInverse bwdF fwd := fun w ↦ by
    induction w using BalancedTensorProduct.induction_on with
    | ht x z =>
      exact OuterBimodule.induction_on z
        (fun l r ↦ by
          change bwdF (fwd (RightTensor.tmul F A x (OuterBimodule.tmul F l r))) =
            RightTensor.tmul F A x (OuterBimodule.tmul F l r)
          simp [fwd, fwdB, fwdInner, bwdF, bwdByR, hbwdInner])
        (fun z₁ z₂ ih₁ ih₂ ↦ by
          change bwdF (fwd (RightTensor.tmul F A x (z₁ + z₂))) =
            RightTensor.tmul F A x (z₁ + z₂)
          rw [RightTensor.tmul_add, map_add, map_add]
          exact congrArg₂ (· + ·) ih₁ ih₂)
    | ha u v hu hv =>
      let u' : RightTensor F A X (OuterBimodule F L R) := u
      let v' : RightTensor F A X (OuterBimodule F L R) := v
      change bwdF (fwd (u' + v')) = u' + v'
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) hu hv
  have hright : Function.RightInverse bwdF fwd := fun u ↦
    OuterBimodule.induction_on u
      (fun w r ↦ by
        induction w using BalancedTensorProduct.induction_on with
        | ht x l =>
          simp only [bwdF, OuterBimodule.lift_tmul, LinearMap.flip_apply, bwdByR,
            LinearMap.coe_mk, AddHom.coe_mk, hbwdInner]
          simp [fwd, fwdB, fwdInner]
        | ha u v hu hv =>
          rw [OuterBimodule.add_tmul, map_add, map_add, hu, hv])
      (fun u₁ u₂ ih₁ ih₂ ↦ by rw [map_add, map_add, ih₁, ih₂])
  exact LinearEquiv.ofBijective fwd ⟨hleft.injective, hright.surjective⟩

/-- Currying equivalence $\mathrm{Hom}_B(L \otimes_F R, T) \simeq_F \mathrm{Hom}_F(L,
\mathrm{Hom}_B(R, T))$ for an external tensor-product bimodule $L \otimes_F R$. -/
noncomputable def rightHomOuterBimoduleCurry (F B L R T : Type u) [CommRing F]
    [Ring B] [Algebra F B]
    [AddCommGroup L] [Module F L]
    [AddCommGroup R] [Module F R] [Module Bᵐᵒᵖ R] [IsScalarTower F Bᵐᵒᵖ R]
    [AddCommGroup T] [Module F T] [Module Bᵐᵒᵖ T] [IsScalarTower F Bᵐᵒᵖ T] :
    have : SMulCommClass Bᵐᵒᵖ F T := SMulCommClass.symm F Bᵐᵒᵖ T
    RightHom F B (OuterBimodule F L R) T ≃ₗ[F] (L →ₗ[F] (R →ₗ[Bᵐᵒᵖ] T)) := by
  let _ : SMulCommClass Bᵐᵒᵖ F T := SMulCommClass.symm F Bᵐᵒᵖ T
  let uncurryF (Φ : L →ₗ[F] (R →ₗ[Bᵐᵒᵖ] T)) : OuterBimodule F L R →ₗ[F] T :=
    OuterBimodule.lift
      { toFun := fun l ↦ (Φ l).restrictScalars F
        map_add' := fun l₁ l₂ ↦ LinearMap.ext fun r ↦ LinearMap.congr_fun (Φ.map_add l₁ l₂) r
        map_smul' := fun c l ↦ LinearMap.ext fun r ↦ LinearMap.congr_fun (Φ.map_smul c l) r }
  refine LinearEquiv.ofLinearMap
    { toFun := fun g ↦
        { toFun := fun l ↦
            { toFun := fun r ↦ RightHom.equivLinearMap F B _ T g (OuterBimodule.tmul F l r)
              map_add' := fun r₁ r₂ ↦ by rw [OuterBimodule.tmul_add, map_add]
              map_smul' := fun b r ↦ by
                rw [← OuterBimodule.smul_right_tmul, (RightHom.equivLinearMap F B _ T g).map_smul,
                  RingHom.id_apply] }
          map_add' := fun l₁ l₂ ↦ LinearMap.ext fun r ↦ by simp [OuterBimodule.add_tmul]
          map_smul' := fun c l ↦ LinearMap.ext fun r ↦ by simp }
      map_add' := fun g₁ g₂ ↦ LinearMap.ext fun l ↦ LinearMap.ext fun r ↦ by simp
      map_smul' := fun c g ↦ LinearMap.ext fun l ↦ LinearMap.ext fun r ↦ by simp }
      { toFun := fun Φ ↦ (RightHom.equivLinearMap F B _ T).symm
          { toFun := uncurryF Φ
            map_add' := map_add (uncurryF Φ)
            map_smul' := fun b z ↦
              OuterBimodule.induction_on z
                (fun l r ↦ by simp [uncurryF])
                (fun z₁ z₂ ih₁ ih₂ ↦ by rw [smul_add, map_add, map_add, smul_add, ih₁, ih₂]) }
        map_add' := fun Φ₁ Φ₂ ↦ RightHom.ext fun z ↦
          OuterBimodule.induction_on z (fun l r ↦ by simp [uncurryF])
            (fun z₁ z₂ ih₁ ih₂ ↦ by simp only [map_add] at ih₁ ih₂ ⊢; rw [ih₁, ih₂])
        map_smul' := fun c Φ ↦ RightHom.ext fun z ↦
          OuterBimodule.induction_on z (fun l r ↦ by simp [uncurryF])
            (fun z₁ z₂ ih₁ ih₂ ↦ by simp only [map_add] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]) }
      (LinearMap.ext fun Φ ↦ LinearMap.ext fun l ↦ LinearMap.ext fun r ↦ by simp [uncurryF])
      (LinearMap.ext fun g ↦ RightHom.ext fun z ↦
        OuterBimodule.induction_on z (fun l r ↦ by simp [uncurryF])
          (fun z₁ z₂ ih₁ ih₂ ↦ by
            simp only [LinearMap.comp_apply, LinearMap.id_apply] at ih₁ ih₂ ⊢
            rw [map_add, map_add, ih₁, ih₂]))

@[simp] theorem rightHomOuterBimoduleCurry_apply (F B L R T : Type u) [CommRing F]
    [Ring B] [Algebra F B]
    [AddCommGroup L] [Module F L]
    [AddCommGroup R] [Module F R] [Module Bᵐᵒᵖ R] [IsScalarTower F Bᵐᵒᵖ R]
    [AddCommGroup T] [Module F T] [Module Bᵐᵒᵖ T] [IsScalarTower F Bᵐᵒᵖ T]
    (g : RightHom F B (OuterBimodule F L R) T) (l : L) (r : R) :
    have : SMulCommClass Bᵐᵒᵖ F T := SMulCommClass.symm F Bᵐᵒᵖ T
    rightHomOuterBimoduleCurry F B L R T g l r =
      RightHom.equivLinearMap F B (OuterBimodule F L R) T g (OuterBimodule.tmul F l r) :=
  (rfl)

/-- When $\dim_F \mathrm{Hom}_B(R, T) = 1$, currying yields a right `A`-linear isomorphism
$\mathrm{Hom}_B(L \otimes_F R, T) \simeq_A L^*$. -/
noncomputable def rightHomOuterBimoduleEquivStandardDual (F A B L R T : Type u) [Field F]
    [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    [AddCommGroup L] [Module F L] [Module A L] [IsScalarTower F A L]
    [AddCommGroup R] [Module F R] [Module Bᵐᵒᵖ R] [IsScalarTower F Bᵐᵒᵖ R]
    [AddCommGroup T] [Module F T] [Module Bᵐᵒᵖ T] [IsScalarTower F Bᵐᵒᵖ T]
    (hdim : have : SMulCommClass Bᵐᵒᵖ F T := SMulCommClass.symm F Bᵐᵒᵖ T
      Module.finrank F (R →ₗ[Bᵐᵒᵖ] T) = 1) :
    RightHom F B (OuterBimodule F L R) T ≃ₗ[Aᵐᵒᵖ] StandardDual F L := by
  let _ : SMulCommClass Bᵐᵒᵖ F T := SMulCommClass.symm F Bᵐᵒᵖ T
  have hfin : FiniteDimensional F (R →ₗ[Bᵐᵒᵖ] T) :=
    FiniteDimensional.of_finrank_pos (by omega)
  let e1 : (R →ₗ[Bᵐᵒᵖ] T) ≃ₗ[F] F :=
    (Module.finBasis F (R →ₗ[Bᵐᵒᵖ] T)).equivFun.trans
      ((LinearEquiv.funCongrLeft F F (finCongr hdim).symm).trans
        (LinearEquiv.funUnique (Fin 1) F F))
  let eF : RightHom F B (OuterBimodule F L R) T ≃ₗ[F] StandardDual F L :=
    (rightHomOuterBimoduleCurry F B L R T).trans
      (((LinearEquiv.refl F L).arrowCongr e1).trans (StandardDual.equivDual F L).symm)
  exact LinearEquiv.ofBijective
    { toFun := eF
      map_add' := eF.map_add
      map_smul' := fun a g ↦ StandardDual.ext fun l ↦ by
        simp only [eF, LinearEquiv.trans_apply, StandardDual.smul_op_apply,
          LinearEquiv.apply_symm_apply, LinearEquiv.arrowCongr_apply, LinearEquiv.refl_symm,
          LinearEquiv.refl_apply]
        congr 1 }
    eF.bijective

/-- Coordinate decomposition $L \otimes_F V \simeq_A L^n$ induced by $V \simeq_F F^n$. -/
def outerBimoduleEquivPiLeftOfEquiv (F A L V : Type u) [CommRing F] [Ring A] [Algebra F A]
    [AddCommGroup L] [Module F L] [Module A L] [IsScalarTower F A L]
    [AddCommGroup V] [Module F V] {n : ℕ} (bV : V ≃ₗ[F] (Fin n → F)) :
    OuterBimodule F L V ≃ₗ[A] (Fin n → L) := by
  let fwdF : OuterBimodule F L V →ₗ[F] (Fin n → L) :=
    OuterBimodule.lift
      { toFun := fun l ↦
          { toFun := fun v i ↦ bV v i • l
            map_add' := fun v₁ v₂ ↦ funext fun i ↦ by simp [add_smul]
            map_smul' := fun c v ↦ funext fun i ↦ by simp [mul_smul] }
        map_add' := fun l₁ l₂ ↦ LinearMap.ext fun v ↦ funext fun i ↦ smul_add _ l₁ l₂
        map_smul' := fun c l ↦ LinearMap.ext fun v ↦ funext fun i ↦ smul_comm (bV v i) c l }
  let fwd : OuterBimodule F L V →ₗ[A] (Fin n → L) :=
    { toFun := fwdF
      map_add' := fwdF.map_add
      map_smul' := fun a z ↦
        OuterBimodule.induction_on z
          (fun l v ↦ funext fun i ↦ smul_comm (bV v i) a l)
          (fun z₁ z₂ ih₁ ih₂ ↦ by rw [smul_add, map_add, map_add, smul_add, ih₁, ih₂]) }
  let bwd : (Fin n → L) →ₗ[A] OuterBimodule F L V :=
    { toFun := fun f ↦ ∑ i, OuterBimodule.tmul F (f i) (bV.symm (Pi.single i 1))
      map_add' := fun f₁ f₂ ↦ by simp [OuterBimodule.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun a f ↦ by simp [Finset.smul_sum] }
  refine LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext fun f ↦ funext fun j ↦ ?_) ?_
  · change fwdF (∑ i, OuterBimodule.tmul F (f i) (bV.symm (Pi.single i 1))) j = f j
    rw [map_sum, Finset.sum_apply]
    simp [fwdF, Pi.single_apply]
  · refine LinearMap.ext fun z ↦ OuterBimodule.induction_on z (fun l v ↦ ?_)
      (fun z₁ z₂ ih₁ ih₂ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at ih₁ ih₂ ⊢
        rw [map_add, map_add, ih₁, ih₂])
    change ∑ i, OuterBimodule.tmul F (bV v i • l) (bV.symm (Pi.single i 1)) =
      OuterBimodule.tmul F l v
    have h1 : ∀ i, OuterBimodule.tmul F (bV v i • l) (bV.symm (Pi.single i 1)) =
        OuterBimodule.tmul F l (bV.symm (bV v i • Pi.single i 1)) := fun i ↦ by simp
    simp only [h1]
    let g : V →ₗ[F] OuterBimodule F L V :=
      { toFun := OuterBimodule.tmul F l
        map_add' := OuterBimodule.tmul_add l
        map_smul' := fun c w ↦ OuterBimodule.tmul_smul_base c l w }
    have hsum : ∑ i, OuterBimodule.tmul F l (bV.symm (bV v i • Pi.single i 1)) =
        OuterBimodule.tmul F l (bV.symm (∑ i, bV v i • Pi.single i 1)) :=
      (map_sum (g ∘ₗ bV.symm.toLinearMap) (fun i ↦ bV v i • Pi.single i (1 : F)) Finset.univ).symm
    rw [hsum, show (∑ i, bV v i • Pi.single i (1 : F)) = bV v by
      ext j; simp [Finset.sum_apply, Pi.single_apply], bV.symm_apply_apply]

/-- Vector-space basis decomposition $L \otimes_F V \simeq_A L^{\dim_F V}$ as left `A`-modules. -/
noncomputable def outerBimoduleEquivPiLeft (F A L V : Type u) [Field F] [Ring A] [Algebra F A]
    [AddCommGroup L] [Module F L] [Module A L] [IsScalarTower F A L]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    OuterBimodule F L V ≃ₗ[A] (Fin (Module.finrank F V) → L) :=
  outerBimoduleEquivPiLeftOfEquiv F A L V (Module.finBasis F V).equivFun

/-- Coordinate decomposition $V \otimes_F R \simeq_B R^n$ induced by $V \simeq_F F^n$. -/
def outerBimoduleEquivPiRightOfEquiv (F B V R : Type u) [CommRing F] [Ring B] [Algebra F B]
    [AddCommGroup V] [Module F V]
    [AddCommGroup R] [Module F R] [Module Bᵐᵒᵖ R] [IsScalarTower F Bᵐᵒᵖ R]
    {n : ℕ} (bV : V ≃ₗ[F] (Fin n → F)) :
    OuterBimodule F V R ≃ₗ[Bᵐᵒᵖ] (Fin n → R) := by
  let fwdF : OuterBimodule F V R →ₗ[F] (Fin n → R) :=
    OuterBimodule.lift
      { toFun := fun v ↦
          { toFun := fun r i ↦ bV v i • r
            map_add' := fun r₁ r₂ ↦ funext fun i ↦ smul_add _ r₁ r₂
            map_smul' := fun c r ↦ funext fun i ↦ smul_comm (bV v i) c r }
        map_add' := fun v₁ v₂ ↦ LinearMap.ext fun r ↦ funext fun i ↦ by simp [add_smul]
        map_smul' := fun c v ↦ LinearMap.ext fun r ↦ funext fun i ↦ by simp [mul_smul] }
  let fwd : OuterBimodule F V R →ₗ[Bᵐᵒᵖ] (Fin n → R) :=
    { toFun := fwdF
      map_add' := fwdF.map_add
      map_smul' := fun b z ↦
        OuterBimodule.induction_on z
          (fun v r ↦ funext fun i ↦ by simp [fwdF, smul_comm (bV v i) b r])
          (fun z₁ z₂ ih₁ ih₂ ↦ by rw [smul_add, map_add, map_add, smul_add, ih₁, ih₂]) }
  let bwd : (Fin n → R) →ₗ[Bᵐᵒᵖ] OuterBimodule F V R :=
    { toFun := fun f ↦ ∑ i, OuterBimodule.tmul F (bV.symm (Pi.single i 1)) (f i)
      map_add' := fun f₁ f₂ ↦ by simp [OuterBimodule.tmul_add, Finset.sum_add_distrib]
      map_smul' := fun b f ↦ by simp [Finset.smul_sum] }
  refine LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext fun f ↦ funext fun j ↦ ?_) ?_
  · change fwdF (∑ i, OuterBimodule.tmul F (bV.symm (Pi.single i 1)) (f i)) j = f j
    rw [map_sum, Finset.sum_apply]
    simp [fwdF, Pi.single_apply]
  · refine LinearMap.ext fun z ↦ OuterBimodule.induction_on z (fun v r ↦ ?_)
      (fun z₁ z₂ ih₁ ih₂ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at ih₁ ih₂ ⊢
        rw [map_add, map_add, ih₁, ih₂])
    change ∑ i, OuterBimodule.tmul F (bV.symm (Pi.single i 1)) (bV v i • r) =
      OuterBimodule.tmul F v r
    have h1 : ∀ i, OuterBimodule.tmul F (bV.symm (Pi.single i 1)) (bV v i • r) =
        OuterBimodule.tmul F (bV.symm (bV v i • Pi.single i 1)) r := fun i ↦ by simp
    simp only [h1]
    let g : V →ₗ[F] OuterBimodule F V R :=
      { toFun := fun w ↦ OuterBimodule.tmul F w r
        map_add' := fun w₁ w₂ ↦ OuterBimodule.add_tmul w₁ w₂ r
        map_smul' := fun c w ↦ OuterBimodule.smul_tmul_base c w r }
    have hsum : ∑ i, OuterBimodule.tmul F (bV.symm (bV v i • Pi.single i 1)) r =
        OuterBimodule.tmul F (bV.symm (∑ i, bV v i • Pi.single i 1)) r :=
      (map_sum (g ∘ₗ bV.symm.toLinearMap) (fun i ↦ bV v i • Pi.single i (1 : F)) Finset.univ).symm
    rw [hsum, show (∑ i, bV v i • Pi.single i (1 : F)) = bV v by
      ext j; simp [Finset.sum_apply, Pi.single_apply], bV.symm_apply_apply]

/-- Vector-space basis decomposition $V \otimes_F R \simeq_B R^{\dim_F V}$ as right `B`-modules. -/
noncomputable def outerBimoduleEquivPiRight (F B V R : Type u) [Field F] [Ring B] [Algebra F B]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup R] [Module F R] [Module Bᵐᵒᵖ R] [IsScalarTower F Bᵐᵒᵖ R] :
    OuterBimodule F V R ≃ₗ[Bᵐᵒᵖ] (Fin (Module.finrank F V) → R) :=
  outerBimoduleEquivPiRightOfEquiv F B V R (Module.finBasis F V).equivFun

/-- Projectivity of finite products `Fin n → L` of a projective `A`-module `L`. -/
theorem projective_fin_pi {A L : Type u} [Ring A] [AddCommGroup L] [Module A L]
    [Module.Projective A L] (n : ℕ) : Module.Projective A (Fin n → L) := by
  induction n with
  | zero =>
    exact Module.Projective.of_split (0 : (Fin 0 → L) →ₗ[A] (Fin 0 → A)) 0
      (LinearMap.ext fun f ↦ Subsingleton.elim _ f)
  | succ n ih =>
    let eSucc : (Fin (n + 1) → L) ≃ₗ[A] (L × (Fin n → L)) :=
      { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun f ↦ funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
        right_inv := fun ⟨r, g⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact Module.Projective.of_equiv eSucc.symm

/-- Projectivity of `OuterBimodule F L V` on the left when `L` is projective over `A` and `V` is
finite-dimensional over `F`. -/
theorem projective_left_outerBimodule (F A L V : Type u) [Field F] [Ring A] [Algebra F A]
    [AddCommGroup L] [Module F L] [Module A L] [IsScalarTower F A L] [Module.Projective A L]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    Module.Projective A (OuterBimodule F L V) := by
  have _ : Module.Projective A (Fin (Module.finrank F V) → L) := projective_fin_pi _
  exact Module.Projective.of_equiv (outerBimoduleEquivPiLeft F A L V).symm

/-- Projectivity of `OuterBimodule F V R` on the right when `R` is projective over `Bᵐᵒᵖ` and `V` is
finite-dimensional over `F`. -/
theorem projective_right_outerBimodule (F B V R : Type u) [Field F] [Ring B] [Algebra F B]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup R] [Module F R] [Module Bᵐᵒᵖ R] [IsScalarTower F Bᵐᵒᵖ R]
    [Module.Projective Bᵐᵒᵖ R] :
    Module.Projective Bᵐᵒᵖ (OuterBimodule F V R) := by
  have _ : Module.Projective Bᵐᵒᵖ (Fin (Module.finrank F V) → R) := projective_fin_pi _
  exact Module.Projective.of_equiv (outerBimoduleEquivPiRight F B V R).symm

/-- Krull–Schmidt multiplicity in a finite product `(Fin n → R)`. -/
theorem indecomposableMultiplicity_pi {B R K : Type u} [Ring B] [AddCommGroup R] [Module B R]
    [IsArtinian B R] [IsNoetherian B R] [AddCommGroup K] [Module B K] (n : ℕ) :
    indecomposableMultiplicity B (Fin n → R) K = n * indecomposableMultiplicity B R K := by
  induction n with
  | zero => simp
  | succ n ih =>
    let eSucc : (Fin (n + 1) → R) ≃ₗ[B] (R × (Fin n → R)) :=
      { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun f ↦ funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
        right_inv := fun ⟨r, g⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [indecomposableMultiplicity_eq_of_linearEquiv (N := K) eSucc,
      indecomposableMultiplicity_prod, ih, Nat.succ_mul, add_comm]

/-- Krull–Schmidt multiplicity of `K` in `OuterBimodule F V R` equals
$\dim_F V \cdot [K \mid R]$. -/
theorem indecomposableMultiplicity_outerBimodule_right (F B V R K : Type u) [Field F]
    [Ring B] [Algebra F B] [FiniteDimensional F B]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup R] [Module F R] [Module Bᵐᵒᵖ R] [IsScalarTower F Bᵐᵒᵖ R] [Module.Finite Bᵐᵒᵖ R]
    [IsArtinian Bᵐᵒᵖ R] [AddCommGroup K] [Module Bᵐᵒᵖ K] :
    indecomposableMultiplicity Bᵐᵒᵖ (OuterBimodule F V R) K =
      Module.finrank F V * indecomposableMultiplicity Bᵐᵒᵖ R K := by
  let _ : IsNoetherian Bᵐᵒᵖ R := isNoetherian_right_of_finite F B R
  rw [indecomposableMultiplicity_eq_of_linearEquiv (N := K) (outerBimoduleEquivPiRight F B V R),
    indecomposableMultiplicity_pi]

/-- Every ring `B` is projective as a right `B`-module (`Module Bᵐᵒᵖ B`). -/
theorem projective_right_self (B : Type u) [Ring B] : Module.Projective Bᵐᵒᵖ B :=
  Module.Projective.of_equiv
    ({ toFun := MulOpposite.unop, invFun := MulOpposite.op, left_inv := MulOpposite.op_unop
       right_inv := MulOpposite.unop_op, map_add' := fun _ _ ↦ rfl
       map_smul' := fun b x ↦ by simp [MulOpposite.smul_eq_mul_unop] } : Bᵐᵒᵖ ≃ₗ[Bᵐᵒᵖ] B)

/-- Finite-dimensionality of `BalancedTensorProduct F B R N` over `F` when `R` and `N` are
finite-dimensional over `F`. -/
scoped instance instFiniteDimensionalBalanced (F B R N : Type u) [Field F] [Ring B]
    [AddCommGroup R] [Module F R] [Module Bᵐᵒᵖ R] [FiniteDimensional F R]
    [AddCommGroup N] [Module F N] [Module B N] [FiniteDimensional F N] :
    FiniteDimensional F (BalancedTensorProduct F B R N) :=
  Module.Finite.of_surjective (BalancedTensorProduct.mkQ F B (M := R) (N := N))
    (BalancedTensorProduct.mkQ_surjective F B)

/-- **Section 1 Example**: for finite-dimensional `F`-algebras `A` and `B`, $A \otimes_F B$ is a
perfect `(A, B)`-bimodule. -/
theorem isPerfectBimodule_outerBimodule_self (F A B : Type u) [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A] [Ring B] [Algebra F B] [FiniteDimensional F B] :
    IsPerfectBimodule A B (OuterBimodule F A B) := by
  have _ : Module.Projective Bᵐᵒᵖ B := projective_right_self B
  exact ⟨projective_left_outerBimodule F A A B, projective_right_outerBimodule F B A B⟩

/-- **Section 1 Example**: for finite-dimensional `F`-algebras `A` and `B`, $A \otimes_F B$ is a
skew `(A, B)`-bimodule. -/
theorem isSkewBimodule_outerBimodule_self (F A B : Type u) [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A] [Ring B] [Algebra F B] [FiniteDimensional F B] :
    IsSkewBimodule F A B (OuterBimodule F A B) := by
  have _ : Module.Projective Bᵐᵒᵖ B := projective_right_self B
  have _ := projective_left_outerBimodule F A A (BalancedTensorProduct F B B (StandardDual F B))
  have _ := projective_right_outerBimodule F B (BalancedTensorProduct F A (StandardDual F A) A) B
  exact ⟨Module.Projective.of_equiv
      (leftTensorOuterBimoduleEquiv F A B A B (StandardDual F B)).symm,
    Module.Projective.of_equiv (rightTensorOuterBimoduleEquiv F A B (StandardDual F A) A B).symm⟩

/-- Right `B`-linear isomorphism
$X \otimes_A (M \times N) \simeq_B (X \otimes_A M) \times (X \otimes_A N)$. -/
noncomputable def rightTensorProdEquiv (F A B X M N : Type u) [CommRing F]
    [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    [AddCommGroup X] [Module F X] [Module Aᵐᵒᵖ X] [IsScalarTower F Aᵐᵒᵖ X]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    [AddCommGroup N] [Module F N] [Module A N] [Module Bᵐᵒᵖ N]
    [IsScalarTower F Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N] :
    RightTensor F A X (M × N) ≃ₗ[Bᵐᵒᵖ] (RightTensor F A X M × RightTensor F A X N) := by
  let fR1 := RightTensor.map (F := F) (A := A) (X := X) (X' := X) LinearMap.id
    (LinearMap.fst Bᵐᵒᵖ M N) (fun _ _ ↦ by simp)
  let fR2 := RightTensor.map (F := F) (A := A) (X := X) (X' := X) LinearMap.id
    (LinearMap.snd Bᵐᵒᵖ M N) (fun _ _ ↦ by simp)
  let iR1 := RightTensor.map (F := F) (A := A) (X := X) (X' := X) LinearMap.id
    (LinearMap.inl Bᵐᵒᵖ M N) (fun _ _ ↦ by simp)
  let iR2 := RightTensor.map (F := F) (A := A) (X := X) (X' := X) LinearMap.id
    (LinearMap.inr Bᵐᵒᵖ M N) (fun _ _ ↦ by simp)
  have hg1j1 : fR1 ∘ₗ iR1 = LinearMap.id := RightTensor.hom_ext fun d m ↦ by simp [fR1, iR1]
  have hg1j2 : fR1 ∘ₗ iR2 = 0 := RightTensor.hom_ext fun d n ↦ by simp [fR1, iR2]
  have hg2j1 : fR2 ∘ₗ iR1 = 0 := RightTensor.hom_ext fun d m ↦ by simp [fR2, iR1]
  have hg2j2 : fR2 ∘ₗ iR2 = LinearMap.id := RightTensor.hom_ext fun d n ↦ by simp [fR2, iR2]
  exact LinearEquiv.ofLinearMap
    { toFun := fun z ↦ (fR1 z, fR2 z)
      map_add' := fun _ _ ↦ Prod.ext (map_add _ _ _) (map_add _ _ _)
      map_smul' := fun _ _ ↦ Prod.ext (map_smul _ _ _) (map_smul _ _ _) }
    { toFun := fun p ↦ iR1 p.1 + iR2 p.2
      map_add' := fun _ _ ↦ by simp [add_add_add_comm]
      map_smul' := fun _ _ ↦ by simp [smul_add] }
    (LinearMap.ext fun ⟨u, v⟩ ↦ Prod.ext
      (by
        change fR1 (iR1 u + iR2 v) = u
        rw [map_add, show fR1 (iR1 u) = u from LinearMap.congr_fun hg1j1 u,
          show fR1 (iR2 v) = 0 from LinearMap.congr_fun hg1j2 v, add_zero])
      (by
        change fR2 (iR1 u + iR2 v) = v
        rw [map_add, show fR2 (iR1 u) = 0 from LinearMap.congr_fun hg2j1 u,
          show fR2 (iR2 v) = v from LinearMap.congr_fun hg2j2 v, zero_add]))
    (RightTensor.hom_ext fun d ⟨m, n⟩ ↦ by
      change iR1 (fR1 (RightTensor.tmul F A d (m, n))) +
        iR2 (fR2 (RightTensor.tmul F A d (m, n))) = RightTensor.tmul F A d (m, n)
      simp only [fR1, fR2, iR1, iR2, RightTensor.map_tmul, LinearMap.id_apply,
        LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.inl_apply, LinearMap.inr_apply]
      simpa using (RightTensor.tmul_add d (m, (0 : N)) ((0 : M), n)).symm)

/-- Direct sum `M × N` of two skew `(A, B)`-bimodules is a skew `(A, B)`-bimodule. -/
theorem isSkewBimodule_prod {F A B M N : Type u} [Field F]
    [Ring A] [Algebra F A] [Ring B] [Algebra F B]
    [AddCommGroup M] [Module F M] [Module A M] [Module Bᵐᵒᵖ M]
    [IsScalarTower F A M] [IsScalarTower F Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M]
    [AddCommGroup N] [Module F N] [Module A N] [Module Bᵐᵒᵖ N]
    [IsScalarTower F A N] [IsScalarTower F Bᵐᵒᵖ N] [SMulCommClass A Bᵐᵒᵖ N]
    (hM : IsSkewBimodule F A B M) (hN : IsSkewBimodule F A B N) :
    IsSkewBimodule F A B (M × N) := by
  have _ : Module.Projective A (LeftTensor F B M (StandardDual F B)) := hM.1
  have _ : Module.Projective A (LeftTensor F B N (StandardDual F B)) := hN.1
  have _ : Module.Projective Bᵐᵒᵖ (RightTensor F A (StandardDual F A) M) := hM.2
  have _ : Module.Projective Bᵐᵒᵖ (RightTensor F A (StandardDual F A) N) := hN.2
  have hfL1 : ∀ (b : B) (x : M × N),
      LinearMap.fst A M N (op b • x) = op b • LinearMap.fst A M N x :=
    fun b x ↦ by rw [LinearMap.fst_apply, LinearMap.fst_apply, Prod.smul_fst]
  have hfL2 : ∀ (b : B) (x : M × N),
      LinearMap.snd A M N (op b • x) = op b • LinearMap.snd A M N x :=
    fun b x ↦ by rw [LinearMap.snd_apply, LinearMap.snd_apply, Prod.smul_snd]
  have hiL1 : ∀ (b : B) (m : M),
      LinearMap.inl A M N (op b • m) = op b • LinearMap.inl A M N m :=
    fun b m ↦ by rw [LinearMap.inl_apply, LinearMap.inl_apply, Prod.smul_mk, smul_zero]
  have hiL2 : ∀ (b : B) (n : N),
      LinearMap.inr A M N (op b • n) = op b • LinearMap.inr A M N n :=
    fun b n ↦ by rw [LinearMap.inr_apply, LinearMap.inr_apply, Prod.smul_mk, smul_zero]
  let fL1 := LeftTensor.map (F := F) (B := B) (M' := M) (N' := StandardDual F B)
    (LinearMap.fst A M N) LinearMap.id hfL1
  let fL2 := LeftTensor.map (F := F) (B := B) (M' := N) (N' := StandardDual F B)
    (LinearMap.snd A M N) LinearMap.id hfL2
  let iL1 := LeftTensor.map (F := F) (B := B) (M' := M × N) (N' := StandardDual F B)
    (LinearMap.inl A M N) LinearMap.id hiL1
  let iL2 := LeftTensor.map (F := F) (B := B) (M' := M × N) (N' := StandardDual F B)
    (LinearMap.inr A M N) LinearMap.id hiL2
  have hf1i1 : fL1 ∘ₗ iL1 = LinearMap.id := LeftTensor.hom_ext fun m d ↦ by simp [fL1, iL1]
  have hf1i2 : fL1 ∘ₗ iL2 = 0 := LeftTensor.hom_ext fun n d ↦ by simp [fL1, iL2]
  have hf2i1 : fL2 ∘ₗ iL1 = 0 := LeftTensor.hom_ext fun m d ↦ by simp [fL2, iL1]
  have hf2i2 : fL2 ∘ₗ iL2 = LinearMap.id := LeftTensor.hom_ext fun n d ↦ by simp [fL2, iL2]
  let eL : LeftTensor F B (M × N) (StandardDual F B) ≃ₗ[A]
      (LeftTensor F B M (StandardDual F B) × LeftTensor F B N (StandardDual F B)) :=
    LinearEquiv.ofLinearMap
      { toFun := fun z ↦ (fL1 z, fL2 z)
        map_add' := fun _ _ ↦ Prod.ext (map_add _ _ _) (map_add _ _ _)
        map_smul' := fun _ _ ↦ Prod.ext (map_smul _ _ _) (map_smul _ _ _) }
      { toFun := fun p ↦ iL1 p.1 + iL2 p.2
        map_add' := fun _ _ ↦ by simp [add_add_add_comm]
        map_smul' := fun _ _ ↦ by simp [smul_add] }
      (LinearMap.ext fun ⟨u, v⟩ ↦ Prod.ext
        (by
          change fL1 (iL1 u + iL2 v) = u
          rw [map_add, show fL1 (iL1 u) = u from LinearMap.congr_fun hf1i1 u,
            show fL1 (iL2 v) = 0 from LinearMap.congr_fun hf1i2 v, add_zero])
        (by
          change fL2 (iL1 u + iL2 v) = v
          rw [map_add, show fL2 (iL1 u) = 0 from LinearMap.congr_fun hf2i1 u,
            show fL2 (iL2 v) = v from LinearMap.congr_fun hf2i2 v, zero_add]))
      (LeftTensor.hom_ext fun ⟨m, n⟩ d ↦ by
        change iL1 (fL1 (LeftTensor.tmul F B (m, n) d)) +
          iL2 (fL2 (LeftTensor.tmul F B (m, n) d)) = LeftTensor.tmul F B (m, n) d
        dsimp only [fL1, fL2, iL1, iL2]
        rw [LeftTensor.map_tmul, LeftTensor.map_tmul, LeftTensor.map_tmul, LeftTensor.map_tmul]
        simp only [LinearMap.id_apply, LinearMap.fst_apply, LinearMap.snd_apply,
          LinearMap.inl_apply, LinearMap.inr_apply]
        have hmn : ((m, (0 : N)) + ((0 : M), n)) = (m, n) := by simp
        rw [← hmn]
        exact (BalancedTensorProduct.add_tmul F B (m, (0 : N)) ((0 : M), n) d).symm)
  exact ⟨Module.Projective.of_equiv eL.symm,
    Module.Projective.of_equiv (rightTensorProdEquiv F A B (StandardDual F A) M N).symm⟩

end OuterBimoduleEquivs

/-! ### Example 4.1: $M = P(U)^\vee \otimes_F P(V)$ (`st-cat.tex`, lines 551–585) -/

section Example41

/-- If `P` is a finitely generated projective right `A`-module, its right `A`-dual
`RightDual F A P` ($P^\vee = \mathrm{Hom}_A(P, A)$) is a projective left `A`-module. -/
theorem projective_left_rightDual (F A P : Type u) [CommRing F] [Ring A] [Algebra F A]
    [AddCommGroup P] [Module Aᵐᵒᵖ P] [Module.Finite Aᵐᵒᵖ P] [Module.Projective Aᵐᵒᵖ P] :
    Module.Projective A (RightDual F A P) := by
  obtain ⟨d, p, s, -, -, hps⟩ := Module.Finite.exists_comp_eq_id_of_projective Aᵐᵒᵖ P
  have _ : Module.Projective A (Fin d → A) := projective_fin_pi d
  let eFree : RightDual F A (Fin d → Aᵐᵒᵖ) ≃ₗ[A] (Fin d → A) :=
    { toFun := fun g i ↦ RightDual.equivLinearMap F A _ g (Pi.single i 1)
      invFun := fun v ↦ (RightDual.equivLinearMap F A _).symm
        { toFun := fun f ↦ ∑ i, v i * (f i).unop
          map_add' := fun f₁ f₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun a f ↦ by
            simp [MulOpposite.smul_eq_mul_unop, mul_assoc, Finset.sum_mul] }
      left_inv := fun g ↦ RightDual.ext fun f ↦ by
        have hf : f = ∑ i, f i • Pi.single i (1 : Aᵐᵒᵖ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [hf, map_sum]
        simp [MulOpposite.smul_eq_mul_unop]
      right_inv := fun v ↦ funext fun j ↦ by
        dsimp only
        rw [LinearEquiv.apply_symm_apply]
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij])
          (fun hj ↦ absurd (Finset.mem_univ j) hj)]
        simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun a g ↦ funext fun i ↦ RightDual.smul_left_apply a g _ }
  have _ : Module.Projective A (RightDual F A (Fin d → Aᵐᵒᵖ)) :=
    Module.Projective.of_equiv eFree.symm
  let iMap : RightDual F A P →ₗ[A] RightDual F A (Fin d → Aᵐᵒᵖ) :=
    { toFun := fun g ↦ (RightDual.equivLinearMap F A _).symm (RightDual.equivLinearMap F A P g ∘ₗ p)
      map_add' := fun _ _ ↦ RightDual.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ RightDual.ext fun _ ↦ rfl }
  let rMap : RightDual F A (Fin d → Aᵐᵒᵖ) →ₗ[A] RightDual F A P :=
    { toFun := fun g ↦ (RightDual.equivLinearMap F A P).symm (RightDual.equivLinearMap F A _ g ∘ₗ s)
      map_add' := fun _ _ ↦ RightDual.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ RightDual.ext fun _ ↦ rfl }
  exact Module.Projective.of_split iMap rMap <| LinearMap.ext fun g ↦ RightDual.ext fun x ↦ by
    simpa [iMap, rMap] using congrArg (RightDual.equivLinearMap F A P g) (LinearMap.congr_fun hps x)

/-- Two simple right `A`-modules over a finite-dimensional `F`-algebra have isomorphic projective
covers if and only if they are isomorphic. -/
theorem nonempty_projectiveCover_linearEquiv_iff (F A U S : Type u) [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A]
    [AddCommGroup U] [Module Aᵐᵒᵖ U] [IsSimpleModule Aᵐᵒᵖ U]
    [AddCommGroup S] [Module Aᵐᵒᵖ S] [IsSimpleModule Aᵐᵒᵖ S] :
    Nonempty (projectiveCover F A U ≃ₗ[Aᵐᵒᵖ] projectiveCover F A S) ↔
      Nonempty (U ≃ₗ[Aᵐᵒᵖ] S) := by
  have hU := isProjectiveCover_projectiveCoverπ F A U
  have hS := isProjectiveCover_projectiveCoverπ F A S
  refine ⟨fun ⟨eP⟩ ↦ ?_, fun ⟨eUS⟩ ↦ ?_⟩
  · have : FiniteDimensional F Aᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := A))
    let _ : IsArtinianRing Aᵐᵒᵖ := isArtinian_of_tower F inferInstance
    let P := projectiveCover F A U
    have hfin : IsFiniteLength Aᵐᵒᵖ P :=
      isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
    have _ : IsSimpleModule Aᵐᵒᵖ (P ⧸ Ring.jacobson Aᵐᵒᵖ • (⊤ : Submodule Aᵐᵒᵖ P)) :=
      hU.isIndecomposableModule.isSimpleModule_quotient_jacobson_smul_top hfin
    have _ : Nontrivial U := IsSimpleModule.nontrivial Aᵐᵒᵖ U
    have _ : Nontrivial S := IsSimpleModule.nontrivial Aᵐᵒᵖ S
    let f : P →ₗ[Aᵐᵒᵖ] S := projectiveCoverπ F A S ∘ₗ eP.toLinearMap
    have hf_surj : Function.Surjective f := hS.surjective.comp eP.surjective
    have hkerU :=
      ker_eq_jacobson_smul_top_of_ne_zero (LinearMap.ne_zero_of_surjective hU.surjective)
    have hkerS := ker_eq_jacobson_smul_top_of_ne_zero (LinearMap.ne_zero_of_surjective hf_surj)
    exact ⟨((projectiveCoverπ F A U).quotKerEquivOfSurjective hU.surjective).symm.trans
      ((Submodule.quotEquivOfEq _ _ (hkerU.trans hkerS.symm)).trans
        (f.quotKerEquivOfSurjective hf_surj))⟩
  · have hker : LinearMap.ker (eUS.toLinearMap ∘ₗ projectiveCoverπ F A U) =
        LinearMap.ker (projectiveCoverπ F A U) := by
      ext x; simp
    have hcov' : IsProjectiveCover (eUS.toLinearMap ∘ₗ projectiveCoverπ F A U) :=
      { projective := hU.projective
        surjective := eUS.surjective.comp hU.surjective
        isSuperfluous_ker := hker ▸ hU.isSuperfluous_ker }
    obtain ⟨eP, -⟩ := hcov'.exists_linearEquiv hS
    exact ⟨eP⟩

/-- Artinian instance on `projectiveCover F A U` over `Aᵐᵒᵖ`. -/
instance instIsArtinianProjectiveCover (F A U : Type u) [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] [AddCommGroup U] [Module Aᵐᵒᵖ U] [Module.Finite Aᵐᵒᵖ U] :
    IsArtinian Aᵐᵒᵖ (projectiveCover F A U) := isArtinian_right_of_finite F A _

/-- Noetherian instance on `projectiveCover F A U` over `Aᵐᵒᵖ`. -/
instance instIsNoetherianProjectiveCover (F A U : Type u) [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] [AddCommGroup U] [Module Aᵐᵒᵖ U] [Module.Finite Aᵐᵒᵖ U] :
    IsNoetherian Aᵐᵒᵖ (projectiveCover F A U) := isNoetherian_right_of_finite F A _

/-- Multiplicity `[P(S) | P(U)]` equals `1` if `U ≃ S` and `0` otherwise. -/
theorem indecomposableMultiplicity_projectiveCover (F A U S : Type u) [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A]
    [AddCommGroup U] [Module Aᵐᵒᵖ U] [IsSimpleModule Aᵐᵒᵖ U]
    [AddCommGroup S] [Module Aᵐᵒᵖ S] [IsSimpleModule Aᵐᵒᵖ S]
    [Decidable (Nonempty (U ≃ₗ[Aᵐᵒᵖ] S))] :
    indecomposableMultiplicity Aᵐᵒᵖ (projectiveCover F A U) (projectiveCover F A S) =
      if Nonempty (U ≃ₗ[Aᵐᵒᵖ] S) then 1 else 0 := by
  have hindU := (isProjectiveCover_projectiveCoverπ F A U).isIndecomposableModule
  by_cases hUS : Nonempty (U ≃ₗ[Aᵐᵒᵖ] S)
  · simp only [hUS, ↓reduceIte]
    obtain ⟨eP⟩ := (nonempty_projectiveCover_linearEquiv_iff F A U S).mpr hUS
    exact indecomposableMultiplicity_self hindU eP
  · simp only [hUS, ↓reduceIte]
    have hEmpty : IsEmpty (projectiveCover F A U ≃ₗ[Aᵐᵒᵖ] projectiveCover F A S) :=
      not_nonempty_iff.mp fun hP ↦ hUS ((nonempty_projectiveCover_linearEquiv_iff F A U S).mp hP)
    exact indecomposableMultiplicity_eq_zero_of_isEmpty_linearEquiv hindU hEmpty

/-- **Example 4.1 Bimodule**: $M = P(U)^\vee \otimes_F P(V)$ for right `A`-module `U` and
right `B`-module `V`. -/
noncomputable def example41Bimodule (F A B U V : Type u) [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A]
    [Ring B] [Algebra F B] [FiniteDimensional F B]
    [AddCommGroup U] [Module Aᵐᵒᵖ U]
    [AddCommGroup V] [Module Bᵐᵒᵖ V] :
    Type u :=
  OuterBimodule F (RightDual F A (projectiveCover F A U)) (projectiveCover F B V)

namespace Example41Instances

variable {F A B U V : Type u} [Field F]
  [Ring A] [Algebra F A] [FiniteDimensional F A]
  [Ring B] [Algebra F B] [FiniteDimensional F B]
  [AddCommGroup U] [Module F U] [Module Aᵐᵒᵖ U] [IsScalarTower F Aᵐᵒᵖ U] [IsSimpleModule Aᵐᵒᵖ U]
  [AddCommGroup V] [Module F V] [Module Bᵐᵒᵖ V] [IsScalarTower F Bᵐᵒᵖ V] [IsSimpleModule Bᵐᵒᵖ V]

noncomputable instance : AddCommGroup (example41Bimodule F A B U V) :=
  OuterBimodule.instAddCommGroup
noncomputable instance : Module F (example41Bimodule F A B U V) := OuterBimodule.instModuleBase
noncomputable instance : Module A (example41Bimodule F A B U V) := OuterBimodule.instModuleLeft
noncomputable instance : Module Bᵐᵒᵖ (example41Bimodule F A B U V) := OuterBimodule.instModuleRight
instance : IsScalarTower F A (example41Bimodule F A B U V) := OuterBimodule.instIsScalarTowerLeft
instance : IsScalarTower F Bᵐᵒᵖ (example41Bimodule F A B U V) :=
  OuterBimodule.instIsScalarTowerRight
instance : SMulCommClass A Bᵐᵒᵖ (example41Bimodule F A B U V) :=
  OuterBimodule.instSMulCommClassBimodule
instance : Module.Finite Bᵐᵒᵖ (example41Bimodule F A B U V) := by
  have : FiniteDimensional F Aᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := A))
  have : FiniteDimensional F (projectiveCover F A U) :=
    Module.Finite.trans Aᵐᵒᵖ (projectiveCover F A U)
  have : SMulCommClass Aᵐᵒᵖ F A := SMulCommClass.symm F Aᵐᵒᵖ A
  have : FiniteDimensional F (projectiveCover F A U →ₗ[Aᵐᵒᵖ] A) :=
    finiteDimensional_linearMap_right F A (projectiveCover F A U) A
  have : FiniteDimensional F (RightDual F A (projectiveCover F A U)) :=
    LinearEquiv.finiteDimensional (RightDual.equivLinearMap F A (projectiveCover F A U)).symm
  exact OuterBimodule.instFiniteRight F B _ _

end Example41Instances

/-- `example41Bimodule F A B U V` is a perfect `(A, B)`-bimodule over any finite-dimensional
`F`-algebras `A` and `B`. -/
theorem isPerfectBimodule_example41Bimodule (F A B U V : Type u) [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A]
    [Ring B] [Algebra F B] [FiniteDimensional F B]
    [AddCommGroup U] [Module Aᵐᵒᵖ U] [IsSimpleModule Aᵐᵒᵖ U]
    [AddCommGroup V] [Module Bᵐᵒᵖ V] [IsSimpleModule Bᵐᵒᵖ V] :
    IsPerfectBimodule A B (example41Bimodule F A B U V) := by
  have : FiniteDimensional F Aᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := A))
  have : FiniteDimensional F Bᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := B))
  have : FiniteDimensional F (projectiveCover F A U) :=
    Module.Finite.trans Aᵐᵒᵖ (projectiveCover F A U)
  have : FiniteDimensional F (projectiveCover F B V) :=
    Module.Finite.trans Bᵐᵒᵖ (projectiveCover F B V)
  have : SMulCommClass Aᵐᵒᵖ F A := SMulCommClass.symm F Aᵐᵒᵖ A
  have : FiniteDimensional F (projectiveCover F A U →ₗ[Aᵐᵒᵖ] A) :=
    finiteDimensional_linearMap_right F A (projectiveCover F A U) A
  have : FiniteDimensional F (RightDual F A (projectiveCover F A U)) :=
    LinearEquiv.finiteDimensional (RightDual.equivLinearMap F A (projectiveCover F A U)).symm
  have _ : Module.Projective A (RightDual F A (projectiveCover F A U)) :=
    projective_left_rightDual F A (projectiveCover F A U)
  exact ⟨projective_left_outerBimodule F A _ _, projective_right_outerBimodule F B _ _⟩

/-- **Example 4.1 (Skewness)**: $M = P(U)^\vee \otimes_F P(V)$ is a skew `(A, B)`-bimodule over any
finite-dimensional `F`-algebras `A` and `B` (not necessarily symmetric or Frobenius). -/
theorem isSkewBimodule_example41Bimodule (F A B U V : Type u) [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A]
    [Ring B] [Algebra F B] [FiniteDimensional F B]
    [AddCommGroup U] [Module Aᵐᵒᵖ U] [IsSimpleModule Aᵐᵒᵖ U]
    [AddCommGroup V] [Module Bᵐᵒᵖ V] [IsSimpleModule Bᵐᵒᵖ V] :
    IsSkewBimodule F A B (example41Bimodule F A B U V) := by
  have : FiniteDimensional F Aᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := A))
  have : FiniteDimensional F Bᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := B))
  have : FiniteDimensional F (projectiveCover F A U) :=
    Module.Finite.trans Aᵐᵒᵖ (projectiveCover F A U)
  have : FiniteDimensional F (projectiveCover F B V) :=
    Module.Finite.trans Bᵐᵒᵖ (projectiveCover F B V)
  have : SMulCommClass Aᵐᵒᵖ F A := SMulCommClass.symm F Aᵐᵒᵖ A
  have : FiniteDimensional F (projectiveCover F A U →ₗ[Aᵐᵒᵖ] A) :=
    finiteDimensional_linearMap_right F A (projectiveCover F A U) A
  have : FiniteDimensional F (RightDual F A (projectiveCover F A U)) :=
    LinearEquiv.finiteDimensional (RightDual.equivLinearMap F A (projectiveCover F A U)).symm
  have _ : Module.Projective A (RightDual F A (projectiveCover F A U)) :=
    projective_left_rightDual F A (projectiveCover F A U)
  have _ := projective_left_outerBimodule F A (RightDual F A (projectiveCover F A U))
    (BalancedTensorProduct F B (projectiveCover F B V) (StandardDual F B))
  have _ := projective_right_outerBimodule F B
    (BalancedTensorProduct F A (StandardDual F A) (RightDual F A (projectiveCover F A U)))
    (projectiveCover F B V)
  exact ⟨Module.Projective.of_equiv
      (leftTensorOuterBimoduleEquiv F A B (RightDual F A (projectiveCover F A U))
        (projectiveCover F B V) (StandardDual F B)).symm,
    Module.Projective.of_equiv
      (rightTensorOuterBimoduleEquiv F A B (StandardDual F A)
        (RightDual F A (projectiveCover F A U)) (projectiveCover F B V)).symm⟩

/-- Explicit isomorphism $S \otimes_A (P(U)^\vee \otimes_F P(V)) \simeq_B
\mathrm{Hom}_A(P(U), S) \otimes_F P(V)$ from Example 4.1 (`st-cat.tex`, lines 570–572). -/
noncomputable def example41RightTensorEquiv (F A B U V S : Type u) [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A]
    [Ring B] [Algebra F B] [FiniteDimensional F B]
    [AddCommGroup U] [Module Aᵐᵒᵖ U] [IsSimpleModule Aᵐᵒᵖ U]
    [AddCommGroup V] [Module Bᵐᵒᵖ V]
    [AddCommGroup S] [Module F S] [Module Aᵐᵒᵖ S] [IsScalarTower F Aᵐᵒᵖ S] :
    RightTensor F A S (example41Bimodule F A B U V) ≃ₗ[Bᵐᵒᵖ]
      OuterBimodule F (RightHom F A (projectiveCover F A U) S) (projectiveCover F B V) := by
  let e1 := rightTensorOuterBimoduleEquiv F A B S
    (RightDual F A (projectiveCover F A U)) (projectiveCover F B V)
  let eMid : BalancedTensorProduct F A S (RightDual F A (projectiveCover F A U)) ≃ₗ[F]
      RightHom F A (projectiveCover F A U) S := by
    let eR := rightTensorRightDualEquiv F F A (projectiveCover F A U) S
    exact
      { toFun := eR
        invFun := eR.symm
        left_inv := eR.left_inv
        right_inv := eR.right_inv
        map_add' := eR.map_add
        map_smul' := fun c z ↦ by
          let z' : RightTensor F A S (RightDual F A (projectiveCover F A U)) := z
          change eR (c • z') = c • eR z'
          rw [← IsScalarTower.algebraMap_smul Fᵐᵒᵖ c z', eR.map_smul,
            IsScalarTower.algebraMap_smul] }
  let fwdF : OuterBimodule F (BalancedTensorProduct F A S (RightDual F A (projectiveCover F A U)))
      (projectiveCover F B V) →ₗ[F]
      OuterBimodule F (RightHom F A (projectiveCover F A U) S) (projectiveCover F B V) :=
    TensorProduct.map eMid.toLinearMap LinearMap.id
  let bwdF : OuterBimodule F (RightHom F A (projectiveCover F A U) S)
      (projectiveCover F B V) →ₗ[F]
      OuterBimodule F (BalancedTensorProduct F A S (RightDual F A (projectiveCover F A U)))
        (projectiveCover F B V) :=
    TensorProduct.map eMid.symm.toLinearMap LinearMap.id
  have hfwd_tmul : ∀ x y, fwdF (OuterBimodule.tmul F x y) = OuterBimodule.tmul F (eMid x) y :=
    fun x y ↦ TensorProduct.map_tmul _ _ x y
  have hbwd_tmul : ∀ x y, bwdF (OuterBimodule.tmul F x y) = OuterBimodule.tmul F (eMid.symm x) y :=
    fun x y ↦ TensorProduct.map_tmul _ _ x y
  let e2 : OuterBimodule F (BalancedTensorProduct F A S (RightDual F A (projectiveCover F A U)))
      (projectiveCover F B V) ≃ₗ[Bᵐᵒᵖ]
      OuterBimodule F (RightHom F A (projectiveCover F A U) S) (projectiveCover F B V) :=
    LinearEquiv.ofLinearMap
      { toFun := fwdF
        map_add' := fwdF.map_add
        map_smul' := fun b z ↦
          OuterBimodule.induction_on z
            (fun x y ↦ by simp [hfwd_tmul])
            (fun z₁ z₂ ih₁ ih₂ ↦ by rw [smul_add, map_add, map_add, smul_add, ih₁, ih₂]) }
      { toFun := bwdF
        map_add' := bwdF.map_add
        map_smul' := fun b z ↦
          OuterBimodule.induction_on z
            (fun x y ↦ by simp [hbwd_tmul])
            (fun z₁ z₂ ih₁ ih₂ ↦ by rw [smul_add, map_add, map_add, smul_add, ih₁, ih₂]) }
      (LinearMap.ext fun z ↦
        OuterBimodule.induction_on z
          (fun x y ↦ by simp [hfwd_tmul, hbwd_tmul])
          (fun z₁ z₂ ih₁ ih₂ ↦ by
            simp only [LinearMap.comp_apply, LinearMap.id_apply] at ih₁ ih₂ ⊢
            rw [map_add, map_add, ih₁, ih₂]))
      (LinearMap.ext fun z ↦
        OuterBimodule.induction_on z
          (fun x y ↦ by simp [hfwd_tmul, hbwd_tmul])
          (fun z₁ z₂ ih₁ ih₂ ↦ by
            simp only [LinearMap.comp_apply, LinearMap.id_apply] at ih₁ ih₂ ⊢
            rw [map_add, map_add, ih₁, ih₂]))
  exact e1.trans e2

/-- **Example 4.1 (Reciprocity Multiplicity)**: over splitting field `F` for `A` and `B`, for
$M = P(U)^\vee \otimes_F P(V)$, both $[P(T) \mid S \otimes_A M]$ and
$[I(S) \mid \mathrm{Hom}_B(M, T)]$ equal $\delta_{US} \delta_{VT}$. -/
theorem reciprocity_example41Bimodule (F A B U V S T : Type u) [Field F]
    [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSplitAlgebra F A]
    [Ring B] [Algebra F B] [FiniteDimensional F B] [IsSplitAlgebra F B]
    [AddCommGroup U] [Module Aᵐᵒᵖ U] [IsSimpleModule Aᵐᵒᵖ U]
    [AddCommGroup V] [Module Bᵐᵒᵖ V] [IsSimpleModule Bᵐᵒᵖ V]
    [AddCommGroup S] [Module F S] [Module Aᵐᵒᵖ S] [IsScalarTower F Aᵐᵒᵖ S] [IsSimpleModule Aᵐᵒᵖ S]
    [AddCommGroup T] [Module F T] [Module Bᵐᵒᵖ T] [IsScalarTower F Bᵐᵒᵖ T] [IsSimpleModule Bᵐᵒᵖ T]
    [Decidable (Nonempty (U ≃ₗ[Aᵐᵒᵖ] S))] [Decidable (Nonempty (V ≃ₗ[Bᵐᵒᵖ] T))] :
    indecomposableMultiplicity Bᵐᵒᵖ (RightTensor F A S (example41Bimodule F A B U V))
        (projectiveCover F B T) =
      (if Nonempty (U ≃ₗ[Aᵐᵒᵖ] S) then 1 else 0) *
        (if Nonempty (V ≃ₗ[Bᵐᵒᵖ] T) then 1 else 0) ∧
    indecomposableMultiplicity Aᵐᵒᵖ (RightHom F B (example41Bimodule F A B U V) T)
        (injectiveHull F A S) =
      (if Nonempty (U ≃ₗ[Aᵐᵒᵖ] S) then 1 else 0) *
        (if Nonempty (V ≃ₗ[Bᵐᵒᵖ] T) then 1 else 0) := by
  have : FiniteDimensional F Aᵐᵒᵖ := LinearEquiv.finiteDimensional (opLinearEquiv F (M := A))
  have : FiniteDimensional F S := finiteDimensional_of_isSimpleModule F A S
  have : FiniteDimensional F (projectiveCover F A U) :=
    Module.Finite.trans Aᵐᵒᵖ (projectiveCover F A U)
  let _ : SMulCommClass Aᵐᵒᵖ F S := SMulCommClass.symm F Aᵐᵒᵖ S
  let _ : IsArtinianRing Aᵐᵒᵖ := isArtinian_of_tower F inferInstance
  have : FiniteDimensional F (Module.End Aᵐᵒᵖ S) := finiteDimensional_linearMap_right F A S S
  have : FiniteDimensional F (projectiveCover F A U →ₗ[Aᵐᵒᵖ] S) :=
    finiteDimensional_linearMap_right F A (projectiveCover F A U) S
  have : FiniteDimensional F (RightHom F A (projectiveCover F A U) S) :=
    LinearEquiv.finiteDimensional (RightHom.equivLinearMap F A (projectiveCover F A U) S).symm
  have hdimA : Module.finrank F (RightHom F A (projectiveCover F A U) S) =
      if Nonempty (U ≃ₗ[Aᵐᵒᵖ] S) then 1 else 0 := by
    rw [(RightHom.equivLinearMap F A (projectiveCover F A U) S).finrank_eq,
      (isProjectiveCover_projectiveCoverπ F A S).finrank_linearMap_eq_multiplicity_mul_finrank_end F
        (Q := projectiveCover F A U),
      finrank_end_eq_one_of_isSplitAlgebra F A S, mul_one,
      indecomposableMultiplicity_projectiveCover F A U S]
  have hLHS : indecomposableMultiplicity Bᵐᵒᵖ (RightTensor F A S (example41Bimodule F A B U V))
      (projectiveCover F B T) =
      (if Nonempty (U ≃ₗ[Aᵐᵒᵖ] S) then 1 else 0) *
        (if Nonempty (V ≃ₗ[Bᵐᵒᵖ] T) then 1 else 0) := by
    rw [indecomposableMultiplicity_eq_of_linearEquiv (N := projectiveCover F B T)
        (example41RightTensorEquiv F A B U V S),
      indecomposableMultiplicity_outerBimodule_right, hdimA,
      indecomposableMultiplicity_projectiveCover F B V T]
  refine ⟨hLHS, ?_⟩
  rw [← reciprocity_projective_injective (isSkewBimodule_example41Bimodule F A B U V)]
  exact hLHS

end Example41

end Papers.arxiv_2610_11276

end
