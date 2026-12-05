module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Giesbrecht, "On Factoring
   Quantum-Plane Skew Polynomials over $\mathbb{Q}(ω)(t)$", arXiv:2607.02751,
   https://arxiv.org/abs/2607.02751. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02751.CyclicAlgebra
public import Mathlib.Algebra.Algebra.Basic
public import TauCeti.Algebra.CentralSimple.Index
public import TauCeti.Algebra.CentralSimple.Wedderburn

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Semisimple.MatrixDivisionRing
import TauCeti.RingTheory.Semisimple.Multiplicity
import TauCeti.RingTheory.Semisimple.SimpleArtinian

/-!
# Left `A_π`-Modules, Eigenrings, Fact 3.1, and Corollary 3.2

Given a cyclic field automorphism `σ : L ≃ₐ[F] L` with `IsCyclicFixed F σ m` and a nonzero skew
polynomial `g ∈ L[x; σ]` with irreducible monic bound `π ∈ F[X]` (`¬ X ∣ π`), we construct the
left `A_π`-module `CyclicMod h π g hdvd = L[x; σ] / R g`, analyze its eigenring
`End_{A_π}(M_g) ≃ₐ[F_π] M_ℓ(Dᵐᵒᵖ)`, and prove general versions of Fact 3.1, Corollary 3.2,
and proper right-divisor extraction from nontrivial idempotents.
-/

public section

namespace Papers.arxiv_2607_02751

open TauCeti
open scoped Polynomial TensorProduct Matrix

section EigenringAndFact31

noncomputable section

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

private theorem degX_le_of_isRightDvd {σ : L ≃ₐ[F] L} {d g : SkewRing σ}
    (hdvd : IsRightDvd d g) (hg : g ≠ 0) : degX d ≤ degX g := by
  rcases isRightDvd_iff.mp hdvd with ⟨q, hq⟩
  have hq0 : q ≠ 0 := by intro hz; rw [hz, zero_mul] at hq; exact hg hq
  have hd0 : d ≠ 0 := by intro hz; rw [hz, mul_zero] at hq; exact hg hq
  rw [hq, degX_mul hq0 hd0]
  omega

/-- The Schur index `d = index_{F_π}(A_π)` of the cyclic quotient algebra `A_π = R / R π` over
`F_π = AdjoinRoot π` for irreducible `π ∈ F[X]` with `¬ X ∣ π`. -/
noncomputable def cyclicIndex {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m)
    {π : F[X]} (hπ : Irreducible π) (hX : ¬ Polynomial.X ∣ π) : ℕ :=
  have : Fact (Irreducible π) := ⟨hπ⟩
  have : IsSimpleRing (CyclicQuot h π) := isSimpleRing_cyclicQuot h hπ hX
  have : Algebra.IsCentral (AdjoinRoot π) (CyclicQuot h π) := isCentral_cyclicQuot h hπ hX
  have : FiniteDimensional (AdjoinRoot π) (CyclicQuot h π) := finiteDimensional_cyclicQuot h hπ
  TauCeti.Algebra.index (AdjoinRoot π) (CyclicQuot h π)

/-- `cyclicIndex` coincides with `TauCeti.Algebra.index (AdjoinRoot π) (CyclicQuot h π)`. -/
theorem cyclicIndex_eq {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m)
    {π : F[X]} (hπ : Irreducible π) (hX : ¬ Polynomial.X ∣ π)
    [Fact (Irreducible π)] [IsSimpleRing (CyclicQuot h π)]
    [Algebra.IsCentral (AdjoinRoot π) (CyclicQuot h π)]
    [FiniteDimensional (AdjoinRoot π) (CyclicQuot h π)] :
    cyclicIndex h hπ hX = TauCeti.Algebra.index (AdjoinRoot π) (CyclicQuot h π) := by
  unfold cyclicIndex
  congr!

/-- The left `A_π`-module `M_g = L[x; σ] / R g` associated with a skew polynomial `g` whose left
ideal contains `centralEmbed σ m π`. -/
structure CyclicMod {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m) (π : F[X])
    (g : SkewRing σ) (_hdvd : IsRightDvd g (centralEmbed σ m π)) where
  /-- Underlying element of the quotient `L[x; σ] / R g`. -/
  toQuot : SkewRing σ ⧸ Submodule.span (SkewRing σ) ({g} : Set (SkewRing σ))

@[ext]
theorem CyclicMod.ext {σ : L ≃ₐ[F] L} {m : ℕ} {h : IsCyclicFixed F σ m} {π : F[X]}
    {g : SkewRing σ} {hdvd : IsRightDvd g (centralEmbed σ m π)}
    {x y : CyclicMod h π g hdvd} (heq : x.toQuot = y.toQuot) : x = y := by
  cases x; cases y; congr

instance cyclicMod_zero {σ : L ≃ₐ[F] L} {m : ℕ} {h : IsCyclicFixed F σ m} {π : F[X]}
    {g : SkewRing σ} {hdvd : IsRightDvd g (centralEmbed σ m π)} :
    Zero (CyclicMod h π g hdvd) := ⟨⟨0⟩⟩

instance cyclicMod_add {σ : L ≃ₐ[F] L} {m : ℕ} {h : IsCyclicFixed F σ m} {π : F[X]}
    {g : SkewRing σ} {hdvd : IsRightDvd g (centralEmbed σ m π)} :
    Add (CyclicMod h π g hdvd) := ⟨fun x y => ⟨x.toQuot + y.toQuot⟩⟩

instance cyclicMod_neg {σ : L ≃ₐ[F] L} {m : ℕ} {h : IsCyclicFixed F σ m} {π : F[X]}
    {g : SkewRing σ} {hdvd : IsRightDvd g (centralEmbed σ m π)} :
    Neg (CyclicMod h π g hdvd) := ⟨fun x => ⟨-x.toQuot⟩⟩

instance cyclicMod_sub {σ : L ≃ₐ[F] L} {m : ℕ} {h : IsCyclicFixed F σ m} {π : F[X]}
    {g : SkewRing σ} {hdvd : IsRightDvd g (centralEmbed σ m π)} :
    Sub (CyclicMod h π g hdvd) := ⟨fun x y => ⟨x.toQuot - y.toQuot⟩⟩

instance cyclicMod_nsmul {σ : L ≃ₐ[F] L} {m : ℕ} {h : IsCyclicFixed F σ m} {π : F[X]}
    {g : SkewRing σ} {hdvd : IsRightDvd g (centralEmbed σ m π)} :
    SMul ℕ (CyclicMod h π g hdvd) := ⟨fun n x => ⟨n • x.toQuot⟩⟩

instance cyclicMod_zsmul {σ : L ≃ₐ[F] L} {m : ℕ} {h : IsCyclicFixed F σ m} {π : F[X]}
    {g : SkewRing σ} {hdvd : IsRightDvd g (centralEmbed σ m π)} :
    SMul ℤ (CyclicMod h π g hdvd) := ⟨fun n x => ⟨n • x.toQuot⟩⟩

instance cyclicMod_addCommGroup {σ : L ≃ₐ[F] L} {m : ℕ} {h : IsCyclicFixed F σ m} {π : F[X]}
    {g : SkewRing σ} {hdvd : IsRightDvd g (centralEmbed σ m π)} :
    AddCommGroup (CyclicMod h π g hdvd) :=
  Function.Injective.addCommGroup CyclicMod.toQuot (fun _ _ heq => CyclicMod.ext heq)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Canonical projection `L[x; σ] → CyclicMod h π g hdvd`. -/
def CyclicMod.of {σ : L ≃ₐ[F] L} {m : ℕ} {h : IsCyclicFixed F σ m} {π : F[X]}
    {g : SkewRing σ} {hdvd : IsRightDvd g (centralEmbed σ m π)} (r : SkewRing σ) :
    CyclicMod h π g hdvd :=
  ⟨Submodule.Quotient.mk r⟩

theorem CyclicMod.of_surjective {σ : L ≃ₐ[F] L} {m : ℕ} {h : IsCyclicFixed F σ m} {π : F[X]}
    {g : SkewRing σ} {hdvd : IsRightDvd g (centralEmbed σ m π)} :
    Function.Surjective (CyclicMod.of (h := h) (π := π) (g := g) (hdvd := hdvd)) := by
  rintro ⟨x⟩
  induction x using Submodule.Quotient.induction_on with
  | H r => exact ⟨r, rfl⟩

theorem CyclicMod.of_eq_zero_iff {σ : L ≃ₐ[F] L} {m : ℕ} {h : IsCyclicFixed F σ m} {π : F[X]}
    {g : SkewRing σ} {hdvd : IsRightDvd g (centralEmbed σ m π)} (r : SkewRing σ) :
    CyclicMod.of (h := h) (π := π) (g := g) (hdvd := hdvd) r = 0 ↔ IsRightDvd g r := by
  constructor
  · intro hz
    have h0 : (Submodule.Quotient.mk r :
        SkewRing σ ⧸ Submodule.span (SkewRing σ) ({g} : Set (SkewRing σ))) = 0 :=
      congrArg CyclicMod.toQuot hz
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h0
    rcases h0 with ⟨q, hq⟩
    exact isRightDvd_iff.mpr ⟨q, hq.symm⟩
  · intro hr
    rcases isRightDvd_iff.mp hr with ⟨q, hq⟩
    apply CyclicMod.ext
    change Submodule.Quotient.mk r = 0
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton]
    exact ⟨q, hq.symm⟩

theorem CyclicMod.of_add {σ : L ≃ₐ[F] L} {m : ℕ} {h : IsCyclicFixed F σ m} {π : F[X]}
    {g : SkewRing σ} {hdvd : IsRightDvd g (centralEmbed σ m π)} (r₁ r₂ : SkewRing σ) :
    CyclicMod.of (h := h) (π := π) (g := g) (hdvd := hdvd) (r₁ + r₂) =
      CyclicMod.of r₁ + CyclicMod.of r₂ := by
  apply CyclicMod.ext; unfold CyclicMod.of; rfl

theorem CyclicMod.of_sub {σ : L ≃ₐ[F] L} {m : ℕ} {h : IsCyclicFixed F σ m} {π : F[X]}
    {g : SkewRing σ} {hdvd : IsRightDvd g (centralEmbed σ m π)} (r₁ r₂ : SkewRing σ) :
    CyclicMod.of (h := h) (π := π) (g := g) (hdvd := hdvd) (r₁ - r₂) =
      CyclicMod.of r₁ - CyclicMod.of r₂ := by
  apply CyclicMod.ext; unfold CyclicMod.of; rfl

theorem CyclicMod.of_zero {σ : L ≃ₐ[F] L} {m : ℕ} {h : IsCyclicFixed F σ m} {π : F[X]}
    {g : SkewRing σ} {hdvd : IsRightDvd g (centralEmbed σ m π)} :
    CyclicMod.of (h := h) (π := π) (g := g) (hdvd := hdvd) 0 = 0 := by
  apply CyclicMod.ext; unfold CyclicMod.of; rfl

/-- Left action of `CyclicQuot h π` on `CyclicMod h π g hdvd`. -/
def cyclicModSmul {σ : L ≃ₐ[F] L} {m : ℕ}
    {h : IsCyclicFixed F σ m} {π : F[X]} {g : SkewRing σ}
    {hdvd : IsRightDvd g (centralEmbed σ m π)}
    (a : CyclicQuot h π) (x : CyclicMod h π g hdvd) : CyclicMod h π g hdvd :=
  Quotient.liftOn₂ a x.toQuot (fun r f => CyclicMod.of (r * f)) (by
    intro r₁ f₁ r₂ f₂ hr hf
    have hr' : r₁ - r₂ ∈ centralTwoSidedIdeal h π :=
      (Ideal.Quotient.eq (I := centralTwoSidedIdeal h π)).mp (Quotient.sound hr)
    rw [mem_centralTwoSidedIdeal_iff, isRightDvd_iff] at hr'
    rcases hr' with ⟨q₁, hq₁⟩
    have hf' : f₁ - f₂ ∈ Submodule.span (SkewRing σ) ({g} : Set (SkewRing σ)) :=
      (Submodule.Quotient.eq _).mp (Quotient.sound hf)
    rw [Submodule.mem_span_singleton] at hf'
    rcases hf' with ⟨q₂, hq₂⟩
    change q₂ * g = f₁ - f₂ at hq₂
    rcases isRightDvd_iff.mp hdvd with ⟨w, hw⟩
    have hsub : r₁ * f₁ - r₂ * f₂ = (r₁ * q₂ + q₁ * f₂ * w) * g := by
      have hcent := Subring.mem_center_iff.mp (centralEmbed_mem_center h π) f₂
      calc r₁ * f₁ - r₂ * f₂ = r₁ * (f₁ - f₂) + (r₁ - r₂) * f₂ := by
            rw [mul_sub, sub_mul]; abel
        _ = r₁ * (q₂ * g) + (q₁ * centralEmbed σ m π) * f₂ := by rw [← hq₂, hq₁]
        _ = r₁ * (q₂ * g) + q₁ * (centralEmbed σ m π * f₂) := by rw [mul_assoc]
        _ = r₁ * (q₂ * g) + q₁ * (f₂ * centralEmbed σ m π) := by rw [hcent]
        _ = r₁ * (q₂ * g) + q₁ * (f₂ * (w * g)) := by rw [hw]
        _ = (r₁ * q₂ + q₁ * f₂ * w) * g := by rw [add_mul]; simp only [mul_assoc]
    have h0 : CyclicMod.of (h := h) (π := π) (g := g) (hdvd := hdvd) (r₁ * f₁ - r₂ * f₂) = 0 :=
      (CyclicMod.of_eq_zero_iff _).mpr (isRightDvd_iff.mpr ⟨_, hsub⟩)
    rw [CyclicMod.of_sub, sub_eq_zero] at h0
    exact h0)

private theorem cyclicModSmul_of {σ : L ≃ₐ[F] L} {m : ℕ}
    {h : IsCyclicFixed F σ m} {π : F[X]} {g : SkewRing σ}
    {hdvd : IsRightDvd g (centralEmbed σ m π)} (r f : SkewRing σ) :
    cyclicModSmul (Ideal.Quotient.mk (centralTwoSidedIdeal h π) r)
      (CyclicMod.of (h := h) (π := π) (g := g) (hdvd := hdvd) f) = CyclicMod.of (r * f) := by
  unfold cyclicModSmul CyclicMod.of
  rfl

/-- Left `CyclicQuot h π`-module structure on `CyclicMod h π g hdvd`. -/
noncomputable instance cyclicMod_moduleCyclicQuot {σ : L ≃ₐ[F] L} {m : ℕ}
    {h : IsCyclicFixed F σ m} {π : F[X]} {g : SkewRing σ}
    {hdvd : IsRightDvd g (centralEmbed σ m π)} :
    Module (CyclicQuot h π) (CyclicMod h π g hdvd) :=
  { smul := cyclicModSmul
    one_smul := fun x => by
      rcases CyclicMod.of_surjective x with ⟨f, rfl⟩
      change cyclicModSmul (Ideal.Quotient.mk _ 1) (CyclicMod.of f) = CyclicMod.of f
      rw [cyclicModSmul_of, one_mul]
    mul_smul := fun a b x => by
      rcases Ideal.Quotient.mk_surjective a with ⟨r₁, rfl⟩
      rcases Ideal.Quotient.mk_surjective b with ⟨r₂, rfl⟩
      rcases CyclicMod.of_surjective x with ⟨f, rfl⟩
      change cyclicModSmul (Ideal.Quotient.mk _ (r₁ * r₂)) (CyclicMod.of f) =
        cyclicModSmul (Ideal.Quotient.mk _ r₁)
          (cyclicModSmul (Ideal.Quotient.mk _ r₂) (CyclicMod.of f))
      rw [cyclicModSmul_of, cyclicModSmul_of, cyclicModSmul_of, mul_assoc]
    smul_zero := fun a => by
      rcases Ideal.Quotient.mk_surjective a with ⟨r, rfl⟩
      change cyclicModSmul (Ideal.Quotient.mk _ r) (CyclicMod.of 0) = CyclicMod.of 0
      rw [cyclicModSmul_of, mul_zero]
    smul_add := fun a x y => by
      rcases Ideal.Quotient.mk_surjective a with ⟨r, rfl⟩
      rcases CyclicMod.of_surjective x with ⟨f₁, rfl⟩
      rcases CyclicMod.of_surjective y with ⟨f₂, rfl⟩
      change cyclicModSmul (Ideal.Quotient.mk _ r) (CyclicMod.of (f₁ + f₂)) =
        cyclicModSmul (Ideal.Quotient.mk _ r) (CyclicMod.of f₁) +
          cyclicModSmul (Ideal.Quotient.mk _ r) (CyclicMod.of f₂)
      rw [cyclicModSmul_of, mul_add, CyclicMod.of_add, cyclicModSmul_of, cyclicModSmul_of]
    add_smul := fun a b x => by
      rcases Ideal.Quotient.mk_surjective a with ⟨r₁, rfl⟩
      rcases Ideal.Quotient.mk_surjective b with ⟨r₂, rfl⟩
      rcases CyclicMod.of_surjective x with ⟨f, rfl⟩
      change cyclicModSmul (Ideal.Quotient.mk _ (r₁ + r₂)) (CyclicMod.of f) =
        cyclicModSmul (Ideal.Quotient.mk _ r₁) (CyclicMod.of f) +
          cyclicModSmul (Ideal.Quotient.mk _ r₂) (CyclicMod.of f)
      rw [cyclicModSmul_of, add_mul, CyclicMod.of_add, cyclicModSmul_of, cyclicModSmul_of]
    zero_smul := fun x => by
      rcases CyclicMod.of_surjective x with ⟨f, rfl⟩
      change cyclicModSmul (Ideal.Quotient.mk _ 0) (CyclicMod.of f) = CyclicMod.of 0
      rw [cyclicModSmul_of, zero_mul] }

theorem CyclicMod.smul_of {σ : L ≃ₐ[F] L} {m : ℕ} {h : IsCyclicFixed F σ m} {π : F[X]}
    {g : SkewRing σ} {hdvd : IsRightDvd g (centralEmbed σ m π)} (r f : SkewRing σ) :
    Ideal.Quotient.mk (centralTwoSidedIdeal h π) r •
      CyclicMod.of (h := h) (π := π) (g := g) (hdvd := hdvd) f =
      CyclicMod.of (r * f) := by
  change cyclicModSmul (Ideal.Quotient.mk (centralTwoSidedIdeal h π) r) (CyclicMod.of f) = _
  exact cyclicModSmul_of r f

/-- `AdjoinRoot π`-module structure on `CyclicMod h π g hdvd` via restriction from `CyclicQuot`. -/
noncomputable instance cyclicMod_moduleAdjoinRoot {σ : L ≃ₐ[F] L} {m : ℕ}
    {h : IsCyclicFixed F σ m} {π : F[X]} {g : SkewRing σ}
    {hdvd : IsRightDvd g (centralEmbed σ m π)} :
    Module (AdjoinRoot π) (CyclicMod h π g hdvd) :=
  Module.compHom (CyclicMod h π g hdvd) (algebraMap (AdjoinRoot π) (CyclicQuot h π))

instance cyclicMod_isScalarTower_adjoinRoot {σ : L ≃ₐ[F] L} {m : ℕ} {h : IsCyclicFixed F σ m}
    {π : F[X]} {g : SkewRing σ} {hdvd : IsRightDvd g (centralEmbed σ m π)} :
    IsScalarTower (AdjoinRoot π) (CyclicQuot h π) (CyclicMod h π g hdvd) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

instance cyclicMod_smulCommClass_adjoinRoot {σ : L ≃ₐ[F] L} {m : ℕ} {h : IsCyclicFixed F σ m}
    {π : F[X]} {g : SkewRing σ} {hdvd : IsRightDvd g (centralEmbed σ m π)} :
    SMulCommClass (CyclicQuot h π) (AdjoinRoot π) (CyclicMod h π g hdvd) where
  smul_comm a c x := by
    change a • (algebraMap (AdjoinRoot π) (CyclicQuot h π) c • x) =
      algebraMap (AdjoinRoot π) (CyclicQuot h π) c • (a • x)
    rw [← mul_smul, ← mul_smul, Algebra.commutes]

/-- `F`-module structure on `CyclicMod h π g hdvd` via restriction from `AdjoinRoot π`. -/
noncomputable instance cyclicMod_moduleF {σ : L ≃ₐ[F] L} {m : ℕ} {h : IsCyclicFixed F σ m}
    {π : F[X]} {g : SkewRing σ} {hdvd : IsRightDvd g (centralEmbed σ m π)} :
    Module F (CyclicMod h π g hdvd) :=
  Module.compHom (CyclicMod h π g hdvd) (algebraMap F (AdjoinRoot π))

instance cyclicMod_isScalarTower_F_adjoinRoot {σ : L ≃ₐ[F] L} {m : ℕ} {h : IsCyclicFixed F σ m}
    {π : F[X]} {g : SkewRing σ} {hdvd : IsRightDvd g (centralEmbed σ m π)} :
    IsScalarTower F (AdjoinRoot π) (CyclicMod h π g hdvd) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

instance cyclicMod_isScalarTower_F_cyclicQuot {σ : L ≃ₐ[F] L} {m : ℕ} {h : IsCyclicFixed F σ m}
    {π : F[X]} {g : SkewRing σ} {hdvd : IsRightDvd g (centralEmbed σ m π)} :
    IsScalarTower F (CyclicQuot h π) (CyclicMod h π g hdvd) :=
  IsScalarTower.of_algebraMap_smul fun c x => by
    rw [IsScalarTower.algebraMap_apply F (AdjoinRoot π) (CyclicQuot h π)]
    rfl

/-- `F`-linear equivalence between `CyclicMod h π g hdvd` and `L[x; σ] / R g`. -/
noncomputable def cyclicMod_toQuotLinearEquiv {σ : L ≃ₐ[F] L} {m : ℕ} {h : IsCyclicFixed F σ m}
    {π : F[X]} {g : SkewRing σ} {hdvd : IsRightDvd g (centralEmbed σ m π)} :
    CyclicMod h π g hdvd ≃ₗ[F]
      (SkewRing σ ⧸ Submodule.span (SkewRing σ) ({g} : Set (SkewRing σ))) :=
  { toFun := CyclicMod.toQuot
    invFun := fun q => ⟨q⟩
    left_inv := fun ⟨_⟩ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    map_smul' := fun c x => by
      rcases CyclicMod.of_surjective x with ⟨f, rfl⟩
      rw [RingHom.id_apply]
      change (algebraMap (AdjoinRoot π) (CyclicQuot h π) (algebraMap F (AdjoinRoot π) c) •
        CyclicMod.of (h := h) (π := π) (g := g) (hdvd := hdvd) f).toQuot =
        c • Submodule.Quotient.mk f
      rw [← IsScalarTower.algebraMap_apply F (AdjoinRoot π) (CyclicQuot h π)]
      change (Ideal.Quotient.mk (centralTwoSidedIdeal h π) (algebraMap F (SkewRing σ) c) •
        CyclicMod.of (h := h) (π := π) (g := g) (hdvd := hdvd) f).toQuot = _
      rw [CyclicMod.smul_of]
      change Submodule.Quotient.mk (algebraMap F (SkewRing σ) c * f) =
        Submodule.Quotient.mk (c • f)
      rw [Algebra.smul_def] }

theorem finiteDimensional_cyclicMod_F {σ : L ≃ₐ[F] L} {m : ℕ} {h : IsCyclicFixed F σ m}
    {π : F[X]} {g : SkewRing σ} {hdvd : IsRightDvd g (centralEmbed σ m π)} (hg : g ≠ 0) :
    FiniteDimensional F (CyclicMod h π g hdvd) := by
  have := finiteDimensional_skewQuot h hg
  exact LinearEquiv.finiteDimensional (cyclicMod_toQuotLinearEquiv (hdvd := hdvd)).symm

theorem finrank_cyclicMod_F {σ : L ≃ₐ[F] L} {m : ℕ} {h : IsCyclicFixed F σ m} {π : F[X]}
    {g : SkewRing σ} {hdvd : IsRightDvd g (centralEmbed σ m π)} (hg : g ≠ 0) :
    Module.finrank F (CyclicMod h π g hdvd) = m * degX g := by
  rw [(cyclicMod_toQuotLinearEquiv (hdvd := hdvd)).finrank_eq, finrank_skewQuot_eq h hg]

/-- `M_g` is a simple `A_π`-module if and only if `g` is irreducible in `L[x; σ]`. -/
theorem isSimpleModule_cyclicMod_iff_irreducible {σ : L ≃ₐ[F] L} {m : ℕ}
    {h : IsCyclicFixed F σ m} {π : F[X]} {g : SkewRing σ}
    {hdvd : IsRightDvd g (centralEmbed σ m π)} (hg : g ≠ 0) :
    IsSimpleModule (CyclicQuot h π) (CyclicMod h π g hdvd) ↔ Irreducible g := by
  rw [irreducible_iff_no_proper_rightDvd]
  constructor
  · intro hsimp
    have hdeg_pos : 0 < degX g := by
      by_contra h0
      have hdg : degX g = 0 := by omega
      have h1 : CyclicMod.of (h := h) (π := π) (g := g) (hdvd := hdvd) 1 = 0 :=
        (CyclicMod.of_eq_zero_iff 1).mpr
          (isRightDvd_of_isUnit (isUnit_iff_degX_eq_zero.mpr ⟨hg, hdg⟩) 1)
      have htop_ne : (⊤ : Submodule (CyclicQuot h π) (CyclicMod h π g hdvd)) ≠ ⊥ :=
        top_ne_bot
      apply htop_ne
      rw [eq_bot_iff]
      intro x _
      rcases CyclicMod.of_surjective x with ⟨r, rfl⟩
      rw [← mul_one r, ← CyclicMod.smul_of, h1, smul_zero]
      exact Submodule.zero_mem _
    refine ⟨hdeg_pos, fun d hd_dvd => ?_⟩
    by_cases hd0 : degX d = 0
    · exact Or.inl hd0
    · right
      have hd_pos : 0 < degX d := by omega
      let N : Submodule (CyclicQuot h π) (CyclicMod h π g hdvd) :=
        { carrier := {x | ∃ r : SkewRing σ, IsRightDvd d r ∧ x = CyclicMod.of r}
          add_mem' := by
            rintro _ _ ⟨r₁, h₁, rfl⟩ ⟨r₂, h₂, rfl⟩
            exact ⟨r₁ + r₂, isRightDvd_add h₁ h₂, rfl⟩
          zero_mem' := ⟨0, isRightDvd_zero d, rfl⟩
          smul_mem' := by
            rintro a _ ⟨r, hr, rfl⟩
            rcases Ideal.Quotient.mk_surjective a with ⟨s, rfl⟩
            rcases isRightDvd_iff.mp hr with ⟨q, rfl⟩
            exact ⟨s * (q * d), isRightDvd_iff.mpr ⟨s * q, (mul_assoc _ _ _).symm⟩,
              CyclicMod.smul_of s (q * d)⟩ }
      rcases eq_bot_or_eq_top N with hbot | htop
      · have hmem : CyclicMod.of (h := h) (π := π) (g := g) (hdvd := hdvd) d ∈ N :=
          ⟨d, isRightDvd_refl d, rfl⟩
        rw [hbot, Submodule.mem_bot, CyclicMod.of_eq_zero_iff] at hmem
        have hd_ne : d ≠ 0 := by intro hz; rw [hz, degX_zero] at hd_pos; omega
        exact le_antisymm (degX_le_of_isRightDvd hd_dvd hg) (degX_le_of_isRightDvd hmem hd_ne)
      · have hmem : CyclicMod.of (h := h) (π := π) (g := g) (hdvd := hdvd) 1 ∈ N := by
          rw [htop]; trivial
        rcases hmem with ⟨r, hr, h1r⟩
        have hsub : IsRightDvd g (1 - r) := by
          rw [← CyclicMod.of_eq_zero_iff (h := h) (π := π) (g := g) (hdvd := hdvd),
            CyclicMod.of_sub, h1r, sub_self]
        have hd1 : IsRightDvd d 1 := by
          have h1 : 1 = (1 - r) + r := by abel
          rw [h1]
          exact isRightDvd_add (isRightDvd_trans hd_dvd hsub) hr
        have hle := degX_le_of_isRightDvd hd1 one_ne_zero
        rw [degX_one] at hle
        omega
  · rintro ⟨hdeg_pos, hno⟩
    have h1_ne : CyclicMod.of (h := h) (π := π) (g := g) (hdvd := hdvd) 1 ≠ 0 := by
      intro hz
      have hdvd1 := (CyclicMod.of_eq_zero_iff 1).mp hz
      have hle := degX_le_of_isRightDvd hdvd1 one_ne_zero
      rw [degX_one] at hle
      omega
    have hntSub : Nontrivial (Submodule (CyclicQuot h π) (CyclicMod h π g hdvd)) :=
      ⟨⟨⊤, ⊥, fun heq => h1_ne (by
        have hmem : CyclicMod.of (h := h) (π := π) (g := g) (hdvd := hdvd) 1 ∈
            (⊥ : Submodule (CyclicQuot h π) (CyclicMod h π g hdvd)) := by rw [← heq]; trivial
        simpa using hmem)⟩⟩
    have hord : IsSimpleOrder (Submodule (CyclicQuot h π) (CyclicMod h π g hdvd)) := by
      refine ⟨fun N => ?_⟩
      by_cases hbot : N = ⊥
      · exact Or.inl hbot
      · right
        let I : Submodule (SkewRing σ) (SkewRing σ) :=
          { carrier := {r | CyclicMod.of (h := h) (π := π) (g := g) (hdvd := hdvd) r ∈ N}
            add_mem' := fun {a b} ha hb => by
              change CyclicMod.of (a + b) ∈ N
              rw [CyclicMod.of_add]; exact N.add_mem ha hb
            zero_mem' := by
              change CyclicMod.of 0 ∈ N
              rw [CyclicMod.of_zero]; exact N.zero_mem
            smul_mem' := fun s r hr => by
              change CyclicMod.of (s * r) ∈ N
              rw [← CyclicMod.smul_of]
              exact N.smul_mem _ hr }
        have hIne : I ≠ ⊥ := by
          intro hIbot
          apply hbot
          rw [Submodule.eq_bot_iff]
          intro x hx
          rcases CyclicMod.of_surjective x with ⟨r, rfl⟩
          have hrI : r ∈ I := hx
          rw [hIbot, Submodule.mem_bot] at hrI
          rw [hrI, CyclicMod.of_zero]
        rcases exists_unique_monic_generator_leftIdeal I hIne with ⟨d, ⟨hdM, hIeq⟩, _⟩
        have hgI : g ∈ I := by
          change CyclicMod.of (h := h) (π := π) (g := g) (hdvd := hdvd) g ∈ N
          rw [(CyclicMod.of_eq_zero_iff g).mpr (isRightDvd_refl g)]
          exact N.zero_mem
        rw [hIeq, Submodule.mem_span_singleton] at hgI
        rcases hgI with ⟨q, hq⟩
        change q * d = g at hq
        have hd_dvd : IsRightDvd d g := isRightDvd_iff.mpr ⟨q, hq.symm⟩
        rcases hno d hd_dvd with hd0 | hdeq
        · have h1I : (1 : SkewRing σ) ∈ I := by
            rw [hIeq, Submodule.mem_span_singleton]
            rcases isRightDvd_iff.mp
              (isRightDvd_of_isUnit (isUnit_iff_degX_eq_zero.mpr ⟨hdM.ne_zero, hd0⟩) 1) with
              ⟨u, hu⟩
            exact ⟨u, hu.symm⟩
          rw [eq_top_iff]
          intro x _
          rcases CyclicMod.of_surjective x with ⟨r, rfl⟩
          rw [← mul_one r, ← CyclicMod.smul_of]
          exact N.smul_mem _ h1I
        · have hdg_dvd : IsRightDvd g d := by
            have hq0 : q ≠ 0 := by intro hz; rw [hz, zero_mul] at hq; exact hg hq.symm
            have hqdeg : degX q = 0 := by
              have := degX_mul hq0 hdM.ne_zero
              rw [hq, hdeq] at this
              omega
            have hqu : IsUnit q := isUnit_iff_degX_eq_zero.mpr ⟨hq0, hqdeg⟩
            rcases hqu with ⟨u, rfl⟩
            exact isRightDvd_iff.mpr ⟨(↑u⁻¹ : SkewRing σ), by
              rw [← hq, ← mul_assoc, Units.inv_mul, one_mul]⟩
          exfalso
          apply hbot
          rw [Submodule.eq_bot_iff]
          intro x hx
          rcases CyclicMod.of_surjective x with ⟨r, rfl⟩
          have hrI : r ∈ I := hx
          rw [hIeq, Submodule.mem_span_singleton] at hrI
          rcases hrI with ⟨s, hs⟩
          exact (CyclicMod.of_eq_zero_iff r).mpr
            (isRightDvd_trans hdg_dvd (isRightDvd_iff.mpr ⟨s, hs.symm⟩))
    exact ⟨⟩

/-- `Module.End R (Fin ℓ → S) ≃ₐ[K] Matrix (Fin ℓ) (Fin ℓ) (Module.End R S)`. -/
private def endPiAlgEquivMatrix {K R S : Type*} [CommRing K] [Ring R] [Algebra K R]
    [AddCommGroup S] [Module K S] [Module R S] [IsScalarTower K R S] (ℓ : ℕ) :
    Module.End R (Fin ℓ → S) ≃ₐ[K] Matrix (Fin ℓ) (Fin ℓ) (Module.End R S) where
  toFun f := Matrix.of fun i j => (LinearMap.proj i).comp (f.comp (LinearMap.single R _ j))
  invFun M :=
    { toFun := fun v i => ∑ j : Fin ℓ, M i j (v j)
      map_add' := fun _ _ => by
        ext i; simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by
        ext i; simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum] }
  left_inv f := by
    apply LinearMap.ext; intro v; ext i
    have hv : v = ∑ j : Fin ℓ, LinearMap.single R (fun _ : Fin ℓ => S) j (v j) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv]
    simp [map_sum]
  right_inv M := by
    apply Matrix.ext; intro i j
    apply LinearMap.ext; intro s
    simp only [Matrix.of_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  map_mul' f g := by
    apply Matrix.ext; intro i j
    apply LinearMap.ext; intro s
    simp only [Matrix.of_apply, Matrix.mul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      mul_apply_eq_comp, LinearMap.sum_apply]
    have hgs : g (LinearMap.single R (fun _ : Fin ℓ => S) j s) =
        ∑ k : Fin ℓ, LinearMap.single R (fun _ : Fin ℓ => S) k
          (g (LinearMap.single R (fun _ : Fin ℓ => S) j s) k) := by
      ext a; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hgs, map_sum]
    simp
  map_add' f g := by
    apply Matrix.ext; intro i j; apply LinearMap.ext; intro s; simp
  commutes' c := by
    apply Matrix.ext; intro i j; apply LinearMap.ext; intro s
    simp only [Matrix.of_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, one_apply_eq_self,
      Matrix.smul_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]

/-- Transport of `Module.End` along a linear equivalence. -/
private def endAlgEquivCongr {K R M N : Type*} [CommRing K] [Ring R] [Algebra K R]
    [AddCommGroup M] [Module K M] [Module R M] [IsScalarTower K R M]
    [AddCommGroup N] [Module K N] [Module R N] [IsScalarTower K R N]
    (e : M ≃ₗ[R] N) : Module.End R M ≃ₐ[K] Module.End R N where
  toFun f := (e.toLinearMap.comp f).comp e.symm.toLinearMap
  invFun g := (e.symm.toLinearMap.comp g).comp e.toLinearMap
  left_inv f := by apply LinearMap.ext; intro m; simp
  right_inv g := by apply LinearMap.ext; intro n; simp
  map_mul' f₁ f₂ := by apply LinearMap.ext; intro n; simp
  map_add' f₁ f₂ := by apply LinearMap.ext; intro n; simp
  commutes' c := by
    apply LinearMap.ext; intro n
    simp only [Algebra.algebraMap_eq_smul_one, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.smul_apply, one_apply_eq_self]
    have hsc : c • e.symm n = algebraMap K R c • e.symm n := (algebraMap_smul R c _).symm
    have hsc' : c • n = algebraMap K R c • n := (algebraMap_smul R c _).symm
    rw [hsc, hsc', map_smul, LinearEquiv.apply_symm_apply]

/-- Transport of `Module.End` along an algebra isomorphism of rings. -/
private def endAlgEquivRingCongr {K A B S : Type*} [CommRing K] [Ring A] [Ring B]
    [Algebra K A] [Algebra K B] [AddCommGroup S] [Module K S] [Module B S]
    [IsScalarTower K B S] (e : A ≃ₐ[K] B) :
    let _ : Module A S := Module.compHom S e.toRingHom
    have _ : IsScalarTower K A S := IsScalarTower.of_algebraMap_smul fun c s => by
      change e (algebraMap K A c) • s = c • s
      rw [e.commutes, algebraMap_smul]
    Module.End A S ≃ₐ[K] Module.End B S := by
  let instA : Module A S := Module.compHom S e.toRingHom
  have instT : IsScalarTower K A S := IsScalarTower.of_algebraMap_smul fun c s => by
    change e (algebraMap K A c) • s = c • s
    rw [e.commutes, algebraMap_smul]
  exact
    { toFun := fun f =>
        { toFun := f
          map_add' := f.map_add
          map_smul' := fun b s => by
            have := f.map_smul (e.symm b) s
            change f (e (e.symm b) • s) = e (e.symm b) • f s at this
            rwa [e.apply_symm_apply] at this }
      invFun := fun g =>
        { toFun := g
          map_add' := g.map_add
          map_smul' := fun a s => g.map_smul (e a) s }
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }

/-- The eigenring `E_g = End_{A_π}(M_g)` of a skew polynomial `g` with central left multiple `π`. -/
abbrev CyclicEigenring {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m) (π : F[X])
    (g : SkewRing σ) (hdvd : IsRightDvd g (centralEmbed σ m π)) : Type _ :=
  Module.End (CyclicQuot h π) (CyclicMod h π g hdvd)

/-- Helper: an algebra isomorphic to `M_n(D)` over a division ring `D` has every nonzero element
invertible iff `n = 1` (for `n > 0`). -/
private theorem forall_isUnit_iff_eq_one_of_algEquiv_matrix {K E D : Type*} [CommRing K] [Ring E]
    [Algebra K E] [DivisionRing D] [Algebra K D] {n : ℕ} (hn : 0 < n)
    (e : E ≃ₐ[K] Matrix (Fin n) (Fin n) D) :
    (∀ φ : E, φ ≠ 0 → IsUnit φ) ↔ n = 1 := by
  constructor
  · intro hdiv
    by_contra hne1
    have hge2 : 2 ≤ n := by omega
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let E00 : Matrix (Fin n) (Fin n) D := Matrix.single i0 i0 1
    let E11 : Matrix (Fin n) (Fin n) D := Matrix.single i1 i1 1
    have hE00_ne : E00 ≠ 0 := fun hz => by
      have := congrFun (congrFun hz i0) i0
      simp [E00] at this
    have hE11_ne : E11 ≠ 0 := fun hz => by
      have := congrFun (congrFun hz i1) i1
      simp [E11] at this
    have hprod0 : E00 * E11 = 0 := by
      apply Matrix.ext; intro i j
      rw [Matrix.mul_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      simp only [E00, E11, Matrix.single_apply]
      split_ifs with h1 h2
      · exfalso; have := congrArg Fin.val (h1.2.trans h2.1.symm); simp [i0, i1] at this
      · simp
      · simp
      · simp
    let φ := e.symm E00
    have hφ0 : φ ≠ 0 := fun hz => hE00_ne (by
      have := congrArg e hz
      simpa [φ] using this)
    have hE00u : IsUnit E00 := by
      simpa [φ] using (hdiv φ hφ0).map e.toMonoidHom
    rcases hE00u with ⟨u, hu⟩
    have hE11_0 : E11 = 0 := by
      have := congrArg (fun M => (↑u⁻¹ : Matrix (Fin n) (Fin n) D) * M) hprod0
      rw [← mul_assoc, ← hu, Units.inv_mul, one_mul, mul_zero] at this
      exact this
    exact hE11_ne hE11_0
  · intro hn1 φ hφ0
    let M := e φ
    have hM0 : M ≠ 0 := fun hz => hφ0 (e.injective (hz.trans (map_zero e).symm))
    let z0 : Fin n := ⟨0, by omega⟩
    have h00_ne : M z0 z0 ≠ 0 := by
      intro hz
      apply hM0
      apply Matrix.ext; intro i j
      have hi : i = z0 := Fin.ext (by omega)
      have hj : j = z0 := Fin.ext (by omega)
      rw [hi, hj, hz]; rfl
    have hMu : IsUnit M := by
      refine ⟨⟨M, Matrix.of fun _ _ => (M z0 z0)⁻¹, ?_, ?_⟩, rfl⟩
      · apply Matrix.ext; intro i j
        have hi : i = z0 := Fin.ext (by omega)
        have hj : j = z0 := Fin.ext (by omega)
        rw [hi, hj, Matrix.mul_apply, Finset.sum_eq_single z0]
        · simp [mul_inv_cancel₀ h00_ne]
        · intro k _ hk; exact absurd (Fin.ext (by omega)) hk
        · intro h; exact absurd (Finset.mem_univ _) h
      · apply Matrix.ext; intro i j
        have hi : i = z0 := Fin.ext (by omega)
        have hj : j = z0 := Fin.ext (by omega)
        rw [hi, hj, Matrix.mul_apply, Finset.sum_eq_single z0]
        · simp [inv_mul_cancel₀ h00_ne]
        · intro k _ hk; exact absurd (Fin.ext (by omega)) hk
        · intro h; exact absurd (Finset.mem_univ _) h
    rcases hMu with ⟨u, hu⟩
    exact ⟨Units.map e.symm.toMonoidHom u, by
      apply e.injective
      simpa [M] using hu⟩

end

noncomputable section

universe u v

/-- General Fact 3.1 (degree of irreducible factors, multiplicity, and eigenring isomorphism)
for any cyclic skew polynomial ring `L[x; σ]` with `IsCyclicFixed F σ m` and any nonzero `g`
with irreducible monic bound `π` (`¬ X ∣ π`). -/
theorem fact_degrees_general {F : Type u} {L : Type v} [Field F] [Field L] [Algebra F L]
    {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m)
    {g : SkewRing σ} {π : F[X]} (hg : g ≠ 0) (hπ_eq : monicBound h g = π)
    (hπ : Irreducible π) (hX : ¬ Polynomial.X ∣ π) :
    have : Fact (Irreducible π) := ⟨hπ⟩
    let s := π.natDegree
    let d := cyclicIndex h hπ hX
    let r := m / d
    have hdvd : IsRightDvd g (centralEmbed σ m π) := hπ_eq ▸ monicBound_isRightDvd h g
    0 < s ∧ 0 < d ∧ r * d = m ∧ (s * d) ∣ degX g ∧
    (∀ a p b : SkewRing σ, g = a * p * b → Irreducible p → degX p = s * d) ∧
    (∀ (c : L) (hs : List (SkewRing σ)),
      c ≠ 0 → (∀ p ∈ hs, Irreducible p) → g = OreExtension.C c * hs.prod →
      hs.length * (s * d) = degX g) ∧
    (∃ (D : Type v) (_ : DivisionRing D) (_ : Algebra (AdjoinRoot π) D)
        (_ : Algebra.IsCentral (AdjoinRoot π) D) (_ : FiniteDimensional (AdjoinRoot π) D),
        TauCeti.Algebra.deg (AdjoinRoot π) D = d ∧
        Nonempty (CyclicQuot h π ≃ₐ[AdjoinRoot π] Matrix (Fin r) (Fin r) D) ∧
        Nonempty (CyclicEigenring h π g hdvd ≃ₐ[AdjoinRoot π]
          Matrix (Fin (degX g / (s * d))) (Fin (degX g / (s * d))) Dᵐᵒᵖ)) ∧
    (Irreducible g ↔ degX g = s * d) ∧
    (Irreducible g ↔
      ∀ φ : CyclicEigenring h π g hdvd, φ ≠ 0 → IsUnit φ) := by
  have : Fact (Irreducible π) := ⟨hπ⟩
  have hsimpleA : IsSimpleRing (CyclicQuot h π) := isSimpleRing_cyclicQuot h hπ hX
  have hcentA : Algebra.IsCentral (AdjoinRoot π) (CyclicQuot h π) :=
    isCentral_cyclicQuot h hπ hX
  have hfinA : FiniteDimensional (AdjoinRoot π) (CyclicQuot h π) :=
    finiteDimensional_cyclicQuot h hπ
  have hdegA : TauCeti.Algebra.deg (AdjoinRoot π) (CyclicQuot h π) = m :=
    deg_cyclicQuot h hπ
  let Fπ := AdjoinRoot π
  let A := CyclicQuot h π
  let s := π.natDegree
  have hd_def : cyclicIndex h hπ hX = TauCeti.Algebra.index Fπ A := cyclicIndex_eq h hπ hX
  let d := cyclicIndex h hπ hX
  have hs_pos : 0 < s := by
    by_contra h0
    have hdeg0 : π.natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0 : π.coeff 0 ≠ 0 := fun hz => hπ.ne_zero (by rw [hC, hz, map_zero])
    exact hπ.not_isUnit (by rw [hC]; exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ hc0))
  have hd_pos : 0 < d := by
    rw [show d = TauCeti.Algebra.index Fπ A from hd_def]
    exact TauCeti.Algebra.index_pos Fπ A
  obtain ⟨r', hr'nz, D, hDdiv, hDalg, hDcent, hDfin, _, ⟨eA⟩⟩ :=
    IsSimpleRing.exists_algEquiv_matrix_centralDivisionRing Fπ A
  have hd_eq : d = TauCeti.Algebra.deg Fπ D := by
    rw [show d = TauCeti.Algebra.index Fπ A from hd_def]
    exact TauCeti.Algebra.index_eq_deg_of_algEquiv_matrix eA
  have hrm : m = r' * d := by
    rw [← hdegA, show d = TauCeti.Algebra.index Fπ A from hd_def]
    exact TauCeti.Algebra.deg_eq_mul_index_of_algEquiv_matrix eA
  have hr'_eq : m / d = r' := by
    rw [hrm, Nat.mul_div_cancel _ hd_pos]
  let r := m / d
  have hr_eq : r = r' := hr'_eq
  have hr_mul : r * d = m := by rw [hr_eq, ← hrm]
  have hr_nz : NeZero r := hr_eq.symm ▸ hr'nz
  let eA' : A ≃ₐ[Fπ] Matrix (Fin r) (Fin r) D :=
    eA.trans (Matrix.reindexAlgEquiv Fπ D (finCongr hr_eq.symm))
  let instModA : Module A (Fin r → D) := Module.compHom (Fin r → D) eA'.toRingHom
  have hS_tower : IsScalarTower Fπ A (Fin r → D) :=
    IsScalarTower.of_algebraMap_smul fun c v => by
      change eA' (algebraMap Fπ A c) *ᵥ v = c • v
      rw [eA'.commutes, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
  let instModF : Module F (Fin r → D) := Module.compHom (Fin r → D) (algebraMap F Fπ)
  have hS_towerF : IsScalarTower F Fπ (Fin r → D) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Nonempty (Fin r) := ⟨0⟩
  have hS_simple_mat : IsSimpleModule (Matrix (Fin r) (Fin r) D) (Fin r → D) :=
    TauCeti.Matrix.isSimpleModule_pi
  have hS_simple : IsSimpleModule A (Fin r → D) := by
    have hntSub : Nontrivial (Submodule A (Fin r → D)) :=
      ⟨⟨⊤, ⊥, fun heq => by
        have : (fun _ : Fin r => (1 : D)) = 0 := by
          have hm : (fun _ : Fin r => (1 : D)) ∈ (⊥ : Submodule A (Fin r → D)) := by
            rw [← heq]; trivial
          simpa using hm
        exact one_ne_zero (congrFun this ⟨0, Nat.pos_of_ne_zero hr_nz.out⟩)⟩⟩
    have hord : IsSimpleOrder (Submodule A (Fin r → D)) := by
      refine ⟨fun N => ?_⟩
      let N' : Submodule (Matrix (Fin r) (Fin r) D) (Fin r → D) :=
        { carrier := N
          add_mem' := N.add_mem
          zero_mem' := N.zero_mem
          smul_mem' := fun M v hv => by
            have := N.smul_mem (eA'.symm M) hv
            change eA' (eA'.symm M) *ᵥ v ∈ N at this
            rwa [eA'.apply_symm_apply] at this }
      rcases eq_bot_or_eq_top N' with hbot | htop
      · left; ext v; exact SetLike.ext_iff.mp hbot v
      · right; ext v; exact SetLike.ext_iff.mp htop v
    exact ⟨⟩
  have hD_finrank : Module.finrank Fπ D = d ^ 2 := by
    rw [hd_eq, TauCeti.Algebra.deg_sq]
  have hS_finrank_Fπ : Module.finrank Fπ (Fin r → D) = m * d := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hD_finrank]
    calc r * d ^ 2 = (r * d) * d := by ring
      _ = m * d := by rw [hr_mul]
  have hfinFπ_F : FiniteDimensional F Fπ := (AdjoinRoot.powerBasis hπ.ne_zero).finite
  have hFπ_finrank : Module.finrank F Fπ = s := by
    rw [(AdjoinRoot.powerBasis hπ.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
  have hS_finFπ : FiniteDimensional Fπ (Fin r → D) := inferInstance
  have hS_finF : FiniteDimensional F (Fin r → D) := Module.Finite.trans Fπ (Fin r → D)
  have hS_finrank_F : Module.finrank F (Fin r → D) = m * (s * d) := by
    have hmul := Module.finrank_mul_finrank F Fπ (Fin r → D)
    rw [hFπ_finrank, hS_finrank_Fπ] at hmul
    calc Module.finrank F (Fin r → D) = s * (m * d) := hmul.symm
      _ = m * (s * d) := by ring
  have hdecomp : ∀ (M : Type _) [AddCommGroup M] [Module F M] [Module Fπ M] [Module A M]
      [IsScalarTower F Fπ M] [IsScalarTower Fπ A M] [IsScalarTower F A M] [FiniteDimensional F M],
      ∃ ℓ : ℕ, Module.finrank F M = ℓ * (m * (s * d)) ∧
        Nonempty (M ≃ₗ[A] (Fin ℓ → (Fin r → D))) := by
    intro M _ _ _ _ _ _ _ _
    have hArt : IsArtinianRing A := IsArtinianRing.of_finite Fπ A
    have hSS : IsSemisimpleModule A M := inferInstance
    have hfinM_Fπ : FiniteDimensional Fπ M := Module.Finite.of_restrictScalars_finite F Fπ M
    have hfinM_A : Module.Finite A M := Module.Finite.of_restrictScalars_finite Fπ A M
    obtain ⟨ℓ, qs, hmax, ⟨eM⟩⟩ := IsSemisimpleModule.exists_linearEquiv_pi_quotient (R := A) M
    have hsimp_q : ∀ i : Fin ℓ, IsSimpleModule A (A ⧸ qs i) := fun i =>
      isSimpleModule_iff_quot_maximal.mpr ⟨qs i, hmax i, ⟨LinearEquiv.refl _ _⟩⟩
    have hiso_q : ∀ i : Fin ℓ, Nonempty ((A ⧸ qs i) ≃ₗ[A] (Fin r → D)) := fun i => by
      have hss_i := hsimp_q i
      have hiso_S : IsIsotypicOfType A (A ⧸ qs i) (Fin r → D) :=
        IsIsotypicOfType.of_isSimpleRing (R := A) (Fin r → D) (A ⧸ qs i)
      by_contra hne
      have hid0 : (LinearMap.id : (A ⧸ qs i) →ₗ[A] (A ⧸ qs i)) = 0 :=
        hiso_S.linearMap_eq_zero hne LinearMap.id
      have h10 : (Submodule.Quotient.mk (1 : A) : A ⧸ qs i) ≠ 0 := by
        intro hz
        have h1mem : (1 : A) ∈ qs i := (Submodule.Quotient.mk_eq_zero (qs i)).mp hz
        exact (hmax i).ne_top (Ideal.eq_top_of_isUnit_mem (qs i) h1mem isUnit_one)
      exact h10 (by simpa using LinearMap.congr_fun hid0 (Submodule.Quotient.mk (1 : A)))
    let eqPi : (∀ i : Fin ℓ, A ⧸ qs i) ≃ₗ[A] (Fin ℓ → (Fin r → D)) :=
      LinearEquiv.piCongrRight fun i => (hiso_q i).some
    let eAll : M ≃ₗ[A] (Fin ℓ → (Fin r → D)) := eM.trans eqPi
    have hF_equiv : M ≃ₗ[F] (Fin ℓ → (Fin r → D)) :=
      { toFun := eAll
        invFun := eAll.symm
        left_inv := eAll.left_inv
        right_inv := eAll.right_inv
        map_add' := eAll.map_add
        map_smul' := fun c x => by
          have h1 : c • x = algebraMap F A c • x := (IsScalarTower.algebraMap_smul A c x).symm
          have h2 : c • eAll x = algebraMap F A c • eAll x := by
            funext i
            change c • (eAll x i) = algebraMap F A c • (eAll x i)
            rw [IsScalarTower.algebraMap_apply F Fπ A, IsScalarTower.algebraMap_smul]
            rfl
          rw [RingHom.id_apply, h1, h2, eAll.map_smul] }
    refine ⟨ℓ, ?_, ⟨eAll⟩⟩
    rw [hF_equiv.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, hS_finrank_F]
  have hdvd : IsRightDvd g (centralEmbed σ m π) := hπ_eq ▸ monicBound_isRightDvd h g
  have hfinMg : FiniteDimensional F (CyclicMod h π g hdvd) := finiteDimensional_cyclicMod_F hg
  obtain ⟨ℓ, hℓ_dim, ⟨eMg⟩⟩ := hdecomp (CyclicMod h π g hdvd)
  rw [finrank_cyclicMod_F hg] at hℓ_dim
  have hdeg_g : degX g = ℓ * (s * d) := by
    have : m * degX g = m * (ℓ * (s * d)) := by rw [hℓ_dim]; ring
    exact Nat.eq_of_mul_eq_mul_left h.pos this
  have hsd_dvd : (s * d) ∣ degX g := ⟨ℓ, by rw [hdeg_g, mul_comm]⟩
  have hℓ_eq : degX g / (s * d) = ℓ := by
    rw [hdeg_g, Nat.mul_div_cancel _ (Nat.mul_pos hs_pos hd_pos)]
  have hirr_deg : ∀ a p b : SkewRing σ, g = a * p * b → Irreducible p → degX p = s * d := by
    intro a p b heq hp_irr
    have hp0 : p ≠ 0 := hp_irr.ne_zero
    have hp_pos : 0 < degX p := (irreducible_iff_no_proper_rightDvd.mp hp_irr).1
    have hp_bound : monicBound h p = π :=
      monicBound_eq_of_factor_of_irreducible_bound h hg hπ_eq hπ heq hp_pos
    have hp_dvd : IsRightDvd p (centralEmbed σ m π) := hp_bound ▸ monicBound_isRightDvd h p
    have hfinMp : FiniteDimensional F (CyclicMod h π p hp_dvd) := finiteDimensional_cyclicMod_F hp0
    obtain ⟨ℓp, hℓp_dim, ⟨eMp⟩⟩ := hdecomp (CyclicMod h π p hp_dvd)
    rw [finrank_cyclicMod_F hp0] at hℓp_dim
    have hdeg_p : degX p = ℓp * (s * d) := by
      have : m * degX p = m * (ℓp * (s * d)) := by rw [hℓp_dim]; ring
      exact Nat.eq_of_mul_eq_mul_left h.pos this
    have hMp_simp : IsSimpleModule A (CyclicMod h π p hp_dvd) :=
      (isSimpleModule_cyclicMod_iff_irreducible hp0).mpr hp_irr
    have hpi_simp : IsSimpleModule A (Fin ℓp → (Fin r → D)) :=
      eMp.isSimpleModule_iff.mp hMp_simp
    have hℓp_eq1 : ℓp = 1 := by
      by_contra hne1
      by_cases h0 : ℓp = 0
      · subst h0
        have htop_eq : (⊤ : Submodule A (Fin 0 → (Fin r → D))) = ⊥ := by
          ext v; simp [Subsingleton.elim v 0]
        exact top_ne_bot htop_eq
      · have hge2 : 2 ≤ ℓp := by omega
        let i₀ : Fin ℓp := ⟨0, by omega⟩
        let i₁ : Fin ℓp := ⟨1, by omega⟩
        let N : Submodule A (Fin ℓp → (Fin r → D)) :=
          LinearMap.range (LinearMap.single A (fun _ : Fin ℓp => (Fin r → D)) i₀)
        rcases eq_bot_or_eq_top N with hbot | htop
        · have hne0 : (fun _ : Fin r => (1 : D)) ≠ 0 := by
            intro hz
            have := congrFun hz ⟨0, Nat.pos_of_ne_zero hr_nz.out⟩
            exact one_ne_zero this
          have hmem : LinearMap.single A (fun _ : Fin ℓp => (Fin r → D)) i₀
              (fun _ => (1 : D)) ∈ N := ⟨_, rfl⟩
          rw [hbot, Submodule.mem_bot] at hmem
          have h0 : (fun _ : Fin r => (1 : D)) = 0 := by
            have := congrFun hmem i₀
            simpa using this
          exact hne0 h0
        · have hmem : LinearMap.single A (fun _ : Fin ℓp => (Fin r → D)) i₁
              (fun _ => (1 : D)) ∈ N := by rw [htop]; trivial
          rcases hmem with ⟨v, hv⟩
          have hne01 : i₁ ≠ i₀ := by
            intro heq; have := congrArg Fin.val heq; simp [i₀, i₁] at this
          have h1 : (0 : Fin r → D) = fun _ => (1 : D) := by
            have := congrFun hv i₁
            simpa [hne01] using this
          have := congrFun h1 ⟨0, Nat.pos_of_ne_zero hr_nz.out⟩
          exact zero_ne_one this
    rw [hdeg_p, hℓp_eq1, one_mul]
  have hfact_len : ∀ (c : L) (hs : List (SkewRing σ)),
      c ≠ 0 → (∀ p ∈ hs, Irreducible p) → g = OreExtension.C c * hs.prod →
      hs.length * (s * d) = degX g := by
    intro c hs hc hall heq
    have hdeg_prod : ∀ (l : List (SkewRing σ)) (a b : SkewRing σ),
        g = a * l.prod * b → (∀ p ∈ l, Irreducible p) → degX l.prod = l.length * (s * d) := by
      intro l
      induction l with
      | nil => intro _ _ _ _; simp
      | cons p t ih =>
        intro a b hgab hall'
        have hp_irr : Irreducible p := hall' p (List.mem_cons_self ..)
        have ht_irr : ∀ q ∈ t, Irreducible q := fun q hq => hall' q (List.mem_cons_of_mem p hq)
        have hgab' : g = a * p * (t.prod * b) := by
          rw [hgab, List.prod_cons]; simp only [mul_assoc]
        have hp_deg := hirr_deg a p (t.prod * b) hgab' hp_irr
        have hgab'' : g = (a * p) * t.prod * b := by
          rw [hgab, List.prod_cons]; simp only [mul_assoc]
        have ht_deg := ih (a * p) b hgab'' ht_irr
        have ht0 : t.prod ≠ 0 := by
          intro hz
          rw [hz, mul_zero, zero_mul] at hgab''
          exact hg hgab''
        rw [List.prod_cons, degX_mul hp_irr.ne_zero ht0, hp_deg, ht_deg, List.length_cons]
        ring
    have hprod0 : hs.prod ≠ 0 := by
      intro hz; rw [hz, mul_zero] at heq; exact hg heq
    have hdeg_g' : degX g = degX hs.prod := by
      have hCc : (OreExtension.C c : SkewRing σ) ≠ 0 := by
        intro hz
        have h0 : c = 0 := by
          have := congrArg (fun p : SkewRing σ => p.coeff 0) hz
          simpa [OreExtension.coeff_C] using this
        exact hc h0
      rw [heq, degX_mul hCc hprod0, degX_C, zero_add]
    rw [hdeg_g', hdeg_prod hs (OreExtension.C c) 1 (by simpa using heq) hall]
  have hEndS : Nonempty (Module.End A (Fin r → D) ≃ₐ[Fπ] Dᵐᵒᵖ) := by
    let e1 : Module.End A (Fin r → D) ≃ₐ[Fπ] Module.End (Matrix (Fin r) (Fin r) D) (Fin r → D) :=
      endAlgEquivRingCongr eA'
    let e2 : Dᵐᵒᵖ ≃ₐ[Fπ] Module.End (Matrix (Fin r) (Fin r) D) (Fin r → D) :=
      TauCeti.Matrix.mulOppositeAlgEquivEnd (Fin r) D Fπ
    exact ⟨e1.trans e2.symm⟩
  let eEnd_ℓ : Module.End A (CyclicMod h π g hdvd) ≃ₐ[Fπ] Matrix (Fin ℓ) (Fin ℓ) Dᵐᵒᵖ :=
    ((endAlgEquivCongr eMg).trans (endPiAlgEquivMatrix ℓ)).trans (AlgEquiv.mapMatrix hEndS.some)
  let eEnd : Module.End A (CyclicMod h π g hdvd) ≃ₐ[Fπ]
      Matrix (Fin (degX g / (s * d))) (Fin (degX g / (s * d))) Dᵐᵒᵖ :=
    eEnd_ℓ.trans (Matrix.reindexAlgEquiv Fπ Dᵐᵒᵖ (finCongr hℓ_eq.symm))
  have hirr_iff_deg : Irreducible g ↔ degX g = s * d := by
    constructor
    · intro hg_irr
      exact hirr_deg 1 g 1 (by simp) hg_irr
    · intro hdeg1
      have hℓ1 : ℓ = 1 :=
        Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hs_pos hd_pos) (by rw [← hdeg_g, hdeg1, one_mul])
      subst hℓ1
      have h1_equiv : (Fin 1 → (Fin r → D)) ≃ₗ[A] (Fin r → D) :=
        { toFun := fun v => v 0
          invFun := fun s _ => s
          left_inv := fun v => by ext i; fin_cases i; rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact (isSimpleModule_cyclicMod_iff_irreducible (h := h) (π := π) (hdvd := hdvd) hg).mp
        ((eMg.trans h1_equiv).isSimpleModule_iff.mpr hS_simple)
  have hirr_iff_div : Irreducible g ↔
      ∀ φ : Module.End A (CyclicMod h π g hdvd), φ ≠ 0 → IsUnit φ := by
    have hℓ_pos : 0 < ℓ := by
      by_contra h0
      have hℓ0 : ℓ = 0 := by omega
      have hdg0 : degX g = 0 := by rw [hdeg_g, hℓ0, zero_mul]
      have h1 := (monicBound_eq_one_iff h hg).mpr hdg0
      rw [hπ_eq] at h1
      exact hπ.not_isUnit (h1 ▸ isUnit_one)
    rw [hirr_iff_deg, forall_isUnit_iff_eq_one_of_algEquiv_matrix hℓ_pos eEnd_ℓ]
    have hsd_pos : 0 < s * d := Nat.mul_pos hs_pos hd_pos
    constructor
    · intro hdeg1
      exact Nat.eq_of_mul_eq_mul_right hsd_pos (by rw [← hdeg_g, hdeg1, one_mul])
    · intro h1; rw [hdeg_g, h1, one_mul]
  exact ⟨hs_pos, hd_pos, hr_mul, hsd_dvd, hirr_deg, hfact_len,
    ⟨D, hDdiv, hDalg, hDcent, hDfin, hd_eq.symm, ⟨eA'⟩, ⟨eEnd⟩⟩, hirr_iff_deg, hirr_iff_div⟩

end

noncomputable section

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- Index-aware irreducibility test: if `g ≠ 0` has irreducible monic bound `π` (`¬ X ∣ π`) and
`deg_x(g) = deg(π) * cyclicIndex(A_π)`, then `g` is irreducible. -/
theorem irreducible_of_degX_eq_mul_index {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m)
    {g : SkewRing σ} {π : F[X]} (hg : g ≠ 0) (hπ_eq : monicBound h g = π)
    (hπ : Irreducible π) (hX : ¬ Polynomial.X ∣ π)
    (hdeg : degX g = π.natDegree * cyclicIndex h hπ hX) :
    Irreducible g :=
  (fact_degrees_general h hg hπ_eq hπ hX).2.2.2.2.2.2.2.1.mpr hdeg

/-- General Corollary 3.2 (maximal-bound-degree irreducibility criterion): if `g` is monic with
irreducible monic bound `π` (`¬ X ∣ π`) and `deg_x(centralEmbed σ m π) = m * deg_x(g)`
(equivalently `deg(π) = deg_x(g)`), then `g` is irreducible. -/
theorem cor_maxdeg_general {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m)
    {g : SkewRing σ} {π : F[X]} (hg : IsMonic g) (hπ_eq : monicBound h g = π)
    (hπ : Irreducible π) (hX : ¬ Polynomial.X ∣ π)
    (hdeg : degX (centralEmbed σ m π) = m * degX g) :
    Irreducible g := by
  have hfact := fact_degrees_general h hg.ne_zero hπ_eq hπ hX
  have hs_pos : 0 < π.natDegree := hfact.1
  have hdvd : π.natDegree * cyclicIndex h hπ hX ∣ degX g := hfact.2.2.2.1
  rw [degX_centralEmbed h.pos] at hdeg
  have hdg : degX g = π.natDegree := (Nat.eq_of_mul_eq_mul_left h.pos hdeg).symm
  rw [hdg] at hdvd
  rcases hdvd with ⟨k, hk⟩
  have hd1 : cyclicIndex h hπ hX = 1 := by
    have : π.natDegree * (cyclicIndex h hπ hX * k) = π.natDegree * 1 := by linarith
    have hmul1 := Nat.eq_of_mul_eq_mul_left hs_pos this
    exact Nat.eq_one_of_mul_eq_one_right hmul1
  exact hfact.2.2.2.2.2.2.2.1.mpr (by rw [hdg, hd1, mul_one])

/-- Splitting via a nontrivial idempotent in the eigenring `End_{A_π}(M_g)`: if `φ ∈ End_{A_π}(M_g)`
is a nontrivial idempotent (`φ * φ = φ`, `φ ≠ 0`, `φ ≠ 1`) and `b ∈ L[x; σ]` represents `φ(1̄)`,
then `h = gcrd(b, g)` is a monic proper right divisor of `g`. -/
theorem proper_rightDvd_of_nontrivial_idempotent {σ : L ≃ₐ[F] L} {m : ℕ}
    (h : IsCyclicFixed F σ m) {g : SkewRing σ} {π : F[X]}
    {hdvd : IsRightDvd g (centralEmbed σ m π)} (hg : g ≠ 0)
    (φ : Module.End (CyclicQuot h π) (CyclicMod h π g hdvd))
    (hidem : φ * φ = φ) (hφ0 : φ ≠ 0) (hφ1 : φ ≠ 1)
    {b : SkewRing σ} (hb : φ (CyclicMod.of 1) = CyclicMod.of b) :
    IsMonic (gcrd b g) ∧ IsRightDvd (gcrd b g) g ∧
      0 < degX (gcrd b g) ∧ degX (gcrd b g) < degX g := by
  have hM : IsMonic (gcrd b g) := gcrd_isMonic (Or.inr hg)
  have hdvd_g : IsRightDvd (gcrd b g) g := gcrd_isRightDvd_right b g
  have hlt : degX (gcrd b g) < degX g := by
    have hle := degX_le_of_isRightDvd hdvd_g hg
    by_contra hge
    have heq : degX (gcrd b g) = degX g := by omega
    have hg_dvd_b : IsRightDvd g b := by
      rcases isRightDvd_iff.mp hdvd_g with ⟨q, hq⟩
      have hq0 : q ≠ 0 := by intro hz; rw [hz, zero_mul] at hq; exact hg hq
      have hqdeg : degX q = 0 := by
        have := degX_mul hq0 hM.ne_zero
        rw [← hq, heq] at this; omega
      rcases isUnit_iff_degX_eq_zero.mpr ⟨hq0, hqdeg⟩ with ⟨u, rfl⟩
      have hgd : IsRightDvd g (gcrd b g) :=
        isRightDvd_iff.mpr ⟨(↑u⁻¹ : SkewRing σ), by
          calc gcrd b g = 1 * gcrd b g := (one_mul _).symm
            _ = ((↑u⁻¹ : SkewRing σ) * (u : SkewRing σ)) * gcrd b g := by rw [Units.inv_mul]
            _ = (↑u⁻¹ : SkewRing σ) * ((u : SkewRing σ) * gcrd b g) := mul_assoc _ _ _
            _ = (↑u⁻¹ : SkewRing σ) * g := by rw [← hq]⟩
      exact isRightDvd_trans hgd (gcrd_isRightDvd_left b g)
    apply hφ0
    apply LinearMap.ext; intro x
    rcases CyclicMod.of_surjective x with ⟨r, rfl⟩
    rw [← mul_one r, ← CyclicMod.smul_of, map_smul, hb,
      (CyclicMod.of_eq_zero_iff b).mpr hg_dvd_b, smul_zero, LinearMap.zero_apply]
  have hpos : 0 < degX (gcrd b g) := by
    by_contra h0
    have hdeg0 : degX (gcrd b g) = 0 := by omega
    have h1 : gcrd b g = 1 :=
      eq_one_of_isMonic_of_degX_eq_zero hM hdeg0
    rcases exists_leftBezout b g with ⟨u, v, huv⟩
    rw [h1] at huv
    have hφ_mk : ∀ r : SkewRing σ,
        φ (CyclicMod.of (h := h) (π := π) (g := g) (hdvd := hdvd) r) = CyclicMod.of (r * b) := by
      intro r
      conv_lhs => rw [← mul_one r]
      rw [← CyclicMod.smul_of, map_smul, hb, CyclicMod.smul_of]
    have hφ1_eq : φ (CyclicMod.of (h := h) (π := π) (g := g) (hdvd := hdvd) 1) =
        CyclicMod.of 1 := by
      have hφu : φ (CyclicMod.of (h := h) (π := π) (g := g) (hdvd := hdvd) u) =
          CyclicMod.of 1 := by
        rw [hφ_mk u]
        have hsub : u * b - 1 = (-v) * g := by
          calc u * b - 1 = u * b - (u * b + v * g) := by rw [huv]
            _ = (-v) * g := by rw [neg_mul]; abel
        have h0' : CyclicMod.of (h := h) (π := π) (g := g) (hdvd := hdvd) (u * b - 1) = 0 :=
          (CyclicMod.of_eq_zero_iff _).mpr (isRightDvd_iff.mpr ⟨-v, hsub⟩)
        rw [CyclicMod.of_sub, sub_eq_zero] at h0'
        exact h0'
      have := congrArg (fun f => f (CyclicMod.of (h := h) (π := π) (g := g) (hdvd := hdvd) u))
        hidem
      simp only [mul_apply_eq_comp, hφu] at this
      exact this
    apply hφ1
    apply LinearMap.ext; intro x
    rcases CyclicMod.of_surjective x with ⟨r, rfl⟩
    rw [← mul_one r, ← CyclicMod.smul_of, map_smul, hφ1_eq, one_apply_eq_self]
  exact ⟨hM, hdvd_g, hpos, hlt⟩

/-- Over a field where `cyclicIndex = 1` (e.g. a finite field or a `C_1` field), every
irreducible skew polynomial of monic bound `π` (`¬ X ∣ π`) has degree `deg(π)`. -/
theorem degX_eq_natDegree_of_index_eq_one {σ : L ≃ₐ[F] L} {m : ℕ} (h : IsCyclicFixed F σ m)
    {g : SkewRing σ} {π : F[X]} (hg : Irreducible g) (hπ_eq : monicBound h g = π)
    (hπ : Irreducible π) (hX : ¬ Polynomial.X ∣ π)
    (hidx : cyclicIndex h hπ hX = 1) :
    degX g = π.natDegree := by
  have h1 := (fact_degrees_general h hg.ne_zero hπ_eq hπ hX).2.2.2.2.2.2.2.1.mp hg
  rw [hidx, mul_one] at h1
  exact h1

end

end EigenringAndFact31

end Papers.arxiv_2607_02751
