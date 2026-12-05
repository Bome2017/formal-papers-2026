module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Muñoz-Lahoz,
   "The Banach lattice Lean library", arXiv:2608.07388 (2026-08-20),
   https://arxiv.org/abs/2608.07388. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Normed.BanachLattice.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Lattice
public import Papers.arxiv_2608_07388.ConstantDiagonal

/-!
# Non-Representable Banach Lattice Algebras

Formalization of Banach lattice algebras, the regular operator space `\mathcal{L}_r(X)`, its
Dedekind complete Riesz–Kantorovich lattice structure, and non-representability from Section 2.2
(`\label{sec:wickstead}`, lines 354–382) of David Muñoz-Lahoz, *The Banach lattice Lean library*
(`arXiv:2608.07388`, 2026-08-20).

## Main declarations

- `BanachLattice.IsBanachLatticeAlgebra`, `BanachLattice.isBanachLatticeAlgebra_iff`,
  `BanachLattice.RegularOperator`, `BanachLattice.RegularOperator.kantorovichPosOp`,
  `BanachLattice.RegularOperator.instLattice`,
  `BanachLattice.RegularOperator.instConditionallyCompleteLattice`,
  `BanachLattice.RegularOperator.posPart_apply_of_nonneg`,
  `BanachLattice.non_representable`: Banach lattice algebras, the regular operator space
  `\mathcal{L}_r(X)`, its Dedekind complete Riesz–Kantorovich lattice structure, and
  non-representability in `\mathcal{L}_r(X)`.
- `BanachLattice.witness_hasConstantDiagonal_finTwo_half`,
  `BanachLattice.witness_isBanachLatticeAlgebra_examples`,
  `BanachLattice.witness_regularOperator_finTwo`: non-vacuity and nontriviality witnesses.

## Source correspondence

- `main.tex` (`arXiv:2608.07388`), Section 2.2
  (`\label{sec:wickstead}`, lines 354–382):
  - `BanachLatticeAlgebra` (L356): `BanachLattice.IsBanachLatticeAlgebra`.
  - `non_representable` (Proposition, L369–382): `BanachLattice.non_representable`.
-/

@[expose] public section

open Filter Set Topology
open scoped Pointwise

namespace Papers.arxiv_2608_07388

open scoped Papers.arxiv_2608_07388.ContinuousMap

namespace BanachLattice

/-! ### 3. Banach Lattice Algebras, `\mathcal{L}_r(X)`, and Non-Representability -/

section BanachLatticeAlgebras

/-- A *Banach lattice algebra* is a real Banach lattice equipped with a (not necessarily unital)
Banach algebra multiplication under which products of nonnegative elements are nonnegative. -/
class IsBanachLatticeAlgebra (A : Type*) [NonUnitalNormedRing A] [NormedSpace ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [Lattice A]
    [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [HasSolidNorm A] : Prop where
  /-- Products of nonnegative elements are nonnegative. -/
  mul_nonneg : ∀ ⦃a b : A⦄, 0 ≤ a → 0 ≤ b → 0 ≤ a * b

/-- Characterization unfolding `BanachLattice.IsBanachLatticeAlgebra`. -/
@[simp, grind =]
theorem isBanachLatticeAlgebra_iff (A : Type*) [NonUnitalNormedRing A] [NormedSpace ℝ A]
    [IsScalarTower ℝ A A] [SMulCommClass ℝ A A] [CompleteSpace A] [Lattice A]
    [IsOrderedAddMonoid A] [PosSMulMono ℝ A] [HasSolidNorm A] :
    IsBanachLatticeAlgebra A ↔ ∀ ⦃a b : A⦄, 0 ≤ a → 0 ≤ b → 0 ≤ a * b :=
  ⟨fun h ↦ h.mul_nonneg, fun h ↦ ⟨h⟩⟩

/-- `ℝ` is a Banach lattice algebra. -/
instance instIsBanachLatticeAlgebraReal : IsBanachLatticeAlgebra ℝ where
  mul_nonneg _ _ ha hb := _root_.mul_nonneg ha hb

/-- Finite coordinatewise product `ι → ℝ` with sup norm is a Banach lattice algebra. -/
instance instIsBanachLatticeAlgebraPi {ι : Type*} [Fintype ι] :
    IsBanachLatticeAlgebra (ι → ℝ) where
  mul_nonneg _ _ ha hb i := _root_.mul_nonneg (ha i) (hb i)


/-- `C(K, ℝ)` for a compact space `K` is a Banach lattice algebra. -/
instance instIsBanachLatticeAlgebraContinuousMap {K : Type*} [TopologicalSpace K]
    [CompactSpace K] : IsBanachLatticeAlgebra C(K, ℝ) where
  mul_nonneg _ _ ha hb s := _root_.mul_nonneg (ha s) (hb s)

end BanachLatticeAlgebras

/-! ### 4. Regular Operators `\mathcal{L}_r(X)` and Riesz–Kantorovich Lattice -/

/-- The space `\mathcal{L}_r(X)` of regular `ℝ`-linear operators on a real vector lattice `X`,
consisting of linear operators expressible as the difference of two positive linear operators. -/
def RegularOperator (X : Type*) [AddCommGroup X] [Lattice X] [Module ℝ X] : Type _ :=
  {T : X →ₗ[ℝ] X // ∃ T₁ T₂ : X →ₗ[ℝ] X,
    (∀ x : X, 0 ≤ x → 0 ≤ T₁ x) ∧ (∀ x : X, 0 ≤ x → 0 ≤ T₂ x) ∧ T = T₁ - T₂}

/-- Definitional unfolding of `BanachLattice.RegularOperator`. -/
theorem regularOperator_def (X : Type*) [AddCommGroup X] [Lattice X] [Module ℝ X] :
    RegularOperator X = {T : X →ₗ[ℝ] X // ∃ T₁ T₂ : X →ₗ[ℝ] X,
      (∀ x : X, 0 ≤ x → 0 ≤ T₁ x) ∧ (∀ x : X, 0 ≤ x → 0 ≤ T₂ x) ∧ T = T₁ - T₂} :=
  rfl

namespace RegularOperator

section Basic

variable {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]

/-- Coercion of a regular operator to its underlying map `X → X`. -/
instance instFunLike : FunLike (RegularOperator X) X X where
  coe T := T.1; coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

/-- `ℝ`-linear map class instance on `RegularOperator X`. -/
instance instLinearMapClass : LinearMapClass (RegularOperator X) ℝ X X where
  map_add T := T.1.map_add'; map_smulₛₗ T := T.1.map_smul'

/-- Extensionality for regular operators via pointwise evaluation. -/
@[ext] theorem ext {S T : RegularOperator X} (h : ∀ x : X, S x = T x) : S = T :=
  DFunLike.ext S T h

/-- The underlying `ℝ`-linear endomorphism of a regular operator. -/
def toLinearMap (T : RegularOperator X) : X →ₗ[ℝ] X := T.1

@[simp, grind =] lemma coe_toLinearMap (T : RegularOperator X) : ⇑T.toLinearMap = T := rfl
@[simp, grind =] lemma toLinearMap_inj {S T : RegularOperator X} :
    S.toLinearMap = T.toLinearMap ↔ S = T :=
  ⟨fun h ↦ Subtype.ext h, congr_arg toLinearMap⟩

/-- Zero regular operator. -/
instance instZero : Zero (RegularOperator X) :=
  ⟨⟨0, 0, 0, fun _ _ ↦ le_rfl, fun _ _ ↦ le_rfl, (sub_zero 0).symm⟩⟩

@[simp, grind =] lemma zero_apply (x : X) : (0 : RegularOperator X) x = 0 := rfl
@[simp, grind =] lemma toLinearMap_zero : (0 : RegularOperator X).toLinearMap = 0 := rfl

/-- Negation of a regular operator. -/
instance instNeg : Neg (RegularOperator X) :=
  ⟨fun T ↦ ⟨-T.1, let ⟨T₁, T₂, h₁, h₂, h⟩ := T.2; ⟨T₂, T₁, h₂, h₁, by rw [h, neg_sub]⟩⟩⟩

@[simp, grind =] lemma neg_apply (T : RegularOperator X) (x : X) : (-T) x = -T x := rfl
@[simp, grind =] lemma toLinearMap_neg (T : RegularOperator X) :
    (-T).toLinearMap = -T.toLinearMap := rfl

section RingOps

variable [IsOrderedAddMonoid X]

/-- Pointwise addition of regular operators. -/
instance instAdd : Add (RegularOperator X) := ⟨fun S T ↦ ⟨S.1 + T.1,
  let ⟨S₁, S₂, hS₁, hS₂, hS⟩ := S.2; let ⟨T₁, T₂, hT₁, hT₂, hT⟩ := T.2
  ⟨S₁ + T₁, S₂ + T₂, fun _ hx ↦ add_nonneg (hS₁ _ hx) (hT₁ _ hx),
    fun _ hx ↦ add_nonneg (hS₂ _ hx) (hT₂ _ hx), by rw [hS, hT]; abel⟩⟩⟩

/-- Pointwise subtraction of regular operators. -/
instance instSub : Sub (RegularOperator X) := ⟨fun S T ↦ ⟨S.1 - T.1,
  let ⟨S₁, S₂, hS₁, hS₂, hS⟩ := S.2; let ⟨T₁, T₂, hT₁, hT₂, hT⟩ := T.2
  ⟨S₁ + T₂, S₂ + T₁, fun _ hx ↦ add_nonneg (hS₁ _ hx) (hT₂ _ hx),
    fun _ hx ↦ add_nonneg (hS₂ _ hx) (hT₁ _ hx), by rw [hS, hT]; abel⟩⟩⟩

/-- Composition multiplication of regular operators. -/
instance instMul : Mul (RegularOperator X) := ⟨fun S T ↦ ⟨S.1.comp T.1,
  let ⟨S₁, S₂, hS₁, hS₂, hS⟩ := S.2; let ⟨T₁, T₂, hT₁, hT₂, hT⟩ := T.2
  ⟨S₁.comp T₁ + S₂.comp T₂, S₁.comp T₂ + S₂.comp T₁,
    fun _ hx ↦ add_nonneg (hS₁ _ (hT₁ _ hx)) (hS₂ _ (hT₂ _ hx)),
    fun _ hx ↦ add_nonneg (hS₁ _ (hT₂ _ hx)) (hS₂ _ (hT₁ _ hx)), by
      rw [hS, hT, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_sub]; abel⟩⟩⟩

@[simp, grind =] lemma add_apply (S T : RegularOperator X) (x : X) : (S + T) x = S x + T x := rfl
@[simp, grind =] lemma sub_apply (S T : RegularOperator X) (x : X) : (S - T) x = S x - T x := rfl
@[simp, grind =] lemma mul_apply (S T : RegularOperator X) (x : X) : (S * T) x = S (T x) := rfl
@[simp, grind =] lemma toLinearMap_add (S T : RegularOperator X) :
    (S + T).toLinearMap = S.toLinearMap + T.toLinearMap := rfl
@[simp, grind =] lemma toLinearMap_sub (S T : RegularOperator X) :
    (S - T).toLinearMap = S.toLinearMap - T.toLinearMap := rfl
@[simp, grind =] lemma toLinearMap_mul (S T : RegularOperator X) :
    (S * T).toLinearMap = S.toLinearMap.comp T.toLinearMap := rfl

/-- `ℕ`-scalar multiplication on regular operators. -/
instance instSMulNat : SMul ℕ (RegularOperator X) := ⟨fun n T ↦ ⟨n • T.1,
  let ⟨T₁, T₂, h₁, h₂, h⟩ := T.2
  ⟨n • T₁, n • T₂, fun _ hx ↦ nsmul_nonneg (h₁ _ hx) n,
    fun _ hx ↦ nsmul_nonneg (h₂ _ hx) n, by rw [h, smul_sub]⟩⟩⟩

/-- `ℤ`-scalar multiplication on regular operators. -/
instance instSMulInt : SMul ℤ (RegularOperator X) := ⟨fun z T ↦ ⟨z • T.1,
  let ⟨T₁, T₂, h₁, h₂, h⟩ := T.2; by
    rcases le_total 0 z with hz | hz
    · lift z to ℕ using hz
      exact ⟨z • T₁, z • T₂, fun _ hx ↦ nsmul_nonneg (h₁ _ hx) z,
        fun _ hx ↦ nsmul_nonneg (h₂ _ hx) z, by rw [h]; simp only [natCast_zsmul, smul_sub]⟩
    · lift -z to ℕ using neg_nonneg.mpr hz with m hm
      exact ⟨m • T₂, m • T₁, fun _ hx ↦ nsmul_nonneg (h₂ _ hx) m,
        fun _ hx ↦ nsmul_nonneg (h₁ _ hx) m, by
          rw [show z = -(m : ℤ) by omega, neg_zsmul, natCast_zsmul, h, smul_sub, neg_sub]⟩⟩⟩

/-- `NonUnitalRing` structure on `RegularOperator X` under composition. -/
instance instNonUnitalRing : NonUnitalRing (RegularOperator X) :=
  Subtype.coe_injective.nonUnitalRing Subtype.val rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

end RingOps

section ModuleOps

variable [PosSMulMono ℝ X]

/-- `ℝ`-scalar multiplication on regular operators. -/
instance instSMulReal : SMul ℝ (RegularOperator X) := ⟨fun r T ↦ ⟨r • T.1,
  let ⟨T₁, T₂, h₁, h₂, h⟩ := T.2; by
    rcases le_total 0 r with hr | hr
    · exact ⟨r • T₁, r • T₂, fun _ hx ↦ smul_nonneg hr (h₁ _ hx),
        fun _ hx ↦ smul_nonneg hr (h₂ _ hx), by rw [h, smul_sub]⟩
    · have hnr : 0 ≤ -r := neg_nonneg.mpr hr
      exact ⟨(-r) • T₂, (-r) • T₁, fun _ hx ↦ smul_nonneg hnr (h₂ _ hx),
        fun _ hx ↦ smul_nonneg hnr (h₁ _ hx), by
          rw [h]; ext x
          change r • (T₁ x - T₂ x) = (-r) • T₂ x - (-r) • T₁ x
          rw [smul_sub, neg_smul, neg_smul]; abel⟩⟩⟩

@[simp, grind =] lemma smul_apply (r : ℝ) (T : RegularOperator X) (x : X) :
    (r • T) x = r • T x := rfl

@[simp, grind =] lemma toLinearMap_smul (r : ℝ) (T : RegularOperator X) :
    (r • T).toLinearMap = r • T.toLinearMap := rfl

variable [IsOrderedAddMonoid X]

/-- `ℝ`-module structure on `RegularOperator X`. -/
instance instModule : Module ℝ (RegularOperator X) where
  one_smul a := Subtype.ext (one_smul ℝ a.1); mul_smul r s a := Subtype.ext (mul_smul r s a.1)
  smul_zero r := Subtype.ext (smul_zero r); smul_add r a b := Subtype.ext (smul_add r a.1 b.1)
  add_smul r s a := Subtype.ext (add_smul r s a.1); zero_smul a := Subtype.ext (zero_smul ℝ a.1)

/-- Left scalar-tower compatibility on `RegularOperator X`. -/
instance instIsScalarTower : IsScalarTower ℝ (RegularOperator X) (RegularOperator X) where
  smul_assoc r S T := ext fun x ↦ by simp [mul_apply]

/-- Right scalar-commutativity compatibility on `RegularOperator X`. -/
instance instSMulCommClass : SMulCommClass ℝ (RegularOperator X) (RegularOperator X) where
  smul_comm r S T := ext fun x ↦ by simp [mul_apply, map_smul]

end ModuleOps

end Basic

section Order

variable {X : Type*} [AddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [Module ℝ X]

/-- Positive-operator partial order `S ≤ T ↔ ∀ ⦃x : X⦄, 0 ≤ x → S x ≤ T x` on
`RegularOperator X`. -/
instance instPartialOrder : PartialOrder (RegularOperator X) where
  le S T := ∀ ⦃x : X⦄, 0 ≤ x → S x ≤ T x
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ _ hx := (h₁ hx).trans (h₂ hx)
  le_antisymm S T h₁ h₂ := ext fun x ↦ by
    have hp : S x⁺ = T x⁺ := le_antisymm (h₁ (posPart_nonneg x)) (h₂ (posPart_nonneg x))
    have hn : S x⁻ = T x⁻ := le_antisymm (h₁ (negPart_nonneg x)) (h₂ (negPart_nonneg x))
    rw [← posPart_sub_negPart x, map_sub, map_sub, hp, hn]

@[simp, grind =] lemma le_iff {S T : RegularOperator X} :
    S ≤ T ↔ ∀ ⦃x : X⦄, 0 ≤ x → S x ≤ T x := Iff.rfl

@[grind =] lemma nonneg_iff {T : RegularOperator X} :
    0 ≤ T ↔ ∀ ⦃x : X⦄, 0 ≤ x → 0 ≤ T x := Iff.rfl

/-- Translation-invariant ordered additive monoid structure on `RegularOperator X`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (RegularOperator X) where
  add_le_add_left _ _ h c _ hx := add_le_add_left (h hx) (c _)

/-- Nonnegative scalar monotonicity on `RegularOperator X`. -/
instance instPosSMulMono [PosSMulMono ℝ X] : PosSMulMono ℝ (RegularOperator X) where
  smul_le_smul_of_nonneg_left _ hr _ _ h _ hx := smul_le_smul_of_nonneg_left (h hx) hr

private lemma monotone_of_nonneg {T : RegularOperator X} (hT : 0 ≤ T) : Monotone T :=
  fun a b hab ↦ sub_nonneg.mp <| by
    have h : 0 ≤ T (b - a) := hT (sub_nonneg.mpr hab); rwa [map_sub] at h

private lemma bddAbove_Icc0 (T : RegularOperator X) {x : X} : BddAbove (T '' Set.Icc 0 x) := by
  obtain ⟨T₁, T₂, h₁, h₂, hT⟩ := T.2
  have hT₁_mono : Monotone T₁ := fun a b hab ↦
    sub_nonneg.mp <| by simpa only [map_sub] using h₁ (b - a) (sub_nonneg.mpr hab)
  refine ⟨T₁ x, ?_⟩; rintro _ ⟨y, ⟨hy0, hyx⟩, rfl⟩
  change T.1 y ≤ T₁ x; rw [hT, LinearMap.sub_apply]
  exact (sub_le_self _ (h₂ y hy0)).trans (hT₁_mono hyx)

end Order

section RieszKantorovichLattice

variable {X : Type*} [AddCommGroup X] [ConditionallyCompleteLattice X] [IsOrderedAddMonoid X]
  [Module ℝ X] [PosSMulMono ℝ X]

private lemma exists_kantorovichPosOp (T : RegularOperator X) :
    ∃ P : RegularOperator X, ∀ ⦃x : X⦄, 0 ≤ x → P x = sSup (T '' Set.Icc 0 x) := by
  have h0 : ∀ {x : X}, 0 ≤ x → (T '' Set.Icc 0 x).Nonempty ∧ BddAbove (T '' Set.Icc 0 x) :=
    fun hx ↦ ⟨⟨T 0, 0, ⟨le_rfl, hx⟩, rfl⟩, bddAbove_Icc0 T⟩
  have hhomog := sSup_cone_homog (fun x ↦ T '' Set.Icc 0 x) h0
    (by
      rintro x₁ x₂ hx₁ hx₂ _ ⟨z, ⟨hz0, hzx⟩, rfl⟩
      let y₁ := z ⊓ x₁; let y₂ := z - y₁
      have hy₂u : y₂ ≤ x₂ := by
        dsimp [y₂, y₁]; rw [sub_eq_add_neg, neg_inf, add_sup, add_neg_cancel, ← sub_eq_add_neg]
        exact sup_le hx₂ (sub_le_iff_le_add'.mpr hzx)
      exact ⟨T y₁, ⟨y₁, ⟨le_inf hz0 hx₁, inf_le_right⟩, rfl⟩,
        T y₂, ⟨y₂, ⟨sub_nonneg.mpr inf_le_left, hy₂u⟩, rfl⟩, by rw [← map_add, add_sub_cancel]⟩)
    (by
      rintro x₁ x₂ _ _ _ ⟨y₁, ⟨hy₁0, hy₁x⟩, rfl⟩ _ ⟨y₂, ⟨hy₂0, hy₂x⟩, rfl⟩
      exact ⟨y₁ + y₂, ⟨add_nonneg hy₁0 hy₂0, add_le_add hy₁x hy₂x⟩, map_add T y₁ y₂⟩)
    (by
      ext w; simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨y, ⟨hy0, hyx⟩, rfl⟩; rw [le_antisymm hyx hy0, map_zero],
        by rintro rfl; exact ⟨0, ⟨le_rfl, le_rfl⟩, map_zero T⟩⟩)
    (by
      intro c hc_pos x _; ext w; simp only [Set.mem_image, Set.mem_Icc]; refine ⟨?_, ?_⟩
      · rintro ⟨y, ⟨hy0, hycx⟩, rfl⟩
        have hz : c⁻¹ • y ≤ x := by
          simpa [smul_smul, hc_pos.ne'] using
            smul_le_smul_of_nonneg_left hycx (inv_nonneg.mpr hc_pos.le)
        exact ⟨T (c⁻¹ • y), ⟨c⁻¹ • y, ⟨smul_nonneg (inv_nonneg.mpr hc_pos.le) hy0, hz⟩, rfl⟩,
          by rw [← map_smul, smul_inv_smul₀ hc_pos.ne']⟩
      · rintro ⟨_, ⟨z, ⟨hz0, hzx⟩, rfl⟩, rfl⟩
        exact ⟨c • z, ⟨smul_nonneg hc_pos.le hz0, smul_le_smul_of_nonneg_left hzx hc_pos.le⟩,
          map_smul T c z⟩)
  let L := extendConeLinearMap (fun x ↦ sSup (T '' Set.Icc 0 x)) hhomog.1 hhomog.2
  refine ⟨⟨L, L, 0, fun _ hx ↦ ?_, fun _ _ ↦ le_rfl, (sub_zero L).symm⟩, fun _ hx ↦
    extendConeLinearMap_apply_of_nonneg _ hhomog.1 hhomog.2 hx⟩
  rw [extendConeLinearMap_apply_of_nonneg _ hhomog.1 hhomog.2 hx]
  simpa only [map_zero] using le_csSup (bddAbove_Icc0 T) ⟨0, ⟨le_rfl, hx⟩, rfl⟩

/-- Auxiliary Kantorovich positive-part operator `T ⊔ 0` on `RegularOperator X`. -/
@[no_expose] noncomputable def kantorovichPosOp (T : RegularOperator X) : RegularOperator X :=
  (exists_kantorovichPosOp T).choose

private lemma kantorovichPosOp_apply_nonneg (T : RegularOperator X) {x : X} (hx : 0 ≤ x) :
    kantorovichPosOp T x = sSup (T '' Set.Icc 0 x) :=
  (exists_kantorovichPosOp T).choose_spec hx

private lemma zero_le_kantorovichPosOp (T : RegularOperator X) : 0 ≤ kantorovichPosOp T :=
  fun _ hx ↦ by
    rw [zero_apply, kantorovichPosOp_apply_nonneg T hx]
    simpa only [map_zero] using le_csSup (bddAbove_Icc0 T) ⟨0, ⟨le_rfl, hx⟩, rfl⟩

private lemma self_le_kantorovichPosOp (T : RegularOperator X) : T ≤ kantorovichPosOp T :=
  fun _ hx ↦ (kantorovichPosOp_apply_nonneg T hx).symm ▸
    le_csSup (bddAbove_Icc0 T) ⟨_, ⟨hx, le_rfl⟩, rfl⟩

private lemma kantorovichPosOp_le (T U : RegularOperator X) (hTU : T ≤ U) (h0U : 0 ≤ U) :
    kantorovichPosOp T ≤ U := fun _ hx ↦ (kantorovichPosOp_apply_nonneg T hx).symm ▸
  csSup_le ⟨T 0, 0, ⟨le_rfl, hx⟩, rfl⟩ (by
    rintro _ ⟨y, ⟨hy0, hyx⟩, rfl⟩; exact (hTU hy0).trans (monotone_of_nonneg h0U hyx))

/-- Riesz–Kantorovich `Lattice` structure on `RegularOperator X` for Dedekind complete `X`. -/
@[no_expose] noncomputable instance instLattice : Lattice (RegularOperator X) where
  sup S T := S + kantorovichPosOp (T - S)
  le_sup_left S T := by
    simpa only [add_zero] using add_le_add_right (zero_le_kantorovichPosOp (T - S)) S
  le_sup_right S T := (add_sub_cancel S T).symm.le.trans
    (add_le_add_right (self_le_kantorovichPosOp (T - S)) S)
  sup_le S T U hSU hTU := le_sub_iff_add_le'.mp <|
    kantorovichPosOp_le (T - S) (U - S) (sub_le_sub_right hTU S) (sub_nonneg.mpr hSU)
  inf S T := -(-S + kantorovichPosOp (-T - -S))
  inf_le_left S T := neg_le.mp <| by
    simpa only [add_zero] using add_le_add_right (zero_le_kantorovichPosOp (-T - -S)) (-S)
  inf_le_right S T := neg_le.mp <| (add_sub_cancel (-S) (-T)).symm.le.trans
    (add_le_add_right (self_le_kantorovichPosOp (-T - -S)) (-S))
  le_inf U S T hUS hUT := le_neg.mp <| le_sub_iff_add_le'.mp <|
    kantorovichPosOp_le (-T - -S) (-U - -S)
      (sub_le_sub_right (neg_le_neg hUT) (-S)) (sub_nonneg.mpr (neg_le_neg hUS))

/-- Kantorovich formula for the positive part `T⁺` on nonnegative elements `0 ≤ x`. -/
theorem posPart_apply_of_nonneg (T : RegularOperator X) {x : X} (hx : 0 ≤ x) :
    T⁺ x = sSup (T '' Set.Icc 0 x) := by
  have heq : T⁺ = kantorovichPosOp T :=
    le_antisymm (sup_le (self_le_kantorovichPosOp T) (zero_le_kantorovichPosOp T))
      (kantorovichPosOp_le T T⁺ (le_posPart T) (posPart_nonneg T))
  rw [heq, kantorovichPosOp_apply_nonneg T hx]

private lemma exists_isLUB_of_bddAbove {𝒜 : Set (RegularOperator X)}
    (hne : 𝒜.Nonempty) (hbdd : BddAbove 𝒜) : ∃ S : RegularOperator X, IsLUB 𝒜 S := by
  classical
  obtain ⟨T₀, hT₀⟩ := hne; obtain ⟨U, hU⟩ := hbdd
  let 𝒜f : Set (RegularOperator X) :=
    {S | ∃ (s : Finset (RegularOperator X)) (hs : s.Nonempty), (↑s : Set _) ⊆ 𝒜 ∧ S = s.sup' hs id}
  have hne_f : 𝒜f.Nonempty :=
    ⟨T₀, {T₀}, Finset.singleton_nonempty T₀, by simp [hT₀], (Finset.sup'_singleton id).symm⟩
  have hbdd_ev : ∀ {x : X}, 0 ≤ x → BddAbove ((fun T : RegularOperator X ↦ T x) '' 𝒜f) :=
    fun hx ↦ ⟨U _, by
      rintro _ ⟨_, ⟨s, hs, hs𝒜, rfl⟩, rfl⟩; exact (Finset.sup'_le hs id fun T hT ↦ hU (hs𝒜 hT)) hx⟩
  have hdir : DirectedOn (· ≤ ·) 𝒜f := by
    rintro _ ⟨s₁, hs₁, h1, rfl⟩ _ ⟨s₂, hs₂, h2, rfl⟩
    exact ⟨(s₁ ∪ s₂).sup' (hs₁.mono Finset.subset_union_left) id,
      ⟨s₁ ∪ s₂, hs₁.mono Finset.subset_union_left,
        by rw [Finset.coe_union]; exact Set.union_subset h1 h2, rfl⟩,
      Finset.sup'_mono id Finset.subset_union_left hs₁,
      Finset.sup'_mono id Finset.subset_union_right hs₂⟩
  let σ : X → X := fun x ↦ sSup ((fun T : RegularOperator X ↦ T x) '' 𝒜f)
  have hσ_lub : ∀ {x : X}, 0 ≤ x → IsLUB ((fun T : RegularOperator X ↦ T x) '' 𝒜f) (σ x) :=
    fun hx ↦ isLUB_csSup (hne_f.image _) (hbdd_ev hx)
  have hσ_add : ∀ ⦃x₁ x₂ : X⦄, 0 ≤ x₁ → 0 ≤ x₂ → σ (x₁ + x₂) = σ x₁ + σ x₂ := fun x₁ x₂ hx₁ hx₂ ↦
    le_antisymm ((hσ_lub (add_nonneg hx₁ hx₂)).2 (by
      rintro _ ⟨T, hT, rfl⟩; dsimp only; rw [map_add]
      exact add_le_add ((hσ_lub hx₁).1 ⟨T, hT, rfl⟩) ((hσ_lub hx₂).1 ⟨T, hT, rfl⟩))) (by
      rw [← le_sub_iff_add_le']; refine (hσ_lub hx₂).2 ?_; rintro _ ⟨T₂, hT₂, rfl⟩
      rw [le_sub_iff_add_le', ← le_sub_iff_add_le]; refine (hσ_lub hx₁).2 ?_
      rintro _ ⟨T₁, hT₁, rfl⟩; obtain ⟨T₃, hT₃, h13, h23⟩ := hdir T₁ hT₁ T₂ hT₂
      exact le_sub_iff_add_le'.mpr <| (add_comm (T₂ x₂) (T₁ x₁)).trans_le <|
        (add_le_add (h13 hx₁) (h23 hx₂)).trans <|
          (map_add T₃ x₁ x₂).symm.trans_le ((hσ_lub (add_nonneg hx₁ hx₂)).1 ⟨T₃, hT₃, rfl⟩))
  have hσ_smul : ∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ ⦃x : X⦄, 0 ≤ x → σ (c • x) = c • σ x := fun c hc x hx ↦ by
    rcases hc.eq_or_lt with rfl | hc_pos
    · have h0 : (fun T : RegularOperator X ↦ T ((0 : ℝ) • x)) '' 𝒜f = {0} := by
        ext w; simp only [zero_smul, Set.mem_image, map_zero, Set.mem_singleton_iff]
        exact ⟨by rintro ⟨_, _, rfl⟩; rfl, fun hw ↦ ⟨_, hne_f.some_mem, hw.symm⟩⟩
      change sSup ((fun T : RegularOperator X ↦ T ((0 : ℝ) • x)) '' 𝒜f) = (0 : ℝ) • σ x
      rw [h0, csSup_singleton, zero_smul]
    · have hsm : (fun T : RegularOperator X ↦ T (c • x)) '' 𝒜f =
          (c • ·) '' ((fun T : RegularOperator X ↦ T x) '' 𝒜f) := by
        ext w; simp only [Set.mem_image]
        exact ⟨by rintro ⟨T, hT, rfl⟩; exact ⟨T x, ⟨T, hT, rfl⟩, (map_smul T c x).symm⟩,
          by rintro ⟨_, ⟨T, hT, rfl⟩, rfl⟩; exact ⟨T, hT, map_smul T c x⟩⟩
      change sSup ((fun T : RegularOperator X ↦ T (c • x)) '' 𝒜f) = c • σ x
      rw [hsm]; exact ((OrderIso.smulRight hc_pos).map_csSup' (hne_f.image _) (hbdd_ev hx)).symm
  let D := extendConeLinearMap (fun x ↦ σ x - T₀ x)
    (fun x₁ x₂ hx₁ hx₂ ↦ by simp only [hσ_add hx₁ hx₂, map_add]; abel)
    (fun c hc x hx ↦ by simp only [hσ_smul hc hx, map_smul, smul_sub])
  have hD_pos : ∀ x : X, 0 ≤ x → 0 ≤ D x := fun x hx ↦ by
    rw [extendConeLinearMap_apply_of_nonneg _ _ _ hx]
    exact sub_nonneg.mpr ((hσ_lub hx).1
      ⟨T₀, ⟨{T₀}, Finset.singleton_nonempty T₀, by simp [hT₀], (Finset.sup'_singleton id).symm⟩,
        rfl⟩)
  let S : RegularOperator X := T₀ + ⟨D, D, 0, hD_pos, fun _ _ ↦ le_rfl, (sub_zero D).symm⟩
  have hS_eq : ∀ {x : X}, 0 ≤ x → S x = σ x := fun hx ↦ by
    change T₀ _ + D _ = σ _; rw [extendConeLinearMap_apply_of_nonneg _ _ _ hx, add_sub_cancel]
  exact ⟨S, ⟨fun T hT _ hx ↦ (hS_eq hx).symm ▸ (hσ_lub hx).1
      ⟨T, ⟨{T}, Finset.singleton_nonempty T, by simp [hT], (Finset.sup'_singleton id).symm⟩, rfl⟩,
    fun W hW _ hx ↦ (hS_eq hx).symm ▸ (hσ_lub hx).2 (by
      rintro _ ⟨_, ⟨s, hs, hs𝒜, rfl⟩, rfl⟩
      exact (Finset.sup'_le hs id fun T hT ↦ hW (hs𝒜 hT)) hx)⟩⟩

/-- Dedekind complete (`ConditionallyCompleteLattice`) Riesz–Kantorovich lattice structure on
`RegularOperator X` for any Dedekind complete vector lattice `X`. -/
@[no_expose] noncomputable instance instConditionallyCompleteLattice :
    ConditionallyCompleteLattice (RegularOperator X) where
  sSup 𝒜 := by
    classical exact if h : 𝒜.Nonempty ∧ BddAbove 𝒜 then (exists_isLUB_of_bddAbove h.1 h.2).choose
      else 0
  sInf 𝒜 := -by
    classical exact if h : (-𝒜).Nonempty ∧ BddAbove (-𝒜) then
      (exists_isLUB_of_bddAbove h.1 h.2).choose else 0
  isLUB_csSup 𝒜 hne hbdd := by
    have h : 𝒜.Nonempty ∧ BddAbove 𝒜 := ⟨hne, hbdd⟩
    change IsLUB 𝒜 (by classical exact if h : 𝒜.Nonempty ∧ BddAbove 𝒜 then
      (exists_isLUB_of_bddAbove h.1 h.2).choose else 0)
    split_ifs; exact (exists_isLUB_of_bddAbove hne hbdd).choose_spec
  isGLB_csInf 𝒜 hne := fun ⟨L, hL⟩ ↦ by
    have hbdd : BddAbove (-𝒜) := ⟨-L, fun _ hT ↦ by
      rw [Set.mem_neg] at hT; simpa only [neg_neg] using neg_le_neg (hL hT)⟩
    have h : (-𝒜).Nonempty ∧ BddAbove (-𝒜) := ⟨hne.neg, hbdd⟩
    have hLUB : IsLUB (-𝒜) (by classical exact if h : (-𝒜).Nonempty ∧ BddAbove (-𝒜) then
        (exists_isLUB_of_bddAbove h.1 h.2).choose else 0) := by
      split_ifs; exact (exists_isLUB_of_bddAbove hne.neg hbdd).choose_spec
    exact ⟨fun _ hT ↦ neg_le.mp (hLUB.1 (Set.neg_mem_neg.mpr hT)),
      fun _ hW ↦ le_neg.mp <| hLUB.2 fun _ hT ↦ by
        rw [Set.mem_neg] at hT; simpa only [neg_neg] using neg_le_neg (hW hT)⟩

end RieszKantorovichLattice

end RegularOperator

/-! ### 5. Non-Representability in `\mathcal{L}_r(X)` (`non_representable`) -/

section NonRepresentable

universe u

private def projFixedSubmodule {X : Type*} [AddCommGroup X] [ConditionallyCompleteLattice X]
    [Module ℝ X] (E : RegularOperator X) : Submodule ℝ X where
  carrier := {z : X | E z = z}
  zero_mem' := map_zero E
  add_mem' {a b} ha hb := by change E (a + b) = a + b; rw [map_add, ha, hb]
  smul_mem' c {a} ha := by change E (c • a) = c • a; rw [map_smul, ha]

private lemma E_idem_of_mul {X : Type*} [AddCommGroup X] [ConditionallyCompleteLattice X]
    [IsOrderedAddMonoid X] [Module ℝ X] {E : RegularOperator X} (hEE : E * E = E) (x : X) :
    E (E x) = E x := by change (E * E) x = E x; rw [hEE]

private lemma E_mono_of_nonneg {X : Type*} [AddCommGroup X] [ConditionallyCompleteLattice X]
    [IsOrderedAddMonoid X] [Module ℝ X] {E : RegularOperator X} (hE_pos : 0 ≤ E) : Monotone E :=
  fun a b hab ↦ sub_nonneg.mp <| by
    have h : 0 ≤ E (b - a) := hE_pos (sub_nonneg.mpr hab); rwa [map_sub] at h

@[instance_reducible]
private noncomputable def projFixedConditionallyCompleteLattice {X : Type*} [AddCommGroup X]
    [ConditionallyCompleteLattice X] [IsOrderedAddMonoid X] [Module ℝ X]
    (E : RegularOperator X) (hE_pos : 0 ≤ E) (hEE : E * E = E) :
    ConditionallyCompleteLattice (projFixedSubmodule E) where
  le x y := x.1 ≤ y.1; lt x y := x.1 < y.1
  le_refl _ := le_rfl; le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := Subtype.ext (le_antisymm h₁ h₂)
  sup x y := ⟨E (x.1 ⊔ y.1), E_idem_of_mul hEE _⟩
  le_sup_left x y := by
    have h := E_mono_of_nonneg hE_pos (le_sup_left : x.1 ≤ x.1 ⊔ y.1); rwa [x.2] at h
  le_sup_right x y := by
    have h := E_mono_of_nonneg hE_pos (le_sup_right : y.1 ≤ x.1 ⊔ y.1); rwa [y.2] at h
  sup_le x y z hxz hyz := by
    have h := E_mono_of_nonneg hE_pos (sup_le (show x.1 ≤ z.1 from hxz) (show y.1 ≤ z.1 from hyz))
    rwa [z.2] at h
  inf x y := ⟨E (x.1 ⊓ y.1), E_idem_of_mul hEE _⟩
  inf_le_left x y := by
    have h := E_mono_of_nonneg hE_pos (inf_le_left : x.1 ⊓ y.1 ≤ x.1); rwa [x.2] at h
  inf_le_right x y := by
    have h := E_mono_of_nonneg hE_pos (inf_le_right : x.1 ⊓ y.1 ≤ y.1); rwa [y.2] at h
  le_inf x y z hxy hxz := by
    have h := E_mono_of_nonneg hE_pos (le_inf (show x.1 ≤ y.1 from hxy) (show x.1 ≤ z.1 from hxz))
    rwa [x.2] at h
  sSup S := ⟨E (sSup (Subtype.val '' S)), E_idem_of_mul hEE _⟩
  sInf S := ⟨E (sInf (Subtype.val '' S)), E_idem_of_mul hEE _⟩
  isLUB_csSup S hSne hSbdd :=
    have hXbdd : BddAbove (Subtype.val '' S) :=
      let ⟨u, hu⟩ := hSbdd; ⟨u.1, by rintro _ ⟨y, hy, rfl⟩; exact hu hy⟩
    ⟨fun y hy ↦ by have h := E_mono_of_nonneg hE_pos (le_csSup hXbdd ⟨y, hy, rfl⟩); rwa [y.2] at h,
      fun w hw ↦ by
        have h := E_mono_of_nonneg hE_pos
          (csSup_le (hSne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hw hy))
        rwa [w.2] at h⟩
  isGLB_csInf S hSne hSbdd :=
    have hXbdd : BddBelow (Subtype.val '' S) :=
      let ⟨l, hl⟩ := hSbdd; ⟨l.1, by rintro _ ⟨y, hy, rfl⟩; exact hl hy⟩
    ⟨fun y hy ↦ by have h := E_mono_of_nonneg hE_pos (csInf_le hXbdd ⟨y, hy, rfl⟩); rwa [y.2] at h,
      fun w hw ↦ by
        have h := E_mono_of_nonneg hE_pos
          (le_csInf (hSne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hw hy))
        rwa [w.2] at h⟩

private lemma inf_nsmul_eq_zero_of_inf_eq_zero {L : Type*} [AddCommGroup L] [Lattice L]
    [IsOrderedAddMonoid L] {w u : L} (hw : 0 ≤ w) (hu : 0 ≤ u) (hdisj : w ⊓ u = 0) :
    ∀ n : ℕ, w ⊓ (n • u) = 0
  | 0 => by simp [inf_eq_right.mpr hw]
  | k + 1 => by
    have hsub : w ⊓ ((k + 1) • u) - w ⊓ (k • u) ≤ w ⊓ u := by
      rw [succ_nsmul]
      refine le_inf ((sub_le_self _ (le_inf hw (nsmul_nonneg hu k))).trans inf_le_left) ?_
      rw [sub_eq_add_neg, neg_inf, add_sup, ← sub_eq_add_neg, ← sub_eq_add_neg]
      exact sup_le ((sub_nonpos.mpr inf_le_left).trans hu)
        ((sub_le_sub_right (inf_le_right : w ⊓ (k • u + u) ≤ k • u + u) (k • u)).trans_eq
          (add_sub_cancel_left (k • u) u))
    have h1 : w ⊓ ((k + 1) • u) ≤ w ⊓ u + w ⊓ (k • u) := sub_le_iff_le_add.mp hsub
    rw [inf_nsmul_eq_zero_of_inf_eq_zero hw hu hdisj k, add_zero, hdisj] at h1
    exact le_antisymm h1 (le_inf hw (nsmul_nonneg hu (k + 1)))

private lemma le_smul_of_le_smul_add_disjoint {L : Type*} [AddCommGroup L] [Lattice L]
    [IsOrderedAddMonoid L] [Module ℝ L] [PosSMulMono ℝ L] {t u w : L} {l α : ℝ}
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hw : 0 ≤ w) (hα : 0 ≤ α)
    (ht_lu : t ≤ l • u) (ht_aw : t ≤ α • u + w) (hdisj : w ⊓ u = 0) : t ≤ α • u := by
  have hp_le_w : (t - α • u)⁺ ≤ w := sup_le (sub_le_iff_le_add'.mpr ht_aw) hw
  have hp_le_lu : (t - α • u)⁺ ≤ l • u :=
    sup_le ((sub_le_self t (smul_nonneg hα hu)).trans ht_lu) (ht.trans ht_lu)
  obtain ⟨n, hn⟩ := exists_nat_ge l
  have hlu_nu : l • u ≤ n • u := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    have h := smul_nonneg (sub_nonneg.mpr hn) hu; rwa [sub_smul, sub_nonneg] at h
  exact sub_nonpos.mp <| (le_posPart (t - α • u)).trans <|
    (le_inf hp_le_w (hp_le_lu.trans hlu_nu)).trans_eq
      (inf_nsmul_eq_zero_of_inf_eq_zero hw hu hdisj n)

/-- **Non-Representability Proposition (`non_representable`, L369)**: if a Banach lattice `A`
equipped with a Banach algebra multiplication (in particular, any `IsBanachLatticeAlgebra A`)
contains nonzero `e, p ≥ 0` with `e^2 = e`, `p^2 = p`, `e p = p e = p`, and
`p = α • e + x` (`0 ≤ x`, `x ⊓ e = 0`, `α ≥ 0`) where `α ∉ {0} ∪ {1 / n | n ≥ 1}`, then `A`
admits no injective `ℝ`-linear multiplicative lattice homomorphism into `\mathcal{L}_r(X)` for
any Dedekind complete real vector lattice `X` (note `p ≠ 0` follows automatically from `e ≠ 0`,
`0 ≤ e`, `0 ≤ x`, `α ≠ 0`, and `p = α • e + x`). -/
theorem non_representable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℝ A]
    [Lattice A] [IsOrderedAddMonoid A]
    {e p : A} (he0 : e ≠ 0) (he_pos : 0 ≤ e) (hp_pos : 0 ≤ p)
    (hee : e * e = e) (hpp : p * p = p) (hep : e * p = p) (hpe : p * e = p)
    {α : ℝ} (hα0 : 0 ≤ α) (hdecomp : ∃ x : A, 0 ≤ x ∧ p = α • e + x ∧ x ⊓ e = 0)
    (hα_bad : α ≠ 0 ∧ ∀ n : ℕ, 0 < n → α ≠ 1 / (n : ℝ)) :
    ∀ (X : Type u) [AddCommGroup X] [ConditionallyCompleteLattice X] [IsOrderedAddMonoid X]
      [Module ℝ X] [PosSMulMono ℝ X],
      ¬ ∃ π : A → RegularOperator X,
        (∀ a b : A, π (a + b) = π a + π b) ∧ (∀ (r : ℝ) (a : A), π (r • a) = r • π a) ∧
        (∀ a b : A, π (a * b) = π a * π b) ∧ (∀ a b : A, π (a ⊔ b) = π a ⊔ π b) ∧
        Function.Injective π := by
  intro X _ _ _ _ _ ⟨π, hadd, hsmul, hmul, hsup, hinj⟩
  have hπ0 : π 0 = 0 := add_left_cancel (a := π 0) (by rw [← hadd, add_zero, add_zero])
  have hπ_neg : ∀ a : A, π (-a) = -π a := fun a ↦
    eq_neg_of_add_eq_zero_right (by rw [← hadd, add_neg_cancel, hπ0])
  have hπ_inf : ∀ a b : A, π (a ⊓ b) = π a ⊓ π b := fun a b ↦ by
    rw [show a ⊓ b = -((-a) ⊔ (-b)) by rw [neg_sup, neg_neg, neg_neg], hπ_neg, hsup, hπ_neg, hπ_neg,
      show π a ⊓ π b = -((-π a) ⊔ (-π b)) by rw [neg_sup, neg_neg, neg_neg]]
  have hπ_mono : Monotone π := fun a b hab ↦ sup_eq_right.mp (by rw [← hsup, sup_eq_right.mpr hab])
  let E : RegularOperator X := π e; let P : RegularOperator X := π p
  have hE_pos : 0 ≤ E := by simpa [E, hπ0] using hπ_mono he_pos
  have hP_pos : 0 ≤ P := by simpa [P, hπ0] using hπ_mono hp_pos
  have hEE : E * E = E := by simpa [E, hmul] using congrArg π hee
  have hPP : P * P = P := by simpa [P, hmul] using congrArg π hpp
  have hEP : E * P = P := by simpa [E, P, hmul] using congrArg π hep
  have hPE : P * E = P := by simpa [E, P, hmul] using congrArg π hpe
  have hE0 : E ≠ 0 := fun h0 ↦ he0 (hinj (h0.trans hπ0.symm))
  let Y := projFixedSubmodule E
  let _ : ConditionallyCompleteLattice Y := projFixedConditionallyCompleteLattice E hE_pos hEE
  let _ : IsOrderedAddMonoid Y :=
    { add_le_add_left := fun _ _ h c ↦ add_le_add_left (show (_ : X) ≤ _ from h) c.1 }
  let _ : PosSMulMono ℝ Y :=
    { smul_le_smul_of_nonneg_left := fun _ hr _ _ h ↦ smul_le_smul_of_nonneg_left (β := X) h hr }
  let _ : Nontrivial Y := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub; apply hE0; ext z
    exact congrArg Subtype.val (Subsingleton.elim (⟨E z, E_idem_of_mul hEE z⟩ : Y) (0 : Y))
  let P_Y : Y →ₗ[ℝ] Y :=
    { toFun := fun y ↦ ⟨P y.1, by change E (P y.1) = P y.1; rw [← RegularOperator.mul_apply, hEP]⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext (map_add P y₁.1 y₂.1)
      map_smul' := fun c y ↦ Subtype.ext (map_smul P c y.1) }
  have hPY_pos : ∀ y : Y, 0 ≤ y → 0 ≤ P_Y y := fun y hy ↦ hP_pos (show 0 ≤ y.1 from hy)
  have hPY_idem : ∀ y : Y, P_Y (P_Y y) = P_Y y := fun y ↦
    Subtype.ext (by change (P * P) y.1 = P y.1; rw [hPP])
  obtain ⟨x, hx_pos, hp_eq, hx_disj⟩ := hdecomp
  have hP_eq : P = α • E + π x := by simpa [P, E, hadd, hsmul] using congrArg π hp_eq
  have hπx_pos : 0 ≤ π x := by simpa [hπ0] using hπ_mono hx_pos
  have hπx_disj : π x ⊓ E = 0 := by simpa [E, hπ0, hπ_inf] using congrArg π hx_disj
  have hPY_diag : HasConstantDiagonal P_Y α := by
    refine ⟨hα0, fun y hy ↦ ?_, fun T hT_pos ⟨l, _, hT_le_l⟩ hT_le_P y hy ↦ ?_⟩
    · change α • y.1 ≤ P y.1
      rw [hP_eq, RegularOperator.add_apply, RegularOperator.smul_apply, y.2]
      exact le_add_of_nonneg_right (hπx_pos (show 0 ≤ y.1 from hy))
    · let E_to_Y : X →ₗ[ℝ] Y :=
        { toFun := fun z ↦ ⟨E z, E_idem_of_mul hEE z⟩
          map_add' := fun z₁ z₂ ↦ Subtype.ext (map_add E z₁ z₂)
          map_smul' := fun c z ↦ Subtype.ext (map_smul E c z) }
      let T_X_lin : X →ₗ[ℝ] X := Y.subtype.comp (T.comp E_to_Y)
      have hTX_pos : ∀ z : X, 0 ≤ z → 0 ≤ T_X_lin z := fun z hz ↦ hT_pos (E_to_Y z) (hE_pos hz)
      let T_X : RegularOperator X :=
        ⟨T_X_lin, T_X_lin, 0, hTX_pos, fun _ _ ↦ le_rfl, (sub_zero T_X_lin).symm⟩
      have hTX_le_P : T_X ≤ P := fun z hz ↦ by
        have h1 : T_X_lin z ≤ P (E z) := hT_le_P (E_to_Y z) (hE_pos hz)
        rwa [← RegularOperator.mul_apply, hPE] at h1
      have h1 := (le_smul_of_le_smul_add_disjoint hTX_pos hE_pos hπx_pos hα0
        (fun z hz ↦ hT_le_l (E_to_Y z) (hE_pos hz)) (hP_eq ▸ hTX_le_P) hπx_disj)
        (show 0 ≤ y.1 from hy)
      change (T (E_to_Y y.1)).1 ≤ α • E y.1 at h1; change (T y).1 ≤ α • y.1
      rwa [show E_to_Y y.1 = y from Subtype.ext y.2, y.2] at h1
  rcases constantDiagonal_of_conditionallyComplete P_Y hPY_pos hPY_idem hPY_diag with
    h0 | ⟨n, hn, hαn⟩
  · exact hα_bad.1 h0
  · exact hα_bad.2 n hn hαn

end NonRepresentable

/-! ### 6. Non-Vacuity and Intended-Domain Witnesses -/

section Witnesses

/-- Non-vacuity witness for `HasConstantDiagonal` at `α = 1 / 2`: the averaging projection
`P (x, y) = ((x + y) / 2, (x + y) / 2)` on `Fin 2 → ℝ` is a positive projection with
`HasConstantDiagonal P (1 / 2)`. -/
theorem witness_hasConstantDiagonal_finTwo_half :
    ∃ P : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ),
      (∀ v, 0 ≤ v → 0 ≤ P v) ∧ (∀ v, P (P v) = P v) ∧ HasConstantDiagonal P (1 / 2) := by
  let P : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v _ ↦ (v 0 + v 1) / 2
      map_add' := fun u v ↦ by ext i; simp only [Pi.add_apply]; ring
      map_smul' := fun r v ↦ by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  refine ⟨P, fun v hv _ ↦ div_nonneg (add_nonneg (hv 0) (hv 1)) zero_le_two,
    fun v ↦ by ext i; change ((v 0 + v 1) / 2 + (v 0 + v 1) / 2) / 2 = (v 0 + v 1) / 2; ring,
    by norm_num, fun v hv i ↦ ?_, fun T hT_pos ⟨l, _, hT_l⟩ hT_P v hv i ↦ ?_⟩
  · have hv0 : 0 ≤ v 0 := hv 0; have hv1 : 0 ≤ v 1 := hv 1
    fin_cases i
    · change (1 / 2 : ℝ) * v 0 ≤ (v 0 + v 1) / 2; linarith
    · change (1 / 2 : ℝ) * v 1 ≤ (v 0 + v 1) / 2; linarith
  · let e₀ : Fin 2 → ℝ := ![1, 0]; let e₁ : Fin 2 → ℝ := ![0, 1]
    have he₀ : 0 ≤ e₀ := fun j ↦ by fin_cases j <;> norm_num [e₀]
    have he₁ : 0 ≤ e₁ := fun j ↦ by fin_cases j <;> norm_num [e₁]
    have hv_eq : v = v 0 • e₀ + v 1 • e₁ := by ext j; fin_cases j <;> simp [e₀, e₁]
    have hTe₀_1 : T e₀ 1 = 0 := le_antisymm (by simpa [e₀] using hT_l e₀ he₀ 1) (hT_pos e₀ he₀ 1)
    have hTe₁_0 : T e₁ 0 = 0 := le_antisymm (by simpa [e₁] using hT_l e₁ he₁ 0) (hT_pos e₁ he₁ 0)
    have hTe₀_0 : T e₀ 0 ≤ 1 / 2 := by simpa [P, e₀] using hT_P e₀ he₀ 0
    have hTe₁_1 : T e₁ 1 ≤ 1 / 2 := by simpa [P, e₁] using hT_P e₁ he₁ 1
    have hcalc : ∀ j : Fin 2, T v j = v 0 * T e₀ j + v 1 * T e₁ j := fun j ↦ by
      conv_lhs => rw [hv_eq]
      simp [map_add, map_smul]
    fin_cases i
    · change T v 0 ≤ (1 / 2 : ℝ) * v 0
      rw [hcalc 0, hTe₁_0, mul_zero, add_zero]; linarith [mul_le_mul_of_nonneg_left hTe₀_0 (hv 0)]
    · change T v 1 ≤ (1 / 2 : ℝ) * v 1
      rw [hcalc 1, hTe₀_1, mul_zero, zero_add]; linarith [mul_le_mul_of_nonneg_left hTe₁_1 (hv 1)]

/-- Non-vacuity witnesses for `IsBanachLatticeAlgebra` on `ℝ`, `Fin 2 → ℝ`, and `C(Bool, ℝ)`. -/
theorem witness_isBanachLatticeAlgebra_examples :
    IsBanachLatticeAlgebra ℝ ∧ IsBanachLatticeAlgebra (Fin 2 → ℝ) ∧
      IsBanachLatticeAlgebra C(Bool, ℝ) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- Nontriviality witness for `RegularOperator (Fin 2 → ℝ)`: the ring is noncommutative
(`S * T ≠ T * S`) and `T⁺` satisfies the Kantorovich formula. -/
theorem witness_regularOperator_finTwo :
    ∃ S T : RegularOperator (Fin 2 → ℝ), S * T ≠ T * S ∧
      ∀ v : Fin 2 → ℝ, 0 ≤ v → T⁺ v = sSup (T '' Set.Icc 0 v) := by
  let Slin : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v i ↦ v (1 - i), map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }
  let T₁ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ ![v 0, 0], map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  let T₂ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v ↦ ![0, v 1], map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }
  let Sop : RegularOperator (Fin 2 → ℝ) :=
    ⟨Slin, Slin, 0, fun v hv i ↦ hv (1 - i), fun _ _ ↦ le_rfl, (sub_zero Slin).symm⟩
  let Top : RegularOperator (Fin 2 → ℝ) :=
    ⟨T₁ - T₂, T₁, T₂,
      fun v hv i ↦ by fin_cases i; (· exact hv 0); (· exact le_rfl),
      fun v hv i ↦ by fin_cases i; (· exact le_rfl); (· exact hv 1), rfl⟩
  refine ⟨Sop, Top, fun h ↦ ?_, fun v hv ↦ RegularOperator.posPart_apply_of_nonneg Top hv⟩
  have h0 : (Sop * Top) ![1, 0] 1 = (Top * Sop) ![1, 0] 1 :=
    congr_fun (DFunLike.congr_fun h ![1, 0]) 1
  change Slin ((T₁ - T₂) ![1, 0]) 1 = (T₁ - T₂) (Slin ![1, 0]) 1 at h0
  norm_num [Slin, T₁, T₂] at h0

end Witnesses

end BanachLattice

end Papers.arxiv_2608_07388
