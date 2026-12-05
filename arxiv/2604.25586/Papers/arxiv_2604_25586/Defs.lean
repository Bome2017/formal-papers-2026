module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarou Jin, Yanyong Hong, "Nilpotency and
   Frattini theory for transposed Poisson algebras", arXiv:2604.25586 (v2),
   https://arxiv.org/abs/2604.25586, DOI: https://doi.org/10.1142/s0219498828500144. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2604.25586/README.md.
-/

public import PaperLib.Algebra.TransposedPoisson.Basic
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Core Carriers for Dialgebras and Transposed Poisson Algebras

This module defines the foundational algebraic structures for dialgebras `(P, M, B)` and
transposed Poisson algebras `(P, ·, B)` on top of `NonUnitalCommRing` and
`LinearMap.IsTransposedPoissonBracket` from `PaperLib.Algebra.TransposedPoisson.Basic`.

## Main declarations

- `Papers.«arxiv-2604.25586».bilinSpan`: linear span of bilinear products `f u v` for `u ∈ U`,
  `v ∈ V`.
- `Papers.«arxiv-2604.25586».DialgebraSubalgebra`: subalgebras of a dialgebra `(P, M, B)` with
  `CompleteLattice`, subtype restriction, and transposed Poisson inheritance.
- `Papers.«arxiv-2604.25586».DialgebraIdeal`: ideals of a dialgebra `(P, M, B)` with
  `CompleteLattice` and ideal-plus-subalgebra sums.
- `Papers.«arxiv-2604.25586».QuotientDialgebra`: quotient dialgebra `P ⧸ I` and its induced
  transposed Poisson algebra structure when `P` is a transposed Poisson algebra.

## Source correspondence

From `Jin_Hong_4_27__arxiv.tex` (`arXiv:2604.25586v2`, §1–§2.1):
- Eq. `\eqref{transposedpoissonlu}` (L298–301): `LinearMap.IsTransposedPoissonBracket` (upstream).
- Dialgebra subalgebras and ideals (L325–327): `DialgebraSubalgebra`, `DialgebraIdeal`,
  `QuotientDialgebra`.

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2604_25586

/-! ### 1. Bilinear Span of Submodules -/

section BilinSpan

variable {K P : Type*} [CommRing K] [AddCommGroup P] [Module K P]

/-- The `K`-submodule spanned by `{f u v | u ∈ U, v ∈ V}` for a bilinear map `f`. -/
def bilinSpan (f : P →ₗ[K] P →ₗ[K] P) (U V : Submodule K P) : Submodule K P :=
  Submodule.span K {z : P | ∃ u ∈ U, ∃ v ∈ V, f u v = z}

/-- Definitional unfolding of `bilinSpan`. -/
theorem bilinSpan_def (f : P →ₗ[K] P →ₗ[K] P) (U V : Submodule K P) :
    bilinSpan f U V = Submodule.span K {z : P | ∃ u ∈ U, ∃ v ∈ V, f u v = z} :=
  rfl

/-- Products `f u v` with `u ∈ U` and `v ∈ V` lie in `bilinSpan f U V`. -/
theorem apply_mem_bilinSpan {f : P →ₗ[K] P →ₗ[K] P} {U V : Submodule K P} {u v : P}
    (hu : u ∈ U) (hv : v ∈ V) : f u v ∈ bilinSpan f U V := by
  rw [bilinSpan_def]
  exact Submodule.subset_span ⟨u, hu, v, hv, rfl⟩

/-- `bilinSpan f U V ≤ W` iff `f u v ∈ W` for all `u ∈ U` and `v ∈ V`. -/
@[simp]
theorem bilinSpan_le_iff {f : P →ₗ[K] P →ₗ[K] P} {U V W : Submodule K P} :
    bilinSpan f U V ≤ W ↔ ∀ u ∈ U, ∀ v ∈ V, f u v ∈ W := by
  rw [bilinSpan_def, Submodule.span_le]
  constructor
  · intro h u hu v hv
    exact h ⟨u, hu, v, hv, rfl⟩
  · rintro h z ⟨u, hu, v, hv, rfl⟩
    exact h u hu v hv

/-- Monotonicity of `bilinSpan` in both submodule arguments. -/
theorem bilinSpan_mono {f : P →ₗ[K] P →ₗ[K] P} {U₁ U₂ V₁ V₂ : Submodule K P}
    (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) : bilinSpan f U₁ V₁ ≤ bilinSpan f U₂ V₂ :=
  bilinSpan_le_iff.mpr fun _ hu _ hv ↦ apply_mem_bilinSpan (hU hu) (hV hv)

/-- `bilinSpan` with `⊥` on the left is `⊥`. -/
@[simp]
theorem bilinSpan_bot_left (f : P →ₗ[K] P →ₗ[K] P) (V : Submodule K P) :
    bilinSpan f ⊥ V = ⊥ := by
  rw [eq_bot_iff, bilinSpan_le_iff]
  intro u hu v _
  rw [(Submodule.mem_bot K).mp hu, map_zero, LinearMap.zero_apply]
  exact Submodule.zero_mem ⊥

/-- `bilinSpan` with `⊥` on the right is `⊥`. -/
@[simp]
theorem bilinSpan_bot_right (f : P →ₗ[K] P →ₗ[K] P) (U : Submodule K P) :
    bilinSpan f U ⊥ = ⊥ := by
  rw [eq_bot_iff, bilinSpan_le_iff]
  intro u _ v hv
  rw [(Submodule.mem_bot K).mp hv, map_zero]
  exact Submodule.zero_mem ⊥

/-- `bilinSpan` distributes over binary joins on the left. -/
theorem bilinSpan_sup_left (f : P →ₗ[K] P →ₗ[K] P) (U₁ U₂ V : Submodule K P) :
    bilinSpan f (U₁ ⊔ U₂) V = bilinSpan f U₁ V ⊔ bilinSpan f U₂ V := by
  refine le_antisymm ?_ (sup_le (bilinSpan_mono le_sup_left le_rfl)
    (bilinSpan_mono le_sup_right le_rfl))
  rw [bilinSpan_le_iff]
  intro u hu v hv
  rcases Submodule.mem_sup.mp hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
  rw [map_add, LinearMap.add_apply]
  exact Submodule.add_mem_sup (apply_mem_bilinSpan hu₁ hv) (apply_mem_bilinSpan hu₂ hv)

/-- `bilinSpan` distributes over binary joins on the right. -/
theorem bilinSpan_sup_right (f : P →ₗ[K] P →ₗ[K] P) (U V₁ V₂ : Submodule K P) :
    bilinSpan f U (V₁ ⊔ V₂) = bilinSpan f U V₁ ⊔ bilinSpan f U V₂ := by
  refine le_antisymm ?_ (sup_le (bilinSpan_mono le_rfl le_sup_left)
    (bilinSpan_mono le_rfl le_sup_right))
  rw [bilinSpan_le_iff]
  intro u hu v hv
  rcases Submodule.mem_sup.mp hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
  rw [map_add]
  exact Submodule.add_mem_sup (apply_mem_bilinSpan hu hv₁) (apply_mem_bilinSpan hu hv₂)

/-- `bilinSpan f U V = ⊥` iff `f u v = 0` for all `u ∈ U`, `v ∈ V`. -/
@[simp]
theorem bilinSpan_eq_bot_iff {f : P →ₗ[K] P →ₗ[K] P} {U V : Submodule K P} :
    bilinSpan f U V = ⊥ ↔ ∀ u ∈ U, ∀ v ∈ V, f u v = 0 := by
  rw [eq_bot_iff, bilinSpan_le_iff]
  simp only [Submodule.mem_bot]

/-- Symmetry of `bilinSpan` for a symmetric bilinear map. -/
theorem bilinSpan_comm_of_symm {f : P →ₗ[K] P →ₗ[K] P} (hsymm : ∀ x y, f x y = f y x)
    (U V : Submodule K P) : bilinSpan f U V = bilinSpan f V U := by
  refine le_antisymm (bilinSpan_le_iff.mpr fun u hu v hv ↦ ?_)
    (bilinSpan_le_iff.mpr fun v hv u hu ↦ ?_)
  · rw [hsymm]
    exact apply_mem_bilinSpan hv hu
  · rw [hsymm]
    exact apply_mem_bilinSpan hu hv

/-- Symmetry of `bilinSpan` for a skew-symmetric bilinear map. -/
theorem bilinSpan_comm_of_skew {f : P →ₗ[K] P →ₗ[K] P} (hskew : ∀ x y, f x y = -f y x)
    (U V : Submodule K P) : bilinSpan f U V = bilinSpan f V U := by
  refine le_antisymm (bilinSpan_le_iff.mpr fun u hu v hv ↦ ?_)
    (bilinSpan_le_iff.mpr fun v hv u hu ↦ ?_)
  · rw [hskew]
    exact Submodule.neg_mem _ (apply_mem_bilinSpan hv hu)
  · rw [hskew]
    exact Submodule.neg_mem _ (apply_mem_bilinSpan hu hv)

/-- `bilinSpan` for a zero bilinear map is `⊥`. -/
@[simp]
theorem bilinSpan_zero (U V : Submodule K P) :
    bilinSpan (0 : P →ₗ[K] P →ₗ[K] P) U V = ⊥ := by
  rw [bilinSpan_eq_bot_iff]
  intro _ _ _ _
  rfl

/-- Induction principle for elements of `bilinSpan f U V`. -/
theorem bilinSpan_induction {f : P →ₗ[K] P →ₗ[K] P} {U V : Submodule K P}
    {motive : P → Prop} {x : P} (hx : x ∈ bilinSpan f U V)
    (hgen : ∀ u ∈ U, ∀ v ∈ V, motive (f u v))
    (hzero : motive 0)
    (hadd : ∀ a b, motive a → motive b → motive (a + b))
    (hsmul : ∀ (c : K) a, motive a → motive (c • a)) : motive x := by
  rw [bilinSpan_def] at hx
  refine Submodule.span_induction ?_ hzero (fun a b _ _ ha hb ↦ hadd a b ha hb)
    (fun c a _ ha ↦ hsmul c a ha) hx
  rintro _ ⟨u, hu, v, hv, rfl⟩
  exact hgen u hu v hv

end BilinSpan

/-! ### 2. Dialgebra Subalgebras -/

section DialgebraSubalgebra

variable {K P : Type*} [CommRing K] [AddCommGroup P] [Module K P]

/-- A subalgebra of a dialgebra `(P, M, B)` is a `K`-subspace closed under both `M` and `B`. -/
structure DialgebraSubalgebra (M B : P →ₗ[K] P →ₗ[K] P) extends Submodule K P where
  /-- Closure under the first bilinear operation `M`. -/
  mul_mem' : ∀ {x y : P}, x ∈ carrier → y ∈ carrier → M x y ∈ carrier
  /-- Closure under the second bilinear operation `B`. -/
  br_mem' : ∀ {x y : P}, x ∈ carrier → y ∈ carrier → B x y ∈ carrier

namespace DialgebraSubalgebra

variable {M B : P →ₗ[K] P →ₗ[K] P}

/-- `SetLike` instance for `DialgebraSubalgebra`. -/
instance instSetLike : SetLike (DialgebraSubalgebra M B) P where
  coe A := A.carrier
  coe_injective := fun A₁ A₂ h ↦ by
    cases A₁ with
    | mk s₁ _ _ =>
      cases A₂ with
      | mk s₂ _ _ =>
        congr
        exact SetLike.coe_injective h

/-- Extensionality for dialgebra subalgebras. -/
@[ext]
theorem ext {A₁ A₂ : DialgebraSubalgebra M B} (h : ∀ x, x ∈ A₁ ↔ x ∈ A₂) : A₁ = A₂ :=
  SetLike.ext h

/-- Coercion of a dialgebra subalgebra to its underlying `Submodule` has the same elements. -/
@[simp]
theorem mem_toSubmodule {A : DialgebraSubalgebra M B} {x : P} :
    x ∈ A.toSubmodule ↔ x ∈ A := by rfl

/-- `toSubmodule` is injective on `DialgebraSubalgebra`. -/
theorem toSubmodule_injective :
    Function.Injective (DialgebraSubalgebra.toSubmodule (M := M) (B := B)) :=
  fun _ _ h ↦ ext fun x ↦ by rw [← mem_toSubmodule, ← mem_toSubmodule, h]

/-- `PartialOrder` on `DialgebraSubalgebra` induced by inclusion of underlying submodules. -/
instance instPartialOrder : PartialOrder (DialgebraSubalgebra M B) :=
  PartialOrder.lift DialgebraSubalgebra.toSubmodule toSubmodule_injective

/-- Zero lies in every dialgebra subalgebra. -/
theorem zero_mem (A : DialgebraSubalgebra M B) : (0 : P) ∈ A := A.toSubmodule.zero_mem

/-- Dialgebra subalgebras are closed under addition. -/
theorem add_mem (A : DialgebraSubalgebra M B) {x y : P} (hx : x ∈ A) (hy : y ∈ A) :
    x + y ∈ A := A.toSubmodule.add_mem hx hy

/-- Dialgebra subalgebras are closed under negation. -/
theorem neg_mem (A : DialgebraSubalgebra M B) {x : P} (hx : x ∈ A) : -x ∈ A :=
  A.toSubmodule.neg_mem hx

/-- Dialgebra subalgebras are closed under subtraction. -/
theorem sub_mem (A : DialgebraSubalgebra M B) {x y : P} (hx : x ∈ A) (hy : y ∈ A) :
    x - y ∈ A := A.toSubmodule.sub_mem hx hy

/-- Dialgebra subalgebras are closed under scalar multiplication. -/
theorem smul_mem (A : DialgebraSubalgebra M B) (c : K) {x : P} (hx : x ∈ A) :
    c • x ∈ A := A.toSubmodule.smul_mem c hx

/-- Dialgebra subalgebras are closed under `M`. -/
theorem mul_mem (A : DialgebraSubalgebra M B) {x y : P} (hx : x ∈ A) (hy : y ∈ A) :
    M x y ∈ A := A.mul_mem' hx hy

/-- Dialgebra subalgebras are closed under `B`. -/
theorem br_mem (A : DialgebraSubalgebra M B) {x y : P} (hx : x ∈ A) (hy : y ∈ A) :
    B x y ∈ A := A.br_mem' hx hy

/-- Characterization of the order on `DialgebraSubalgebra` via `toSubmodule`. -/
theorem le_iff_toSubmodule_le {A₁ A₂ : DialgebraSubalgebra M B} :
    A₁ ≤ A₂ ↔ A₁.toSubmodule ≤ A₂.toSubmodule := Iff.rfl

/-- Strict order on `DialgebraSubalgebra` via `toSubmodule`. -/
theorem lt_iff_toSubmodule_lt {A₁ A₂ : DialgebraSubalgebra M B} :
    A₁ < A₂ ↔ A₁.toSubmodule < A₂.toSubmodule := Iff.rfl

/-- Elementwise order characterization for `DialgebraSubalgebra`. -/
theorem le_def {A₁ A₂ : DialgebraSubalgebra M B} : A₁ ≤ A₂ ↔ ∀ x ∈ A₁, x ∈ A₂ := Iff.rfl

/-- `InfSet` instance on `DialgebraSubalgebra`. -/
instance instInfSet : InfSet (DialgebraSubalgebra M B) where
  sInf S :=
    { toSubmodule := sInf (DialgebraSubalgebra.toSubmodule '' S)
      mul_mem' := fun hx hy ↦ by
        change _ ∈ sInf (DialgebraSubalgebra.toSubmodule '' S) at hx hy ⊢
        rw [Submodule.mem_sInf] at hx hy ⊢
        rintro _ ⟨A, hA, rfl⟩
        exact A.mul_mem (hx A.toSubmodule ⟨A, hA, rfl⟩) (hy A.toSubmodule ⟨A, hA, rfl⟩)
      br_mem' := fun hx hy ↦ by
        change _ ∈ sInf (DialgebraSubalgebra.toSubmodule '' S) at hx hy ⊢
        rw [Submodule.mem_sInf] at hx hy ⊢
        rintro _ ⟨A, hA, rfl⟩
        exact A.br_mem (hx A.toSubmodule ⟨A, hA, rfl⟩) (hy A.toSubmodule ⟨A, hA, rfl⟩) }

/-- Membership in `sInf` of dialgebra subalgebras. -/
@[simp]
theorem mem_sInf {S : Set (DialgebraSubalgebra M B)} {x : P} :
    x ∈ sInf S ↔ ∀ A ∈ S, x ∈ A := by
  change x ∈ sInf (DialgebraSubalgebra.toSubmodule '' S) ↔ ∀ A ∈ S, x ∈ A
  rw [Submodule.mem_sInf]
  constructor
  · intro h A hA
    exact h A.toSubmodule ⟨A, hA, rfl⟩
  · rintro h _ ⟨A, hA, rfl⟩
    exact h A hA

/-- `CompleteLattice` structure on `DialgebraSubalgebra M B`. -/
instance instCompleteLattice : CompleteLattice (DialgebraSubalgebra M B) :=
  completeLatticeOfInf (DialgebraSubalgebra M B) fun _ ↦
    ⟨fun A hA _ hx ↦ mem_sInf.mp hx A hA,
     fun _ hB _ hx ↦ mem_sInf.mpr fun _ hA ↦ hB hA hx⟩

/-- Membership in `⊥` subalgebra. -/
@[simp]
theorem mem_bot {x : P} : x ∈ (⊥ : DialgebraSubalgebra M B) ↔ x = 0 := by
  constructor
  · intro hx
    let Z : DialgebraSubalgebra M B :=
      { toSubmodule := ⊥
        mul_mem' := fun {a _} ha _ ↦ by
          have ha0 : a = 0 := (Submodule.mem_bot K).mp ha
          simp [ha0]
        br_mem' := fun {a _} ha _ ↦ by
          have ha0 : a = 0 := (Submodule.mem_bot K).mp ha
          simp [ha0] }
    have h0 : (⊥ : DialgebraSubalgebra M B) ≤ Z := bot_le
    exact (Submodule.mem_bot K).mp (h0 hx)
  · rintro rfl
    exact zero_mem ⊥

/-- Membership in `⊤` subalgebra. -/
@[simp]
theorem mem_top (x : P) : x ∈ (⊤ : DialgebraSubalgebra M B) := by
  let T : DialgebraSubalgebra M B :=
    { toSubmodule := ⊤
      mul_mem' := fun _ _ ↦ trivial
      br_mem' := fun _ _ ↦ trivial }
  have htop : T ≤ ⊤ := le_top
  exact htop trivial

/-- Membership in the infimum of two dialgebra subalgebras. -/
@[simp]
theorem mem_inf {A₁ A₂ : DialgebraSubalgebra M B} {x : P} :
    x ∈ A₁ ⊓ A₂ ↔ x ∈ A₁ ∧ x ∈ A₂ := by
  constructor
  · intro hx
    exact ⟨(inf_le_left : A₁ ⊓ A₂ ≤ A₁) hx, (inf_le_right : A₁ ⊓ A₂ ≤ A₂) hx⟩
  · rintro ⟨h1, h2⟩
    let I : DialgebraSubalgebra M B :=
      { toSubmodule := A₁.toSubmodule ⊓ A₂.toSubmodule
        mul_mem' := fun ha hb ↦ ⟨A₁.mul_mem ha.1 hb.1, A₂.mul_mem ha.2 hb.2⟩
        br_mem' := fun ha hb ↦ ⟨A₁.br_mem ha.1 hb.1, A₂.br_mem ha.2 hb.2⟩ }
    have hle : I ≤ A₁ ⊓ A₂ := le_inf (fun _ h ↦ h.1) (fun _ h ↦ h.2)
    exact hle ⟨h1, h2⟩

/-- Underlying submodule of `⊥`. -/
@[simp]
theorem toSubmodule_bot : (⊥ : DialgebraSubalgebra M B).toSubmodule = ⊥ := by
  ext x
  simp

/-- Underlying submodule of `⊤`. -/
@[simp]
theorem toSubmodule_top : (⊤ : DialgebraSubalgebra M B).toSubmodule = ⊤ := by
  ext x
  simp

/-- Underlying submodule of `A₁ ⊓ A₂`. -/
@[simp]
theorem toSubmodule_inf (A₁ A₂ : DialgebraSubalgebra M B) :
    (A₁ ⊓ A₂).toSubmodule = A₁.toSubmodule ⊓ A₂.toSubmodule := by
  ext x
  simp

/-- Underlying submodule of `sInf S`. -/
@[simp]
theorem toSubmodule_sInf (S : Set (DialgebraSubalgebra M B)) :
    (sInf S).toSubmodule = sInf (DialgebraSubalgebra.toSubmodule '' S) := by
  ext x
  simp only [mem_toSubmodule, mem_sInf, Submodule.mem_sInf, Set.mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]

/-- `AddCommGroup` on the subtype `↥A` of a dialgebra subalgebra. -/
instance instAddCommGroup (A : DialgebraSubalgebra M B) : AddCommGroup ↥A :=
  A.toSubmodule.addCommGroup

/-- `Module K` on the subtype `↥A` of a dialgebra subalgebra. -/
instance instModule (A : DialgebraSubalgebra M B) : Module K ↥A :=
  A.toSubmodule.module

/-- Coercion of zero in `↥A`. -/
@[simp]
theorem coe_zero (A : DialgebraSubalgebra M B) : ((0 : ↥A) : P) = 0 := rfl

/-- Coercion of addition in `↥A`. -/
@[simp]
theorem coe_add {A : DialgebraSubalgebra M B} (x y : ↥A) :
    ((x + y : ↥A) : P) = x.1 + y.1 := rfl

/-- Coercion of negation in `↥A`. -/
@[simp]
theorem coe_neg {A : DialgebraSubalgebra M B} (x : ↥A) : ((-x : ↥A) : P) = -x.1 := rfl

/-- Coercion of subtraction in `↥A`. -/
@[simp]
theorem coe_sub {A : DialgebraSubalgebra M B} (x y : ↥A) :
    ((x - y : ↥A) : P) = x.1 - y.1 := rfl

/-- Coercion of `ℕ`-scalar multiplication in `↥A`. -/
@[simp]
theorem coe_nsmul {A : DialgebraSubalgebra M B} (n : ℕ) (x : ↥A) :
    ((n • x : ↥A) : P) = n • x.1 := rfl

/-- Coercion of `K`-scalar multiplication in `↥A`. -/
@[simp]
theorem coe_smul {A : DialgebraSubalgebra M B} (c : K) (x : ↥A) :
    ((c • x : ↥A) : P) = c • x.1 := rfl

/-- Restriction of the first bilinear map `M` to a dialgebra subalgebra `A`. -/
def restrictMul (A : DialgebraSubalgebra M B) : ↥A →ₗ[K] ↥A →ₗ[K] ↥A :=
  LinearMap.mk₂ K
    (fun x y ↦ ⟨M x.1 y.1, A.mul_mem x.2 y.2⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp))

/-- Evaluation of `restrictMul`. -/
@[simp]
theorem coe_restrictMul (A : DialgebraSubalgebra M B) (x y : ↥A) :
    (A.restrictMul x y : P) = M x.1 y.1 :=
  rfl

/-- Restriction of the second bilinear map `B` to a dialgebra subalgebra `A`. -/
def restrictBr (A : DialgebraSubalgebra M B) : ↥A →ₗ[K] ↥A →ₗ[K] ↥A :=
  LinearMap.mk₂ K
    (fun x y ↦ ⟨B x.1 y.1, A.br_mem x.2 y.2⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp))

/-- Evaluation of `restrictBr`. -/
@[simp]
theorem coe_restrictBr (A : DialgebraSubalgebra M B) (x y : ↥A) :
    (A.restrictBr x y : P) = B x.1 y.1 :=
  rfl

/-- Pushforward of a subalgebra of `↥A` into `P`. -/
def mapSubtype (A : DialgebraSubalgebra M B)
    (S : DialgebraSubalgebra A.restrictMul A.restrictBr) : DialgebraSubalgebra M B where
  toSubmodule := S.toSubmodule.map A.toSubmodule.subtype
  mul_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨A.restrictMul x y, S.mul_mem hx hy, A.coe_restrictMul x y⟩
  br_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨A.restrictBr x y, S.br_mem hx hy, A.coe_restrictBr x y⟩

/-- Membership in `mapSubtype`. -/
@[simp]
theorem mem_mapSubtype {A : DialgebraSubalgebra M B}
    {S : DialgebraSubalgebra A.restrictMul A.restrictBr} {x : P} :
    x ∈ A.mapSubtype S ↔ ∃ hx : x ∈ A, (⟨x, hx⟩ : ↥A) ∈ S := by
  change x ∈ S.toSubmodule.map A.toSubmodule.subtype ↔ _
  simp only [Submodule.mem_map, Submodule.coe_subtype]
  constructor
  · rintro ⟨⟨y, hy⟩, hS, rfl⟩
    exact ⟨hy, hS⟩
  · rintro ⟨hx, hS⟩
    exact ⟨⟨x, hx⟩, hS, rfl⟩

/-- `mapSubtype A S ≤ A`. -/
theorem mapSubtype_le (A : DialgebraSubalgebra M B)
    (S : DialgebraSubalgebra A.restrictMul A.restrictBr) : A.mapSubtype S ≤ A :=
  fun _ hx ↦ (mem_mapSubtype.mp hx).1

/-- Pullback of a subalgebra of `P` to `↥A`. -/
def comapSubtype (A : DialgebraSubalgebra M B) (S : DialgebraSubalgebra M B) :
    DialgebraSubalgebra A.restrictMul A.restrictBr where
  toSubmodule := S.toSubmodule.comap A.toSubmodule.subtype
  mul_mem' := fun hx hy ↦ by
    change ((A.restrictMul _ _ : ↥A) : P) ∈ S
    rw [coe_restrictMul]
    exact S.mul_mem hx hy
  br_mem' := fun hx hy ↦ by
    change ((A.restrictBr _ _ : ↥A) : P) ∈ S
    rw [coe_restrictBr]
    exact S.br_mem hx hy

/-- Membership in `comapSubtype`. -/
@[simp]
theorem mem_comapSubtype {A S : DialgebraSubalgebra M B} {x : ↥A} :
    x ∈ A.comapSubtype S ↔ (x : P) ∈ S :=
  Iff.rfl

end DialgebraSubalgebra

end DialgebraSubalgebra

/-! ### 3. Transposed Poisson Structure on Subalgebras -/

section SubalgebraTP

variable {K P : Type*} [CommRing K] [NonUnitalCommRing P] [Module K P]
variable [IsScalarTower K P P] [SMulCommClass K P P]

namespace DialgebraSubalgebra

variable {B : P →ₗ[K] P →ₗ[K] P}

/-- `NonUnitalCommRing` structure on a subalgebra of `(P, ·, B)`. -/
instance instNonUnitalCommRing (A : DialgebraSubalgebra (LinearMap.mul K P) B) :
    NonUnitalCommRing ↥A where
  toAddCommGroup := A.instAddCommGroup
  mul x y := ⟨x.1 * y.1, A.mul_mem x.2 y.2⟩
  left_distrib x y z := Subtype.ext (mul_add x.1 y.1 z.1)
  right_distrib x y z := Subtype.ext (add_mul x.1 y.1 z.1)
  zero_mul x := Subtype.ext (zero_mul x.1)
  mul_zero x := Subtype.ext (mul_zero x.1)
  mul_assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)
  mul_comm x y := Subtype.ext (mul_comm x.1 y.1)

/-- Multiplication in `↥A` agrees with multiplication in `P`. -/
@[simp]
theorem coe_mul (A : DialgebraSubalgebra (LinearMap.mul K P) B) (x y : ↥A) :
    ((x * y : ↥A) : P) = x.1 * y.1 := rfl

/-- `IsScalarTower` on a subalgebra `↥A`. -/
instance instIsScalarTower (A : DialgebraSubalgebra (LinearMap.mul K P) B) :
    IsScalarTower K ↥A ↥A where
  smul_assoc c x y := Subtype.ext (smul_mul_assoc c x.1 y.1)

/-- `SMulCommClass` on a subalgebra `↥A`. -/
instance instSMulCommClass (A : DialgebraSubalgebra (LinearMap.mul K P) B) :
    SMulCommClass K ↥A ↥A where
  smul_comm c x y := Subtype.ext (mul_smul_comm c x.1 y.1).symm

/-- `LinearMap.mul K ↥A` equals `A.restrictMul`. -/
@[simp]
theorem linearMap_mul_eq_restrictMul (A : DialgebraSubalgebra (LinearMap.mul K P) B) :
    LinearMap.mul K ↥A = A.restrictMul := by
  ext x y
  simp

/-- The restricted bracket on a subalgebra of a transposed Poisson algebra is transposed Poisson. -/
theorem isTransposedPoissonBracket_restrictBr
    {A : DialgebraSubalgebra (LinearMap.mul K P) B}
    (hB : B.IsTransposedPoissonBracket) : A.restrictBr.IsTransposedPoissonBracket := by
  rw [LinearMap.isTransposedPoissonBracket_iff, LinearMap.isLieBracket_iff,
    LinearMap.isTransposedLeibniz_iff]
  refine ⟨⟨fun x ↦ Subtype.ext (by simp [hB.apply_self]),
    fun x y z ↦ Subtype.ext (by simp [hB.jacobi])⟩,
    fun x y z ↦ Subtype.ext ?_⟩
  simp only [coe_nsmul, coe_mul, coe_restrictBr, coe_add]
  exact hB.transposedLeibniz x.1 y.1 z.1

end DialgebraSubalgebra

end SubalgebraTP

/-! ### 4. Dialgebra Ideals -/

section DialgebraIdeal

variable {K P : Type*} [CommRing K] [AddCommGroup P] [Module K P]

/-- An ideal of a dialgebra `(P, M, B)` is a `K`-subspace absorbing left and right products under
both `M` and `B`. -/
structure DialgebraIdeal (M B : P →ₗ[K] P →ₗ[K] P) extends Submodule K P where
  /-- Absorption of `M` on the left. -/
  mul_mem_left' : ∀ (p : P) {x : P}, x ∈ carrier → M p x ∈ carrier
  /-- Absorption of `M` on the right. -/
  mul_mem_right' : ∀ {x : P} (p : P), x ∈ carrier → M x p ∈ carrier
  /-- Absorption of `B` on the left. -/
  br_mem_left' : ∀ (p : P) {x : P}, x ∈ carrier → B p x ∈ carrier
  /-- Absorption of `B` on the right. -/
  br_mem_right' : ∀ {x : P} (p : P), x ∈ carrier → B x p ∈ carrier

namespace DialgebraIdeal

variable {M B : P →ₗ[K] P →ₗ[K] P}

/-- `SetLike` instance for `DialgebraIdeal`. -/
instance instSetLike : SetLike (DialgebraIdeal M B) P where
  coe I := I.carrier
  coe_injective := fun I₁ I₂ h ↦ by
    cases I₁ with
    | mk s₁ _ _ _ _ =>
      cases I₂ with
      | mk s₂ _ _ _ _ =>
        congr
        exact SetLike.coe_injective h

/-- Extensionality for dialgebra ideals. -/
@[ext]
theorem ext {I₁ I₂ : DialgebraIdeal M B} (h : ∀ x, x ∈ I₁ ↔ x ∈ I₂) : I₁ = I₂ :=
  SetLike.ext h

/-- Coercion to `Submodule` preserves membership. -/
@[simp]
theorem mem_toSubmodule {I : DialgebraIdeal M B} {x : P} :
    x ∈ I.toSubmodule ↔ x ∈ I := by rfl

/-- `toSubmodule` is injective on `DialgebraIdeal`. -/
theorem toSubmodule_injective :
    Function.Injective (DialgebraIdeal.toSubmodule (M := M) (B := B)) :=
  fun _ _ h ↦ ext fun x ↦ by rw [← mem_toSubmodule, ← mem_toSubmodule, h]

/-- `PartialOrder` on `DialgebraIdeal` induced by inclusion of underlying submodules. -/
instance instPartialOrder : PartialOrder (DialgebraIdeal M B) :=
  PartialOrder.lift DialgebraIdeal.toSubmodule toSubmodule_injective

/-- Zero lies in every dialgebra ideal. -/
theorem zero_mem (I : DialgebraIdeal M B) : (0 : P) ∈ I := I.toSubmodule.zero_mem

/-- Addition closure for dialgebra ideals. -/
theorem add_mem (I : DialgebraIdeal M B) {x y : P} (hx : x ∈ I) (hy : y ∈ I) :
    x + y ∈ I := I.toSubmodule.add_mem hx hy

/-- Negation closure for dialgebra ideals. -/
theorem neg_mem (I : DialgebraIdeal M B) {x : P} (hx : x ∈ I) : -x ∈ I :=
  I.toSubmodule.neg_mem hx

/-- Subtraction closure for dialgebra ideals. -/
theorem sub_mem (I : DialgebraIdeal M B) {x y : P} (hx : x ∈ I) (hy : y ∈ I) :
    x - y ∈ I := I.toSubmodule.sub_mem hx hy

/-- Scalar closure for dialgebra ideals. -/
theorem smul_mem (I : DialgebraIdeal M B) (c : K) {x : P} (hx : x ∈ I) :
    c • x ∈ I := I.toSubmodule.smul_mem c hx

/-- Left `M`-absorption for dialgebra ideals. -/
theorem mul_mem_left (I : DialgebraIdeal M B) (p : P) {x : P} (hx : x ∈ I) : M p x ∈ I :=
  I.mul_mem_left' p hx

/-- Right `M`-absorption for dialgebra ideals. -/
theorem mul_mem_right (I : DialgebraIdeal M B) {x : P} (p : P) (hx : x ∈ I) : M x p ∈ I :=
  I.mul_mem_right' p hx

/-- Left `B`-absorption for dialgebra ideals. -/
theorem br_mem_left (I : DialgebraIdeal M B) (p : P) {x : P} (hx : x ∈ I) : B p x ∈ I :=
  I.br_mem_left' p hx

/-- Right `B`-absorption for dialgebra ideals. -/
theorem br_mem_right (I : DialgebraIdeal M B) {x : P} (p : P) (hx : x ∈ I) : B x p ∈ I :=
  I.br_mem_right' p hx

/-- Every dialgebra ideal is a dialgebra subalgebra. -/
def toSubalgebra (I : DialgebraIdeal M B) : DialgebraSubalgebra M B where
  toSubmodule := I.toSubmodule
  mul_mem' := fun hx _ ↦ I.mul_mem_right _ hx
  br_mem' := fun hx _ ↦ I.br_mem_right _ hx

/-- Membership in `I.toSubalgebra`. -/
@[simp]
theorem mem_toSubalgebra {I : DialgebraIdeal M B} {x : P} :
    x ∈ I.toSubalgebra ↔ x ∈ I :=
  Iff.rfl

/-- Underlying submodule of `I.toSubalgebra` is `I.toSubmodule`. -/
@[simp]
theorem toSubalgebra_toSubmodule (I : DialgebraIdeal M B) :
    I.toSubalgebra.toSubmodule = I.toSubmodule :=
  rfl

/-- `toSubalgebra` is injective on `DialgebraIdeal`. -/
theorem toSubalgebra_injective :
    Function.Injective (DialgebraIdeal.toSubalgebra (M := M) (B := B)) :=
  fun _ _ h ↦ ext fun x ↦ by rw [← mem_toSubalgebra, ← mem_toSubalgebra, h]

/-- Order on `DialgebraIdeal` matches `toSubmodule`. -/
theorem le_iff_toSubmodule_le {I₁ I₂ : DialgebraIdeal M B} :
    I₁ ≤ I₂ ↔ I₁.toSubmodule ≤ I₂.toSubmodule := Iff.rfl

/-- `SupSet` instance on `DialgebraIdeal` given by the submodule supremum. -/
instance instSupSet : SupSet (DialgebraIdeal M B) where
  sSup S :=
    { toSubmodule := sSup (DialgebraIdeal.toSubmodule '' S)
      mul_mem_left' := fun p {x} hx ↦ by
        change x ∈ sSup (DialgebraIdeal.toSubmodule '' S) at hx
        have hle : sSup (DialgebraIdeal.toSubmodule '' S) ≤
            (sSup (DialgebraIdeal.toSubmodule '' S)).comap (M p) := by
          refine sSup_le ?_
          rintro _ ⟨I, hI, rfl⟩ y hy
          exact le_sSup (Set.mem_image_of_mem DialgebraIdeal.toSubmodule hI) (I.mul_mem_left p hy)
        exact hle hx
      mul_mem_right' := fun {x} p hx ↦ by
        change x ∈ sSup (DialgebraIdeal.toSubmodule '' S) at hx
        have hle : sSup (DialgebraIdeal.toSubmodule '' S) ≤
            (sSup (DialgebraIdeal.toSubmodule '' S)).comap (M.flip p) := by
          refine sSup_le ?_
          rintro _ ⟨I, hI, rfl⟩ y hy
          exact le_sSup (Set.mem_image_of_mem DialgebraIdeal.toSubmodule hI) (I.mul_mem_right p hy)
        exact hle hx
      br_mem_left' := fun p {x} hx ↦ by
        change x ∈ sSup (DialgebraIdeal.toSubmodule '' S) at hx
        have hle : sSup (DialgebraIdeal.toSubmodule '' S) ≤
            (sSup (DialgebraIdeal.toSubmodule '' S)).comap (B p) := by
          refine sSup_le ?_
          rintro _ ⟨I, hI, rfl⟩ y hy
          exact le_sSup (Set.mem_image_of_mem DialgebraIdeal.toSubmodule hI) (I.br_mem_left p hy)
        exact hle hx
      br_mem_right' := fun {x} p hx ↦ by
        change x ∈ sSup (DialgebraIdeal.toSubmodule '' S) at hx
        have hle : sSup (DialgebraIdeal.toSubmodule '' S) ≤
            (sSup (DialgebraIdeal.toSubmodule '' S)).comap (B.flip p) := by
          refine sSup_le ?_
          rintro _ ⟨I, hI, rfl⟩ y hy
          exact le_sSup (Set.mem_image_of_mem DialgebraIdeal.toSubmodule hI) (I.br_mem_right p hy)
        exact hle hx }

/-- `CompleteLattice` on `DialgebraIdeal M B`. -/
instance instCompleteLattice : CompleteLattice (DialgebraIdeal M B) :=
  completeLatticeOfSup (DialgebraIdeal M B) fun S ↦
    ⟨fun I hI x hx ↦ by
        change x ∈ sSup (DialgebraIdeal.toSubmodule '' S)
        exact le_sSup (Set.mem_image_of_mem DialgebraIdeal.toSubmodule hI) hx,
     fun J hJ x hx ↦ by
        change x ∈ sSup (DialgebraIdeal.toSubmodule '' S) at hx
        have hle : sSup (DialgebraIdeal.toSubmodule '' S) ≤ J.toSubmodule := by
          refine sSup_le ?_
          rintro _ ⟨I, hI, rfl⟩
          exact hJ hI
        exact hle hx⟩

/-- Underlying submodule of `sSup` of ideals. -/
@[simp]
theorem toSubmodule_sSup (S : Set (DialgebraIdeal M B)) :
    (sSup S).toSubmodule = sSup (DialgebraIdeal.toSubmodule '' S) := rfl

/-- Underlying submodule of `I₁ ⊔ I₂`. -/
@[simp]
theorem toSubmodule_sup (I₁ I₂ : DialgebraIdeal M B) :
    (I₁ ⊔ I₂).toSubmodule = I₁.toSubmodule ⊔ I₂.toSubmodule := by
  have h1 : (I₁ ⊔ I₂).toSubmodule ≤ I₁.toSubmodule ⊔ I₂.toSubmodule := by
    let S : DialgebraIdeal M B :=
      { toSubmodule := I₁.toSubmodule ⊔ I₂.toSubmodule
        mul_mem_left' := fun p {_} hx ↦ by
          rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
          rw [map_add]
          exact Submodule.add_mem_sup (I₁.mul_mem_left p ha) (I₂.mul_mem_left p hb)
        mul_mem_right' := fun {_} p hx ↦ by
          rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
          rw [map_add, LinearMap.add_apply]
          exact Submodule.add_mem_sup (I₁.mul_mem_right p ha) (I₂.mul_mem_right p hb)
        br_mem_left' := fun p {_} hx ↦ by
          rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
          rw [map_add]
          exact Submodule.add_mem_sup (I₁.br_mem_left p ha) (I₂.br_mem_left p hb)
        br_mem_right' := fun {_} p hx ↦ by
          rcases Submodule.mem_sup.mp hx with ⟨a, ha, b, hb, rfl⟩
          rw [map_add, LinearMap.add_apply]
          exact Submodule.add_mem_sup (I₁.br_mem_right p ha) (I₂.br_mem_right p hb) }
    have hle : I₁ ⊔ I₂ ≤ S := sup_le (fun _ h ↦ Submodule.mem_sup_left h)
      (fun _ h ↦ Submodule.mem_sup_right h)
    exact hle
  exact le_antisymm h1 (sup_le (le_sup_left : I₁ ≤ I₁ ⊔ I₂) (le_sup_right : I₂ ≤ I₁ ⊔ I₂))

/-- Underlying submodule of `⊥`. -/
@[simp]
theorem toSubmodule_bot : (⊥ : DialgebraIdeal M B).toSubmodule = ⊥ := by
  refine eq_bot_iff.mpr ?_
  let Z : DialgebraIdeal M B :=
    { toSubmodule := ⊥
      mul_mem_left' := fun _ {x} hx ↦ by
        have hx0 : x = 0 := (Submodule.mem_bot K).mp hx
        simp [hx0]
      mul_mem_right' := fun {x} _ hx ↦ by
        have hx0 : x = 0 := (Submodule.mem_bot K).mp hx
        simp [hx0]
      br_mem_left' := fun _ {x} hx ↦ by
        have hx0 : x = 0 := (Submodule.mem_bot K).mp hx
        simp [hx0]
      br_mem_right' := fun {x} _ hx ↦ by
        have hx0 : x = 0 := (Submodule.mem_bot K).mp hx
        simp [hx0] }
  exact (bot_le : (⊥ : DialgebraIdeal M B) ≤ Z)

/-- Underlying submodule of `⊤`. -/
@[simp]
theorem toSubmodule_top : (⊤ : DialgebraIdeal M B).toSubmodule = ⊤ := by
  refine eq_top_iff.mpr ?_
  let T : DialgebraIdeal M B :=
    { toSubmodule := ⊤
      mul_mem_left' := fun _ {_} _ ↦ trivial
      mul_mem_right' := fun {_} _ _ ↦ trivial
      br_mem_left' := fun _ {_} _ ↦ trivial
      br_mem_right' := fun {_} _ _ ↦ trivial }
  exact (le_top : T ≤ ⊤)

/-- Membership in `⊥` ideal. -/
@[simp]
theorem mem_bot {x : P} : x ∈ (⊥ : DialgebraIdeal M B) ↔ x = 0 := by
  rw [← mem_toSubmodule, toSubmodule_bot, Submodule.mem_bot]

/-- Membership in `⊤` ideal. -/
@[simp]
theorem mem_top (x : P) : x ∈ (⊤ : DialgebraIdeal M B) := by
  rw [← mem_toSubmodule, toSubmodule_top]
  trivial

/-- Underlying submodule of `I₁ ⊓ I₂`. -/
@[simp]
theorem toSubmodule_inf (I₁ I₂ : DialgebraIdeal M B) :
    (I₁ ⊓ I₂).toSubmodule = I₁.toSubmodule ⊓ I₂.toSubmodule := by
  refine le_antisymm (le_inf (inf_le_left : I₁ ⊓ I₂ ≤ I₁) (inf_le_right : I₁ ⊓ I₂ ≤ I₂)) ?_
  let J : DialgebraIdeal M B :=
    { toSubmodule := I₁.toSubmodule ⊓ I₂.toSubmodule
      mul_mem_left' := fun p {_} hx ↦ ⟨I₁.mul_mem_left p hx.1, I₂.mul_mem_left p hx.2⟩
      mul_mem_right' := fun {_} p hx ↦ ⟨I₁.mul_mem_right p hx.1, I₂.mul_mem_right p hx.2⟩
      br_mem_left' := fun p {_} hx ↦ ⟨I₁.br_mem_left p hx.1, I₂.br_mem_left p hx.2⟩
      br_mem_right' := fun {_} p hx ↦ ⟨I₁.br_mem_right p hx.1, I₂.br_mem_right p hx.2⟩ }
  exact (le_inf (show J ≤ I₁ from fun _ hx ↦ hx.1) (show J ≤ I₂ from fun _ hx ↦ hx.2))

/-- Membership in `I₁ ⊓ I₂`. -/
@[simp]
theorem mem_inf {I₁ I₂ : DialgebraIdeal M B} {x : P} :
    x ∈ I₁ ⊓ I₂ ↔ x ∈ I₁ ∧ x ∈ I₂ := by
  rw [← mem_toSubmodule, toSubmodule_inf, Submodule.mem_inf]
  rfl

/-- Membership in `I₁ ⊔ I₂`. -/
theorem mem_sup {I₁ I₂ : DialgebraIdeal M B} {x : P} :
    x ∈ I₁ ⊔ I₂ ↔ ∃ a ∈ I₁, ∃ b ∈ I₂, a + b = x := by
  rw [← mem_toSubmodule, toSubmodule_sup, Submodule.mem_sup]
  rfl

/-- Membership in `sInf S` of ideals. -/
@[simp]
theorem mem_sInf {S : Set (DialgebraIdeal M B)} {x : P} :
    x ∈ sInf S ↔ ∀ I ∈ S, x ∈ I := by
  constructor
  · intro hx I hI
    exact sInf_le hI hx
  · intro hx
    let J : DialgebraIdeal M B :=
      { toSubmodule := sInf (DialgebraIdeal.toSubmodule '' S)
        mul_mem_left' := fun p {y} hy ↦ by
          change y ∈ sInf (DialgebraIdeal.toSubmodule '' S) at hy
          change M p y ∈ sInf (DialgebraIdeal.toSubmodule '' S)
          rw [Submodule.mem_sInf] at hy ⊢
          rintro _ ⟨I, hI, rfl⟩
          exact I.mul_mem_left p (hy I.toSubmodule ⟨I, hI, rfl⟩)
        mul_mem_right' := fun {y} p hy ↦ by
          change y ∈ sInf (DialgebraIdeal.toSubmodule '' S) at hy
          change M y p ∈ sInf (DialgebraIdeal.toSubmodule '' S)
          rw [Submodule.mem_sInf] at hy ⊢
          rintro _ ⟨I, hI, rfl⟩
          exact I.mul_mem_right p (hy I.toSubmodule ⟨I, hI, rfl⟩)
        br_mem_left' := fun p {y} hy ↦ by
          change y ∈ sInf (DialgebraIdeal.toSubmodule '' S) at hy
          change B p y ∈ sInf (DialgebraIdeal.toSubmodule '' S)
          rw [Submodule.mem_sInf] at hy ⊢
          rintro _ ⟨I, hI, rfl⟩
          exact I.br_mem_left p (hy I.toSubmodule ⟨I, hI, rfl⟩)
        br_mem_right' := fun {y} p hy ↦ by
          change y ∈ sInf (DialgebraIdeal.toSubmodule '' S) at hy
          change B y p ∈ sInf (DialgebraIdeal.toSubmodule '' S)
          rw [Submodule.mem_sInf] at hy ⊢
          rintro _ ⟨I, hI, rfl⟩
          exact I.br_mem_right p (hy I.toSubmodule ⟨I, hI, rfl⟩) }
    have hle : J ≤ sInf S := le_sInf fun I hI y hy ↦
      Submodule.mem_sInf.mp hy I.toSubmodule ⟨I, hI, rfl⟩
    exact hle (Submodule.mem_sInf.mpr fun _ ⟨I, hI, hEq⟩ ↦ hEq ▸ hx I hI)

/-- The sum `I + A` of an ideal `I` and a subalgebra `A` is a dialgebra subalgebra. -/
def supSubalgebra (I : DialgebraIdeal M B) (A : DialgebraSubalgebra M B) :
    DialgebraSubalgebra M B where
  toSubmodule := I.toSubmodule ⊔ A.toSubmodule
  mul_mem' := fun hx hy ↦ by
    rcases Submodule.mem_sup.mp hx with ⟨i₁, hi₁, a₁, ha₁, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨i₂, hi₂, a₂, ha₂, rfl⟩
    rw [map_add, map_add M i₁ a₁, LinearMap.add_apply, LinearMap.add_apply]
    have h1 : M i₁ i₂ + M a₁ i₂ + M i₁ a₂ ∈ I :=
      I.add_mem (I.add_mem (I.mul_mem_right i₂ hi₁) (I.mul_mem_left a₁ hi₂))
        (I.mul_mem_right a₂ hi₁)
    have h2 : M a₁ a₂ ∈ A := A.mul_mem ha₁ ha₂
    have heq : M i₁ i₂ + M a₁ i₂ + (M i₁ a₂ + M a₁ a₂) =
        (M i₁ i₂ + M a₁ i₂ + M i₁ a₂) + M a₁ a₂ := by abel
    rw [heq]
    exact Submodule.add_mem_sup h1 h2
  br_mem' := fun hx hy ↦ by
    rcases Submodule.mem_sup.mp hx with ⟨i₁, hi₁, a₁, ha₁, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨i₂, hi₂, a₂, ha₂, rfl⟩
    rw [map_add, map_add B i₁ a₁, LinearMap.add_apply, LinearMap.add_apply]
    have h1 : B i₁ i₂ + B a₁ i₂ + B i₁ a₂ ∈ I :=
      I.add_mem (I.add_mem (I.br_mem_right i₂ hi₁) (I.br_mem_left a₁ hi₂))
        (I.br_mem_right a₂ hi₁)
    have h2 : B a₁ a₂ ∈ A := A.br_mem ha₁ ha₂
    have heq : B i₁ i₂ + B a₁ i₂ + (B i₁ a₂ + B a₁ a₂) =
        (B i₁ i₂ + B a₁ i₂ + B i₁ a₂) + B a₁ a₂ := by abel
    rw [heq]
    exact Submodule.add_mem_sup h1 h2

/-- The join `I.toSubalgebra ⊔ A` in `DialgebraSubalgebra` equals `I.supSubalgebra A`. -/
theorem toSubalgebra_sup_eq (I : DialgebraIdeal M B) (A : DialgebraSubalgebra M B) :
    I.toSubalgebra ⊔ A = I.supSubalgebra A := by
  refine le_antisymm (sup_le (fun _ hx ↦ Submodule.mem_sup_left hx)
      (fun _ hx ↦ Submodule.mem_sup_right hx)) ?_
  intro x hx
  rcases Submodule.mem_sup.mp hx with ⟨i, hi, a, ha, rfl⟩
  exact (I.toSubalgebra ⊔ A).add_mem
    ((le_sup_left : I.toSubalgebra ≤ I.toSubalgebra ⊔ A) hi)
    ((le_sup_right : A ≤ I.toSubalgebra ⊔ A) ha)

/-- Underlying submodule of `I.toSubalgebra ⊔ A` is `I.toSubmodule ⊔ A.toSubmodule`. -/
@[simp]
theorem toSubmodule_toSubalgebra_sup (I : DialgebraIdeal M B) (A : DialgebraSubalgebra M B) :
    (I.toSubalgebra ⊔ A).toSubmodule = I.toSubmodule ⊔ A.toSubmodule := by
  rw [toSubalgebra_sup_eq]
  rfl

/-- Underlying submodule of `A ⊔ I.toSubalgebra` is `A.toSubmodule ⊔ I.toSubmodule`. -/
@[simp]
theorem toSubmodule_sup_toSubalgebra (A : DialgebraSubalgebra M B) (I : DialgebraIdeal M B) :
    (A ⊔ I.toSubalgebra).toSubmodule = A.toSubmodule ⊔ I.toSubmodule := by
  rw [sup_comm, toSubmodule_toSubalgebra_sup, sup_comm]

/-- A submodule is an ideal iff it absorbs `bilinSpan` on both sides for `M` and `B`. -/
def ofBilinSpan {U : Submodule K P}
    (hMl : bilinSpan M ⊤ U ≤ U) (hMr : bilinSpan M U ⊤ ≤ U)
    (hBl : bilinSpan B ⊤ U ≤ U) (hBr : bilinSpan B U ⊤ ≤ U) : DialgebraIdeal M B where
  toSubmodule := U
  mul_mem_left' p {_} hx := bilinSpan_le_iff.mp hMl p trivial _ hx
  mul_mem_right' {_} p hx := bilinSpan_le_iff.mp hMr _ hx p trivial
  br_mem_left' p {_} hx := bilinSpan_le_iff.mp hBl p trivial _ hx
  br_mem_right' {_} p hx := bilinSpan_le_iff.mp hBr _ hx p trivial

/-- Underlying submodule of `ofBilinSpan`. -/
@[simp]
theorem toSubmodule_ofBilinSpan {U : Submodule K P}
    (hMl : bilinSpan M ⊤ U ≤ U) (hMr : bilinSpan M U ⊤ ≤ U)
    (hBl : bilinSpan B ⊤ U ≤ U) (hBr : bilinSpan B U ⊤ ≤ U) :
    (ofBilinSpan hMl hMr hBl hBr).toSubmodule = U :=
  rfl

end DialgebraIdeal

end DialgebraIdeal

/-! ### 5. Quotient Dialgebras and Quotient Transposed Poisson Algebras -/

section QuotientDialgebra

variable {K P : Type*} [CommRing K] [AddCommGroup P] [Module K P]

/-- Quotient dialgebra `P ⧸ I` wrapped in a dedicated structure to avoid orphan instances on
`Submodule.Quotient`. -/
structure QuotientDialgebra {M B : P →ₗ[K] P →ₗ[K] P} (I : DialgebraIdeal M B) where
  /-- Underlying element in the quotient vector space `P ⧸ I.toSubmodule`. -/
  val : P ⧸ I.toSubmodule

namespace QuotientDialgebra

variable {M B : P →ₗ[K] P →ₗ[K] P} {I : DialgebraIdeal M B}

/-- Extensionality for `QuotientDialgebra`. -/
@[ext]
theorem ext {x y : QuotientDialgebra I} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  congr

/-- `AddCommGroup` structure on `QuotientDialgebra I`. -/
instance instAddCommGroup : AddCommGroup (QuotientDialgebra I) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := ext (add_assoc x.val y.val z.val)
  zero := ⟨0⟩
  zero_add x := ext (zero_add x.val)
  add_zero x := ext (add_zero x.val)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := ext (zero_nsmul x.val)
  nsmul_succ n x := ext (succ_nsmul x.val n)
  neg x := ⟨-x.val⟩
  zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := ext (zero_zsmul x.val)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel x := ext (neg_add_cancel x.val)
  add_comm x y := ext (add_comm x.val y.val)

/-- `Module K` structure on `QuotientDialgebra I`. -/
instance instModule : Module K (QuotientDialgebra I) where
  smul c x := ⟨c • x.val⟩
  one_smul x := ext (one_smul K x.val)
  mul_smul c₁ c₂ x := ext (mul_smul c₁ c₂ x.val)
  smul_zero c := ext (smul_zero c)
  smul_add c x y := ext (smul_add c x.val y.val)
  add_smul c₁ c₂ x := ext (add_smul c₁ c₂ x.val)
  zero_smul x := ext (zero_smul K x.val)

/-- Linear equivalence between `QuotientDialgebra I` and `P ⧸ I.toSubmodule`. -/
def toSubmoduleQuotientEquiv (I : DialgebraIdeal M B) :
    QuotientDialgebra I ≃ₗ[K] (P ⧸ I.toSubmodule) where
  toFun x := x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun q := ⟨q⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical quotient linear map `P →ₗ[K] QuotientDialgebra I`. -/
def mkQ (I : DialgebraIdeal M B) : P →ₗ[K] QuotientDialgebra I :=
  (toSubmoduleQuotientEquiv I).symm.toLinearMap.comp I.toSubmodule.mkQ

/-- `QuotientDialgebra.mkQ I` is surjective. -/
theorem mkQ_surjective (I : DialgebraIdeal M B) : Function.Surjective (mkQ I) := by
  unfold mkQ
  exact (toSubmoduleQuotientEquiv I).symm.surjective.comp I.toSubmodule.mkQ_surjective

/-- Kernel of `QuotientDialgebra.mkQ I` is `I.toSubmodule`. -/
@[simp]
theorem ker_mkQ (I : DialgebraIdeal M B) : LinearMap.ker (mkQ I) = I.toSubmodule := by
  ext x
  unfold mkQ
  simp only [LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
    map_eq_zero_iff _ (toSubmoduleQuotientEquiv I).symm.injective,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, DialgebraIdeal.mem_toSubmodule]

/-- `mkQ I x = 0 ↔ x ∈ I`. -/
@[simp]
theorem mkQ_eq_zero_iff {x : P} : mkQ I x = 0 ↔ x ∈ I := by
  rw [← LinearMap.mem_ker, ker_mkQ, DialgebraIdeal.mem_toSubmodule]

/-- `mkQ I x = mkQ I y ↔ x - y ∈ I`. -/
theorem mkQ_eq_mkQ_iff {x y : P} : mkQ I x = mkQ I y ↔ x - y ∈ I := by
  rw [← sub_eq_zero, ← map_sub, mkQ_eq_zero_iff]

/-- Descend a bilinear map `f` preserving `I` to `QuotientDialgebra I`. -/
def liftBilin (I : DialgebraIdeal M B) (f : P →ₗ[K] P →ₗ[K] P)
    (hleft : ∀ p, ∀ x ∈ I, f p x ∈ I) (hright : ∀ x ∈ I, ∀ p, f x p ∈ I) :
    QuotientDialgebra I →ₗ[K] QuotientDialgebra I →ₗ[K] QuotientDialgebra I :=
  let g : P →ₗ[K] QuotientDialgebra I →ₗ[K] QuotientDialgebra I :=
    { toFun := fun x ↦
        (I.toSubmodule.liftQ ((mkQ I).comp (f x)) (fun y hy ↦ by
          simp only [LinearMap.mem_ker, LinearMap.comp_apply, mkQ_eq_zero_iff]
          exact hleft x y hy)).comp (toSubmoduleQuotientEquiv I).toLinearMap
      map_add' := fun x₁ x₂ ↦ by
        refine LinearMap.ext fun q ↦ ?_
        obtain ⟨y, rfl⟩ := mkQ_surjective I q
        change mkQ I (f (x₁ + x₂) y) = mkQ I (f x₁ y) + mkQ I (f x₂ y)
        rw [map_add, LinearMap.add_apply, map_add]
      map_smul' := fun c x ↦ by
        refine LinearMap.ext fun q ↦ ?_
        obtain ⟨y, rfl⟩ := mkQ_surjective I q
        change mkQ I (f (c • x) y) = c • mkQ I (f x y)
        rw [map_smul, LinearMap.smul_apply, map_smul] }
  (I.toSubmodule.liftQ g (fun x hx ↦ by
    rw [LinearMap.mem_ker]
    refine LinearMap.ext fun q ↦ ?_
    obtain ⟨y, rfl⟩ := mkQ_surjective I q
    change mkQ I (f x y) = 0
    exact mkQ_eq_zero_iff.mpr (hright x hx y))).comp (toSubmoduleQuotientEquiv I).toLinearMap

/-- Evaluation of `liftBilin` on `mkQ I x` and `mkQ I y`. -/
@[simp]
theorem liftBilin_mkQ (I : DialgebraIdeal M B) (f : P →ₗ[K] P →ₗ[K] P)
    (hleft : ∀ p, ∀ x ∈ I, f p x ∈ I) (hright : ∀ x ∈ I, ∀ p, f x p ∈ I) (x y : P) :
    liftBilin I f hleft hright (mkQ I x) (mkQ I y) = mkQ I (f x y) :=
  rfl

/-- Induced first bilinear operation on `QuotientDialgebra I`. -/
def mul (I : DialgebraIdeal M B) :
    QuotientDialgebra I →ₗ[K] QuotientDialgebra I →ₗ[K] QuotientDialgebra I :=
  liftBilin I M (fun p _ hx ↦ I.mul_mem_left p hx) (fun _ hx p ↦ I.mul_mem_right p hx)

/-- Evaluation of `QuotientDialgebra.mul` on `mkQ`. -/
@[simp]
theorem mul_mkQ (I : DialgebraIdeal M B) (x y : P) :
    mul I (mkQ I x) (mkQ I y) = mkQ I (M x y) :=
  liftBilin_mkQ I M _ _ x y

/-- Induced second bilinear operation on `QuotientDialgebra I`. -/
def br (I : DialgebraIdeal M B) :
    QuotientDialgebra I →ₗ[K] QuotientDialgebra I →ₗ[K] QuotientDialgebra I :=
  liftBilin I B (fun p _ hx ↦ I.br_mem_left p hx) (fun _ hx p ↦ I.br_mem_right p hx)

/-- Evaluation of `QuotientDialgebra.br` on `mkQ`. -/
@[simp]
theorem br_mkQ (I : DialgebraIdeal M B) (x y : P) :
    br I (mkQ I x) (mkQ I y) = mkQ I (B x y) :=
  liftBilin_mkQ I B _ _ x y

/-- Pullback of a quotient ideal along `mkQ I`. -/
def comapIdeal (I : DialgebraIdeal M B) (J : DialgebraIdeal (mul I) (br I)) :
    DialgebraIdeal M B where
  toSubmodule := J.toSubmodule.comap (mkQ I)
  mul_mem_left' p {_} hx := by
    change mkQ I (M p _) ∈ J
    rw [← mul_mkQ]
    exact J.mul_mem_left (mkQ I p) hx
  mul_mem_right' {_} p hx := by
    change mkQ I (M _ p) ∈ J
    rw [← mul_mkQ]
    exact J.mul_mem_right (mkQ I p) hx
  br_mem_left' p {_} hx := by
    change mkQ I (B p _) ∈ J
    rw [← br_mkQ]
    exact J.br_mem_left (mkQ I p) hx
  br_mem_right' {_} p hx := by
    change mkQ I (B _ p) ∈ J
    rw [← br_mkQ]
    exact J.br_mem_right (mkQ I p) hx

/-- Membership in `comapIdeal`. -/
@[simp]
theorem mem_comapIdeal {J : DialgebraIdeal (mul I) (br I)} {x : P} :
    x ∈ comapIdeal I J ↔ mkQ I x ∈ J :=
  Iff.rfl

/-- Pullback of a quotient subalgebra along `mkQ I`. -/
def comapSubalgebra (I : DialgebraIdeal M B) (S : DialgebraSubalgebra (mul I) (br I)) :
    DialgebraSubalgebra M B where
  toSubmodule := S.toSubmodule.comap (mkQ I)
  mul_mem' hx hy := by
    change mkQ I (M _ _) ∈ S
    rw [← mul_mkQ]
    exact S.mul_mem hx hy
  br_mem' hx hy := by
    change mkQ I (B _ _) ∈ S
    rw [← br_mkQ]
    exact S.br_mem hx hy

/-- Membership in `comapSubalgebra`. -/
@[simp]
theorem mem_comapSubalgebra {S : DialgebraSubalgebra (mul I) (br I)} {x : P} :
    x ∈ comapSubalgebra I S ↔ mkQ I x ∈ S :=
  Iff.rfl

/-- Pushforward of an ideal along `mkQ I`. -/
def mapIdeal (I J : DialgebraIdeal M B) : DialgebraIdeal (mul I) (br I) where
  toSubmodule := J.toSubmodule.map (mkQ I)
  mul_mem_left' q {_} hx := by
    obtain ⟨p, rfl⟩ := mkQ_surjective I q
    rcases hx with ⟨x, hx, rfl⟩
    exact ⟨M p x, J.mul_mem_left p hx, (mul_mkQ I p x).symm⟩
  mul_mem_right' {_} q hx := by
    obtain ⟨p, rfl⟩ := mkQ_surjective I q
    rcases hx with ⟨x, hx, rfl⟩
    exact ⟨M x p, J.mul_mem_right p hx, (mul_mkQ I x p).symm⟩
  br_mem_left' q {_} hx := by
    obtain ⟨p, rfl⟩ := mkQ_surjective I q
    rcases hx with ⟨x, hx, rfl⟩
    exact ⟨B p x, J.br_mem_left p hx, (br_mkQ I p x).symm⟩
  br_mem_right' {_} q hx := by
    obtain ⟨p, rfl⟩ := mkQ_surjective I q
    rcases hx with ⟨x, hx, rfl⟩
    exact ⟨B x p, J.br_mem_right p hx, (br_mkQ I x p).symm⟩

/-- Membership in `mapIdeal`. -/
@[simp]
theorem mem_mapIdeal {I J : DialgebraIdeal M B} {q : QuotientDialgebra I} :
    q ∈ mapIdeal I J ↔ ∃ x ∈ J, mkQ I x = q :=
  Iff.rfl

end QuotientDialgebra

end QuotientDialgebra

section QuotientTP

variable {K P : Type*} [CommRing K] [NonUnitalCommRing P] [Module K P]
variable [IsScalarTower K P P] [SMulCommClass K P P]

namespace QuotientDialgebra

variable {B : P →ₗ[K] P →ₗ[K] P}

/-- `NonUnitalCommRing` structure on `QuotientDialgebra I` for an ideal `I` of `(P, ·, B)`. -/
instance instNonUnitalCommRing (I : DialgebraIdeal (LinearMap.mul K P) B) :
    NonUnitalCommRing (QuotientDialgebra I) where
  toAddCommGroup := instAddCommGroup
  mul := fun x y ↦ QuotientDialgebra.mul I x y
  left_distrib x y z := map_add (QuotientDialgebra.mul I x) y z
  right_distrib x y z := by
    change QuotientDialgebra.mul I (x + y) z =
      QuotientDialgebra.mul I x z + QuotientDialgebra.mul I y z
    rw [map_add, LinearMap.add_apply]
  zero_mul x := by
    change QuotientDialgebra.mul I 0 x = 0
    simp
  mul_zero x := map_zero (QuotientDialgebra.mul I x)
  mul_assoc x y z := by
    obtain ⟨a, rfl⟩ := mkQ_surjective I x
    obtain ⟨b, rfl⟩ := mkQ_surjective I y
    obtain ⟨c, rfl⟩ := mkQ_surjective I z
    change QuotientDialgebra.mul I (QuotientDialgebra.mul I (mkQ I a) (mkQ I b)) (mkQ I c) =
      QuotientDialgebra.mul I (mkQ I a) (QuotientDialgebra.mul I (mkQ I b) (mkQ I c))
    simp only [mul_mkQ, LinearMap.mul_apply', mul_assoc]
  mul_comm x y := by
    obtain ⟨a, rfl⟩ := mkQ_surjective I x
    obtain ⟨b, rfl⟩ := mkQ_surjective I y
    change QuotientDialgebra.mul I (mkQ I a) (mkQ I b) =
      QuotientDialgebra.mul I (mkQ I b) (mkQ I a)
    simp only [mul_mkQ, LinearMap.mul_apply', mul_comm]

/-- `mkQ I` preserves multiplication. -/
@[simp]
theorem mkQ_mul (I : DialgebraIdeal (LinearMap.mul K P) B) (x y : P) :
    mkQ I (x * y) = mkQ I x * mkQ I y := by
  change mkQ I (LinearMap.mul K P x y) = QuotientDialgebra.mul I (mkQ I x) (mkQ I y)
  exact (mul_mkQ I x y).symm

/-- `IsScalarTower` on `QuotientDialgebra I`. -/
instance instIsScalarTower (I : DialgebraIdeal (LinearMap.mul K P) B) :
    IsScalarTower K (QuotientDialgebra I) (QuotientDialgebra I) where
  smul_assoc c x y := by
    change QuotientDialgebra.mul I (c • x) y = c • QuotientDialgebra.mul I x y
    rw [map_smul, LinearMap.smul_apply]

/-- `SMulCommClass` on `QuotientDialgebra I`. -/
instance instSMulCommClass (I : DialgebraIdeal (LinearMap.mul K P) B) :
    SMulCommClass K (QuotientDialgebra I) (QuotientDialgebra I) where
  smul_comm c x y := by
    change c • QuotientDialgebra.mul I x y = QuotientDialgebra.mul I x (c • y)
    exact (map_smul (QuotientDialgebra.mul I x) c y).symm

/-- `LinearMap.mul K (QuotientDialgebra I)` equals `QuotientDialgebra.mul I`. -/
@[simp]
theorem linearMap_mul_eq_mul (I : DialgebraIdeal (LinearMap.mul K P) B) :
    LinearMap.mul K (QuotientDialgebra I) = QuotientDialgebra.mul I := by
  ext x y
  rfl

/-- The quotient bracket of a transposed Poisson algebra is a transposed Poisson bracket. -/
theorem isTransposedPoissonBracket_br {I : DialgebraIdeal (LinearMap.mul K P) B}
    (hB : B.IsTransposedPoissonBracket) : (br I).IsTransposedPoissonBracket := by
  rw [LinearMap.isTransposedPoissonBracket_iff, LinearMap.isLieBracket_iff,
    LinearMap.isTransposedLeibniz_iff]
  refine ⟨⟨fun q ↦ ?_, fun q₁ q₂ q₃ ↦ ?_⟩, fun q₁ q₂ q₃ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := mkQ_surjective I q
    rw [br_mkQ, hB.apply_self, map_zero]
  · obtain ⟨x, rfl⟩ := mkQ_surjective I q₁
    obtain ⟨y, rfl⟩ := mkQ_surjective I q₂
    obtain ⟨z, rfl⟩ := mkQ_surjective I q₃
    simp only [br_mkQ, ← map_add, hB.jacobi, map_zero]
  · obtain ⟨x, rfl⟩ := mkQ_surjective I q₁
    obtain ⟨y, rfl⟩ := mkQ_surjective I q₂
    obtain ⟨z, rfl⟩ := mkQ_surjective I q₃
    simp only [br_mkQ, ← mkQ_mul, ← map_nsmul, ← map_add, hB.transposedLeibniz]

end QuotientDialgebra

end QuotientTP

end Papers.arxiv_2604_25586
