module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Meir, "The Image of Functor Morphing",
   arXiv:2603.26368, https://arxiv.org/abs/2603.26368. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.TensorProduct.Maps
public import Papers.arxiv_2603_26368.FunctorCategory
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Ring

/-!
# Intersection Algebras, Semisimple Lattice Reduction, and Proposition 4.5

Intersection algebras `B_X` of finite subobject lattices, functorial properties, tensor-product
decomposition, the finite vector-space hyperplane calculation via Gaussian $q$-binomial
coefficients, and the non-vanishing core of Proposition 4.5:
1. `InfMonoid`, `IntersectionAlgebra K L` (`B_X`), `chi`, `chiCoeff`, `prod_one_sub_chi`, and
   augmentation `augHom` (Definition 4.3).
2. Lattice-isomorphism invariance `algEquivOfOrderIso`, interval and quotient embeddings
   `iciAlgHom` and `quotientAlgHom`, and automorphism actions `autAlgEquiv` and
   `autFunctorAlgEquiv` (Lemma 4.4, parts 1–3).
3. Tensor-product decomposition `prodTensorAlgEquiv` (`B_{L₁ × L₂} ≃ₐ[K] B_{L₁} ⊗[K] B_{L₂}`)
   and arbitrary finite product factorization `chiCoeff_coatomProd_pi` (Eq. `eq:tensorproduct`).
4. Vector-space hyperplane product `hyperplaneProd` in `B_{𝔽_q^b}`: `GL (Fin b) Fq`-invariance,
   quotient reduction `a_{m, b} = a_{0, b - m}`, augmentation $q$-binomial recursion, the
   $q$-binomial theorem at `t = -1`, closed form `(-1)^b * q^(b*(b-1)/2)`, and non-vanishing.
5. Wedderburn lattice reduction `exists_orderIso_pi_submodule_of_isSemisimpleFunctor`, semisimple
   non-vanishing `chiCoeff_bot_coatomProd_ne_zero_of_isSemisimpleFunctor`, and quotient transfer
   `chiCoeff_coatomProd_ne_zero_of_isSemisimple_quotient` and
   `altSum_ne_zero_of_isSemisimple_quotient` (Proposition 4.5 core).

## Source correspondence
* `arXiv:2603.26368v1`, Section 4: Definition 4.3 (`B_X`), Lemma 4.4 (`lem:BX`, parts 1–3),
  Equations `eq:tensorproduct` and `eq:Pb`, and Proposition 4.5 (`a_{Id_F} ≠ 0`).
-/

public section

namespace Papers.arxiv_2603_26368

open CategoryTheory Limits ZeroObject
open scoped TensorProduct

universe w u v u₁ u₂

/-! ### 1. Definition 4.3: Intersection algebra `IntersectionAlgebra K L` (`B_X`) -/

section Definition43

/-- Multiplicative monoid wrapper around a meet-semilattice with top `(L, ⊓, ⊤)`, with `1 = ⟨⊤⟩`
and `⟨x⟩ * ⟨y⟩ = ⟨x ⊓ y⟩`. -/
@[ext]
structure InfMonoid (L : Type u) where
  /-- Underlying lattice element. -/
  val : L
  deriving DecidableEq

instance instFiniteInfMonoid {L : Type u} [Finite L] : Finite (InfMonoid L) :=
  Finite.of_equiv L ⟨InfMonoid.mk, InfMonoid.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instFintypeInfMonoid {L : Type u} [Fintype L] : Fintype (InfMonoid L) :=
  Fintype.ofEquiv L ⟨InfMonoid.mk, InfMonoid.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instCommMonoidInfMonoid {L : Type u} [SemilatticeInf L] [OrderTop L] :
    CommMonoid (InfMonoid L) where
  one := ⟨⊤⟩
  mul a b := ⟨a.val ⊓ b.val⟩
  mul_assoc a b c := by ext; exact inf_assoc _ _ _
  one_mul a := by ext; exact top_inf_eq _
  mul_one a := by ext; exact inf_top_eq _
  mul_comm a b := by ext; exact inf_comm _ _

@[simp] theorem InfMonoid.one_val {L : Type u} [SemilatticeInf L] [OrderTop L] :
    (1 : InfMonoid L).val = ⊤ := rfl
@[simp] theorem InfMonoid.mul_val {L : Type u} [SemilatticeInf L] [OrderTop L]
    (a b : InfMonoid L) : (a * b).val = a.val ⊓ b.val := rfl
@[simp] theorem InfMonoid.mk_top {L : Type u} [SemilatticeInf L] [OrderTop L] :
    (⟨⊤⟩ : InfMonoid L) = 1 := rfl
@[simp] theorem InfMonoid.mk_inf {L : Type u} [SemilatticeInf L] [OrderTop L] (x y : L) :
    (⟨x ⊓ y⟩ : InfMonoid L) = ⟨x⟩ * ⟨y⟩ := rfl
@[simp] theorem InfMonoid.prod_mk_val {α : Type*} {L : Type u} [SemilatticeInf L] [OrderTop L]
    (s : Finset α) (f : α → L) : (∏ a ∈ s, (⟨f a⟩ : InfMonoid L)).val = s.inf f := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.prod_insert ha, Finset.inf_insert, ih]

/-- **Definition 4.3**: the commutative intersection algebra `B_X = ⨁_{Y ≤ X} K χ_Y` associated
to a meet-semilattice with top `L`, with multiplication `χ_x · χ_y = χ_{x ⊓ y}` and unit `χ_⊤`. -/
abbrev IntersectionAlgebra (K : Type v) [CommSemiring K] (L : Type u) :
    Type (max u v) := MonoidAlgebra K (InfMonoid L)

/-- Basis element `χ_x` of `IntersectionAlgebra K L` corresponding to `x : L`. -/
@[expose] noncomputable def chi (K : Type v) [CommSemiring K] {L : Type u} (x : L) :
    IntersectionAlgebra K L :=
  MonoidAlgebra.single ⟨x⟩ (1 : K)

/-- Coefficient of the basis element `χ_x` in `a : IntersectionAlgebra K L`. -/
@[expose] def chiCoeff {K : Type v} [CommSemiring K] {L : Type u}
    (a : IntersectionAlgebra K L) (x : L) : K := a.coeff ⟨x⟩

section BasicAPI
variable {K : Type v} [CommSemiring K] {L : Type u}

theorem intersectionAlgebra_ext {a b : IntersectionAlgebra K L}
    (h : ∀ x : L, chiCoeff a x = chiCoeff b x) : a = b :=
  MonoidAlgebra.coeffEquiv.injective (Finsupp.ext fun ⟨x⟩ ↦ h x)
section OrderAPI
variable [SemilatticeInf L] [OrderTop L]
@[simp] theorem chi_mul_chi (x y : L) : chi K x * chi K y = chi K (x ⊓ y) := by
  simp [chi, MonoidAlgebra.single_mul_single]
@[simp] theorem chi_top : chi K (⊤ : L) = 1 := rfl
@[simp] theorem chi_prod {α : Type*} (s : Finset α) (f : α → L) :
    (∏ a ∈ s, chi K (f a)) = chi K (s.inf f) := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.prod_insert ha, Finset.inf_insert, ih]
end OrderAPI
@[simp] theorem chiCoeff_chi_self (x : L) : chiCoeff (chi K x) x = 1 := by simp [chi, chiCoeff]
theorem chiCoeff_chi_of_ne {x y : L} (h : x ≠ y) : chiCoeff (chi K x) y = 0 := by
  simp [chi, chiCoeff, MonoidAlgebra.coeff_single, mt (congrArg InfMonoid.val) h]
@[simp] theorem chiCoeff_chi [DecidableEq L] (x y : L) :
    chiCoeff (chi K x) y = if x = y then 1 else 0 := by
  split_ifs with h
  · subst h; exact chiCoeff_chi_self x
  · exact chiCoeff_chi_of_ne h
@[simp] theorem chiCoeff_zero (x : L) : chiCoeff (0 : IntersectionAlgebra K L) x = 0 := by
  simp [chiCoeff]
@[simp] theorem chiCoeff_one [SemilatticeInf L] [OrderTop L] [DecidableEq L] (x : L) :
    chiCoeff (1 : IntersectionAlgebra K L) x = if (⊤ : L) = x then 1 else 0 :=
  chiCoeff_chi (K := K) ⊤ x
@[simp] theorem chiCoeff_add (a b : IntersectionAlgebra K L) (x : L) :
    chiCoeff (a + b) x = chiCoeff a x + chiCoeff b x := by simp [chiCoeff]
@[simp] theorem chiCoeff_smul (c : K) (a : IntersectionAlgebra K L) (x : L) :
    chiCoeff (c • a) x = c * chiCoeff a x := by simp [chiCoeff]
@[simp] theorem chiCoeff_sum {α : Type*} (s : Finset α) (f : α → IntersectionAlgebra K L)
    (x : L) : chiCoeff (∑ i ∈ s, f i) x = ∑ i ∈ s, chiCoeff (f i) x := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]
theorem intersectionAlgebra_eq_sum_chi [Fintype L] (a : IntersectionAlgebra K L) :
    a = ∑ x : L, chiCoeff a x • chi K x := by
  classical apply intersectionAlgebra_ext; intro y; simp [chiCoeff_sum, chiCoeff_smul, chiCoeff_chi]
end BasicAPI

/-- Augmentation `K`-algebra homomorphism `IntersectionAlgebra K L →ₐ[K] K` sending `χ_x ↦ 1`. -/
noncomputable def augHom (K : Type v) [CommSemiring K] (L : Type u)
    [SemilatticeInf L] [OrderTop L] : IntersectionAlgebra K L →ₐ[K] K :=
  MonoidAlgebra.lift K K (InfMonoid L) (1 : InfMonoid L →* K)

@[simp] theorem augHom_chi {K : Type v} [CommSemiring K] {L : Type u} [SemilatticeInf L]
    [OrderTop L] (x : L) : augHom K L (chi K x) = 1 := by simp [augHom, chi]
theorem augHom_apply {K : Type v} [CommSemiring K] {L : Type u} [SemilatticeInf L] [OrderTop L]
    (a : IntersectionAlgebra K L) : augHom K L a = ∑ x ∈ a.coeff.support, a.coeff x := by
  change (MonoidAlgebra.lift K K (InfMonoid L) (1 : InfMonoid L →* K)) a = _
  rw [MonoidAlgebra.lift_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
theorem augHom_eq_sum_chiCoeff {K : Type v} [CommSemiring K] {L : Type u} [SemilatticeInf L]
    [OrderTop L] [Fintype L] (a : IntersectionAlgebra K L) :
    augHom K L a = ∑ x : L, chiCoeff a x := by
  conv_lhs => rw [intersectionAlgebra_eq_sum_chi a]
  simp [map_sum, map_smul, augHom_chi]

@[simp] theorem chiCoeff_sub {K : Type v} [CommRing K] {L : Type u}
    (a b : IntersectionAlgebra K L) (x : L) :
    chiCoeff (a - b) x = chiCoeff a x - chiCoeff b x := by simp [chiCoeff]

section RingAPI
/-- Inclusion–exclusion expansion in `IntersectionAlgebra K L` (Eqs. `eq:LH`, `eq:abeta`):
`∏_{m ∈ s} (1 - χ_m) = ∑_{t ⊆ s} (-1)^{|t|} χ_{inf t}`. -/
theorem prod_one_sub_chi (K : Type v) [CommRing K] {L : Type u} [SemilatticeInf L] [OrderTop L]
    (s : Finset L) :
    ∏ m ∈ s, (1 - chi K m) = ∑ t ∈ s.powerset, (-1 : K) ^ t.card • chi K (t.inf id) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert m s hm ih =>
    rw [Finset.prod_insert hm, ih, sub_mul, one_mul, Finset.mul_sum, Finset.powerset_insert]
    have hdisj : Disjoint s.powerset (s.powerset.image (insert m)) := by
      rw [Finset.disjoint_left]; intro t ht₁ ht₂
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht₂
      exact hm (Finset.mem_powerset.mp ht₁ (Finset.mem_insert_self m u))
    rw [Finset.sum_union hdisj, Finset.sum_image, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    · congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hmt : m ∉ t := fun h ↦ hm (Finset.mem_powerset.mp ht h)
      rw [Finset.card_insert_of_notMem hmt, pow_succ', neg_one_mul, neg_smul,
        mul_smul_comm, chi_mul_chi, Finset.inf_insert, id_eq]
    · intro u₁ hu₁ u₂ hu₂ heq
      have h₁ : m ∉ u₁ := fun h ↦ hm (Finset.mem_powerset.mp hu₁ h)
      have h₂ : m ∉ u₂ := fun h ↦ hm (Finset.mem_powerset.mp hu₂ h)
      simpa [Finset.erase_insert h₁, Finset.erase_insert h₂] using congrArg (·.erase m) heq
end RingAPI

section RingDerivedAPI
/-- Coefficient formula for `∏_{m ∈ s} (1 - χ_m)` at `x : L`. -/
theorem chiCoeff_prod_one_sub_chi (K : Type v) [CommRing K] {L : Type u}
    [SemilatticeInf L] [OrderTop L] [DecidableEq L] (s : Finset L) (x : L) :
    chiCoeff (∏ m ∈ s, (1 - chi K m)) x =
      ∑ t ∈ s.powerset, (-1 : K) ^ t.card * if t.inf id = x then 1 else 0 := by
  rw [prod_one_sub_chi, chiCoeff_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [chiCoeff_smul, chiCoeff_chi]

/-- Inclusion–exclusion expansion for `χ_h · ∏_{m ∈ s} (1 - χ_m)`. -/
theorem chi_mul_prod_one_sub_chi (K : Type v) [CommRing K] {L : Type u} [SemilatticeInf L]
    [OrderTop L] (h : L) (s : Finset L) :
    chi K h * ∏ m ∈ s, (1 - chi K m) =
      ∑ t ∈ s.powerset, (-1 : K) ^ t.card • chi K (h ⊓ t.inf id) := by
  rw [prod_one_sub_chi, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_smul_comm, chi_mul_chi]

/-- Dropping all factors `1 - χ_m` with `¬ (w ≤ m)` does not change the coefficient of `χ_w`. -/
theorem chiCoeff_prod_one_sub_chi_eq_filter_le (K : Type v) [CommRing K]
    {L : Type u} [SemilatticeInf L] [OrderTop L] (s : Finset L) (w : L)
    [DecidablePred fun m : L ↦ w ≤ m] :
    chiCoeff (∏ m ∈ s, (1 - chi K m)) w =
      chiCoeff (∏ m ∈ s.filter (fun m ↦ w ≤ m), (1 - chi K m)) w := by
  classical rw [chiCoeff_prod_one_sub_chi, chiCoeff_prod_one_sub_chi]
  refine (Finset.sum_subset (Finset.powerset_mono.mpr (Finset.filter_subset _ s)) ?_).symm
  intro t ht htnot; suffices hne : t.inf id ≠ w by simp [hne]
  intro heq; apply htnot; rw [Finset.mem_powerset] at ht ⊢
  intro m hm; exact Finset.mem_filter.mpr ⟨ht hm, heq ▸ Finset.inf_le hm⟩

/-- The product `∏_{m coatom} (1 - χ_m)` in `IntersectionAlgebra K L` for a finite lattice `L`. -/
noncomputable def coatomProd (K : Type v) [CommRing K] (L : Type u)
    [SemilatticeInf L] [OrderTop L] [Fintype L] : IntersectionAlgebra K L :=
  let _ : DecidablePred (IsCoatom (α := L)) := Classical.decPred _
  ∏ m ∈ Finset.univ.filter IsCoatom, (1 - chi K m)

theorem coatomProd_eq (K : Type v) [CommRing K] (L : Type u)
    [SemilatticeInf L] [OrderTop L] [Fintype L] [DecidablePred (IsCoatom (α := L))] :
    coatomProd K L = ∏ m ∈ Finset.univ.filter IsCoatom, (1 - chi K m) := by
  unfold coatomProd; congr 1; ext m; simp
end RingDerivedAPI
end Definition43

/-! ### 2. Lemma 4.4 (`lem:BX`): invariance, quotient embeddings, and automorphism actions -/

section Lemma44

section OrderIsoInvariance
variable {L₁ : Type u₁} {L₂ : Type u₂} [SemilatticeInf L₁] [OrderTop L₁]
  [SemilatticeInf L₂] [OrderTop L₂]

/-- Multiplicative isomorphism `InfMonoid L₁ ≃* InfMonoid L₂` induced by an order isomorphism. -/
def infMonoidMulEquiv (e : L₁ ≃o L₂) : InfMonoid L₁ ≃* InfMonoid L₂ where
  toFun a := ⟨e a.val⟩
  invFun b := ⟨e.symm b.val⟩
  left_inv a := by ext; exact e.symm_apply_apply a.val
  right_inv b := by ext; exact e.apply_symm_apply b.val
  map_mul' a b := by ext; exact map_inf e a.val b.val

/-- **Lemma 4.4 (1)**: `IntersectionAlgebra K L` depends functorially only on the order-isomorphism
type of `L`. -/
noncomputable def algEquivOfOrderIso (K : Type v) [CommSemiring K] (e : L₁ ≃o L₂) :
    IntersectionAlgebra K L₁ ≃ₐ[K] IntersectionAlgebra K L₂ :=
  MonoidAlgebra.domCongr K K (infMonoidMulEquiv e)

@[simp] theorem algEquivOfOrderIso_chi (K : Type v) [CommSemiring K] (e : L₁ ≃o L₂) (x : L₁) :
    algEquivOfOrderIso K e (chi K x) = chi K (e x) := by
  simp [algEquivOfOrderIso, chi, infMonoidMulEquiv]
@[simp] theorem chiCoeff_algEquivOfOrderIso (K : Type v) [CommSemiring K] (e : L₁ ≃o L₂)
    (a : IntersectionAlgebra K L₁) (y : L₂) :
    chiCoeff (algEquivOfOrderIso K e a) y = chiCoeff a (e.symm y) := by
  change (MonoidAlgebra.domCongr K K (infMonoidMulEquiv e) a).coeff ⟨y⟩ = a.coeff ⟨e.symm y⟩
  rw [MonoidAlgebra.coeff_domCongr]; rfl
theorem chiCoeff_algEquivOfOrderIso_apply (K : Type v) [CommSemiring K] (e : L₁ ≃o L₂)
    (a : IntersectionAlgebra K L₁) (x : L₁) :
    chiCoeff (algEquivOfOrderIso K e a) (e x) = chiCoeff a x := by
  rw [chiCoeff_algEquivOfOrderIso, e.symm_apply_apply]

/-- `coatomProd` is preserved by every order isomorphism `e : L₁ ≃o L₂`. -/
theorem algEquivOfOrderIso_coatomProd (K : Type v) [CommRing K] [Fintype L₁] [Fintype L₂]
    (e : L₁ ≃o L₂) : algEquivOfOrderIso K e (coatomProd K L₁) = coatomProd K L₂ := by
  classical
  rw [coatomProd_eq, coatomProd_eq, map_prod]
  refine Finset.prod_bij (fun m _ ↦ e m) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    (fun m _ ↦ by simp [map_sub, map_one, algEquivOfOrderIso_chi])
  · intro m hm; rw [Finset.mem_filter] at hm ⊢
    exact ⟨Finset.mem_univ _, (e.isCoatom_iff m).mpr hm.2⟩
  · intro n hn; rw [Finset.mem_filter] at hn
    exact ⟨e.symm n, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (e.isCoatom_iff (e.symm n)).mp (by simpa using hn.2)⟩, e.apply_symm_apply n⟩

theorem chiCoeff_coatomProd_orderIso (K : Type v) [CommRing K] [Fintype L₁] [Fintype L₂]
    (e : L₁ ≃o L₂) (x : L₁) :
    chiCoeff (coatomProd K L₂) (e x) = chiCoeff (coatomProd K L₁) x := by
  rw [← algEquivOfOrderIso_coatomProd K e, chiCoeff_algEquivOfOrderIso_apply]
end OrderIsoInvariance

section IntervalEmbedding
variable {L : Type u} [SemilatticeInf L] [OrderTop L]

/-- Monoid embedding `InfMonoid (Set.Ici y) →* InfMonoid L` given by subtype inclusion. -/
def iciMonoidHom (y : L) : InfMonoid (Set.Ici y) →* InfMonoid L where
  toFun a := ⟨a.val.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem iciMonoidHom_injective (y : L) : Function.Injective (iciMonoidHom y) := fun _ _ h ↦ by
  ext; exact congrArg InfMonoid.val h

/-- **Lemma 4.4 (2, abstract interval form)**: injective algebra homomorphism
`IntersectionAlgebra K (Set.Ici y) →ₐ[K] IntersectionAlgebra K L` sending `χ_⟨z, hz⟩ ↦ χ_z`. -/
noncomputable def iciAlgHom (K : Type v) [CommSemiring K] (y : L) :
    IntersectionAlgebra K (Set.Ici y) →ₐ[K] IntersectionAlgebra K L :=
  MonoidAlgebra.mapDomainAlgHom K K (iciMonoidHom y)

@[simp] theorem iciAlgHom_chi (K : Type v) [CommSemiring K] (y : L) (z : Set.Ici y) :
    iciAlgHom K y (chi K z) = chi K z.1 := by
  simp [iciAlgHom, chi, MonoidAlgebra.mapDomainAlgHom_apply, iciMonoidHom]
theorem chiCoeff_iciAlgHom (K : Type v) [CommSemiring K] (y : L)
    (a : IntersectionAlgebra K (Set.Ici y)) (z : L) [Decidable (y ≤ z)] :
    chiCoeff (iciAlgHom K y a) z = if h : y ≤ z then chiCoeff a ⟨z, h⟩ else 0 := by
  change (Finsupp.mapDomain (iciMonoidHom y) a.coeff) ⟨z⟩ = _
  split_ifs with h
  · exact Finsupp.mapDomain_apply_of_injective (iciMonoidHom_injective y) a.coeff ⟨⟨z, h⟩⟩
  · refine Finsupp.mapDomain_of_notMem_range (f := iciMonoidHom y) a.coeff
      (a := (⟨z⟩ : InfMonoid L)) fun ⟨⟨⟨u, hu⟩⟩, heq⟩ ↦ ?_
    have huz : u = z := congrArg InfMonoid.val heq
    exact h (huz ▸ hu)
theorem iciAlgHom_injective (K : Type v) [CommSemiring K] (y : L) :
    Function.Injective (iciAlgHom K y) := by
  classical
  intro a₁ a₂ h; apply intersectionAlgebra_ext; intro ⟨z, hz⟩
  have hcz := congrArg (fun b ↦ chiCoeff b z) h
  simpa [chiCoeff_iciAlgHom, Set.mem_Ici.mp hz] using hcz

/-- Exact image characterization for `iciAlgHom`: elements supported on `{χ_z | y ≤ z}`. -/
theorem mem_range_iciAlgHom_iff (K : Type v) [CommSemiring K] (y : L)
    (b : IntersectionAlgebra K L) :
    b ∈ (iciAlgHom K y).range ↔ ∀ z : L, chiCoeff b z ≠ 0 → y ≤ z := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨a, rfl⟩ z hz; change chiCoeff (iciAlgHom K y a) z ≠ 0 at hz
    rw [chiCoeff_iciAlgHom] at hz; split_ifs at hz with h
    · exact h
    · exact absurd rfl hz
  · intro hb
    refine ⟨MonoidAlgebra.coeffEquiv.symm
      (Finsupp.comapDomain (iciMonoidHom y) b.coeff (iciMonoidHom_injective y).injOn), ?_⟩
    apply intersectionAlgebra_ext; intro z
    change chiCoeff (iciAlgHom K y _) z = chiCoeff b z; rw [chiCoeff_iciAlgHom]
    split_ifs with h
    · exact Finsupp.comapDomain_apply _ _ _ _
    · exact (not_not.mp fun hz ↦ h (hb z hz)).symm

/-- **Quotient/interval reduction for `coatomProd`**: in any finite meet-semilattice with top,
the coefficient of `χ_w` in `coatomProd K L` equals that of `χ_⟨w, le_rfl⟩` in `Set.Ici w`. -/
theorem chiCoeff_coatomProd_eq_ici (K : Type v) [CommRing K] [Fintype L]
    (w : L) [Fintype (Set.Ici w)] :
    chiCoeff (coatomProd K L) w =
      chiCoeff (coatomProd K (Set.Ici w)) ⟨w, Set.mem_Ici.mpr le_rfl⟩ := by
  classical
  have hcoatom : ∀ z : Set.Ici w, IsCoatom z ↔ IsCoatom z.1 := fun z ↦
    ⟨fun hz ↦ ⟨fun htop ↦ hz.1 (Subtype.ext htop), fun x hzx ↦
        congrArg Subtype.val (hz.2 ⟨x, Set.mem_Ici.mpr (z.2.trans hzx.le)⟩ hzx)⟩,
      fun hz ↦ ⟨fun htop ↦ hz.1 (congrArg Subtype.val htop), fun x hzx ↦
        Subtype.ext (hz.2 x.1 hzx)⟩⟩
  have himg : iciAlgHom K w (coatomProd K (Set.Ici w)) =
      ∏ m ∈ (Finset.univ.filter (IsCoatom (α := L))).filter (fun m ↦ w ≤ m), (1 - chi K m) := by
    rw [coatomProd_eq, map_prod]
    refine Finset.prod_bij (fun z _ ↦ z.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
      (fun z _ ↦ by simp [map_sub, map_one, iciAlgHom_chi])
    · intro z hz; rw [Finset.mem_filter] at hz ⊢
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcoatom z).mp hz.2⟩, z.2⟩
    · intro m hm; rw [Finset.mem_filter, Finset.mem_filter] at hm
      exact ⟨⟨m, hm.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hcoatom ⟨m, hm.2⟩).mpr hm.1.2⟩, rfl⟩
  rw [coatomProd_eq, chiCoeff_prod_one_sub_chi_eq_filter_le, ← himg, chiCoeff_iciAlgHom]; simp
end IntervalEmbedding

section FunctorLemma44
variable {R : Type u} [Ring R] {κ : Type w} {M_fam : κ → ModuleCat.{u} R}

private def quotientOrderIsoExposed {X : AddFunctorCat M_fam} (Y : AddSubfunctor X) :
    AddSubfunctor Y.quotient ≃o Set.Ici Y where
  toFun Z := ⟨AddSubfunctor.comap Y.π Z, fun A x hx ↦ by
    rw [AddSubfunctor.mem_comap, AddSubfunctor.π_app_apply, (QuotientAddGroup.eq_zero_iff x).mpr hx]
    exact (Z.obj A).zero_mem⟩
  invFun L := AddSubfunctor.map Y.π L.1
  left_inv Z := by
    ext A q; simp only [AddSubfunctor.mem_map, AddSubfunctor.mem_comap]
    obtain ⟨x, rfl⟩ := (AddFunctorCat.epi_iff_surjective_app Y.π).mp inferInstance A q
    exact ⟨fun ⟨_, hy, hyeq⟩ ↦ hyeq ▸ hy, fun hq ↦ ⟨x, hq, rfl⟩⟩
  right_inv L := Subtype.ext <| by
    ext A x; simp only [AddSubfunctor.mem_comap, AddSubfunctor.mem_map]
    refine ⟨fun ⟨y, hy, hyeq⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
    simpa using (L.1.obj A).add_mem (L.2 A (QuotientAddGroup.eq_iff_sub_mem.mp hyeq.symm)) hy
  map_rel_iff' := ⟨fun h A q hq ↦ by
      obtain ⟨x, rfl⟩ := (AddFunctorCat.epi_iff_surjective_app Y.π).mp inferInstance A q
      exact AddSubfunctor.mem_comap.mp (h A (AddSubfunctor.mem_comap.mpr hq)),
    fun h ↦ (AddSubfunctor.gc_map_comap Y.π).monotone_u h⟩

private def subfunctorOrderIsoExposed {F : AddFunctorCat M_fam} (H : AddSubfunctor F) :
    AddSubfunctor H.toFunctor ≃o Set.Iic H where
  toFun K := ⟨AddSubfunctor.map H.ι K,
    (AddSubfunctor.gc_map_comap H.ι).monotone_l le_top |>.trans H.range_ι.le⟩
  invFun L := AddSubfunctor.comap H.ι L.1
  left_inv K := by
    ext A x; simp only [AddSubfunctor.mem_comap, AddSubfunctor.mem_map]
    exact ⟨fun ⟨_, hy, hyeq⟩ ↦ Subtype.ext hyeq ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  right_inv L := Subtype.ext <| by
    ext A x; simp only [AddSubfunctor.mem_map, AddSubfunctor.mem_comap]
    exact ⟨fun ⟨_, hy, hyeq⟩ ↦ hyeq ▸ hy, fun hx ↦ ⟨⟨x, L.2 A hx⟩, hx, rfl⟩⟩
  map_rel_iff' := ⟨fun h A x hx ↦ by
      obtain ⟨_, hy, hyeq⟩ :=
        AddSubfunctor.mem_map.mp (h A (AddSubfunctor.mem_map.mpr ⟨x, hx, rfl⟩))
      exact Subtype.ext hyeq ▸ hy,
    fun h ↦ (AddSubfunctor.gc_map_comap H.ι).monotone_l h⟩

/-- **Lemma 4.4 (2, functor form)**: canonical embedding `B_{X/Y} ↪ B_X` sending
`χ_Z ↦ χ_{comap Y.π Z}`. -/
noncomputable def quotientAlgHom (K : Type v) [CommSemiring K] {X : AddFunctorCat M_fam}
    (Y : AddSubfunctor X) :
    IntersectionAlgebra K (AddSubfunctor Y.quotient) →ₐ[K]
      IntersectionAlgebra K (AddSubfunctor X) :=
  (iciAlgHom K Y).comp (algEquivOfOrderIso K (quotientOrderIsoExposed Y)).toAlgHom

@[simp] theorem quotientAlgHom_chi (K : Type v) [CommSemiring K] {X : AddFunctorCat M_fam}
    (Y : AddSubfunctor X) (Z : AddSubfunctor Y.quotient) :
    quotientAlgHom K Y (chi K Z) = chi K (AddSubfunctor.comap Y.π Z) := by
  simp [quotientAlgHom, quotientOrderIsoExposed]
theorem quotientAlgHom_injective (K : Type v) [CommSemiring K] {X : AddFunctorCat M_fam}
    (Y : AddSubfunctor X) : Function.Injective (quotientAlgHom K Y) :=
  (iciAlgHom_injective K Y).comp (algEquivOfOrderIso K (quotientOrderIsoExposed Y)).injective
theorem mem_range_quotientAlgHom_iff (K : Type v) [CommSemiring K] {X : AddFunctorCat M_fam}
    (Y : AddSubfunctor X) (b : IntersectionAlgebra K (AddSubfunctor X)) :
    b ∈ (quotientAlgHom K Y).range ↔ ∀ Z : AddSubfunctor X, chiCoeff b Z ≠ 0 → Y ≤ Z := by
  rw [← mem_range_iciAlgHom_iff K Y b]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨algEquivOfOrderIso K (quotientOrderIsoExposed Y) a, ha⟩,
    fun ⟨a, ha⟩ ↦ ⟨(algEquivOfOrderIso K (quotientOrderIsoExposed Y)).symm a, by
      simpa [quotientAlgHom] using ha⟩⟩
theorem chiCoeff_quotientAlgHom_apply (K : Type v) [CommSemiring K] {X : AddFunctorCat M_fam}
    (Y : AddSubfunctor X) (a : IntersectionAlgebra K (AddSubfunctor Y.quotient))
    (Z : AddSubfunctor Y.quotient) :
    chiCoeff (quotientAlgHom K Y a) (AddSubfunctor.comap Y.π Z) = chiCoeff a Z := by
  classical
  have hle : Y ≤ AddSubfunctor.comap Y.π Z := (quotientOrderIsoExposed Y Z).2
  change chiCoeff (iciAlgHom K Y (algEquivOfOrderIso K (quotientOrderIsoExposed Y) a))
    (AddSubfunctor.comap Y.π Z) = chiCoeff a Z
  simp only [chiCoeff_iciAlgHom, hle, ↓reduceDIte]
  exact chiCoeff_algEquivOfOrderIso_apply K (quotientOrderIsoExposed Y) a Z
theorem chiCoeff_quotientAlgHom_bot (K : Type v) [CommSemiring K] {X : AddFunctorCat M_fam}
    (Y : AddSubfunctor X) (a : IntersectionAlgebra K (AddSubfunctor Y.quotient)) :
    chiCoeff (quotientAlgHom K Y a) Y = chiCoeff a ⊥ := by
  have h := chiCoeff_quotientAlgHom_apply K Y a ⊥
  rwa [show AddSubfunctor.comap Y.π ⊥ = Y from Y.ker_π] at h
end FunctorLemma44

/-- **Lemma 4.4 (3, abstract form)**: any monoid action by order automorphisms
`act : G → (L ≃o L)` induces an algebra automorphism action `G →* (B_L ≃ₐ[K] B_L)` with
`g • χ_y = χ_{act g y}`. -/
noncomputable def autAlgEquiv (K : Type v) [CommSemiring K] {G : Type*} [Monoid G]
    {L : Type u} [SemilatticeInf L] [OrderTop L]
    (act : G → (L ≃o L)) (h_one : ∀ x, act 1 x = x)
    (h_mul : ∀ g₁ g₂ x, act (g₁ * g₂) x = act g₁ (act g₂ x)) :
    G →* (IntersectionAlgebra K L ≃ₐ[K] IntersectionAlgebra K L) where
  toFun g := algEquivOfOrderIso K (act g)
  map_one' := by
    ext a ⟨y⟩
    have h1 : (act 1).symm y = y :=
      (act 1).injective (by rw [(act 1).apply_symm_apply, h_one])
    change chiCoeff (algEquivOfOrderIso K (act 1) a) y = chiCoeff a y
    rw [chiCoeff_algEquivOfOrderIso, h1]
  map_mul' g₁ g₂ := by
    ext a ⟨y⟩
    have hm : (act (g₁ * g₂)).symm y = (act g₂).symm ((act g₁).symm y) :=
      (act (g₁ * g₂)).injective (by
        rw [(act (g₁ * g₂)).apply_symm_apply, h_mul, (act g₂).apply_symm_apply,
          (act g₁).apply_symm_apply])
    change chiCoeff (algEquivOfOrderIso K (act (g₁ * g₂)) a) y =
      chiCoeff (algEquivOfOrderIso K (act g₁) (algEquivOfOrderIso K (act g₂) a)) y
    rw [chiCoeff_algEquivOfOrderIso, chiCoeff_algEquivOfOrderIso, chiCoeff_algEquivOfOrderIso, hm]

@[simp] theorem autAlgEquiv_chi (K : Type v) [CommSemiring K] {G : Type*} [Monoid G]
    {L : Type u} [SemilatticeInf L] [OrderTop L]
    (act : G → (L ≃o L)) (h_one : ∀ x, act 1 x = x)
    (h_mul : ∀ g₁ g₂ x, act (g₁ * g₂) x = act g₁ (act g₂ x)) (g : G) (y : L) :
    autAlgEquiv K act h_one h_mul g (chi K y) = chi K (act g y) :=
  algEquivOfOrderIso_chi K (act g) y

section FunctorAutAction
variable {R : Type u} [Ring R] {κ : Type w} {M_fam : κ → ModuleCat.{u} R}

private def mapOrderIsoExposed {F G : AddFunctorCat M_fam} (e : F ≅ G) :
    AddSubfunctor F ≃o AddSubfunctor G where
  toFun := AddSubfunctor.map e.hom
  invFun := AddSubfunctor.map e.inv
  left_inv H := by rw [← AddSubfunctor.map_comp, e.hom_inv_id, AddSubfunctor.map_id]
  right_inv H := by rw [← AddSubfunctor.map_comp, e.inv_hom_id, AddSubfunctor.map_id]
  map_rel_iff' := ⟨fun h ↦ by
      change AddSubfunctor.map e.hom _ ≤ AddSubfunctor.map e.hom _ at h
      have h' := (AddSubfunctor.gc_map_comap e.inv).monotone_l h
      rwa [← AddSubfunctor.map_comp, ← AddSubfunctor.map_comp, e.hom_inv_id,
        AddSubfunctor.map_id, AddSubfunctor.map_id] at h',
    fun h ↦ (AddSubfunctor.gc_map_comap e.hom).monotone_l h⟩

/-- **Lemma 4.4 (3, functor form)**: action of `Aut X` on `IntersectionAlgebra K (AddSubfunctor X)`
by `K`-algebra automorphisms sending `g • χ_Y = χ_{g(Y)}`. -/
noncomputable def autFunctorAlgEquiv (K : Type v) [CommSemiring K] (X : AddFunctorCat M_fam) :
    Aut X →*
      (IntersectionAlgebra K (AddSubfunctor X) ≃ₐ[K] IntersectionAlgebra K (AddSubfunctor X)) :=
  autAlgEquiv K (fun g : Aut X ↦ mapOrderIsoExposed g.asIso)
    (fun Y ↦ AddSubfunctor.map_id Y)
    (fun g₁ g₂ Y ↦ by
      change AddSubfunctor.map (g₂.asIso.hom ≫ g₁.asIso.hom) Y =
        AddSubfunctor.map g₁.asIso.hom (AddSubfunctor.map g₂.asIso.hom Y)
      exact AddSubfunctor.map_comp _ _ _)

@[simp] theorem autFunctorAlgEquiv_chi (K : Type v) [CommSemiring K] (X : AddFunctorCat M_fam)
    (g : Aut X) (Y : AddSubfunctor X) :
    autFunctorAlgEquiv K X g (chi K Y) = chi K (AddSubfunctor.map g.asIso.hom Y) :=
  autAlgEquiv_chi K _ _ _ g Y
end FunctorAutAction
end Lemma44

/-! ### 3. Tensor-product and indexed-product factorization (`eq:tensorproduct`) -/

section ProductFactorization

/-- Binary tensor-product decomposition `B_{L₁ × L₂} ≃ₐ[K] B_{L₁} ⊗[K] B_{L₂}`
(Eq. `eq:tensorproduct`). -/
noncomputable def prodTensorAlgEquiv (K : Type v) [CommSemiring K]
    (L₁ : Type u₁) [SemilatticeInf L₁] [OrderTop L₁]
    (L₂ : Type u₂) [SemilatticeInf L₂] [OrderTop L₂] :
    IntersectionAlgebra K (L₁ × L₂) ≃ₐ[K]
      (IntersectionAlgebra K L₁ ⊗[K] IntersectionAlgebra K L₂) := by
  let toF : IntersectionAlgebra K (L₁ × L₂) →ₐ[K]
      (IntersectionAlgebra K L₁ ⊗[K] IntersectionAlgebra K L₂) :=
    MonoidAlgebra.lift K (IntersectionAlgebra K L₁ ⊗[K] IntersectionAlgebra K L₂)
      (InfMonoid (L₁ × L₂))
      { toFun := fun a ↦ chi K a.val.1 ⊗ₜ[K] chi K a.val.2
        map_one' := by simp [Algebra.TensorProduct.one_def]
        map_mul' := fun a b ↦ by simp [Algebra.TensorProduct.tmul_mul_tmul] }
  let inlF : IntersectionAlgebra K L₁ →ₐ[K] IntersectionAlgebra K (L₁ × L₂) :=
    MonoidAlgebra.mapDomainAlgHom K K
      { toFun := fun a ↦ ⟨(a.val, ⊤)⟩, map_one' := rfl, map_mul' := fun _ _ ↦ by ext <;> simp }
  let inrF : IntersectionAlgebra K L₂ →ₐ[K] IntersectionAlgebra K (L₁ × L₂) :=
    MonoidAlgebra.mapDomainAlgHom K K
      { toFun := fun b ↦ ⟨(⊤, b.val)⟩, map_one' := rfl, map_mul' := fun _ _ ↦ by ext <;> simp }
  let invF : (IntersectionAlgebra K L₁ ⊗[K] IntersectionAlgebra K L₂) →ₐ[K]
      IntersectionAlgebra K (L₁ × L₂) :=
    Algebra.TensorProduct.lift inlF inrF fun _ _ ↦ Commute.all _ _
  refine AlgEquiv.ofAlgHom toF invF ?_ ?_
  · apply Algebra.TensorProduct.ext
    · apply MonoidAlgebra.algHom_ext
      · intro ⟨x⟩; change toF (invF (chi K x ⊗ₜ[K] 1)) = chi K x ⊗ₜ[K] 1
        simp only [invF, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
        rw [show inlF (chi K x) = chi K (x, ⊤) by simp [inlF, chi]]
        simp [toF, chi, ← MonoidAlgebra.one_def]
      · ext
    · apply MonoidAlgebra.algHom_ext
      · intro ⟨y⟩; change toF (invF (1 ⊗ₜ[K] chi K y)) = 1 ⊗ₜ[K] chi K y
        simp only [invF, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
        rw [show inrF (chi K y) = chi K (⊤, y) by simp [inrF, chi]]
        simp [toF, chi, ← MonoidAlgebra.one_def]
      · ext
  · apply MonoidAlgebra.algHom_ext
    · rintro ⟨⟨x, y⟩⟩; change invF (toF (chi K (x, y))) = chi K (x, y)
      rw [show toF (chi K (x, y)) = chi K x ⊗ₜ[K] chi K y by simp [toF, chi]]
      simp only [invF, Algebra.TensorProduct.lift_tmul]
      rw [show inlF (chi K x) = chi K (x, ⊤) by simp [inlF, chi],
        show inrF (chi K y) = chi K (⊤, y) by simp [inrF, chi], chi_mul_chi]; simp
    · ext

@[simp] theorem prodTensorAlgEquiv_chi (K : Type v) [CommSemiring K]
    {L₁ : Type u₁} [SemilatticeInf L₁] [OrderTop L₁]
    {L₂ : Type u₂} [SemilatticeInf L₂] [OrderTop L₂] (x : L₁) (y : L₂) :
    prodTensorAlgEquiv K L₁ L₂ (chi K (x, y)) = chi K x ⊗ₜ[K] chi K y := by
  simp [prodTensorAlgEquiv, chi]

/-- Coordinate algebra inclusion `B_{L i} →ₐ[K] B_{∀ j, L j}` sending `χ_y ↦ χ_{update ⊤ i y}`. -/
noncomputable def coordAlgHom (K : Type v) [CommSemiring K] {ι : Type*} [DecidableEq ι]
    (L : ι → Type u) [∀ i, SemilatticeInf (L i)] [∀ i, OrderTop (L i)] (i : ι) :
    IntersectionAlgebra K (L i) →ₐ[K] IntersectionAlgebra K (∀ j, L j) :=
  MonoidAlgebra.mapDomainAlgHom K K
    { toFun := fun a ↦ ⟨Function.update ⊤ i a.val⟩
      map_one' := by ext j; rcases eq_or_ne j i with rfl | h <;> simp [*]
      map_mul' := fun a b ↦ by ext j; rcases eq_or_ne j i with rfl | h <;> simp [*] }

@[simp] theorem coordAlgHom_chi (K : Type v) [CommSemiring K] {ι : Type*} [DecidableEq ι]
    (L : ι → Type u) [∀ i, SemilatticeInf (L i)] [∀ i, OrderTop (L i)] (i : ι) (y : L i) :
    coordAlgHom K L i (chi K y) = chi K (Function.update ⊤ i y) := by
  simp [coordAlgHom, chi, MonoidAlgebra.mapDomainAlgHom_apply]

private lemma finset_univ_inf_update_top {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L : ι → Type u} [∀ i, SemilatticeInf (L i)] [∀ i, OrderTop (L i)] (f : ∀ i, L i) :
    (Finset.univ.inf fun i ↦ Function.update (⊤ : ∀ j, L j) i (f i)) = f := by
  funext j; refine le_antisymm ?_ ?_
  · simpa using (Finset.inf_le (f := fun i ↦ Function.update (⊤ : ∀ k, L k) i (f i))
      (Finset.mem_univ j)) j
  · have heval : ∀ (s : Finset ι) (g : ι → ∀ k, L k), (s.inf g) j = s.inf (fun i ↦ g i j) := by
      intro s g; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.inf_insert]
    rw [heval]
    refine Finset.le_inf fun i _ ↦ ?_
    rcases eq_or_ne j i with rfl | h <;> simp [*]

/-- Coefficients of a product of coordinate-embedded elements factor coordinatewise. -/
theorem chiCoeff_prod_coordAlgHom (K : Type v) [CommSemiring K] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (L : ι → Type u) [∀ i, SemilatticeInf (L i)] [∀ i, OrderTop (L i)]
    [∀ i, Finite (L i)] (a : ∀ i, IntersectionAlgebra K (L i)) (x : ∀ i, L i) :
    chiCoeff (∏ i : ι, coordAlgHom K L i (a i)) x = ∏ i : ι, chiCoeff (a i) (x i) := by
  classical
  have : ∀ i, Fintype (L i) := fun i ↦ Fintype.ofFinite (L i)
  have hprod : ∏ i : ι, coordAlgHom K L i (a i) =
      ∑ f : (∀ i, L i), (∏ i : ι, chiCoeff (a i) (f i)) • chi K f := by
    have h1 : ∀ i : ι, coordAlgHom K L i (a i) =
        ∑ y : L i, chiCoeff (a i) y • chi K (Function.update ⊤ i y) := fun i ↦ by
      conv_lhs => rw [intersectionAlgebra_eq_sum_chi (a i)]
      simp [map_sum, map_smul, coordAlgHom_chi]
    simp_rw [h1, Fintype.prod_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.prod_smul, chi_prod, finset_univ_inf_update_top]
  rw [hprod, chiCoeff_sum]; simp [chiCoeff_smul, chiCoeff_chi]

private lemma isCoatom_pi_iff {ι : Type*} [DecidableEq ι]
    {L : ι → Type u} [∀ i, SemilatticeInf (L i)] [∀ i, OrderTop (L i)] (f : ∀ i, L i) :
    IsCoatom f ↔ ∃ (i : ι) (m : L i), IsCoatom m ∧ f = Function.update ⊤ i m := by
  refine ⟨fun hf ↦ ?_, ?_⟩
  · have hne : ∃ i, f i ≠ ⊤ := by by_contra h; push Not at h; exact hf.1 (funext h)
    obtain ⟨i, hi⟩ := hne
    let g : ∀ j, L j := Function.update ⊤ i (f i)
    have hfg : f ≤ g := fun j ↦ by rcases eq_or_ne j i with rfl | h <;> simp [g, *]
    have hgtop : g ≠ ⊤ := fun h ↦ hi (by simpa [g] using congrFun h i)
    have hfeq : f = g := (eq_or_lt_of_le hfg).resolve_right fun h ↦ hgtop (hf.2 g h)
    refine ⟨i, f i, ⟨hi, fun c hc ↦ ?_⟩, hfeq⟩
    have hlt : f < Function.update ⊤ i c := by
      rw [hfeq, lt_iff_le_and_ne]
      refine ⟨fun j ↦ ?_, fun h ↦ hc.ne (by simpa [g] using congrFun h i)⟩
      rcases eq_or_ne j i with rfl | h
      · simpa [g] using hc.le
      · simp [g, h]
    simpa using congrFun (hf.2 _ hlt) i
  · rintro ⟨i, m, hm, rfl⟩
    refine ⟨fun h ↦ hm.1 (by simpa using congrFun h i), fun g hg ↦ funext fun j ↦ ?_⟩
    rcases eq_or_ne j i with rfl | hij
    · rcases eq_or_lt_of_le (show m ≤ g j by simpa using hg.le j) with heq | hlt
      · exfalso; apply hg.ne; funext k
        rcases eq_or_ne k j with rfl | hkj
        · simpa using heq
        · have hk := hg.le k; simp only [Function.update_of_ne hkj, Pi.top_apply, top_le_iff] at hk
          simp [hkj, hk]
      · exact hm.2 (g j) hlt
    · simpa [hij] using hg.le j

/-- Product-lattice factorization of `coatomProd`: the `χ_x`-coefficient in a finite product of
bounded-above meet-semilattices equals the product of the coordinate coefficients. -/
theorem chiCoeff_coatomProd_pi (K : Type v) [CommRing K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ι → Type u) [∀ i, SemilatticeInf (L i)] [∀ i, OrderTop (L i)] [∀ i, Fintype (L i)]
    (x : ∀ i, L i) :
    chiCoeff (coatomProd K (∀ i, L i)) x = ∏ i : ι, chiCoeff (coatomProd K (L i)) (x i) := by
  classical
  rw [← chiCoeff_prod_coordAlgHom]; congr 1; rw [coatomProd_eq]
  have hcoord : ∀ i : ι, coordAlgHom K L i (coatomProd K (L i)) =
      ∏ m ∈ Finset.univ.filter (IsCoatom (α := L i)),
        (1 - chi K (Function.update (⊤ : ∀ j, L j) i m)) := fun i ↦ by
    rw [coatomProd_eq, map_prod]
    exact Finset.prod_congr rfl fun m _ ↦ by simp [map_sub, map_one, coordAlgHom_chi]
  simp_rw [hcoord]
  refine Eq.trans ?_ (Finset.prod_sigma' (Finset.univ : Finset ι)
    (fun i ↦ Finset.univ.filter (IsCoatom (α := L i)))
    (fun i m ↦ 1 - chi K (Function.update (⊤ : ∀ j, L j) i m))).symm
  refine (Finset.prod_bij (fun p _ ↦ Function.update (⊤ : ∀ j, L j) p.1 p.2)
    ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
  · rintro ⟨i, m⟩ hm
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hm ⊢
    exact (isCoatom_pi_iff _).mpr ⟨i, m, hm, rfl⟩
  · rintro ⟨i₁, m₁⟩ h₁ ⟨i₂, m₂⟩ h₂ heq
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h₁ h₂
    have hi : i₁ = i₂ := by
      by_contra hne; have h := congrFun heq i₁
      rw [Function.update_self, Function.update_of_ne hne] at h; exact h₁.1 h
    subst hi
    have hm : m₁ = m₂ := by simpa only [Function.update_self] using congrFun heq i₁
    subst hm; rfl
  · intro f hf; rw [Finset.mem_filter] at hf
    obtain ⟨i, m, hm, rfl⟩ := (isCoatom_pi_iff f).mp hf.2
    exact ⟨⟨i, m⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ i,
      Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩⟩, rfl⟩

end ProductFactorization

/-! ### 4. Vector-space hyperplane product in `B_{𝔽_q^b}` and Gaussian $q$-binomial recursion -/

section VectorSpaceCase

/-- Hyperplane product `P_b = ∏_{dim V = b - 1} (1 - χ_V)` in
`IntersectionAlgebra K (Submodule Fq (Fin b → Fq))` (Section 4, Eq. `eq:Pb`). -/
noncomputable def hyperplaneProd (K : Type v) [CommRing K] (Fq : Type u) [Field Fq] [Fintype Fq]
    (b : ℕ) : IntersectionAlgebra K (Submodule Fq (Fin b → Fq)) :=
  let _ : DecidablePred (fun V : Submodule Fq (Fin b → Fq) ↦ Module.finrank Fq V + 1 = b) :=
    Classical.decPred _
  ∏ V ∈ Finset.univ.filter (fun V : Submodule Fq (Fin b → Fq) ↦ Module.finrank Fq V + 1 = b),
    (1 - chi K V)

theorem isCoatom_submodule_iff_finrank_add_one {Fq : Type u} [Field Fq] {V : Type*}
    [AddCommGroup V] [Module Fq V] [FiniteDimensional Fq V] (W : Submodule Fq V) :
    IsCoatom W ↔ Module.finrank Fq W + 1 = Module.finrank Fq V := by
  refine ⟨fun hW ↦ ?_, fun hdim ↦ ?_⟩
  · have hne : ¬ (⊤ : Submodule Fq V) ≤ W := fun h ↦ hW.1 (top_unique h)
    obtain ⟨v, -, hv⟩ := IsConcreteLE.not_le_iff_exists.mp hne
    have hlt : W < W ⊔ Fq ∙ v := lt_of_le_of_ne le_sup_left fun heq ↦
      hv (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
    have hfr := Submodule.finrank_sup_span_singleton hv
    rw [hW.2 _ hlt, finrank_top] at hfr; exact hfr.symm
  · refine ⟨fun htop ↦ by rw [htop, finrank_top] at hdim; omega, fun U hWU ↦ ?_⟩
    have h1 := Submodule.finrank_lt_finrank_of_lt hWU; have h2 := Submodule.finrank_le U
    exact Submodule.eq_top_of_finrank_eq (by omega)

/-- `hyperplaneProd K Fq b` coincides with `coatomProd K (Submodule Fq (Fin b → Fq))`. -/
theorem hyperplaneProd_eq_coatomProd (K : Type v) [CommRing K] (Fq : Type u) [Field Fq]
    [Fintype Fq] (b : ℕ) :
    hyperplaneProd K Fq b = coatomProd K (Submodule Fq (Fin b → Fq)) := by
  classical rw [coatomProd_eq]; unfold hyperplaneProd
  refine Finset.prod_congr ?_ fun _ _ ↦ rfl
  ext V; simp [isCoatom_submodule_iff_finrank_add_one]

/-- Order automorphism of `Submodule Fq (Fin b → Fq)` induced by `g : GL (Fin b) Fq`. -/
noncomputable def glSubmoduleOrderIso (Fq : Type u) [Field Fq] (b : ℕ) (g : GL (Fin b) Fq) :
    Submodule Fq (Fin b → Fq) ≃o Submodule Fq (Fin b → Fq) :=
  Submodule.orderIsoMapComap (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv

/-- Action of `GL (Fin b) Fq` on `IntersectionAlgebra K (Submodule Fq (Fin b → Fq))`. -/
noncomputable def glAlgEquiv (K : Type v) [CommSemiring K] (Fq : Type u) [Field Fq] (b : ℕ) :
    GL (Fin b) Fq →*
      (IntersectionAlgebra K (Submodule Fq (Fin b → Fq)) ≃ₐ[K]
        IntersectionAlgebra K (Submodule Fq (Fin b → Fq))) :=
  autAlgEquiv K (glSubmoduleOrderIso Fq b)
    (fun V ↦ by
      ext x; change x ∈ V.map ((Matrix.GeneralLinearGroup.toLin (1 : GL (Fin b) Fq)).toLinearEquiv :
        (Fin b → Fq) →ₗ[Fq] (Fin b → Fq)) ↔ x ∈ V
      simp [LinearMap.GeneralLinearGroup.toLinearEquiv])
    (fun g₁ g₂ V ↦ by
      have hmap : ∀ g : GL (Fin b) Fq, ∀ W : Submodule Fq (Fin b → Fq),
          glSubmoduleOrderIso Fq b g W =
            W.map ((Matrix.GeneralLinearGroup.toLin g).toLinearEquiv : _ →ₗ[Fq] _) := fun _ _ ↦ rfl
      rw [hmap, hmap, hmap, ← Submodule.map_comp]
      congr 1; ext v; simp [LinearMap.GeneralLinearGroup.toLinearEquiv, map_mul])

/-- `GL (Fin b) Fq` acts transitively on subspaces of `Fin b → Fq` of equal `finrank`. -/
theorem exists_gl_map_eq_of_finrank_eq {Fq : Type u} [Field Fq] {b : ℕ}
    {V₁ V₂ : Submodule Fq (Fin b → Fq)} (hdim : Module.finrank Fq V₁ = Module.finrank Fq V₂) :
    ∃ g : GL (Fin b) Fq, glSubmoduleOrderIso Fq b g V₁ = V₂ := by
  obtain ⟨C₁, hC₁⟩ := Submodule.exists_isCompl V₁
  obtain ⟨C₂, hC₂⟩ := Submodule.exists_isCompl V₂
  have h1 := Submodule.finrank_add_eq_of_isCompl hC₁
  have h2 := Submodule.finrank_add_eq_of_isCompl hC₂
  let eV : V₁ ≃ₗ[Fq] V₂ := LinearEquiv.ofFinrankEq V₁ V₂ hdim
  let eC : C₁ ≃ₗ[Fq] C₂ := LinearEquiv.ofFinrankEq C₁ C₂ (by omega)
  let e : (Fin b → Fq) ≃ₗ[Fq] (Fin b → Fq) :=
    (Submodule.prodEquivOfIsCompl V₁ C₁ hC₁).symm.trans
      ((eV.prodCongr eC).trans (Submodule.prodEquivOfIsCompl V₂ C₂ hC₂))
  let g : GL (Fin b) Fq :=
    Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
  refine ⟨g, ?_⟩
  have hge : (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv = e := by
    ext x; simp [g, LinearMap.GeneralLinearGroup.toLinearEquiv,
      LinearMap.GeneralLinearGroup.ofLinearEquiv]
  change V₁.map ((Matrix.GeneralLinearGroup.toLin g).toLinearEquiv : _ →ₗ[Fq] _) = V₂
  rw [hge]; ext x; simp only [Submodule.mem_map]
  have hprod₁ : ∀ (v : Fin b → Fq) (hv : v ∈ V₁),
      Submodule.prodEquivOfIsCompl V₁ C₁ hC₁ (⟨v, hv⟩, 0) = v := fun _ _ ↦ by
    change (V₁.subtype.coprod C₁.subtype) (⟨_, _⟩, 0) = _; simp
  have hprod₂ : ∀ (w : V₂), Submodule.prodEquivOfIsCompl V₂ C₂ hC₂ (w, 0) = w.1 := fun _ ↦ by
    change (V₂.subtype.coprod C₂.subtype) (_, 0) = _; simp
  have hsymm : ∀ (v : Fin b → Fq) (hv : v ∈ V₁),
      (Submodule.prodEquivOfIsCompl V₁ C₁ hC₁).symm v = (⟨v, hv⟩, 0) := fun v hv ↦
    (Submodule.prodEquivOfIsCompl V₁ C₁ hC₁).injective
      (by rw [LinearEquiv.apply_symm_apply, hprod₁])
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨v, hv, rfl⟩
    change Submodule.prodEquivOfIsCompl V₂ C₂ hC₂
      ((eV.prodCongr eC) ((Submodule.prodEquivOfIsCompl V₁ C₁ hC₁).symm v)) ∈ V₂
    rw [hsymm v hv, LinearEquiv.prodCongr_apply, map_zero, hprod₂]; exact (eV ⟨v, hv⟩).2
  · refine ⟨(eV.symm ⟨x, hx⟩).1, (eV.symm ⟨x, hx⟩).2, ?_⟩
    change Submodule.prodEquivOfIsCompl V₂ C₂ hC₂
      ((eV.prodCongr eC) ((Submodule.prodEquivOfIsCompl V₁ C₁ hC₁).symm _)) = x
    rw [hsymm _ (eV.symm ⟨x, hx⟩).2, LinearEquiv.prodCongr_apply, map_zero, hprod₂,
      LinearEquiv.apply_symm_apply]

/-- **$\mathrm{GL}_b(\mathbb{F}_q)$-invariance**: the coefficient of `χ_V` in `hyperplaneProd`
depends only on `Module.finrank Fq V`. -/
theorem chiCoeff_hyperplaneProd_eq_of_finrank_eq (K : Type v) [CommRing K]
    (Fq : Type u) [Field Fq] [Fintype Fq] {b : ℕ} {V₁ V₂ : Submodule Fq (Fin b → Fq)}
    (hdim : Module.finrank Fq V₁ = Module.finrank Fq V₂) :
    chiCoeff (hyperplaneProd K Fq b) V₁ = chiCoeff (hyperplaneProd K Fq b) V₂ := by
  obtain ⟨g, hg⟩ := exists_gl_map_eq_of_finrank_eq hdim
  rw [hyperplaneProd_eq_coatomProd, ← hg, chiCoeff_coatomProd_orderIso]

/-- **Quotient reduction (`a_{m, b} = a_{0, b - m}`)**: for any `W : Submodule Fq (Fin b → Fq)`,
the coefficient of `χ_W` in `P_b` equals the coefficient of `χ_⊥` in `P_{b - dim W}`. -/
theorem chiCoeff_hyperplaneProd_eq_bot (K : Type v) [CommRing K]
    (Fq : Type u) [Field Fq] [Fintype Fq] {b : ℕ} (W : Submodule Fq (Fin b → Fq)) :
    chiCoeff (hyperplaneProd K Fq b) W =
      chiCoeff (hyperplaneProd K Fq (b - Module.finrank Fq W)) ⊥ := by
  classical let _ : Fintype (Set.Ici W) := Subtype.fintype (fun x ↦ W ≤ x)
  rw [hyperplaneProd_eq_coatomProd, hyperplaneProd_eq_coatomProd, chiCoeff_coatomProd_eq_ici]
  have hqdim : Module.finrank Fq ((Fin b → Fq) ⧸ W) =
      Module.finrank Fq (Fin (b - Module.finrank Fq W) → Fq) := by
    have h := Submodule.finrank_quotient_add_finrank W; rw [Module.finrank_fin_fun] at h ⊢; omega
  let eLin : ((Fin b → Fq) ⧸ W) ≃ₗ[Fq] (Fin (b - Module.finrank Fq W) → Fq) :=
    LinearEquiv.ofFinrankEq _ _ hqdim
  let eOrd : Set.Ici W ≃o Submodule Fq (Fin (b - Module.finrank Fq W) → Fq) :=
    (Submodule.comapMkQRelIso W).symm.trans (Submodule.orderIsoMapComap eLin)
  have hbot : eOrd ⟨W, Set.mem_Ici.mpr le_rfl⟩ = ⊥ := by
    have h1 : (Submodule.comapMkQRelIso W).symm ⟨W, Set.mem_Ici.mpr le_rfl⟩ = ⊥ :=
      (Submodule.comapMkQRelIso W).injective (by ext x; simp [Submodule.comapMkQRelIso])
    change (Submodule.orderIsoMapComap eLin)
      ((Submodule.comapMkQRelIso W).symm ⟨W, Set.mem_Ici.mpr le_rfl⟩) = ⊥
    rw [h1, map_bot]
  rw [← hbot, chiCoeff_coatomProd_orderIso]

private lemma augHom_hyperplaneProd_eq_zero (K : Type v) [CommRing K]
    (Fq : Type u) [Field Fq] [Fintype Fq] {b : ℕ} (hb : 1 ≤ b) :
    augHom K (Submodule Fq (Fin b → Fq)) (hyperplaneProd K Fq b) = 0 := by
  classical
  obtain ⟨V, _, hV⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule Fq (Fin b → Fq))
    (h := b - 1) (by rw [finrank_top, Module.finrank_fin_fun]; omega)
  rw [hyperplaneProd_eq_coatomProd, coatomProd_eq, map_prod]
  refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ V,
    (isCoatom_submodule_iff_finrank_add_one V).mpr (by rw [Module.finrank_fin_fun]; omega)⟩) ?_
  simp [map_sub, map_one, augHom_chi]

/-- Augmentation linear recursion for `a_k = chiCoeff (hyperplaneProd K Fq k) ⊥` (`b ≥ 1`):
`∑_{k=0}^b a_k · qBinom q b k = 0`. -/
theorem sum_chiCoeff_hyperplaneProd_mul_qBinom (K : Type v) [CommRing K]
    (Fq : Type u) [Field Fq] [Fintype Fq] {b : ℕ} (hb : 1 ≤ b) :
    ∑ k ∈ Finset.range (b + 1),
      chiCoeff (hyperplaneProd K Fq k) ⊥ * qBinom (Fintype.card Fq : K) b k = 0 := by
  classical have haug := augHom_hyperplaneProd_eq_zero K Fq hb
  rw [augHom_eq_sum_chiCoeff] at haug
  have hpart :
      ∑ V : Submodule Fq (Fin b → Fq), chiCoeff (hyperplaneProd K Fq b) V =
        ∑ m ∈ Finset.range (b + 1),
          ∑ V ∈ Finset.univ.filter (fun V : Submodule Fq (Fin b → Fq) ↦ Module.finrank Fq V = m),
            chiCoeff (hyperplaneProd K Fq b) V := by
    refine (Finset.sum_fiberwise_of_maps_to (fun V _ ↦ ?_) _).symm
    rw [Finset.mem_range, Nat.lt_succ_iff]
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le V
  rw [hpart] at haug
  have hstep :
      ∑ m ∈ Finset.range (b + 1),
          ∑ V ∈ Finset.univ.filter (fun V : Submodule Fq (Fin b → Fq) ↦ Module.finrank Fq V = m),
            chiCoeff (hyperplaneProd K Fq b) V =
        ∑ m ∈ Finset.range (b + 1),
          chiCoeff (hyperplaneProd K Fq (b - m)) ⊥ * qBinom (Fintype.card Fq : K) b (b - m) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmb : m ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hconst :
        ∑ V ∈ Finset.univ.filter (fun V : Submodule Fq (Fin b → Fq) ↦ Module.finrank Fq V = m),
            chiCoeff (hyperplaneProd K Fq b) V =
          ∑ _V ∈ Finset.univ.filter (fun V : Submodule Fq (Fin b → Fq) ↦ Module.finrank Fq V = m),
            chiCoeff (hyperplaneProd K Fq (b - m)) ⊥ :=
      Finset.sum_congr rfl fun V hV ↦ by
        rw [chiCoeff_hyperplaneProd_eq_bot, (Finset.mem_filter.mp hV).2]
    have hcast : ((qBinom (Fintype.card Fq) b m : ℕ) : K) = qBinom (Fintype.card Fq : K) b m := by
      simpa using RingHom.map_qBinom (Nat.castRingHom K) (Fintype.card Fq) b m
    rw [hconst, Finset.sum_const, nsmul_eq_mul, Submodule.card_finrank_eq,
      Module.finrank_fin_fun, mul_comm, hcast, qBinom_symm (Fintype.card Fq : K) hmb]
  rw [hstep] at haug
  have href := Finset.sum_range_reflect
    (fun k ↦ chiCoeff (hyperplaneProd K Fq k) ⊥ * qBinom (Fintype.card Fq : K) b k) (b + 1)
  simpa only [Nat.add_sub_cancel] using href.symm.trans haug

private lemma tri_succ (k : ℕ) : (k + 1) * k / 2 = k * (k - 1) / 2 + k := by
  cases k with
  | zero => rfl
  | succ m =>
    have h : (m + 2) * (m + 1) = (m + 1) * m + (m + 1) * 2 := by ring
    rw [Nat.add_sub_cancel, h, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]

/-- **$q$-binomial theorem**: over any commutative ring `R`,
`∏_{k=0}^{b-1} (1 + q^k t) = ∑_{k=0}^b q^{k(k-1)/2} qBinom q b k t^k`. -/
theorem qBinom_prod_eq_sum {R : Type*} [CommRing R] (q t : R) (b : ℕ) :
    ∏ k ∈ Finset.range b, (1 + q ^ k * t) =
      ∑ k ∈ Finset.range (b + 1), q ^ (k * (k - 1) / 2) * qBinom q b k * t ^ k := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.prod_range_succ, ih, mul_add, mul_one, Finset.sum_mul,
      Finset.sum_range_succ' (fun k ↦ q ^ (k * (k - 1) / 2) * qBinom q b k * t ^ k) b,
      Finset.sum_range_succ (fun k ↦ q ^ (k * (k - 1) / 2) * qBinom q b k * t ^ k * (q ^ b * t)) b,
      Finset.sum_range_succ' (fun k ↦ q ^ (k * (k - 1) / 2) * qBinom q (b + 1) k * t ^ k) (b + 1)]
    simp only [Nat.add_sub_cancel, Nat.zero_sub, Nat.zero_mul, Nat.zero_div, pow_zero,
      qBinom_zero_right, mul_one]
    rw [Finset.sum_range_succ
      (fun k ↦ q ^ ((k + 1) * k / 2) * qBinom q (b + 1) (k + 1) * t ^ (k + 1)) b]
    have hmid :
        (∑ k ∈ Finset.range b, q ^ ((k + 1) * k / 2) * qBinom q b (k + 1) * t ^ (k + 1)) +
          ∑ k ∈ Finset.range b, q ^ (k * (k - 1) / 2) * qBinom q b k * t ^ k * (q ^ b * t) =
          ∑ k ∈ Finset.range b, q ^ ((k + 1) * k / 2) * qBinom q (b + 1) (k + 1) * t ^ (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkb : k < b := Finset.mem_range.mp hk
      have hexp : k * (k - 1) / 2 + b = (k + 1) * k / 2 + (b - k) := by rw [tri_succ]; omega
      rw [qBinom_succ_succ_dual, pow_succ,
        show q ^ (k * (k - 1) / 2) * qBinom q b k * t ^ k * (q ^ b * t) =
            q ^ (k * (k - 1) / 2 + b) * qBinom q b k * (t ^ k * t) by rw [pow_add]; ring,
        hexp, pow_add]; ring
    have hlast :
        q ^ (b * (b - 1) / 2) * qBinom q b b * t ^ b * (q ^ b * t) =
          q ^ ((b + 1) * b / 2) * qBinom q (b + 1) (b + 1) * t ^ (b + 1) := by
      rw [qBinom_self, qBinom_self, tri_succ, pow_add, pow_succ]; ring
    linear_combination hmid + hlast

/-- Specialization of the $q$-binomial theorem at `t = -1` for `b ≥ 1`. -/
theorem sum_neg_one_pow_qBinom_eq_zero {R : Type*} [CommRing R] (q : R) {b : ℕ} (hb : 1 ≤ b) :
    ∑ k ∈ Finset.range (b + 1),
      (-1 : R) ^ k * q ^ (k * (k - 1) / 2) * qBinom q b k = 0 := by
  have h := (qBinom_prod_eq_sum q (-1 : R) b).symm
  have hprod : ∏ k ∈ Finset.range b, (1 + q ^ k * (-1 : R)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 0 < b)) (by simp)
  rw [hprod] at h; rw [← h]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Closed form for `a_b` in Section 4**: over any commutative ring `K` and finite field `Fq`
of cardinality `q`, `chiCoeff (hyperplaneProd K Fq b) ⊥ = (-1)^b * q^{b(b-1)/2}`. -/
theorem chiCoeff_bot_hyperplaneProd (K : Type v) [CommRing K]
    (Fq : Type u) [Field Fq] [Fintype Fq] (b : ℕ) :
    chiCoeff (hyperplaneProd K Fq b) ⊥ =
      (-1 : K) ^ b * (Fintype.card Fq : K) ^ (b * (b - 1) / 2) := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    cases b with
    | zero =>
      have htop : (⊥ : Submodule Fq (Fin 0 → Fq)) = ⊤ := Subsingleton.elim _ _
      simp [hyperplaneProd, htop]
    | succ n =>
      have hrec := sum_chiCoeff_hyperplaneProd_mul_qBinom K Fq (b := n + 1) (Nat.succ_pos n)
      have hqbin := sum_neg_one_pow_qBinom_eq_zero (Fintype.card Fq : K) (b := n + 1)
        (Nat.succ_pos n)
      rw [Finset.sum_range_succ, qBinom_self, mul_one] at hrec hqbin
      have hsum :
          ∑ k ∈ Finset.range (n + 1),
              chiCoeff (hyperplaneProd K Fq k) ⊥ * qBinom (Fintype.card Fq : K) (n + 1) k =
            ∑ k ∈ Finset.range (n + 1),
              (-1 : K) ^ k * (Fintype.card Fq : K) ^ (k * (k - 1) / 2) *
                qBinom (Fintype.card Fq : K) (n + 1) k :=
        Finset.sum_congr rfl fun k hk ↦ by rw [ih k (Finset.mem_range.mp hk)]
      rw [hsum] at hrec; linear_combination hrec - hqbin

/-- **Non-vanishing in `B_{𝔽_q^b}`**: in characteristic `0`,
`chiCoeff (hyperplaneProd K Fq b) ⊥ ≠ 0`. -/
theorem chiCoeff_bot_hyperplaneProd_ne_zero (K : Type v) [Field K] [CharZero K]
    (Fq : Type u) [Field Fq] [Fintype Fq] (b : ℕ) :
    chiCoeff (hyperplaneProd K Fq b) ⊥ ≠ 0 := by
  rw [chiCoeff_bot_hyperplaneProd]
  exact mul_ne_zero (pow_ne_zero b (by norm_num))
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (ne_of_gt Fintype.card_pos)))
end VectorSpaceCase

/-! ### 5. Semisimple Wedderburn lattice reduction and Proposition 4.5 core -/
section SemisimpleReduction
variable {R : Type u} [Ring R] {κ : Type w} {M_fam : κ → ModuleCat.{u} R}

private lemma addSubfunctor_eq_sSup_atoms_of_isSemisimple [Finite κ]
    {F : AddFunctorCat M_fam} (hF : IsSemisimpleFunctor F) (H : AddSubfunctor F) :
    H = ⨆ A ∈ {A : AddSubfunctor F | A ≤ H ∧ IsAtom A}, A := by
  refine le_antisymm ?_ (iSup₂_le fun _ hA ↦ hA.1)
  have hHss : IsSemisimpleFunctor H.toFunctor := hF.toFunctor H
  have htop : sSup {A : AddSubfunctor H.toFunctor | IsAtom A} = ⊤ := by
    rwa [isSemisimpleFunctor_def, socle_eq_sSup_atoms] at hHss
  let e := subfunctorOrderIsoExposed H
  have hle_sup : (⊤ : AddSubfunctor H.toFunctor) ≤
      AddSubfunctor.comap H.ι (⨆ A ∈ {A : AddSubfunctor F | A ≤ H ∧ IsAtom A}, A) := by
    rw [← htop]; refine sSup_le fun A hA ↦ (AddSubfunctor.gc_map_comap H.ι).le_iff_le.mp ?_
    have hle : AddSubfunctor.map H.ι A ≤ H := (e A).2
    have hAtomIic : IsAtom (e A) := (e.isAtom_iff A).mpr hA
    have hAtom : IsAtom (AddSubfunctor.map H.ι A) :=
      ⟨fun h0 ↦ hAtomIic.1 (Subtype.ext h0), fun B hB ↦
        congrArg Subtype.val (hAtomIic.2 ⟨B, Set.mem_Iic.mpr (hB.le.trans hle)⟩ hB)⟩
    exact le_iSup₂_of_le (AddSubfunctor.map H.ι A) ⟨hle, hAtom⟩ le_rfl
  intro X x hx
  obtain ⟨a, ha⟩ := AddSubfunctor.mem_range.mp (H.range_ι.symm ▸ hx)
  exact ha ▸ AddSubfunctor.mem_comap.mp (hle_sup X (trivial : a ∈ (⊤ : AddSubfunctor _).obj X))

private lemma exists_dual_annihilating {E : Type*} [Field E] {b : ℕ}
    (W : Submodule E (Fin b → E)) {v : Fin b → E} (hv : v ∉ W) :
    ∃ α : (Fin b → E) →ₗ[E] E, (∀ w ∈ W, α w = 0) ∧ α v ≠ 0 := by
  let qv : (Fin b → E) ⧸ W := W.mkQ v
  have hqv : qv ≠ 0 := fun h ↦ hv ((Submodule.Quotient.mk_eq_zero W).mp h)
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (E ∙ qv)
  let e := Submodule.prodEquivOfIsCompl (E ∙ qv) C hC
  let proj : ((Fin b → E) ⧸ W) →ₗ[E] (E ∙ qv) :=
    (LinearMap.fst E (E ∙ qv) C).comp e.symm.toLinearMap
  let coord1 : (E ∙ qv) ≃ₗ[E] E := (LinearEquiv.toSpanNonzeroSingleton E _ qv hqv).symm
  let α : (Fin b → E) →ₗ[E] E := coord1.toLinearMap.comp (proj.comp W.mkQ)
  refine ⟨α, fun w hw ↦ by simp [α, (Submodule.Quotient.mk_eq_zero W).mpr hw], ?_⟩
  have h1 : e.symm qv = (⟨qv, Submodule.mem_span_singleton_self qv⟩, 0) :=
    e.injective (by
      rw [LinearEquiv.apply_symm_apply]
      change qv = ((E ∙ qv).subtype.coprod C.subtype) (⟨qv, _⟩, 0); simp)
  have h2 : proj qv = ⟨qv, Submodule.mem_span_singleton_self qv⟩ := by
    change (LinearMap.fst E (E ∙ qv) C) (e.symm qv) = _; rw [h1]; rfl
  have h3 : coord1 ⟨qv, Submodule.mem_span_singleton_self qv⟩ = 1 :=
    (LinearEquiv.toSpanNonzeroSingleton E _ qv hqv).injective (by simp [coord1])
  change coord1 (proj qv) ≠ 0; rw [h2, h3]; exact one_ne_zero

/-- **Isotypic Wedderburn lattice isomorphism**: for any simple functor `S` and multiplicity `b`,
the subfunctor lattice of `S^b = ⨁ (_ : Fin b), S` is order-isomorphic to the subspace lattice
`Submodule (End S) (Fin b → End S)`. -/
noncomputable def isotypicSubfunctorOrderIso [Finite κ] (S : AddFunctorCat M_fam) [Simple S]
    (b : ℕ) :
    AddSubfunctor (⨁ fun (_ : Fin b) ↦ S) ≃o Submodule (End S) (Fin b → End S) := by
  let _ : Field (End S) := (isField_end_of_simple S).toField
  let F := ⨁ fun (_ : Fin b) ↦ S
  let ofCoord : (Fin b → End S) → (S ⟶ F) := fun v ↦ biproduct.lift fun j ↦ (v j).asHom
  have hofCoord_zero : ofCoord 0 = 0 := by apply biproduct.hom_ext; intro j; simp [ofCoord]
  have hofCoord_add : ∀ v w, ofCoord (v + w) = ofCoord v + ofCoord w := fun v w ↦ by
    apply biproduct.hom_ext; intro j; simp [ofCoord]
  have hofCoord_smul : ∀ (e : End S) (v : Fin b → End S),
      ofCoord (e • v) = e.asHom ≫ ofCoord v := fun e v ↦ by
    apply biproduct.hom_ext; intro j
    simp only [ofCoord, biproduct.lift_π, Category.assoc, Pi.smul_apply, smul_eq_mul]
    exact congrArg End.asHom ((isField_end_of_simple S).mul_comm e (v j))
  let toF : AddSubfunctor F → Submodule (End S) (Fin b → End S) := fun H ↦
    { carrier := { v | AddSubfunctor.range (ofCoord v) ≤ H }
      zero_mem' := by
        change AddSubfunctor.range (ofCoord 0) ≤ H; rw [hofCoord_zero]
        intro X x hx; obtain ⟨_, rfl⟩ := AddSubfunctor.mem_range.mp hx
        simp [(H.obj X).zero_mem]
      add_mem' := fun {v w} hv hw X x hx ↦ by
        obtain ⟨s, rfl⟩ := AddSubfunctor.mem_range.mp hx
        rw [hofCoord_add, AddFunctorCat.hom_add_app_apply]
        exact (H.obj X).add_mem (hv X (AddSubfunctor.mem_range.mpr ⟨s, rfl⟩))
          (hw X (AddSubfunctor.mem_range.mpr ⟨s, rfl⟩))
      smul_mem' := fun e {v} hv X x hx ↦ by
        obtain ⟨s, rfl⟩ := AddSubfunctor.mem_range.mp hx
        rw [hofCoord_smul, AddFunctorCat.hom_comp_app_apply]
        exact hv X (AddSubfunctor.mem_range.mpr ⟨e.asHom.hom.app X s, rfl⟩) }
  let invF : Submodule (End S) (Fin b → End S) → AddSubfunctor F := fun W ↦
    ⨆ v ∈ W, AddSubfunctor.range (ofCoord v)
  have hto_mono : Monotone toF := fun _ _ hle _ hv ↦ le_trans hv hle
  have hinv_mono : Monotone invF :=
    fun _ _ hle ↦ iSup₂_le fun v hv ↦ le_iSup₂_of_le v (hle hv) le_rfl
  have hleft : ∀ H : AddSubfunctor F, invF (toF H) = H := fun H ↦ by
    refine le_antisymm (iSup₂_le fun _ hv ↦ hv) ?_
    have hFss : IsSemisimpleFunctor F :=
      (isSemisimpleFunctor_iff_exists_biproduct_simple F).mpr
        ⟨b, fun _ ↦ S, fun _ ↦ inferInstance, ⟨Iso.refl F⟩⟩
    conv_lhs => rw [addSubfunctor_eq_sSup_atoms_of_isSemisimple hFss H]
    refine iSup₂_le fun A ⟨hAH, hAtom⟩ ↦ ?_
    have : Simple A.toFunctor := A.isAtom_iff_simple_toFunctor.mp hAtom
    have hιne : A.ι ≠ 0 := fun h0 ↦ hAtom.1 <| by
      rw [← A.range_ι, h0]; ext X x
      simp only [AddSubfunctor.mem_range, AddFunctorCat.hom_zero_app_apply,
        AddSubfunctor.bot_obj, AddSubgroup.mem_bot]
      exact ⟨fun ⟨_, hy⟩ ↦ hy.symm, fun hx ↦ ⟨0, hx.symm⟩⟩
    have hexj : ∃ j : Fin b, A.ι ≫ biproduct.π (fun _ : Fin b ↦ S) j ≠ 0 := by
      by_contra h; push Not at h; apply hιne
      calc A.ι = A.ι ≫ 𝟙 F := (Category.comp_id _).symm
        _ = A.ι ≫ ∑ j : Fin b, biproduct.π (fun _ : Fin b ↦ S) j ≫
              biproduct.ι (fun _ : Fin b ↦ S) j := by rw [biproduct.total]
        _ = ∑ j : Fin b, (A.ι ≫ biproduct.π (fun _ : Fin b ↦ S) j) ≫
              biproduct.ι (fun _ : Fin b ↦ S) j := by simp [Preadditive.comp_sum, Category.assoc]
        _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [h j, zero_comp]
    obtain ⟨j, hj⟩ := hexj
    have : IsIso (A.ι ≫ biproduct.π (fun _ : Fin b ↦ S) j) := isIso_of_hom_simple hj
    let eA : A.toFunctor ≅ S := asIso (A.ι ≫ biproduct.π (fun _ : Fin b ↦ S) j)
    let φ : S ⟶ F := eA.inv ≫ A.ι
    let v : Fin b → End S := fun i ↦ End.of (φ ≫ biproduct.π (fun _ : Fin b ↦ S) i)
    have hv_eq : ofCoord v = φ := by apply biproduct.hom_ext; intro i; simp [ofCoord, v]
    have hrange : AddSubfunctor.range (ofCoord v) = A := by
      rw [hv_eq, ← A.range_ι]
      ext X x; simp only [AddSubfunctor.mem_range, φ]
      refine ⟨fun ⟨s, hs⟩ ↦ ⟨eA.inv.hom.app X s, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨eA.hom.hom.app X a, ?_⟩⟩
      · simpa [AddFunctorCat.hom_comp_app_apply] using hs
      · rw [← AddFunctorCat.hom_comp_app_apply, eA.hom_inv_id_assoc, ha]
    exact hrange ▸ le_iSup₂_of_le v (show AddSubfunctor.range (ofCoord v) ≤ H from hrange ▸ hAH)
      le_rfl
  have hright : ∀ W : Submodule (End S) (Fin b → End S), toF (invF W) = W := fun W ↦ by
    refine le_antisymm ?_ (fun v hv ↦ le_iSup₂_of_le (f := fun u (_ : u ∈ W) ↦
      AddSubfunctor.range (ofCoord u)) v hv le_rfl)
    intro v hv; by_contra hvW
    obtain ⟨α, hαW, hαv⟩ := exists_dual_annihilating W hvW
    let c : Fin b → End S := fun j ↦ α (Pi.single j 1)
    let ψ : F ⟶ S := biproduct.desc fun j ↦ (c j).asHom
    have hcomp : ∀ u : Fin b → End S, ofCoord u ≫ ψ = (α u).asHom := fun u ↦ by
      have hu : u = ∑ j : Fin b, u j • Pi.single j (1 : End S) := by
        funext i; simp [Finset.sum_apply, Pi.single_apply]
      have hαu : α u = ∑ j : Fin b, c j * u j := by
        conv_lhs => rw [hu]; rw [map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [map_smul, smul_eq_mul, (isField_end_of_simple S).mul_comm]
      have hsum_asHom : ∀ (s : Finset (Fin b)) (g : Fin b → End S),
          (∑ j ∈ s, g j).asHom = ∑ j ∈ s, (g j).asHom := fun s g ↦ by
        induction s using Finset.induction_on with
        | empty => rfl | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      rw [biproduct.lift_desc, hαu, hsum_asHom]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
    have hinv_ker : invF W ≤ AddSubfunctor.ker ψ := by
      refine iSup₂_le fun w hw X x hx ↦ ?_
      obtain ⟨_, rfl⟩ := AddSubfunctor.mem_range.mp hx
      rw [AddSubfunctor.mem_ker, ← AddFunctorCat.hom_comp_app_apply, hcomp w, hαW w hw]; rfl
    have h0 : (α v).asHom = 0 := by
      rw [← hcomp v]; ext X s
      have hmem : (ofCoord v).hom.app X s ∈ (AddSubfunctor.ker ψ).obj X :=
        (le_trans hv hinv_ker) X (AddSubfunctor.mem_range.mpr ⟨s, rfl⟩)
      rw [AddFunctorCat.hom_comp_app_apply]; exact AddSubfunctor.mem_ker.mp hmem
    exact hαv (End.ext h0)
  exact
    { toFun := toF, invFun := invF, left_inv := hleft, right_inv := hright,
      map_rel_iff' := ⟨fun h ↦ by simpa [hleft] using hinv_mono h, fun h ↦ hto_mono h⟩ }

private noncomputable def isotypicBlocksSubfunctorOrderIso [Finite κ] {k : ℕ}
    (T : Fin k → AddFunctorCat M_fam) (hT : ∀ c, Simple (T c))
    (hnoniso : ∀ c₁ c₂, c₁ ≠ c₂ → IsEmpty (T c₁ ≅ T c₂)) (b : Fin k → ℕ) :
    AddSubfunctor (⨁ fun c : Fin k ↦ ⨁ fun (_ : Fin (b c)) ↦ T c) ≃o
      ∀ c : Fin k, AddSubfunctor (⨁ fun (_ : Fin (b c)) ↦ T c) := by
  let P : Fin k → AddFunctorCat M_fam := fun c ↦ ⨁ fun (_ : Fin (b c)) ↦ T c; let G := ⨁ P
  let toF : AddSubfunctor G → ∀ c : Fin k, AddSubfunctor (P c) :=
    fun H c ↦ AddSubfunctor.comap (biproduct.ι P c) H
  let invF : (∀ c : Fin k, AddSubfunctor (P c)) → AddSubfunctor G :=
    fun K ↦ ⨆ c : Fin k, AddSubfunctor.map (biproduct.ι P c) (K c)
  have hto_mono : Monotone toF := fun _ _ hle c ↦
    (AddSubfunctor.gc_map_comap (biproduct.ι P c)).monotone_u hle
  have hinv_mono : Monotone invF := fun _ _ hle ↦
    iSup_le fun c ↦ le_iSup_of_le c
      ((AddSubfunctor.gc_map_comap (biproduct.ι P c)).monotone_l (hle c))
  have hGss : IsSemisimpleFunctor G := by
    rw [isSemisimpleFunctor_def, eq_top_iff]; intro X x _
    have htot : x = ∑ c : Fin k, (biproduct.ι P c).hom.app X ((biproduct.π P c).hom.app X x) := by
      have ht := congrArg (fun η : G ⟶ G ↦ η.hom.app X x) (biproduct.total (f := P)).symm
      rw [hom_sum_app_apply] at ht; exact ht
    rw [htot]; refine sum_mem fun c _ ↦ ?_
    have hPss : IsSemisimpleFunctor (P c) :=
      (isSemisimpleFunctor_iff_exists_biproduct_simple (P c)).mpr
        ⟨b c, fun _ ↦ T c, fun _ ↦ hT c, ⟨Iso.refl (P c)⟩⟩
    exact (le_socle_of_isSemisimpleFunctor
      (hPss.of_iso (AddSubfunctor.rangeIsoOfMono (biproduct.ι P c)))) X
      (AddSubfunctor.mem_range.mpr ⟨(biproduct.π P c).hom.app X x, rfl⟩)
  have hleft : ∀ H : AddSubfunctor G, invF (toF H) = H := fun H ↦ by
    refine le_antisymm (iSup_le fun c ↦ (AddSubfunctor.gc_map_comap (biproduct.ι P c)).l_u_le H) ?_
    conv_lhs => rw [addSubfunctor_eq_sSup_atoms_of_isSemisimple hGss H]
    refine iSup₂_le fun A ⟨hAH, hAtom⟩ ↦ ?_
    have : Simple A.toFunctor := A.isAtom_iff_simple_toFunctor.mp hAtom
    have hιne : A.ι ≠ 0 := fun h0 ↦ hAtom.1 <| by
      rw [← A.range_ι, h0]; ext X x
      simp only [AddSubfunctor.mem_range, AddFunctorCat.hom_zero_app_apply,
        AddSubfunctor.bot_obj, AddSubgroup.mem_bot]
      exact ⟨fun ⟨_, hy⟩ ↦ hy.symm, fun hx ↦ ⟨0, hx.symm⟩⟩
    have hexc : ∃ c₀ : Fin k, A.ι ≫ biproduct.π P c₀ ≠ 0 := by
      by_contra h; push Not at h; apply hιne
      calc A.ι = A.ι ≫ 𝟙 G := (Category.comp_id _).symm
        _ = A.ι ≫ ∑ c : Fin k, biproduct.π P c ≫ biproduct.ι P c := by rw [biproduct.total]
        _ = ∑ c : Fin k, (A.ι ≫ biproduct.π P c) ≫ biproduct.ι P c := by
          simp [Preadditive.comp_sum, Category.assoc]
        _ = 0 := Finset.sum_eq_zero fun c _ ↦ by rw [h c, zero_comp]
    obtain ⟨c₀, hc₀⟩ := hexc
    have hexr : ∃ r : Fin (b c₀),
        A.ι ≫ biproduct.π P c₀ ≫ biproduct.π (fun _ : Fin (b c₀) ↦ T c₀) r ≠ 0 := by
      by_contra h; push Not at h; apply hc₀
      apply biproduct.hom_ext; intro r; simpa [Category.assoc] using h r
    obtain ⟨r, hr⟩ := hexr; have := hT c₀
    have : IsIso (A.ι ≫ biproduct.π P c₀ ≫ biproduct.π (fun _ : Fin (b c₀) ↦ T c₀) r) :=
      isIso_of_hom_simple hr
    let eAT : A.toFunctor ≅ T c₀ :=
      asIso (A.ι ≫ biproduct.π P c₀ ≫ biproduct.π (fun _ : Fin (b c₀) ↦ T c₀) r)
    have hother : ∀ c : Fin k, c ≠ c₀ → A.ι ≫ biproduct.π P c = 0 := fun c hne ↦ by
      apply biproduct.hom_ext; intro r'; rw [zero_comp]; by_contra hne0; have := hT c
      have : IsIso (A.ι ≫ biproduct.π P c ≫ biproduct.π (fun _ : Fin (b c) ↦ T c) r') :=
        isIso_of_hom_simple (by simpa [Category.assoc] using hne0)
      exact (hnoniso c₀ c hne.symm).false
        (eAT.symm ≪≫ asIso (A.ι ≫ biproduct.π P c ≫ biproduct.π (fun _ : Fin (b c) ↦ T c) r'))
    have hfac : A.ι = (A.ι ≫ biproduct.π P c₀) ≫ biproduct.ι P c₀ := by
      calc A.ι = A.ι ≫ 𝟙 G := (Category.comp_id _).symm
        _ = A.ι ≫ ∑ c : Fin k, biproduct.π P c ≫ biproduct.ι P c := by rw [biproduct.total]
        _ = ∑ c : Fin k, (A.ι ≫ biproduct.π P c) ≫ biproduct.ι P c := by
          simp [Preadditive.comp_sum, Category.assoc]
        _ = (A.ι ≫ biproduct.π P c₀) ≫ biproduct.ι P c₀ := by
          rw [Finset.sum_eq_single c₀]
          · intro c _ hne; rw [hother c hne, zero_comp]
          · intro h; exact absurd (Finset.mem_univ c₀) h
    have hAeq : A = AddSubfunctor.map (biproduct.ι P c₀)
        (AddSubfunctor.range (A.ι ≫ biproduct.π P c₀)) := by
      ext X x
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · have hx' : x ∈ (AddSubfunctor.range A.ι).obj X := by rwa [A.range_ι]
        obtain ⟨a, ha⟩ := AddSubfunctor.mem_range.mp hx'
        refine AddSubfunctor.mem_map.mpr ⟨(A.ι ≫ biproduct.π P c₀).hom.app X a,
          AddSubfunctor.mem_range.mpr ⟨a, rfl⟩, ?_⟩
        conv_lhs => rw [← AddFunctorCat.hom_comp_app_apply, ← hfac]; exact ha
      · obtain ⟨_, hy, hyeq⟩ := AddSubfunctor.mem_map.mp hx
        obtain ⟨a, rfl⟩ := AddSubfunctor.mem_range.mp hy
        rw [← A.range_ι]; refine AddSubfunctor.mem_range.mpr ⟨a, ?_⟩
        rw [← hyeq, ← AddFunctorCat.hom_comp_app_apply, ← hfac]
    have hle_comap : AddSubfunctor.range (A.ι ≫ biproduct.π P c₀) ≤ toF H c₀ :=
      (AddSubfunctor.gc_map_comap (biproduct.ι P c₀)).le_iff_le.mp (hAeq ▸ hAH)
    exact hAeq.le.trans
      (((AddSubfunctor.gc_map_comap (biproduct.ι P c₀)).monotone_l hle_comap).trans
        (le_iSup (fun c ↦ AddSubfunctor.map (biproduct.ι P c) (toF H c)) c₀))
  have hright : ∀ K : (∀ c : Fin k, AddSubfunctor (P c)), toF (invF K) = K := fun K ↦ by
    funext c₀
    refine le_antisymm ?_ ((AddSubfunctor.gc_map_comap (biproduct.ι P c₀)).le_u_l (K c₀) |>.trans
      ((AddSubfunctor.gc_map_comap (biproduct.ι P c₀)).monotone_u
        (le_iSup (fun c ↦ AddSubfunctor.map (biproduct.ι P c) (K c)) c₀)))
    have hmapπ : AddSubfunctor.map (biproduct.π P c₀) (invF K) ≤ K c₀ := by
      rw [(AddSubfunctor.gc_map_comap (biproduct.π P c₀)).l_iSup]
      refine iSup_le fun c ↦ ?_; rw [← AddSubfunctor.map_comp]
      rcases eq_or_ne c c₀ with rfl | hc
      · rw [biproduct.ι_π_self, AddSubfunctor.map_id]
      · rw [biproduct.ι_π_ne P hc]; intro X y hy
        obtain ⟨_, _, rfl⟩ := AddSubfunctor.mem_map.mp hy; simp [(K c₀ |>.obj X).zero_mem]
    intro X x hx
    have hres := hmapπ X (AddSubfunctor.mem_map.mpr ⟨_, AddSubfunctor.mem_comap.mp hx, rfl⟩)
    have hid : (biproduct.π P c₀).hom.app X ((biproduct.ι P c₀).hom.app X x) = x := by
      rw [← AddFunctorCat.hom_comp_app_apply, biproduct.ι_π_self]; rfl
    rwa [hid] at hres
  exact
    { toFun := toF, invFun := invF, left_inv := hleft, right_inv := hright,
      map_rel_iff' := ⟨fun h ↦ by simpa [hleft] using hinv_mono h, fun h ↦ hto_mono h⟩ }

private theorem exists_isotypic_biproduct_of_simple_family {m : ℕ}
    (S : Fin m → AddFunctorCat M_fam) (hS : ∀ j, Simple (S j)) :
    ∃ (k : ℕ) (T : Fin k → AddFunctorCat M_fam) (b : Fin k → ℕ),
      (∀ c, Simple (T c)) ∧ (∀ c₁ c₂, c₁ ≠ c₂ → IsEmpty (T c₁ ≅ T c₂)) ∧
      Nonempty ((⨁ S) ≅ (⨁ fun c : Fin k ↦ ⨁ fun (_ : Fin (b c)) ↦ T c)) := by
  classical
  let rel : Setoid (Fin m) :=
    { r := fun i j ↦ Nonempty (S i ≅ S j)
      iseqv := ⟨fun i ↦ ⟨Iso.refl (S i)⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁ ≪≫ e₂⟩⟩ }
  let Q := Quotient rel; let _ : Fintype Q := Quotient.fintype rel; let k := Fintype.card Q
  let eQ : Fin k ≃ Q := (Fintype.equivFin Q).symm
  let rep : Fin k → Fin m := fun c ↦ Quotient.out (eQ c)
  let T : Fin k → AddFunctorCat M_fam := fun c ↦ S (rep c)
  let fib (c : Fin k) := { j : Fin m // Quotient.mk rel j = eQ c }
  let b : Fin k → ℕ := fun c ↦ Fintype.card (fib c)
  let eFib (c : Fin k) : Fin (b c) ≃ fib c := (Fintype.equivFin (fib c)).symm
  have hT : ∀ c, Simple (T c) := fun c ↦ hS (rep c)
  have hnoniso : ∀ c₁ c₂, c₁ ≠ c₂ → IsEmpty (T c₁ ≅ T c₂) := fun c₁ c₂ hne ↦ ⟨fun e ↦ by
    have hq : Quotient.mk rel (rep c₁) = Quotient.mk rel (rep c₂) := Quotient.sound ⟨e⟩
    simp only [rep, Quotient.out_eq] at hq; exact hne (eQ.injective hq)⟩
  let isoFib : ∀ (c : Fin k) (r : Fin (b c)), S (eFib c r).1 ≅ T c := fun c r ↦
    Classical.choice (Quotient.exact ((eFib c r).2.trans (Quotient.out_eq (eQ c)).symm))
  let P : Fin k → AddFunctorCat M_fam := fun c ↦ ⨁ fun (_ : Fin (b c)) ↦ T c
  let idxOf : Fin m → Σ c : Fin k, Fin (b c) := fun j ↦
    let c := eQ.symm (Quotient.mk rel j); ⟨c, (eFib c).symm ⟨j, (eQ.apply_symm_apply _).symm⟩⟩
  have hidx_val : ∀ j : Fin m, (eFib (idxOf j).1 (idxOf j).2).1 = j := fun j ↦ by simp [idxOf]
  let u : (⨁ S) ⟶ (⨁ P) := biproduct.desc fun j ↦
    eqToHom (congrArg S (hidx_val j).symm) ≫ (isoFib (idxOf j).1 (idxOf j).2).hom ≫
      biproduct.ι (fun _ : Fin (b (idxOf j).1) ↦ T (idxOf j).1) (idxOf j).2 ≫
      biproduct.ι P (idxOf j).1
  let v : (⨁ P) ⟶ (⨁ S) := biproduct.desc fun c ↦ biproduct.desc fun r ↦
    (isoFib c r).inv ≫ biproduct.ι S (eFib c r).1
  have huv : u ≫ v = 𝟙 (⨁ S) := by
    apply biproduct.hom_ext'; intro j
    simp only [u, v, biproduct.ι_desc_assoc, Category.comp_id, Category.assoc]
    rw [biproduct.ι_desc, biproduct.ι_desc, Iso.hom_inv_id_assoc]
    have hι : ∀ {i₁ i₂ : Fin m} (h : i₁ = i₂),
        eqToHom (congrArg S h.symm) ≫ biproduct.ι S i₁ = biproduct.ι S i₂ := by rintro _ _ rfl; simp
    exact hι (hidx_val j)
  have hvu : v ≫ u = 𝟙 (⨁ P) := by
    apply biproduct.hom_ext'; intro c; apply biproduct.hom_ext'; intro r
    simp only [v, u, biproduct.ι_desc_assoc, Category.comp_id, Category.assoc]
    rw [biproduct.ι_desc]
    have hidx : idxOf (eFib c r).1 = ⟨c, r⟩ := by
      apply Sigma.ext
      · simp [idxOf, (eFib c r).2]
      · have hc : eQ.symm (Quotient.mk rel (eFib c r).1) = c := by
          rw [(eFib c r).2, eQ.symm_apply_apply]
        simp only [idxOf]; generalize_proofs hp; revert hp; rw [hc]; intro hp; simp
    have hterm : ∀ (p : Σ c : Fin k, Fin (b c)) (h : (eFib p.1 p.2).1 = (eFib c r).1),
        p = ⟨c, r⟩ →
        (isoFib c r).inv ≫ eqToHom (congrArg S h.symm) ≫ (isoFib p.1 p.2).hom ≫
          biproduct.ι (fun _ : Fin (b p.1) ↦ T p.1) p.2 ≫ biproduct.ι P p.1 =
          biproduct.ι (fun _ : Fin (b c) ↦ T c) r ≫ biproduct.ι P c := by
      rintro _ _ rfl; simp [Iso.inv_hom_id_assoc]
    exact hterm (idxOf (eFib c r).1) (hidx_val (eFib c r).1) hidx
  exact ⟨k, T, b, hT, hnoniso, ⟨{ hom := u, inv := v, hom_inv_id := huv, inv_hom_id := hvu }⟩⟩

/-- **Wedderburn lattice reduction for finite semisimple functors**: for any semisimple
`G : AddFunctorCat M_fam`, `AddSubfunctor G` is order-isomorphic to a finite product of vector
space subspace lattices `Submodule (End (S j)) (Fin (b j) → End (S j))`. -/
theorem exists_orderIso_pi_submodule_of_isSemisimpleFunctor [Finite κ]
    (G : AddFunctorCat M_fam) (hG : IsSemisimpleFunctor G) :
    ∃ (k : ℕ) (S : Fin k → AddFunctorCat M_fam) (_ : ∀ j, Simple (S j)) (b : Fin k → ℕ),
      Nonempty (AddSubfunctor G ≃o ∀ j : Fin k, Submodule (End (S j)) (Fin (b j) → End (S j))) := by
  obtain ⟨m, S₀, hS₀, ⟨e₀⟩⟩ := (isSemisimpleFunctor_iff_exists_biproduct_simple G).mp hG
  obtain ⟨k, T, b, hT, hnoniso, ⟨e₁⟩⟩ := exists_isotypic_biproduct_of_simple_family S₀ hS₀
  let eBlock := isotypicBlocksSubfunctorOrderIso T hT hnoniso b
  let eIso : ∀ j : Fin k, AddSubfunctor (⨁ fun (_ : Fin (b j)) ↦ T j) ≃o
      Submodule (End (T j)) (Fin (b j) → End (T j)) :=
    fun j ↦ have := hT j; isotypicSubfunctorOrderIso (T j) (b j)
  let ePi : (∀ j : Fin k, AddSubfunctor (⨁ fun (_ : Fin (b j)) ↦ T j)) ≃o
      (∀ j : Fin k, Submodule (End (T j)) (Fin (b j) → End (T j))) :=
    { toFun := fun f j ↦ eIso j (f j), invFun := fun g j ↦ (eIso j).symm (g j),
      left_inv := fun f ↦ funext fun j ↦ (eIso j).symm_apply_apply (f j),
      right_inv := fun g ↦ funext fun j ↦ (eIso j).apply_symm_apply (g j),
      map_rel_iff' := ⟨fun h j ↦ (eIso j).le_iff_le.mp (h j),
        fun h j ↦ (eIso j).le_iff_le.mpr (h j)⟩ }
  exact ⟨k, T, hT, b, ⟨(mapOrderIsoExposed (e₀ ≪≫ e₁)).trans (eBlock.trans ePi)⟩⟩

/-- **Proposition 4.5 (semisimple core)**: for any finite semisimple functor `G`, the coefficient
of `χ_⊥` in `coatomProd K (AddSubfunctor G)` is non-zero in characteristic `0`. -/
theorem chiCoeff_bot_coatomProd_ne_zero_of_isSemisimpleFunctor [Finite κ]
    (K : Type v) [Field K] [CharZero K] (G : AddFunctorCat M_fam) [Fintype (AddSubfunctor G)]
    (hG : IsSemisimpleFunctor G) :
    chiCoeff (coatomProd K (AddSubfunctor G)) ⊥ ≠ 0 := by
  classical
  obtain ⟨k, S, hS, b, ⟨e⟩⟩ := exists_orderIso_pi_submodule_of_isSemisimpleFunctor G hG
  have hFinEnd : ∀ j : Fin k, Finite (End (S j)) := fun j ↦
    Finite.of_injective End.asHom fun _ _ h ↦ End.ext h
  let _ : ∀ j : Fin k, Fintype (End (S j)) := fun j ↦ @Fintype.ofFinite _ (hFinEnd j)
  let _ : ∀ j : Fin k, Fintype (Submodule (End (S j)) (Fin (b j) → End (S j))) := fun _ ↦
    inferInstance
  have h1 : chiCoeff (coatomProd K (AddSubfunctor G)) ⊥ =
      chiCoeff (coatomProd K (∀ j : Fin k, Submodule (End (S j)) (Fin (b j) → End (S j)))) ⊥ := by
    rw [← e.map_bot, chiCoeff_coatomProd_orderIso]
  rw [h1, chiCoeff_coatomProd_pi]
  refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
  have := hS j; let _ : Field (End (S j)) := (isField_end_of_simple (S j)).toField
  simpa [hyperplaneProd_eq_coatomProd] using
    chiCoeff_bot_hyperplaneProd_ne_zero K (End (S j)) (b j)

/-- **Proposition 4.5 (quotient transfer in `B_H`)**: if `K_sub ≤ H` has semisimple quotient
`H / K_sub`, then `chiCoeff (coatomProd K (AddSubfunctor H.toFunctor)) (comap H.ι K_sub) ≠ 0`. -/
theorem chiCoeff_coatomProd_ne_zero_of_isSemisimple_quotient [Finite κ]
    (K : Type v) [Field K] [CharZero K] {F : AddFunctorCat M_fam}
    (H K_sub : AddSubfunctor F) [Fintype (AddSubfunctor H.toFunctor)]
    (hSS : IsSemisimpleFunctor (AddSubfunctor.comap H.ι K_sub).quotient) :
    chiCoeff (coatomProd K (AddSubfunctor H.toFunctor)) (AddSubfunctor.comap H.ι K_sub) ≠ 0 := by
  classical
  let K' : AddSubfunctor H.toFunctor := AddSubfunctor.comap H.ι K_sub
  let _ : Fintype (AddSubfunctor K'.quotient) := AddSubfunctor.fintypeAddSubfunctor K'.quotient
  rw [chiCoeff_coatomProd_eq_ici]
  have hbot : quotientOrderIsoExposed K' ⊥ = ⟨K', Set.mem_Ici.mpr le_rfl⟩ := Subtype.ext K'.ker_π
  rw [← hbot, chiCoeff_coatomProd_orderIso]
  exact chiCoeff_bot_coatomProd_ne_zero_of_isSemisimpleFunctor K K'.quotient hSS

/-- **Proposition 4.5 (alternating-sum form in `B_F`)**: for any `K_sub ≤ H` with semisimple
quotient `H / K_sub` and any finset `s` consisting of the maximal proper subfunctors (`· ⋖ H`)
of `H`, the alternating coefficient
`∑_{t ⊆ s} (-1)^{|t|} · δ_{H ⊓ inf t, K_sub}` is non-zero in characteristic `0`. -/
theorem altSum_ne_zero_of_isSemisimple_quotient [Finite κ]
    (K : Type v) [Field K] [CharZero K] {F : AddFunctorCat M_fam}
    (H K_sub : AddSubfunctor F) (hle : K_sub ≤ H)
    (hSS : IsSemisimpleFunctor (AddSubfunctor.comap H.ι K_sub).quotient)
    (s : Finset (AddSubfunctor F)) (hs : ∀ M, M ∈ s ↔ M ⋖ H)
    [DecidableEq (AddSubfunctor F)] :
    (∑ t ∈ s.powerset, (-1 : K) ^ t.card * if H ⊓ t.inf id = K_sub then 1 else 0) ≠ 0 := by
  classical
  let _ : Fintype (AddSubfunctor H.toFunctor) := AddSubfunctor.fintypeAddSubfunctor H.toFunctor
  let e : AddSubfunctor H.toFunctor ≃o Set.Iic H := subfunctorOrderIsoExposed H
  let K' : AddSubfunctor H.toFunctor := AddSubfunctor.comap H.ι K_sub
  have hK' : (e K').1 = K_sub :=
    congrArg Subtype.val (e.apply_symm_apply ⟨K_sub, Set.mem_Iic.mpr hle⟩)
  let cSet : Finset (AddSubfunctor H.toFunctor) := Finset.univ.filter IsCoatom
  have hmap_coatom : ∀ M : AddSubfunctor H.toFunctor, IsCoatom M ↔ (e M).1 ⋖ H := fun M ↦ by
    rw [← e.isCoatom_iff M]
    refine ⟨fun hM ↦ ⟨lt_of_le_of_ne (e M).2 (fun heq ↦ hM.1 (Subtype.ext heq)),
        fun B hMB hBH ↦ hBH.ne (congrArg Subtype.val (hM.2 ⟨B, Set.mem_Iic.mpr hBH.le⟩ hMB))⟩,
      fun hcov ↦ ⟨fun htop ↦ hcov.lt.ne (congrArg Subtype.val htop), fun B hB ↦ by
        refine Subtype.ext (le_antisymm B.2 ?_)
        by_contra hlt; exact hcov.2 hB (lt_of_le_of_ne B.2 fun heq ↦ hlt heq.ge)⟩⟩
  have hbij_elem : s = cSet.image (fun M ↦ (e M).1) := by
    ext M; rw [hs, Finset.mem_image]
    refine ⟨fun hcov ↦ ?_, fun ⟨M', hM', hEq⟩ ↦
      hEq ▸ (hmap_coatom M').mp (Finset.mem_filter.mp hM').2⟩
    let M' := e.symm ⟨M, Set.mem_Iic.mpr hcov.le⟩
    have hM' : (e M').1 = M :=
      congrArg Subtype.val (e.apply_symm_apply ⟨M, Set.mem_Iic.mpr hcov.le⟩)
    exact ⟨M', Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmap_coatom M').mpr (hM'.symm ▸ hcov)⟩,
      hM'⟩
  have hinj : Function.Injective (fun M : AddSubfunctor H.toFunctor ↦ (e M).1) :=
    fun _ _ h ↦ e.injective (Subtype.ext h)
  have hinf : ∀ t : Finset (AddSubfunctor H.toFunctor),
      H ⊓ (t.image (fun M ↦ (e M).1)).inf id = (e (t.inf id)).1 := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simp [e, subfunctorOrderIsoExposed]
    | insert a t ha ih =>
      rw [Finset.image_insert, Finset.inf_insert, Finset.inf_insert, id_eq, id_eq,
        inf_left_comm, ih]
      exact (congrArg (Subtype.val : Set.Iic H → AddSubfunctor F)
        (map_inf e a (t.inf id))).symm
  have hsum_eq :
      (∑ t ∈ s.powerset, (-1 : K) ^ t.card * if H ⊓ t.inf id = K_sub then 1 else 0) =
        chiCoeff (coatomProd K (AddSubfunctor H.toFunctor)) K' := by
    rw [coatomProd_eq, prod_one_sub_chi, chiCoeff_sum]
    rw [show (∑ t ∈ cSet.powerset, chiCoeff ((-1 : K) ^ t.card • chi K (t.inf id)) K') =
        ∑ t ∈ cSet.powerset, (-1 : K) ^ t.card * if t.inf id = K' then 1 else 0 from
      Finset.sum_congr rfl fun _ _ ↦ by rw [chiCoeff_smul, chiCoeff_chi]]
    refine (Finset.sum_bij (fun t _ ↦ t.image (fun M ↦ (e M).1)) ?_
      (fun _ _ _ _ heq ↦ Finset.image_injective hinj heq) ?_ ?_).symm
    · intro t ht; rw [Finset.mem_powerset] at ht ⊢; rw [hbij_elem]
      exact Finset.image_subset_image ht
    · intro u hu; rw [Finset.mem_powerset, hbij_elem] at hu
      refine ⟨cSet.filter (fun M ↦ (e M).1 ∈ u),
        Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
      ext M; simp only [Finset.mem_image, Finset.mem_filter]
      refine ⟨fun ⟨_, ⟨_, hMu⟩, hEq⟩ ↦ hEq ▸ hMu, fun hMu ↦ ?_⟩
      obtain ⟨M', hM'c, hEq⟩ := Finset.mem_image.mp (hu hMu)
      exact ⟨M', ⟨hM'c, hEq.symm ▸ hMu⟩, hEq⟩
    · intro t _; rw [Finset.card_image_of_injective t hinj, hinf t, ← hK']; congr 2
      exact propext ⟨fun h ↦ congrArg (fun M ↦ (e M).1) h, fun h ↦ hinj h⟩
  rw [hsum_eq]; exact chiCoeff_coatomProd_ne_zero_of_isSemisimple_quotient K H K_sub hSS

/-- **Proposition 4.5 (`B_F` product form)**: for `K_sub ≤ H` with semisimple quotient `H / K_sub`,
`chiCoeff (χ_H · ∏_{M ⋖ H} (1 - χ_M)) K_sub ≠ 0` in `IntersectionAlgebra K (AddSubfunctor F)`. -/
theorem chiCoeff_chi_mul_coatomProd_ne_zero_of_isSemisimple_quotient [Finite κ]
    (K : Type v) [Field K] [CharZero K] {F : AddFunctorCat M_fam}
    (H K_sub : AddSubfunctor F) [Fintype (AddSubfunctor F)]
    [DecidablePred fun M : AddSubfunctor F ↦ M ⋖ H] (hle : K_sub ≤ H)
    (hSS : IsSemisimpleFunctor (AddSubfunctor.comap H.ι K_sub).quotient) :
    chiCoeff (chi K H * ∏ M ∈ Finset.univ.filter (fun M : AddSubfunctor F ↦ M ⋖ H),
      (1 - chi K M)) K_sub ≠ 0 := by
  classical
  rw [chi_mul_prod_one_sub_chi, chiCoeff_sum]
  have heq : (∑ t ∈ (Finset.univ.filter (fun M : AddSubfunctor F ↦ M ⋖ H)).powerset,
      chiCoeff ((-1 : K) ^ t.card • chi K (H ⊓ t.inf id)) K_sub) =
      ∑ t ∈ (Finset.univ.filter (fun M : AddSubfunctor F ↦ M ⋖ H)).powerset,
        (-1 : K) ^ t.card * if H ⊓ t.inf id = K_sub then 1 else 0 :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [chiCoeff_smul, chiCoeff_chi]
  rw [heq]; exact altSum_ne_zero_of_isSemisimple_quotient K H K_sub hle hSS _
    (fun M ↦ ⟨fun h ↦ (Finset.mem_filter.mp h).2,
      fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ M, h⟩⟩)

/-- When `K_sub < H` has semisimple quotient `H / K_sub`, the `χ_H` prefactor is unnecessary:
`chiCoeff (∏_{M ⋖ H} (1 - χ_M)) K_sub ≠ 0` in `IntersectionAlgebra K (AddSubfunctor F)`. -/
theorem chiCoeff_coatomProd_lt_ne_zero_of_isSemisimple_quotient [Finite κ]
    (K : Type v) [Field K] [CharZero K] {F : AddFunctorCat M_fam}
    (H K_sub : AddSubfunctor F) [Fintype (AddSubfunctor F)]
    [DecidablePred fun M : AddSubfunctor F ↦ M ⋖ H] (hlt : K_sub < H)
    (hSS : IsSemisimpleFunctor (AddSubfunctor.comap H.ι K_sub).quotient) :
    chiCoeff (∏ M ∈ Finset.univ.filter (fun M : AddSubfunctor F ↦ M ⋖ H),
      (1 - chi K M)) K_sub ≠ 0 := by
  classical
  have heq :
      chiCoeff (∏ M ∈ Finset.univ.filter (fun M : AddSubfunctor F ↦ M ⋖ H), (1 - chi K M)) K_sub =
      chiCoeff (chi K H * ∏ M ∈ Finset.univ.filter (fun M : AddSubfunctor F ↦ M ⋖ H),
        (1 - chi K M)) K_sub := by
    rw [chi_mul_prod_one_sub_chi, prod_one_sub_chi, chiCoeff_sum, chiCoeff_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [chiCoeff_smul, chiCoeff_smul, chiCoeff_chi, chiCoeff_chi]
    rcases t.eq_empty_or_nonempty with rfl | ⟨M, hMt⟩
    · simp [show (⊤ : AddSubfunctor F) ≠ K_sub from fun h ↦ hlt.not_ge (h ▸ le_top), hlt.ne']
    · have hMH : M ≤ H := (Finset.mem_filter.mp (Finset.mem_powerset.mp ht hMt)).2.le
      rw [inf_eq_right.mpr ((Finset.inf_le hMt).trans hMH)]
  rw [heq]; exact chiCoeff_chi_mul_coatomProd_ne_zero_of_isSemisimple_quotient K H K_sub hlt.le hSS
end SemisimpleReduction
end Papers.arxiv_2603_26368
