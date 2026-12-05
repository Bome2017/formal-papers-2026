module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari Pomeranz, "Caged Retractions of
   Polymatroids", arXiv:2608.17130, https://arxiv.org/abs/2608.17130. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Hyperstructure.Tract
public import Papers.arxiv_2608_17130.RetractionDefs

/-!
# Tracts and Exponential Generating Functions for Embedded Minors

This module formalizes Sections 5.1 and 5.2 (through embedded minor operations on formal
generating functions) of Ari Pomeranz, *Caged Retractions of Polymatroids* (`arXiv:2608.17130`):

1. **Monoids, tracts, and canonical examples** (Section 5.1): bridge theorems connecting the
   paper's tract conventions to `Hyperstructure.Tract`, `Hyperstructure.FieldTract`,
   `Hyperstructure.KrasnerTract`, `Hyperstructure.TropicalTract`, `Hyperstructure.TractHom`, and
   `Hyperstructure.TractEquiv`.
2. **Finite exponential generating functions and projective equivalence** (Section 5.2):
   `ExpGenFun`, `IsMConvexGenFun`, and `ProjEquiv`.
3. **Embedded minor operations on generating functions** (`gfTranslate`, `gfDelete`,
   `gfContract`) and their support, composition, commutation, and projective-equivalence laws.

## Main declarations

- `tract_isUnit_iff_ne_zero`, `tract_existsUnique_add_mem_nullIdeal`,
  `fieldTract_evalHom_eq_sum`, `fieldTract_mem_nullIdeal_iff`, `krasner_one_eq_neg_one`,
  `krasner_mem_nullIdeal_iff_card_ge_two`, `tropical_one_eq_neg_one`,
  `tropical_mem_nullIdeal_iff_max_ge_two`, `tractEquiv_of_inverse_hom`.
- `ExpGenFun`, `ExpGenFun.coeff`, `ExpGenFun.supp`, `ExpGenFun.ofSupportMap`,
  `ExpGenFun.mapCoeff`, `IsMConvexGenFun`, `ProjEquiv`, `projEquiv_equivalence`.
- `gfTranslate`, `gfDelete`, `gfContract`, `supp_gfTranslate`, `supp_gfDelete`,
  `supp_gfContract`, `gfDelete_gfTranslate`, `gfContract_gfTranslate`.

## Source correspondence

In `Caged_Retraction.tex` (`arXiv:2608.17130`):
- Section 5.1:
  `tract_isUnit_iff_ne_zero`, `tract_existsUnique_add_mem_nullIdeal`, `fieldTract_evalHom_eq_sum`,
  `fieldTract_mem_nullIdeal_iff`, `fieldTract_one_notMem_nullIdeal`,
  `fieldTract_toFormalSum_notMem_nullIdeal`, `krasner_one_eq_neg_one`,
  `krasner_mem_nullIdeal_iff_card_ge_two`, `krasner_add_mem_nullIdeal`,
  `tropical_one_eq_neg_one`, `tropical_mem_nullIdeal_iff_max_ge_two`, `tractEquiv_of_inverse_hom`.
- Section 5.2, $\mathcal{E}_F(w)$ & $\mathcal{E}^{\mathrm{mc}}_F(w)$: `ExpGenFun`,
  `ExpGenFun.coeff`, `ExpGenFun.supp`, `ExpGenFun.ofSupportMap`, `ExpGenFun.mapCoeff`,
  `IsMConvexGenFun`.
- `\label{def:projective_equivalence}`: `ProjEquiv`, `projEquiv_equivalence`,
  `projEquiv_iff_exists_ne_zero`.
- `\label{def:embedded_minor_gen_poly}`: `gfTranslate`, `gfDelete`, `gfContract`,
  `supp_gfTranslate`, `supp_gfDelete`, `supp_gfContract`, `isMConvexGenFun_gfTranslate`,
  `isMConvexGenFun_gfDelete`, `isMConvexGenFun_gfContract`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_17130

public section

open Set Function
open scoped BigOperators

/-! ### 1. Monoids, Tracts, and Canonical Examples -/

section Tracts

/-- In any tract, the unit group $F^\times$ consists precisely of $F \setminus \{0\}$. -/
theorem tract_isUnit_iff_ne_zero {F : Type*} [Hyperstructure.Tract F] {a : F} :
    IsUnit a ↔ a ≠ 0 :=
  isUnit_iff_ne_zero

/-- Every element $a$ of a tract admits a unique additive inverse $b$ with $a + b \in N_F$. -/
theorem tract_existsUnique_add_mem_nullIdeal {F : Type*} [Hyperstructure.Tract F] (a : F) :
    ∃! b : F, Hyperstructure.toFormalSum a + Hyperstructure.toFormalSum b ∈
      Hyperstructure.Tract.nullIdeal :=
  Hyperstructure.existsUnique_add_mem_nullIdeal a

/-- Evaluation of $\mathbb{N}[(\mathrm{FieldTract}\,K)^\times] \to K$ as a sum over support. -/
theorem fieldTract_evalHom_eq_sum {K : Type*} [Field K]
    (x : MonoidAlgebra ℕ (Hyperstructure.FieldTract K)ˣ) :
    Hyperstructure.FieldTract.evalHom K x =
      ∑ u ∈ x.coeff.support, (x.coeff u : K) * (u : Hyperstructure.FieldTract K).val := by
  classical
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, hx, hy]
    have hxy_sub : (x + y).coeff.support ⊆ x.coeff.support ∪ y.coeff.support := fun u hu ↦ by
      rw [MonoidAlgebra.coeff_add, Finsupp.mem_support_iff, Finsupp.add_apply] at hu
      by_cases hxu : x.coeff u = 0
      · exact Finset.subset_union_right (Finsupp.mem_support_iff.mpr (by omega))
      · exact Finset.subset_union_left (Finsupp.mem_support_iff.mpr hxu)
    have hzero : ∀ (z : MonoidAlgebra ℕ (Hyperstructure.FieldTract K)ˣ) {u},
        u ∉ z.coeff.support → (z.coeff u : K) * (u : Hyperstructure.FieldTract K).val = 0 :=
      fun z {u} hu ↦ by rw [Finsupp.notMem_support_iff.mp hu, Nat.cast_zero, zero_mul]
    rw [Finset.sum_subset Finset.subset_union_left (fun _ _ hu ↦ hzero x hu),
      Finset.sum_subset Finset.subset_union_right (fun _ _ hu ↦ hzero y hu),
      Finset.sum_subset hxy_sub (fun _ _ hu ↦ hzero (x + y) hu), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, Nat.cast_add, add_mul]
  | single u n =>
    by_cases hn : n = 0
    · subst hn; simp
    · have hsupp : (MonoidAlgebra.single u n).coeff.support = {u} := by
        ext v; by_cases hv : v = u
        · subst hv; simp [hn]
        · simp [MonoidAlgebra.coeff_single, hv]
      rw [Hyperstructure.FieldTract.evalHom_single, hsupp, Finset.sum_singleton,
        MonoidAlgebra.coeff_single, Finsupp.single_eq_same]

/-- Null-ideal membership in `FieldTract K` means the evaluated sum in $K$ vanishes. -/
theorem fieldTract_mem_nullIdeal_iff {K : Type*} [Field K]
    (x : MonoidAlgebra ℕ (Hyperstructure.FieldTract K)ˣ) :
    x ∈ Hyperstructure.Tract.nullIdeal ↔
      ∑ u ∈ x.coeff.support, (x.coeff u : K) * (u : Hyperstructure.FieldTract K).val = 0 := by
  rw [Hyperstructure.FieldTract.mem_nullIdeal_iff, fieldTract_evalHom_eq_sum]

/-- The identity $1 \in \mathbb{N}[(\mathrm{FieldTract}\,K)^\times]$ is not in the null ideal. -/
theorem fieldTract_one_notMem_nullIdeal (K : Type*) [Field K] :
    (1 : MonoidAlgebra ℕ (Hyperstructure.FieldTract K)ˣ) ∉ Hyperstructure.Tract.nullIdeal :=
  Hyperstructure.one_notMem_nullIdeal

/-- No nonzero element of `FieldTract K` maps into the null ideal. -/
theorem fieldTract_toFormalSum_notMem_nullIdeal {K : Type*} [Field K]
    {a : Hyperstructure.FieldTract K} (ha : a ≠ 0) :
    Hyperstructure.toFormalSum a ∉ Hyperstructure.Tract.nullIdeal :=
  Hyperstructure.toFormalSum_notMem_nullIdeal_of_ne_zero ha

/-- In the Krasner hyperfield $\mathbb{K}$, $1 = -1$. -/
theorem krasner_one_eq_neg_one :
    (1 : Hyperstructure.KrasnerTract) = -(1 : Hyperstructure.KrasnerTract) :=
  rfl

/-- Null-ideal characterization for $\mathbb{K}$: $x = 0$ or total multiplicity $\ge 2$. -/
theorem krasner_mem_nullIdeal_iff_card_ge_two
    (x : MonoidAlgebra ℕ Hyperstructure.KrasnerTractˣ) :
    x ∈ Hyperstructure.Tract.nullIdeal ↔ x = 0 ∨ 2 ≤ x.coeff.sum fun _ n ↦ n :=
  Hyperstructure.KrasnerTract.mem_nullIdeal_iff

/-- Every formal sum $1 + \cdots + 1$ with $m \ge 2$ summands belongs to $N_{\mathbb{K}}$. -/
theorem krasner_add_mem_nullIdeal {m : ℕ} (hm : 2 ≤ m) :
    MonoidAlgebra.single (1 : Hyperstructure.KrasnerTractˣ) m ∈
      Hyperstructure.Tract.nullIdeal := by
  classical
  rw [krasner_mem_nullIdeal_iff_card_ge_two]
  right
  have hm0 : m ≠ 0 := by omega
  have hsupp :
      (MonoidAlgebra.single (1 : Hyperstructure.KrasnerTractˣ) m).coeff.support = {1} := by
    ext u; by_cases hu : u = 1
    · subst hu; simp [hm0]
    · simp [MonoidAlgebra.coeff_single, hu]
  rw [Finsupp.sum, hsupp, Finset.sum_singleton, MonoidAlgebra.coeff_single,
    Finsupp.single_eq_same]
  exact hm

/-- In the tropical hyperfield $\mathbb{T}$, $1 = -1$. -/
theorem tropical_one_eq_neg_one :
    (1 : Hyperstructure.TropicalTract) = -(1 : Hyperstructure.TropicalTract) :=
  rfl

/-- Null-ideal characterization for $\mathbb{T}$: $x = 0$ or the maximum tropical value occurs at
least twice. -/
theorem tropical_mem_nullIdeal_iff_max_ge_two
    (x : MonoidAlgebra ℕ Hyperstructure.TropicalTractˣ) :
    x ∈ Hyperstructure.Tract.nullIdeal ↔
      x = 0 ∨
        ∃ u ∈ x.coeff.support,
          (∀ v ∈ x.coeff.support,
            Hyperstructure.TropicalTract.unitVal v ≤ Hyperstructure.TropicalTract.unitVal u) ∧
          2 ≤ x.coeff u :=
  Hyperstructure.TropicalTract.mem_nullIdeal_iff_max_ge_two x

/-- A bijective tract morphism whose inverse is also a tract morphism induces a `TractEquiv`. -/
noncomputable def tractEquiv_of_inverse_hom {F₁ F₂ : Type*}
    [Hyperstructure.Tract F₁] [Hyperstructure.Tract F₂]
    (φ : Hyperstructure.TractHom F₁ F₂) (ψ : Hyperstructure.TractHom F₂ F₁)
    (hleft : ∀ a, ψ (φ a) = a) (hright : ∀ b, φ (ψ b) = b) :
    Hyperstructure.TractEquiv F₁ F₂ where
  toMulEquiv :=
    { toFun := φ, invFun := ψ, left_inv := hleft, right_inv := hright, map_mul' := φ.map_mul }
  mem_nullIdeal_iff' {x} := by
    have hmul : (MulEquiv.toMonoidWithZeroHom
        { toFun := ⇑φ, invFun := ⇑ψ, left_inv := hleft, right_inv := hright,
          map_mul' := φ.map_mul }) = φ.toMonoidWithZeroHom := by ext; rfl
    rw [hmul]
    refine ⟨fun hx ↦ ?_, fun hx ↦ φ.map_nullIdeal' hx⟩
    have hcomp : ψ.toMonoidWithZeroHom.comp φ.toMonoidWithZeroHom = MonoidWithZeroHom.id F₁ := by
      ext a; exact hleft a
    have hback := ψ.map_nullIdeal' hx
    rw [← Hyperstructure.mapFormalSum_comp_apply, hcomp, Hyperstructure.mapFormalSum_id,
      RingHom.id_apply] at hback
    exact hback

@[simp] theorem tractEquiv_of_inverse_hom_apply {F₁ F₂ : Type*}
    [Hyperstructure.Tract F₁] [Hyperstructure.Tract F₂]
    (φ : Hyperstructure.TractHom F₁ F₂) (ψ : Hyperstructure.TractHom F₂ F₁)
    (hleft : ∀ a, ψ (φ a) = a) (hright : ∀ b, φ (ψ b) = b) (a : F₁) :
    tractEquiv_of_inverse_hom φ ψ hleft hright a = φ a := by
  rfl

end Tracts

/-! ### 2. Finite Exponential Generating Functions and Projective Equivalence -/

section ExpGenFunSection

/-- Finite formal exponential generating function
$f(w) = \sum_{\alpha \in \mathbb{Z}_{\geq 0}^n} c_\alpha \frac{w^\alpha}{\alpha!}$ with
coefficients $c_\alpha \in F$, encoded by its finitely supported coefficient map. -/
structure ExpGenFun (n : ℕ) (F : Type*) [Zero F] where
  /-- Underlying finitely supported coefficient map $\alpha \mapsto c_\alpha$. -/
  toFinsupp : (Fin n → ℕ) →₀ F

namespace ExpGenFun

section Basic

variable {n : ℕ} {F : Type*} [Zero F]

/-- Coefficient $c_\alpha$ of $\frac{w^\alpha}{\alpha!}$ in `f`. -/
def coeff (f : ExpGenFun n F) (α : Fin n → ℕ) : F := f.toFinsupp α

lemma coeff_def (f : ExpGenFun n F) (α : Fin n → ℕ) : f.coeff α = f.toFinsupp α := by rfl

@[simp] theorem coeff_mk (s : (Fin n → ℕ) →₀ F) (α : Fin n → ℕ) :
    (ExpGenFun.mk s).coeff α = s α := by rfl

@[ext]
theorem ext {f g : ExpGenFun n F} (h : ∀ α, f.coeff α = g.coeff α) : f = g := by
  cases f; cases g; congr; exact Finsupp.ext h

theorem toFinsupp_inj {f g : ExpGenFun n F} : f.toFinsupp = g.toFinsupp ↔ f = g :=
  ⟨fun h ↦ by cases f; cases g; cases h; rfl, congrArg toFinsupp⟩

/-- Support $\mathrm{supp}(f) = \{\alpha \in \mathbb{Z}_{\geq 0}^n \mid c_\alpha \neq 0\}$. -/
def supp (f : ExpGenFun n F) : Set (Fin n → ℕ) := (f.toFinsupp.support : Set (Fin n → ℕ))

lemma supp_def (f : ExpGenFun n F) :
    f.supp = (f.toFinsupp.support : Set (Fin n → ℕ)) := by rfl

@[simp, grind =]
theorem mem_supp_iff {f : ExpGenFun n F} {α : Fin n → ℕ} : α ∈ f.supp ↔ f.coeff α ≠ 0 :=
  Finsupp.mem_support_iff

/-- Every finite exponential generating function has finite support. -/
theorem supp_finite (f : ExpGenFun n F) : f.supp.Finite :=
  f.toFinsupp.support.finite_toSet

theorem coeff_eq_zero_of_notMem_supp {f : ExpGenFun n F} {α : Fin n → ℕ} (h : α ∉ f.supp) :
    f.coeff α = 0 :=
  not_not.mp fun hne ↦ h (mem_supp_iff.mpr hne)

theorem coeff_ne_zero_of_mem_supp {f : ExpGenFun n F} {α : Fin n → ℕ} (h : α ∈ f.supp) :
    f.coeff α ≠ 0 :=
  mem_supp_iff.mp h

lemma le_maxVec_of_mem_supp {f : ExpGenFun n F} {α : Fin n → ℕ} (hα : α ∈ f.supp) :
    α ≤ maxVec f.supp := fun i ↦ by
  rw [maxVec_def]; exact le_csSup (f.supp_finite.image _).bddAbove ⟨α, hα, rfl⟩

lemma minVec_le_of_mem_supp {f : ExpGenFun n F} {α : Fin n → ℕ} (hα : α ∈ f.supp) :
    minVec f.supp ≤ α := fun i ↦ by
  rw [minVec_def]; exact Nat.sInf_le ⟨α, hα, rfl⟩

/-- Zero generating function in $\mathcal{E}_F(w)$. -/
instance instZero : Zero (ExpGenFun n F) := ⟨⟨0⟩⟩

@[simp] theorem toFinsupp_zero : (0 : ExpGenFun n F).toFinsupp = 0 := by rfl
@[simp] theorem coeff_zero (α : Fin n → ℕ) : (0 : ExpGenFun n F).coeff α = 0 := by rfl
@[simp] theorem supp_zero : (0 : ExpGenFun n F).supp = ∅ := by ext α; simp

theorem supp_eq_empty_iff {f : ExpGenFun n F} : f.supp = ∅ ↔ f = 0 :=
  ⟨fun h ↦ ext fun α ↦ coeff_eq_zero_of_notMem_supp (by simp [h]), fun h ↦ h ▸ supp_zero⟩

theorem supp_nonempty_iff {f : ExpGenFun n F} : f.supp.Nonempty ↔ f ≠ 0 := by
  rw [Set.nonempty_iff_ne_empty, not_iff_not, supp_eq_empty_iff]

/-- Construct an `ExpGenFun` supported inside a finite set `S` from a coefficient function `c`. -/
noncomputable def ofSupportMap (S : Set (Fin n → ℕ)) (hS : S.Finite)
    (c : (Fin n → ℕ) → F) : ExpGenFun n F where
  toFinsupp := by
    classical
    exact Finsupp.onFinset hS.toFinset (fun α ↦ if α ∈ S then c α else 0) fun α hα ↦
      hS.mem_toFinset.mpr (by by_contra hnot; simp [hnot] at hα)

theorem coeff_ofSupportMap (S : Set (Fin n → ℕ)) (hS : S.Finite) (c : (Fin n → ℕ) → F)
    (α : Fin n → ℕ) [Decidable (α ∈ S)] :
    (ofSupportMap S hS c).coeff α = if α ∈ S then c α else 0 := by
  classical unfold ofSupportMap; rw [coeff_mk, Finsupp.onFinset_apply]; congr 1

theorem coeff_ofSupportMap_of_mem {S : Set (Fin n → ℕ)} (hS : S.Finite) (c : (Fin n → ℕ) → F)
    {α : Fin n → ℕ} (hα : α ∈ S) : (ofSupportMap S hS c).coeff α = c α := by
  classical simp [coeff_ofSupportMap, hα]

theorem coeff_ofSupportMap_of_notMem {S : Set (Fin n → ℕ)} (hS : S.Finite) (c : (Fin n → ℕ) → F)
    {α : Fin n → ℕ} (hα : α ∉ S) : (ofSupportMap S hS c).coeff α = 0 := by
  classical simp [coeff_ofSupportMap, hα]

theorem supp_ofSupportMap_subset (S : Set (Fin n → ℕ)) (hS : S.Finite)
    (c : (Fin n → ℕ) → F) : (ofSupportMap S hS c).supp ⊆ S := fun _ hα ↦ by
  by_contra hnot; exact mem_supp_iff.mp hα (coeff_ofSupportMap_of_notMem hS c hnot)

theorem supp_ofSupportMap_eq {S : Set (Fin n → ℕ)} (hS : S.Finite) (c : (Fin n → ℕ) → F)
    (hc : ∀ α ∈ S, c α ≠ 0) : (ofSupportMap S hS c).supp = S :=
  Subset.antisymm (supp_ofSupportMap_subset S hS c) fun α hα ↦ by
    rw [mem_supp_iff, coeff_ofSupportMap_of_mem hS c hα]; exact hc α hα

end Basic

section Add

variable {n : ℕ} {F : Type*} [AddCommMonoid F]

/-- Pointwise addition of finite exponential generating functions. -/
noncomputable instance instAddCommMonoid : AddCommMonoid (ExpGenFun n F) where
  add f g := ⟨f.toFinsupp + g.toFinsupp⟩
  add_assoc f g h := by
    change ExpGenFun.mk ((f.toFinsupp + g.toFinsupp) + h.toFinsupp) =
      ExpGenFun.mk (f.toFinsupp + (g.toFinsupp + h.toFinsupp))
    rw [add_assoc]
  zero := 0
  zero_add f := by cases f; change ExpGenFun.mk (0 + _) = _; rw [zero_add]
  add_zero f := by cases f; change ExpGenFun.mk (_ + 0) = _; rw [add_zero]
  nsmul k f := ⟨k • f.toFinsupp⟩
  nsmul_zero f := by change ExpGenFun.mk (0 • f.toFinsupp) = ExpGenFun.mk 0; rw [zero_smul]
  nsmul_succ k f := by
    change ExpGenFun.mk ((k + 1) • f.toFinsupp) = ExpGenFun.mk (k • f.toFinsupp + f.toFinsupp)
    rw [succ_nsmul]
  add_comm f g := by
    change ExpGenFun.mk (f.toFinsupp + g.toFinsupp) = ExpGenFun.mk (g.toFinsupp + f.toFinsupp)
    rw [add_comm]

@[simp] theorem coeff_add (f g : ExpGenFun n F) (α : Fin n → ℕ) :
    (f + g).coeff α = f.coeff α + g.coeff α := by
  rfl

theorem coeff_sum {ι : Type*} (s : Finset ι) (f : ι → ExpGenFun n F) (α : Fin n → ℕ) :
    (∑ i ∈ s, f i).coeff α = ∑ i ∈ s, (f i).coeff α := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, coeff_add, Finset.sum_insert hi, ih]

theorem supp_add_subset (f g : ExpGenFun n F) : (f + g).supp ⊆ f.supp ∪ g.supp := fun α hα ↦ by
  rw [mem_supp_iff, coeff_add] at hα
  by_contra hnot
  simp only [mem_union, mem_supp_iff, not_or, not_not] at hnot
  exact hα (by simp [hnot.1, hnot.2])

end Add

section SMul

/-- Scalar multiplication on `ExpGenFun n F` when `F` has multiplication with zero. -/
noncomputable instance instSMul {n : ℕ} {F : Type*} [MulZeroClass F] :
    SMul F (ExpGenFun n F) where
  smul c f := ⟨f.toFinsupp.mapRange (c * ·) (mul_zero c)⟩

@[simp] theorem coeff_smul {n : ℕ} {F : Type*} [MulZeroClass F] (c : F) (f : ExpGenFun n F)
    (α : Fin n → ℕ) : (c • f).coeff α = c * f.coeff α := by rfl

@[simp] theorem smul_zero {n : ℕ} {F : Type*} [MulZeroClass F] (c : F) :
    c • (0 : ExpGenFun n F) = 0 := by ext α; simp

@[simp] theorem zero_smul {n : ℕ} {F : Type*} [MulZeroClass F] (f : ExpGenFun n F) :
    (0 : F) • f = 0 := by ext α; simp

/-- Multiplicative action of `F` on `ExpGenFun n F` for a monoid with zero. -/
noncomputable instance instMulAction {n : ℕ} {F : Type*} [MonoidWithZero F] :
    MulAction F (ExpGenFun n F) where
  one_smul f := by ext α; simp
  mul_smul a b f := by ext α; simp [mul_assoc]

theorem coeff_units_smul {n : ℕ} {F : Type*} [MonoidWithZero F] (u : Fˣ) (f : ExpGenFun n F)
    (α : Fin n → ℕ) : (u • f).coeff α = (u : F) * f.coeff α := by rfl

@[simp] theorem supp_units_smul {n : ℕ} {F : Type*} [MonoidWithZero F] (u : Fˣ)
    (f : ExpGenFun n F) : (u • f).supp = f.supp := by
  ext α
  simp only [mem_supp_iff, coeff_units_smul, ne_eq]
  refine ⟨fun h h0 ↦ h (by simp [h0]), fun h h0 ↦ h ?_⟩
  have hmul := congrArg ((↑u⁻¹ : F) * ·) h0
  simpa [← mul_assoc] using hmul

theorem supp_smul_of_ne_zero {n : ℕ} {F : Type*} [GroupWithZero F] {c : F} (hc : c ≠ 0)
    (f : ExpGenFun n F) : (c • f).supp = f.supp := by
  simpa using supp_units_smul (Units.mk0 c hc) f

theorem sum_smul {n : ℕ} {F ι : Type*} [Semiring F] (s : Finset ι) (c : ι → F)
    (f : ExpGenFun n F) : (∑ i ∈ s, c i) • f = ∑ i ∈ s, c i • f := by
  ext α; rw [coeff_smul, coeff_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ (coeff_smul (c i) f α).symm

end SMul

section MapCoeff

/-- Push forward coefficients of a generating function along a zero-preserving map `φ`. -/
noncomputable def mapCoeff {n : ℕ} {F₁ F₂ Φ : Type*} [Zero F₁] [Zero F₂] [FunLike Φ F₁ F₂]
    [ZeroHomClass Φ F₁ F₂] (φ : Φ) (f : ExpGenFun n F₁) : ExpGenFun n F₂ where
  toFinsupp := f.toFinsupp.mapRange φ (map_zero φ)

lemma mapCoeff_def {n : ℕ} {F₁ F₂ Φ : Type*} [Zero F₁] [Zero F₂] [FunLike Φ F₁ F₂]
    [ZeroHomClass Φ F₁ F₂] (φ : Φ) (f : ExpGenFun n F₁) :
    mapCoeff φ f = ⟨f.toFinsupp.mapRange φ (map_zero φ)⟩ := by rfl

@[simp] theorem coeff_mapCoeff {n : ℕ} {F₁ F₂ Φ : Type*} [Zero F₁] [Zero F₂] [FunLike Φ F₁ F₂]
    [ZeroHomClass Φ F₁ F₂] (φ : Φ) (f : ExpGenFun n F₁) (α : Fin n → ℕ) :
    (mapCoeff φ f).coeff α = φ (f.coeff α) := by rfl

theorem supp_mapCoeff_subset {n : ℕ} {F₁ F₂ Φ : Type*} [Zero F₁] [Zero F₂] [FunLike Φ F₁ F₂]
    [ZeroHomClass Φ F₁ F₂] (φ : Φ) (f : ExpGenFun n F₁) : (mapCoeff φ f).supp ⊆ f.supp :=
  fun _ hα ↦ by
    rw [mem_supp_iff, coeff_mapCoeff] at hα
    rw [mem_supp_iff]; intro h0; exact hα (by simp [h0])

theorem supp_mapCoeff_of_eq_zero {n : ℕ} {F₁ F₂ Φ : Type*} [Zero F₁] [Zero F₂] [FunLike Φ F₁ F₂]
    [ZeroHomClass Φ F₁ F₂] (φ : Φ) (hφ : ∀ a, φ a = 0 → a = 0) (f : ExpGenFun n F₁) :
    (mapCoeff φ f).supp = f.supp :=
  Subset.antisymm (supp_mapCoeff_subset φ f) fun _ hα ↦ by
    rw [mem_supp_iff, coeff_mapCoeff]; exact fun h0 ↦ (mem_supp_iff.mp hα) (hφ _ h0)

@[simp] theorem supp_mapCoeff {n : ℕ} {F₁ F₂ Φ : Type*} [GroupWithZero F₁] [MonoidWithZero F₂]
    [Nontrivial F₂] [FunLike Φ F₁ F₂] [MonoidWithZeroHomClass Φ F₁ F₂]
    (φ : Φ) (f : ExpGenFun n F₁) : (mapCoeff φ f).supp = f.supp := by
  refine supp_mapCoeff_of_eq_zero φ (fun a ha ↦ ?_) f
  by_contra ha0
  have h1 : (1 : F₂) = 0 := by
    calc (1 : F₂) = φ 1 := (map_one φ).symm
      _ = φ (a * a⁻¹) := by rw [mul_inv_cancel₀ ha0]
      _ = φ a * φ a⁻¹ := map_mul φ a a⁻¹
      _ = 0 := by rw [ha, zero_mul]
  exact one_ne_zero h1

@[simp] theorem mapCoeff_id {n : ℕ} {F : Type*} [MonoidWithZero F] (f : ExpGenFun n F) :
    mapCoeff (MonoidWithZeroHom.id F) f = f := by ext α; simp

theorem mapCoeff_comp {n : ℕ} {F₁ F₂ F₃ : Type*} [MonoidWithZero F₁] [MonoidWithZero F₂]
    [MonoidWithZero F₃] (ψ : F₂ →*₀ F₃) (φ : F₁ →*₀ F₂) (f : ExpGenFun n F₁) :
    mapCoeff (ψ.comp φ) f = mapCoeff ψ (mapCoeff φ f) := by ext α; simp

theorem mapCoeff_smul {n : ℕ} {F₁ F₂ Φ : Type*} [MulZeroClass F₁] [MulZeroClass F₂]
    [FunLike Φ F₁ F₂] [MulHomClass Φ F₁ F₂] [ZeroHomClass Φ F₁ F₂]
    (φ : Φ) (c : F₁) (f : ExpGenFun n F₁) :
    mapCoeff φ (c • f) = φ c • mapCoeff φ f := by ext α; simp [map_mul]

end MapCoeff

end ExpGenFun

/-- A generating function $f \in \mathcal{E}_F(w)$ lies in $\mathcal{E}^{\mathrm{mc}}_F(w)$ if
its support $\mathrm{supp}(f)$ is an M-convex set. -/
def IsMConvexGenFun {n : ℕ} {F : Type*} [Zero F] (f : ExpGenFun n F) : Prop :=
  IsMConvexSet f.supp

lemma isMConvexGenFun_def {n : ℕ} {F : Type*} [Zero F] (f : ExpGenFun n F) :
    IsMConvexGenFun f = IsMConvexSet f.supp := by rfl

@[simp] theorem isMConvexGenFun_iff {n : ℕ} {F : Type*} [Zero F] {f : ExpGenFun n F} :
    IsMConvexGenFun f ↔ IsMConvexSet f.supp := by rfl

theorem IsMConvexGenFun.isMConvexSet {n : ℕ} {F : Type*} [Zero F] {f : ExpGenFun n F}
    (hf : IsMConvexGenFun f) : IsMConvexSet f.supp := hf

theorem IsMConvexGenFun.ne_zero {n : ℕ} {F : Type*} [Zero F] {f : ExpGenFun n F}
    (hf : IsMConvexGenFun f) : f ≠ 0 :=
  ExpGenFun.supp_nonempty_iff.mp hf.isMConvexSet.nonempty

theorem isMConvexGenFun_units_smul_iff {n : ℕ} {F : Type*} [MonoidWithZero F] (u : Fˣ)
    (f : ExpGenFun n F) : IsMConvexGenFun (u • f) ↔ IsMConvexGenFun f := by
  simp [isMConvexGenFun_iff]

theorem isMConvexGenFun_mapCoeff_iff {n : ℕ} {F₁ F₂ Φ : Type*} [GroupWithZero F₁]
    [MonoidWithZero F₂] [Nontrivial F₂] [FunLike Φ F₁ F₂] [MonoidWithZeroHomClass Φ F₁ F₂]
    (φ : Φ) (f : ExpGenFun n F₁) :
    IsMConvexGenFun (ExpGenFun.mapCoeff φ f) ↔ IsMConvexGenFun f := by
  simp [isMConvexGenFun_iff]

/-- **Definition 5.3 (Projective Equivalence)**: two generating functions
$f, g \in \mathcal{E}_F(w)$ are projectively equivalent if there exists $\lambda \in F^\times$
such that $f = \lambda g$. -/
def ProjEquiv {n : ℕ} {F : Type*} [MonoidWithZero F] (f g : ExpGenFun n F) : Prop :=
  ∃ u : Fˣ, ∀ α, f.coeff α = (u : F) * g.coeff α

lemma projEquiv_def {n : ℕ} {F : Type*} [MonoidWithZero F] (f g : ExpGenFun n F) :
    ProjEquiv f g = ∃ u : Fˣ, ∀ α, f.coeff α = (u : F) * g.coeff α := by rfl

theorem projEquiv_iff_exists_smul {n : ℕ} {F : Type*} [MonoidWithZero F] {f g : ExpGenFun n F} :
    ProjEquiv f g ↔ ∃ u : Fˣ, f = u • g := by
  simp [ProjEquiv, ExpGenFun.ext_iff, ExpGenFun.coeff_units_smul]

theorem projEquiv_iff_exists_ne_zero {n : ℕ} {F : Type*} [GroupWithZero F] {f g : ExpGenFun n F} :
    ProjEquiv f g ↔ ∃ c : F, c ≠ 0 ∧ ∀ α, f.coeff α = c * g.coeff α :=
  ⟨fun ⟨u, hu⟩ ↦ ⟨(u : F), u.ne_zero, hu⟩, fun ⟨c, hc, h⟩ ↦ ⟨Units.mk0 c hc, h⟩⟩

theorem ProjEquiv.refl {n : ℕ} {F : Type*} [MonoidWithZero F] (f : ExpGenFun n F) :
    ProjEquiv f f :=
  ⟨1, fun _ ↦ (one_mul _).symm⟩

theorem ProjEquiv.symm {n : ℕ} {F : Type*} [MonoidWithZero F] {f g : ExpGenFun n F}
    (h : ProjEquiv f g) : ProjEquiv g f := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u⁻¹, fun α ↦ ?_⟩
  rw [hu α, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

theorem ProjEquiv.trans {n : ℕ} {F : Type*} [MonoidWithZero F] {f g h : ExpGenFun n F}
    (hfg : ProjEquiv f g) (hgh : ProjEquiv g h) : ProjEquiv f h := by
  obtain ⟨u, hu⟩ := hfg; obtain ⟨v, hv⟩ := hgh
  exact ⟨u * v, fun α ↦ by rw [hu α, hv α, Units.val_mul, mul_assoc]⟩

/-- Projective equivalence is an equivalence relation on $\mathcal{E}_F(w)$. -/
theorem projEquiv_equivalence (n : ℕ) (F : Type*) [MonoidWithZero F] :
    Equivalence (ProjEquiv (n := n) (F := F)) where
  refl := ProjEquiv.refl
  symm := ProjEquiv.symm
  trans := ProjEquiv.trans

theorem ProjEquiv.supp_eq {n : ℕ} {F : Type*} [MonoidWithZero F] {f g : ExpGenFun n F}
    (h : ProjEquiv f g) : f.supp = g.supp := by
  obtain ⟨u, rfl⟩ := projEquiv_iff_exists_smul.mp h; exact ExpGenFun.supp_units_smul u g

theorem ProjEquiv.isMConvexGenFun_iff {n : ℕ} {F : Type*} [MonoidWithZero F]
    {f g : ExpGenFun n F} (h : ProjEquiv f g) :
    IsMConvexGenFun f ↔ IsMConvexGenFun g := by
  simp [h.supp_eq]

theorem ProjEquiv.mapCoeff {n : ℕ} {F₁ F₂ Φ : Type*} [MonoidWithZero F₁] [MonoidWithZero F₂]
    [FunLike Φ F₁ F₂] [MonoidWithZeroHomClass Φ F₁ F₂] (φ : Φ) {f g : ExpGenFun n F₁}
    (h : ProjEquiv f g) : ProjEquiv (ExpGenFun.mapCoeff φ f) (ExpGenFun.mapCoeff φ g) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨Units.map φ u, fun α ↦ ?_⟩
  simp only [ExpGenFun.coeff_mapCoeff, Units.coe_map, MonoidHom.coe_ofClass]
  rw [hu α, map_mul]

end ExpGenFunSection

/-! ### 3. Embedded Minor Operations on Generating Functions -/

section EmbeddedMinorGenFun

/-- **Definition 5.4 (1) (Translation)**: $T_\tau f = \sum_{\alpha \in J} c_\alpha
\frac{w^{\alpha + \tau}}{(\alpha + \tau)!}$, shifting exponent vectors by $\tau \in \mathbb{Z}^n$
without changing coefficients. -/
noncomputable def gfTranslate {n : ℕ} {F : Type*} [Zero F] (f : ExpGenFun n F)
    (τ : Fin n → ℤ) : ExpGenFun n F where
  toFinsupp := by
    classical
    exact Finsupp.onFinset
      (f.toFinsupp.support.image fun α i ↦ ((α i : ℤ) + τ i).toNat)
      (fun β ↦ if ∀ i : Fin n, τ i ≤ (β i : ℤ) then
        f.coeff (fun i ↦ ((β i : ℤ) - τ i).toNat) else 0)
      fun β hβ ↦ by
        split_ifs at hβ with hcond
        · refine Finset.mem_image.mpr ⟨fun i ↦ ((β i : ℤ) - τ i).toNat,
            Finsupp.mem_support_iff.mpr hβ, funext fun i ↦ ?_⟩
          dsimp only
          rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hcond i)), sub_add_cancel, Int.toNat_natCast]
        · exact absurd rfl hβ

theorem coeff_gfTranslate {n : ℕ} {F : Type*} [Zero F] (f : ExpGenFun n F) (τ : Fin n → ℤ)
    (β : Fin n → ℕ) [Decidable (∀ i : Fin n, τ i ≤ (β i : ℤ))] :
    (gfTranslate f τ).coeff β =
      if ∀ i : Fin n, τ i ≤ (β i : ℤ) then
        f.coeff (fun i ↦ ((β i : ℤ) - τ i).toNat)
      else 0 := by
  classical unfold gfTranslate; rw [ExpGenFun.coeff_mk, Finsupp.onFinset_apply]; congr 1

theorem coeff_gfTranslate_of_le {n : ℕ} {F : Type*} [Zero F] (f : ExpGenFun n F) {τ : Fin n → ℤ}
    {β : Fin n → ℕ} (h : ∀ i : Fin n, τ i ≤ (β i : ℤ)) :
    (gfTranslate f τ).coeff β = f.coeff (fun i ↦ ((β i : ℤ) - τ i).toNat) := by
  classical simp [coeff_gfTranslate, h]

theorem coeff_gfTranslate_of_not_le {n : ℕ} {F : Type*} [Zero F] (f : ExpGenFun n F)
    {τ : Fin n → ℤ} {β : Fin n → ℕ} (h : ¬ ∀ i : Fin n, τ i ≤ (β i : ℤ)) :
    (gfTranslate f τ).coeff β = 0 := by
  classical simp [coeff_gfTranslate, h]

theorem coeff_gfTranslate_eq {n : ℕ} {F : Type*} [Zero F] (f : ExpGenFun n F) (τ : Fin n → ℤ)
    {α β : Fin n → ℕ} (h : ∀ i : Fin n, (β i : ℤ) = (α i : ℤ) + τ i) :
    (gfTranslate f τ).coeff β = f.coeff α := by
  have hle : ∀ i : Fin n, τ i ≤ (β i : ℤ) := fun i ↦ by have := h i; omega
  rw [coeff_gfTranslate_of_le f hle]
  congr 1; ext i
  have hi := h i
  have hcast := Int.toNat_of_nonneg (sub_nonneg.mpr (hle i))
  omega

theorem coeff_gfTranslate_toIntVec {n : ℕ} {F : Type*} [Zero F] (f : ExpGenFun n F)
    (τ β : Fin n → ℕ) : (gfTranslate f (toIntVec τ)).coeff (β + τ) = f.coeff β :=
  coeff_gfTranslate_eq f (toIntVec τ) fun i ↦ by simp [Pi.add_apply]

theorem coeff_gfTranslate_neg_toIntVec {n : ℕ} {F : Type*} [Zero F] (f : ExpGenFun n F)
    (μ β : Fin n → ℕ) : (gfTranslate f (-toIntVec μ)).coeff β = f.coeff (β + μ) :=
  coeff_gfTranslate_eq f (-toIntVec μ) fun i ↦ by simp [Pi.add_apply]

@[simp] theorem supp_gfTranslate {n : ℕ} {F : Type*} [Zero F] (f : ExpGenFun n F)
    (τ : Fin n → ℤ) : (gfTranslate f τ).supp = translateMConvex f.supp τ := by
  ext β
  rw [ExpGenFun.mem_supp_iff, mem_translateMConvex_iff]
  constructor
  · intro hβ
    have hcond : ∀ i : Fin n, τ i ≤ (β i : ℤ) := by
      by_contra hnot; exact hβ (coeff_gfTranslate_of_not_le f hnot)
    rw [coeff_gfTranslate_of_le f hcond] at hβ
    refine ⟨fun i ↦ ((β i : ℤ) - τ i).toNat, ExpGenFun.mem_supp_iff.mpr hβ, fun i ↦ ?_⟩
    dsimp only; rw [Int.toNat_of_nonneg (sub_nonneg.mpr (hcond i)), sub_add_cancel]
  · rintro ⟨α, hα, hβα⟩
    rw [coeff_gfTranslate_eq f τ hβα]
    exact ExpGenFun.mem_supp_iff.mp hα

theorem isMConvexGenFun_gfTranslate {n : ℕ} {F : Type*} [Zero F] {f : ExpGenFun n F}
    (hf : IsMConvexGenFun f) {τ : Fin n → ℤ} (hτ : IsValidTrans f.supp τ) :
    IsMConvexGenFun (gfTranslate f τ) := by
  rw [isMConvexGenFun_iff, supp_gfTranslate]; exact isMConvexSet_translateMConvex hf.isMConvexSet hτ

@[simp] theorem gfTranslate_zero {n : ℕ} {F : Type*} [Zero F] (f : ExpGenFun n F) :
    gfTranslate f 0 = f := by
  ext β; exact coeff_gfTranslate_eq f 0 fun _ ↦ by simp

theorem gfTranslate_gfTranslate {n : ℕ} {F : Type*} [Zero F] {f : ExpGenFun n F}
    {τ₁ τ₂ : Fin n → ℤ} (hτ₁ : IsValidTrans f.supp τ₁) :
    gfTranslate (gfTranslate f τ₁) τ₂ = gfTranslate f (τ₁ + τ₂) := by
  rw [isValidTrans_def] at hτ₁
  ext β
  by_cases h2 : ∀ i : Fin n, τ₂ i ≤ (β i : ℤ)
  · rw [coeff_gfTranslate_of_le _ h2]
    let γ : Fin n → ℕ := fun i ↦ ((β i : ℤ) - τ₂ i).toNat
    have hγcast : ∀ i : Fin n, (γ i : ℤ) = (β i : ℤ) - τ₂ i := fun i ↦
      Int.toNat_of_nonneg (sub_nonneg.mpr (h2 i))
    by_cases h1 : ∀ i : Fin n, τ₁ i ≤ (γ i : ℤ)
    · have h12 : ∀ i : Fin n, (τ₁ + τ₂) i ≤ (β i : ℤ) := fun i ↦ by
        have := h1 i; have := hγcast i; simp only [Pi.add_apply]; omega
      rw [coeff_gfTranslate_of_le f h1, coeff_gfTranslate_of_le f h12]
      congr 1; ext i
      apply Int.ofNat.inj
      have h12c := Int.toNat_of_nonneg (sub_nonneg.mpr (h12 i))
      have h1c := Int.toNat_of_nonneg (sub_nonneg.mpr (h1 i))
      have hγc := hγcast i
      have hsum : (τ₁ + τ₂) i = τ₁ i + τ₂ i := rfl
      change (((γ i : ℤ) - τ₁ i).toNat : ℤ) = (((β i : ℤ) - (τ₁ + τ₂) i).toNat : ℤ)
      rw [h1c, h12c, hγc, hsum]
      ring
    · have hn12 : ¬ ∀ i : Fin n, (τ₁ + τ₂) i ≤ (β i : ℤ) := fun h12 ↦ h1 fun i ↦ by
        have := h12 i; have := hγcast i; simp only [Pi.add_apply] at *; omega
      rw [coeff_gfTranslate_of_not_le f h1, coeff_gfTranslate_of_not_le f hn12]
  · rw [coeff_gfTranslate_of_not_le _ h2]
    symm
    by_cases h12 : ∀ i : Fin n, (τ₁ + τ₂) i ≤ (β i : ℤ)
    · rw [coeff_gfTranslate_of_le f h12]
      by_contra hne
      have hα : (fun i ↦ ((β i : ℤ) - (τ₁ + τ₂) i).toNat) ∈ f.supp :=
        ExpGenFun.mem_supp_iff.mpr hne
      exact h2 fun i ↦ by
        have hmin : (minVec f.supp i : ℤ) ≤
            (((fun j ↦ ((β j : ℤ) - (τ₁ + τ₂) j).toNat) i : ℕ) : ℤ) :=
          Int.ofNat_le.mpr (ExpGenFun.minVec_le_of_mem_supp hα i)
        have hval := hτ₁ i
        have h12c := Int.toNat_of_nonneg (sub_nonneg.mpr (h12 i))
        have hsum : (τ₁ + τ₂) i = τ₁ i + τ₂ i := rfl
        change (minVec f.supp i : ℤ) ≤ (((β i : ℤ) - (τ₁ + τ₂) i).toNat : ℤ) at hmin
        rw [h12c, hsum] at hmin
        omega
    · exact coeff_gfTranslate_of_not_le f h12

theorem gfTranslate_toIntVec_add {n : ℕ} {F : Type*} [Zero F] (f : ExpGenFun n F)
    (τ₁ τ₂ : Fin n → ℕ) :
    gfTranslate (gfTranslate f (toIntVec τ₁)) (toIntVec τ₂) =
      gfTranslate f (toIntVec (τ₁ + τ₂)) := by
  have hτ₁ : IsValidTrans f.supp (toIntVec τ₁) := (isValidTrans_def _ _).mpr fun i ↦ by
    simp only [toIntVec_apply]; omega
  have heq : toIntVec τ₁ + toIntVec τ₂ = toIntVec (τ₁ + τ₂) := by ext i; simp [Pi.add_apply]
  rw [gfTranslate_gfTranslate hτ₁, heq]

theorem gfTranslate_neg_toIntVec_add {n : ℕ} {F : Type*} [Zero F] (f : ExpGenFun n F)
    (μ₁ μ₂ : Fin n → ℕ) :
    gfTranslate (gfTranslate f (-toIntVec μ₁)) (-toIntVec μ₂) =
      gfTranslate f (-toIntVec (μ₁ + μ₂)) := by
  ext β
  rw [coeff_gfTranslate_neg_toIntVec, coeff_gfTranslate_neg_toIntVec,
    coeff_gfTranslate_neg_toIntVec, add_comm μ₁ μ₂, add_assoc]

theorem gfTranslate_smul {n : ℕ} {F : Type*} [MulZeroClass F] (c : F) (f : ExpGenFun n F)
    (τ : Fin n → ℤ) : gfTranslate (c • f) τ = c • gfTranslate f τ := by
  ext β; rw [ExpGenFun.coeff_smul]
  by_cases h : ∀ i : Fin n, τ i ≤ (β i : ℤ)
  · rw [coeff_gfTranslate_of_le _ h, coeff_gfTranslate_of_le _ h, ExpGenFun.coeff_smul]
  · rw [coeff_gfTranslate_of_not_le _ h, coeff_gfTranslate_of_not_le _ h, mul_zero]

theorem gfTranslate_mapCoeff {n : ℕ} {F₁ F₂ Φ : Type*} [Zero F₁] [Zero F₂] [FunLike Φ F₁ F₂]
    [ZeroHomClass Φ F₁ F₂] (φ : Φ) (f : ExpGenFun n F₁) (τ : Fin n → ℤ) :
    gfTranslate (ExpGenFun.mapCoeff φ f) τ = ExpGenFun.mapCoeff φ (gfTranslate f τ) := by
  ext β; rw [ExpGenFun.coeff_mapCoeff]
  by_cases h : ∀ i : Fin n, τ i ≤ (β i : ℤ)
  · rw [coeff_gfTranslate_of_le _ h, coeff_gfTranslate_of_le _ h, ExpGenFun.coeff_mapCoeff]
  · rw [coeff_gfTranslate_of_not_le _ h, coeff_gfTranslate_of_not_le _ h, map_zero]

theorem projEquiv_gfTranslate {n : ℕ} {F : Type*} [MonoidWithZero F] {f g : ExpGenFun n F}
    (h : ProjEquiv f g) (τ : Fin n → ℤ) :
    ProjEquiv (gfTranslate f τ) (gfTranslate g τ) := by
  obtain ⟨u, rfl⟩ := projEquiv_iff_exists_smul.mp h
  exact projEquiv_iff_exists_smul.mpr ⟨u, gfTranslate_smul (u : F) g τ⟩

/-- **Definition 5.4 (2) (Deletion)**:
$f \setminus \nu = \sum_{\alpha \in J \setminus \nu} c_\alpha \frac{w^\alpha}{\alpha!}$, keeping
terms whose exponents satisfy $\alpha + \nu \le \delta_J^+$. -/
noncomputable def gfDelete {n : ℕ} {F : Type*} [Zero F] (f : ExpGenFun n F)
    (ν : Fin n → ℕ) : ExpGenFun n F where
  toFinsupp := by
    classical
    exact Finsupp.onFinset f.toFinsupp.support
      (fun β ↦ if β + ν ≤ maxVec f.supp then f.coeff β else 0)
      fun β hβ ↦ by
        by_contra hnot
        have h0 : f.coeff β = 0 := by
          simpa [ExpGenFun.coeff_def] using Finsupp.notMem_support_iff.mp hnot
        simp [h0] at hβ

theorem coeff_gfDelete {n : ℕ} {F : Type*} [Zero F] (f : ExpGenFun n F) (ν β : Fin n → ℕ)
    [Decidable (β + ν ≤ maxVec f.supp)] :
    (gfDelete f ν).coeff β = if β + ν ≤ maxVec f.supp then f.coeff β else 0 := by
  classical unfold gfDelete; rw [ExpGenFun.coeff_mk, Finsupp.onFinset_apply]; congr 1

theorem coeff_gfDelete_of_le {n : ℕ} {F : Type*} [Zero F] (f : ExpGenFun n F) {ν β : Fin n → ℕ}
    (h : β + ν ≤ maxVec f.supp) : (gfDelete f ν).coeff β = f.coeff β := by
  classical simp [coeff_gfDelete, h]

theorem coeff_gfDelete_of_not_le {n : ℕ} {F : Type*} [Zero F] (f : ExpGenFun n F)
    {ν β : Fin n → ℕ} (h : ¬ (β + ν ≤ maxVec f.supp)) : (gfDelete f ν).coeff β = 0 := by
  classical simp [coeff_gfDelete, h]

@[simp] theorem supp_gfDelete {n : ℕ} {F : Type*} [Zero F] (f : ExpGenFun n F) (ν : Fin n → ℕ) :
    (gfDelete f ν).supp = deleteMConvex f.supp ν := by
  ext β
  rw [ExpGenFun.mem_supp_iff, mem_deleteMConvex_iff, ExpGenFun.mem_supp_iff]
  classical rw [coeff_gfDelete]; split_ifs with h <;> simp [h]

theorem isMConvexGenFun_gfDelete {n : ℕ} {F : Type*} [Zero F] {f : ExpGenFun n F}
    (hf : IsMConvexGenFun f) {ν : Fin n → ℕ} (hν : IsEffCoindep f.supp ν) :
    IsMConvexGenFun (gfDelete f ν) := by
  rw [isMConvexGenFun_iff, supp_gfDelete]; exact isMConvexSet_deleteMConvex hf.isMConvexSet hν

@[simp] theorem gfDelete_zero {n : ℕ} {F : Type*} [Zero F] (f : ExpGenFun n F) :
    gfDelete f 0 = f := by
  ext β
  by_cases hβ : β ∈ f.supp
  · exact coeff_gfDelete_of_le f (by simpa using ExpGenFun.le_maxVec_of_mem_supp hβ)
  · have h0 : f.coeff β = 0 := ExpGenFun.coeff_eq_zero_of_notMem_supp hβ
    classical rw [coeff_gfDelete, h0, ite_self]

theorem gfDelete_gfDelete {n : ℕ} {F : Type*} [Zero F] {f : ExpGenFun n F}
    (hf : IsMConvexGenFun f) {ν₁ : Fin n → ℕ} (hν₁ : IsEffCoindep f.supp ν₁) (ν₂ : Fin n → ℕ) :
    gfDelete (gfDelete f ν₁) ν₂ = gfDelete f (ν₁ + ν₂) := by
  obtain ⟨α₀, hα₀_mem, hα₀⟩ := (isEffCoindep_def _ _).mp hν₁
  have hmax : maxVec (gfDelete f ν₁).supp = maxVec f.supp - ν₁ := by
    rw [supp_gfDelete]
    exact maxVec_deleteMConvex hf.isMConvexSet ((isEffCoindep_def _ _).mpr ⟨α₀, hα₀_mem, hα₀⟩)
  ext β
  classical
  rw [coeff_gfDelete, coeff_gfDelete, coeff_gfDelete, hmax]
  by_cases h : β + (ν₁ + ν₂) ≤ maxVec f.supp
  · have h1 : β + ν₁ ≤ maxVec f.supp := fun i ↦ by
      have := h i; simp only [Pi.add_apply] at *; omega
    have h2 : β + ν₂ ≤ maxVec f.supp - ν₁ := fun i ↦ by
      have := h i; have := hα₀ i; simp only [Pi.add_apply, Pi.sub_apply] at *; omega
    simp [h1, h2, h]
  · have hnot : ¬ (β + ν₂ ≤ maxVec f.supp - ν₁ ∧ β + ν₁ ≤ maxVec f.supp) := fun ⟨h2, h1⟩ ↦
      h fun i ↦ by
        have := h1 i; have := h2 i; have := hα₀ i
        simp only [Pi.add_apply, Pi.sub_apply] at *; omega
    by_cases h2 : β + ν₂ ≤ maxVec f.supp - ν₁
    · have hn1 : ¬ (β + ν₁ ≤ maxVec f.supp) := fun h1 ↦ hnot ⟨h2, h1⟩
      simp [h, h2, hn1]
    · simp [h, h2]

theorem gfDelete_units_smul {n : ℕ} {F : Type*} [MonoidWithZero F] (u : Fˣ) (f : ExpGenFun n F)
    (ν : Fin n → ℕ) : gfDelete (u • f) ν = u • gfDelete f ν := by
  ext β; classical
  rw [ExpGenFun.coeff_units_smul, coeff_gfDelete, coeff_gfDelete, ExpGenFun.supp_units_smul,
    ExpGenFun.coeff_units_smul]
  split_ifs <;> simp

theorem gfDelete_mapCoeff {n : ℕ} {F₁ F₂ Φ : Type*} [GroupWithZero F₁] [MonoidWithZero F₂]
    [Nontrivial F₂] [FunLike Φ F₁ F₂] [MonoidWithZeroHomClass Φ F₁ F₂]
    (φ : Φ) (f : ExpGenFun n F₁) (ν : Fin n → ℕ) :
    gfDelete (ExpGenFun.mapCoeff φ f) ν = ExpGenFun.mapCoeff φ (gfDelete f ν) := by
  ext β; classical
  rw [ExpGenFun.coeff_mapCoeff, coeff_gfDelete, coeff_gfDelete, ExpGenFun.supp_mapCoeff,
    ExpGenFun.coeff_mapCoeff]
  split_ifs <;> simp [map_zero]

theorem gfDelete_gfTranslate {n : ℕ} {F : Type*} [Zero F] {f : ExpGenFun n F}
    (hf : IsMConvexGenFun f) {τ : Fin n → ℤ} (hτ : IsValidTrans f.supp τ) (ν : Fin n → ℕ) :
    gfDelete (gfTranslate f τ) ν = gfTranslate (gfDelete f ν) τ := by
  ext β
  by_cases h : ∀ i : Fin n, τ i ≤ (β i : ℤ)
  · let α : Fin n → ℕ := fun i ↦ ((β i : ℤ) - τ i).toNat
    have hαβ : ∀ i : Fin n, (β i : ℤ) = (α i : ℤ) + τ i := fun i ↦ by
      have hcast := Int.toNat_of_nonneg (sub_nonneg.mpr (h i))
      dsimp only [α]; omega
    have hiff : β + ν ≤ maxVec (translateMConvex f.supp τ) ↔ α + ν ≤ maxVec f.supp := by
      constructor <;> intro hle i <;>
        have hmi := maxVec_translateMConvex hf.isMConvexSet hτ i <;>
        have h1 := hle i <;> have h2 := hαβ i <;>
        simp only [Pi.add_apply] at h1 ⊢ <;> omega
    by_cases hcond : α + ν ≤ maxVec f.supp
    · have hcond' : β + ν ≤ maxVec (gfTranslate f τ).supp := by
        rw [supp_gfTranslate]; exact hiff.mpr hcond
      rw [coeff_gfDelete_of_le _ hcond', coeff_gfTranslate_of_le _ h,
        coeff_gfTranslate_of_le _ h, coeff_gfDelete_of_le _ hcond]
    · have hcond' : ¬ (β + ν ≤ maxVec (gfTranslate f τ).supp) := fun hc ↦ by
        rw [supp_gfTranslate] at hc; exact hcond (hiff.mp hc)
      rw [coeff_gfDelete_of_not_le _ hcond', coeff_gfTranslate_of_le _ h,
        coeff_gfDelete_of_not_le _ hcond]
  · rw [coeff_gfTranslate_of_not_le (gfDelete f ν) h]
    by_cases hle : β + ν ≤ maxVec (gfTranslate f τ).supp
    · rw [coeff_gfDelete_of_le _ hle, coeff_gfTranslate_of_not_le _ h]
    · rw [coeff_gfDelete_of_not_le _ hle]

theorem projEquiv_gfDelete {n : ℕ} {F : Type*} [MonoidWithZero F] {f g : ExpGenFun n F}
    (h : ProjEquiv f g) (ν : Fin n → ℕ) : ProjEquiv (gfDelete f ν) (gfDelete g ν) := by
  obtain ⟨u, rfl⟩ := projEquiv_iff_exists_smul.mp h
  exact projEquiv_iff_exists_smul.mpr ⟨u, gfDelete_units_smul u g ν⟩

/-- **Definition 5.4 (3) (Contraction)**:
$f / \mu = \sum_{\alpha - \mu \in J / \mu} c_\alpha \frac{w^{\alpha - \mu}}{(\alpha - \mu)!}$,
retaining exponents satisfying $\mu + \delta_J^- \le \alpha$ and shifting by $-\mu$. -/
noncomputable def gfContract {n : ℕ} {F : Type*} [Zero F] (f : ExpGenFun n F)
    (μ : Fin n → ℕ) : ExpGenFun n F where
  toFinsupp := by
    classical
    exact Finsupp.onFinset (f.toFinsupp.support.image (· - μ))
      (fun β ↦ if μ + minVec f.supp ≤ β + μ then f.coeff (β + μ) else 0)
      fun β hβ ↦ by
        split_ifs at hβ with hcond
        · exact Finset.mem_image.mpr ⟨β + μ, Finsupp.mem_support_iff.mpr hβ,
            funext fun i ↦ by simp⟩
        · exact absurd rfl hβ

theorem coeff_gfContract {n : ℕ} {F : Type*} [Zero F] (f : ExpGenFun n F) (μ β : Fin n → ℕ)
    [Decidable (μ + minVec f.supp ≤ β + μ)] :
    (gfContract f μ).coeff β = if μ + minVec f.supp ≤ β + μ then f.coeff (β + μ) else 0 := by
  classical unfold gfContract; rw [ExpGenFun.coeff_mk, Finsupp.onFinset_apply]; congr 1

theorem coeff_gfContract_of_le {n : ℕ} {F : Type*} [Zero F] (f : ExpGenFun n F) {μ β : Fin n → ℕ}
    (h : μ + minVec f.supp ≤ β + μ) : (gfContract f μ).coeff β = f.coeff (β + μ) := by
  classical simp [coeff_gfContract, h]

theorem coeff_gfContract_of_not_le {n : ℕ} {F : Type*} [Zero F] (f : ExpGenFun n F)
    {μ β : Fin n → ℕ} (h : ¬ (μ + minVec f.supp ≤ β + μ)) : (gfContract f μ).coeff β = 0 := by
  classical simp [coeff_gfContract, h]

theorem coeff_gfContract_tsub {n : ℕ} {F : Type*} [Zero F] (f : ExpGenFun n F) {μ α : Fin n → ℕ}
    (hα : μ + minVec f.supp ≤ α) : (gfContract f μ).coeff (α - μ) = f.coeff α := by
  have heq : α - μ + μ = α := funext fun i ↦ by
    have := hα i; simp only [Pi.add_apply, Pi.sub_apply] at *; omega
  classical simp [coeff_gfContract, heq, hα]

@[simp] theorem supp_gfContract {n : ℕ} {F : Type*} [Zero F] (f : ExpGenFun n F) (μ : Fin n → ℕ) :
    (gfContract f μ).supp = contractMConvex f.supp μ := by
  ext β
  rw [ExpGenFun.mem_supp_iff, mem_contractMConvex_iff]
  classical rw [coeff_gfContract]
  constructor
  · intro hβ
    split_ifs at hβ with hcond
    · exact ⟨β + μ, ExpGenFun.mem_supp_iff.mpr hβ, hcond, funext fun i ↦ by simp⟩
    · exact (hβ rfl).elim
  · rintro ⟨α, hα, hμα, rfl⟩
    have heq : α - μ + μ = α := funext fun i ↦ by
      have := hμα i; simp only [Pi.add_apply, Pi.sub_apply] at *; omega
    simp [heq, hμα, ExpGenFun.mem_supp_iff.mp hα]

theorem isMConvexGenFun_gfContract {n : ℕ} {F : Type*} [Zero F] {f : ExpGenFun n F}
    (hf : IsMConvexGenFun f) {μ : Fin n → ℕ} (hμ : IsEffIndep f.supp μ) :
    IsMConvexGenFun (gfContract f μ) := by
  rw [isMConvexGenFun_iff, supp_gfContract]
  exact isMConvexSet_contractMConvex hf.isMConvexSet hμ

@[simp] theorem gfContract_zero {n : ℕ} {F : Type*} [Zero F] (f : ExpGenFun n F) :
    gfContract f 0 = f := by
  ext β
  by_cases hβ : β ∈ f.supp
  · have hle : 0 + minVec f.supp ≤ β := by simpa using ExpGenFun.minVec_le_of_mem_supp hβ
    have h := coeff_gfContract_tsub f hle
    have hsub : β - 0 = β := funext fun _ ↦ Nat.sub_zero _
    rwa [hsub] at h
  · have h0 : f.coeff β = 0 := ExpGenFun.coeff_eq_zero_of_notMem_supp hβ
    classical rw [coeff_gfContract, add_zero, h0, ite_self]

theorem gfContract_gfContract {n : ℕ} {F : Type*} [Zero F] {f : ExpGenFun n F}
    (hf : IsMConvexGenFun f) {μ₁ : Fin n → ℕ} (hμ₁ : IsEffIndep f.supp μ₁) (μ₂ : Fin n → ℕ) :
    gfContract (gfContract f μ₁) μ₂ = gfContract f (μ₁ + μ₂) := by
  have hmin : minVec (gfContract f μ₁).supp = minVec f.supp := by
    rw [supp_gfContract]; exact minVec_contractMConvex hf.isMConvexSet hμ₁
  ext γ
  classical
  rw [coeff_gfContract, coeff_gfContract, coeff_gfContract, hmin]
  by_cases hγ : minVec f.supp ≤ γ
  · have h1 : μ₁ + minVec f.supp ≤ γ + μ₂ + μ₁ := fun i ↦ by
      have := hγ i; simp only [Pi.add_apply] at *; omega
    have h2 : μ₂ + minVec f.supp ≤ γ + μ₂ := fun i ↦ by
      have := hγ i; simp only [Pi.add_apply] at *; omega
    have h12 : μ₁ + μ₂ + minVec f.supp ≤ γ + (μ₁ + μ₂) := fun i ↦ by
      have := hγ i; simp only [Pi.add_apply] at *; omega
    simp only [h1, h2, h12, ↓reduceIte]
    congr 1; ext i; simp only [Pi.add_apply]; omega
  · have hn2 : ¬ (μ₂ + minVec f.supp ≤ γ + μ₂) := fun h2 ↦ hγ fun i ↦ by
      have := h2 i; simp only [Pi.add_apply] at *; omega
    have hn12 : ¬ (μ₁ + μ₂ + minVec f.supp ≤ γ + (μ₁ + μ₂)) := fun h12 ↦ hγ fun i ↦ by
      have := h12 i; simp only [Pi.add_apply] at *; omega
    simp [hn2, hn12]

theorem gfContract_units_smul {n : ℕ} {F : Type*} [MonoidWithZero F] (u : Fˣ) (f : ExpGenFun n F)
    (μ : Fin n → ℕ) : gfContract (u • f) μ = u • gfContract f μ := by
  ext β; classical
  rw [ExpGenFun.coeff_units_smul, coeff_gfContract, coeff_gfContract, ExpGenFun.supp_units_smul,
    ExpGenFun.coeff_units_smul]
  split_ifs <;> simp

theorem gfContract_mapCoeff {n : ℕ} {F₁ F₂ Φ : Type*} [GroupWithZero F₁] [MonoidWithZero F₂]
    [Nontrivial F₂] [FunLike Φ F₁ F₂] [MonoidWithZeroHomClass Φ F₁ F₂]
    (φ : Φ) (f : ExpGenFun n F₁) (μ : Fin n → ℕ) :
    gfContract (ExpGenFun.mapCoeff φ f) μ = ExpGenFun.mapCoeff φ (gfContract f μ) := by
  ext β; classical
  rw [ExpGenFun.coeff_mapCoeff, coeff_gfContract, coeff_gfContract, ExpGenFun.supp_mapCoeff,
    ExpGenFun.coeff_mapCoeff]
  split_ifs <;> simp [map_zero]

theorem gfContract_gfTranslate {n : ℕ} {F : Type*} [Zero F] {f : ExpGenFun n F}
    (hf : IsMConvexGenFun f) {τ : Fin n → ℤ} (hτ : IsValidTrans f.supp τ) (μ : Fin n → ℕ) :
    gfContract (gfTranslate f τ) μ = gfTranslate (gfContract f μ) τ := by
  have hτ_val := (isValidTrans_def f.supp τ).mp hτ
  ext γ
  by_cases hγ : ∀ i : Fin n, τ i ≤ (γ i : ℤ)
  · let δ : Fin n → ℕ := fun i ↦ ((γ i : ℤ) - τ i).toNat
    have hδγ : ∀ i : Fin n, (γ i : ℤ) = (δ i : ℤ) + τ i := fun i ↦ by
      have hcast := Int.toNat_of_nonneg (sub_nonneg.mpr (hγ i))
      dsimp only [δ]; omega
    have hcond_iff : μ + minVec (translateMConvex f.supp τ) ≤ γ + μ ↔
        μ + minVec f.supp ≤ δ + μ := by
      constructor <;> intro hle i <;>
        have hmi := minVec_translateMConvex hf.isMConvexSet hτ i <;>
        have h1 := hle i <;> have h2 := hδγ i <;>
        simp only [Pi.add_apply] at h1 ⊢ <;> omega
    by_cases hcond : μ + minVec f.supp ≤ δ + μ
    · have hcond' : μ + minVec (gfTranslate f τ).supp ≤ γ + μ := by
        rw [supp_gfTranslate]; exact hcond_iff.mpr hcond
      rw [coeff_gfContract_of_le _ hcond', coeff_gfTranslate_of_le _ hγ,
        coeff_gfContract_of_le _ hcond]
      exact coeff_gfTranslate_eq f τ fun i ↦ by
        have := hδγ i; simp only [Pi.add_apply]; omega
    · have hcond' : ¬ (μ + minVec (gfTranslate f τ).supp ≤ γ + μ) := fun hc ↦ by
        rw [supp_gfTranslate] at hc; exact hcond (hcond_iff.mp hc)
      rw [coeff_gfContract_of_not_le _ hcond', coeff_gfTranslate_of_le _ hγ,
        coeff_gfContract_of_not_le _ hcond]
  · rw [coeff_gfTranslate_of_not_le _ hγ]
    have hnot : ¬ (μ + minVec (gfTranslate f τ).supp ≤ γ + μ) := fun hle ↦ hγ fun i ↦ by
      rw [supp_gfTranslate] at hle
      have hmi := minVec_translateMConvex hf.isMConvexSet hτ i
      have hi := hle i; have hτi := hτ_val i
      simp only [Pi.add_apply] at hi; omega
    exact coeff_gfContract_of_not_le _ hnot

theorem projEquiv_gfContract {n : ℕ} {F : Type*} [MonoidWithZero F] {f g : ExpGenFun n F}
    (h : ProjEquiv f g) (μ : Fin n → ℕ) : ProjEquiv (gfContract f μ) (gfContract g μ) := by
  obtain ⟨u, rfl⟩ := projEquiv_iff_exists_smul.mp h
  exact projEquiv_iff_exists_smul.mpr ⟨u, gfContract_units_smul u g μ⟩

end EmbeddedMinorGenFun

end

end Papers.arxiv_2608_17130
