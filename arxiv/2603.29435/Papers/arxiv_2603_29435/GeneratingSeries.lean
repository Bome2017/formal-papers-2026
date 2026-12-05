module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Accadia, Danilo Lewański, Sergej
   Monavari, "On the combinatorics of the refined 1-leg DT/PT correspondence", arXiv:2603.29435,
   https://arxiv.org/abs/2603.29435. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.PNat.Defs
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2603_29435.HillmanGrassl
public import Papers.arxiv_2603_29435.Bessenrodt
public import Papers.arxiv_2603_29435.HookStrip
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Neighborhoods

/-!
# Skew plane partition generating series, wall-crossing, and hook-to-strip products

This module formalizes the formal power series infinite-product identities for skew plane
partitions, refined and unrefined hook-length wall-crossing, Sagan's theorem via variable
specialization, the MacMahon generating series reformulation, plethystic uniqueness for finite
collections of box subsets, and the hook-to-strip product identities under standard Lean axioms.

## Main declarations

* `hasSum_sppInBox_contentExp_eq_prod_hookContentFactor`, `multipliable_extHookContentFactor`,
  `hasSum_sppContentExp_eq_tprod_hookContentFactor`,
  `tsum_sppContentExp_eq_tprod_hookContentFactor`: multivariable SPP content generating series.
* `multipliable_extUnrefinedHookFactor`, `hasSum_spp_X_pow_size_eq_tprod_unrefinedHookFactor`,
  `tsum_spp_X_pow_size_eq_tprod_unrefinedHookFactor`: univariate SPP generating series.
* `multipliable_extRefinedHookFactor`, `thm_intro_wallcross`, `refinedToUnrefined`, `thm_sagan`,
  `tprod_bot_unrefinedHookFactor_eq_macMahon`: refined wall-crossing, Sagan specialization, and
  MacMahon reformulation.
* `boxSetExp`, `sum_gridMonomial_eq_iff`, `prod_invOfUnit_gridMonomial_eq_iff`, `cor_hook_strip`,
  `cor_hook_strip_refined`, `cor_hook_strip_refined_uncond`, `prop_ultimate_wall_refined`:
  plethystic uniqueness, hook-to-strip products, and global wall-crossing.
* `box1`, `example_wallcross_box1`, `example_ultimate_wall_d1`: sanity witnesses at `(1)` and `1`.

## Source correspondence

* §1.2 (`thm:intro_wallcross`, `thm:sagan`, `cor:hook:strip:refined:intro`,
  `prop:hook:strip:refined:intro`): `thm_intro_wallcross`, `refinedToUnrefined`, `thm_sagan`,
  `tprod_bot_unrefinedHookFactor_eq_macMahon`, `cor_hook_strip_refined`,
  `prop_ultimate_wall_refined`.
* §2.2 (`prop: gen series unrefined multiv`, second identity, and Remark 2.3):
  `hasSum_sppInBox_contentExp_eq_prod_hookContentFactor`,
  `hasSum_sppContentExp_eq_tprod_hookContentFactor`,
  `hasSum_spp_X_pow_size_eq_tprod_unrefinedHookFactor`.
* §4 (`cor:hook:strip`, `cor:hook:strip:refined`, `prop: ultimate wall refined`):
  `sum_gridMonomial_eq_iff`, `prod_invOfUnit_gridMonomial_eq_iff`, `cor_hook_strip`,
  `cor_hook_strip_refined`, `prop_ultimate_wall_refined`.

## Formalization Notes

None. As noted in `PlanePartitions`, box-duality reflection `(i, j) ↦ (N - i, N - j)` inside
`[0, N]^2` negates cell contents (`cellContent_dual`), yielding
`hasSum_sppInBox_contentExp_eq_prod_hookContentFactor` via the involution `q_k ↦ q_{-k}`.
-/

public section

namespace Papers.arxiv_2603_29435

open scoped MvPowerSeries.WithPiTopology

/-! ### Locally stationary infinite products of formal power series -/

private noncomputable def formalProdLimit {ι σ R : Type*} [CommRing R]
    (g : ι → MvPowerSeries σ R) (hg : ∀ M : ℕ, {i : ι | (1 - g i).order ≤ M}.Finite) :
    MvPowerSeries σ R := fun d ↦ MvPowerSeries.coeff d (∏ i ∈ (hg d.degree).toFinset, g i)
private theorem coeff_formalProdLimit {ι σ R : Type*} [CommRing R] (g : ι → MvPowerSeries σ R)
    (hg : ∀ M : ℕ, {i : ι | (1 - g i).order ≤ M}.Finite) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (formalProdLimit g hg) =
      MvPowerSeries.coeff d (∏ i ∈ (hg d.degree).toFinset, g i) := rfl
private theorem coeff_prod_eq_of_subset_order {ι σ R : Type*} [CommRing R]
    (g : ι → MvPowerSeries σ R) {M : ℕ} {S T : Finset ι} (hST : S ⊆ T)
    (hS : ∀ i ∈ T, i ∉ S → (M : ℕ∞) < (1 - g i).order) {d : σ →₀ ℕ} (hd : d.degree ≤ M) :
    MvPowerSeries.coeff d (∏ i ∈ T, g i) = MvPowerSeries.coeff d (∏ i ∈ S, g i) := by
  classical
  have hprod : ∏ i ∈ T, g i = (∏ i ∈ S, g i) * ∏ i ∈ T \ S, (1 - (1 - g i)) := by
    rw [Finset.prod_congr rfl fun i _ ↦ sub_sub_cancel 1 (g i), mul_comm, Finset.prod_sdiff hST]
  rw [hprod]
  refine MvPowerSeries.coeff_mul_prod_one_sub_of_lt_order d (T \ S) (∏ i ∈ S, g i)
    (fun i ↦ 1 - g i) fun i hi ↦ ?_
  rw [Finset.mem_sdiff] at hi
  exact lt_of_le_of_lt (ENat.natCast_le_natCast.mpr hd) (hS i hi.1 hi.2)
private theorem coeff_formalProdLimit_eq_of_superset {ι σ R : Type*} [CommRing R]
    (g : ι → MvPowerSeries σ R) (hg : ∀ M : ℕ, {i : ι | (1 - g i).order ≤ M}.Finite)
    {M : ℕ} {T : Finset ι} (hT : ∀ i : ι, (1 - g i).order ≤ M → i ∈ T)
    {d : σ →₀ ℕ} (hd : d.degree ≤ M) :
    MvPowerSeries.coeff d (formalProdLimit g hg) = MvPowerSeries.coeff d (∏ i ∈ T, g i) := by
  have hsub : (hg d.degree).toFinset ⊆ T := fun i hi ↦
    hT i (le_trans ((hg d.degree).mem_toFinset.mp hi) (ENat.natCast_le_natCast.mpr hd))
  rw [coeff_formalProdLimit]
  refine (coeff_prod_eq_of_subset_order g hsub (fun i _ hi ↦ ?_) le_rfl).symm
  exact not_le.mp fun hle ↦ hi ((hg d.degree).mem_toFinset.mpr hle)
private theorem hasProd_formalProdLimit {ι σ R : Type*} [CommRing R] [TopologicalSpace R]
    (g : ι → MvPowerSeries σ R) (hg : ∀ M : ℕ, {i : ι | (1 - g i).order ≤ M}.Finite) :
    HasProd g (formalProdLimit g hg) := by
  rw [HasProd, MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]; intro d
  refine tendsto_atTop_of_eventually_const (i₀ := (hg d.degree).toFinset) fun T hT ↦ ?_
  exact (coeff_formalProdLimit_eq_of_superset g hg
    (fun i hi ↦ hT ((hg d.degree).mem_toFinset.mpr hi)) le_rfl).symm
private theorem multipliable_of_finite_order {ι σ R : Type*} [CommRing R] [TopologicalSpace R]
    (g : ι → MvPowerSeries σ R) (hg : ∀ M : ℕ, {i : ι | (1 - g i).order ≤ M}.Finite) :
    Multipliable g := ⟨formalProdLimit g hg, hasProd_formalProdLimit g hg⟩
private theorem tprod_eq_formalProdLimit {ι σ R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (g : ι → MvPowerSeries σ R)
    (hg : ∀ M : ℕ, {i : ι | (1 - g i).order ≤ M}.Finite) :
    (∏' i, g i) = formalProdLimit g hg := (hasProd_formalProdLimit g hg).tprod_eq
private theorem degree_le_order_monomial {σ R : Type*} [CommRing R] (w : σ →₀ ℕ) (r : R) :
    (w.degree : ℕ∞) ≤ (MvPowerSeries.monomial w r).order := by
  refine MvPowerSeries.nat_le_order fun d hd ↦ MvPowerSeries.coeff_monomial_ne ?_ r
  rintro rfl; exact lt_irrefl _ hd

private theorem degree_le_order_one_sub_invOfUnit {σ R : Type*} [CommRing R] {w : σ →₀ ℕ}
    (hw : w ≠ 0) :
    (w.degree : ℕ∞) ≤ (1 - (1 - MvPowerSeries.monomial w (1 : R)).invOfUnit 1).order := by
  let p : MvPowerSeries σ R := MvPowerSeries.monomial w (1 : R)
  let u : MvPowerSeries σ R := (1 - p).invOfUnit 1
  have hc : MvPowerSeries.constantCoeff (1 - p) = 1 := by
    classical
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, MvPowerSeries.coeff_one]
    simp only [↓reduceIte, p, MvPowerSeries.coeff_monomial_ne hw.symm, sub_zero]
  have hmul : (1 - p) * u = 1 := MvPowerSeries.mul_invOfUnit (1 - p) 1 (by simp [hc])
  have h1u : 1 - u = -(p * u) := by calc
    1 - u = (1 - p) * u - u := by rw [hmul]
    _ = -(p * u) := by ring
  change (w.degree : ℕ∞) ≤ (1 - u).order
  rw [h1u, MvPowerSeries.order_neg]
  exact le_trans (degree_le_order_monomial w 1) (le_trans le_self_add MvPowerSeries.le_order_mul)

private theorem finite_order_of_finite_degree {ι σ R : Type*} [CommRing R] (w : ι → (σ →₀ ℕ))
    (hw : ∀ i, w i ≠ 0) (hfin : ∀ M : ℕ, {i : ι | (w i).degree ≤ M}.Finite) (M : ℕ) :
    {i : ι | (1 - (1 - MvPowerSeries.monomial (w i) (1 : R)).invOfUnit 1).order ≤ M}.Finite :=
  (hfin M).subset fun i hi ↦
    ENat.natCast_le_natCast.mp (le_trans (degree_le_order_one_sub_invOfUnit (hw i)) hi)

private theorem finite_order_sum {ι₁ ι₂ σ R : Type*} [CommRing R]
    {g₁ : ι₁ → MvPowerSeries σ R} {g₂ : ι₂ → MvPowerSeries σ R}
    (hg₁ : ∀ M : ℕ, {i : ι₁ | (1 - g₁ i).order ≤ M}.Finite)
    (hg₂ : ∀ M : ℕ, {j : ι₂ | (1 - g₂ j).order ≤ M}.Finite) (M : ℕ) :
    {x : ι₁ ⊕ ι₂ | (1 - Sum.elim g₁ g₂ x).order ≤ M}.Finite :=
  (((hg₁ M).image Sum.inl).union ((hg₂ M).image Sum.inr)).subset fun
    | Sum.inl i, hx => Or.inl ⟨i, hx, rfl⟩
    | Sum.inr j, hx => Or.inr ⟨j, hx, rfl⟩

private theorem tprod_sum_of_finite_order {ι₁ ι₂ σ R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] {g₁ : ι₁ → MvPowerSeries σ R} {g₂ : ι₂ → MvPowerSeries σ R}
    (hg₁ : ∀ M : ℕ, {i : ι₁ | (1 - g₁ i).order ≤ M}.Finite)
    (hg₂ : ∀ M : ℕ, {j : ι₂ | (1 - g₂ j).order ≤ M}.Finite) :
    (∏' x : ι₁ ⊕ ι₂, Sum.elim g₁ g₂ x) = (∏' i, g₁ i) * (∏' j, g₂ j) := by
  classical
  have hg₁₂ := finite_order_sum hg₁ hg₂
  rw [tprod_eq_formalProdLimit _ hg₁₂, tprod_eq_formalProdLimit _ hg₁,
    tprod_eq_formalProdLimit _ hg₂]
  ext d; set M := d.degree
  let T₁ : Finset ι₁ := (hg₁ M).toFinset
  let T₂ : Finset ι₂ := (hg₂ M).toFinset
  have hlim : MvPowerSeries.coeff d (formalProdLimit (Sum.elim g₁ g₂) hg₁₂) =
      MvPowerSeries.coeff d (∏ x ∈ T₁.disjSum T₂, Sum.elim g₁ g₂ x) := by
    refine coeff_formalProdLimit_eq_of_superset (Sum.elim g₁ g₂) hg₁₂ ?_ le_rfl
    rintro (i | j) hx
    · exact Finset.mem_disjSum.mpr (Or.inl ⟨i, (hg₁ M).mem_toFinset.mpr hx, rfl⟩)
    · exact Finset.mem_disjSum.mpr (Or.inr ⟨j, (hg₂ M).mem_toFinset.mpr hx, rfl⟩)
  rw [hlim, Finset.prod_disjSum, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hdeg : p.1.degree + p.2.degree = M := by rw [← map_add, Finset.mem_antidiagonal.mp hp]
  have h1 : MvPowerSeries.coeff p.1 (∏ i ∈ T₁, g₁ i) =
      MvPowerSeries.coeff p.1 (formalProdLimit g₁ hg₁) :=
    (coeff_formalProdLimit_eq_of_superset g₁ hg₁
      (fun i hi ↦ (hg₁ M).mem_toFinset.mpr hi) (by omega)).symm
  have h2 : MvPowerSeries.coeff p.2 (∏ j ∈ T₂, g₂ j) =
      MvPowerSeries.coeff p.2 (formalProdLimit g₂ hg₂) :=
    (coeff_formalProdLimit_eq_of_superset g₂ hg₂
      (fun j hj ↦ (hg₂ M).mem_toFinset.mpr hj) (by omega)).symm
  simp only [Sum.elim_inl, Sum.elim_inr, h1, h2]

private theorem tprod_finset_sigma_of_finite_order {α σ R : Type*} {β : α → Type*}
    [CommRing R] [TopologicalSpace R] [T2Space R] (s : Finset α)
    (g : (a : α) → β a → MvPowerSeries σ R)
    (hg : ∀ a ∈ s, ∀ M : ℕ, {b : β a | (1 - g a b).order ≤ M}.Finite) :
    (∏' x : {x : Σ a : α, β a // x.1 ∈ s}, g x.1.1 x.1.2) = ∏ a ∈ s, ∏' b : β a, g a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have : IsEmpty {x : Σ a : α, β a // x.1 ∈ (∅ : Finset α)} :=
      ⟨fun x ↦ Finset.notMem_empty _ x.2⟩
    simp
  | insert a s ha ih =>
    let e : {x : Σ c : α, β c // x.1 ∈ insert a s} ≃ β a ⊕ {x : Σ c : α, β c // x.1 ∈ s} :=
      { toFun := fun x ↦
          if h : x.1.1 = a then Sum.inl (h ▸ x.1.2)
          else Sum.inr ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left h⟩
        invFun := fun
          | Sum.inl b => ⟨⟨a, b⟩, Finset.mem_insert_self a s⟩
          | Sum.inr x => ⟨x.1, Finset.mem_insert_of_mem x.2⟩
        left_inv := fun ⟨⟨c, b⟩, _⟩ ↦ by by_cases hca : c = a <;> [subst hca; skip] <;> simp [*]
        right_inv := fun
          | Sum.inl _ => by simp
          | Sum.inr ⟨⟨c, _⟩, hc⟩ => by simp [show c ≠ a from fun h ↦ ha (h ▸ hc)] }
    have hfun : (fun x : {x : Σ c : α, β c // x.1 ∈ insert a s} ↦ g x.1.1 x.1.2) =
        Sum.elim (g a) (fun x : {x : Σ c : α, β c // x.1 ∈ s} ↦ g x.1.1 x.1.2) ∘ e := by
      funext ⟨⟨c, b⟩, _⟩; by_cases hca : c = a <;> [subst hca; skip] <;> simp [e, *]
    have hg_sub : ∀ M : ℕ,
        {x : {x : Σ c : α, β c // x.1 ∈ s} | (1 - g x.1.1 x.1.2).order ≤ M}.Finite := fun M ↦ by
      have hfin : (⋃ c ∈ (s : Set α),
          (fun b : β c ↦ (⟨c, b⟩ : Σ c, β c)) '' {b : β c | (1 - g c b).order ≤ M}).Finite :=
        s.finite_toSet.biUnion fun c hc ↦ (hg c (Finset.mem_insert_of_mem hc) M).image _
      exact (hfin.preimage Subtype.val_injective.injOn).subset fun x hx ↦
        Set.mem_iUnion₂.mpr ⟨x.1.1, x.2, ⟨x.1.2, hx, rfl⟩⟩
    rw [hfun, Function.comp_def, e.tprod_eq,
      tprod_sum_of_finite_order (hg a (Finset.mem_insert_self a s)) hg_sub,
      ih (fun c hc ↦ hg c (Finset.mem_insert_of_mem hc)), Finset.prod_insert ha]

private theorem tprod_fintype_sigma_of_finite_order {α σ R : Type*} {β : α → Type*} [Fintype α]
    [CommRing R] [TopologicalSpace R] [T2Space R] (g : (a : α) → β a → MvPowerSeries σ R)
    (hg : ∀ a : α, ∀ M : ℕ, {b : β a | (1 - g a b).order ≤ M}.Finite) :
    (∏' x : Σ a : α, β a, g x.1 x.2) = ∏ a : α, ∏' b : β a, g a b := by
  let e : (Σ a : α, β a) ≃ {x : Σ a : α, β a // x.1 ∈ (Finset.univ : Finset α)} :=
    ⟨fun x ↦ ⟨x, Finset.mem_univ _⟩, fun x ↦ x.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← e.symm.tprod_eq]
  exact tprod_finset_sigma_of_finite_order Finset.univ g fun a _ ↦ hg a

private theorem finite_order_sigma_fintype {α σ R : Type*} {β : α → Type*}
    [∀ a, Fintype (β a)] [CommRing R]
    {g : (Σ a : α, β a) → MvPowerSeries σ R}
    (hg : ∀ M : ℕ, {x : Σ a : α, β a | (1 - g x).order ≤ M}.Finite) (M : ℕ) :
    {a : α | (1 - ∏ b : β a, g ⟨a, b⟩).order ≤ M}.Finite := by
  refine ((hg M).image Sigma.fst).subset fun a ha ↦ ?_
  by_contra hnot
  have hgt : ∀ b : β a, (M : ℕ∞) < (1 - g ⟨a, b⟩).order := fun b ↦ by
    by_contra hle; exact hnot ⟨⟨a, b⟩, not_lt.mp hle, rfl⟩
  have hle_ord : ((M + 1 : ℕ) : ℕ∞) ≤ (1 - ∏ b : β a, g ⟨a, b⟩).order := by
    refine MvPowerSeries.nat_le_order fun k hk ↦ ?_
    have hprod : ∏ b : β a, g ⟨a, b⟩ = 1 * ∏ b : β a, (1 - (1 - g ⟨a, b⟩)) := by
      rw [one_mul]; exact Finset.prod_congr rfl fun b _ ↦ (sub_sub_cancel 1 (g ⟨a, b⟩)).symm
    have hcoeff : MvPowerSeries.coeff k (∏ b : β a, g ⟨a, b⟩) = MvPowerSeries.coeff k 1 := by
      rw [hprod]
      exact MvPowerSeries.coeff_mul_prod_one_sub_of_lt_order k Finset.univ 1
        (fun b ↦ 1 - g ⟨a, b⟩) fun b _ ↦
          lt_of_le_of_lt (ENat.natCast_le_natCast.mpr (Nat.lt_succ_iff.mp hk)) (hgt b)
    rw [map_sub, hcoeff, sub_self]
  exact not_lt_of_ge ha
    (lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self M)) hle_ord)

private theorem tprod_sigma_fintype_of_finite_order {α σ R : Type*} {β : α → Type*}
    [∀ a, Fintype (β a)] [CommRing R] [TopologicalSpace R] [T2Space R]
    (g : (Σ a : α, β a) → MvPowerSeries σ R)
    (hg : ∀ M : ℕ, {x : Σ a : α, β a | (1 - g x).order ≤ M}.Finite) :
    (∏' x : Σ a : α, β a, g x) = ∏' a : α, ∏ b : β a, g ⟨a, b⟩ := by
  classical
  let h : α → MvPowerSeries σ R := fun a ↦ ∏ b : β a, g ⟨a, b⟩
  have hh := finite_order_sigma_fintype hg
  rw [tprod_eq_formalProdLimit g hg, tprod_eq_formalProdLimit h hh]
  ext d; set M := d.degree
  let A : Finset α := (hh M).toFinset ∪ (hg M).toFinset.image Sigma.fst
  have h1 : MvPowerSeries.coeff d (formalProdLimit g hg) =
      MvPowerSeries.coeff d (∏ x ∈ A.sigma (fun _ ↦ Finset.univ), g x) :=
    coeff_formalProdLimit_eq_of_superset g hg (fun x hx ↦ Finset.mem_sigma.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, (hg M).mem_toFinset.mpr hx, rfl⟩),
        Finset.mem_univ _⟩) le_rfl
  have h2 : MvPowerSeries.coeff d (formalProdLimit h hh) = MvPowerSeries.coeff d (∏ a ∈ A, h a) :=
    coeff_formalProdLimit_eq_of_superset h hh
      (fun a ha ↦ Finset.mem_union_left _ ((hh M).mem_toFinset.mpr ha)) le_rfl
  rw [h1, h2, Finset.prod_sigma]

private theorem degree_mapDomain_eq {σ τ : Type*} (f : σ → τ) (x : σ →₀ ℕ) :
    (x.mapDomain f).degree = x.degree := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [Finsupp.mapDomain_add, map_add, map_add, hu, hv]
  | single s n => rw [Finsupp.mapDomain_single, Finsupp.degree_single, Finsupp.degree_single]

private theorem mapDomain_finset_sum {ι σ τ : Type*} (f : σ → τ) (s : Finset ι)
    (g : ι → (σ →₀ ℕ)) : (∑ i ∈ s, g i).mapDomain f = ∑ i ∈ s, (g i).mapDomain f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.mapDomain_add, ih, Finset.sum_insert ha]

private theorem order_le_order_rename {σ τ R : Type*} [CommRing R] (f : σ → τ)
    [Filter.TendstoCofinite f] (p : MvPowerSeries σ R) :
    p.order ≤ (MvPowerSeries.rename f p).order := by
  refine MvPowerSeries.le_order fun d hd ↦ ?_
  rw [MvPowerSeries.coeff_rename]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at he
  exact MvPowerSeries.coeff_of_lt_order (by rwa [← he, degree_mapDomain_eq] at hd)

private theorem rename_tprod_of_finite_order {ι σ τ R : Type*} [CommRing R] [TopologicalSpace R]
    [T2Space R] (f : σ → τ) [Filter.TendstoCofinite f] (g : ι → MvPowerSeries σ R)
    (hg : ∀ M : ℕ, {i : ι | (1 - g i).order ≤ M}.Finite) :
    MvPowerSeries.rename f (∏' i, g i) = ∏' i, MvPowerSeries.rename f (g i) := by
  classical
  have hord : ∀ i : ι, (1 - g i).order ≤ (1 - MvPowerSeries.rename f (g i)).order := fun i ↦ by
    rw [show (1 : MvPowerSeries τ R) - MvPowerSeries.rename f (g i) =
      MvPowerSeries.rename f (1 - g i) by rw [map_sub, map_one]]
    exact order_le_order_rename f (1 - g i)
  have hg_ren : ∀ M : ℕ, {i : ι | (1 - MvPowerSeries.rename f (g i)).order ≤ M}.Finite :=
    fun M ↦ (hg M).subset fun i hi ↦ le_trans (hord i) hi
  rw [tprod_eq_formalProdLimit g hg,
    tprod_eq_formalProdLimit (fun i ↦ MvPowerSeries.rename f (g i)) hg_ren]
  ext d; let M := d.degree
  let T : Finset ι := (hg M).toFinset
  have hR : MvPowerSeries.coeff d
        (formalProdLimit (fun i ↦ MvPowerSeries.rename f (g i)) hg_ren) =
      MvPowerSeries.coeff d (MvPowerSeries.rename f (∏ i ∈ T, g i)) := by
    rw [map_prod]
    exact coeff_formalProdLimit_eq_of_superset (fun i ↦ MvPowerSeries.rename f (g i)) hg_ren
      (fun i hi ↦ (hg M).mem_toFinset.mpr (le_trans (hord i) hi)) le_rfl
  rw [hR, MvPowerSeries.coeff_rename, MvPowerSeries.coeff_rename]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff] at he
  exact coeff_formalProdLimit_eq_of_superset g hg (fun i hi ↦ (hg M).mem_toFinset.mpr hi)
    (le_of_eq (by change e.degree = d.degree; rw [← he, degree_mapDomain_eq]))

/-! ### Degree and finiteness bounds for external hooks and partition-hook pairs -/

private theorem hookContentMonomial_eq (R : Type*) [CommRing R] (μ : YoungDiagram) (c : ℕ × ℕ) :
    hookContentMonomial R μ c =
      MvPowerSeries.monomial (contentExpOfFinset (boxHook μ c)) (1 : R) := rfl
private theorem hookContentFactor_eq (R : Type*) [CommRing R] (μ : YoungDiagram) (c : ℕ × ℕ) :
    hookContentFactor R μ c = (1 - hookContentMonomial R μ c).invOfUnit 1 := rfl
private theorem refinedHookFactor_eq (R : Type*) [CommRing R] (a ℓ : ℕ) :
    refinedHookFactor R a ℓ = (1 - refinedHookMonomial R a ℓ).invOfUnit 1 := rfl
private theorem unrefinedHookFactor_def' (R : Type*) [CommRing R] (h : ℕ) (hh : 0 < h) :
    unrefinedHookFactor R h hh = (1 - (PowerSeries.X : PowerSeries R) ^ h).invOfUnit 1 := rfl
private theorem unrefinedHookFactor_eq (R : Type*) [CommRing R] (h : ℕ) (hh : 0 < h) :
    unrefinedHookFactor R h hh =
      (1 - MvPowerSeries.monomial (Finsupp.single () h) (1 : R)).invOfUnit 1 := by
  rw [unrefinedHookFactor_def', PowerSeries.X_pow_eq]; rfl
private theorem unrefinedHookFactor_congr (R : Type*) [CommRing R] {h₁ h₂ : ℕ}
    (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (heq : h₁ = h₂) :
    unrefinedHookFactor R h₁ hh₁ = unrefinedHookFactor R h₂ hh₂ := by subst heq; rfl
private theorem contentExpOfFinset_eq_sum (s : Finset (ℕ × ℕ)) :
    contentExpOfFinset s = ∑ c ∈ s, Finsupp.single (cellContent c) 1 := rfl
private theorem degree_contentExpOfFinset (s : Finset (ℕ × ℕ)) :
    (contentExpOfFinset s).degree = s.card := by
  rw [contentExpOfFinset_eq_sum, map_sum]; simp [Finsupp.degree_single]

private theorem fst_lt_colLen_add_extHookLength (μ : YoungDiagram) (c : ℕ × ℕ) :
    c.1 < μ.colLen 0 + extHookLength μ c := by
  have hleg : extLegLength μ c < extHookLength μ c := by rw [extHookLength_def]; omega
  have hcol : μ.colLen c.2 ≤ μ.colLen 0 := μ.colLen_anti 0 c.2 (Nat.zero_le _)
  rw [extLegLength_eq] at hleg; omega

private theorem snd_lt_rowLen_add_extHookLength (μ : YoungDiagram) (c : ℕ × ℕ) :
    c.2 < μ.rowLen 0 + extHookLength μ c := by
  have harm : extArmLength μ c < extHookLength μ c := by rw [extHookLength_def]; omega
  have hrow : μ.rowLen c.1 ≤ μ.rowLen 0 := μ.rowLen_anti 0 c.1 (Nat.zero_le _)
  rw [extArmLength_eq] at harm; omega

private theorem finite_externalCell_extHookLength_le (μ : YoungDiagram) (M : ℕ) :
    {x : ExternalCell μ | extHookLength μ x.1 ≤ M}.Finite := by
  refine ((Set.finite_univ :
      (Set.univ : Set (Fin (μ.colLen 0 + M) × Fin (μ.rowLen 0 + M))).Finite).image
    (fun p ↦ (p.1.1, p.2.1))).preimage (fun _ _ _ _ h ↦ Subtype.ext h) |>.subset fun x hx ↦ ?_
  have h1 := lt_of_lt_of_le (fst_lt_colLen_add_extHookLength μ x.1) (Nat.add_le_add_left hx _)
  have h2 := lt_of_lt_of_le (snd_lt_rowLen_add_extHookLength μ x.1) (Nat.add_le_add_left hx _)
  exact ⟨(⟨x.1.1, h1⟩, ⟨x.1.2, h2⟩), Set.mem_univ _, Prod.ext rfl rfl⟩

private theorem finite_order_extHookContentFactor (R : Type*) [CommRing R] (μ : YoungDiagram)
    (M : ℕ) : {x : ExternalCell μ | (1 - hookContentFactor R μ x.1).order ≤ M}.Finite := by
  refine (finite_order_of_finite_degree (R := R)
    (fun x : ExternalCell μ ↦ contentExpOfFinset (boxHook μ x.1))
    (fun x ↦ contentExpOfFinset_ne_zero_of_nonempty (boxHook_nonempty μ x.1))
    (fun K ↦ (finite_externalCell_extHookLength_le μ K).subset fun x hx ↦ ?_) M).subset
    fun x hx ↦ ?_
  · simpa [degree_contentExpOfFinset, card_boxHook, boxHookLength_of_notMem x.2] using hx
  · simpa only [hookContentFactor_eq, hookContentMonomial_eq] using hx

private theorem finite_order_extRefinedHookFactor (R : Type*) [CommRing R] (μ : YoungDiagram)
    (M : ℕ) : {x : ExternalCell μ |
      (1 - refinedHookFactor R (extArmLength μ x.1) (extLegLength μ x.1)).order ≤ M}.Finite := by
  refine (finite_order_of_finite_degree (R := R)
    (fun x : ExternalCell μ ↦
      Finsupp.single (0 : Fin 2) (extArmLength μ x.1 + 1) +
        Finsupp.single (1 : Fin 2) (extLegLength μ x.1))
    (fun x h ↦ by
      have h0 := DFunLike.congr_fun h 0
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Finsupp.coe_zero,
        Pi.zero_apply] at h0; omega)
    (fun K ↦ (finite_externalCell_extHookLength_le μ K).subset fun x hx ↦ ?_) M).subset
    fun x hx ↦ ?_
  · change (Finsupp.single (0 : Fin 2) (extArmLength μ x.1 + 1) +
      Finsupp.single (1 : Fin 2) (extLegLength μ x.1)).degree ≤ K at hx
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at hx
    change extHookLength μ x.1 ≤ K; rw [extHookLength_def]; omega
  · simpa only [refinedHookFactor_eq, refinedHookMonomial_eq_monomial] using hx

private theorem extHookLength_le_of_order_unrefined (R : Type*) [CommRing R]
    {μ : YoungDiagram} {M : ℕ} {x : ExternalCell μ}
    (hx : MvPowerSeries.order
      (1 - unrefinedHookFactor R (extHookLength μ x.1) (extHookLength_pos μ x.1)) ≤ M) :
    extHookLength μ x.1 ≤ M := by
  have hne : (Finsupp.single () (extHookLength μ x.1) : Unit →₀ ℕ) ≠ 0 := fun h ↦ by
    have h0 := DFunLike.congr_fun h ()
    simp only [Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply] at h0
    exact (extHookLength_pos μ x.1).ne' h0
  have h1 := degree_le_order_one_sub_invOfUnit (R := R) hne
  rw [← unrefinedHookFactor_eq R (extHookLength μ x.1) (extHookLength_pos μ x.1)] at h1
  simpa [Finsupp.degree_single] using ENat.natCast_le_natCast.mp (le_trans h1 hx)

private theorem finite_order_extUnrefinedHookFactor (R : Type*) [CommRing R]
    (μ : YoungDiagram) (M : ℕ) :
    {x : ExternalCell μ |
      MvPowerSeries.order
        (1 - unrefinedHookFactor R (extHookLength μ x.1) (extHookLength_pos μ x.1)) ≤ M}.Finite :=
  (finite_externalCell_extHookLength_le μ M).subset fun _ hx ↦
    extHookLength_le_of_order_unrefined R hx

private theorem finite_sigma_pnat_le {α : ℕ+ → Type*} [∀ ℓ, Finite (α ℓ)] (M : ℕ) :
    {x : Σ ℓ : ℕ+, α ℓ | (x.1 : ℕ) ≤ M}.Finite := by
  have hbase : {ℓ : ℕ+ | (ℓ : ℕ) ≤ M}.Finite := by
    refine ((Set.finite_univ : (Set.univ : Set (Fin (M + 1))).Finite).image Fin.val).preimage
      (fun _ _ _ _ h ↦ PNat.eq h) |>.subset fun ℓ hℓ ↦ ?_
    exact ⟨⟨(ℓ : ℕ), Nat.lt_succ_of_le hℓ⟩, Set.mem_univ _, rfl⟩
  refine (hbase.biUnion fun ℓ _ ↦
      (Set.finite_univ : (Set.univ : Set (α ℓ)).Finite).image (Sigma.mk ℓ)).subset ?_
  exact fun ⟨ℓ, a⟩ hx ↦ Set.mem_iUnion₂.mpr ⟨ℓ, hx, ⟨a, Set.mem_univ _, rfl⟩⟩

/-! ### Skew plane partition generating series via box duality -/

private theorem mem_box_sdiff_iff {μ : YoungDiagram} {N : ℕ} {c : ℕ × ℕ} :
    c ∈ (Finset.Icc 0 N ×ˢ Finset.Icc 0 N) \ μ.cells ↔ c.1 ≤ N ∧ c.2 ≤ N ∧ c ∉ μ := by
  simp only [Finset.mem_sdiff, Finset.mem_product, Finset.mem_Icc, Nat.zero_le, true_and,
    YoungDiagram.mem_cells]; tauto

private def dualBoxCellsEquiv (μ : YoungDiagram) (N : ℕ) (hN : ∀ c ∈ μ, c.1 ≤ N ∧ c.2 ≤ N) :
    ↥((Finset.Icc 0 N ×ˢ Finset.Icc 0 N) \ μ.cells) ≃ ↥(dualDiagram μ N hN).cells where
  toFun c := ⟨(N - c.1.1, N - c.1.2), by
    have hc := mem_box_sdiff_iff.mp c.2
    rw [YoungDiagram.mem_cells, mem_dualDiagram]
    refine ⟨by omega, by omega, ?_⟩
    dsimp only; rw [Nat.sub_sub_self hc.1, Nat.sub_sub_self hc.2.1]; exact hc.2.2⟩
  invFun d := ⟨(N - d.1.1, N - d.1.2), by
    have hd := mem_dualDiagram.mp d.2
    exact mem_box_sdiff_iff.mpr ⟨by omega, by omega, hd.2.2⟩⟩
  left_inv c := by
    have hc := mem_box_sdiff_iff.mp c.2
    exact Subtype.ext (Prod.ext (by dsimp only; omega) (by dsimp only; omega))
  right_inv d := by
    have hd := mem_dualDiagram.mp d.2
    exact Subtype.ext (Prod.ext (by dsimp only; omega) (by dsimp only; omega))

private theorem sub_pair_injOn_externalHook {μ : YoungDiagram} {N : ℕ} {c : ℕ × ℕ}
    (hc1 : c.1 ≤ N) (hc2 : c.2 ≤ N) :
    Set.InjOn (fun e : ℕ × ℕ ↦ (N - e.1, N - e.2)) (externalHook μ c : Set (ℕ × ℕ)) := by
  rintro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
  rcases (mem_externalHook.mp h1).2 with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases (mem_externalHook.mp h2).2 with ⟨_, _⟩ | ⟨_, _⟩ <;>
    (rw [Prod.mk.injEq] at heq; exact Prod.ext (by omega) (by omega))

private theorem degree_sppContentExp {μ : YoungDiagram} (n : SkewPlanePartition μ) :
    (sppContentExp n).degree = n.size := by
  rw [sppContentExp_eq_sum, map_sum, SkewPlanePartition.size_def]
  exact Finset.sum_congr rfl fun c _ ↦ Finsupp.degree_single (cellContent c) (n.entry c.1 c.2)

private theorem box_contains_diagram (μ : YoungDiagram) (M : ℕ) :
    ∀ c ∈ μ, c.1 ≤ max (μ.colLen 0) (μ.rowLen 0) + M ∧
      c.2 ≤ max (μ.colLen 0) (μ.rowLen 0) + M := fun c hc ↦ by
  have h1 := lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp hc)
    (μ.colLen_anti 0 c.2 (Nat.zero_le _))
  have h2 := lt_of_lt_of_le (YoungDiagram.mem_iff_lt_rowLen.mp hc)
    (μ.rowLen_anti 0 c.1 (Nat.zero_le _))
  exact ⟨le_trans (le_of_lt h1) (le_trans (le_max_left _ _) (Nat.le_add_right _ _)),
    le_trans (le_of_lt h2) (le_trans (le_max_right _ _) (Nat.le_add_right _ _))⟩

private theorem supportedInBox_of_size_le {μ : YoungDiagram} {n : SkewPlanePartition μ}
    {M : ℕ} (h : n.size ≤ M) :
    n.SupportedInBox (max (μ.colLen 0) (μ.rowLen 0) + M) := by
  intro i j hij; by_contra hnz
  have hcol0 : μ.colLen 0 ≤ max (μ.colLen 0) (μ.rowLen 0) := le_max_left _ _
  have hrow0 : μ.rowLen 0 ≤ max (μ.colLen 0) (μ.rowLen 0) := le_max_right _ _
  have hi := SkewPlanePartition.fst_lt_colLen_add_size_of_ne_zero hnz
  have hj := SkewPlanePartition.snd_lt_rowLen_add_size_of_ne_zero hnz
  omega

private def extBoxFinset (μ : YoungDiagram) (N : ℕ) : Finset (ExternalCell μ) :=
  ((Finset.Icc 0 N ×ˢ Finset.Icc 0 N) \ μ.cells).attach.map
    ⟨fun c : ↥((Finset.Icc 0 N ×ˢ Finset.Icc 0 N) \ μ.cells) ↦
      ⟨c.1, (mem_box_sdiff_iff.mp c.2).2.2⟩,
      fun _ _ h ↦ Subtype.ext (congrArg (fun x : ExternalCell μ ↦ x.1) h)⟩

private theorem prod_extBoxFinset {M : Type*} [CommMonoid M] (μ : YoungDiagram) (N : ℕ)
    (f : (ℕ × ℕ) → M) :
    ∏ x ∈ extBoxFinset μ N, f x.1 =
      ∏ c ∈ (Finset.Icc 0 N ×ˢ Finset.Icc 0 N) \ μ.cells, f c := by
  rw [extBoxFinset, Finset.prod_map]; exact Finset.prod_attach _ f

private theorem mem_extBoxFinset_of_extHookLength_le {μ : YoungDiagram} {K : ℕ}
    {x : ExternalCell μ} (hx : extHookLength μ x.1 ≤ K) :
    x ∈ extBoxFinset μ (max (μ.colLen 0) (μ.rowLen 0) + K) := by
  have hcol0 : μ.colLen 0 ≤ max (μ.colLen 0) (μ.rowLen 0) := le_max_left _ _
  have hrow0 : μ.rowLen 0 ≤ max (μ.colLen 0) (μ.rowLen 0) := le_max_right _ _
  have hx1 : x.1.1 ≤ max (μ.colLen 0) (μ.rowLen 0) + K := by
    have := fst_lt_colLen_add_extHookLength μ x.1; omega
  have hx2 : x.1.2 ≤ max (μ.colLen 0) (μ.rowLen 0) + K := by
    have := snd_lt_rowLen_add_extHookLength μ x.1; omega
  rw [extBoxFinset]
  exact Finset.mem_map.mpr
    ⟨⟨x.1, mem_box_sdiff_iff.mpr ⟨hx1, hx2, x.2⟩⟩, Finset.mem_attach _ _, rfl⟩

/-- Multivariable content generating series of skew plane partitions of shape `μ` supported in
`[0, N] × [0, N]`, proved via box duality from the reverse plane partition generating series on
`dualDiagram μ N hN`. -/
theorem hasSum_sppInBox_contentExp_eq_prod_hookContentFactor (R : Type*) [CommRing R]
    [TopologicalSpace R] (μ : YoungDiagram) (N : ℕ) (hN : ∀ c ∈ μ, c.1 ≤ N ∧ c.2 ≤ N) :
    HasSum
      (fun n : {n : SkewPlanePartition μ // n.SupportedInBox N} ↦
        MvPowerSeries.monomial (sppContentExp n.1) (1 : R))
      (∏ c ∈ (Finset.Icc 0 N ×ˢ Finset.Icc 0 N) \ μ.cells, hookContentFactor R μ c) := by
  let μD := dualDiagram μ N hN
  let negEmb : ℤ ↪ ℤ := (Equiv.neg ℤ).toEmbedding
  have : Filter.TendstoCofinite (negEmb : ℤ → ℤ) := Filter.TendstoCofinite.embedding negEmb
  let Φ : MvPowerSeries ℤ R →+* MvPowerSeries ℤ R :=
    (MvPowerSeries.rename (R := R) (negEmb : ℤ → ℤ)).toRingHom
  have hΦ_rpp : HasSum
      (fun m : ReversePlanePartition μD ↦ Φ (MvPowerSeries.monomial (rppContentExp m) (1 : R)))
      (Φ (∏ c ∈ μD.cells, hookContentFactor R μD c)) := by
    have hf := (MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff).mp
      (hasSum_rppContentExp_eq_prod_hookContentFactor R μD)
    rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d
    let d' : ℤ →₀ ℕ := d.embDomain negEmb
    have hd : d'.embDomain negEmb = d := by
      dsimp only [d']
      rw [Finsupp.embDomain_eq_mapDomain, Finsupp.embDomain_eq_mapDomain,
        ← Finsupp.mapDomain_comp,
        show (negEmb : ℤ → ℤ) ∘ (negEmb : ℤ → ℤ) = id from funext neg_neg, Finsupp.mapDomain_id]
    have hcoeff : ∀ p : MvPowerSeries ℤ R,
        MvPowerSeries.coeff d (Φ p) = MvPowerSeries.coeff d' p := fun p ↦ by
      change MvPowerSeries.coeff d (MvPowerSeries.rename (negEmb : ℤ → ℤ) p) = _
      rw [← hd, MvPowerSeries.coeff_embDomain_rename]
    simp_rw [hcoeff]; exact hf d'
  rw [← (sppInBoxEquivDualRpp μ N hN).hasSum_iff] at hΦ_rpp
  have hterm : ∀ n : {n : SkewPlanePartition μ // n.SupportedInBox N},
      Φ (MvPowerSeries.monomial (rppContentExp (sppInBoxEquivDualRpp μ N hN n)) (1 : R)) =
        MvPowerSeries.monomial (sppContentExp n.1) (1 : R) := fun n ↦ by
    change MvPowerSeries.rename (negEmb : ℤ → ℤ) _ = _; rw [MvPowerSeries.rename_monomial]
    refine congrArg (fun e ↦ MvPowerSeries.monomial e (1 : R)) ?_
    rw [rppContentExp_eq_sum, mapDomain_finset_sum, ← Finset.sum_coe_sort μD.cells,
      ← (dualBoxCellsEquiv μ N hN).sum_comp]
    have hcongr : ∑ c : ↥((Finset.Icc 0 N ×ˢ Finset.Icc 0 N) \ μ.cells),
          (Finsupp.single (cellContent (dualBoxCellsEquiv μ N hN c).1)
            ((sppInBoxEquivDualRpp μ N hN n).entry (dualBoxCellsEquiv μ N hN c).1.1
              (dualBoxCellsEquiv μ N hN c).1.2)).mapDomain (negEmb : ℤ → ℤ) =
        ∑ c ∈ (Finset.Icc 0 N ×ˢ Finset.Icc 0 N) \ μ.cells,
          Finsupp.single (cellContent c) (n.1.entry c.1 c.2) := by
      rw [← Finset.sum_coe_sort ((Finset.Icc 0 N ×ˢ Finset.Icc 0 N) \ μ.cells)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hc := mem_box_sdiff_iff.mp c.2
      have hentry : (sppInBoxEquivDualRpp μ N hN n).entry (N - c.1.1) (N - c.1.2) =
          n.1.entry c.1.1 c.1.2 := by
        rw [sppInBoxEquivDualRpp_apply_entry]; split_ifs with h <;> [congr 1 <;> omega; omega]
      have hcd : negEmb (cellContent (N - c.1.1, N - c.1.2)) = cellContent c.1 := by
        change -(cellContent (N - c.1.1, N - c.1.2)) = cellContent c.1
        rw [cellContent_dual N c.1.1 c.1.2 hc.1 hc.2.1, neg_neg]
      change (Finsupp.single (cellContent (N - c.1.1, N - c.1.2))
        ((sppInBoxEquivDualRpp μ N hN n).entry (N - c.1.1) (N - c.1.2))).mapDomain
          (negEmb : ℤ → ℤ) = _
      rw [Finsupp.mapDomain_single, hentry, hcd]
    rw [hcongr, sppContentExp_eq_sum]; symm
    refine Finset.sum_subset (fun c hc ↦ ?_) (fun c _ hc ↦ ?_)
    · have hbox := SkewPlanePartition.supportedInBox_iff_support_subset.mp n.2 hc
      rw [Finset.mem_product, Finset.mem_Iic, Finset.mem_Iic] at hbox
      exact mem_box_sdiff_iff.mpr ⟨hbox.1, hbox.2, SkewPlanePartition.notMem_of_mem_support hc⟩
    · have hzero : n.1.entry c.1 c.2 = 0 := by
        by_contra hne; exact hc (SkewPlanePartition.mem_support.mpr hne)
      simp [hzero]
  have hprod : Φ (∏ d ∈ μD.cells, hookContentFactor R μD d) =
      ∏ c ∈ (Finset.Icc 0 N ×ˢ Finset.Icc 0 N) \ μ.cells, hookContentFactor R μ c := by
    rw [map_prod, ← Finset.prod_coe_sort μD.cells, ← (dualBoxCellsEquiv μ N hN).prod_comp,
      ← Finset.prod_coe_sort ((Finset.Icc 0 N ×ˢ Finset.Icc 0 N) \ μ.cells)]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    have hc := mem_box_sdiff_iff.mp c.2
    have hd_mem : (N - c.1.1, N - c.1.2) ∈ μD := (dualBoxCellsEquiv μ N hN c).2
    have hexp : (contentExpOfFinset (boxHook μD (N - c.1.1, N - c.1.2))).mapDomain
          (negEmb : ℤ → ℤ) = contentExpOfFinset (boxHook μ c.1) := by
      rw [boxHook_of_mem hd_mem, boxHook_of_notMem hc.2.2,
        internalHook_dualDiagram hN hc.1 hc.2.1, contentExpOfFinset_eq_sum,
        contentExpOfFinset_eq_sum, Finset.sum_image (sub_pair_injOn_externalHook hc.1 hc.2.1),
        mapDomain_finset_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have he' := mem_externalHook.mp he
      have he1 : e.1 ≤ N := by rcases he'.2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      have he2 : e.2 ≤ N := by rcases he'.2 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
      have hcd : negEmb (cellContent (N - e.1, N - e.2)) = cellContent e := by
        change -(cellContent (N - e.1, N - e.2)) = cellContent e
        rw [cellContent_dual N e.1 e.2 he1 he2, neg_neg]
      rw [Finsupp.mapDomain_single, hcd]
    have hmon : Φ (hookContentMonomial R μD (N - c.1.1, N - c.1.2)) =
        hookContentMonomial R μ c.1 := by
      rw [hookContentMonomial_eq, hookContentMonomial_eq]
      change MvPowerSeries.rename (negEmb : ℤ → ℤ) _ = _; rw [MvPowerSeries.rename_monomial, hexp]
    have hmul1 : (1 - hookContentMonomial R μ c.1) *
        Φ (hookContentFactor R μD (N - c.1.1, N - c.1.2)) = 1 := by
      rw [← hmon, ← map_one Φ, ← map_sub, ← map_mul,
        one_sub_hookContentMonomial_mul_hookContentFactor, map_one]
    have hmul2 : hookContentFactor R μ c.1 * (1 - hookContentMonomial R μ c.1) = 1 := by
      rw [mul_comm, one_sub_hookContentMonomial_mul_hookContentFactor]
    change Φ (hookContentFactor R μD (N - c.1.1, N - c.1.2)) = hookContentFactor R μ c.1
    calc Φ (hookContentFactor R μD (N - c.1.1, N - c.1.2))
        = (hookContentFactor R μ c.1 * (1 - hookContentMonomial R μ c.1)) *
            Φ (hookContentFactor R μD (N - c.1.1, N - c.1.2)) := by rw [hmul2, one_mul]
      _ = hookContentFactor R μ c.1 *
            ((1 - hookContentMonomial R μ c.1) *
              Φ (hookContentFactor R μD (N - c.1.1, N - c.1.2))) := by rw [mul_assoc]
      _ = hookContentFactor R μ c.1 := by rw [hmul1, mul_one]
  rw [← hprod]; exact hΦ_rpp.congr_fun fun n ↦ (hterm n).symm

/-- Multipliability of the multivariable external hook factors `hookContentFactor R μ x.1` over
all external cells `x : ExternalCell μ`. -/
theorem multipliable_extHookContentFactor (R : Type*) [CommRing R] [TopologicalSpace R]
    (μ : YoungDiagram) :
    Multipliable (fun x : ExternalCell μ ↦ hookContentFactor R μ x.1) :=
  multipliable_of_finite_order _ (finite_order_extHookContentFactor R μ)

/-- Unrestricted multivariable content generating series of skew plane partitions of shape `μ`,
obtained by taking the `N → ∞` coefficientwise limit of the box-duality identity. -/
theorem hasSum_sppContentExp_eq_tprod_hookContentFactor (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] (μ : YoungDiagram) :
    HasSum (fun n : SkewPlanePartition μ ↦ MvPowerSeries.monomial (sppContentExp n) (1 : R))
      (∏' x : ExternalCell μ, hookContentFactor R μ x.1) := by
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro e
  set M := e.degree; let N : ℕ := max (μ.colLen 0) (μ.rowLen 0) + M
  have hvanish : ∀ n : SkewPlanePartition μ,
      n ∉ Set.range (Subtype.val : {n : SkewPlanePartition μ // n.SupportedInBox N} → _) →
        MvPowerSeries.coeff e (MvPowerSeries.monomial (sppContentExp n) (1 : R)) = 0 := by
    intro n hn; by_contra hne
    have heq : e = sppContentExp n := MvPowerSeries.eq_of_coeff_monomial_ne_zero hne
    exact hn ⟨⟨n, supportedInBox_of_size_le (by rw [← degree_sppContentExp, ← heq])⟩, rfl⟩
  rw [← Subtype.val_injective.hasSum_iff hvanish]
  have hcoeff_rhs : MvPowerSeries.coeff e (∏' x : ExternalCell μ, hookContentFactor R μ x.1) =
      MvPowerSeries.coeff e
        (∏ c ∈ (Finset.Icc 0 N ×ˢ Finset.Icc 0 N) \ μ.cells, hookContentFactor R μ c) := by
    rw [tprod_eq_formalProdLimit _ (finite_order_extHookContentFactor R μ),
      ← prod_extBoxFinset μ N (hookContentFactor R μ)]
    refine coeff_formalProdLimit_eq_of_superset _ (finite_order_extHookContentFactor R μ)
      (fun x hx ↦ ?_) le_rfl
    have h1 := degree_le_order_one_sub_invOfUnit (R := R)
      (contentExpOfFinset_ne_zero_of_nonempty (boxHook_nonempty μ x.1))
    rw [← hookContentMonomial_eq, ← hookContentFactor_eq] at h1
    exact mem_extBoxFinset_of_extHookLength_le (by
      simpa [degree_contentExpOfFinset, card_boxHook, boxHookLength_of_notMem x.2] using
        ENat.natCast_le_natCast.mp (le_trans h1 hx))
  rw [hcoeff_rhs]
  exact (MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff.mp
    (hasSum_sppInBox_contentExp_eq_prod_hookContentFactor R μ N (box_contains_diagram μ M))) e

/-- `tsum` form of `hasSum_sppContentExp_eq_tprod_hookContentFactor`. -/
theorem tsum_sppContentExp_eq_tprod_hookContentFactor (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] (μ : YoungDiagram) :
    (∑' n : SkewPlanePartition μ, MvPowerSeries.monomial (sppContentExp n) (1 : R)) =
      ∏' x : ExternalCell μ, hookContentFactor R μ x.1 :=
  (hasSum_sppContentExp_eq_tprod_hookContentFactor R μ).tsum_eq

private theorem hookLength_dualDiagram_eq {μ : YoungDiagram} {N : ℕ}
    (hN : ∀ c ∈ μ, c.1 ≤ N ∧ c.2 ≤ N) {c : ℕ × ℕ} (hc1 : c.1 ≤ N) (hc2 : c.2 ≤ N)
    (hcnot : c ∉ μ) :
    (dualDiagram μ N hN).hookLength (N - c.1, N - c.2) = extHookLength μ c := by
  have hd_mem : (N - c.1, N - c.2) ∈ dualDiagram μ N hN := by
    rw [mem_dualDiagram]; refine ⟨by omega, by omega, ?_⟩
    dsimp only; rw [Nat.sub_sub_self hc1, Nat.sub_sub_self hc2]; exact hcnot
  rw [← boxHookLength_of_mem hd_mem, ← card_boxHook, boxHook_of_mem hd_mem,
    internalHook_dualDiagram hN hc1 hc2,
    Finset.card_image_of_injOn (sub_pair_injOn_externalHook hc1 hc2),
    card_externalHook_of_notMem hcnot]

private theorem hasSum_sppInBox_X_pow_size_eq_prod_unrefinedHookFactor (R : Type*) [CommRing R]
    [TopologicalSpace R] (μ : YoungDiagram) (N : ℕ) (hN : ∀ c ∈ μ, c.1 ≤ N ∧ c.2 ≤ N) :
    HasSum (fun n : {n : SkewPlanePartition μ // n.SupportedInBox N} ↦
        (PowerSeries.X : PowerSeries R) ^ n.1.size)
      (∏ c ∈ (Finset.Icc 0 N ×ˢ Finset.Icc 0 N) \ μ.cells,
        unrefinedHookFactor R (extHookLength μ c) (extHookLength_pos μ c)) := by
  let μD := dualDiagram μ N hN
  have hrpp := hasSum_rpp_X_pow_size_eq_prod_unrefinedHookFactor R μD
  rw [← (sppInBoxEquivDualRpp μ N hN).hasSum_iff] at hrpp
  have hprod : ∏ d ∈ μD.cells.attach,
        unrefinedHookFactor R (μD.hookLength d.1) (YoungDiagram.hookLength_pos μD d.1) =
      ∏ c ∈ (Finset.Icc 0 N ×ˢ Finset.Icc 0 N) \ μ.cells,
        unrefinedHookFactor R (extHookLength μ c) (extHookLength_pos μ c) := by
    rw [← Finset.prod_coe_sort_eq_attach, ← (dualBoxCellsEquiv μ N hN).prod_comp,
      ← Finset.prod_coe_sort ((Finset.Icc 0 N ×ˢ Finset.Icc 0 N) \ μ.cells)]
    exact Finset.prod_congr rfl fun c _ ↦ unrefinedHookFactor_congr R _ _
      (hookLength_dualDiagram_eq hN (mem_box_sdiff_iff.mp c.2).1
        (mem_box_sdiff_iff.mp c.2).2.1 (mem_box_sdiff_iff.mp c.2).2.2)
  rw [hprod] at hrpp
  exact hrpp.congr_fun fun n ↦ by simp [Function.comp_apply, sppInBoxEquivDualRpp_size]

/-- Multipliability of the univariate external hook factors over `ExternalCell μ`. -/
theorem multipliable_extUnrefinedHookFactor (R : Type*) [CommRing R] [TopologicalSpace R]
    (μ : YoungDiagram) : Multipliable (fun x : ExternalCell μ ↦
      unrefinedHookFactor R (extHookLength μ x.1) (extHookLength_pos μ x.1)) :=
  multipliable_of_finite_order _ (finite_order_extUnrefinedHookFactor R μ)

/-- Univariate size generating series of skew plane partitions of shape `μ` in `PowerSeries R`. -/
theorem hasSum_spp_X_pow_size_eq_tprod_unrefinedHookFactor (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] (μ : YoungDiagram) :
    HasSum (fun n : SkewPlanePartition μ ↦ (PowerSeries.X : PowerSeries R) ^ n.size)
      (∏' x : ExternalCell μ,
        unrefinedHookFactor R (extHookLength μ x.1) (extHookLength_pos μ x.1)) := by
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro d
  set M := d.degree; let N : ℕ := max (μ.colLen 0) (μ.rowLen 0) + M
  have hvanish : ∀ n : SkewPlanePartition μ,
      n ∉ Set.range (Subtype.val : {n : SkewPlanePartition μ // n.SupportedInBox N} → _) →
        MvPowerSeries.coeff d ((PowerSeries.X : PowerSeries R) ^ n.size) = 0 := by
    intro n hn; by_contra hne; rw [PowerSeries.X_pow_eq] at hne
    have heq := congrArg Finsupp.degree (MvPowerSeries.eq_of_coeff_monomial_ne_zero hne)
    exact hn ⟨⟨n, supportedInBox_of_size_le (le_of_eq (by
      simpa [M, Finsupp.degree_single] using heq.symm))⟩, rfl⟩
  rw [← Subtype.val_injective.hasSum_iff hvanish]
  have hcoeff_rhs : MvPowerSeries.coeff d (∏' x : ExternalCell μ,
        unrefinedHookFactor R (extHookLength μ x.1) (extHookLength_pos μ x.1)) =
      MvPowerSeries.coeff d (∏ c ∈ (Finset.Icc 0 N ×ˢ Finset.Icc 0 N) \ μ.cells,
        unrefinedHookFactor R (extHookLength μ c) (extHookLength_pos μ c)) := by
    rw [tprod_eq_formalProdLimit _ (finite_order_extUnrefinedHookFactor R μ),
      ← prod_extBoxFinset μ N (fun c ↦
        unrefinedHookFactor R (extHookLength μ c) (extHookLength_pos μ c))]
    exact coeff_formalProdLimit_eq_of_superset _ (finite_order_extUnrefinedHookFactor R μ)
      (fun _ hx ↦ mem_extBoxFinset_of_extHookLength_le (extHookLength_le_of_order_unrefined R hx))
      le_rfl
  rw [hcoeff_rhs]
  exact (MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff.mp
    (hasSum_sppInBox_X_pow_size_eq_prod_unrefinedHookFactor R μ N (box_contains_diagram μ M))) d

/-- `tsum` form of `hasSum_spp_X_pow_size_eq_tprod_unrefinedHookFactor`. -/
theorem tsum_spp_X_pow_size_eq_tprod_unrefinedHookFactor (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] (μ : YoungDiagram) :
    (∑' n : SkewPlanePartition μ, (PowerSeries.X : PowerSeries R) ^ n.size) =
      ∏' x : ExternalCell μ,
        unrefinedHookFactor R (extHookLength μ x.1) (extHookLength_pos μ x.1) :=
  (hasSum_spp_X_pow_size_eq_tprod_unrefinedHookFactor R μ).tsum_eq

/-! ### Refined wall-crossing, Sagan specialization, and MacMahon reformulation -/

/-- Multipliability of the refined bivariate external hook factors over `ExternalCell μ`. -/
theorem multipliable_extRefinedHookFactor (R : Type*) [CommRing R] [TopologicalSpace R]
    (μ : YoungDiagram) : Multipliable (fun x : ExternalCell μ ↦
      refinedHookFactor R (extArmLength μ x.1) (extLegLength μ x.1)) :=
  multipliable_of_finite_order _ (finite_order_extRefinedHookFactor R μ)

/-- Refined wall-crossing product identity for any Young diagram `μ`, deduced from Bessenrodt's
hook-type-preserving bijection `bessenrodtEquiv μ`. -/
theorem thm_intro_wallcross (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (μ : YoungDiagram) :
    (∏' x : ExternalCell μ, refinedHookFactor R (extArmLength μ x.1) (extLegLength μ x.1)) =
    (∏' x : ExternalCell ⊥, refinedHookFactor R (extArmLength ⊥ x.1) (extLegLength ⊥ x.1)) *
    (∏ c ∈ μ.cells, refinedHookFactor R (μ.armLength c) (μ.legLength c)) := by
  let g₁ : ExternalCell ⊥ → MvPowerSeries (Fin 2) R :=
    fun x ↦ refinedHookFactor R (extArmLength ⊥ x.1) (extLegLength ⊥ x.1)
  let g₂ : InternalCell μ → MvPowerSeries (Fin 2) R :=
    fun y ↦ refinedHookFactor R (μ.armLength y.1) (μ.legLength y.1)
  have hcongr : (fun x : ExternalCell μ ↦
        refinedHookFactor R (extArmLength μ x.1) (extLegLength μ x.1)) =
      fun x : ExternalCell μ ↦ Sum.elim g₁ g₂ (bessenrodtEquiv μ x) := by
    funext x; have hht := bessenrodtEquiv_hookType μ x
    rcases h : bessenrodtEquiv μ x with z | y <;> rw [h] at hht
    · have h1 : extArmLength ⊥ z.1 = extArmLength μ x.1 := congrArg Prod.fst hht
      have h2 : extLegLength ⊥ z.1 = extLegLength μ x.1 := congrArg Prod.snd hht
      dsimp only [Sum.elim_inl, g₁]; rw [h1, h2]
    · have h1 : μ.armLength y.1 = extArmLength μ x.1 := congrArg Prod.fst hht
      have h2 : μ.legLength y.1 = extLegLength μ x.1 := congrArg Prod.snd hht
      dsimp only [Sum.elim_inr, g₂]; rw [h1, h2]
  rw [hcongr, (bessenrodtEquiv μ).tprod_eq (Sum.elim g₁ g₂), tprod_sum_of_finite_order
    (finite_order_extRefinedHookFactor R ⊥) (fun _ ↦ Set.toFinite _), tprod_fintype g₂]
  exact congrArg _ (Finset.prod_coe_sort μ.cells fun c ↦
    refinedHookFactor R (μ.armLength c) (μ.legLength c))

/-- Ring homomorphism specializing both refined variables `x = X 0` and `y = X 1` in
`MvPowerSeries (Fin 2) R` to `q = PowerSeries.X` in `PowerSeries R`. -/
noncomputable def refinedToUnrefined (R : Type*) [CommRing R] :
    MvPowerSeries (Fin 2) R →+* PowerSeries R :=
  have : Filter.TendstoCofinite (fun _ : Fin 2 ↦ ()) :=
    Filter.tendstoCofinite_of_finite (fun _ : Fin 2 ↦ ())
  (MvPowerSeries.rename (R := R) (fun _ : Fin 2 ↦ ())).toRingHom

theorem refinedToUnrefined_def (R : Type*) [CommRing R] :
    refinedToUnrefined R =
      (have : Filter.TendstoCofinite (fun _ : Fin 2 ↦ ()) :=
         Filter.tendstoCofinite_of_finite (fun _ : Fin 2 ↦ ())
       (MvPowerSeries.rename (R := R) (fun _ : Fin 2 ↦ ())).toRingHom) := by rfl

@[simp]
theorem refinedToUnrefined_X (R : Type*) [CommRing R] (i : Fin 2) :
    refinedToUnrefined R (MvPowerSeries.X i) = PowerSeries.X := by
  have : Filter.TendstoCofinite (fun _ : Fin 2 ↦ ()) :=
    Filter.tendstoCofinite_of_finite (fun _ : Fin 2 ↦ ())
  rw [refinedToUnrefined_def]; exact MvPowerSeries.rename_X (fun _ : Fin 2 ↦ ()) i

@[simp]
theorem refinedToUnrefined_C (R : Type*) [CommRing R] (r : R) :
    refinedToUnrefined R (MvPowerSeries.C r) = PowerSeries.C r := by
  have : Filter.TendstoCofinite (fun _ : Fin 2 ↦ ()) :=
    Filter.tendstoCofinite_of_finite (fun _ : Fin 2 ↦ ())
  rw [refinedToUnrefined_def]; exact MvPowerSeries.rename_C (fun _ : Fin 2 ↦ ()) r

@[simp]
theorem refinedToUnrefined_refinedHookMonomial (R : Type*) [CommRing R] (a ℓ : ℕ) :
    refinedToUnrefined R (refinedHookMonomial R a ℓ) =
      (PowerSeries.X : PowerSeries R) ^ (a + ℓ + 1) := by
  change refinedToUnrefined R
    ((MvPowerSeries.X (0 : Fin 2)) ^ (a + 1) * (MvPowerSeries.X (1 : Fin 2)) ^ ℓ) = _
  rw [map_mul, map_pow, map_pow, refinedToUnrefined_X, refinedToUnrefined_X, ← pow_add]
  congr 1; omega

@[simp]
theorem refinedToUnrefined_refinedHookFactor (R : Type*) [CommRing R] (a ℓ : ℕ) :
    refinedToUnrefined R (refinedHookFactor R a ℓ) =
      unrefinedHookFactor R (a + ℓ + 1) (Nat.succ_pos (a + ℓ)) := by
  have h1 : (1 - (PowerSeries.X : PowerSeries R) ^ (a + ℓ + 1)) *
      refinedToUnrefined R (refinedHookFactor R a ℓ) = 1 := by
    rw [← refinedToUnrefined_refinedHookMonomial, ← map_one (refinedToUnrefined R),
      ← map_sub, ← map_mul, one_sub_refinedHookMonomial_mul_refinedHookFactor, map_one]
  have h2 := unrefinedHookFactor_mul_one_sub_X_pow R (Nat.succ_pos (a + ℓ))
  calc refinedToUnrefined R (refinedHookFactor R a ℓ)
      = (unrefinedHookFactor R (a + ℓ + 1) (Nat.succ_pos (a + ℓ)) *
          (1 - (PowerSeries.X : PowerSeries R) ^ (a + ℓ + 1))) *
        refinedToUnrefined R (refinedHookFactor R a ℓ) := by rw [h2, one_mul]
    _ = unrefinedHookFactor R (a + ℓ + 1) (Nat.succ_pos (a + ℓ)) *
        ((1 - (PowerSeries.X : PowerSeries R) ^ (a + ℓ + 1)) *
          refinedToUnrefined R (refinedHookFactor R a ℓ)) := by rw [mul_assoc]
    _ = unrefinedHookFactor R (a + ℓ + 1) (Nat.succ_pos (a + ℓ)) := by rw [h1, mul_one]

/-- Sagan's unrefined hook-length product identity for any Young diagram `μ`, proved by applying
the specialization homomorphism `refinedToUnrefined R` (`x ↦ q, y ↦ q`) to
`thm_intro_wallcross`. -/
theorem thm_sagan (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] (μ : YoungDiagram) :
    (∏' x : ExternalCell μ,
      unrefinedHookFactor R (extHookLength μ x.1) (extHookLength_pos μ x.1)) =
    (∏' x : ExternalCell ⊥,
      unrefinedHookFactor R (extHookLength ⊥ x.1) (extHookLength_pos ⊥ x.1)) *
    (∏ c ∈ μ.cells.attach,
      unrefinedHookFactor R (μ.hookLength c.1) (YoungDiagram.hookLength_pos μ c.1)) := by
  have : Filter.TendstoCofinite (fun _ : Fin 2 ↦ ()) :=
    Filter.tendstoCofinite_of_finite (fun _ : Fin 2 ↦ ())
  have hspec := congrArg (refinedToUnrefined R) (thm_intro_wallcross R μ)
  rw [map_mul, map_prod] at hspec
  have h_ext : ∀ ν : YoungDiagram, refinedToUnrefined R
        (∏' x : ExternalCell ν, refinedHookFactor R (extArmLength ν x.1) (extLegLength ν x.1)) =
      ∏' x : ExternalCell ν,
        unrefinedHookFactor R (extHookLength ν x.1) (extHookLength_pos ν x.1) := fun ν ↦ by
    rw [refinedToUnrefined_def]
    change MvPowerSeries.rename (fun _ : Fin 2 ↦ ()) _ = _
    rw [rename_tprod_of_finite_order (fun _ : Fin 2 ↦ ()) _
      (finite_order_extRefinedHookFactor R ν)]
    refine tprod_congr fun x ↦ ?_
    change refinedToUnrefined R _ = _; rw [refinedToUnrefined_refinedHookFactor]
    exact unrefinedHookFactor_congr R _ _ (extHookLength_def ν x.1).symm
  have hR2 : ∏ c ∈ μ.cells, refinedToUnrefined R
        (refinedHookFactor R (μ.armLength c) (μ.legLength c)) =
      ∏ c ∈ μ.cells.attach,
        unrefinedHookFactor R (μ.hookLength c.1) (YoungDiagram.hookLength_pos μ c.1) := by
    rw [← Finset.prod_attach μ.cells]; refine Finset.prod_congr rfl fun c _ ↦ ?_
    rw [refinedToUnrefined_refinedHookFactor]
    exact unrefinedHookFactor_congr R _ _ (YoungDiagram.hookLength_def μ c.1).symm
  rwa [h_ext μ, h_ext ⊥, hR2] at hspec

private def antiDiagFiberEquiv (n : ℕ) : {c : ℕ × ℕ // c.1 + c.2 = n} ≃ Fin (n + 1) where
  toFun c := ⟨c.1.1, by have := c.2; omega⟩
  invFun k := ⟨(k.1, n - k.1), by dsimp only; omega⟩
  left_inv c := Subtype.ext (Prod.ext rfl (by have := c.2; dsimp only; omega))
  right_inv _ := Fin.ext rfl

private instance instFintypeAntiDiagFiber (n : ℕ) : Fintype {c : ℕ × ℕ // c.1 + c.2 = n} :=
  Fintype.ofEquiv (Fin (n + 1)) (antiDiagFiberEquiv n).symm

/-- Reformulation of the empty-diagram external hook product as the MacMahon generating series
`∏' n : ℕ, (1 - q^{n + 1})^{-(n + 1)}`. -/
theorem tprod_bot_unrefinedHookFactor_eq_macMahon (R : Type*) [CommRing R]
    [TopologicalSpace R] [T2Space R] :
    (∏' x : ExternalCell ⊥,
      unrefinedHookFactor R (extHookLength ⊥ x.1) (extHookLength_pos ⊥ x.1)) =
    ∏' n : ℕ, unrefinedHookFactor R (n + 1) (Nat.succ_pos n) ^ (n + 1) := by
  let e : ExternalCell (⊥ : YoungDiagram) ≃ Σ n : ℕ, {c : ℕ × ℕ // c.1 + c.2 = n} :=
    externalCellBotEquiv.trans (Equiv.sigmaFiberEquiv (fun c : ℕ × ℕ ↦ c.1 + c.2)).symm
  let g : (Σ n : ℕ, {c : ℕ × ℕ // c.1 + c.2 = n}) → PowerSeries R :=
    fun p ↦ unrefinedHookFactor R (extHookLength ⊥ p.2.1) (extHookLength_pos ⊥ p.2.1)
  have hg_eq : ∀ x : ExternalCell ⊥,
      unrefinedHookFactor R (extHookLength ⊥ x.1) (extHookLength_pos ⊥ x.1) = g (e x) :=
    fun _ ↦ rfl
  have hg_ord : ∀ M : ℕ, {p : Σ n : ℕ, {c : ℕ × ℕ // c.1 + c.2 = n} |
      MvPowerSeries.order (1 - g p) ≤ M}.Finite := fun M ↦
    ((finite_order_extUnrefinedHookFactor R ⊥ M).image e).subset fun p hp ↦
      ⟨e.symm p, hp, e.apply_symm_apply p⟩
  rw [tprod_congr hg_eq, e.tprod_eq g, tprod_sigma_fintype_of_finite_order g hg_ord]
  refine tprod_congr fun n ↦ ?_
  have hcard : Fintype.card {c : ℕ × ℕ // c.1 + c.2 = n} = n + 1 := by
    rw [Fintype.card_congr (antiDiagFiberEquiv n), Fintype.card_fin]
  have hconst : ∀ c : {c : ℕ × ℕ // c.1 + c.2 = n},
      g ⟨n, c⟩ = unrefinedHookFactor R (n + 1) (Nat.succ_pos n) := fun c ↦ by
    dsimp only [g]; refine unrefinedHookFactor_congr R _ _ ?_
    have hc : c.1.1 + c.1.2 = n := c.2
    rw [extHookLength_def, extArmLength_eq, extLegLength_eq, YoungDiagram.rowLen_bot,
      YoungDiagram.colLen_bot]; omega
  simp [hconst, Finset.prod_const, Finset.card_univ, hcard]

/-! ### Plethystic uniqueness, hook-to-strip products, and global wall-crossing -/

/-- Squarefree grid exponent vector `∑_{□ ∈ T} e_□` of a finite set of cells `T`. -/
noncomputable def boxSetExp (T : Finset (ℕ × ℕ)) : (ℕ × ℕ) →₀ ℕ := ∑ c ∈ T, Finsupp.single c 1

theorem boxSetExp_def (T : Finset (ℕ × ℕ)) : boxSetExp T = ∑ c ∈ T, Finsupp.single c 1 := by rfl

@[simp]
theorem boxSetExp_apply (T : Finset (ℕ × ℕ)) (c : ℕ × ℕ) :
    boxSetExp T c = if c ∈ T then 1 else 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [boxSetExp_def]
  | insert a s ha ih =>
    rw [boxSetExp_def, Finset.sum_insert ha, Finsupp.add_apply, ← boxSetExp_def, ih,
      Finsupp.single_apply]
    by_cases hca : c = a
    · subst hca; simp [ha]
    · simp [hca, Ne.symm hca]

theorem boxSetExp_injective : Function.Injective boxSetExp := fun T₁ T₂ h ↦ by
  ext c; have hc := DFunLike.congr_fun h c; simp only [boxSetExp_apply] at hc
  by_cases h1 : c ∈ T₁ <;> by_cases h2 : c ∈ T₂ <;> simp_all

theorem mapDomain_cellContent_boxSetExp (T : Finset (ℕ × ℕ)) :
    (boxSetExp T).mapDomain cellContent = contentExpOfFinset T := by
  rw [boxSetExp_def, contentExpOfFinset_eq_sum, mapDomain_finset_sum]
  exact Finset.sum_congr rfl fun c _ ↦ Finsupp.mapDomain_single

private theorem boxSetExp_ne_zero_of_nonempty {T : Finset (ℕ × ℕ)} (hT : T.Nonempty) :
    boxSetExp T ≠ 0 := by
  obtain ⟨c, hc⟩ := hT; intro h
  have hc0 := DFunLike.congr_fun h c; simp [boxSetExp_apply, hc] at hc0

private theorem boxSetExp_le_iff_subset (T U : Finset (ℕ × ℕ)) :
    boxSetExp T ≤ boxSetExp U ↔ T ⊆ U := by
  rw [Finsupp.le_def]; constructor
  · intro h c hc; have hc' := h c; simp only [boxSetExp_apply, hc, ↓reduceIte] at hc'
    by_contra hnot; simp [hnot] at hc'
  · intro h c; simp only [boxSetExp_apply]; split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h h1) h2
    · exact Nat.zero_le _
    · exact le_rfl

/-- Two finite collections `S, S'` of finite subsets of `ℕ × ℕ` have equal multivariable monomial
sums `∑_{T ∈ S} q_T = ∑_{T' ∈ S'} q_{T'}` over a nontrivial commutative ring iff `S = S'`. -/
theorem sum_gridMonomial_eq_iff (R : Type*) [CommRing R] [Nontrivial R]
    (S S' : Finset (Finset (ℕ × ℕ))) :
    ∑ T ∈ S, gridMonomial R (boxSetExp T) =
      ∑ T' ∈ S', gridMonomial R (boxSetExp T') ↔ S = S' := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  ext U; have hcoeff := congrArg (MvPowerSeries.coeff (boxSetExp U)) h
  have heval : ∀ A : Finset (Finset (ℕ × ℕ)),
      MvPowerSeries.coeff (boxSetExp U) (∑ T ∈ A, gridMonomial R (boxSetExp T)) =
        if U ∈ A then (1 : R) else 0 := fun A ↦ by
    classical
    rw [map_sum, Finset.sum_congr rfl fun T _ ↦ show
      MvPowerSeries.coeff (boxSetExp U) (gridMonomial R (boxSetExp T)) =
        if U = T then (1 : R) else 0 by
          change MvPowerSeries.coeff (boxSetExp U) (MvPowerSeries.monomial (boxSetExp T) 1) = _
          rw [MvPowerSeries.coeff_monomial]; simp [boxSetExp_injective.eq_iff],
      Finset.sum_ite_eq]
  rw [heval S, heval S'] at hcoeff
  by_cases h1 : U ∈ S <;> by_cases h2 : U ∈ S' <;> simp_all

private theorem constantCoeff_prod_one_sub_gridMonomial (R : Type*) [CommRing R]
    {D : Finset (Finset (ℕ × ℕ))} (hD : ∀ T ∈ D, T.Nonempty) :
    MvPowerSeries.coeff 0 (∏ T ∈ D, (1 - gridMonomial R (boxSetExp T))) = 1 := by
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod]
  refine Finset.prod_eq_one fun T hT ↦ ?_
  rw [map_sub, map_one, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  change (1 : R) - MvPowerSeries.coeff 0 (MvPowerSeries.monomial (boxSetExp T) 1) = 1
  rw [MvPowerSeries.coeff_monomial_ne (boxSetExp_ne_zero_of_nonempty (hD T hT)).symm, sub_zero]

private theorem coeff_boxSetExp_prod_one_sub_of_min_card (R : Type*) [CommRing R]
    {U : Finset (ℕ × ℕ)} (hU : U.Nonempty) {D : Finset (Finset (ℕ × ℕ))}
    (hD : ∀ T ∈ D, U.card ≤ T.card) :
    MvPowerSeries.coeff (boxSetExp U) (∏ T ∈ D, (1 - gridMonomial R (boxSetExp T))) =
      if U ∈ D then (-1 : R) else 0 := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, ↓reduceIte]
    exact MvPowerSeries.coeff_monomial_ne (boxSetExp_ne_zero_of_nonempty hU) 1
  | insert T D hTD ih =>
    have hD_sub : ∀ V ∈ D, U.card ≤ V.card := fun V hV ↦ hD V (Finset.mem_insert_of_mem hV)
    have hD_ne : ∀ V ∈ D, V.Nonempty := fun V hV ↦ by
      have := Finset.card_pos.mpr hU; have := hD_sub V hV; exact Finset.card_pos.mp (by omega)
    let P : MvPowerSeries (ℕ × ℕ) R := ∏ V ∈ D, (1 - gridMonomial R (boxSetExp V))
    have hprod : ∏ V ∈ insert T D, (1 - gridMonomial R (boxSetExp V)) =
        P - MvPowerSeries.monomial (boxSetExp T) (1 : R) * P := by
      rw [Finset.prod_insert hTD]
      change (1 - MvPowerSeries.monomial (boxSetExp T) (1 : R)) * P = _; ring
    rw [hprod, map_sub, ih hD_sub, MvPowerSeries.coeff_monomial_mul]
    by_cases hTU : T = U
    · subst hTU
      simp only [le_rfl, ↓reduceIte, tsub_self, one_mul, hTD, Finset.mem_insert_self, zero_sub]
      rw [constantCoeff_prod_one_sub_gridMonomial R hD_ne]
    · have hnot_le : ¬(boxSetExp T ≤ boxSetExp U) := fun hle ↦
        hTU (Finset.eq_of_subset_of_card_le ((boxSetExp_le_iff_subset T U).mp hle)
          (hD T (Finset.mem_insert_self T D)))
      have hmem : (U ∈ insert T D) ↔ U ∈ D :=
        ⟨fun h ↦ (Finset.mem_insert.mp h).resolve_left (Ne.symm hTU), Finset.mem_insert_of_mem⟩
      simp [hnot_le, hmem]

/-- Plethystic-product uniqueness: for finite collections `S, S'` of nonempty finite subsets of
`ℕ × ℕ` over a nontrivial commutative ring, `∏_{T ∈ S} (1 - q_T)⁻¹ = ∏_{T' ∈ S'} (1 - q_{T'})⁻¹`
holds if and only if `S = S'`. -/
theorem prod_invOfUnit_gridMonomial_eq_iff (R : Type*) [CommRing R] [Nontrivial R]
    {S S' : Finset (Finset (ℕ × ℕ))} (hS : ∀ T ∈ S, T.Nonempty) (hS' : ∀ T' ∈ S', T'.Nonempty) :
    ∏ T ∈ S, (1 - gridMonomial R (boxSetExp T)).invOfUnit 1 =
      ∏ T' ∈ S', (1 - gridMonomial R (boxSetExp T')).invOfUnit 1 ↔ S = S' := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  classical
  have hunit_mul : ∀ A : Finset (Finset (ℕ × ℕ)), (∀ T ∈ A, T.Nonempty) →
      (∏ T ∈ A, (1 - gridMonomial R (boxSetExp T))) *
        (∏ T ∈ A, (1 - gridMonomial R (boxSetExp T)).invOfUnit 1) = 1 := fun A hA ↦ by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun T hT ↦ MvPowerSeries.mul_invOfUnit _ 1 ?_
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, MvPowerSeries.coeff_one]
    change (if (0 : (ℕ × ℕ) →₀ ℕ) = 0 then (1 : R) else 0) -
      MvPowerSeries.coeff 0 (MvPowerSeries.monomial (boxSetExp T) 1) = 1
    simp [MvPowerSeries.coeff_monomial_ne (boxSetExp_ne_zero_of_nonempty (hA T hT)).symm]
  have hprod_eq : ∏ T ∈ S, (1 - gridMonomial R (boxSetExp T)) =
      ∏ T' ∈ S', (1 - gridMonomial R (boxSetExp T')) := by
    calc ∏ T ∈ S, (1 - gridMonomial R (boxSetExp T))
        = (∏ T ∈ S, (1 - gridMonomial R (boxSetExp T))) *
            ((∏ T' ∈ S', (1 - gridMonomial R (boxSetExp T'))) *
              (∏ T' ∈ S', (1 - gridMonomial R (boxSetExp T')).invOfUnit 1)) := by
          rw [hunit_mul S' hS', mul_one]
      _ = (∏ T' ∈ S', (1 - gridMonomial R (boxSetExp T'))) *
            ((∏ T ∈ S, (1 - gridMonomial R (boxSetExp T))) *
              (∏ T ∈ S, (1 - gridMonomial R (boxSetExp T)).invOfUnit 1)) := by rw [← h]; ring
      _ = ∏ T' ∈ S', (1 - gridMonomial R (boxSetExp T')) := by rw [hunit_mul S hS, mul_one]
  let I := S ∩ S'; let D₁ := S \ S'; let D₂ := S' \ S
  have hAI := hunit_mul I fun T hT ↦ hS T (Finset.mem_inter.mp hT).1
  have hS_split : ∏ T ∈ S, (1 - gridMonomial R (boxSetExp T)) =
      (∏ T ∈ D₁, (1 - gridMonomial R (boxSetExp T))) *
        (∏ T ∈ I, (1 - gridMonomial R (boxSetExp T))) := by
    rw [show D₁ = S \ I by ext T; simp [I, D₁]]
    exact (Finset.prod_sdiff Finset.inter_subset_left).symm
  have hS'_split : ∏ T ∈ S', (1 - gridMonomial R (boxSetExp T)) =
      (∏ T ∈ D₂, (1 - gridMonomial R (boxSetExp T))) *
        (∏ T ∈ I, (1 - gridMonomial R (boxSetExp T))) := by
    rw [show D₂ = S' \ I by ext T; simp [I, D₂]]
    exact (Finset.prod_sdiff Finset.inter_subset_right).symm
  have hD_eq : ∏ T ∈ D₁, (1 - gridMonomial R (boxSetExp T)) =
      ∏ T ∈ D₂, (1 - gridMonomial R (boxSetExp T)) := by
    calc ∏ T ∈ D₁, (1 - gridMonomial R (boxSetExp T))
        = (∏ T ∈ D₁, (1 - gridMonomial R (boxSetExp T))) *
            ((∏ T ∈ I, (1 - gridMonomial R (boxSetExp T))) *
              (∏ T ∈ I, (1 - gridMonomial R (boxSetExp T)).invOfUnit 1)) := by rw [hAI, mul_one]
      _ = (∏ T ∈ S', (1 - gridMonomial R (boxSetExp T))) *
            (∏ T ∈ I, (1 - gridMonomial R (boxSetExp T)).invOfUnit 1) := by
          rw [← mul_assoc, ← hS_split, hprod_eq]
      _ = ∏ T ∈ D₂, (1 - gridMonomial R (boxSetExp T)) := by
          rw [hS'_split, mul_assoc, hAI, mul_one]
  by_contra hne
  have hsymm_ne : (D₁ ∪ D₂).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp; apply hne; ext T
    have hnot : T ∉ D₁ ∪ D₂ := hemp ▸ Finset.notMem_empty T
    simp only [Finset.mem_union, D₁, D₂, Finset.mem_sdiff] at hnot; tauto
  obtain ⟨U, hU_mem, hU_min⟩ := Finset.exists_min_image (D₁ ∪ D₂) Finset.card hsymm_ne
  have hU_ne : U.Nonempty := (Finset.mem_union.mp hU_mem).elim
    (fun h1 ↦ hS U (Finset.mem_sdiff.mp h1).1) (fun h2 ↦ hS' U (Finset.mem_sdiff.mp h2).1)
  have hcoeff := congrArg (MvPowerSeries.coeff (boxSetExp U)) hD_eq
  rw [coeff_boxSetExp_prod_one_sub_of_min_card R hU_ne
      (fun T hT ↦ hU_min T (Finset.mem_union_left _ hT)),
    coeff_boxSetExp_prod_one_sub_of_min_card R hU_ne
      (fun T hT ↦ hU_min T (Finset.mem_union_right _ hT))] at hcoeff
  rcases Finset.mem_union.mp hU_mem with h1 | h2
  · have hnot2 : U ∉ D₂ := fun h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    simp only [h1, hnot2, ↓reduceIte] at hcoeff
    exact one_ne_zero (neg_eq_zero.mp hcoeff)
  · have hnot1 : U ∉ D₁ := fun h1 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
    simp only [hnot1, h2, ↓reduceIte] at hcoeff
    exact one_ne_zero (neg_eq_zero.mp hcoeff.symm)

private theorem injOn_cellContent_boxHook (μ : YoungDiagram) (c : ℕ × ℕ) :
    Set.InjOn cellContent (boxHook μ c : Set (ℕ × ℕ)) := by
  rintro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
  rw [Finset.mem_coe] at h1 h2; simp only [cellContent_mk] at heq
  by_cases hc : c ∈ μ
  · rw [boxHook_of_mem hc, mem_internalHook] at h1 h2
    rcases h1.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2.2 with ⟨_, _⟩ | ⟨_, _⟩ <;>
      exact Prod.ext (by omega) (by omega)
  · rw [boxHook_of_notMem hc, mem_externalHook] at h1 h2
    rcases h1.2 with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2.2 with ⟨_, _⟩ | ⟨_, _⟩ <;>
      exact Prod.ext (by omega) (by omega)

private theorem contentExpOfFinset_boxHook_eq (μ : YoungDiagram) (c : ℕ × ℕ) :
    contentExpOfFinset (boxHook μ c) = ∑ k ∈ contentSet (boxHook μ c), Finsupp.single k 1 := by
  rw [contentSet_def, Finset.sum_image (injOn_cellContent_boxHook μ c), contentExpOfFinset_eq_sum]

private theorem hookContentFactor_congr_contentSet (R : Type*) [CommRing R]
    {μ₁ μ₂ : YoungDiagram} {c₁ c₂ : ℕ × ℕ}
    (h : contentSet (boxHook μ₁ c₁) = contentSet (boxHook μ₂ c₂)) :
    hookContentFactor R μ₁ c₁ = hookContentFactor R μ₂ c₂ := by
  rw [hookContentFactor_eq, hookContentFactor_eq, hookContentMonomial_eq, hookContentMonomial_eq,
    contentExpOfFinset_boxHook_eq, contentExpOfFinset_boxHook_eq, h]

/-- Content-specialized hook-to-strip product identity: for all `d, ℓ : ℤ`, the finite product of
`hookContentFactor` over `InternalHookPair d ℓ` equals that over `ExternalHookPair (d - ℓ) ℓ`. -/
theorem cor_hook_strip (R : Type*) [CommRing R] (d ℓ : ℤ) :
    (∏ p : InternalHookPair d ℓ, hookContentFactor R p.1.1 p.1.2) =
    (∏ q : ExternalHookPair (d - ℓ) ℓ, hookContentFactor R q.1.1 q.1.2) := by
  rw [← (hookToStripEquivUncond d ℓ).prod_comp]
  exact Finset.prod_congr rfl fun p _ ↦
    (hookContentFactor_congr_contentSet R (hookToStripEquivUncond_contentSet d ℓ p)).symm

/-- Refined hook-to-strip product identity for `0 < ℓ ≤ d`: the finite product of
`refinedHookFactor` over `InternalHookPair d ℓ` equals that over `ExternalHookPair (d - ℓ) ℓ`. -/
theorem cor_hook_strip_refined (R : Type*) [CommRing R] {d ℓ : ℤ} (hℓ : 0 < ℓ) (hd : ℓ ≤ d) :
    (∏ p : InternalHookPair d ℓ,
      refinedHookFactor R (boxArmLength p.1.1 p.1.2) (boxLegLength p.1.1 p.1.2)) =
    (∏ q : ExternalHookPair (d - ℓ) ℓ,
      refinedHookFactor R (boxArmLength q.1.1 q.1.2) (boxLegLength q.1.1 q.1.2)) := by
  rw [← (hookToStripEquiv hℓ hd).prod_comp]
  exact Finset.prod_congr rfl fun p _ ↦ by
    rw [hookToStripEquiv_boxArmLength hℓ hd p, hookToStripEquiv_boxLegLength hℓ hd p]

/-- Unconditional form of `cor_hook_strip_refined` valid for all integers `d, ℓ : ℤ`. -/
theorem cor_hook_strip_refined_uncond (R : Type*) [CommRing R] (d ℓ : ℤ) :
    (∏ p : InternalHookPair d ℓ,
      refinedHookFactor R (boxArmLength p.1.1 p.1.2) (boxLegLength p.1.1 p.1.2)) =
    (∏ q : ExternalHookPair (d - ℓ) ℓ,
      refinedHookFactor R (boxArmLength q.1.1 q.1.2) (boxLegLength q.1.1 q.1.2)) := by
  rw [← (hookToStripEquivUncond d ℓ).prod_comp]
  exact Finset.prod_congr rfl fun p _ ↦ by
    rw [hookToStripEquivUncond_boxArmLength d ℓ p, hookToStripEquivUncond_boxLegLength d ℓ p]

private theorem finite_order_sigma_pnat_refined (R : Type*) [CommRing R]
    (α : ℕ+ → Type*) [∀ ℓ, Finite (α ℓ)] (p : ∀ ℓ, α ℓ → YoungDiagram × (ℕ × ℕ))
    (hp : ∀ ℓ (a : α ℓ), boxArmLength (p ℓ a).1 (p ℓ a).2 +
      boxLegLength (p ℓ a).1 (p ℓ a).2 + 1 = (ℓ : ℕ)) (M : ℕ) :
    {x : Σ ℓ : ℕ+, α ℓ |
      (1 - refinedHookFactor R (boxArmLength (p x.1 x.2).1 (p x.1 x.2).2)
        (boxLegLength (p x.1 x.2).1 (p x.1 x.2).2)).order ≤ M}.Finite := by
  refine (finite_order_of_finite_degree (R := R)
    (fun x : Σ ℓ : ℕ+, α ℓ ↦
      Finsupp.single (0 : Fin 2) (boxArmLength (p x.1 x.2).1 (p x.1 x.2).2 + 1) +
        Finsupp.single (1 : Fin 2) (boxLegLength (p x.1 x.2).1 (p x.1 x.2).2))
    (fun x h ↦ by
      have h0 := DFunLike.congr_fun h 0
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Finsupp.coe_zero,
        Pi.zero_apply] at h0; omega)
    (fun K ↦ (finite_sigma_pnat_le K).subset fun x hx ↦ ?_) M).subset fun x hx ↦ ?_
  · change (Finsupp.single (0 : Fin 2) (boxArmLength (p x.1 x.2).1 (p x.1 x.2).2 + 1) +
      Finsupp.single (1 : Fin 2) (boxLegLength (p x.1 x.2).1 (p x.1 x.2).2)).degree ≤ K at hx
    rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at hx
    have hhl := hp x.1 x.2; change (x.1 : ℕ) ≤ K; omega
  · simpa only [refinedHookFactor_eq, refinedHookMonomial_eq_monomial] using hx

private theorem finite_order_sigma_internalHookPair (R : Type*) [CommRing R]
    (f : ℕ+ → ℤ) (M : ℕ) :
    {x : Σ ℓ : ℕ+, InternalHookPair (f ℓ) (ℓ : ℤ) |
      (1 - refinedHookFactor R (boxArmLength x.2.1.1 x.2.1.2)
        (boxLegLength x.2.1.1 x.2.1.2)).order ≤ M}.Finite :=
  (finite_order_sigma_pnat_refined R (fun ℓ ↦ InternalHookPair (f ℓ) (ℓ : ℤ))
    (fun _ a ↦ a.1) (fun _ a ↦ by
      rw [boxArmLength_of_mem a.2.2.1, boxLegLength_of_mem a.2.2.1, ← YoungDiagram.hookLength_def]
      exact Int.ofNat_inj.mp a.2.2.2) M).subset fun _ hx ↦ hx

private theorem finite_order_sigma_externalHookPair (R : Type*) [CommRing R]
    (f : ℕ+ → ℤ) (M : ℕ) :
    {x : Σ ℓ : ℕ+, ExternalHookPair (f ℓ) (ℓ : ℤ) |
      (1 - refinedHookFactor R (boxArmLength x.2.1.1 x.2.1.2)
        (boxLegLength x.2.1.1 x.2.1.2)).order ≤ M}.Finite :=
  (finite_order_sigma_pnat_refined R (fun ℓ ↦ ExternalHookPair (f ℓ) (ℓ : ℤ))
    (fun _ a ↦ a.1) (fun _ a ↦ by
      rw [boxArmLength_of_notMem a.2.2.1, boxLegLength_of_notMem a.2.2.1, ← extHookLength_def]
      exact Int.ofNat_inj.mp a.2.2.2) M).subset fun _ hx ↦ hx

/-- Multipliability of the refined hook factors over `Σ ℓ : ℕ+, InternalHookPair (d + ℓ) ℓ`. -/
theorem multipliable_sigma_internalHookPair_add (R : Type*) [CommRing R] [TopologicalSpace R]
    (d : ℕ) :
    Multipliable (fun x : (Σ ℓ : ℕ+, InternalHookPair ((d : ℤ) + (ℓ : ℤ)) (ℓ : ℤ)) ↦
      refinedHookFactor R (boxArmLength x.2.1.1 x.2.1.2) (boxLegLength x.2.1.1 x.2.1.2)) :=
  multipliable_of_finite_order _
    (finite_order_sigma_internalHookPair R (fun ℓ ↦ (d : ℤ) + (ℓ : ℤ)))

/-- Multipliability of the refined hook factors over `Σ ℓ : ℕ+, InternalHookPair d ℓ`. -/
theorem multipliable_sigma_internalHookPair (R : Type*) [CommRing R] [TopologicalSpace R]
    (d : ℕ) :
    Multipliable (fun x : (Σ ℓ : ℕ+, InternalHookPair (d : ℤ) (ℓ : ℤ)) ↦
      refinedHookFactor R (boxArmLength x.2.1.1 x.2.1.2) (boxLegLength x.2.1.1 x.2.1.2)) :=
  multipliable_of_finite_order _ (finite_order_sigma_internalHookPair R (fun _ ↦ (d : ℤ)))

private def sigmaExternalHookPairEquiv (d : ℕ) :
    (Σ ℓ : ℕ+, ExternalHookPair (d : ℤ) (ℓ : ℤ)) ≃
      (Σ μ : YoungDiagramOfSize d, ExternalCell μ.1) where
  toFun x := ⟨⟨x.2.1.1, Int.ofNat_inj.mp x.2.2.1⟩, ⟨x.2.1.2, x.2.2.2.1⟩⟩
  invFun y := ⟨⟨extHookLength y.1.1 y.2.1, extHookLength_pos y.1.1 y.2.1⟩,
    ⟨(y.1.1, y.2.1), congrArg Nat.cast y.1.2, y.2.2, rfl⟩⟩
  left_inv := fun ⟨ℓ, ⟨⟨ν, c⟩, _, _, h3⟩⟩ ↦ by
    have hℓ : ℓ = ⟨extHookLength ν c, extHookLength_pos ν c⟩ := PNat.eq (Int.ofNat_inj.mp h3).symm
    subst hℓ; rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

private def sigmaInternalHookPairEquiv (d : ℕ) :
    (Σ ℓ : ℕ+, InternalHookPair (d : ℤ) (ℓ : ℤ)) ≃
      (Σ μ : YoungDiagramOfSize d, InternalCell μ.1) where
  toFun x := ⟨⟨x.2.1.1, Int.ofNat_inj.mp x.2.2.1⟩, ⟨x.2.1.2, x.2.2.2.1⟩⟩
  invFun y := ⟨⟨y.1.1.hookLength y.2.1, YoungDiagram.hookLength_pos y.1.1 y.2.1⟩,
    ⟨(y.1.1, y.2.1), congrArg Nat.cast y.1.2, y.2.2, rfl⟩⟩
  left_inv := fun ⟨ℓ, ⟨⟨ν, c⟩, _, _, h3⟩⟩ ↦ by
    have hℓ : ℓ = ⟨ν.hookLength c, YoungDiagram.hookLength_pos ν c⟩ :=
      PNat.eq (Int.ofNat_inj.mp h3).symm
    subst hℓ; rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl

private theorem tprod_sigma_internalHookPair_eq_prod (R : Type*) [CommRing R]
    [TopologicalSpace R] (d : ℕ) :
    (∏' x : (Σ ℓ : ℕ+, InternalHookPair (d : ℤ) (ℓ : ℤ)),
      refinedHookFactor R (boxArmLength x.2.1.1 x.2.1.2) (boxLegLength x.2.1.1 x.2.1.2)) =
    ∏ μ : YoungDiagramOfSize d, ∏ c ∈ μ.1.cells,
      refinedHookFactor R (μ.1.armLength c) (μ.1.legLength c) := by
  have h1 : (∏' x : (Σ ℓ : ℕ+, InternalHookPair (d : ℤ) (ℓ : ℤ)),
        refinedHookFactor R (boxArmLength x.2.1.1 x.2.1.2) (boxLegLength x.2.1.1 x.2.1.2)) =
      ∏' x : (Σ ℓ : ℕ+, InternalHookPair (d : ℤ) (ℓ : ℤ)),
        refinedHookFactor R ((sigmaInternalHookPairEquiv d x).1.1.armLength
          (sigmaInternalHookPairEquiv d x).2.1)
          ((sigmaInternalHookPairEquiv d x).1.1.legLength
            (sigmaInternalHookPairEquiv d x).2.1) := tprod_congr fun x ↦ by
    change refinedHookFactor R (boxArmLength x.2.1.1 x.2.1.2) (boxLegLength x.2.1.1 x.2.1.2) =
      refinedHookFactor R (x.2.1.1.armLength x.2.1.2) (x.2.1.1.legLength x.2.1.2)
    rw [boxArmLength_of_mem x.2.2.2.1, boxLegLength_of_mem x.2.2.2.1]
  refine h1.trans (((sigmaInternalHookPairEquiv d).tprod_eq
    (fun y : Σ μ : YoungDiagramOfSize d, InternalCell μ.1 ↦
      refinedHookFactor R (y.1.1.armLength y.2.1) (y.1.1.legLength y.2.1))).trans ?_)
  rw [tprod_fintype, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun μ _ ↦ Finset.prod_coe_sort μ.1.cells fun c ↦
    refinedHookFactor R (μ.1.armLength c) (μ.1.legLength c)

private theorem prod_externalHookPair_congr_d (R : Type*) [CommRing R] {d₁ d₂ ℓ : ℤ}
    (h : d₁ = d₂) :
    (∏ q : ExternalHookPair d₁ ℓ,
      refinedHookFactor R (boxArmLength q.1.1 q.1.2) (boxLegLength q.1.1 q.1.2)) =
    (∏ q : ExternalHookPair d₂ ℓ,
      refinedHookFactor R (boxArmLength q.1.1 q.1.2) (boxLegLength q.1.1 q.1.2)) := by
  subst h; rfl

/-- Global refined wall-crossing identity over all partitions of size `d`, combining the
hook-to-strip refined product corollary over all positive hook lengths `ℓ` with Bessenrodt's
wall-crossing identity on each `μ : YoungDiagramOfSize d`. -/
theorem prop_ultimate_wall_refined (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R]
    (d : ℕ) :
    (∏' x : (Σ ℓ : ℕ+, InternalHookPair ((d : ℤ) + (ℓ : ℤ)) (ℓ : ℤ)),
      refinedHookFactor R (boxArmLength x.2.1.1 x.2.1.2) (boxLegLength x.2.1.1 x.2.1.2)) =
    (∏' x : ExternalCell ⊥, refinedHookFactor R (extArmLength ⊥ x.1) (extLegLength ⊥ x.1)) ^
      (Fintype.card (YoungDiagramOfSize d)) *
    (∏' x : (Σ ℓ : ℕ+, InternalHookPair (d : ℤ) (ℓ : ℤ)),
      refinedHookFactor R (boxArmLength x.2.1.1 x.2.1.2) (boxLegLength x.2.1.1 x.2.1.2)) := by
  have hstep1 :
      (∏' x : (Σ ℓ : ℕ+, InternalHookPair ((d : ℤ) + (ℓ : ℤ)) (ℓ : ℤ)),
        refinedHookFactor R (boxArmLength x.2.1.1 x.2.1.2) (boxLegLength x.2.1.1 x.2.1.2)) =
      ∏' x : (Σ ℓ : ℕ+, ExternalHookPair (d : ℤ) (ℓ : ℤ)),
        refinedHookFactor R (boxArmLength x.2.1.1 x.2.1.2) (boxLegLength x.2.1.1 x.2.1.2) := by
    rw [tprod_sigma_fintype_of_finite_order _
        (finite_order_sigma_internalHookPair R (fun ℓ ↦ (d : ℤ) + (ℓ : ℤ))),
      tprod_sigma_fintype_of_finite_order _
        (finite_order_sigma_externalHookPair R (fun _ ↦ (d : ℤ)))]
    exact tprod_congr fun ℓ ↦ (cor_hook_strip_refined R (Int.natCast_pos.mpr ℓ.2)
      (by omega : (ℓ : ℤ) ≤ (d : ℤ) + (ℓ : ℤ))).trans
      (prod_externalHookPair_congr_d R (add_sub_cancel_right (d : ℤ) (ℓ : ℤ)))
  have hstep2 :
      (∏' x : (Σ ℓ : ℕ+, ExternalHookPair (d : ℤ) (ℓ : ℤ)),
        refinedHookFactor R (boxArmLength x.2.1.1 x.2.1.2) (boxLegLength x.2.1.1 x.2.1.2)) =
      ∏ μ : YoungDiagramOfSize d, ∏' c : ExternalCell μ.1,
        refinedHookFactor R (extArmLength μ.1 c.1) (extLegLength μ.1 c.1) := by
    have hcongr : (∏' x : (Σ ℓ : ℕ+, ExternalHookPair (d : ℤ) (ℓ : ℤ)),
          refinedHookFactor R (boxArmLength x.2.1.1 x.2.1.2) (boxLegLength x.2.1.1 x.2.1.2)) =
        ∏' x : (Σ ℓ : ℕ+, ExternalHookPair (d : ℤ) (ℓ : ℤ)),
          refinedHookFactor R (extArmLength (sigmaExternalHookPairEquiv d x).1.1
            (sigmaExternalHookPairEquiv d x).2.1)
            (extLegLength (sigmaExternalHookPairEquiv d x).1.1
              (sigmaExternalHookPairEquiv d x).2.1) := tprod_congr fun x ↦ by
      change refinedHookFactor R (boxArmLength x.2.1.1 x.2.1.2) (boxLegLength x.2.1.1 x.2.1.2) =
        refinedHookFactor R (extArmLength x.2.1.1 x.2.1.2) (extLegLength x.2.1.1 x.2.1.2)
      rw [boxArmLength_of_notMem x.2.2.2.1, boxLegLength_of_notMem x.2.2.2.1]
    exact hcongr.trans (((sigmaExternalHookPairEquiv d).tprod_eq
      (fun y : Σ μ : YoungDiagramOfSize d, ExternalCell μ.1 ↦
        refinedHookFactor R (extArmLength y.1.1 y.2.1) (extLegLength y.1.1 y.2.1))).trans
      (tprod_fintype_sigma_of_finite_order
        (α := YoungDiagramOfSize d) (σ := Fin 2) (R := R) (β := fun μ ↦ ExternalCell μ.1)
        (fun μ c ↦ refinedHookFactor R (extArmLength μ.1 c.1) (extLegLength μ.1 c.1))
        (fun μ ↦ finite_order_extRefinedHookFactor R μ.1)))
  have hstep3 :
      (∏ μ : YoungDiagramOfSize d, ∏' c : ExternalCell μ.1,
         refinedHookFactor R (extArmLength μ.1 c.1) (extLegLength μ.1 c.1)) =
      (∏' x : ExternalCell ⊥, refinedHookFactor R (extArmLength ⊥ x.1) (extLegLength ⊥ x.1)) ^
        (Fintype.card (YoungDiagramOfSize d)) *
      (∏ μ : YoungDiagramOfSize d, ∏ c ∈ μ.1.cells,
        refinedHookFactor R (μ.1.armLength c) (μ.1.legLength c)) :=
    (Fintype.prod_congr
      (fun μ : YoungDiagramOfSize d ↦ ∏' c : ExternalCell μ.1,
        refinedHookFactor R (extArmLength μ.1 c.1) (extLegLength μ.1 c.1))
      (fun μ : YoungDiagramOfSize d ↦
        (∏' x : ExternalCell ⊥, refinedHookFactor R (extArmLength ⊥ x.1) (extLegLength ⊥ x.1)) *
          ∏ c ∈ μ.1.cells, refinedHookFactor R (μ.1.armLength c) (μ.1.legLength c))
      (fun μ ↦ thm_intro_wallcross R μ.1)).trans
      (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ])
  exact hstep1.trans (hstep2.trans (hstep3.trans
    (congrArg _ (tprod_sigma_internalHookPair_eq_prod R d).symm)))

/-! ### Concrete sanity witnesses at shape `(1)` and size `d = 1` -/

/-- The single-box Young diagram `(1)`. -/
def box1 : YoungDiagram := YoungDiagram.ofRowLens [1] (by decide)

private theorem mem_box1_iff (c : ℕ × ℕ) : c ∈ box1 ↔ c = (0, 0) := by
  rcases c with ⟨i, j⟩; rw [box1, YoungDiagram.mem_ofRowLens]
  simp only [List.length_cons, List.length_nil]
  refine ⟨fun ⟨hi, hj⟩ ↦ ?_, fun h ↦ by cases h; exact ⟨by decide, by decide⟩⟩
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 0 := by simpa using hj
  rfl
private theorem box1_cells : box1.cells = {(0, 0)} := by
  ext c; rw [YoungDiagram.mem_cells, mem_box1_iff, Finset.mem_singleton]
private theorem box1_rowLen_zero : box1.rowLen 0 = 1 := by
  simpa [box1] using YoungDiagram.rowLen_ofRowLens (w := [1]) (hw := by decide) ⟨0, by decide⟩
private theorem box1_colLen_zero : box1.colLen 0 = 1 := by
  rw [YoungDiagram.colLen, Nat.find_eq_iff]
  refine ⟨by simp [YoungDiagram.mem_cells, mem_box1_iff], fun n hn ↦ ?_⟩
  obtain rfl : n = 0 := by omega
  simp [YoungDiagram.mem_cells, mem_box1_iff]
private theorem box1_armLength_zero : box1.armLength (0, 0) = 0 := by
  simp [YoungDiagram.armLength_def, box1_rowLen_zero]
private theorem box1_legLength_zero : box1.legLength (0, 0) = 0 := by
  simp [YoungDiagram.legLength_def, box1_colLen_zero]
private theorem box1_hookLength_zero : box1.hookLength (0, 0) = 1 := by
  simp [YoungDiagram.hookLength_def, box1_armLength_zero, box1_legLength_zero]
private theorem coeff_zero_unrefinedHookFactor_one :
    PowerSeries.coeff 0 (unrefinedHookFactor ℤ 1 (Nat.succ_pos 0)) = 1 := by
  have h0 := congrArg (PowerSeries.coeff 0)
    (by simpa [pow_one] using one_sub_X_pow_mul_unrefinedHookFactor ℤ (Nat.succ_pos 0))
  rwa [sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, sub_zero,
    PowerSeries.coeff_zero_eq_constantCoeff, map_one,
    ← PowerSeries.coeff_zero_eq_constantCoeff] at h0
private theorem coeff_one_unrefinedHookFactor_one :
    PowerSeries.coeff 1 (unrefinedHookFactor ℤ 1 (Nat.succ_pos 0)) = 1 := by
  have h1 := congrArg (PowerSeries.coeff 1)
    (by simpa [pow_one] using one_sub_X_pow_mul_unrefinedHookFactor ℤ (Nat.succ_pos 0))
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul, coeff_zero_unrefinedHookFactor_one,
    show PowerSeries.coeff 1 (1 : PowerSeries ℤ) = 0 by simp [PowerSeries.coeff_one]] at h1
  exact sub_eq_zero.mp h1

/-- Sanity witness for `thm_intro_wallcross` and `thm_sagan` on the single-box diagram `(1)`:
verifies the single-factor simplification on `box1` and checks that the linear `q^1` coefficient
over `ℤ` evaluates to `2` (reflecting the two external corner hooks at `(0, 1)` and `(1, 0)`). -/
theorem example_wallcross_box1 :
    (∏' x : ExternalCell box1,
        refinedHookFactor ℤ (extArmLength box1 x.1) (extLegLength box1 x.1)) =
      (∏' x : ExternalCell ⊥, refinedHookFactor ℤ (extArmLength ⊥ x.1) (extLegLength ⊥ x.1)) *
      refinedHookFactor ℤ 0 0 ∧
    (∏' x : ExternalCell box1,
        unrefinedHookFactor ℤ (extHookLength box1 x.1) (extHookLength_pos box1 x.1)) =
      (∏' x : ExternalCell ⊥,
        unrefinedHookFactor ℤ (extHookLength ⊥ x.1) (extHookLength_pos ⊥ x.1)) *
      unrefinedHookFactor ℤ 1 (Nat.succ_pos 0) ∧
    PowerSeries.coeff 1 (∏' x : ExternalCell box1,
      unrefinedHookFactor ℤ (extHookLength box1 x.1) (extHookLength_pos box1 x.1)) = 2 := by
  have hwc := thm_intro_wallcross ℤ box1
  rw [box1_cells, Finset.prod_singleton, box1_armLength_zero, box1_legLength_zero] at hwc
  have hsag := thm_sagan ℤ box1
  have hprod_att : ∏ c ∈ box1.cells.attach,
        unrefinedHookFactor ℤ (box1.hookLength c.1) (YoungDiagram.hookLength_pos box1 c.1) =
      unrefinedHookFactor ℤ 1 (Nat.succ_pos 0) := by
    rw [Finset.prod_attach box1.cells (fun c ↦
      unrefinedHookFactor ℤ (box1.hookLength c) (YoungDiagram.hookLength_pos box1 c)),
      box1_cells, Finset.prod_singleton]
    exact unrefinedHookFactor_congr ℤ _ _ box1_hookLength_zero
  rw [hprod_att] at hsag; refine ⟨hwc, hsag, ?_⟩
  let x0 : ExternalCell ⊥ := ⟨(0, 0), YoungDiagram.notMem_bot (0, 0)⟩
  have hc0_bot : PowerSeries.coeff 0 (∏' x : ExternalCell ⊥,
      unrefinedHookFactor ℤ (extHookLength ⊥ x.1) (extHookLength_pos ⊥ x.1)) = 1 := by
    change MvPowerSeries.coeff (Finsupp.single () 0) _ = 1
    rw [Finsupp.single_zero, tprod_eq_formalProdLimit _ (finite_order_extUnrefinedHookFactor ℤ ⊥),
      coeff_formalProdLimit_eq_of_superset _ (finite_order_extUnrefinedHookFactor ℤ ⊥)
        (M := 0) (T := ∅) (d := (0 : Unit →₀ ℕ))
        (fun x hx ↦ absurd (extHookLength_le_of_order_unrefined ℤ hx)
          (not_le.mpr (extHookLength_pos ⊥ x.1))) (by simp), Finset.prod_empty]; rfl
  have hc1_bot : PowerSeries.coeff 1 (∏' x : ExternalCell ⊥,
      unrefinedHookFactor ℤ (extHookLength ⊥ x.1) (extHookLength_pos ⊥ x.1)) = 1 := by
    change MvPowerSeries.coeff (Finsupp.single () 1) _ = 1
    rw [tprod_eq_formalProdLimit _ (finite_order_extUnrefinedHookFactor ℤ ⊥),
      coeff_formalProdLimit_eq_of_superset _ (finite_order_extUnrefinedHookFactor ℤ ⊥)
        (M := 1) (T := {x0}) (d := Finsupp.single () 1) (fun x hx ↦ by
          have hhl := extHookLength_le_of_order_unrefined ℤ hx
          rw [extHookLength_def, extArmLength_eq, extLegLength_eq, YoungDiagram.rowLen_bot,
            YoungDiagram.colLen_bot] at hhl
          exact Finset.mem_singleton.mpr (Subtype.ext (Prod.ext (by dsimp only [x0]; omega)
            (by dsimp only [x0]; omega)))) (by simp [Finsupp.degree_single]),
      Finset.prod_singleton]
    change PowerSeries.coeff 1 _ = 1
    rw [unrefinedHookFactor_congr ℤ _ (Nat.succ_pos 0)
      (by simp [x0, extHookLength_def, YoungDiagram.rowLen_bot, YoungDiagram.colLen_bot])]
    exact coeff_one_unrefinedHookFactor_one
  rw [hsag, PowerSeries.coeff_mul, show Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton, hc0_bot, hc1_bot,
    coeff_zero_unrefinedHookFactor_one, coeff_one_unrefinedHookFactor_one]; decide

private theorem unique_youngDiagramOfSize_one :
    ∀ μ : YoungDiagramOfSize 1, μ = ⟨box1, by simp [YoungDiagram.card, box1_cells]⟩ := by
  rintro ⟨μ, hμ⟩; apply Subtype.ext; ext c
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_box1_iff]; constructor
  · intro hc
    have h00 : (0, 0) ∈ μ := μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) hc
    by_contra hne
    have hsub : {(0, 0), c} ⊆ μ.cells := fun d hd ↦
      (Finset.mem_insert.mp hd).elim (fun h ↦ h ▸ h00)
        (fun hd' ↦ Finset.mem_singleton.mp hd' ▸ hc)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm hne)] at hcard; change 2 ≤ μ.card at hcard; omega
  · rintro rfl
    obtain ⟨d, hd⟩ := Finset.card_pos.mp (by change 0 < μ.card; omega : 0 < μ.cells.card)
    exact μ.up_left_mem (Nat.zero_le _) (Nat.zero_le _) hd

/-- Sanity witness for `prop_ultimate_wall_refined` at `d = 1`: verifies
`Fintype.card (YoungDiagramOfSize 1) = 1` and evaluates the finite `S_{1, ℓ}` factor explicitly to
`refinedHookFactor R 0 0`. -/
theorem example_ultimate_wall_d1 (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    Fintype.card (YoungDiagramOfSize 1) = 1 ∧
    (∏' x : (Σ ℓ : ℕ+, InternalHookPair (1 + (ℓ : ℤ)) (ℓ : ℤ)),
        refinedHookFactor R (boxArmLength x.2.1.1 x.2.1.2) (boxLegLength x.2.1.1 x.2.1.2)) =
      (∏' x : ExternalCell ⊥, refinedHookFactor R (extArmLength ⊥ x.1) (extLegLength ⊥ x.1)) *
      refinedHookFactor R 0 0 := by
  let y0 : YoungDiagramOfSize 1 := ⟨box1, by simp [YoungDiagram.card, box1_cells]⟩
  have hcard : Fintype.card (YoungDiagramOfSize 1) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨y0, unique_youngDiagramOfSize_one⟩
  have hprop := prop_ultimate_wall_refined R 1
  rw [tprod_sigma_internalHookPair_eq_prod, Nat.cast_one, hcard, pow_one] at hprop
  refine ⟨hcard, hprop.trans (congrArg _ ?_)⟩
  have huniv : (Finset.univ : Finset (YoungDiagramOfSize 1)) = {y0} := by
    ext μ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact unique_youngDiagramOfSize_one μ
  change ∏ μ ∈ (Finset.univ : Finset (YoungDiagramOfSize 1)),
    ∏ c ∈ μ.1.cells, refinedHookFactor R (μ.1.armLength c) (μ.1.legLength c) = _
  rw [huniv, Finset.prod_singleton]
  change ∏ c ∈ box1.cells, refinedHookFactor R (box1.armLength c) (box1.legLength c) = _
  rw [box1_cells, Finset.prod_singleton, box1_armLength_zero, box1_legLength_zero]

end Papers.arxiv_2603_29435
