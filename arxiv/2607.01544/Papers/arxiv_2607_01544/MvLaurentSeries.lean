module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Lau, Seewoo Lee, Ken Ono, "Formalized
   $q$-series: The Rogers-Ramanujan Identities and Beyond", arXiv:2607.01544,
   https://arxiv.org/abs/2607.01544. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.RingTheory.HahnSeries.Addition
public import Mathlib.RingTheory.HahnSeries.Basic
public import Mathlib.RingTheory.HahnSeries.Multiplication
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.Bases
public import Mathlib.Topology.Algebra.UniformFilterBasis
public import Mathlib.Topology.LocallyConstant.Basic
public import Papers.arxiv_2607_01544.StrongNonarchimedean

import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Multivariate Laurent Series via Total-Degree Hahn Series

Formalizes the multivariate Laurent series ring of Section 2.1.5 and Section 3.3 of Kenny Lau,
Seewoo Lee, and Ken Ono, *Formalized $q$-series: The Rogers--Ramanujan Identities and Beyond*
(`arXiv:2607.01544`).

## Main declarations

- `TotalDeg`, `TotalDeg.ofFinsupp`, `totalDeg`, `isPWO_totalDeg_iff`: exponent vectors `σ →₀ ℤ`
  with the total-degree strict partial order and characterization of PWO subsets.
- `MvLaurentSeries`, `degFilterSubgroup`, `degFilterBasis`, `instUniformSpaceMvLaurentSeries`,
  `instIsUniformAddGroupMvLaurentSeries`, `instStrongNonarchimedeanRingMvLaurentSeries`,
  `instT2SpaceMvLaurentSeries`, `instCompleteSpaceMvLaurentSeries`: complete Hausdorff strongly
  non-archimedean topological ring structure on `HahnSeries (TotalDeg σ) R`.
- `mvLaurentVar`, `mvLaurentVarUnit`, `mvLaurentVarUnit_zpow`,
  `isTopologicallyNilpotent_mvLaurentVar`: indeterminates as topologically nilpotent units.
- `isLocallyConstant_mvLaurentCoeff`, `continuous_mvLaurentCoeff`,
  `coeff_eq_zero_eventually_of_tendsto_zero`, `coeff_eq_sum_of_hasSum`, `coeff_tsum_eq_sum`,
  `coeff_tsum`, `coeff_tsum_single_of_injective`, `coeff_tsum_single_of_notMem`: continuous
  coefficient extraction and termwise evaluation on unconditional infinite sums.
- `mvLaurentIntegers`, `natToTotalDeg`, `mvPowerSeriesToMvLaurent`,
  `mvPowerSeriesToMvLaurent_mem_integers`, `mvLaurentVar_mul_inv_not_mem_range_mvPowerSeries`,
  `powerSeriesToMvLaurentSingle`, `powerSeriesToMvLaurent`: the ring of integers (nonnegative
  total degree) and continuous embeddings of formal power series.

## Source correspondence

All references are to `main.tex` (`arXiv:2607.01544`):

- Section 2.1.5 (lines 521–538): total-degree partial order (`TotalDeg`, `totalDeg`,
  `instPartialOrderTotalDeg`, `instIsOrderedCancelAddMonoidTotalDeg`), PWO characterization
  (`isPWO_totalDeg_iff`), ring of integers and strict containment of power series via `x y⁻¹`
  (`mvLaurentIntegers`, `mvPowerSeriesToMvLaurent`, `mvLaurentVar_mul_inv_mem_integers`,
  `mvLaurentVar_mul_inv_not_mem_range_mvPowerSeries`), coefficient extraction
  (`continuous_mvLaurentCoeff`, `coeff_tsum`), and completeness
  (`instCompleteSpaceMvLaurentSeries`).
- Section 3.3, Example 1 (lines 715–727): strongly non-archimedean ring structure on
  `MvLaurentSeries σ R` (`instStrongNonarchimedeanRingMvLaurentSeries`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Topology
open scoped Pointwise

namespace Papers.arxiv_2607_01544

/-! ### Part A: Total-Degree Partial Order on `σ →₀ ℤ` (§2.1.5) -/

section TotalDegSection

variable {σ : Type*}

/-- Exponent vectors `σ →₀ ℤ` equipped with the total-degree strict partial order. -/
@[ext]
structure TotalDeg (σ : Type*) where
  /-- The underlying finitely supported exponent function `σ →₀ ℤ`. -/
  toFinsupp : σ →₀ ℤ

/-- Wrap a finitely supported integer exponent vector `f : σ →₀ ℤ` into `TotalDeg σ`. -/
def TotalDeg.ofFinsupp (f : σ →₀ ℤ) : TotalDeg σ := ⟨f⟩

/-- Unwrapping `TotalDeg.ofFinsupp f` recovers `f`. -/
@[simp] theorem TotalDeg.toFinsupp_ofFinsupp (f : σ →₀ ℤ) :
    (TotalDeg.ofFinsupp f).toFinsupp = f := rfl

/-- Wrapping `f.toFinsupp` recovers `f`. -/
@[simp] theorem TotalDeg.ofFinsupp_toFinsupp (f : TotalDeg σ) :
    TotalDeg.ofFinsupp f.toFinsupp = f := rfl

/-- Componentwise additive commutative group structure on `TotalDeg σ` from `σ →₀ ℤ`. -/
noncomputable instance instAddCommGroupTotalDeg (σ : Type*) : AddCommGroup (TotalDeg σ) where
  zero := ⟨0⟩
  add f g := ⟨f.toFinsupp + g.toFinsupp⟩
  neg f := ⟨-f.toFinsupp⟩
  sub f g := ⟨f.toFinsupp - g.toFinsupp⟩
  add_assoc a b c := TotalDeg.ext (add_assoc a.toFinsupp b.toFinsupp c.toFinsupp)
  zero_add a := TotalDeg.ext (zero_add a.toFinsupp)
  add_zero a := TotalDeg.ext (add_zero a.toFinsupp)
  nsmul n a := ⟨n • a.toFinsupp⟩
  nsmul_zero a := TotalDeg.ext (zero_nsmul a.toFinsupp)
  nsmul_succ n a := TotalDeg.ext (succ_nsmul a.toFinsupp n)
  zsmul z a := ⟨z • a.toFinsupp⟩
  zsmul_zero' a := TotalDeg.ext (zero_zsmul a.toFinsupp)
  zsmul_succ' n a := TotalDeg.ext (SubNegMonoid.zsmul_succ' n a.toFinsupp)
  zsmul_neg' n a := TotalDeg.ext (SubNegMonoid.zsmul_neg' n a.toFinsupp)
  neg_add_cancel a := TotalDeg.ext (neg_add_cancel a.toFinsupp)
  sub_eq_add_neg a b := TotalDeg.ext (sub_eq_add_neg a.toFinsupp b.toFinsupp)
  add_comm a b := TotalDeg.ext (add_comm a.toFinsupp b.toFinsupp)

/-- `toFinsupp` preserves addition. -/
@[simp] theorem TotalDeg.toFinsupp_add (f g : TotalDeg σ) :
    (f + g).toFinsupp = f.toFinsupp + g.toFinsupp := rfl

/-- `ofFinsupp` sends `0` to `0`. -/
@[simp] theorem TotalDeg.ofFinsupp_zero : TotalDeg.ofFinsupp (0 : σ →₀ ℤ) = 0 := rfl

/-- `ofFinsupp` preserves addition. -/
@[simp] theorem TotalDeg.ofFinsupp_add (f g : σ →₀ ℤ) :
    TotalDeg.ofFinsupp (f + g) = TotalDeg.ofFinsupp f + TotalDeg.ofFinsupp g := rfl

/-- `ofFinsupp` preserves natural scalar multiplication. -/
@[simp] theorem TotalDeg.ofFinsupp_nsmul (n : ℕ) (f : σ →₀ ℤ) :
    TotalDeg.ofFinsupp (n • f) = n • TotalDeg.ofFinsupp f := rfl

/-- The total degree `∑ i, f i` of a multivariate exponent vector `f : TotalDeg σ`. -/
def totalDeg (f : TotalDeg σ) : ℤ := f.toFinsupp.sum fun _ k ↦ k

/-- The total degree of `0` is `0`. -/
@[simp] theorem totalDeg_zero : totalDeg (0 : TotalDeg σ) = 0 := Finsupp.sum_zero_index

/-- Total degree is additive. -/
@[simp] theorem totalDeg_add (f g : TotalDeg σ) : totalDeg (f + g) = totalDeg f + totalDeg g :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Total degree negates under additive inversion. -/
@[simp] theorem totalDeg_neg (f : TotalDeg σ) : totalDeg (-f) = -totalDeg f :=
  eq_neg_of_add_eq_zero_right <| by rw [← totalDeg_add, add_neg_cancel, totalDeg_zero]

/-- Total degree preserves subtraction. -/
@[simp] theorem totalDeg_sub (f g : TotalDeg σ) : totalDeg (f - g) = totalDeg f - totalDeg g := by
  rw [sub_eq_add_neg, totalDeg_add, totalDeg_neg, sub_eq_add_neg]

/-- The total degree of a single-variable exponent `Finsupp.single i k` is `k`. -/
@[simp] theorem totalDeg_single (i : σ) (k : ℤ) :
    totalDeg (TotalDeg.ofFinsupp (Finsupp.single i k)) = k := Finsupp.sum_single_index rfl

/-- Total-degree partial order on `TotalDeg σ` (§2.1.5): `f < g ↔ totalDeg f < totalDeg g` and
`f ≤ g ↔ totalDeg f < totalDeg g ∨ f = g`. -/
instance instPartialOrderTotalDeg (σ : Type*) : PartialOrder (TotalDeg σ) where
  le f g := totalDeg f < totalDeg g ∨ f = g
  lt f g := totalDeg f < totalDeg g
  le_refl _ := Or.inr rfl
  le_trans _ _ _ hfg hgh :=
    hfg.elim (fun h ↦ hgh.elim (fun h' ↦ Or.inl (lt_trans h h')) (fun e ↦ e ▸ Or.inl h))
      (fun e ↦ e ▸ hgh)
  le_antisymm _ _ hfg hgf :=
    hfg.elim (fun h ↦ hgf.elim (fun h' ↦ (lt_asymm h h').elim) Eq.symm) id
  lt_iff_le_not_ge _ _ :=
    ⟨fun h ↦ ⟨Or.inl h, fun h' ↦ h'.elim (lt_asymm h) (fun e ↦ lt_irrefl _ (e ▸ h))⟩,
      fun ⟨h, hnot⟩ ↦ h.elim id (fun e ↦ (hnot (Or.inr e.symm)).elim)⟩

/-- Strict inequality in `TotalDeg σ` compares total degrees. -/
theorem TotalDeg.lt_iff {f g : TotalDeg σ} : f < g ↔ totalDeg f < totalDeg g := Iff.rfl

/-- Non-strict inequality in `TotalDeg σ` holds iff total degree increases or exponents agree. -/
theorem TotalDeg.le_iff {f g : TotalDeg σ} : f ≤ g ↔ totalDeg f < totalDeg g ∨ f = g := Iff.rfl

/-- The total-degree map `totalDeg : TotalDeg σ → ℤ` is monotone. -/
theorem totalDeg_mono : Monotone (totalDeg (σ := σ)) := fun _ _ h ↦ h.elim le_of_lt (· ▸ le_rfl)

/-- `TotalDeg σ` is an ordered cancellative commutative additive monoid under the total-degree
partial order, enabling Hahn series multiplication on `HahnSeries (TotalDeg σ) R`. -/
instance instIsOrderedCancelAddMonoidTotalDeg (σ : Type*) :
    IsOrderedCancelAddMonoid (TotalDeg σ) where
  add_le_add_left _ _ hab _ :=
    hab.elim (fun h ↦ Or.inl (by simp only [totalDeg_add]; omega)) (fun e ↦ e ▸ Or.inr rfl)
  le_of_add_le_add_left _ _ _ h :=
    h.elim (fun hlt ↦ Or.inl (by simp only [totalDeg_add] at hlt; omega))
      (fun heq ↦ Or.inr (add_left_cancel heq))

/-- Characterization of partially well-ordered subsets of `TotalDeg σ` (Section 2.1.5): `S` is PWO
iff its total degrees are bounded below in `ℤ` and every constant-degree fiber is finite. -/
theorem isPWO_totalDeg_iff (S : Set (TotalDeg σ)) :
    S.IsPWO ↔ BddBelow (totalDeg '' S) ∧ ∀ d : ℤ, {f ∈ S | totalDeg f = d}.Finite := by
  constructor
  · intro hS
    refine ⟨?_, fun d ↦ ?_⟩
    · rcases (totalDeg '' S).eq_empty_or_nonempty with hemp | hne
      · exact hemp ▸ bddBelow_empty
      · have hwf := (hS.image_of_monotone totalDeg_mono).isWF
        exact ⟨hwf.min hne, fun _ hx ↦ hwf.min_le hne hx⟩
    · have hanti : IsAntichain (· ≤ ·) {f ∈ S | totalDeg f = d} := by
        rintro f hf g hg hne (hlt | rfl)
        · rw [hf.2, hg.2] at hlt; exact lt_irrefl d hlt
        · exact hne rfl
      exact hanti.finite_of_partiallyWellOrderedOn (hS.mono fun _ hf ↦ hf.1)
  · rintro ⟨⟨m, hm⟩, hfin⟩
    rw [Set.IsPWO, Set.partiallyWellOrderedOn_iff_exists_lt]
    intro u hu
    by_cases hgt : ∃ j : ℕ, 0 < j ∧ totalDeg (u 0) < totalDeg (u j)
    · obtain ⟨j, hj, hlt⟩ := hgt; exact ⟨0, j, hj, Or.inl hlt⟩
    · push Not at hgt
      let F : Set (TotalDeg σ) :=
        ⋃ d ∈ (Finset.Icc m (totalDeg (u 0)) : Set ℤ), {f ∈ S | totalDeg f = d}
      have _ : Finite F :=
        ((Finset.Icc m (totalDeg (u 0))).finite_toSet.biUnion fun d _ ↦ hfin d).to_subtype
      have hmemF : ∀ n : ℕ, u n ∈ F := fun n ↦
        Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_Icc.mpr
          ⟨hm ⟨u n, hu n, rfl⟩, (Nat.eq_zero_or_pos n).elim (fun h ↦ h ▸ le_rfl) (hgt n)⟩))
          ⟨hu n, rfl⟩
      obtain ⟨i, j, hne, hij⟩ :=
        Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ (⟨u n, hmemF n⟩ : F))
      exact (lt_or_gt_of_ne hne).elim (fun h ↦ ⟨i, j, h, Or.inr (congrArg Subtype.val hij)⟩)
        (fun h ↦ ⟨j, i, h, Or.inr (congrArg Subtype.val hij).symm⟩)

end TotalDegSection

/-! ### Part B: `MvLaurentSeries σ R` Ring and Total-Degree Topology (§2.1.5, §3.3) -/

section MvLaurentTopology

/-- Multivariate Laurent series over `R` in variables indexed by `σ`, constructed as Hahn series
over the total-degree ordered abelian group `TotalDeg σ` (Section 2.1.5). -/
abbrev MvLaurentSeries (σ R : Type*) [Zero R] := HahnSeries (TotalDeg σ) R

/-- Every multivariate Laurent series has total degrees of its support bounded below in `ℤ`. -/
theorem exists_totalDeg_le_of_mem_support {σ R : Type*} [Zero R] (f : MvLaurentSeries σ R) :
    ∃ m : ℤ, ∀ γ ∈ f.support, m ≤ totalDeg γ :=
  let ⟨⟨m, hm⟩, _⟩ := (isPWO_totalDeg_iff f.support).mp f.isPWO_support
  ⟨m, fun γ hγ ↦ hm ⟨γ, hγ, rfl⟩⟩

/-- For every `f : MvLaurentSeries σ R` and `d : ℤ`, only finitely many exponents in `f.support`
have total degree `d`. -/
theorem finite_support_totalDeg_eq {σ R : Type*} [Zero R] (f : MvLaurentSeries σ R) (d : ℤ) :
    {γ ∈ f.support | totalDeg γ = d}.Finite :=
  ((isPWO_totalDeg_iff f.support).mp f.isPWO_support).2 d

/-- Additive subgroup of multivariate Laurent series supported in total degrees `≥ d`. -/
def degFilterSubgroup {σ R : Type*} [AddCommGroup R] (d : ℤ) :
    AddSubgroup (MvLaurentSeries σ R) where
  carrier := {f | ∀ γ : TotalDeg σ, totalDeg γ < d → f.coeff γ = 0}
  zero_mem' _ _ := rfl
  add_mem' hf hg γ hγ := by rw [HahnSeries.coeff_add, hf γ hγ, hg γ hγ, add_zero]
  neg_mem' hf γ hγ := by rw [HahnSeries.coeff_neg, hf γ hγ, neg_zero]

/-- Membership criterion for `degFilterSubgroup d`. -/
@[simp] theorem mem_degFilterSubgroup {σ R : Type*} [AddCommGroup R] {d : ℤ}
    {f : MvLaurentSeries σ R} :
    f ∈ degFilterSubgroup d ↔ ∀ γ : TotalDeg σ, totalDeg γ < d → f.coeff γ = 0 := Iff.rfl

/-- Increasing the degree threshold shrinks `degFilterSubgroup d`. -/
theorem degFilterSubgroup_antitone {σ R : Type*} [AddCommGroup R] :
    Antitone (degFilterSubgroup (σ := σ) (R := R)) :=
  fun _ _ hle _ hf γ hγ ↦ hf γ (lt_of_lt_of_le hγ hle)

private lemma exists_mem_degFilterSubgroup {σ R : Type*} [AddCommGroup R]
    (f : MvLaurentSeries σ R) : ∃ m : ℤ, f ∈ degFilterSubgroup m :=
  let ⟨m, hm⟩ := exists_totalDeg_le_of_mem_support f
  ⟨m, fun γ hγ ↦ by by_contra hne; exact not_lt_of_ge (hm γ hne) hγ⟩

/-- Multiplication respects the total-degree filtration:
`degFilterSubgroup d₁ * degFilterSubgroup d₂ ⊆ degFilterSubgroup (d₁ + d₂)`. -/
theorem degFilterSubgroup_mul_subset {σ R : Type*} [Ring R] {d₁ d₂ : ℤ} :
    (degFilterSubgroup (σ := σ) (R := R) d₁ : Set (MvLaurentSeries σ R)) *
      (degFilterSubgroup (σ := σ) (R := R) d₂ : Set (MvLaurentSeries σ R)) ⊆
      (degFilterSubgroup (σ := σ) (R := R) (d₁ + d₂) : Set (MvLaurentSeries σ R)) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩ γ hγ
  by_contra hne
  obtain ⟨α, hα, β, hβ, rfl⟩ := HahnSeries.support_mul_subset (show γ ∈ (x * y).support from hne)
  have hαd : d₁ ≤ totalDeg α := by by_contra hlt; exact hα (hx α (lt_of_not_ge hlt))
  have hβd : d₂ ≤ totalDeg β := by by_contra hlt; exact hβ (hy β (lt_of_not_ge hlt))
  rw [totalDeg_add] at hγ; omega

/-- The filtration subgroups `degFilterSubgroup d` form a `RingSubgroupsBasis`. -/
theorem degFilterBasis (σ R : Type*) [Ring R] :
    RingSubgroupsBasis (degFilterSubgroup (σ := σ) (R := R)) where
  inter d₁ d₂ :=
    ⟨max d₁ d₂, le_inf (degFilterSubgroup_antitone (le_max_left d₁ d₂))
      (degFilterSubgroup_antitone (le_max_right d₁ d₂))⟩
  mul d := ⟨max d 0, degFilterSubgroup_mul_subset.trans (degFilterSubgroup_antitone (by omega))⟩
  leftMul x d :=
    let ⟨m, hx⟩ := exists_mem_degFilterSubgroup x
    ⟨d - m, fun _ hy ↦ add_sub_cancel m d ▸ degFilterSubgroup_mul_subset (Set.mul_mem_mul hx hy)⟩
  rightMul x d :=
    let ⟨m, hx⟩ := exists_mem_degFilterSubgroup x
    ⟨d - m, fun _ hy ↦ sub_add_cancel d m ▸ degFilterSubgroup_mul_subset (Set.mul_mem_mul hy hx)⟩

/-- Canonical uniform space structure on `MvLaurentSeries σ R` from `degFilterBasis`. -/
noncomputable instance instUniformSpaceMvLaurentSeries (σ R : Type*) [Ring R] :
    UniformSpace (MvLaurentSeries σ R) :=
  (degFilterBasis σ R).toRingFilterBasis.toAddGroupFilterBasis.uniformSpace

/-- Addition on `MvLaurentSeries σ R` is compatible with the total-degree uniform structure. -/
instance instIsUniformAddGroupMvLaurentSeries (σ R : Type*) [Ring R] :
    IsUniformAddGroup (MvLaurentSeries σ R) :=
  (degFilterBasis σ R).toRingFilterBasis.toAddGroupFilterBasis.isUniformAddGroup

/-- The subgroups `degFilterSubgroup d` form a neighborhood basis of `0`. -/
theorem hasBasis_nhds_zero_mvLaurentSeries {σ R : Type*} [Ring R] :
    (𝓝 (0 : MvLaurentSeries σ R)).HasBasis (fun _ ↦ True)
      (fun d : ℤ ↦ (degFilterSubgroup (σ := σ) (R := R) d : Set (MvLaurentSeries σ R))) :=
  (degFilterBasis σ R).hasBasis_nhds_zero

/-- Translates `{b | b - a ∈ degFilterSubgroup d}` form a neighborhood basis of `a`. -/
theorem hasBasis_nhds_mvLaurentSeries {σ R : Type*} [Ring R] (a : MvLaurentSeries σ R) :
    (𝓝 a).HasBasis (fun _ ↦ True)
      (fun d : ℤ ↦ {b : MvLaurentSeries σ R | b - a ∈ degFilterSubgroup d}) :=
  (degFilterBasis σ R).hasBasis_nhds a

/-- Each degree-filtration subgroup `degFilterSubgroup d` is open in `MvLaurentSeries σ R`. -/
theorem isOpen_degFilterSubgroup {σ R : Type*} [Ring R] (d : ℤ) :
    IsOpen (degFilterSubgroup (σ := σ) (R := R) d : Set (MvLaurentSeries σ R)) :=
  ((degFilterBasis σ R).openAddSubgroup d).isOpen

/-- Example 1 of Section 3.3 (`main.tex:717, 726`): `MvLaurentSeries σ R` is a strongly
non-archimedean topological ring under the total-degree filtration topology. -/
instance instStrongNonarchimedeanRingMvLaurentSeries (σ R : Type*) [Ring R] :
    StrongNonarchimedeanRing (MvLaurentSeries σ R) where
  toNonarchimedeanRing := (degFilterBasis σ R).nonarchimedean
  exists_mul_subset_self U hU := by
    obtain ⟨d, -, hdU⟩ := hasBasis_nhds_zero_mvLaurentSeries.mem_iff.mp hU
    let k : ℤ := max d 0
    refine ⟨(degFilterSubgroup (σ := σ) (R := R) k : Set (MvLaurentSeries σ R)),
      (degFilterSubgroup k).zero_mem, isOpen_degFilterSubgroup k,
      fun _ hx ↦ hdU (degFilterSubgroup_antitone (le_max_left d 0) hx),
      degFilterSubgroup_mul_subset.trans (degFilterSubgroup_antitone (by omega : k ≤ k + k))⟩

/-- `MvLaurentSeries σ R` is Hausdorff (`T2Space`) under the total-degree filtration topology. -/
instance instT2SpaceMvLaurentSeries (σ R : Type*) [Ring R] : T2Space (MvLaurentSeries σ R) := by
  rw [(degFilterBasis σ R).toRingFilterBasis.toAddGroupFilterBasis.t2Space_iff_sInter_subset rfl]
  intro f hf; rw [Set.mem_singleton_iff]; ext γ
  exact (hf (t := (degFilterSubgroup (σ := σ) (R := R) (totalDeg γ + 1) : Set _))
    ⟨totalDeg γ + 1, rfl⟩) γ (lt_add_one (totalDeg γ))

/-- Section 2.1.5 (`main.tex:537`): `MvLaurentSeries σ R` is complete under the total-degree
filtration uniformity. -/
instance instCompleteSpaceMvLaurentSeries (σ R : Type*) [Ring R] :
    CompleteSpace (MvLaurentSeries σ R) where
  complete {ℱ} hℱ := by
    obtain ⟨hℱne, hsets⟩ :=
      (degFilterBasis σ R).toRingFilterBasis.toAddGroupFilterBasis.cauchy_iff.mp hℱ
    choose M hMℱ hMdiff using fun d : ℤ ↦
      hsets (degFilterSubgroup (σ := σ) (R := R) d : Set _) ⟨d, rfl⟩
    choose rep hrep using fun d : ℤ ↦ hℱne.nonempty_of_mem (hMℱ d)
    let Lcoeff : TotalDeg σ → R := fun γ ↦ (rep (totalDeg γ + 1)).coeff γ
    have hstab : ∀ (d : ℤ) (x : MvLaurentSeries σ R), x ∈ M d →
        ∀ γ : TotalDeg σ, totalDeg γ < d → x.coeff γ = Lcoeff γ := fun d x hx γ hγ ↦ by
      obtain ⟨z, hzd, hzk⟩ :=
        hℱne.nonempty_of_mem (Filter.inter_mem (hMℱ d) (hMℱ (totalDeg γ + 1)))
      exact (sub_eq_zero.mp (hMdiff d x hx z hzd γ hγ)).symm.trans
        (sub_eq_zero.mp (hMdiff (totalDeg γ + 1) _ (hrep _) z hzk γ (lt_add_one _)))
    have hPWO : (Function.support Lcoeff).IsPWO := by
      rw [isPWO_totalDeg_iff]
      refine ⟨?_, fun d ↦ (finite_support_totalDeg_eq (rep (d + 1)) d).subset fun γ ⟨hγ, hd⟩ ↦
        ⟨by change (rep (d + 1)).coeff γ ≠ 0
            rw [hstab (d + 1) _ (hrep _) γ (by omega)]; exact hγ, hd⟩⟩
      obtain ⟨m, hm⟩ := exists_totalDeg_le_of_mem_support (rep 0)
      refine ⟨min m 0, ?_⟩
      rintro _ ⟨γ, hγ, rfl⟩; by_contra hlt
      have hlt' : totalDeg γ < min m 0 := lt_of_not_ge hlt
      exact hγ ((hstab 0 (rep 0) (hrep 0) γ (lt_of_lt_of_le hlt' (min_le_right m 0))).symm.trans <|
        by by_contra hne; exact not_lt_of_ge (hm γ hne) (lt_of_lt_of_le hlt' (min_le_left m 0)))
    refine ⟨⟨Lcoeff, hPWO⟩, (hasBasis_nhds_mvLaurentSeries ⟨Lcoeff, hPWO⟩).ge_iff.mpr fun d _ ↦ ?_⟩
    exact Filter.mem_of_superset (hMℱ d) fun b hb γ hγ ↦ by
      change b.coeff γ - Lcoeff γ = 0; rw [hstab d b hb γ hγ, sub_self]

end MvLaurentTopology

/-! ### Part C: Indeterminates, Coefficient Extraction, Integers & Power Series (§2.1.5, §3.3) -/

section VariablesAndNilpotence

/-- The indeterminate `X_i` in `MvLaurentSeries σ R`, supported at `Finsupp.single i 1`. -/
noncomputable def mvLaurentVar {σ R : Type*} [Zero R] [One R] (i : σ) : MvLaurentSeries σ R :=
  HahnSeries.single (TotalDeg.ofFinsupp (Finsupp.single i 1)) 1

section SemiringVars
variable {σ R : Type*} [Semiring R]

/-- The indeterminate `X_i` as a unit in `MvLaurentSeries σ R`, with inverse at `single i (-1)`. -/
noncomputable def mvLaurentVarUnit (i : σ) : (MvLaurentSeries σ R)ˣ where
  val := mvLaurentVar i
  inv := HahnSeries.single (TotalDeg.ofFinsupp (Finsupp.single i (-1))) 1
  val_inv := by simp [mvLaurentVar, ← TotalDeg.ofFinsupp_add]
  inv_val := by simp [mvLaurentVar, ← TotalDeg.ofFinsupp_add]

/-- The underlying series of `mvLaurentVarUnit i` is `mvLaurentVar i`. -/
@[simp] theorem mvLaurentVarUnit_val (i : σ) :
    (mvLaurentVarUnit (R := R) i : MvLaurentSeries σ R) = mvLaurentVar i := rfl

/-- The underlying series of `(mvLaurentVarUnit i)⁻¹` is supported at `Finsupp.single i (-1)`. -/
@[simp] theorem mvLaurentVarUnit_inv_val (i : σ) :
    (((mvLaurentVarUnit (R := R) i)⁻¹ : (MvLaurentSeries σ R)ˣ) : MvLaurentSeries σ R) =
      HahnSeries.single (TotalDeg.ofFinsupp (Finsupp.single i (-1))) 1 := rfl

/-- Every indeterminate `mvLaurentVar i` is a unit in `MvLaurentSeries σ R`. -/
theorem isUnit_mvLaurentVar (i : σ) : IsUnit (mvLaurentVar (R := R) i) := ⟨mvLaurentVarUnit i, rfl⟩

/-- Natural powers of `mvLaurentVar i` are singletons at `Finsupp.single i n`. -/
theorem mvLaurentVar_pow (i : σ) (n : ℕ) :
    (mvLaurentVar (R := R) i) ^ n =
      HahnSeries.single (TotalDeg.ofFinsupp (Finsupp.single i (n : ℤ))) 1 := by
  rw [mvLaurentVar, HahnSeries.single_pow, one_pow, ← TotalDeg.ofFinsupp_nsmul, Finsupp.smul_single,
    nsmul_eq_mul, mul_one]

/-- Integer powers of `mvLaurentVarUnit i` are singletons at `Finsupp.single i n`. -/
theorem mvLaurentVarUnit_zpow (i : σ) (n : ℤ) :
    ((mvLaurentVarUnit (R := R) i ^ n : (MvLaurentSeries σ R)ˣ) : MvLaurentSeries σ R) =
      HahnSeries.single (TotalDeg.ofFinsupp (Finsupp.single i n)) 1 := by
  cases n with
  | ofNat n => simp only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val,
      mvLaurentVarUnit_val, mvLaurentVar_pow]
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, mvLaurentVarUnit_inv_val,
      HahnSeries.single_pow, one_pow, ← TotalDeg.ofFinsupp_nsmul, Finsupp.smul_single,
      nsmul_eq_mul, mul_neg_one, Int.negSucc_eq]; rfl

end SemiringVars

/-- Every indeterminate `mvLaurentVar i` is topologically nilpotent in `MvLaurentSeries σ R`. -/
theorem isTopologicallyNilpotent_mvLaurentVar {σ R : Type*} [Ring R] (i : σ) :
    IsTopologicallyNilpotent (mvLaurentVar (R := R) i) := by
  rw [IsTopologicallyNilpotent, hasBasis_nhds_zero_mvLaurentSeries.tendsto_right_iff]
  refine fun d _ ↦ Filter.eventually_atTop.mpr ⟨d.toNat, fun n hn γ hγ ↦ ?_⟩
  rw [mvLaurentVar_pow]
  exact HahnSeries.coeff_single_of_ne fun heq ↦ by rw [heq, totalDeg_single] at hγ; omega

end VariablesAndNilpotence

section CoefficientExtraction

variable {ι σ R : Type*} [Ring R]

/-- Coefficient extraction `f ↦ f.coeff γ` on `MvLaurentSeries σ R` is locally constant. -/
theorem isLocallyConstant_mvLaurentCoeff (γ : TotalDeg σ) :
    IsLocallyConstant (fun f : MvLaurentSeries σ R ↦ f.coeff γ) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro f₀
  filter_upwards [(hasBasis_nhds_mvLaurentSeries f₀).mem_of_mem (i := totalDeg γ + 1) trivial]
    with f hf using sub_eq_zero.mp (hf γ (lt_add_one (totalDeg γ)))

/-- Coefficient extraction `f ↦ f.coeff γ` is continuous into any topology on `R`. -/
theorem continuous_mvLaurentCoeff [TopologicalSpace R] (γ : TotalDeg σ) :
    Continuous (fun f : MvLaurentSeries σ R ↦ f.coeff γ) :=
  (isLocallyConstant_mvLaurentCoeff (σ := σ) (R := R) γ).continuous

/-- If `u : ι → MvLaurentSeries σ R` tends to `0` along `cofinite`, only finitely many terms have
a nonzero coefficient at `γ`. -/
theorem coeff_eq_zero_eventually_of_tendsto_zero {u : ι → MvLaurentSeries σ R}
    (hu : Filter.Tendsto u Filter.cofinite (𝓝 0)) (γ : TotalDeg σ) :
    {i : ι | (u i).coeff γ ≠ 0}.Finite :=
  (Filter.mem_cofinite.mp (hu ((hasBasis_nhds_zero_mvLaurentSeries (σ := σ) (R := R)).mem_of_mem
    (i := totalDeg γ + 1) trivial))).subset fun _ hi hsub ↦ hi (hsub γ (lt_add_one _))

/-- If `HasSum u s` in `MvLaurentSeries σ R`, then `s.coeff γ = ∑ i ∈ S, (u i).coeff γ` for any
`Finset` `S` containing `{i | (u i).coeff γ ≠ 0}`. -/
theorem coeff_eq_sum_of_hasSum {u : ι → MvLaurentSeries σ R} {s : MvLaurentSeries σ R}
    (hu : HasSum u s) (γ : TotalDeg σ) {S : Finset ι} (hS : ∀ i ∉ S, (u i).coeff γ = 0) :
    s.coeff γ = ∑ i ∈ S, (u i).coeff γ := by
  classical
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
    (hu ((hasBasis_nhds_mvLaurentSeries s).mem_of_mem (i := totalDeg γ + 1) trivial))
  have hdiff := sub_eq_zero.mp (hT₀ (S ∪ T₀) Finset.subset_union_right γ (lt_add_one _))
  rw [HahnSeries.coeff_sum] at hdiff
  exact hdiff.symm.trans (Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ hS i hi).symm

/-- If `Summable u` in `MvLaurentSeries σ R`, then `(∑' i, u i).coeff γ = ∑ i ∈ S, (u i).coeff γ`
for any `Finset` `S` containing `{i | (u i).coeff γ ≠ 0}`. -/
theorem coeff_tsum_eq_sum {u : ι → MvLaurentSeries σ R} (hu : Summable u) (γ : TotalDeg σ)
    {S : Finset ι} (hS : ∀ i ∉ S, (u i).coeff γ = 0) :
    (∑' i, u i).coeff γ = ∑ i ∈ S, (u i).coeff γ :=
  coeff_eq_sum_of_hasSum hu.hasSum γ hS

/-- Termwise coefficient extraction: `(∑' i, u i).coeff γ = ∑ᶠ i, (u i).coeff γ`. -/
theorem coeff_tsum {u : ι → MvLaurentSeries σ R} (hu : Summable u) (γ : TotalDeg σ) :
    (∑' i, u i).coeff γ = ∑ᶠ i, (u i).coeff γ := by
  classical
  have hfin := coeff_eq_zero_eventually_of_tendsto_zero hu.tendsto_cofinite_zero γ
  rw [coeff_tsum_eq_sum hu γ (S := hfin.toFinset) fun _ hi ↦ by
      by_contra hne; exact hi (hfin.mem_toFinset.mpr hne),
    finsum_eq_sum_of_support_subset (fun i ↦ (u i).coeff γ)
      fun _ hi ↦ Finset.mem_coe.mpr (hfin.mem_toFinset.mpr hi)]

/-- Coefficient at `e i` of a summable family of singletons `j ↦ single (e j) (c j)` with
injective exponent map `e`. -/
theorem coeff_tsum_single_of_injective {e : ι → TotalDeg σ} (he : Function.Injective e)
    {c : ι → R} (hsum : Summable fun j ↦ (HahnSeries.single (e j) (c j) : MvLaurentSeries σ R))
    (i : ι) :
    (∑' j, (HahnSeries.single (e j) (c j) : MvLaurentSeries σ R)).coeff (e i) = c i := by
  simpa using coeff_tsum_eq_sum hsum (e i) (S := {i}) fun _ hj ↦
    HahnSeries.coeff_single_of_ne fun h ↦ hj (Finset.mem_singleton.mpr (he h).symm)

/-- A summable family of singletons `j ↦ single (e j) (c j)` vanishes outside `Set.range e`. -/
theorem coeff_tsum_single_of_notMem {e : ι → TotalDeg σ} {c : ι → R}
    (hsum : Summable fun j ↦ (HahnSeries.single (e j) (c j) : MvLaurentSeries σ R))
    {γ : TotalDeg σ} (hγ : γ ∉ Set.range e) :
    (∑' j, (HahnSeries.single (e j) (c j) : MvLaurentSeries σ R)).coeff γ = 0 := by
  simpa using coeff_tsum_eq_sum hsum γ (S := ∅) fun j _ ↦
    HahnSeries.coeff_single_of_ne fun h ↦ hγ ⟨j, h.symm⟩

end CoefficientExtraction

section IntegersAndPowerSeries

/-- The constant-series subring `Set.range (HahnSeries.C : R →+* MvLaurentSeries σ R)` is
topologically bounded. -/
theorem isBounded_range_C {σ R : Type*} [Ring R] :
    TauCeti.Huber.IsBounded (Set.range (HahnSeries.C (Γ := TotalDeg σ) (R := R))) := by
  rw [TauCeti.Huber.isBounded_iff]
  intro U hU
  obtain ⟨d, -, hdU⟩ := hasBasis_nhds_zero_mvLaurentSeries.mem_iff.mp hU
  refine ⟨(degFilterSubgroup (σ := σ) (R := R) d : Set (MvLaurentSeries σ R)),
    (isOpen_degFilterSubgroup d).mem_nhds (degFilterSubgroup d).zero_mem, ?_⟩
  rintro _ ⟨x, hx, _, ⟨r, rfl⟩, rfl⟩
  have hr : (HahnSeries.C (Γ := TotalDeg σ) r : MvLaurentSeries σ R) ∈ degFilterSubgroup 0 :=
    fun γ hγ ↦ HahnSeries.coeff_single_of_ne fun h ↦ by rw [h, totalDeg_zero] at hγ; omega
  exact hdU (add_zero d ▸ degFilterSubgroup_mul_subset (Set.mul_mem_mul hx hr))

/-- The ring of integers of `MvLaurentSeries σ R` (§2.1.5, `main.tex:536`): series supported on
exponents with nonnegative total degree. -/
def mvLaurentIntegers (σ R : Type*) [Ring R] : Subring (MvLaurentSeries σ R) where
  carrier := {f | ∀ γ : TotalDeg σ, totalDeg γ < 0 → f.coeff γ = 0}
  one_mem' γ hγ := HahnSeries.coeff_single_of_ne fun h ↦ by rw [h, totalDeg_zero] at hγ; omega
  mul_mem' {a b} ha hb := add_zero (0 : ℤ) ▸ degFilterSubgroup_mul_subset
    (Set.mul_mem_mul (show a ∈ degFilterSubgroup 0 from ha) (show b ∈ degFilterSubgroup 0 from hb))
  zero_mem' _ _ := rfl
  add_mem' ha hb γ hγ := by rw [HahnSeries.coeff_add, ha γ hγ, hb γ hγ, add_zero]
  neg_mem' ha γ hγ := by rw [HahnSeries.coeff_neg, ha γ hγ, neg_zero]

/-- Membership criterion for `mvLaurentIntegers σ R`. -/
@[simp] theorem mem_mvLaurentIntegers {σ R : Type*} [Ring R] {f : MvLaurentSeries σ R} :
    f ∈ mvLaurentIntegers σ R ↔ ∀ γ : TotalDeg σ, totalDeg γ < 0 → f.coeff γ = 0 := Iff.rfl

/-- As an additive subgroup, `mvLaurentIntegers σ R` coincides with `degFilterSubgroup 0`. -/
theorem mvLaurentIntegers_toAddSubgroup (σ R : Type*) [Ring R] :
    (mvLaurentIntegers σ R).toAddSubgroup = degFilterSubgroup 0 := rfl

/-- The ring of integers `mvLaurentIntegers σ R` is open in `MvLaurentSeries σ R`. -/
theorem isOpen_mvLaurentIntegers (σ R : Type*) [Ring R] :
    IsOpen (mvLaurentIntegers σ R : Set (MvLaurentSeries σ R)) := isOpen_degFilterSubgroup 0

/-- For any `i, j : σ`, `X_i * X_j⁻¹` lies in `mvLaurentIntegers σ R` (§2.1.5, `main.tex:536`). -/
theorem mvLaurentVar_mul_inv_mem_integers {σ R : Type*} [Ring R] (i j : σ) :
    mvLaurentVar (R := R) i *
      (((mvLaurentVarUnit (R := R) j)⁻¹ : (MvLaurentSeries σ R)ˣ) : MvLaurentSeries σ R) ∈
      mvLaurentIntegers σ R := by
  rw [mvLaurentVar, mvLaurentVarUnit_inv_val, HahnSeries.single_mul_single, mul_one]
  exact fun γ hγ ↦ HahnSeries.coeff_single_of_ne fun h ↦ by
    rw [h, totalDeg_add, totalDeg_single, totalDeg_single] at hγ; omega

/-- Canonical additive embedding `(σ →₀ ℕ) →+ TotalDeg σ` casting natural exponents to integers. -/
noncomputable def natToTotalDeg {σ : Type*} : (σ →₀ ℕ) →+ TotalDeg σ where
  toFun d := TotalDeg.ofFinsupp (d.mapRange Nat.cast rfl)
  map_zero' := by ext i; simp
  map_add' _ _ := by ext i; simp

/-- `natToTotalDeg` is injective. -/
theorem natToTotalDeg_injective {σ : Type*} :
    Function.Injective (natToTotalDeg (σ := σ)) := fun _ _ h ↦ by
  ext i; simpa [natToTotalDeg] using congrArg (fun g : TotalDeg σ ↦ g.toFinsupp i) h

/-- The total degree of `natToTotalDeg d` is the integer cast of `∑ i, d i`. -/
theorem totalDeg_natToTotalDeg {σ : Type*} (d : σ →₀ ℕ) :
    totalDeg (natToTotalDeg d) = ((d.sum fun _ k ↦ k : ℕ) : ℤ) := by
  change (d.mapRange Nat.cast rfl).sum (fun _ k ↦ k) = _
  rw [Finsupp.sum_mapRange_index (fun _ ↦ rfl)]; simp [Finsupp.sum]

/-- Every nonnegative exponent vector `natToTotalDeg d` has nonnegative total degree. -/
theorem totalDeg_natToTotalDeg_nonneg {σ : Type*} (d : σ →₀ ℕ) :
    0 ≤ totalDeg (natToTotalDeg d) := totalDeg_natToTotalDeg d ▸ Nat.cast_nonneg _

private lemma finsetProd_hahnSingle_one {ι σ R : Type*} [CommRing R] (s : Finset ι)
    (f : ι → TotalDeg σ) :
    (∏ i ∈ s, (HahnSeries.single (f i) (1 : R) : MvLaurentSeries σ R)) =
      HahnSeries.single (∑ i ∈ s, f i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, HahnSeries.single_mul_single, mul_one]

private lemma hahnC_mul_prod_mvLaurentVar {σ R : Type*} [CommRing R] (r : R) (d : σ →₀ ℕ) :
    (HahnSeries.C (Γ := TotalDeg σ) r : MvLaurentSeries σ R) *
      (d.prod fun i k ↦ mvLaurentVar (R := R) i ^ k) =
      HahnSeries.single (natToTotalDeg d) r := by
  have hprod : (d.prod fun i k ↦ mvLaurentVar (R := R) i ^ k) =
      HahnSeries.single (natToTotalDeg d) 1 := by
    rw [Finsupp.prod, Finset.prod_congr rfl (fun i _ ↦ mvLaurentVar_pow (R := R) i (d i)),
      finsetProd_hahnSingle_one d.support]
    let φ : (σ →₀ ℤ) →+ TotalDeg σ :=
      { toFun := TotalDeg.ofFinsupp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    refine congrArg (fun g ↦ HahnSeries.single g (1 : R)) ?_
    rw [show (∑ i ∈ d.support, TotalDeg.ofFinsupp (Finsupp.single i (d i : ℤ))) =
      φ (∑ i ∈ d.support, Finsupp.single i (d i : ℤ)) from (map_sum φ _ _).symm]
    exact congrArg φ ((Finsupp.sum_mapRange_index (fun _ ↦ Finsupp.single_zero _)).symm.trans
      (Finsupp.sum_single (d.mapRange Nat.cast rfl)))
  rw [hprod, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

private lemma hahnC_mul_mvLaurentVar_pow {σ R : Type*} [CommRing R] (i : σ) (r : R) (n : ℕ) :
    (HahnSeries.C (Γ := TotalDeg σ) r : MvLaurentSeries σ R) * mvLaurentVar (R := R) i ^ n =
      HahnSeries.single (TotalDeg.ofFinsupp (Finsupp.single i (n : ℤ))) r := by
  rw [mvLaurentVar_pow, HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]

/-- Canonical embedding `MvPowerSeries σ R →+* MvLaurentSeries σ R` (§2.1.5, `main.tex:537`),
sending `MvPowerSeries.X i` to `mvLaurentVar i` for finite `σ`. -/
noncomputable def mvPowerSeriesToMvLaurent (σ R : Type*) [Finite σ] [CommRing R] :
    MvPowerSeries σ R →+* MvLaurentSeries σ R :=
  mvPowerSeriesEvalHom (f := HahnSeries.C (Γ := TotalDeg σ) (R := R)) isBounded_range_C
    (isJointlyTopologicallyNilpotent_iff_forall.mpr fun i ↦ isTopologicallyNilpotent_mvLaurentVar i)

section MvPowerSeriesProps
variable {σ R : Type*} [Finite σ] [CommRing R]

/-- `mvPowerSeriesToMvLaurent` maps `MvPowerSeries.C r` to `HahnSeries.C r`. -/
@[simp] theorem mvPowerSeriesToMvLaurent_C (r : R) :
    mvPowerSeriesToMvLaurent σ R (MvPowerSeries.C r) = HahnSeries.C r :=
  mvPowerSeriesEvalHom_C isBounded_range_C _ r

/-- `mvPowerSeriesToMvLaurent` maps `MvPowerSeries.X i` to `mvLaurentVar i`. -/
@[simp] theorem mvPowerSeriesToMvLaurent_X (i : σ) :
    mvPowerSeriesToMvLaurent σ R (MvPowerSeries.X i) = mvLaurentVar i :=
  mvPowerSeriesEvalHom_X isBounded_range_C _ i

private lemma summable_mvPowerSeriesToMvLaurent_term (P : MvPowerSeries σ R) :
    Summable (fun d : σ →₀ ℕ ↦
      (HahnSeries.single (natToTotalDeg d) (MvPowerSeries.coeff d P) : MvLaurentSeries σ R)) :=
  summable_iff_tendsto_cofinite_zero.mpr <|
    (isBounded_range_C.tendsto_mul (isJointlyTopologicallyNilpotent_iff_forall.mpr fun i : σ ↦
      isTopologicallyNilpotent_mvLaurentVar (R := R) i)
      (Filter.Eventually.of_forall fun d : σ →₀ ℕ ↦ Set.mem_range_self _)).congr fun d ↦ by
        rw [mul_comm, hahnC_mul_prod_mvLaurentVar]

private lemma mvPowerSeriesToMvLaurent_eq_tsum (P : MvPowerSeries σ R) :
    mvPowerSeriesToMvLaurent σ R P = ∑' e : σ →₀ ℕ,
      (HahnSeries.single (natToTotalDeg e) (MvPowerSeries.coeff e P) : MvLaurentSeries σ R) :=
  (mvPowerSeriesEvalHom_apply ..).trans <|
    tsum_congr fun e ↦ hahnC_mul_prod_mvLaurentVar (MvPowerSeries.coeff e P) e

/-- Extracting the coefficient at `natToTotalDeg d` recovers `MvPowerSeries.coeff d P`. -/
@[simp] theorem coeff_mvPowerSeriesToMvLaurent_natToTotalDeg (P : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    (mvPowerSeriesToMvLaurent σ R P).coeff (natToTotalDeg d) = MvPowerSeries.coeff d P :=
  mvPowerSeriesToMvLaurent_eq_tsum P ▸ coeff_tsum_single_of_injective natToTotalDeg_injective
    (summable_mvPowerSeriesToMvLaurent_term P) d

/-- `mvPowerSeriesToMvLaurent σ R P` vanishes outside `Set.range natToTotalDeg`. -/
theorem coeff_mvPowerSeriesToMvLaurent_of_notMem (P : MvPowerSeries σ R)
    {γ : TotalDeg σ} (hγ : γ ∉ Set.range (natToTotalDeg (σ := σ))) :
    (mvPowerSeriesToMvLaurent σ R P).coeff γ = 0 :=
  mvPowerSeriesToMvLaurent_eq_tsum P ▸
    coeff_tsum_single_of_notMem (summable_mvPowerSeriesToMvLaurent_term P) hγ

/-- The image of `MvPowerSeries σ R` lies in `mvLaurentIntegers σ R` (§2.1.5, `main.tex:537`). -/
theorem mvPowerSeriesToMvLaurent_mem_integers (P : MvPowerSeries σ R) :
    mvPowerSeriesToMvLaurent σ R P ∈ mvLaurentIntegers σ R := fun _ hγ ↦
  coeff_mvPowerSeriesToMvLaurent_of_notMem P fun ⟨e, he⟩ ↦
    not_lt_of_ge (totalDeg_natToTotalDeg_nonneg e) (he ▸ hγ)

/-- Section 2.1.5 (`main.tex:536`): when `i ≠ j` and `R` is nontrivial, `X_i * X_j⁻¹` lies in
`mvLaurentIntegers σ R` but not in the image of `mvPowerSeriesToMvLaurent σ R`. -/
theorem mvLaurentVar_mul_inv_not_mem_range_mvPowerSeries [Nontrivial R] {i j : σ} (hij : i ≠ j) :
    mvLaurentVar (R := R) i *
      (((mvLaurentVarUnit (R := R) j)⁻¹ : (MvLaurentSeries σ R)ˣ) : MvLaurentSeries σ R) ∉
      Set.range (mvPowerSeriesToMvLaurent σ R) := by
  rintro ⟨P, hP⟩
  have hγ_not : TotalDeg.ofFinsupp (Finsupp.single i 1) +
      TotalDeg.ofFinsupp (Finsupp.single j (-1)) ∉ Set.range (natToTotalDeg (σ := σ)) := by
    rintro ⟨e, he⟩
    have hj := congrArg (fun g : TotalDeg σ ↦ g.toFinsupp j) he
    simp only [natToTotalDeg, AddMonoidHom.coe_mk, ZeroHom.coe_mk, TotalDeg.toFinsupp_ofFinsupp,
      TotalDeg.toFinsupp_add, Finsupp.add_apply, Finsupp.mapRange_apply,
      Finsupp.single_eq_of_ne hij.symm, Finsupp.single_eq_same, zero_add] at hj
    omega
  have h0 := coeff_mvPowerSeriesToMvLaurent_of_notMem P hγ_not
  rw [hP, mvLaurentVar, mvLaurentVarUnit_inv_val, HahnSeries.single_mul_single, mul_one,
    HahnSeries.coeff_single_same] at h0
  exact one_ne_zero h0

end MvPowerSeriesProps

/-- `mvPowerSeriesToMvLaurent σ R` is injective. -/
theorem mvPowerSeriesToMvLaurent_injective (σ R : Type*) [Finite σ] [CommRing R] :
    Function.Injective (mvPowerSeriesToMvLaurent σ R) := fun P Q h ↦ by
  ext d; rw [← coeff_mvPowerSeriesToMvLaurent_natToTotalDeg P d,
    ← coeff_mvPowerSeriesToMvLaurent_natToTotalDeg Q d, h]

section MvPowerSeriesContinuity
open scoped MvPowerSeries.WithPiTopology

/-- Continuity of `mvPowerSeriesToMvLaurent σ R` for `MvPowerSeries.WithPiTopology`. -/
theorem continuous_mvPowerSeriesToMvLaurent (σ R : Type*) [Finite σ] [CommRing R]
    [TopologicalSpace R] [DiscreteTopology R] : Continuous (mvPowerSeriesToMvLaurent σ R) :=
  continuous_mvPowerSeriesEvalHom isBounded_range_C _

end MvPowerSeriesContinuity

section PowerSeriesSingle
variable {σ R : Type*} [CommRing R]

/-- Canonical ring homomorphism `PowerSeries R →+* MvLaurentSeries σ R` sending `X` to
`mvLaurentVar i` (valid for arbitrary `σ`). -/
noncomputable def powerSeriesToMvLaurentSingle (i : σ) : PowerSeries R →+* MvLaurentSeries σ R :=
  powerSeriesEvalHom (f := HahnSeries.C (Γ := TotalDeg σ) (R := R)) isBounded_range_C
    (isTopologicallyNilpotent_mvLaurentVar i)

/-- `powerSeriesToMvLaurentSingle i` maps `PowerSeries.C r` to `HahnSeries.C r`. -/
@[simp] theorem powerSeriesToMvLaurentSingle_C (i : σ) (r : R) :
    powerSeriesToMvLaurentSingle (σ := σ) i (PowerSeries.C r) = HahnSeries.C r :=
  powerSeriesEvalHom_C isBounded_range_C _ r

/-- `powerSeriesToMvLaurentSingle i` maps `PowerSeries.X` to `mvLaurentVar i`. -/
@[simp] theorem powerSeriesToMvLaurentSingle_X (i : σ) :
    powerSeriesToMvLaurentSingle (σ := σ) (R := R) i PowerSeries.X = mvLaurentVar i :=
  powerSeriesEvalHom_X isBounded_range_C _

private lemma summable_powerSeriesToMvLaurentSingle_term (i : σ) (P : PowerSeries R) :
    Summable (fun n : ℕ ↦ (HahnSeries.single (TotalDeg.ofFinsupp (Finsupp.single i (n : ℤ)))
      (PowerSeries.coeff n P) : MvLaurentSeries σ R)) :=
  summable_iff_tendsto_atTop_zero.mpr <|
    (isBounded_range_C.tendsto_mul (isTopologicallyNilpotent_mvLaurentVar (R := R) i)
      (Filter.Eventually.of_forall fun _ : ℕ ↦ Set.mem_range_self _)).congr fun _ ↦ by
        rw [mul_comm, hahnC_mul_mvLaurentVar_pow]

private lemma powerSeriesToMvLaurentSingle_eq_tsum (i : σ) (P : PowerSeries R) :
    powerSeriesToMvLaurentSingle i P = ∑' k : ℕ,
      (HahnSeries.single (TotalDeg.ofFinsupp (Finsupp.single i (k : ℤ)))
        (PowerSeries.coeff k P) : MvLaurentSeries σ R) :=
  (powerSeriesEvalHom_apply ..).trans <| tsum_congr fun k ↦ hahnC_mul_mvLaurentVar_pow i _ k

/-- Extracting the coefficient at `Finsupp.single i n` recovers `PowerSeries.coeff n P`. -/
@[simp] theorem coeff_powerSeriesToMvLaurentSingle_nat (i : σ) (P : PowerSeries R) (n : ℕ) :
    (powerSeriesToMvLaurentSingle i P).coeff (TotalDeg.ofFinsupp (Finsupp.single i (n : ℤ))) =
      PowerSeries.coeff n P :=
  powerSeriesToMvLaurentSingle_eq_tsum i P ▸ coeff_tsum_single_of_injective
    (fun _ _ h ↦ by simpa using congrArg (fun g : TotalDeg σ ↦ g.toFinsupp i) h)
    (summable_powerSeriesToMvLaurentSingle_term i P) n

/-- `powerSeriesToMvLaurentSingle i P` vanishes outside `{Finsupp.single i n | n : ℕ}`. -/
theorem coeff_powerSeriesToMvLaurentSingle_of_notMem (i : σ) (P : PowerSeries R) {γ : TotalDeg σ}
    (hγ : ∀ n : ℕ, γ ≠ TotalDeg.ofFinsupp (Finsupp.single i (n : ℤ))) :
    (powerSeriesToMvLaurentSingle i P).coeff γ = 0 :=
  powerSeriesToMvLaurentSingle_eq_tsum i P ▸ coeff_tsum_single_of_notMem
    (summable_powerSeriesToMvLaurentSingle_term i P) fun ⟨n, hn⟩ ↦ hγ n hn.symm

/-- `powerSeriesToMvLaurentSingle i` is injective. -/
theorem powerSeriesToMvLaurentSingle_injective (i : σ) :
    Function.Injective (powerSeriesToMvLaurentSingle (σ := σ) (R := R) i) := fun P Q h ↦ by
  ext n; rw [← coeff_powerSeriesToMvLaurentSingle_nat i P n,
    ← coeff_powerSeriesToMvLaurentSingle_nat i Q n, h]

/-- The image of `PowerSeries R` under `powerSeriesToMvLaurentSingle i` lies in
`mvLaurentIntegers σ R`. -/
theorem powerSeriesToMvLaurentSingle_mem_integers (i : σ) (P : PowerSeries R) :
    powerSeriesToMvLaurentSingle i P ∈ mvLaurentIntegers σ R := fun _ hγ ↦
  coeff_powerSeriesToMvLaurentSingle_of_notMem i P fun _ heq ↦ by
    rw [heq, totalDeg_single] at hγ; omega

end PowerSeriesSingle

/-- Canonical embedding `PowerSeries R →+* MvLaurentSeries Unit R`. -/
noncomputable def powerSeriesToMvLaurent (R : Type*) [CommRing R] :
    PowerSeries R →+* MvLaurentSeries Unit R := powerSeriesToMvLaurentSingle ()

section PowerSeriesContinuity
open scoped PowerSeries.WithPiTopology

/-- Continuity of `powerSeriesToMvLaurentSingle i` for `PowerSeries.WithPiTopology`. -/
theorem continuous_powerSeriesToMvLaurentSingle {σ R : Type*} [CommRing R]
    [TopologicalSpace R] [DiscreteTopology R] (i : σ) :
    Continuous (powerSeriesToMvLaurentSingle (σ := σ) (R := R) i) :=
  continuous_powerSeriesEvalHom (S := MvLaurentSeries σ R)
    isBounded_range_C (isTopologicallyNilpotent_mvLaurentVar i)

/-- Continuity of `powerSeriesToMvLaurent R` for `PowerSeries.WithPiTopology`. -/
theorem continuous_powerSeriesToMvLaurent (R : Type*) [CommRing R]
    [TopologicalSpace R] [DiscreteTopology R] : Continuous (powerSeriesToMvLaurent R) :=
  continuous_powerSeriesToMvLaurentSingle ()

end PowerSeriesContinuity

end IntegersAndPowerSeries

end Papers.arxiv_2607_01544
