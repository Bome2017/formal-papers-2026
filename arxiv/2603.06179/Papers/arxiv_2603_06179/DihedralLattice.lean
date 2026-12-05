module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Ballal, Tushar Halder, "On Posets of
   Classes of Subgroups with Same Set of Orders of Elements", arXiv:2603.06179,
   https://arxiv.org/abs/2603.06179v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06179.Defs
public import Papers.arxiv_2603_06179.GroupPosets
public import Papers.arxiv_2603_06179.DihedralSubgroups
public import Papers.arxiv_2603_06179.DihedralClassCode
public import PaperLib.Order.Lattice.ModularHeightTwo
public import PaperLib.Algebra.Universal.DuallyBrouwerian

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Lattice Structure, Examples, and Odd-Order Distributivity for Dihedral Order-Class Posets

This module establishes the lattice structure on `OrderClassPoset (DihedralGroup n)` for `0 < n`,
derives explicit join and meet formulas across all subgroup cases, formalizes the prime-power,
two-prime, and odd-prime examples, and proves that `OrderClassPoset (DihedralGroup n)` is a
distributive lattice isomorphic to `DivisorLattice n × Fin 2` (and `DivisorLattice (2 * n)`) for
every odd `n > 0`, formalized under standard Lean axioms (`arXiv:2603.06179v1`).

## Main declarations

* `Papers.arxiv_2603_06179.orderClassPosetDihedralLattice`,
  `Papers.arxiv_2603_06179.orderClassPosetDihedralLattice_le_iff`,
  `Papers.arxiv_2603_06179.sup_mk_code`, `Papers.arxiv_2603_06179.inf_mk_code`,
  `Papers.arxiv_2603_06179.isLUB_pair_orderClassPoset_dihedral`,
  `Papers.arxiv_2603_06179.isGLB_pair_orderClassPoset_dihedral`, and
  `Papers.arxiv_2603_06179.exists_subgroup_elemOrderSet_eq_lubTarget_dihedral` /
  `Papers.arxiv_2603_06179.exists_subgroup_elemOrderSet_eq_glbTarget_dihedral`: lattice
  structure on `OrderClassPoset (DihedralGroup n)` (`0 < n`) and explicit join/meet formulas.
* `Papers.arxiv_2603_06179.orderClassPosetDihedralOddOrderIsoProd`,
  `Papers.arxiv_2603_06179.orderClassPosetDihedralOddOrderIsoDivisorLattice`,
  `Papers.arxiv_2603_06179.isDistribLattice_orderClassPoset_dihedral_of_odd`, and
  `Papers.arxiv_2603_06179.orderClassPosetDihedralDistribLatticeOfOdd`: order isomorphisms
  `OrderClassPoset (DihedralGroup n) ≃o DivisorLattice n × Fin 2 ≃o DivisorLattice (2 * n)`
  and distributivity for odd `n > 0`.
* `Papers.arxiv_2603_06179.orderIsoFinOfDihedralPowTwo`,
  `Papers.arxiv_2603_06179.orderClassPosetDihedralPrimeMulOrderIsoSetFinThree`,
  `Papers.arxiv_2603_06179.orderClassPosetDihedralPrimeOrderIsoModularMFinTwo`,
  `Papers.arxiv_2603_06179.orderClassPosetDihedralPrimeOrderIsoModularMUnitSum`,
  `Papers.arxiv_2603_06179.orderClassPosetDihedralPrimeOrderIsoBoolProdBool`, and
  `Papers.arxiv_2603_06179.orderClassPosetDihedralPrimePowOrderIsoDivisorLattice`: explicit
  order isomorphisms for `2 ^ α` (`1 ≤ α`), `p₁ * p₂`, `p`, and `p ^ α`.

## Source correspondence

* Section 2, Theorem 2.5 (`paper2.tex`, lines 128–199): `orderClassPosetDihedralLattice`,
  `isLUB_pair_orderClassPoset_dihedral`, `isGLB_pair_orderClassPoset_dihedral`,
  `exists_subgroup_elemOrderSet_eq_lubTarget_dihedral`,
  `exists_subgroup_elemOrderSet_eq_glbTarget_dihedral`, and explicit Case 1, 2.1, 2.2, 3 join/meet
  equations `sup_mk_*` and `inf_mk_*`.
* Section 2, Examples 1–3 (`paper2.tex`, lines 200–204): `orderIsoFinOfDihedralPowTwo`
  (Example 1, repaired for `1 ≤ α`), `orderClassPosetDihedralPrimeMulOrderIsoSetFinThree`
  (Example 2), `orderClassPosetDihedralPrimeOrderIsoModularMFinTwo` and
  `orderClassPosetDihedralPrimePowOrderIsoDivisorLattice` (Example 3).
* Section 2, Theorem 2.6 (`paper2.tex`, lines 206–221):
  `orderClassPosetDihedralOddOrderIsoProd`, `orderClassPosetDihedralOddOrderIsoDivisorLattice`,
  `isDistribLattice_orderClassPoset_dihedral_of_odd`,
  `orderClassPosetDihedralDistribLatticeOfOdd`.

## Formalization notes

* Section 2, Theorem 2.5 proof, Case 3 (`paper2.tex`, line 190): the stated meet subgroup omits
  the reflection generator `s`; `inf_mk_refl_refl` uses the corrected Type (2) representative
  `reflDihedralSubgroup n (Nat.lcm d₁ d₂) 0`.
* Section 2, Examples, item 1 (`paper2.tex`, line 201): `C_{α+1}` requires `1 ≤ α`
  (`orderIsoFinOfDihedralPowTwo`), whereas at `α = 0` (`DihedralGroup 1`) the poset has `2`
  elements (`Errata.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2603_06179

/-! ### 1. Lattice Structure and Binary Operations on `OrderClassPoset (DihedralGroup n)` -/

/-- Canonical lattice structure on `OrderClassPoset (DihedralGroup n)` for `0 < n`, transported
along `orderClassPosetDihedralOrderIso hn` while keeping `toPartialOrder` definitionally equal to
`OrderClassPoset.instPartialOrder (DihedralGroup n)`. -/
@[instance_reducible]
noncomputable def orderClassPosetDihedralLattice {n : ℕ} (hn : 0 < n) :
    Lattice (OrderClassPoset (DihedralGroup n)) :=
  let e := orderClassPosetDihedralOrderIso hn
  let _ : Max (OrderClassPoset (DihedralGroup n)) := ⟨fun a b => e.symm (e a ⊔ e b)⟩
  let _ : Min (OrderClassPoset (DihedralGroup n)) := ⟨fun a b => e.symm (e a ⊓ e b)⟩
  e.injective.lattice e (fun {_ _} => e.map_rel_iff) (fun {_ _} => e.lt_iff_lt)
    (fun _ _ => e.apply_symm_apply _) (fun _ _ => e.apply_symm_apply _)

/-- The underlying `PartialOrder` of `orderClassPosetDihedralLattice hn` agrees definitionally
with `OrderClassPoset.instPartialOrder (DihedralGroup n)`. -/
theorem orderClassPosetDihedralLattice_toPartialOrder {n : ℕ} (hn : 0 < n) :
    (orderClassPosetDihedralLattice hn).toPartialOrder =
      OrderClassPoset.instPartialOrder (DihedralGroup n) :=
  rfl

/-- The `≤` relation of `orderClassPosetDihedralLattice hn` coincides with the canonical order on
`OrderClassPoset (DihedralGroup n)`. -/
@[simp]
theorem orderClassPosetDihedralLattice_le_iff {n : ℕ} (hn : 0 < n)
    (a b : OrderClassPoset (DihedralGroup n)) :
    @LE.le (OrderClassPoset (DihedralGroup n)) (orderClassPosetDihedralLattice hn).toLE a b ↔
      a ≤ b :=
  Iff.rfl

/-- Existence of a `Lattice` structure on `OrderClassPoset (DihedralGroup n)` (`0 < n`) whose
underlying `PartialOrder` equals `OrderClassPoset.instPartialOrder (DihedralGroup n)`. -/
theorem nonempty_lattice_orderClassPoset_dihedral {n : ℕ} (hn : 0 < n) :
    ∃ L : Lattice (OrderClassPoset (DihedralGroup n)),
      L.toPartialOrder = OrderClassPoset.instPartialOrder (DihedralGroup n) :=
  ⟨orderClassPosetDihedralLattice hn, rfl⟩

/-- Binary join of canonical code representatives in `OrderClassPoset (DihedralGroup n)` agrees
with the join in `DihedralClassCode n`. -/
@[simp]
theorem sup_mk_code {n : ℕ} (hn : 0 < n) (c₁ c₂ : DihedralClassCode n) :
    @Max.max (OrderClassPoset (DihedralGroup n))
        (orderClassPosetDihedralLattice hn).toSemilatticeSup.toMax
        (OrderClassPoset.mk (codeToSubgroup n c₁))
        (OrderClassPoset.mk (codeToSubgroup n c₂)) =
      OrderClassPoset.mk (codeToSubgroup n (c₁ ⊔ c₂)) := by
  let _ := orderClassPosetDihedralLattice hn
  change (orderClassPosetDihedralOrderIso hn).symm
      (orderClassPosetDihedralOrderIso hn ((orderClassPosetDihedralOrderIso hn).symm c₁) ⊔
        orderClassPosetDihedralOrderIso hn ((orderClassPosetDihedralOrderIso hn).symm c₂)) = _
  rw [(orderClassPosetDihedralOrderIso hn).apply_symm_apply,
    (orderClassPosetDihedralOrderIso hn).apply_symm_apply]
  rfl

/-- Binary meet of canonical code representatives in `OrderClassPoset (DihedralGroup n)` agrees
with the meet in `DihedralClassCode n`. -/
@[simp]
theorem inf_mk_code {n : ℕ} (hn : 0 < n) (c₁ c₂ : DihedralClassCode n) :
    @Min.min (OrderClassPoset (DihedralGroup n))
        (orderClassPosetDihedralLattice hn).toSemilatticeInf.toMin
        (OrderClassPoset.mk (codeToSubgroup n c₁))
        (OrderClassPoset.mk (codeToSubgroup n c₂)) =
      OrderClassPoset.mk (codeToSubgroup n (c₁ ⊓ c₂)) := by
  let _ := orderClassPosetDihedralLattice hn
  change (orderClassPosetDihedralOrderIso hn).symm
      (orderClassPosetDihedralOrderIso hn ((orderClassPosetDihedralOrderIso hn).symm c₁) ⊓
        orderClassPosetDihedralOrderIso hn ((orderClassPosetDihedralOrderIso hn).symm c₂)) = _
  rw [(orderClassPosetDihedralOrderIso hn).apply_symm_apply,
    (orderClassPosetDihedralOrderIso hn).apply_symm_apply]
  rfl

/-- `orderClassPosetDihedralOrderIso hn` preserves binary joins with respect to
`orderClassPosetDihedralLattice hn`. -/
theorem orderClassPosetDihedralOrderIso_map_sup {n : ℕ} (hn : 0 < n)
    (a b : OrderClassPoset (DihedralGroup n)) :
    orderClassPosetDihedralOrderIso hn
        (@Max.max (OrderClassPoset (DihedralGroup n))
          (orderClassPosetDihedralLattice hn).toSemilatticeSup.toMax a b) =
      orderClassPosetDihedralOrderIso hn a ⊔ orderClassPosetDihedralOrderIso hn b := by
  let _ := orderClassPosetDihedralLattice hn
  exact OrderIso.map_sup (orderClassPosetDihedralOrderIso hn) a b

/-- `orderClassPosetDihedralOrderIso hn` preserves binary meets with respect to
`orderClassPosetDihedralLattice hn`. -/
theorem orderClassPosetDihedralOrderIso_map_inf {n : ℕ} (hn : 0 < n)
    (a b : OrderClassPoset (DihedralGroup n)) :
    orderClassPosetDihedralOrderIso hn
        (@Min.min (OrderClassPoset (DihedralGroup n))
          (orderClassPosetDihedralLattice hn).toSemilatticeInf.toMin a b) =
      orderClassPosetDihedralOrderIso hn a ⊓ orderClassPosetDihedralOrderIso hn b := by
  let _ := orderClassPosetDihedralLattice hn
  exact OrderIso.map_inf (orderClassPosetDihedralOrderIso hn) a b

/-- Every pair `{a, b}` in `OrderClassPoset (DihedralGroup n)` (`0 < n`) admits a least upper
bound in `OrderClassPoset (DihedralGroup n)`. -/
theorem isLUB_pair_orderClassPoset_dihedral {n : ℕ} (hn : 0 < n)
    (a b : OrderClassPoset (DihedralGroup n)) :
    ∃ c : OrderClassPoset (DihedralGroup n),
      IsLUB ({a, b} : Set (OrderClassPoset (DihedralGroup n))) c := by
  let _ := orderClassPosetDihedralLattice hn
  exact ⟨a ⊔ b, isLUB_pair⟩

/-- Every pair `{a, b}` in `OrderClassPoset (DihedralGroup n)` (`0 < n`) admits a greatest lower
bound in `OrderClassPoset (DihedralGroup n)`. -/
theorem isGLB_pair_orderClassPoset_dihedral {n : ℕ} (hn : 0 < n)
    (a b : OrderClassPoset (DihedralGroup n)) :
    ∃ c : OrderClassPoset (DihedralGroup n),
      IsGLB ({a, b} : Set (OrderClassPoset (DihedralGroup n))) c := by
  let _ := orderClassPosetDihedralLattice hn
  exact ⟨a ⊓ b, isGLB_pair⟩

/-- For any subgroups `H, K ≤ DihedralGroup n` (`0 < n`), there exists a subgroup
`L' ≤ DihedralGroup n` with `elemOrderSet L' = OrderClassPoset.lubTarget H K`. -/
theorem exists_subgroup_elemOrderSet_eq_lubTarget_dihedral {n : ℕ} (hn : 0 < n)
    (H K : Subgroup (DihedralGroup n)) :
    ∃ L' : Subgroup (DihedralGroup n), elemOrderSet L' = OrderClassPoset.lubTarget H K :=
  (OrderClassPoset.exists_isLUB_pair_iff H K).mp
    (isLUB_pair_orderClassPoset_dihedral hn (OrderClassPoset.mk H) (OrderClassPoset.mk K))

/-- For any subgroups `H, K ≤ DihedralGroup n` (`0 < n`), there exists a subgroup
`L'' ≤ DihedralGroup n` with `elemOrderSet L'' = OrderClassPoset.glbTarget H K`. -/
theorem exists_subgroup_elemOrderSet_eq_glbTarget_dihedral {n : ℕ} (hn : 0 < n)
    (H K : Subgroup (DihedralGroup n)) :
    ∃ L'' : Subgroup (DihedralGroup n), elemOrderSet L'' = OrderClassPoset.glbTarget H K :=
  (OrderClassPoset.exists_isGLB_pair_iff H K).mp
    (isGLB_pair_orderClassPoset_dihedral hn (OrderClassPoset.mk H) (OrderClassPoset.mk K))

/-- The canonical subgroup representative of `subgroupClassCode hn H ⊔ subgroupClassCode hn K`
realizes `OrderClassPoset.lubTarget H K`. -/
theorem elemOrderSet_codeToSubgroup_sup_eq_lubTarget {n : ℕ} (hn : 0 < n)
    (H K : Subgroup (DihedralGroup n)) :
    elemOrderSet (codeToSubgroup n (subgroupClassCode hn H ⊔ subgroupClassCode hn K)) =
      OrderClassPoset.lubTarget H K := by
  rw [← OrderClassPoset.isLUB_pair_mk_iff]
  let _ := orderClassPosetDihedralLattice hn
  have hsup : OrderClassPoset.mk H ⊔ OrderClassPoset.mk K =
      OrderClassPoset.mk (codeToSubgroup n (subgroupClassCode hn H ⊔ subgroupClassCode hn K)) := by
    apply (orderClassPosetDihedralOrderIso hn).injective
    rw [orderClassPosetDihedralOrderIso_map_sup, orderClassPosetDihedralOrderIso_mk,
      orderClassPosetDihedralOrderIso_mk, ← orderClassPosetDihedralOrderIso_symm_apply hn,
      (orderClassPosetDihedralOrderIso hn).apply_symm_apply]
  exact hsup ▸ isLUB_pair

/-- The canonical subgroup representative of `subgroupClassCode hn H ⊓ subgroupClassCode hn K`
realizes `OrderClassPoset.glbTarget H K`. -/
theorem elemOrderSet_codeToSubgroup_inf_eq_glbTarget {n : ℕ} (hn : 0 < n)
    (H K : Subgroup (DihedralGroup n)) :
    elemOrderSet (codeToSubgroup n (subgroupClassCode hn H ⊓ subgroupClassCode hn K)) =
      OrderClassPoset.glbTarget H K := by
  rw [← OrderClassPoset.isGLB_pair_mk_iff]
  let _ := orderClassPosetDihedralLattice hn
  have hinf : OrderClassPoset.mk H ⊓ OrderClassPoset.mk K =
      OrderClassPoset.mk (codeToSubgroup n (subgroupClassCode hn H ⊓ subgroupClassCode hn K)) := by
    apply (orderClassPosetDihedralOrderIso hn).injective
    rw [orderClassPosetDihedralOrderIso_map_inf, orderClassPosetDihedralOrderIso_mk,
      orderClassPosetDihedralOrderIso_mk, ← orderClassPosetDihedralOrderIso_symm_apply hn,
      (orderClassPosetDihedralOrderIso hn).apply_symm_apply]
  exact hinf ▸ isGLB_pair

/-- Case 1 join equation in `OrderClassPoset (DihedralGroup n)`: for Type (1) subgroups of odd
order (`Odd (n / d₁)` and `Odd (n / d₂)`), their join is represented by
`rotSubgroup n (Nat.gcd d₁ d₂)`. -/
theorem sup_mk_rotSubgroup_rotSubgroup {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n)
    (hd₂ : d₂ ∣ n) (ho₁ : Odd (n / d₁)) (ho₂ : Odd (n / d₂)) :
    @Max.max (OrderClassPoset (DihedralGroup n))
        (orderClassPosetDihedralLattice hn).toSemilatticeSup.toMax
        (OrderClassPoset.mk (rotSubgroup n d₁)) (OrderClassPoset.mk (rotSubgroup n d₂)) =
      OrderClassPoset.mk (rotSubgroup n (Nat.gcd d₁ d₂)) := by
  let _ := orderClassPosetDihedralLattice hn
  exact isLUB_pair.unique (OrderClassPoset.isLUB_pair_mk_rotSubgroup_rotSubgroup hn hd₁ hd₂ ho₁ ho₂)

/-- Case 1 meet equation in `OrderClassPoset (DihedralGroup n)`: for Type (1) subgroups of odd
order (`Odd (n / d₁)` and `Odd (n / d₂)`), their meet is represented by
`rotSubgroup n (Nat.lcm d₁ d₂)`. -/
theorem inf_mk_rotSubgroup_rotSubgroup {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n)
    (hd₂ : d₂ ∣ n) (ho₁ : Odd (n / d₁)) (ho₂ : Odd (n / d₂)) :
    @Min.min (OrderClassPoset (DihedralGroup n))
        (orderClassPosetDihedralLattice hn).toSemilatticeInf.toMin
        (OrderClassPoset.mk (rotSubgroup n d₁)) (OrderClassPoset.mk (rotSubgroup n d₂)) =
      OrderClassPoset.mk (rotSubgroup n (Nat.lcm d₁ d₂)) := by
  let _ := orderClassPosetDihedralLattice hn
  exact isGLB_pair.unique (OrderClassPoset.isGLB_pair_mk_rotSubgroup_rotSubgroup hn hd₁ hd₂ ho₁ ho₂)

/-- Case 2.1 join equation: for `rotSubgroup n d₁` (`Odd (n / d₁)`) and any subgroup `K` with
`elemOrderSet K = {1, 2}`, their join is `OrderClassPoset.mk (reflDihedralSubgroup n d₁ 0)`. -/
theorem sup_mk_rotSubgroup_of_elemOrderSet_eq_one_two {n d₁ : ℕ} (hn : 0 < n)
    (hd₁ : d₁ ∣ n) (ho₁ : Odd (n / d₁)) {K : Subgroup (DihedralGroup n)}
    (hK : elemOrderSet K = {1, 2}) :
    @Max.max (OrderClassPoset (DihedralGroup n))
        (orderClassPosetDihedralLattice hn).toSemilatticeSup.toMax
        (OrderClassPoset.mk (rotSubgroup n d₁)) (OrderClassPoset.mk K) =
      OrderClassPoset.mk (reflDihedralSubgroup n d₁ 0) := by
  let _ := orderClassPosetDihedralLattice hn
  exact isLUB_pair.unique
    (OrderClassPoset.isLUB_pair_mk_rotSubgroup_of_elemOrderSet_eq_one_two hn hd₁ ho₁ hK)

/-- Case 2.1 meet equation: for `rotSubgroup n d₁` (`Odd (n / d₁)`) and any subgroup `K` with
`elemOrderSet K = {1, 2}`, their meet is `OrderClassPoset.mk ⊥`. -/
theorem inf_mk_rotSubgroup_of_elemOrderSet_eq_one_two {n d₁ : ℕ} (hn : 0 < n)
    (hd₁ : d₁ ∣ n) (ho₁ : Odd (n / d₁)) {K : Subgroup (DihedralGroup n)}
    (hK : elemOrderSet K = {1, 2}) :
    @Min.min (OrderClassPoset (DihedralGroup n))
        (orderClassPosetDihedralLattice hn).toSemilatticeInf.toMin
        (OrderClassPoset.mk (rotSubgroup n d₁)) (OrderClassPoset.mk K) =
      OrderClassPoset.mk ⊥ := by
  let _ := orderClassPosetDihedralLattice hn
  exact isGLB_pair.unique
    (OrderClassPoset.isGLB_pair_mk_rotSubgroup_of_elemOrderSet_eq_one_two hn hd₁ ho₁ hK)

/-- Case 2 join equation in general form for `rotSubgroup n d₁` (`Odd (n / d₁)`) and
`reflDihedralSubgroup n d₂ i₂`. -/
theorem sup_mk_rotSubgroup_refl {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n)
    (hd₂ : d₂ ∣ n) (ho₁ : Odd (n / d₁)) (i₂ : ℕ) :
    @Max.max (OrderClassPoset (DihedralGroup n))
        (orderClassPosetDihedralLattice hn).toSemilatticeSup.toMax
        (OrderClassPoset.mk (rotSubgroup n d₁))
        (OrderClassPoset.mk (reflDihedralSubgroup n d₂ i₂)) =
      OrderClassPoset.mk (reflDihedralSubgroup n (n / Nat.lcm (n / d₁) (normDiv (n / d₂))) 0) := by
  let _ := orderClassPosetDihedralLattice hn
  exact isLUB_pair.unique (OrderClassPoset.isLUB_pair_mk_rotSubgroup_refl hn hd₁ hd₂ ho₁ i₂)

/-- Case 2.2 join equation when `n / d₂ ≠ 2`: the join simplifies to
`OrderClassPoset.mk (reflDihedralSubgroup n (Nat.gcd d₁ d₂) 0)`. -/
theorem sup_mk_rotSubgroup_refl_of_ne_two {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n)
    (hd₂ : d₂ ∣ n) (ho₁ : Odd (n / d₁)) (hne₂ : n / d₂ ≠ 2) (i₂ : ℕ) :
    @Max.max (OrderClassPoset (DihedralGroup n))
        (orderClassPosetDihedralLattice hn).toSemilatticeSup.toMax
        (OrderClassPoset.mk (rotSubgroup n d₁))
        (OrderClassPoset.mk (reflDihedralSubgroup n d₂ i₂)) =
      OrderClassPoset.mk (reflDihedralSubgroup n (Nat.gcd d₁ d₂) 0) := by
  let _ := orderClassPosetDihedralLattice hn
  exact isLUB_pair.unique
    (OrderClassPoset.isLUB_pair_mk_rotSubgroup_refl_of_ne_two hn hd₁ hd₂ ho₁ hne₂ i₂)

/-- Case 2 meet equation for `rotSubgroup n d₁` (`Odd (n / d₁)`) and
`reflDihedralSubgroup n d₂ i₂`. -/
theorem inf_mk_rotSubgroup_refl {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n)
    (hd₂ : d₂ ∣ n) (ho₁ : Odd (n / d₁)) (i₂ : ℕ) :
    @Min.min (OrderClassPoset (DihedralGroup n))
        (orderClassPosetDihedralLattice hn).toSemilatticeInf.toMin
        (OrderClassPoset.mk (rotSubgroup n d₁))
        (OrderClassPoset.mk (reflDihedralSubgroup n d₂ i₂)) =
      OrderClassPoset.mk (rotSubgroup n (Nat.lcm d₁ d₂)) := by
  let _ := orderClassPosetDihedralLattice hn
  exact isGLB_pair.unique (OrderClassPoset.isGLB_pair_mk_rotSubgroup_refl hn hd₁ hd₂ ho₁ i₂)

/-- Case 3 join equation in general form for two classes containing elements of order `2`. -/
theorem sup_mk_refl_refl {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n)
    (i₁ i₂ : ℕ) :
    @Max.max (OrderClassPoset (DihedralGroup n))
        (orderClassPosetDihedralLattice hn).toSemilatticeSup.toMax
        (OrderClassPoset.mk (reflDihedralSubgroup n d₁ i₁))
        (OrderClassPoset.mk (reflDihedralSubgroup n d₂ i₂)) =
      OrderClassPoset.mk
        (reflDihedralSubgroup n (n / Nat.lcm (normDiv (n / d₁)) (normDiv (n / d₂))) 0) := by
  let _ := orderClassPosetDihedralLattice hn
  exact isLUB_pair.unique (OrderClassPoset.isLUB_pair_mk_refl_refl hn hd₁ hd₂ i₁ i₂)

/-- Case 3 join equation specialized to `n / d₁ ≠ 2` and `n / d₂ ≠ 2`. -/
theorem sup_mk_refl_refl_of_ne_two {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n)
    (hne₁ : n / d₁ ≠ 2) (hne₂ : n / d₂ ≠ 2) (i₁ i₂ : ℕ) :
    @Max.max (OrderClassPoset (DihedralGroup n))
        (orderClassPosetDihedralLattice hn).toSemilatticeSup.toMax
        (OrderClassPoset.mk (reflDihedralSubgroup n d₁ i₁))
        (OrderClassPoset.mk (reflDihedralSubgroup n d₂ i₂)) =
      OrderClassPoset.mk (reflDihedralSubgroup n (Nat.gcd d₁ d₂) 0) := by
  let _ := orderClassPosetDihedralLattice hn
  exact isLUB_pair.unique
    (OrderClassPoset.isLUB_pair_mk_refl_refl_of_ne_two hn hd₁ hd₂ hne₁ hne₂ i₁ i₂)

/-- Case 3 meet equation in repaired Type (2) form: the meet of two classes containing `2` is
represented by `reflDihedralSubgroup n (Nat.lcm d₁ d₂) 0`. -/
theorem inf_mk_refl_refl {n d₁ d₂ : ℕ} (hn : 0 < n) (hd₁ : d₁ ∣ n) (hd₂ : d₂ ∣ n)
    (i₁ i₂ : ℕ) :
    @Min.min (OrderClassPoset (DihedralGroup n))
        (orderClassPosetDihedralLattice hn).toSemilatticeInf.toMin
        (OrderClassPoset.mk (reflDihedralSubgroup n d₁ i₁))
        (OrderClassPoset.mk (reflDihedralSubgroup n d₂ i₂)) =
      OrderClassPoset.mk (reflDihedralSubgroup n (Nat.lcm d₁ d₂) 0) := by
  let _ := orderClassPosetDihedralLattice hn
  exact isGLB_pair.unique (OrderClassPoset.isGLB_pair_mk_refl_refl hn hd₁ hd₂ i₁ i₂)

/-! ### 2. Divisor-Lattice Isomorphism Helpers -/

/-- For any prime `p` and exponent `α : ℕ`, `DivisorLattice (p ^ α)` is order-isomorphic to
`Fin (α + 1)`, recalled from `Order.DivisorLattice.primePowOrderIsoFin`. -/
noncomputable def divisorLatticePrimePowOrderIsoFin {p : ℕ} (hp : p.Prime) (α : ℕ) :
    DivisorLattice (p ^ α) ≃o Fin (α + 1) :=
  PaperLib.Order.DivisorLattice.primePowOrderIsoFin hp α

/-- `DivisorLattice 2` is order-isomorphic to `Fin 2`, recalled from
`Order.DivisorLattice.twoOrderIsoFinTwo`. -/
noncomputable def divisorLatticeTwoOrderIsoFinTwo : DivisorLattice 2 ≃o Fin 2 :=
  PaperLib.Order.DivisorLattice.twoOrderIsoFinTwo

/-- For positive coprime integers `m, k : ℕ`, `DivisorLattice m × DivisorLattice k` is
order-isomorphic to `DivisorLattice (m * k)`, recalled from
`Order.DivisorLattice.prodOrderIsoMul`. -/
def divisorLatticeProdOrderIsoMul {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (hcop : Nat.Coprime m k) :
    DivisorLattice m × DivisorLattice k ≃o DivisorLattice (m * k) :=
  PaperLib.Order.DivisorLattice.prodOrderIsoMul hm hk hcop

private lemma odd_of_dvd_odd_aux {x y : ℕ} (hy : Odd y) (hxy : x ∣ y) : Odd x := by
  rw [Nat.odd_iff] at hy ⊢
  by_contra h
  have h2y : 2 ∣ y := (Nat.dvd_of_mod_eq_zero (by omega)).trans hxy
  omega

private lemma ne_two_of_odd_aux {x : ℕ} (hx : Odd x) : x ≠ 2 := by
  intro h
  subst h
  exact absurd hx (by decide)

/-! ### 3. Odd-Order Isomorphism and Distributivity -/

/-- For every odd positive integer `n`, `OrderClassPoset (DihedralGroup n)` is order-isomorphic
to `DivisorLattice n × Fin 2`. -/
noncomputable def orderClassPosetDihedralOddOrderIsoProd {n : ℕ} (hn : 0 < n) (hodd : Odd n) :
    OrderClassPoset (DihedralGroup n) ≃o DivisorLattice n × Fin 2 :=
  let toF : DihedralClassCode n → DivisorLattice n × Fin 2 := fun
    | DihedralClassCode.oddRot q hq _ => (⟨q, hq⟩, 0)
    | DihedralClassCode.reflOrEven q hq _ => (⟨q, hq⟩, 1)
  let invF : DivisorLattice n × Fin 2 → DihedralClassCode n := fun (d, i) =>
    have hdo : Odd d.1 := by
      rw [Nat.odd_iff] at hodd ⊢
      by_contra h
      have h2 : 2 ∣ n := (Nat.dvd_of_mod_eq_zero (by omega)).trans (Nat.dvd_of_mem_divisors d.2)
      omega
    if i = 0 then
      DihedralClassCode.oddRot d.1 d.2 hdo
    else
      DihedralClassCode.reflOrEven d.1 d.2 (fun h => by rw [h] at hdo; exact absurd hdo (by decide))
  let eCode : DihedralClassCode n ≃o DivisorLattice n × Fin 2 :=
    { toFun := toF
      invFun := invF
      left_inv := fun c => by cases c <;> rfl
      right_inv := fun (d, i) => by fin_cases i <;> rfl
      map_rel_iff' := fun {a b} => by
        change toF a ≤ toF b ↔ a ≤ b
        cases a <;> cases b <;> dsimp only [toF]
        · exact ⟨fun ⟨h₁, _⟩ => ⟨le_rfl, h₁⟩, fun ⟨_, h₂⟩ => ⟨h₂, le_rfl⟩⟩
        · exact ⟨fun ⟨h₁, _⟩ => ⟨Bool.false_le _, h₁⟩, fun ⟨_, h₂⟩ => ⟨h₂, Fin.zero_le _⟩⟩
        · exact ⟨fun ⟨_, h₂⟩ => by simp at h₂,
            fun ⟨h₁, _⟩ => by have h₁' : true ≤ false := h₁; exact absurd h₁' (by decide)⟩
        · exact ⟨fun ⟨h₁, _⟩ => ⟨le_rfl, h₁⟩, fun ⟨_, h₂⟩ => ⟨h₂, le_rfl⟩⟩ }
  (orderClassPosetDihedralOrderIso hn).trans eCode

/-- First coordinate of `orderClassPosetDihedralOddOrderIsoProd` on `rotSubgroup n d` (`d ∣ n`). -/
@[simp]
theorem val_orderClassPosetDihedralOddOrderIsoProd_rotSubgroup {n d : ℕ} (hn : 0 < n)
    (hodd : Odd n) (hd : d ∣ n) :
    ((orderClassPosetDihedralOddOrderIsoProd hn hodd
      (OrderClassPoset.mk (rotSubgroup n d))).1 : DivisorLattice n).1 = n / d := by
  have hq_odd : Odd (n / d) := odd_of_dvd_odd_aux hodd (Nat.div_dvd_of_dvd hd)
  dsimp only [orderClassPosetDihedralOddOrderIsoProd, OrderIso.trans_apply]
  rw [orderClassPosetDihedralOrderIso_mk_rotSubgroup_of_odd hn hd hq_odd]
  rfl

/-- Second coordinate of `orderClassPosetDihedralOddOrderIsoProd` on `rotSubgroup n d` (`d ∣ n`)
is `0`. -/
@[simp]
theorem snd_orderClassPosetDihedralOddOrderIsoProd_rotSubgroup {n d : ℕ} (hn : 0 < n)
    (hodd : Odd n) (hd : d ∣ n) :
    (orderClassPosetDihedralOddOrderIsoProd hn hodd
      (OrderClassPoset.mk (rotSubgroup n d))).2 = 0 := by
  have hq_odd : Odd (n / d) := odd_of_dvd_odd_aux hodd (Nat.div_dvd_of_dvd hd)
  dsimp only [orderClassPosetDihedralOddOrderIsoProd, OrderIso.trans_apply]
  rw [orderClassPosetDihedralOrderIso_mk_rotSubgroup_of_odd hn hd hq_odd]
  rfl

/-- First coordinate of `orderClassPosetDihedralOddOrderIsoProd` on `reflDihedralSubgroup n d i`
(`d ∣ n`). -/
@[simp]
theorem val_orderClassPosetDihedralOddOrderIsoProd_reflDihedralSubgroup {n d : ℕ} (hn : 0 < n)
    (hodd : Odd n) (hd : d ∣ n) (i : ℕ) :
    ((orderClassPosetDihedralOddOrderIsoProd hn hodd
      (OrderClassPoset.mk (reflDihedralSubgroup n d i))).1 : DivisorLattice n).1 = n / d := by
  have hq_ne : n / d ≠ 2 := ne_two_of_odd_aux (odd_of_dvd_odd_aux hodd (Nat.div_dvd_of_dvd hd))
  dsimp only [orderClassPosetDihedralOddOrderIsoProd, OrderIso.trans_apply]
  rw [orderClassPosetDihedralOrderIso_mk_reflDihedralSubgroup hn hd i]
  exact normDiv_of_ne_two hq_ne

/-- Second coordinate of `orderClassPosetDihedralOddOrderIsoProd` on
`reflDihedralSubgroup n d i` (`d ∣ n`) is `1`. -/
@[simp]
theorem snd_orderClassPosetDihedralOddOrderIsoProd_reflDihedralSubgroup {n d : ℕ} (hn : 0 < n)
    (hodd : Odd n) (hd : d ∣ n) (i : ℕ) :
    (orderClassPosetDihedralOddOrderIsoProd hn hodd
      (OrderClassPoset.mk (reflDihedralSubgroup n d i))).2 = 1 := by
  dsimp only [orderClassPosetDihedralOddOrderIsoProd, OrderIso.trans_apply]
  rw [orderClassPosetDihedralOrderIso_mk_reflDihedralSubgroup hn hd i]
  rfl

/-- For every odd positive integer `n`, `OrderClassPoset (DihedralGroup n)` is order-isomorphic
to `DivisorLattice (2 * n)`. -/
noncomputable def orderClassPosetDihedralOddOrderIsoDivisorLattice {n : ℕ} (hn : 0 < n)
    (hodd : Odd n) :
    OrderClassPoset (DihedralGroup n) ≃o DivisorLattice (2 * n) :=
  let hcop : Nat.Coprime n 2 := by
    refine (Nat.prime_two.coprime_iff_not_dvd.mpr ?_).symm
    rw [Nat.odd_iff] at hodd
    omega
  let eProd : DivisorLattice n × Fin 2 ≃o DivisorLattice n × DivisorLattice 2 :=
    { toEquiv := Equiv.prodCongr (Equiv.refl _) divisorLatticeTwoOrderIsoFinTwo.symm.toEquiv
      map_rel_iff' := by
        simp [Prod.le_def, divisorLatticeTwoOrderIsoFinTwo.symm.map_rel_iff] }
  ((orderClassPosetDihedralOddOrderIsoProd hn hodd).trans eProd).trans
    ((divisorLatticeProdOrderIsoMul hn two_pos hcop).trans
      (PaperLib.Order.DivisorLattice.orderIsoOfEq (Nat.mul_comm n 2)))

/-- `orderClassPosetDihedralOddOrderIsoDivisorLattice` evaluates on `rotSubgroup n d` to
`n / d`. -/
@[simp]
theorem val_orderClassPosetDihedralOddOrderIsoDivisorLattice_rotSubgroup {n d : ℕ} (hn : 0 < n)
    (hodd : Odd n) (hd : d ∣ n) :
    (orderClassPosetDihedralOddOrderIsoDivisorLattice hn hodd
      (OrderClassPoset.mk (rotSubgroup n d))).1 = n / d := by
  simp [orderClassPosetDihedralOddOrderIsoDivisorLattice, divisorLatticeProdOrderIsoMul,
    divisorLatticeTwoOrderIsoFinTwo, hd]

/-- `orderClassPosetDihedralOddOrderIsoDivisorLattice` evaluates on `reflDihedralSubgroup n d i`
to `2 * (n / d)`. -/
@[simp]
theorem val_orderClassPosetDihedralOddOrderIsoDivisorLattice_reflDihedralSubgroup {n d : ℕ}
    (hn : 0 < n) (hodd : Odd n) (hd : d ∣ n) (i : ℕ) :
    (orderClassPosetDihedralOddOrderIsoDivisorLattice hn hodd
      (OrderClassPoset.mk (reflDihedralSubgroup n d i))).1 = 2 * (n / d) := by
  simp [orderClassPosetDihedralOddOrderIsoDivisorLattice, divisorLatticeProdOrderIsoMul,
    divisorLatticeTwoOrderIsoFinTwo, hd, Nat.mul_comm]

/-- For every odd positive integer `n`, `OrderClassPoset (DihedralGroup n)` equipped with
`orderClassPosetDihedralLattice hn` is a distributive lattice (`IsDistribLattice`). -/
theorem isDistribLattice_orderClassPoset_dihedral_of_odd {n : ℕ} (hn : 0 < n) (hodd : Odd n) :
    @IsDistribLattice (OrderClassPoset (DihedralGroup n)) (orderClassPosetDihedralLattice hn) := by
  let _ := orderClassPosetDihedralLattice hn
  exact OrderIso.isDistribLattice
    (orderClassPosetDihedralOddOrderIsoProd hn hodd).symm

/-- Distributive lattice structure on `OrderClassPoset (DihedralGroup n)` for odd `n > 0`,
extending `orderClassPosetDihedralLattice hn`. -/
@[instance_reducible]
noncomputable def orderClassPosetDihedralDistribLatticeOfOdd {n : ℕ} (hn : 0 < n) (hodd : Odd n) :
    DistribLattice (OrderClassPoset (DihedralGroup n)) where
  __ := orderClassPosetDihedralLattice hn
  le_sup_inf :=
    let _ := orderClassPosetDihedralLattice hn
    (isDistribLattice_orderClassPoset_dihedral_of_odd hn hodd).le_sup_inf

/-- The underlying `Lattice` of `orderClassPosetDihedralDistribLatticeOfOdd` equals
`orderClassPosetDihedralLattice hn` definitionally. -/
theorem orderClassPosetDihedralDistribLatticeOfOdd_toLattice {n : ℕ} (hn : 0 < n)
    (hodd : Odd n) :
    (orderClassPosetDihedralDistribLatticeOfOdd hn hodd).toLattice =
      orderClassPosetDihedralLattice hn :=
  rfl

/-! ### 4. Examples: Powers of `2`, Two Odd Primes, and Odd Prime Powers -/

/-- For `1 ≤ α`, `OrderClassPoset (DihedralGroup (2 ^ α))` is order-isomorphic to the chain
`Fin (α + 1)`. -/
noncomputable def orderIsoFinOfDihedralPowTwo {α : ℕ} (hα : 1 ≤ α) :
    OrderClassPoset (DihedralGroup (2 ^ α)) ≃o Fin (α + 1) :=
  have hcard : Nat.card (DihedralGroup (2 ^ α)) = 2 ^ (α + 1) := by
    rw [DihedralGroup.nat_card, pow_succ']
  have hP : IsPGroup 2 (DihedralGroup (2 ^ α)) := IsPGroup.of_card hcard
  have hdvd : 2 ∣ 2 ^ α := dvd_pow_self 2 (by omega)
  have hexp : Monoid.exponent (DihedralGroup (2 ^ α)) = 2 ^ α := by
    rw [DihedralGroup.exponent]
    exact Nat.dvd_antisymm (lcm_dvd dvd_rfl hdvd) (dvd_lcm_left _ _)
  orderIsoFinOfIsPGroupExponentPow Nat.prime_two hP hexp

/-- For `1 ≤ α`, `OrderClassPoset (DihedralGroup (2 ^ α))` is order-isomorphic to
`Fin (α + 1)`. -/
theorem nonempty_orderIsoFin_dihedral_pow_two {α : ℕ} (hα : 1 ≤ α) :
    Nonempty (OrderClassPoset (DihedralGroup (2 ^ α)) ≃o Fin (α + 1)) :=
  ⟨orderIsoFinOfDihedralPowTwo hα⟩

/-- Concrete benchmark: `OrderClassPoset (DihedralGroup 4)` has `3` elements. -/
theorem natCard_orderClassPoset_dihedral_four :
    Nat.card (OrderClassPoset (DihedralGroup 4)) = 3 := by
  change Nat.card (OrderClassPoset (DihedralGroup (2 ^ 2))) = 3
  rw [Nat.card_congr (orderIsoFinOfDihedralPowTwo (α := 2) (by decide)).toEquiv, Nat.card_fin]

private lemma dvd_prime_mul_prime_cases {p₁ p₂ q : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hq : q ∣ p₁ * p₂) :
    q = 1 ∨ q = p₁ ∨ q = p₂ ∨ q = p₁ * p₂ := by
  obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hq
  rcases (Nat.dvd_prime hp₁).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime hp₂).mp hb with rfl | rfl <;> simp

private lemma dvd_prime_mul_prime_iff {p₁ p₂ q₁ q₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hne : p₁ ≠ p₂) (hq₁ : q₁ ∣ p₁ * p₂) (hq₂ : q₂ ∣ p₁ * p₂) :
    q₁ ∣ q₂ ↔ (p₁ ∣ q₁ → p₁ ∣ q₂) ∧ (p₂ ∣ q₁ → p₂ ∣ q₂) := by
  have h12 : ¬ p₁ * p₂ ∣ p₁ := fun h => by
    have hle := Nat.le_of_dvd hp₁.pos h
    nlinarith [hp₁.pos, hp₂.one_lt]
  have h21 : ¬ p₁ * p₂ ∣ p₂ := fun h => by
    have hle := Nat.le_of_dvd hp₂.pos h
    nlinarith [hp₂.pos, hp₁.one_lt]
  rcases dvd_prime_mul_prime_cases hp₁ hp₂ hq₁ with rfl | rfl | rfl | rfl <;>
    rcases dvd_prime_mul_prime_cases hp₁ hp₂ hq₂ with rfl | rfl | rfl | rfl <;>
    simp [hp₁.ne_one, hp₂.ne_one, hp₁.dvd_iff_eq hp₂.ne_one, hp₂.dvd_iff_eq hp₁.ne_one,
      hne, hne.symm, h12, h21]

/-- For distinct odd primes `p₁` and `p₂`, `OrderClassPoset (DihedralGroup (p₁ * p₂))` is
order-isomorphic to the power-set lattice `Set (Fin 3)`. -/
noncomputable def orderClassPosetDihedralPrimeMulOrderIsoSetFinThree {p₁ p₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (ho₁ : Odd p₁) (ho₂ : Odd p₂) (hne : p₁ ≠ p₂) :
    OrderClassPoset (DihedralGroup (p₁ * p₂)) ≃o Set (Fin 3) :=
  let hn : 0 < p₁ * p₂ := Nat.mul_pos hp₁.pos hp₂.pos
  let qOf : Set (Fin 3) → ℕ := fun S =>
    @ite _ ((0 : Fin 3) ∈ S) (Classical.propDecidable _) p₁ 1 *
      @ite _ ((1 : Fin 3) ∈ S) (Classical.propDecidable _) p₂ 1
  let toF : DihedralClassCode (p₁ * p₂) → Set (Fin 3) := fun c =>
    {i : Fin 3 | (i = 0 ∧ p₁ ∣ c.val) ∨ (i = 1 ∧ p₂ ∣ c.val) ∨ (i = 2 ∧ c.hasTwo = true)}
  let invF : Set (Fin 3) → DihedralClassCode (p₁ * p₂) := fun S =>
    have hqdvd : qOf S ∣ p₁ * p₂ := by
      classical
      refine Nat.mul_dvd_mul ?_ ?_ <;> split_ifs <;> simp
    have hqmem : qOf S ∈ (p₁ * p₂).divisors := Nat.mem_divisors.mpr ⟨hqdvd, hn.ne'⟩
    have hqodd : Odd (qOf S) := by
      classical
      refine Odd.mul ?_ ?_ <;> split_ifs <;> simp [ho₁, ho₂]
    @ite _ ((2 : Fin 3) ∈ S) (Classical.propDecidable _)
      (DihedralClassCode.reflOrEven (qOf S) hqmem (fun h => by
        rw [h] at hqodd; exact absurd hqodd (by decide)))
      (DihedralClassCode.oddRot (qOf S) hqmem hqodd)
  have hval : ∀ S, (invF S).val = qOf S := fun S => by
    classical
    dsimp only [invF]
    split_ifs <;> rfl
  have htwo : ∀ S, (invF S).hasTwo = true ↔ (2 : Fin 3) ∈ S := fun S => by
    classical
    dsimp only [invF]
    split_ifs with h <;> simp [h]
  let eSet : DihedralClassCode (p₁ * p₂) ≃o Set (Fin 3) :=
    { toFun := toF
      invFun := invF
      left_inv := fun c => by
        classical
        apply DihedralClassCode.ext
        · cases hc : c.hasTwo
          · have h2 : (2 : Fin 3) ∉ toF c := by simp [toF, hc]
            exact Bool.eq_false_iff.mpr (fun h => h2 ((htwo (toF c)).mp h))
          · exact (htwo (toF c)).mpr (by simp [toF, hc])
        · rw [hval (toF c)]
          dsimp only [qOf, toF]
          rcases dvd_prime_mul_prime_cases hp₁ hp₂ c.dvd with h | h | h | h
          · simp [h, hp₁.ne_one, hp₂.ne_one]
          · have h21 : ¬ p₂ ∣ p₁ := fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp₂ hp₁).mp hd).symm
            simp [h, h21]
          · have h12 : ¬ p₁ ∣ p₂ := fun hd => hne ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp hd)
            simp [h, h12]
          · simp [h]
      right_inv := fun S => by
        classical
        ext i
        fin_cases i
        · simp only [toF, Set.mem_ofPred_eq, Fin.zero_eta, Fin.isValue, true_and, false_and,
            or_false, Fin.reduceEq, hval S]
          by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
            simp [qOf, h0, h1, hp₁.ne_one, (Nat.prime_dvd_prime_iff_eq hp₁ hp₂).not.mpr hne]
        · simp only [toF, Set.mem_ofPred_eq, Fin.mk_one, Fin.isValue, Fin.reduceEq, false_and,
            true_and, false_or, or_false, hval S]
          by_cases h0 : (0 : Fin 3) ∈ S <;> by_cases h1 : (1 : Fin 3) ∈ S <;>
            simp [qOf, h0, h1, hp₂.ne_one, (Nat.prime_dvd_prime_iff_eq hp₂ hp₁).not.mpr hne.symm]
        · simp only [toF, Set.mem_ofPred_eq, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, false_and,
            true_and, false_or, htwo S]
      map_rel_iff' := fun {a b} => by
        change toF a ⊆ toF b ↔ a ≤ b
        rw [DihedralClassCode.le_iff, dvd_prime_mul_prime_iff hp₁ hp₂ hne a.dvd b.dvd]
        constructor
        · intro hsub
          refine ⟨?_, ⟨fun ha => ?_, fun ha => ?_⟩⟩
          · cases ha : a.hasTwo
            · exact Bool.false_le _
            · have h2 := hsub (show (2 : Fin 3) ∈ toF a from by simp [toF, ha])
              have hb : b.hasTwo = true := by simpa [toF] using h2
              rw [hb]
          · simpa [toF] using hsub (show (0 : Fin 3) ∈ toF a from by simp [toF, ha])
          · simpa [toF] using hsub (show (1 : Fin 3) ∈ toF a from by simp [toF, ha])
        · rintro ⟨htwo_le, h1, h2⟩ i hi
          fin_cases i
          · simpa [toF] using h1 (by simpa [toF] using hi)
          · simpa [toF] using h2 (by simpa [toF] using hi)
          · have ha : a.hasTwo = true := by simpa [toF] using hi
            have hb : b.hasTwo = true := by
              rw [ha] at htwo_le
              cases hb' : b.hasTwo
              · exfalso; rw [hb'] at htwo_le; exact absurd htwo_le (by decide)
              · rfl
            simpa [toF] using hb }
  (orderClassPosetDihedralOrderIso hn).trans eSet

/-- Variant of `orderClassPosetDihedralPrimeMulOrderIsoSetFinThree` targeting `Finset (Fin 3)`. -/
noncomputable def orderClassPosetDihedralPrimeMulOrderIsoFinsetFinThree {p₁ p₂ : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (ho₁ : Odd p₁) (ho₂ : Odd p₂) (hne : p₁ ≠ p₂) :
    OrderClassPoset (DihedralGroup (p₁ * p₂)) ≃o Finset (Fin 3) :=
  let eFinset : Set (Fin 3) ≃o Finset (Fin 3) :=
    { toFun := fun S => let _ := Classical.propDecidable; Finset.univ.filter (· ∈ S)
      invFun := fun s => (s : Set (Fin 3))
      left_inv := fun S => by classical ext i; simp
      right_inv := fun s => by classical ext i; simp
      map_rel_iff' := fun {S₁ S₂} => by
        classical
        simp [Finset.subset_iff, Set.subset_def] }
  (orderClassPosetDihedralPrimeMulOrderIsoSetFinThree hp₁ hp₂ ho₁ ho₂ hne).trans eFinset

/-- For distinct odd primes `p₁` and `p₂`, `OrderClassPoset (DihedralGroup (p₁ * p₂))` has `8`
elements. -/
theorem natCard_orderClassPoset_dihedral_prime_mul {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (ho₁ : Odd p₁) (ho₂ : Odd p₂) (hne : p₁ ≠ p₂) :
    Nat.card (OrderClassPoset (DihedralGroup (p₁ * p₂))) = 8 := by
  rw [Nat.card_congr
      (orderClassPosetDihedralPrimeMulOrderIsoFinsetFinThree hp₁ hp₂ ho₁ ho₂ hne).toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fin]
  decide

/-- Concrete benchmark: `OrderClassPoset (DihedralGroup 15)` has `8` elements. -/
theorem natCard_orderClassPoset_dihedral_fifteen :
    Nat.card (OrderClassPoset (DihedralGroup 15)) = 8 :=
  natCard_orderClassPoset_dihedral_prime_mul (p₁ := 3) (p₂ := 5)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- For any odd prime `p`, `OrderClassPoset (DihedralGroup p)` is order-isomorphic to the
four-element Boolean diamond `Bool × Bool`. -/
noncomputable def orderClassPosetDihedralPrimeOrderIsoBoolProdBool {p : ℕ} (hp : p.Prime)
    (hpodd : Odd p) :
    OrderClassPoset (DihedralGroup p) ≃o Bool × Bool :=
  let e1 : DivisorLattice p ≃o DivisorLattice (p ^ 1) :=
    { toFun := fun d => ⟨d.1, by simpa using d.2⟩
      invFun := fun d => ⟨d.1, by simpa using d.2⟩
      left_inv := fun _ => DivisorLattice.ext rfl
      right_inv := fun _ => DivisorLattice.ext rfl
      map_rel_iff' := Iff.rfl }
  let eDiv : DivisorLattice p ≃o Fin 2 := e1.trans (divisorLatticePrimePowOrderIsoFin hp 1)
  let eFinBool : Fin 2 ≃o Bool :=
    { toFun := fun i => decide (i = 1)
      invFun := fun b => if b then 1 else 0
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun b => by cases b <;> rfl
      map_rel_iff' := fun {i j} => by fin_cases i <;> fin_cases j <;> decide }
  let eProd1 : DivisorLattice p × Fin 2 ≃o Fin 2 × Fin 2 :=
    { toEquiv := Equiv.prodCongr eDiv.toEquiv (Equiv.refl _)
      map_rel_iff' := by simp [Prod.le_def, eDiv.map_rel_iff] }
  let eProd2 : Fin 2 × Fin 2 ≃o Bool × Bool :=
    { toEquiv := Equiv.prodCongr eFinBool.toEquiv eFinBool.toEquiv
      map_rel_iff' := by simp [Prod.le_def, eFinBool.map_rel_iff] }
  ((orderClassPosetDihedralOddOrderIsoProd hp.pos hpodd).trans eProd1).trans eProd2

/-- For any odd prime `p`, `OrderClassPoset (DihedralGroup p)` is order-isomorphic to
`ModularM (Unit ⊕ Unit)`. -/
noncomputable def orderClassPosetDihedralPrimeOrderIsoModularMUnitSum {p : ℕ} (hp : p.Prime)
    (hpodd : Odd p) :
    OrderClassPoset (DihedralGroup p) ≃o ModularM (Unit ⊕ Unit) :=
  (orderClassPosetDihedralPrimeOrderIsoBoolProdBool hp hpodd).trans
    ModularM.orderIsoBoolProdBool.symm

/-- For any odd prime `p`, `OrderClassPoset (DihedralGroup p)` is order-isomorphic to
`ModularM (Fin 2)`. -/
noncomputable def orderClassPosetDihedralPrimeOrderIsoModularMFinTwo {p : ℕ} (hp : p.Prime)
    (hpodd : Odd p) :
    OrderClassPoset (DihedralGroup p) ≃o ModularM (Fin 2) :=
  let eIdx : Unit ⊕ Unit ≃ Fin 2 :=
    { toFun := fun
        | Sum.inl () => 0
        | Sum.inr () => 1
      invFun := fun i => if i = 0 then Sum.inl () else Sum.inr ()
      left_inv := by rintro (⟨⟩ | ⟨⟩) <;> rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  let eMod : ModularM (Unit ⊕ Unit) ≃o ModularM (Fin 2) :=
    { toFun := fun
        | .bot => .bot
        | .atom i => .atom (eIdx i)
        | .top => .top
      invFun := fun
        | .bot => .bot
        | .atom j => .atom (eIdx.symm j)
        | .top => .top
      left_inv := fun x => by rcases x with _ | i | _ <;> simp
      right_inv := fun y => by rcases y with _ | j | _ <;> simp
      map_rel_iff' := fun {x y} => by
        rcases x with _ | i | _ <;> rcases y with _ | j | _ <;> simp [ModularM.le_def] }
  (orderClassPosetDihedralPrimeOrderIsoModularMUnitSum hp hpodd).trans eMod

/-- For any odd prime `p`, any exponent `α : ℕ` (including `α = 0`), and any distinct primes
`p₁ ≠ p₂`, `OrderClassPoset (DihedralGroup (p ^ α))` is order-isomorphic to
`DivisorLattice (p₁ ^ α * p₂)`. -/
noncomputable def orderClassPosetDihedralPrimePowOrderIsoDivisorLattice {p α : ℕ} (hp : p.Prime)
    (hpodd : Odd p) {p₁ p₂ : ℕ} (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) :
    OrderClassPoset (DihedralGroup (p ^ α)) ≃o DivisorLattice (p₁ ^ α * p₂) :=
  let hpos : 0 < p ^ α := pow_pos hp.pos α
  let hodd : Odd (p ^ α) := hpodd.pow
  let eP₁ : DivisorLattice (p ^ α) ≃o DivisorLattice (p₁ ^ α) :=
    (divisorLatticePrimePowOrderIsoFin hp α).trans (divisorLatticePrimePowOrderIsoFin hp₁ α).symm
  let eP₂ : DivisorLattice p₂ ≃o Fin 2 :=
    { toFun := fun d => (divisorLatticePrimePowOrderIsoFin hp₂ 1) ⟨d.1, by simpa using d.2⟩
      invFun := fun i => ⟨(divisorLatticePrimePowOrderIsoFin hp₂ 1).symm i |>.1,
        by simpa using ((divisorLatticePrimePowOrderIsoFin hp₂ 1).symm i).2⟩
      left_inv := fun d => DivisorLattice.ext (by
        have h := congrArg Subtype.val
          ((divisorLatticePrimePowOrderIsoFin hp₂ 1).left_inv ⟨d.1, by simpa using d.2⟩)
        exact h)
      right_inv := fun i =>
        (divisorLatticePrimePowOrderIsoFin hp₂ 1).right_inv i
      map_rel_iff' := fun {a b} => by
        exact (divisorLatticePrimePowOrderIsoFin hp₂ 1).map_rel_iff' }
  let eFin : DivisorLattice (p ^ α) × Fin 2 ≃o DivisorLattice (p₁ ^ α) × DivisorLattice p₂ :=
    { toEquiv := Equiv.prodCongr eP₁.toEquiv eP₂.symm.toEquiv
      map_rel_iff' := by simp [Prod.le_def, eP₁.map_rel_iff, eP₂.symm.map_rel_iff] }
  let hcop : Nat.Coprime (p₁ ^ α) p₂ :=
    ((hp₁.coprime_iff_not_dvd).mpr fun hd =>
      hne ((Nat.prime_dvd_prime_iff_eq hp₁ hp₂).mp hd)).pow_left α
  ((orderClassPosetDihedralOddOrderIsoProd hpos hodd).trans eFin).trans
    (divisorLatticeProdOrderIsoMul (pow_pos hp₁.pos α) hp₂.pos hcop)

/-! ### 5. Concrete Benchmark Witnesses (`n = 1, 3, 9, 15`) -/

/-- Concrete benchmark (`n = 1`): `OrderClassPoset (DihedralGroup 1) ≃o DivisorLattice 2`. -/
noncomputable def orderClassPoset_dihedral_one_orderIso_divisorLattice_two :
    OrderClassPoset (DihedralGroup 1) ≃o DivisorLattice 2 :=
  orderClassPosetDihedralOddOrderIsoDivisorLattice Nat.one_pos (by decide)

/-- Concrete benchmark (`n = 1`): `OrderClassPoset (DihedralGroup 1)` is distributive. -/
theorem isDistribLattice_orderClassPoset_dihedral_one :
    @IsDistribLattice (OrderClassPoset (DihedralGroup 1))
      (orderClassPosetDihedralLattice Nat.one_pos) :=
  isDistribLattice_orderClassPoset_dihedral_of_odd Nat.one_pos (by decide)

/-- Concrete benchmark (`n = 3`): `OrderClassPoset (DihedralGroup 3) ≃o ModularM (Fin 2)`. -/
noncomputable def orderClassPoset_dihedral_three_orderIso_modularM :
    OrderClassPoset (DihedralGroup 3) ≃o ModularM (Fin 2) :=
  orderClassPosetDihedralPrimeOrderIsoModularMFinTwo (by decide) (by decide)

/-- Concrete benchmark (`n = 3`): `OrderClassPoset (DihedralGroup 3)` has `4` elements. -/
theorem natCard_orderClassPoset_dihedral_three :
    Nat.card (OrderClassPoset (DihedralGroup 3)) = 4 := by
  rw [Nat.card_congr (orderClassPosetDihedralOddOrderIsoDivisorLattice
      (n := 3) (by decide) (by decide)).toEquiv,
    Nat.card_eq_fintype_card, DivisorLattice.card_eq]
  decide

/-- Concrete benchmark (`n = 3`): `OrderClassPoset (DihedralGroup 3)` is distributive. -/
theorem isDistribLattice_orderClassPoset_dihedral_three :
    @IsDistribLattice (OrderClassPoset (DihedralGroup 3))
      (orderClassPosetDihedralLattice (n := 3) (by decide)) :=
  isDistribLattice_orderClassPoset_dihedral_of_odd (n := 3) (by decide) (by decide)

/-- Concrete benchmark (`n = 9`): `OrderClassPoset (DihedralGroup 9) ≃o DivisorLattice 18`. -/
noncomputable def orderClassPoset_dihedral_nine_orderIso_divisorLattice :
    OrderClassPoset (DihedralGroup 9) ≃o DivisorLattice 18 :=
  orderClassPosetDihedralOddOrderIsoDivisorLattice (n := 9) (by decide) (by decide)

/-- Concrete benchmark (`n = 9`): `OrderClassPoset (DihedralGroup 9)` has `6` elements. -/
theorem natCard_orderClassPoset_dihedral_nine :
    Nat.card (OrderClassPoset (DihedralGroup 9)) = 6 := by
  rw [Nat.card_congr orderClassPoset_dihedral_nine_orderIso_divisorLattice.toEquiv,
    Nat.card_eq_fintype_card, DivisorLattice.card_eq]
  decide

/-- Concrete benchmark (`n = 9`): `OrderClassPoset (DihedralGroup 9)` is distributive. -/
theorem isDistribLattice_orderClassPoset_dihedral_nine :
    @IsDistribLattice (OrderClassPoset (DihedralGroup 9))
      (orderClassPosetDihedralLattice (n := 9) (by decide)) :=
  isDistribLattice_orderClassPoset_dihedral_of_odd (n := 9) (by decide) (by decide)

/-- Concrete benchmark (`n = 15`): `OrderClassPoset (DihedralGroup 15) ≃o DivisorLattice 30`. -/
noncomputable def orderClassPoset_dihedral_fifteen_orderIso_divisorLattice :
    OrderClassPoset (DihedralGroup 15) ≃o DivisorLattice 30 :=
  orderClassPosetDihedralOddOrderIsoDivisorLattice (n := 15) (by decide) (by decide)

/-- Concrete benchmark (`n = 15`): `OrderClassPoset (DihedralGroup 15)` is distributive. -/
theorem isDistribLattice_orderClassPoset_dihedral_fifteen :
    @IsDistribLattice (OrderClassPoset (DihedralGroup 15))
      (orderClassPosetDihedralLattice (n := 15) (by decide)) :=
  isDistribLattice_orderClassPoset_dihedral_of_odd (n := 15) (by decide) (by decide)

end Papers.arxiv_2603_06179
