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

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2603_06179.Defs
public import Papers.arxiv_2603_06179.GroupPosets

/-!
# Source Counterexamples and Repairs for Order-Class Posets

This module formalizes Lean counterexamples on canonical carriers witnessing source discrepancies
in Sachin Ballal and Tushar Halder, *On Posets of Classes of Subgroups with Same Set of Orders of
Elements* (`arXiv:2603.06179v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_06179.erratum_zmod_two_orderIso_zmod_three`,
  `Papers.arxiv_2603_06179.not_isPGroup_two_zmod_three`,
  `Papers.arxiv_2603_06179.exponent_zmod_two_ne_exponent_zmod_three`,
  `Papers.arxiv_2603_06179.corollary_pGroup_hypotheses_nonvacuous`,
  `Papers.arxiv_2603_06179.erratum_corollary_pGroup_same_prime`,
  `Papers.arxiv_2603_06179.erratum_corollary_pGroup_equal_exponent`, and
  `Papers.arxiv_2603_06179.erratum_corollary_pGroup_same_prime_and_exponent`:
  counterexample comparing `Multiplicative (ZMod 2)` and `Multiplicative (ZMod 3)`.
* `Papers.arxiv_2603_06179.natCard_orderClassPoset_dihedral_one`,
  `Papers.arxiv_2603_06179.isEmpty_orderClassPoset_dihedral_one_orderIso_fin_one`,
  `Papers.arxiv_2603_06179.examples_item1_hypotheses_nonvacuous`,
  `Papers.arxiv_2603_06179.erratum_dihedral_one_orderIso_fin_two`, and
  `Papers.arxiv_2603_06179.erratum_dihedral_pow_two_orderIso_fin`:
  refutation of the `\alpha = 0` dihedral chain formula and repaired `\alpha \ge 1` statement.
* `Papers.arxiv_2603_06179.erratum_theorem2_5_case3_meet_counterexample`:
  explicit counterexample in `DihedralGroup 30` to the cyclic meet formula in the proof of the
  dihedral lattice theorem, together with verification of the corrected dihedral meet subgroup.

## Source correspondence

* Section 2, Corollary 2.1.1 (`paper2.tex`, line 101): `corollary_pGroup_hypotheses_nonvacuous`,
  `erratum_corollary_pGroup_same_prime`, `erratum_corollary_pGroup_equal_exponent`,
  `erratum_corollary_pGroup_same_prime_and_exponent`.
* Section 2, Theorem 2.5 proof, Case 3 (`paper2.tex`, line 190):
  `erratum_theorem2_5_case3_meet_counterexample`.
* Section 2, Examples, item 1 (`paper2.tex`, line 201):
  `natCard_orderClassPoset_dihedral_one`, `isEmpty_orderClassPoset_dihedral_one_orderIso_fin_one`,
  `examples_item1_hypotheses_nonvacuous`, `erratum_dihedral_one_orderIso_fin_two`,
  `erratum_dihedral_pow_two_orderIso_fin`.

## Formalization notes

* Corollary 2.1.1 (`paper2.tex`, line 101): claims that `\widetilde{\Pi}(G_1) \cong`
  `\widetilde{\Pi}(G_2)` with `G_1` a `p`-group forces `G_2` to be a `p`-group (for the same
  prime `p`) and `\mathrm{exp}(G_1) = \mathrm{exp}(G_2)`. Both conclusions fail for
  `G_1 = \mathrm{Multiplicative}(\mathbb{Z}_2)` and
  `G_2 = \mathrm{Multiplicative}(\mathbb{Z}_3)`, which satisfy
  `\widetilde{\Pi}(G_1) \cong C_2 \cong \widetilde{\Pi}(G_2)` while `G_2` is a `3`-group of
  exponent `3 \ne 2`.
* Examples, item 1 (`paper2.tex`, line 201): writes `\widetilde{\Pi}(D_{2^\alpha}) \cong`
  `C_{\alpha+1}` without requiring `\alpha \ge 1`, even though `\alpha \ge 0` is permitted in the
  preceding proof (`paper2.tex`, line 132). At `\alpha = 0`, `D_1` has order `2` and exponent `2`,
  so `\widetilde{\Pi}(D_1)` has `2` elements (`\cong C_2`), not `1` (`C_1`).
* Theorem 2.5 proof, Case 3 (`paper2.tex`, line 190): the stated meet subgroup
  `L'' = \langle r^{2^{\max\{\beta_1,\beta_2\}}\prod p_i^{\max\{u_i,v_i\}}} \rangle` omits the
  reflection generator `s`. For `n = 30`, `H = \langle r^{10}, s \rangle`, and
  `K = \langle r^6, s \rangle`, the literal subgroup is `\langle r^{30} \rangle = \bot`, which
  lacks order-`2` elements and fails to be the greatest lower bound of `{[H], [K]}`, whereas
  `L''_{\mathrm{fixed}} = \langle r^{30}, s \rangle = \langle s \rangle` has element-order set
  `\{1, 2\}` and is the greatest lower bound.
-/

public section

namespace Papers.arxiv_2603_06179

/-! ### 1. Same-Prime and Exponent Counterexample (`Multiplicative (ZMod 2)` vs `ZMod 3`) -/

/-- `OrderClassPoset (Multiplicative (ZMod 2))` and
`OrderClassPoset (Multiplicative (ZMod 3))` are order-isomorphic. -/
theorem erratum_zmod_two_orderIso_zmod_three :
    Nonempty (OrderClassPoset (Multiplicative (ZMod 2)) ≃o
      OrderClassPoset (Multiplicative (ZMod 3))) := by
  obtain ⟨e₁⟩ := orderClassPoset_zmod_two_orderIso_fin_two
  obtain ⟨e₂⟩ := orderClassPoset_zmod_three_orderIso_fin_two
  exact ⟨e₁.trans e₂.symm⟩

private lemma isPGroup_two_zmod_two : IsPGroup 2 (Multiplicative (ZMod 2)) := by
  refine IsPGroup.of_card (n := 1) ?_
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, pow_one]

/-- Joint non-vacuity witness: `G₁ = Multiplicative (ZMod 2)` (`p = 2`) and
`G₂ = Multiplicative (ZMod 3)` are finite groups such that `G₁` is a `2`-group and
`OrderClassPoset G₁ ≃o OrderClassPoset G₂`. -/
theorem corollary_pGroup_hypotheses_nonvacuous :
    ∃ (G₁ G₂ : Type) (_ : Group G₁) (_ : Group G₂) (_ : Finite G₁) (_ : Finite G₂) (p : ℕ),
      p.Prime ∧ IsPGroup p G₁ ∧ Nonempty (OrderClassPoset G₁ ≃o OrderClassPoset G₂) :=
  ⟨Multiplicative (ZMod 2), Multiplicative (ZMod 3), inferInstance, inferInstance,
    inferInstance, inferInstance, 2, Nat.prime_two, isPGroup_two_zmod_two,
    erratum_zmod_two_orderIso_zmod_three⟩

/-- `Multiplicative (ZMod 3)` is not a `2`-group. -/
theorem not_isPGroup_two_zmod_three : ¬ IsPGroup 2 (Multiplicative (ZMod 3)) := by
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [IsPGroup.iff_card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rintro ⟨n, hn⟩
  have hdvd : 3 ∣ 2 ^ n := hn ▸ dvd_refl 3
  have h2 : 3 ∣ 2 := (by decide : Nat.Prime 3).dvd_of_dvd_pow hdvd
  exact absurd h2 (by decide)

private lemma exponent_zmod_two_eq : Monoid.exponent (Multiplicative (ZMod 2)) = 2 := by
  rw [IsCyclic.exponent_eq_card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private lemma exponent_zmod_three_eq : Monoid.exponent (Multiplicative (ZMod 3)) = 3 := by
  rw [IsCyclic.exponent_eq_card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

/-- `Multiplicative (ZMod 2)` and `Multiplicative (ZMod 3)` have distinct exponents (`2 ≠ 3`). -/
theorem exponent_zmod_two_ne_exponent_zmod_three :
    Monoid.exponent (Multiplicative (ZMod 2)) ≠ Monoid.exponent (Multiplicative (ZMod 3)) := by
  rw [exponent_zmod_two_eq, exponent_zmod_three_eq]
  decide

/-- Refutation of the same-prime claim: isomorphic order-class posets with a `p`-group on one
side do not force the other group to be a `p`-group for the same prime `p`. -/
theorem erratum_corollary_pGroup_same_prime :
    ¬ ∀ {G₁ G₂ : Type} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂] (p : ℕ),
      p.Prime → IsPGroup p G₁ → Nonempty (OrderClassPoset G₁ ≃o OrderClassPoset G₂) →
      IsPGroup p G₂ := by
  intro h
  exact not_isPGroup_two_zmod_three
    (h (G₁ := Multiplicative (ZMod 2)) (G₂ := Multiplicative (ZMod 3)) 2
      Nat.prime_two isPGroup_two_zmod_two erratum_zmod_two_orderIso_zmod_three)

/-- Refutation of the equal-exponent claim: isomorphic order-class posets with a `p`-group on one
side do not force equal group exponents. -/
theorem erratum_corollary_pGroup_equal_exponent :
    ¬ ∀ {G₁ G₂ : Type} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂] (p : ℕ),
      p.Prime → IsPGroup p G₁ → Nonempty (OrderClassPoset G₁ ≃o OrderClassPoset G₂) →
      Monoid.exponent G₁ = Monoid.exponent G₂ := by
  intro h
  exact exponent_zmod_two_ne_exponent_zmod_three
    (h (G₁ := Multiplicative (ZMod 2)) (G₂ := Multiplicative (ZMod 3)) 2
      Nat.prime_two isPGroup_two_zmod_two erratum_zmod_two_orderIso_zmod_three)

/-- Combined refutation of both the same-prime claim and the equal-exponent claim. -/
theorem erratum_corollary_pGroup_same_prime_and_exponent :
    ¬ ∀ {G₁ G₂ : Type} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂] (p : ℕ),
      p.Prime → IsPGroup p G₁ → Nonempty (OrderClassPoset G₁ ≃o OrderClassPoset G₂) →
      IsPGroup p G₂ ∧ Monoid.exponent G₁ = Monoid.exponent G₂ := by
  intro h
  exact erratum_corollary_pGroup_same_prime fun p hp hG he => (h p hp hG he).1

/-! ### 2. `DihedralGroup (2 ^ α)` Chain Edge Case (`α = 0`) -/

private lemma erratum_dihedral_one_pGroup_exponent :
    IsPGroup 2 (DihedralGroup 1) ∧ Monoid.exponent (DihedralGroup 1) = 2 ^ 1 := by
  have hcard : Nat.card (DihedralGroup 1) = 2 ^ 1 := by
    rw [DihedralGroup.nat_card]
    decide
  have hP : IsPGroup 2 (DihedralGroup 1) := IsPGroup.of_card hcard
  have hexp : Monoid.exponent (DihedralGroup 1) = 2 ^ 1 := by
    rw [DihedralGroup.exponent]
    decide
  exact ⟨hP, hexp⟩

/-- `OrderClassPoset (DihedralGroup 1)` has `2` elements, since `DihedralGroup 1` is a `2`-group
of exponent `2`. -/
theorem natCard_orderClassPoset_dihedral_one :
    Nat.card (OrderClassPoset (DihedralGroup 1)) = 2 :=
  natCard_orderClassPoset_of_isPGroup_exponent_pow Nat.prime_two
    erratum_dihedral_one_pGroup_exponent.1 erratum_dihedral_one_pGroup_exponent.2

/-- For `α = 0`, `OrderClassPoset (DihedralGroup (2 ^ 0))` is not order-isomorphic to `Fin (0 + 1)`,
since it has cardinality `2 ≠ 1`. -/
theorem isEmpty_orderClassPoset_dihedral_one_orderIso_fin_one :
    IsEmpty (OrderClassPoset (DihedralGroup (2 ^ 0)) ≃o Fin (0 + 1)) := by
  refine ⟨fun e => ?_⟩
  have hcard : Nat.card (OrderClassPoset (DihedralGroup 1)) = Nat.card (Fin 1) :=
    Nat.card_congr e.toEquiv
  rw [natCard_orderClassPoset_dihedral_one, Nat.card_fin] at hcard
  exact absurd hcard (by decide)

/-- Non-vacuity witness for the `α = 0` boundary case: `2 ^ 0 = 1 > 0` gives a positive dihedral
parameter for which `OrderClassPoset (DihedralGroup (2 ^ α)) ≃o Fin (α + 1)` is empty. -/
theorem examples_item1_hypotheses_nonvacuous :
    ∃ α : ℕ, 0 < 2 ^ α ∧ IsEmpty (OrderClassPoset (DihedralGroup (2 ^ α)) ≃o Fin (α + 1)) :=
  ⟨0, by decide, isEmpty_orderClassPoset_dihedral_one_orderIso_fin_one⟩

/-- The true order-class poset of `DihedralGroup 1` is order-isomorphic to `Fin 2`. -/
theorem erratum_dihedral_one_orderIso_fin_two :
    Nonempty (OrderClassPoset (DihedralGroup 1) ≃o Fin 2) :=
  nonempty_orderIsoFin_of_isPGroup_exponent_pow Nat.prime_two
    erratum_dihedral_one_pGroup_exponent.1 erratum_dihedral_one_pGroup_exponent.2

/-- Repaired dihedral prime-power chain statement: for `1 ≤ α`,
`OrderClassPoset (DihedralGroup (2 ^ α))` is order-isomorphic to `Fin (α + 1)`. -/
theorem erratum_dihedral_pow_two_orderIso_fin {α : ℕ} (hα : 1 ≤ α) :
    Nonempty (OrderClassPoset (DihedralGroup (2 ^ α)) ≃o Fin (α + 1)) := by
  have hcard : Nat.card (DihedralGroup (2 ^ α)) = 2 ^ (α + 1) := by
    rw [DihedralGroup.nat_card, pow_succ']
  have hP : IsPGroup 2 (DihedralGroup (2 ^ α)) := IsPGroup.of_card hcard
  have hdvd : 2 ∣ 2 ^ α := dvd_pow_self 2 (by omega)
  have hexp : Monoid.exponent (DihedralGroup (2 ^ α)) = 2 ^ α := by
    rw [DihedralGroup.exponent]
    exact Nat.dvd_antisymm (lcm_dvd dvd_rfl hdvd) (dvd_lcm_left _ _)
  exact nonempty_orderIsoFin_of_isPGroup_exponent_pow Nat.prime_two hP hexp

/-! ### 3. Case 3 Meet Formula Counterexample in `DihedralGroup 30` -/

private def dihedral30KernelSubgroup (k : ZMod 30) : Subgroup (DihedralGroup 30) where
  carrier := {x | match x with | .r i => k * i = 0 | .sr i => k * i = 0}
  one_mem' := mul_zero k
  mul_mem' := by
    rintro (i | i) (j | j) hi hj
    · change k * (i + j) = 0; rw [mul_add, hi, hj, add_zero]
    · change k * (j - i) = 0; rw [mul_sub, hj, hi, sub_zero]
    · change k * (i + j) = 0; rw [mul_add, hi, hj, add_zero]
    · change k * (j - i) = 0; rw [mul_sub, hj, hi, sub_zero]
  inv_mem' := by
    rintro (i | i) hi
    · change k * (-i) = 0; rw [mul_neg, hi, neg_zero]
    · exact hi

private lemma elemOrderSet_dihedral30_kernel_subgroup (k : ZMod 30) (g : DihedralGroup 30)
    (hg : g ∈ dihedral30KernelSubgroup k) :
    ∃ i : ZMod 30, (g = DihedralGroup.r i ∧ k * i = 0) ∨ g = DihedralGroup.sr i := by
  rcases g with i | i
  · exact ⟨i, Or.inl ⟨rfl, hg⟩⟩
  · exact ⟨i, Or.inr rfl⟩

private lemma elemOrderSet_dihedral30_H :
    elemOrderSet (Subgroup.closure {DihedralGroup.r (10 : ZMod 30), DihedralGroup.sr 0}) =
      ({1, 2, 3} : Set ℕ) := by
  let H : Subgroup (DihedralGroup 30) :=
    Subgroup.closure {DihedralGroup.r (10 : ZMod 30), DihedralGroup.sr 0}
  have hH_le : H ≤ dihedral30KernelSubgroup 3 := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl) <;> change _ * _ = (0 : ZMod 30) <;> decide
  ext m
  simp only [mem_elemOrderSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, ⟨rfl, hi⟩ | rfl⟩ := elemOrderSet_dihedral30_kernel_subgroup 3 x (hH_le hx)
    · rw [DihedralGroup.orderOf_r]
      have hdiv : ∀ i : ZMod 30, 3 * i = 0 →
          30 / Nat.gcd 30 i.val = 1 ∨ 30 / Nat.gcd 30 i.val = 3 := by decide
      rcases hdiv i hi with h1 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inr h3)
    · exact Or.inr (Or.inl (DihedralGroup.orderOf_sr i))
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, H.one_mem, orderOf_one⟩
    · exact ⟨DihedralGroup.sr 0, Subgroup.subset_closure (by simp), DihedralGroup.orderOf_sr 0⟩
    · refine ⟨DihedralGroup.r (10 : ZMod 30), Subgroup.subset_closure (by simp), ?_⟩
      rw [DihedralGroup.orderOf_r]
      decide

private lemma elemOrderSet_dihedral30_K :
    elemOrderSet (Subgroup.closure {DihedralGroup.r (6 : ZMod 30), DihedralGroup.sr 0}) =
      ({1, 2, 5} : Set ℕ) := by
  let K : Subgroup (DihedralGroup 30) :=
    Subgroup.closure {DihedralGroup.r (6 : ZMod 30), DihedralGroup.sr 0}
  have hK_le : K ≤ dihedral30KernelSubgroup 5 := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl) <;> change _ * _ = (0 : ZMod 30) <;> decide
  ext m
  simp only [mem_elemOrderSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, ⟨rfl, hi⟩ | rfl⟩ := elemOrderSet_dihedral30_kernel_subgroup 5 x (hK_le hx)
    · rw [DihedralGroup.orderOf_r]
      have hdiv : ∀ i : ZMod 30, 5 * i = 0 →
          30 / Nat.gcd 30 i.val = 1 ∨ 30 / Nat.gcd 30 i.val = 5 := by decide
      rcases hdiv i hi with h1 | h5
      · exact Or.inl h1
      · exact Or.inr (Or.inr h5)
    · exact Or.inr (Or.inl (DihedralGroup.orderOf_sr i))
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, K.one_mem, orderOf_one⟩
    · exact ⟨DihedralGroup.sr 0, Subgroup.subset_closure (by simp), DihedralGroup.orderOf_sr 0⟩
    · refine ⟨DihedralGroup.r (6 : ZMod 30), Subgroup.subset_closure (by simp), ?_⟩
      rw [DihedralGroup.orderOf_r]
      decide

private lemma elemOrderSet_dihedral30_L_fixed :
    elemOrderSet (Subgroup.closure {DihedralGroup.r (30 : ZMod 30), DihedralGroup.sr 0}) =
      ({1, 2} : Set ℕ) := by
  let L_fix : Subgroup (DihedralGroup 30) :=
    Subgroup.closure {DihedralGroup.r (30 : ZMod 30), DihedralGroup.sr 0}
  have hL_le : L_fix ≤ dihedral30KernelSubgroup 1 := by
    rw [Subgroup.closure_le]
    rintro x (rfl | rfl) <;> change _ * _ = (0 : ZMod 30) <;> decide
  ext m
  simp only [mem_elemOrderSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, ⟨rfl, hi⟩ | rfl⟩ := elemOrderSet_dihedral30_kernel_subgroup 1 x (hL_le hx)
    · rw [DihedralGroup.orderOf_r]
      have hdiv : ∀ i : ZMod 30, 1 * i = 0 → 30 / Nat.gcd 30 i.val = 1 := by decide
      exact Or.inl (hdiv i hi)
    · exact Or.inr (DihedralGroup.orderOf_sr i)
  · rintro (rfl | rfl)
    · exact ⟨1, L_fix.one_mem, orderOf_one⟩
    · exact ⟨DihedralGroup.sr 0, Subgroup.subset_closure (by simp), DihedralGroup.orderOf_sr 0⟩

/-- Explicit counterexample in `DihedralGroup 30` (`n = 30 = 2^1 * 3^1 * 5^1`): with
`H = \langle r^{10}, s \rangle` and `K = \langle r^6, s \rangle`, both element-order sets strictly
contain `{1, 2}` and include `2`, yet the literal cyclic formula `\langle r^{30} \rangle` equals
`⊥` with element-order set `{1}`, does not contain `2`, and is not a greatest lower bound of
`{[H], [K]}` in `OrderClassPoset (DihedralGroup 30)`, whereas `\langle r^{30}, s \rangle` has
element-order set `{1, 2}` and is the greatest lower bound. -/
theorem erratum_theorem2_5_case3_meet_counterexample :
    let H : Subgroup (DihedralGroup 30) :=
      Subgroup.closure {DihedralGroup.r (10 : ZMod 30), DihedralGroup.sr 0}
    let K : Subgroup (DihedralGroup 30) :=
      Subgroup.closure {DihedralGroup.r (6 : ZMod 30), DihedralGroup.sr 0}
    let L_lit : Subgroup (DihedralGroup 30) :=
      Subgroup.zpowers (DihedralGroup.r (30 : ZMod 30))
    let L_fix : Subgroup (DihedralGroup 30) :=
      Subgroup.closure {DihedralGroup.r (30 : ZMod 30), DihedralGroup.sr 0}
    (2 ∈ elemOrderSet H ∧ ({1, 2} : Set ℕ) ⊂ elemOrderSet H ∧ elemOrderSet H = {1, 2, 3}) ∧
    (2 ∈ elemOrderSet K ∧ ({1, 2} : Set ℕ) ⊂ elemOrderSet K ∧ elemOrderSet K = {1, 2, 5}) ∧
    (L_lit = ⊥ ∧ elemOrderSet L_lit = {1} ∧ 2 ∉ elemOrderSet L_lit) ∧
    ¬ IsGLB ({OrderClassPoset.mk H, OrderClassPoset.mk K} :
        Set (OrderClassPoset (DihedralGroup 30))) (OrderClassPoset.mk L_lit) ∧
    (elemOrderSet L_fix = {1, 2} ∧
      IsGLB ({OrderClassPoset.mk H, OrderClassPoset.mk K} :
        Set (OrderClassPoset (DihedralGroup 30))) (OrderClassPoset.mk L_fix)) := by
  dsimp only
  let H : Subgroup (DihedralGroup 30) :=
    Subgroup.closure {DihedralGroup.r (10 : ZMod 30), DihedralGroup.sr 0}
  let K : Subgroup (DihedralGroup 30) :=
    Subgroup.closure {DihedralGroup.r (6 : ZMod 30), DihedralGroup.sr 0}
  let L_lit : Subgroup (DihedralGroup 30) :=
    Subgroup.zpowers (DihedralGroup.r (30 : ZMod 30))
  let L_fix : Subgroup (DihedralGroup 30) :=
    Subgroup.closure {DihedralGroup.r (30 : ZMod 30), DihedralGroup.sr 0}
  have helemH : elemOrderSet H = ({1, 2, 3} : Set ℕ) := elemOrderSet_dihedral30_H
  have helemK : elemOrderSet K = ({1, 2, 5} : Set ℕ) := elemOrderSet_dihedral30_K
  have helemL_fix : elemOrderSet L_fix = ({1, 2} : Set ℕ) := elemOrderSet_dihedral30_L_fixed
  have hL_lit_bot : L_lit = ⊥ := by
    have hr30 : DihedralGroup.r (30 : ZMod 30) = 1 := by
      rw [show (30 : ZMod 30) = 0 by decide, DihedralGroup.r_zero]
    change Subgroup.zpowers (DihedralGroup.r (30 : ZMod 30)) = ⊥
    rw [hr30, Subgroup.zpowers_one_eq_bot]
  have helemL_lit : elemOrderSet L_lit = ({1} : Set ℕ) := by
    rw [hL_lit_bot, elemOrderSet_bot]
  have hH_ssub : ({1, 2} : Set ℕ) ⊂ elemOrderSet H := by
    rw [helemH]
    refine ⟨fun x hx => ?_, fun hsub => ?_⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl <;> simp
    · have h3 : (3 : ℕ) ∈ ({1, 2} : Set ℕ) := hsub (by simp)
      simp at h3
  have hK_ssub : ({1, 2} : Set ℕ) ⊂ elemOrderSet K := by
    rw [helemK]
    refine ⟨fun x hx => ?_, fun hsub => ?_⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl <;> simp
    · have h5 : (5 : ℕ) ∈ ({1, 2} : Set ℕ) := hsub (by simp)
      simp at h5
  have hlow_fix : OrderClassPoset.mk L_fix ∈
      lowerBounds ({OrderClassPoset.mk H, OrderClassPoset.mk K} :
        Set (OrderClassPoset (DihedralGroup 30))) := by
    rintro c (rfl | rfl)
    · rw [OrderClassPoset.mk_le_mk_iff, helemL_fix, helemH]
      intro m hm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢
      omega
    · rw [OrderClassPoset.mk_le_mk_iff, helemL_fix, helemK]
      intro m hm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm ⊢
      omega
  have hnot_glb : ¬ IsGLB ({OrderClassPoset.mk H, OrderClassPoset.mk K} :
      Set (OrderClassPoset (DihedralGroup 30))) (OrderClassPoset.mk L_lit) := by
    intro hglb
    have hle := hglb.2 hlow_fix
    rw [OrderClassPoset.mk_le_mk_iff, helemL_fix, helemL_lit] at hle
    have h2 : (2 : ℕ) ∈ ({1} : Set ℕ) := hle (by simp)
    simp at h2
  have his_glb : IsGLB ({OrderClassPoset.mk H, OrderClassPoset.mk K} :
      Set (OrderClassPoset (DihedralGroup 30))) (OrderClassPoset.mk L_fix) := by
    refine ⟨hlow_fix, fun c hc => ?_⟩
    induction c using OrderClassPoset.ind with
    | mk M =>
      have hcH : elemOrderSet M ⊆ elemOrderSet H :=
        OrderClassPoset.mk_le_mk_iff.mp (hc (Set.mem_insert _ _))
      have hcK : elemOrderSet M ⊆ elemOrderSet K :=
        OrderClassPoset.mk_le_mk_iff.mp (hc (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      rw [OrderClassPoset.mk_le_mk_iff, helemL_fix]
      intro m hm
      have hmH := hcH hm
      have hmK := hcK hm
      rw [helemH] at hmH
      rw [helemK] at hmK
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmH hmK ⊢
      omega
  refine ⟨⟨?_, hH_ssub, helemH⟩, ⟨?_, hK_ssub, helemK⟩, ⟨hL_lit_bot, helemL_lit, ?_⟩,
    hnot_glb, ⟨helemL_fix, his_glb⟩⟩
  · rw [helemH]; simp
  · rw [helemK]; simp
  · rw [helemL_lit]; simp

end Papers.arxiv_2603_06179
