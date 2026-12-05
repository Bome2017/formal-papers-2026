module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pragnya Das, "Piecewise Linear Functions and
   Neural Network Expressivity via Discriminantal Arrangements", arXiv:2604.02480,
   https://arxiv.org/abs/2604.02480. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Order.MobiusInversion.Inversion
public import Mathlib.Data.Finset.Interval
public import Papers.arxiv_2604_02480.CircuitConstraints

import PaperLib.Order.MobiusInversion.ZetaPolynomial
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Boolean-Lattice Möbius Inversion and Exact Structure of `circuitSpace`

Formalization of Sections 4.1–4.2 (`lines 387–483`) and Section 6.1 (`lines 701–709`) of Pragnya
Das, *Piecewise Linear Functions and Neural Network Expressivity via Discriminantal Arrangements*
(`arXiv:2604.02480`), bridging Boolean-lattice zeta and Möbius transforms from
`PaperLib.Order.MobiusInversion`, proving $\alpha_C(F) = \widehat{F}(C)$, determining the exact
isomorphism and dimension of
the verbatim `circuitSpace M`, and exhibiting concrete counterexamples on `U_{2,4}`, `U_{1,3}`,
and the free matroid `U_{3,3}`.

## Main declarations

- **Boolean-lattice zeta and Möbius transforms**:
  - `Papers.arxiv_2604_02480.zetaTransform`,
    `Papers.arxiv_2604_02480.zetaTransform_def`,
    `Papers.arxiv_2604_02480.zetaTransform_apply`.
  - `Papers.arxiv_2604_02480.mobiusTransform`,
    `Papers.arxiv_2604_02480.mobiusTransform_def`,
    `Papers.arxiv_2604_02480.mu_finset_int_eq`,
    `Papers.arxiv_2604_02480.mobiusTransform_apply`.
  - `Papers.arxiv_2604_02480.zetaLinearEquiv`,
    `Papers.arxiv_2604_02480.zetaLinearEquiv_def`,
    `Papers.arxiv_2604_02480.zetaLinearEquiv_apply`,
    `Papers.arxiv_2604_02480.zetaLinearEquiv_symm_apply`,
    `Papers.arxiv_2604_02480.mobiusTransform_zetaTransform`,
    `Papers.arxiv_2604_02480.zetaTransform_mobiusTransform`,
    `Papers.arxiv_2604_02480.mobiusTransform_zero`,
    `Papers.arxiv_2604_02480.mobiusTransform_add`,
    `Papers.arxiv_2604_02480.mobiusTransform_smul`,
    `Papers.arxiv_2604_02480.mobiusTransform_injective`,
    `Papers.arxiv_2604_02480.zetaTransform_injective`.
- **Circuit Möbius characterization, verbatim `circuitSpace M`, and counterexamples**:
  - `Papers.arxiv_2604_02480.alphaOp_eq_mobiusTransform`,
    `Papers.arxiv_2604_02480.mem_circuitSpace_iff_mobiusTransform`.
  - `Papers.arxiv_2604_02480.circuitSpaceEquiv`,
    `Papers.arxiv_2604_02480.circuitSpaceEquiv_apply`,
    `Papers.arxiv_2604_02480.circuitSpaceEquiv_symm_apply`,
    `Papers.arxiv_2604_02480.surjective_circuitConstraintMap`,
    `Papers.arxiv_2604_02480.finrank_circuitSpace`,
    `Papers.arxiv_2604_02480.finrank_circuitSpace_eq_sub_fintypeCard`,
    `Papers.arxiv_2604_02480.finrank_unifCircuitSpace`,
    `Papers.arxiv_2604_02480.card_indep_discriminantalMatroid_eq`.
  - `Papers.arxiv_2604_02480.topIndicatorFinFour`,
    `Papers.arxiv_2604_02480.topIndicatorFinFour_def`,
    `Papers.arxiv_2604_02480.topIndicatorFinFour_apply`,
    `Papers.arxiv_2604_02480.topIndicatorFinFour_mem_unifCircuitSpace`,
    `Papers.arxiv_2604_02480.mobiusTransform_topIndicatorFinFour_univ`,
    `Papers.arxiv_2604_02480.dep_univ_discriminantalMatroid_four_two`,
    `Papers.arxiv_2604_02480.finrank_unifCircuitSpace_four_two`,
    `Papers.arxiv_2604_02480.card_indep_discriminantalMatroid_four_two`,
    `Papers.arxiv_2604_02480.finrank_unifCircuitSpace_four_two_ne_card_indep`,
    `Papers.arxiv_2604_02480.finrank_unifCircuitSpace_three_one`,
    `Papers.arxiv_2604_02480.card_indep_discriminantalMatroid_three_one`,
    `Papers.arxiv_2604_02480.finrank_free_three_vacuous_circuits`.

## Source correspondence

In `main.tex`:

- Section 4.1 (`lines 389–405`): `circuitSpace` (from `CircuitConstraints`).
- Section 4.2 (`lines 406–433`): `zetaTransform`,
  `mobiusTransform`, `zetaLinearEquiv`, `alphaOp_eq_mobiusTransform`,
  `mem_circuitSpace_iff_mobiusTransform`.
- Section 4.2 (`lines 436–483`): `circuitSpaceEquiv`,
  `finrank_circuitSpace`, `finrank_unifCircuitSpace` (exact structure of `circuitSpace`).
- Section 6.1 (`lines 701–709`): counterexamples on `Matroid.unif 2 4` (`topIndicatorFinFour`,
  `mobiusTransform_topIndicatorFinFour_univ`), `Matroid.unif 1 3`, and `Matroid.unif 3 3`
  (`finrank_free_three_vacuous_circuits`).

## Formalization Notes

- **Circuit vanishing versus dependent-set vanishing (`lines 437–498`,
  and `lines 701–709`)**: The condition $\widehat{F}(C) = 0$ for every circuit $C \in \mathcal{C}$
  constrains $\widehat{F}$ solely on circuits, not on proper supersets of circuits. Because
  `zetaLinearEquiv` is a linear automorphism of `Finset α → ℝ`, the verbatim space
  `circuitSpace M` is linearly isomorphic to `{T : Finset α // ¬ M.IsCircuit (T : Set α)} → ℝ`
  with dimension `2 ^ |α| - |𝒞(M)|` (`2 ^ n - n.choose (k + 1)` for `discriminantalMatroid n k`),
  and `circuitConstraintMap M` is surjective. On `U_{2,4}` (`discriminantalMatroid 4 2`),
  `topIndicatorFinFour` lies in `unifCircuitSpace 4 2` yet satisfies
  `mobiusTransform topIndicatorFinFour Finset.univ = 1 ≠ 0` on the dependent set `Finset.univ`,
  and `dim(unifCircuitSpace 4 2) = 12 ≠ 11 = |ℐ(U_{2,4})|`; similarly for `U_{1,3}`,
  `dim(unifCircuitSpace 3 1) = 5 ≠ 4`.
- **Vacuous circuit-size hypothesis (`lines 477–482`)**: On the free matroid
  `discriminantalMatroid 3 3`, there are no circuits, so every circuit vacuously satisfies
  `#C = 1 + 1`, whereas `dim(circuitSpace (discriminantalMatroid 3 3)) = 8 ≠ 4`.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2604_02480

/-! ### 1. Boolean-Lattice Zeta and Möbius Transforms -/

section MobiusTransform

/-- The lower-ray zeta transform on `Finset α`, defined via `Order.zetaLowerTransform`. -/
def zetaTransform {α : Type*} [DecidableEq α] (c : Finset α → ℝ) (S : Finset α) : ℝ :=
  Order.zetaLowerTransform c S

lemma zetaTransform_def {α : Type*} [DecidableEq α] (c : Finset α → ℝ) :
    zetaTransform c = Order.zetaLowerTransform c := rfl

@[simp, grind =]
lemma zetaTransform_apply {α : Type*} [DecidableEq α] (c : Finset α → ℝ) (S : Finset α) :
    zetaTransform c S = ∑ T ∈ S.powerset, c T := by
  rw [zetaTransform_def, Order.zetaLowerTransform_apply, Finset.Iic_eq_powerset]

/-- The lower-ray Möbius transform on `Finset α`, defined via `Order.moebiusLowerTransform`. -/
def mobiusTransform {α : Type*} [DecidableEq α] (F : Finset α → ℝ) (S : Finset α) : ℝ :=
  Order.moebiusLowerTransform F S

lemma mobiusTransform_def {α : Type*} [DecidableEq α] (F : Finset α → ℝ) :
    mobiusTransform F = Order.moebiusLowerTransform F := rfl

/-- Closed-form integer Möbius function on the Boolean lattice `Finset α`, derived from Stanley's
zeta-power polynomial reciprocity (`IncidenceAlgebra.eval_neg_one_zetaPowerPoly` and
`IncidenceAlgebra.zetaPowerPoly_finset_of_subset`). -/
theorem mu_finset_int_eq {α : Type*} [DecidableEq α] (s t : Finset α) :
    IncidenceAlgebra.mu ℤ s t = if s ⊆ t then (-1 : ℤ) ^ (#t - #s) else 0 := by
  by_cases hst : s ⊆ t
  · rw [ite_eq_left hst]
    refine Int.cast_injective (α := ℚ) ?_
    rw [IncidenceAlgebra.intCast_mu, ← IncidenceAlgebra.eval_neg_one_zetaPowerPoly,
      IncidenceAlgebra.zetaPowerPoly_finset_of_subset hst, Polynomial.eval_pow,
      Polynomial.eval_X, Finset.card_sdiff_of_subset hst]
    push_cast
    rfl
  · rw [ite_eq_right hst]
    exact IncidenceAlgebra.apply_eq_zero_of_not_le (show ¬ s ≤ t from hst) _

@[simp, grind =]
lemma mobiusTransform_apply {α : Type*} [DecidableEq α] (F : Finset α → ℝ) (S : Finset α) :
    mobiusTransform F S = ∑ T ∈ S.powerset, (-1 : ℝ) ^ (#S - #T) * F T := by
  rw [mobiusTransform_def, Order.moebiusLowerTransform_apply, Finset.Iic_eq_powerset]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [mu_finset_int_eq, ite_eq_left (Finset.mem_powerset.mp hT), zsmul_eq_mul]
  push_cast
  rfl

/-- The `ℝ`-linear isomorphism on `Finset α → ℝ` induced by `zetaTransform` and
`mobiusTransform`, bundled via `Order.zetaLowerLinearEquiv`. -/
def zetaLinearEquiv (α : Type*) [DecidableEq α] :
    (Finset α → ℝ) ≃ₗ[ℝ] (Finset α → ℝ) :=
  Order.zetaLowerLinearEquiv ℝ

lemma zetaLinearEquiv_def (α : Type*) [DecidableEq α] :
    zetaLinearEquiv α = Order.zetaLowerLinearEquiv ℝ := rfl

@[simp]
lemma zetaLinearEquiv_apply {α : Type*} [DecidableEq α] (c : Finset α → ℝ) :
    zetaLinearEquiv α c = zetaTransform c :=
  Order.zetaLowerLinearEquiv_apply ℝ c

@[simp]
lemma zetaLinearEquiv_symm_apply {α : Type*} [DecidableEq α] (F : Finset α → ℝ) :
    (zetaLinearEquiv α).symm F = mobiusTransform F :=
  Order.zetaLowerLinearEquiv_symm_apply ℝ F

/-- Left inversion: the Möbius transform of the zeta transform recovers the original function. -/
@[simp]
theorem mobiusTransform_zetaTransform {α : Type*} [DecidableEq α] (c : Finset α → ℝ) :
    mobiusTransform (zetaTransform c) = c :=
  Order.moebiusLowerTransform_zetaLowerTransform c

/-- Right inversion: the zeta transform of the Möbius transform recovers the original function. -/
@[simp]
theorem zetaTransform_mobiusTransform {α : Type*} [DecidableEq α] (F : Finset α → ℝ) :
    zetaTransform (mobiusTransform F) = F :=
  Order.zetaLowerTransform_moebiusLowerTransform F

@[simp]
lemma mobiusTransform_zero {α : Type*} [DecidableEq α] :
    mobiusTransform (0 : Finset α → ℝ) = 0 := by
  rw [← zetaLinearEquiv_symm_apply, map_zero]

@[simp]
lemma mobiusTransform_add {α : Type*} [DecidableEq α] (F G : Finset α → ℝ) :
    mobiusTransform (F + G) = mobiusTransform F + mobiusTransform G := by
  rw [← zetaLinearEquiv_symm_apply, map_add, zetaLinearEquiv_symm_apply, zetaLinearEquiv_symm_apply]

@[simp]
lemma mobiusTransform_smul {α : Type*} [DecidableEq α] (r : ℝ) (F : Finset α → ℝ) :
    mobiusTransform (r • F) = r • mobiusTransform F := by
  rw [← zetaLinearEquiv_symm_apply, map_smul, zetaLinearEquiv_symm_apply]

/-- Injectivity of `mobiusTransform` on `Finset α → ℝ`. -/
theorem mobiusTransform_injective {α : Type*} [DecidableEq α] :
    Function.Injective (mobiusTransform (α := α)) :=
  (zetaLinearEquiv α).symm.injective

/-- Injectivity of `zetaTransform` on `Finset α → ℝ`. -/
theorem zetaTransform_injective {α : Type*} [DecidableEq α] :
    Function.Injective (zetaTransform (α := α)) :=
  (zetaLinearEquiv α).injective

end MobiusTransform

/-! ### 2. Circuit Constraints, Exact Structure of `circuitSpace M`, and Counterexamples -/

section CircuitSpaceAndCounterexamples

/-- For any finite set `C : Finset α` and `F : Finset α → ℝ`, the alternating subset functional
`alphaOp C F` agrees with the Boolean-lattice Möbius transform `mobiusTransform F C`. -/
theorem alphaOp_eq_mobiusTransform {α : Type*} [DecidableEq α] (C : Finset α)
    (F : Finset α → ℝ) :
    alphaOp C F = mobiusTransform F C := by
  rw [alphaOp_apply, mobiusTransform_apply]

/-- Membership in `circuitSpace M` is equivalent to the vanishing of `mobiusTransform F` on every
finite circuit of `M`. -/
theorem mem_circuitSpace_iff_mobiusTransform {α : Type*} [DecidableEq α] (M : Matroid α)
    (F : Finset α → ℝ) :
    F ∈ circuitSpace M ↔ ∀ C : Finset α, M.IsCircuit (C : Set α) → mobiusTransform F C = 0 := by
  simp only [mem_circuitSpace_iff, alphaOp_eq_mobiusTransform]

/-- Canonical `ℝ`-linear isomorphism identifying the verbatim `circuitSpace M` with arbitrary real
assignments on non-circuit finite subsets `{T : Finset α // ¬ M.IsCircuit (T : Set α)} → ℝ`. -/
noncomputable def circuitSpaceEquiv {α : Type*} [DecidableEq α] (M : Matroid α) :
    circuitSpace M ≃ₗ[ℝ] ({T : Finset α // ¬ M.IsCircuit (T : Set α)} → ℝ) where
  toFun F T := mobiusTransform F.1 T.1
  map_add' F G := by
    ext T
    change mobiusTransform (F.1 + G.1) T.1 = mobiusTransform F.1 T.1 + mobiusTransform G.1 T.1
    rw [mobiusTransform_add, Pi.add_apply]
  map_smul' r F := by
    ext T
    change mobiusTransform (r • F.1) T.1 = r * mobiusTransform F.1 T.1
    rw [mobiusTransform_smul, Pi.smul_apply, smul_eq_mul]
  invFun c :=
    ⟨zetaTransform (fun T ↦ @dite ℝ (M.IsCircuit (T : Set α)) (Classical.propDecidable _)
      (fun _ ↦ 0) (fun h ↦ c ⟨T, h⟩)), by
        rw [mem_circuitSpace_iff_mobiusTransform]
        intro C hC
        rw [mobiusTransform_zetaTransform]
        exact dite_eq_left hC⟩
  left_inv F := by
    apply Subtype.ext
    have hcoeff : (fun T : Finset α ↦
        @dite ℝ (M.IsCircuit (T : Set α)) (Classical.propDecidable _)
          (fun _ ↦ 0) (fun _ ↦ mobiusTransform F.1 T)) = mobiusTransform F.1 := by
      ext T
      split_ifs with hT
      · exact ((mem_circuitSpace_iff_mobiusTransform M F.1).mp F.2 T hT).symm
      · rfl
    change zetaTransform (fun T : Finset α ↦
      @dite ℝ (M.IsCircuit (T : Set α)) (Classical.propDecidable _)
        (fun _ ↦ 0) (fun _ ↦ mobiusTransform F.1 T)) = F.1
    rw [hcoeff, zetaTransform_mobiusTransform]
  right_inv c := by
    ext ⟨T, hT⟩
    change mobiusTransform (zetaTransform (fun S : Finset α ↦
      @dite ℝ (M.IsCircuit (S : Set α)) (Classical.propDecidable _)
        (fun _ ↦ 0) (fun h ↦ c ⟨S, h⟩))) T = c ⟨T, hT⟩
    rw [mobiusTransform_zetaTransform]
    exact dite_eq_right hT

@[simp]
lemma circuitSpaceEquiv_apply {α : Type*} [DecidableEq α] (M : Matroid α)
    (F : circuitSpace M) (T : {T : Finset α // ¬ M.IsCircuit (T : Set α)}) :
    circuitSpaceEquiv M F T = mobiusTransform F.1 T.1 := rfl

@[simp]
lemma circuitSpaceEquiv_symm_apply {α : Type*} [DecidableEq α] (M : Matroid α)
    (c : {T : Finset α // ¬ M.IsCircuit (T : Set α)} → ℝ) (S : Finset α) :
    ((circuitSpaceEquiv M).symm c : Finset α → ℝ) S =
      ∑ T ∈ S.powerset, @dite ℝ (M.IsCircuit (T : Set α)) (Classical.propDecidable _)
        (fun _ ↦ 0) (fun h ↦ c ⟨T, h⟩) := by
  change zetaTransform (fun T : Finset α ↦
    @dite ℝ (M.IsCircuit (T : Set α)) (Classical.propDecidable _)
      (fun _ ↦ 0) (fun h ↦ c ⟨T, h⟩)) S = _
  rw [zetaTransform_apply]

/-- For every matroid `M`, the circuit-constraint map `circuitConstraintMap M` is surjective onto
`{C : Finset α // M.IsCircuit (C : Set α)} → ℝ`. -/
theorem surjective_circuitConstraintMap {α : Type*} (M : Matroid α) :
    Function.Surjective (circuitConstraintMap M) := by
  classical
  intro g
  refine ⟨zetaTransform (fun T ↦ @dite ℝ (M.IsCircuit (T : Set α)) (Classical.propDecidable _)
    (fun h ↦ g ⟨T, h⟩) (fun _ ↦ 0)), ?_⟩
  ext ⟨C, hC⟩
  rw [circuitConstraintMap_apply, alphaOp_eq_mobiusTransform, mobiusTransform_zetaTransform]
  exact dite_eq_left hC

/-- Exact dimension formula for `circuitSpace M` on a finite ground type `α`:
`\dim(F_M) = 2^{|\alpha|} - |\mathcal{C}_{\mathrm{fin}}(M)|`. -/
theorem finrank_circuitSpace {α : Type*} [Fintype α] (M : Matroid α) :
    Module.finrank ℝ (circuitSpace M) =
      2 ^ Fintype.card α - Nat.card {C : Finset α // M.IsCircuit (C : Set α)} := by
  classical
  rw [finrank_circuitSpace_eq_sub_finrank_range,
    LinearMap.range_eq_top.mpr (surjective_circuitConstraintMap M), finrank_top]
  let _ : Fintype {C : Finset α // M.IsCircuit (C : Set α)} := Fintype.ofFinite _
  rw [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

/-- Variant of `finrank_circuitSpace` expressed with `Fintype.card` when a `Fintype` instance on
the finite circuits is supplied. -/
theorem finrank_circuitSpace_eq_sub_fintypeCard {α : Type*} [Fintype α] (M : Matroid α)
    [Fintype {C : Finset α // M.IsCircuit (C : Set α)}] :
    Module.finrank ℝ (circuitSpace M) =
      2 ^ Fintype.card α - Fintype.card {C : Finset α // M.IsCircuit (C : Set α)} := by
  rw [finrank_circuitSpace, Nat.card_eq_fintype_card]

/-- Exact dimension formula for the verbatim uniform circuit-constrained space
`unifCircuitSpace n k`: `\dim(\mathcal{F}_{A(n,k)}) = 2^n - \binom{n}{k+1}`. -/
theorem finrank_unifCircuitSpace (n k : ℕ) :
    Module.finrank ℝ (unifCircuitSpace n k) = 2 ^ n - Nat.choose n (k + 1) := by
  rw [unifCircuitSpace_def, finrank_circuitSpace, Fintype.card_fin]
  have e : {C : Finset (Fin n) // (discriminantalMatroid n k).IsCircuit (C : Set (Fin n))} ≃
      {C : Finset (Fin n) // #C = k + 1} :=
    Equiv.subtypeEquivRight fun _ ↦ discriminantalMatroid_finset_isCircuit_iff
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_finset_len, Fintype.card_fin]

/-- Indicator of the full set `Finset.univ : Finset (Fin 4)` in `Finset (Fin 4) → ℝ`, providing
a concrete element of `unifCircuitSpace 4 2` whose Möbius transform does not vanish on all
dependent sets. -/
def topIndicatorFinFour : Finset (Fin 4) → ℝ :=
  fun S ↦ if S = Finset.univ then 1 else 0

lemma topIndicatorFinFour_def :
    topIndicatorFinFour = fun S : Finset (Fin 4) ↦ if S = Finset.univ then 1 else 0 := rfl

@[simp, grind =]
lemma topIndicatorFinFour_apply (S : Finset (Fin 4)) :
    topIndicatorFinFour S = if S = Finset.univ then 1 else 0 := rfl

/-- `topIndicatorFinFour` belongs to `unifCircuitSpace 4 2`. -/
theorem topIndicatorFinFour_mem_unifCircuitSpace :
    topIndicatorFinFour ∈ unifCircuitSpace 4 2 := by
  rw [mem_unifCircuitSpace_iff]
  intro C hC
  rw [alphaOp_apply]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hSle : #S ≤ 3 := (Finset.card_le_card (Finset.mem_powerset.mp hS)).trans hC.le
  have hne : S ≠ Finset.univ := by
    intro h
    rw [h, Finset.card_univ, Fintype.card_fin] at hSle
    omega
  simp [topIndicatorFinFour_apply, hne]

/-- Evaluating the Möbius transform of `topIndicatorFinFour` on `Finset.univ` yields `1`. -/
theorem mobiusTransform_topIndicatorFinFour_univ :
    mobiusTransform topIndicatorFinFour Finset.univ = 1 := by
  rw [mobiusTransform_apply, Finset.powerset_univ, Finset.sum_eq_single Finset.univ]
  · simp [topIndicatorFinFour_apply]
  · intro T _ hT
    simp [topIndicatorFinFour_apply, hT]
  · intro hmem
    exact absurd (Finset.mem_univ Finset.univ) hmem

/-- `Finset.univ : Set (Fin 4)` is a dependent set in `discriminantalMatroid 4 2` (`U_{2,4}`). -/
theorem dep_univ_discriminantalMatroid_four_two :
    (discriminantalMatroid 4 2).Dep ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)) := by
  rw [discriminantalMatroid_dep_iff]
  simp only [Nat.cast_ofNat, Finset.coe_univ, Set.encard_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin]
  decide

/-- Dimension of `unifCircuitSpace 4 2`: `Module.finrank ℝ (unifCircuitSpace 4 2) = 12`. -/
theorem finrank_unifCircuitSpace_four_two :
    Module.finrank ℝ (unifCircuitSpace 4 2) = 12 := by
  rw [finrank_unifCircuitSpace]
  norm_num [Nat.choose]

/-- The number of finite independent subsets of `discriminantalMatroid n k` equals
`\sum_{i=0}^k \binom{n}{i}`. -/
theorem card_indep_discriminantalMatroid_eq (n k : ℕ) :
    Nat.card {I : Finset (Fin n) // (discriminantalMatroid n k).Indep (I : Set (Fin n))} =
      ∑ i ∈ Finset.range (k + 1), Nat.choose n i := by
  let e : {I : Finset (Fin n) // (discriminantalMatroid n k).Indep (I : Set (Fin n))} ≃
      Σ i : Fin (k + 1), {I : Finset (Fin n) // #I = i.1} :=
    { toFun := fun I ↦
        ⟨⟨#I.1, Nat.lt_succ_of_le (discriminantalMatroid_finset_indep_iff.mp I.2)⟩, ⟨I.1, rfl⟩⟩
      invFun := fun p ↦
        ⟨p.2.1, discriminantalMatroid_finset_indep_iff.mpr
          (by rw [p.2.2]; exact Nat.lt_succ_iff.mp p.1.2)⟩
      left_inv := fun I ↦ by ext; rfl
      right_inv := fun p ↦ by
        rcases p with ⟨⟨i, hi⟩, ⟨I, hI⟩⟩
        dsimp only at hI
        subst hI
        rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_finset_len, Fintype.card_fin, Fin.sum_univ_eq_sum_range]

/-- The number of independent subsets of `discriminantalMatroid 4 2` (`U_{2,4}`) equals `11`. -/
theorem card_indep_discriminantalMatroid_four_two :
    Nat.card {I : Finset (Fin 4) // (discriminantalMatroid 4 2).Indep (I : Set (Fin 4))} = 11 := by
  rw [card_indep_discriminantalMatroid_eq]
  decide

/-- Counterexample showing `Module.finrank ℝ (unifCircuitSpace 4 2) = 12 ≠ 11`, the number of
independent sets of `discriminantalMatroid 4 2` (`U_{2,4}`). -/
theorem finrank_unifCircuitSpace_four_two_ne_card_indep :
    Module.finrank ℝ (unifCircuitSpace 4 2) ≠
      Nat.card {I : Finset (Fin 4) // (discriminantalMatroid 4 2).Indep (I : Set (Fin 4))} := by
  rw [finrank_unifCircuitSpace_four_two, card_indep_discriminantalMatroid_four_two]
  omega

/-- Dimension of `unifCircuitSpace 3 1` (`U_{1,3}`) equals `5`. -/
theorem finrank_unifCircuitSpace_three_one :
    Module.finrank ℝ (unifCircuitSpace 3 1) = 5 := by
  rw [finrank_unifCircuitSpace]
  norm_num [Nat.choose]

/-- The number of independent subsets of `discriminantalMatroid 3 1` (`U_{1,3}`) equals `4`. -/
theorem card_indep_discriminantalMatroid_three_one :
    Nat.card {I : Finset (Fin 3) // (discriminantalMatroid 3 1).Indep (I : Set (Fin 3))} = 4 := by
  rw [card_indep_discriminantalMatroid_eq]
  decide

/-- Counterexample showing that a vacuous universal bound on circuit sizes does not force the
uniform-matroid dimension formula: on the free matroid `discriminantalMatroid 3 3` (`U_{3,3}`),
every circuit vacuously has cardinality `1 + 1`, yet `dim(circuitSpace (discriminantalMatroid 3 3))`
is `8` rather than `\sum_{i=0}^1 \binom{3}{i} = 4`. -/
theorem finrank_free_three_vacuous_circuits :
    (∀ C : Set (Fin 3), (discriminantalMatroid 3 3).IsCircuit C → C.encard = 1 + 1) ∧
      Module.finrank ℝ (circuitSpace (discriminantalMatroid 3 3)) = 8 ∧
      (∑ i ∈ Finset.range 2, Nat.choose 3 i) = 4 := by
  refine ⟨fun C hC ↦ ?_, ?_, by decide⟩
  · rw [discriminantalMatroid_isCircuit_iff] at hC
    have hle : C.encard ≤ 3 := by
      calc
        C.encard ≤ (Set.univ : Set (Fin 3)).encard := Set.encard_mono (Set.subset_univ C)
        _ = 3 := by simp
    exfalso
    have h4 : (4 : ℕ∞) ≤ 3 := by
      calc
        (4 : ℕ∞) = (3 : ℕ∞) + 1 := by norm_num
        _ = C.encard := hC.symm
        _ ≤ 3 := hle
    exact absurd h4 (by decide)
  · rw [← unifCircuitSpace_def, finrank_unifCircuitSpace]
    norm_num [Nat.choose_eq_zero_of_lt]

end CircuitSpaceAndCounterexamples

end Papers.arxiv_2604_02480

end
