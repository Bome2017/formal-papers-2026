module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pragnya Das, "Piecewise Linear Functions and
   Neural Network Expressivity via Discriminantal Arrangements", arXiv:2604.02480,
   https://arxiv.org/abs/2604.02480. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2604_02480.Preliminaries

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Circuit-Induced Linear Functionals and Circuit-Constrained Function Spaces

Formalization of Sections 2.4, 3.1, and 3.3 (`lines 197–227`, `334–358`) of Pragnya Das,
*Piecewise Linear Functions and Neural Network Expressivity via Discriminantal Arrangements*
(`arXiv:2604.02480`), defining inclusion–exclusion functionals $\alpha_C$, proving annihilation of
constants and affine functions, defining the circuit-constrained function spaces $\mathcal{F}_A$ /
$F_M$, and establishing the kernel and rank-nullity dimension formula $\dim(F_M) = 2^n -
\mathrm{rank}(T)$ as well as full dimensionality in the unconstrained (free-matroid) regime.

## Main declarations

- **Circuit-induced linear functionals (`\alpha_C`)**:
  - `Papers.arxiv_2604_02480.alphaOp`,
    `Papers.arxiv_2604_02480.alphaOp_def`,
    `Papers.arxiv_2604_02480.alphaOp_apply`,
    `Papers.arxiv_2604_02480.alphaOpLinearMap`,
    `Papers.arxiv_2604_02480.alphaOpLinearMap_apply`,
    `Papers.arxiv_2604_02480.alphaOp_insert_notMem`,
    `Papers.arxiv_2604_02480.alphaOp_const`,
    `Papers.arxiv_2604_02480.alphaOp_affine_eq_zero`,
    `Papers.arxiv_2604_02480.alphaOp_eq_zero_of_eqOn_affine`.
- **Circuit-constrained function spaces and rank-nullity dimension**:
  - `Papers.arxiv_2604_02480.circuitSpace`,
    `Papers.arxiv_2604_02480.circuitSpace_def`,
    `Papers.arxiv_2604_02480.mem_circuitSpace_iff`,
    `Papers.arxiv_2604_02480.unifCircuitSpace`,
    `Papers.arxiv_2604_02480.unifCircuitSpace_def`,
    `Papers.arxiv_2604_02480.mem_unifCircuitSpace_iff`,
    `Papers.arxiv_2604_02480.circuitSpace_emptyOn`,
    `Papers.arxiv_2604_02480.finrank_circuitSpace_emptyOn`,
    `Papers.arxiv_2604_02480.circuitSpace_le_of_circuits_subset`,
    `Papers.arxiv_2604_02480.circuitConstraintMap`,
    `Papers.arxiv_2604_02480.circuitConstraintMap_def`,
    `Papers.arxiv_2604_02480.circuitConstraintMap_apply`,
    `Papers.arxiv_2604_02480.circuitSpace_eq_ker_circuitConstraintMap`,
    `Papers.arxiv_2604_02480.finrank_circuitSpace_eq_sub_finrank_range`.

## Source correspondence

In `main.tex`:

- Section 2.4 (`lines 197–209`): `alphaOp`, `alphaOpLinearMap`, `alphaOp_insert_notMem`,
  `alphaOp_const`, `alphaOp_affine_eq_zero`, `alphaOp_eq_zero_of_eqOn_affine`.
- Section 3.1 (`lines 216–227`): `circuitSpace`, `unifCircuitSpace`.
- Section 3.3 (`lines 334–358`): `circuitConstraintMap`,
  `circuitSpace_eq_ker_circuitConstraintMap`, `finrank_circuitSpace_eq_sub_finrank_range`.
- Section 1 & Section 6.6 (`lines 116–117`, `833–837`, unconstrained benchmark):
  `circuitSpace_emptyOn`, `finrank_circuitSpace_emptyOn`.

## Formalization Notes
None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2604_02480

/-! ### 1. Circuit-Induced Linear Functionals -/

section CircuitFunctionals

/-- The inclusion–exclusion linear functional `\alpha_C(F)` associated with `C : Finset α`,
given by `\sum_{S \subseteq C} (-1)^{|C| - |S|} F(S)`. -/
def alphaOp {α : Type*} (C : Finset α) (F : Finset α → ℝ) : ℝ :=
  ∑ S ∈ C.powerset, (-1 : ℝ) ^ (#C - #S) * F S

lemma alphaOp_def {α : Type*} (C : Finset α) :
    alphaOp C = fun F ↦ ∑ S ∈ C.powerset, (-1 : ℝ) ^ (#C - #S) * F S := rfl

@[simp, grind =]
lemma alphaOp_apply {α : Type*} (C : Finset α) (F : Finset α → ℝ) :
    alphaOp C F = ∑ S ∈ C.powerset, (-1 : ℝ) ^ (#C - #S) * F S := rfl

/-- The functional `alphaOp C` bundled as an `ℝ`-linear map `(Finset α → ℝ) →ₗ[ℝ] ℝ`. -/
def alphaOpLinearMap {α : Type*} (C : Finset α) : (Finset α → ℝ) →ₗ[ℝ] ℝ where
  toFun := alphaOp C
  map_add' F G := by
    simp [alphaOp_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c F := by
    simp only [alphaOp_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    ring

@[simp, grind =]
lemma alphaOpLinearMap_apply {α : Type*} (C : Finset α) (F : Finset α → ℝ) :
    alphaOpLinearMap C F = alphaOp C F := rfl

/-- Recursive discrete-difference decomposition of `alphaOp` upon inserting an element `x ∉ C`. -/
theorem alphaOp_insert_notMem {α : Type*} [DecidableEq α] {x : α} {C : Finset α}
    (hx : x ∉ C) (F : Finset α → ℝ) :
    alphaOp (insert x C) F = alphaOp C (fun S ↦ F (insert x S)) - alphaOp C F := by
  have hdisj : Disjoint C.powerset (C.powerset.image (insert x)) := by
    rw [Finset.disjoint_left]
    intro S hS hSim
    rw [Finset.mem_powerset] at hS
    obtain ⟨T, -, rfl⟩ := Finset.mem_image.mp hSim
    exact hx (hS (Finset.mem_insert_self x T))
  have hinj : Set.InjOn (insert x) (C.powerset : Set (Finset α)) := by
    intro S hS T hT hst
    rw [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff] at hS hT
    have hxS : x ∉ S := fun h ↦ hx (hS h)
    have hxT : x ∉ T := fun h ↦ hx (hT h)
    rw [← Finset.erase_insert hxS, hst, Finset.erase_insert hxT]
  rw [alphaOp_apply, Finset.powerset_insert, Finset.sum_union hdisj,
    Finset.sum_image hinj, Finset.card_insert_of_notMem hx]
  have hsum1 : ∑ S ∈ C.powerset, (-1 : ℝ) ^ (#C + 1 - #S) * F S = -alphaOp C F := by
    rw [alphaOp_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hle : #S ≤ #C := Finset.card_le_card (Finset.mem_powerset.mp hS)
    have hsub : #C + 1 - #S = (#C - #S) + 1 := by omega
    rw [hsub, pow_succ]
    ring
  have hsum2 : ∑ S ∈ C.powerset, (-1 : ℝ) ^ (#C + 1 - #(insert x S)) * F (insert x S) =
      alphaOp C (fun S ↦ F (insert x S)) := by
    rw [alphaOp_apply]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hxS : x ∉ S := fun h ↦ hx (Finset.mem_powerset.mp hS h)
    rw [Finset.card_insert_of_notMem hxS]
    have hsub : #C + 1 - (#S + 1) = #C - #S := by omega
    rw [hsub]
  rw [hsum1, hsum2, add_comm, sub_eq_add_neg]

/-- On any nonempty finite set (`1 ≤ #C`), `alphaOp C` annihilates every constant function. -/
theorem alphaOp_const {α : Type*} {C : Finset α} (hC : 1 ≤ #C) (c : ℝ) :
    alphaOp C (fun _ ↦ c) = 0 := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #C)
  have hCeq : insert x (C.erase x) = C := Finset.insert_erase hx
  rw [← hCeq, alphaOp_insert_notMem (Finset.notMem_erase x C), sub_self]

/-- On any subset `C : Finset (Fin n)` of size `2 ≤ #C`, `alphaOp C` annihilates the set function
induced by any continuous affine map `g : (Fin n → ℝ) →ᴬ[ℝ] ℝ`. -/
theorem alphaOp_affine_eq_zero {n : ℕ} {C : Finset (Fin n)}
    (g : (Fin n → ℝ) →ᴬ[ℝ] ℝ) (hC : 2 ≤ #C) :
    alphaOp C (setFunOf g) = 0 := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #C)
  let C' : Finset (Fin n) := C.erase x
  have hC'card : 1 ≤ #C' := by
    have hcard : #C' + 1 = #C := Finset.card_erase_add_one hx
    omega
  have hxC' : x ∉ C' := Finset.notMem_erase x C
  have hCeq : insert x C' = C := Finset.insert_erase hx
  rw [← hCeq, alphaOp_insert_notMem hxC']
  have hdiff : alphaOp C' (fun S ↦ setFunOf g (insert x S)) - alphaOp C' (setFunOf g) =
      alphaOp C' (fun _ ↦ g.contLinear (indicatorVec {x})) := by
    simp only [alphaOp_apply, setFunOf_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hxS : x ∉ S := fun h ↦ hxC' (Finset.mem_powerset.mp hS h)
    rw [indicatorVec_insert_of_notMem hxS]
    have hmap : g (indicatorVec {x} + indicatorVec S) =
        g.contLinear (indicatorVec {x}) + g (indicatorVec S) := by
      simpa [vadd_eq_add] using g.map_vadd (indicatorVec S) (indicatorVec {x})
    rw [hmap]
    ring
  rw [hdiff, alphaOp_const hC'card]

/-- If `f : (Fin n → ℝ) → ℝ` agrees with a continuous affine map `g : (Fin n → ℝ) →ᴬ[ℝ] ℝ` on all
indicator vectors of subsets of `C` (`2 ≤ #C`), then `alphaOp C (setFunOf f) = 0`. -/
theorem alphaOp_eq_zero_of_eqOn_affine {n : ℕ} {C : Finset (Fin n)}
    {f : (Fin n → ℝ) → ℝ} (g : (Fin n → ℝ) →ᴬ[ℝ] ℝ) (hC : 2 ≤ #C)
    (hf : Set.EqOn f g (indicatorVec '' (C.powerset : Set (Finset (Fin n))))) :
    alphaOp C (setFunOf f) = 0 := by
  have heq : alphaOp C (setFunOf f) = alphaOp C (setFunOf g) := by
    simp only [alphaOp_apply, setFunOf_apply]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [hf ⟨S, hS, rfl⟩]
  rw [heq]
  exact alphaOp_affine_eq_zero g hC

end CircuitFunctionals

/-! ### 2. Circuit-Constrained Function Spaces and Rank-Nullity Dimension -/

section CircuitSpaces

/-- The circuit-constrained function space `F_M` of a matroid `M : Matroid α`, consisting of all
set functions `F : Finset α → ℝ` annihilated by `alphaOp C` on every finite circuit `C` of `M`. -/
def circuitSpace {α : Type*} (M : Matroid α) : Submodule ℝ (Finset α → ℝ) where
  carrier := {F | ∀ C : Finset α, M.IsCircuit (C : Set α) → alphaOp C F = 0}
  zero_mem' C _ := by simp
  add_mem' {F G} hF hG C hC := by
    change alphaOpLinearMap C (F + G) = 0
    rw [map_add, alphaOpLinearMap_apply, alphaOpLinearMap_apply, hF C hC, hG C hC, add_zero]
  smul_mem' c {F} hF C hC := by
    change alphaOpLinearMap C (c • F) = 0
    rw [map_smul, alphaOpLinearMap_apply, hF C hC, smul_zero]

lemma circuitSpace_def {α : Type*} (M : Matroid α) :
    (circuitSpace M : Set (Finset α → ℝ)) =
      {F | ∀ C : Finset α, M.IsCircuit (C : Set α) → alphaOp C F = 0} := rfl

@[simp, grind =]
lemma mem_circuitSpace_iff {α : Type*} (M : Matroid α) (F : Finset α → ℝ) :
    F ∈ circuitSpace M ↔ ∀ C : Finset α, M.IsCircuit (C : Set α) → alphaOp C F = 0 := Iff.rfl

/-- The circuit-constrained function space `\mathcal{F}_{A(n,k)}` associated with the uniform
discriminantal matroid `discriminantalMatroid n k`. -/
def unifCircuitSpace (n k : ℕ) : Submodule ℝ (Finset (Fin n) → ℝ) :=
  circuitSpace (discriminantalMatroid n k)

lemma unifCircuitSpace_def (n k : ℕ) :
    unifCircuitSpace n k = circuitSpace (discriminantalMatroid n k) := rfl

@[simp, grind =]
lemma mem_unifCircuitSpace_iff (n k : ℕ) (F : Finset (Fin n) → ℝ) :
    F ∈ unifCircuitSpace n k ↔ ∀ C : Finset (Fin n), #C = k + 1 → alphaOp C F = 0 := by
  simp only [unifCircuitSpace_def, mem_circuitSpace_iff, discriminantalMatroid_finset_isCircuit_iff]

/-- On the empty matroid `Matroid.emptyOn α` (which has no circuits), `circuitSpace` is the full
ambient space `⊤`. -/
@[simp]
theorem circuitSpace_emptyOn (α : Type*) :
    circuitSpace (Matroid.emptyOn α) = ⊤ := by
  ext F
  simp only [mem_circuitSpace_iff, Submodule.mem_top, iff_true]
  intro C hC
  obtain ⟨x, hx⟩ := hC.nonempty
  exact (hC.subset_ground hx).elim

/-- On a finite ground type `α`, the unconstrained space `circuitSpace (Matroid.emptyOn α)` has
full dimension `2^{|\alpha|}`. -/
theorem finrank_circuitSpace_emptyOn (α : Type*) [Fintype α] :
    Module.finrank ℝ (circuitSpace (Matroid.emptyOn α)) = 2 ^ Fintype.card α := by
  rw [circuitSpace_emptyOn, finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_finset]

/-- Enlarging the family of circuits shrinks the circuit-constrained function space. -/
theorem circuitSpace_le_of_circuits_subset {α : Type*} {M₁ M₂ : Matroid α}
    (h : ∀ C : Finset α, M₁.IsCircuit (C : Set α) → M₂.IsCircuit (C : Set α)) :
    circuitSpace M₂ ≤ circuitSpace M₁ :=
  fun _ hF C hC ↦ hF C (h C hC)

/-- The `ℝ`-linear constraint operator `T(F) = (\alpha_C(F))_C` indexed by the finite circuits of
a matroid `M`. -/
def circuitConstraintMap {α : Type*} (M : Matroid α) :
    (Finset α → ℝ) →ₗ[ℝ] ({C : Finset α // M.IsCircuit (C : Set α)} → ℝ) where
  toFun F C := alphaOp C.1 F
  map_add' F G := by
    ext C
    change alphaOpLinearMap C.1 (F + G) = alphaOpLinearMap C.1 F + alphaOpLinearMap C.1 G
    exact map_add (alphaOpLinearMap C.1) F G
  map_smul' c F := by
    ext C
    change alphaOpLinearMap C.1 (c • F) = c * alphaOpLinearMap C.1 F
    exact map_smul (alphaOpLinearMap C.1) c F

lemma circuitConstraintMap_def {α : Type*} (M : Matroid α) (F : Finset α → ℝ) :
    circuitConstraintMap M F = fun C ↦ alphaOp C.1 F := rfl

@[simp, grind =]
lemma circuitConstraintMap_apply {α : Type*} (M : Matroid α) (F : Finset α → ℝ)
    (C : {C : Finset α // M.IsCircuit (C : Set α)}) :
    circuitConstraintMap M F C = alphaOp C.1 F := rfl

/-- The circuit-constrained function space `circuitSpace M` coincides with the kernel of
`circuitConstraintMap M`. -/
theorem circuitSpace_eq_ker_circuitConstraintMap {α : Type*} (M : Matroid α) :
    circuitSpace M = LinearMap.ker (circuitConstraintMap M) := by
  ext F
  simp only [mem_circuitSpace_iff, LinearMap.mem_ker, funext_iff, Pi.zero_apply,
    circuitConstraintMap_apply, Subtype.forall]

/-- Dimension formula for the circuit-constrained function space on a finite ground type `α`:
`\dim(F_M) = 2^{|\alpha|} - \mathrm{rank}(T)` where `T = circuitConstraintMap M`. -/
theorem finrank_circuitSpace_eq_sub_finrank_range {α : Type*} [Fintype α] (M : Matroid α) :
    Module.finrank ℝ (circuitSpace M) =
      2 ^ Fintype.card α - Module.finrank ℝ (LinearMap.range (circuitConstraintMap M)) := by
  rw [circuitSpace_eq_ker_circuitConstraintMap]
  have hrk := LinearMap.finrank_range_add_finrank_ker (circuitConstraintMap M)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_finset] at hrk
  omega

end CircuitSpaces

end Papers.arxiv_2604_02480

end
