module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Öffner, Michael Redle, Davide
   Torlo, "High-order positivity-preserving well-balanced schemes: combining flux globalization
   with modified Patankar deferred correction methods", arXiv:2610.21857,
   https://arxiv.org/abs/2610.21857. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21857.FluxGlobalization
public import Papers.arxiv_2610_21857.ModifiedPatankarDeC

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unconditionally Positive Well-Balanced Flux-Globalization mPDeC Scheme

This module formalizes Section 4 of Öffner, Redle, and Torlo
(`arXiv:2610.21857`):
- Positive/negative global numerical flux splitting `fluxPos` (`K^+`) and `fluxNeg` (`K^-`),
- The global-flux production–destruction decomposition `fluxGlobalizationPDS` (`e:pd_entries`)
  on a periodic 1-D grid `Fin (N + 2)` (`N + 2 ≥ 3` cells), establishing conservativity
  (`p_{j,k} = d_{k,j}`), vanishing diagonal self-exchange (`p_{j,j} = d_{j,j} = 0`), and
  equivalence of the induced PDS right-hand side with the semi-discretization (`e:fd_semi_disc`),
- Dry-region interface height adjustment (`adjustDryInterfaceHeights`) preserving numerical-flux
  conservation (`e:smallhhat`),
- Exact well-balancedness of the first-order modified Patankar–Euler step (`e:mP`) and of the
  full multi-iteration, multi-subnode mPDeC scheme (`IsMPDeCStageHistory`,
  `mpdec_well_balanced_of_semi_discrete_wb`) whenever the global numerical fluxes are constant
  across interfaces,
- Unconditional positivity preservation and exact discrete mass conservation across all mPDeC
  iterations and subnodes (`mpdec_unconditional_positivity_and_conservation`),
- Well-balancedness of the classical DeC momentum evolution
  (`dec_momentum_well_balanced_of_semi_discrete_wb`).

All results are established under standard Lean axioms.

## Main declarations
- `fluxPos`, `fluxNeg`, `fluxPos_nonneg`, `fluxNeg_nonneg`, `fluxPos_sub_fluxNeg`.
- `fluxGlobalizationPDS`, `fluxGlobalizationPDS_isConservative`,
  `fluxGlobalizationPDS_prod_diag_zero`, `fluxGlobalizationPDS_dest_diag_zero`,
  `fluxGlobalizationPDS_rhs_eq`, `fluxGlobalizationPDS_rhs_zero_of_wb`.
- `adjustDryInterfaceHeights`, `adjustDryInterfaceHeights_eq_of_eq`.
- `mpEuler_well_balanced_of_semi_discrete_wb`, `IsMPDeCStageHistory`,
  `mpdec_const_isStageHistory_of_semi_discrete_wb`, `mpdec_well_balanced_of_semi_discrete_wb`,
  `mpdec_unconditional_positivity_and_conservation`,
  `dec_momentum_well_balanced_of_semi_discrete_wb`.

## Source correspondence
- `PatankarWB.tex`, Section 4 (`\label{sec4}`, eqs. `(4.1)`–`(4.2)`,
  Remarks 4.1–4.3, and Theorem 4.1, lines 1030–1137).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2610_21857

/-! ### 1. Positive/negative numerical flux splitting (`K^+` and `K^-`) -/

/-- Positive part `K^+ = max(K, 0)` of a numerical global flux (`e:pd_entries`). -/
def fluxPos (x : ℝ) : ℝ :=
  max x 0

/-- Negative part `K^- = -min(K, 0)` of a numerical global flux (`e:pd_entries`). -/
def fluxNeg (x : ℝ) : ℝ :=
  -min x 0

/-- Definitional expansion of `fluxPos`. -/
theorem fluxPos_def (x : ℝ) : fluxPos x = max x 0 := by
  unfold fluxPos; rfl

/-- Definitional expansion of `fluxNeg`. -/
theorem fluxNeg_def (x : ℝ) : fluxNeg x = -min x 0 := by
  unfold fluxNeg; rfl

/-- Evaluation of `fluxPos`. -/
@[simp, grind =]
theorem fluxPos_apply (x : ℝ) : fluxPos x = max x 0 := by
  unfold fluxPos; rfl

/-- Evaluation of `fluxNeg`. -/
@[simp, grind =]
theorem fluxNeg_apply (x : ℝ) : fluxNeg x = -min x 0 := by
  unfold fluxNeg; rfl

/-- Nonnegativity of `fluxPos`. -/
theorem fluxPos_nonneg (x : ℝ) : 0 ≤ fluxPos x := by
  rw [fluxPos_apply]
  exact le_max_right x 0

/-- Nonnegativity of `fluxNeg`. -/
theorem fluxNeg_nonneg (x : ℝ) : 0 ≤ fluxNeg x := by
  rw [fluxNeg_apply]
  exact neg_nonneg.mpr (min_le_right x 0)

/-- Exact signed decomposition `K^+ - K^- = K`. -/
theorem fluxPos_sub_fluxNeg (x : ℝ) : fluxPos x - fluxNeg x = x := by
  rcases le_total 0 x with hx | hx
  · simp [fluxPos_apply, fluxNeg_apply, max_eq_left hx, min_eq_right hx]
  · simp [fluxPos_apply, fluxNeg_apply, max_eq_right hx, min_eq_left hx]

/-! ### 2. Global-flux production–destruction decomposition (`e:pd_entries`) -/

private lemma fin_one_ne_zero (N : ℕ) : (1 : Fin (N + 2)) ≠ 0 := by
  intro h
  have hval := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (by omega : 1 < N + 2)] at hval

private lemma fin_two_ne_zero {N : ℕ} (hN : 1 ≤ N) : (1 : Fin (N + 2)) + 1 ≠ 0 := by
  intro h
  have hval := congrArg Fin.val h
  have hmod1 : (1 : Fin (N + 2)).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < N + 2)
  rw [Fin.val_add, hmod1, Nat.mod_eq_of_lt (by omega : 1 + 1 < N + 2), Fin.val_zero] at hval
  omega

private lemma fin_add_one_ne_self {N : ℕ} (j : Fin (N + 2)) : j + 1 ≠ j := by
  intro h
  exact fin_one_ne_zero N (add_left_cancel (h.trans (add_zero j).symm))

private lemma fin_sub_one_ne_self {N : ℕ} (j : Fin (N + 2)) : j - 1 ≠ j := by
  intro h
  have h1 : j = j + 1 := by
    calc j = j - 1 + 1 := (sub_add_cancel j 1).symm
      _ = j + 1 := by rw [h]
  exact fin_one_ne_zero N (add_left_cancel (h1.symm.trans (add_zero j).symm))

private lemma fin_sub_one_ne_add_one {N : ℕ} (hN : 1 ≤ N) (j : Fin (N + 2)) : j - 1 ≠ j + 1 := by
  intro h
  have h2 : j + 0 = j + ((1 : Fin (N + 2)) + 1) := by
    calc j + 0 = j - 1 + 1 := by rw [add_zero, sub_add_cancel]
      _ = j + 1 + 1 := by rw [h]
      _ = j + ((1 : Fin (N + 2)) + 1) := add_assoc j 1 1
  exact fin_two_ne_zero hN (add_left_cancel h2).symm

private lemma fin_eq_sub_one_iff {N : ℕ} (j k : Fin (N + 2)) : k = j - 1 ↔ j = k + 1 :=
  ⟨fun h ↦ by rw [h, sub_add_cancel], fun h ↦ by rw [h, add_sub_cancel_right]⟩

private lemma fin_eq_add_one_iff {N : ℕ} (j k : Fin (N + 2)) : k = j + 1 ↔ j = k - 1 :=
  ⟨fun h ↦ by rw [h, add_sub_cancel_right], fun h ↦ by rw [h, sub_add_cancel]⟩

/-- Global-flux production–destruction system (`e:pd_entries`) on a periodic 1-D grid
`Fin (N + 2)` with mesh spacing `0 < dx` and interface global numerical flux operator
`K_half c j = K_{j+1/2}(c)`:
- `p_{j,j-1} = (1 / dx) K^+_{j-1/2}`, `p_{j,j+1} = (1 / dx) K^-_{j+1/2}`,
- `d_{j,j-1} = (1 / dx) K^-_{j-1/2}`, `d_{j,j+1} = (1 / dx) K^+_{j+1/2}`. -/
noncomputable def fluxGlobalizationPDS (N : ℕ) (dx : ℝ) (hdx : 0 < dx)
    (K_half : (Fin (N + 2) → ℝ) → Fin (N + 2) → ℝ) :
    ProductionDestructionSystem (N + 2) where
  prod c j k :=
    if k = j - 1 then (1 / dx) * fluxPos (K_half c (j - 1))
    else if k = j + 1 then (1 / dx) * fluxNeg (K_half c j)
    else 0
  dest c j k :=
    if k = j - 1 then (1 / dx) * fluxNeg (K_half c (j - 1))
    else if k = j + 1 then (1 / dx) * fluxPos (K_half c j)
    else 0
  prod_nonneg c j k := by
    split_ifs
    · exact mul_nonneg (one_div_nonneg.mpr hdx.le) (fluxPos_nonneg _)
    · exact mul_nonneg (one_div_nonneg.mpr hdx.le) (fluxNeg_nonneg _)
    · exact le_rfl
  dest_nonneg c j k := by
    split_ifs
    · exact mul_nonneg (one_div_nonneg.mpr hdx.le) (fluxNeg_nonneg _)
    · exact mul_nonneg (one_div_nonneg.mpr hdx.le) (fluxPos_nonneg _)
    · exact le_rfl

/-- Evaluation of production rates in `fluxGlobalizationPDS`. -/
theorem fluxGlobalizationPDS_prod_apply (N : ℕ) (dx : ℝ) (hdx : 0 < dx)
    (K_half : (Fin (N + 2) → ℝ) → Fin (N + 2) → ℝ)
    (c : Fin (N + 2) → ℝ) (j k : Fin (N + 2)) :
    (fluxGlobalizationPDS N dx hdx K_half).prod c j k =
      if k = j - 1 then (1 / dx) * fluxPos (K_half c (j - 1))
      else if k = j + 1 then (1 / dx) * fluxNeg (K_half c j)
      else 0 := by
  unfold fluxGlobalizationPDS; rfl

/-- Evaluation of destruction rates in `fluxGlobalizationPDS`. -/
theorem fluxGlobalizationPDS_dest_apply (N : ℕ) (dx : ℝ) (hdx : 0 < dx)
    (K_half : (Fin (N + 2) → ℝ) → Fin (N + 2) → ℝ)
    (c : Fin (N + 2) → ℝ) (j k : Fin (N + 2)) :
    (fluxGlobalizationPDS N dx hdx K_half).dest c j k =
      if k = j - 1 then (1 / dx) * fluxNeg (K_half c (j - 1))
      else if k = j + 1 then (1 / dx) * fluxPos (K_half c j)
      else 0 := by
  unfold fluxGlobalizationPDS; rfl

private lemma ite_true_of {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a :=
  ite_eq_left_iff.mpr fun nh ↦ absurd h nh

private lemma ite_false_of {α : Type*} {P : Prop} [Decidable P] (h : ¬P) (a b : α) :
    (if P then a else b) = b :=
  ite_eq_right_iff.mpr fun hp ↦ absurd hp h

/-- Conservativity `p_{j,k}(c) = d_{k,j}(c)` of `fluxGlobalizationPDS` on a periodic grid with
`N + 2 ≥ 3` cells (`1 ≤ N`). -/
theorem fluxGlobalizationPDS_isConservative {N : ℕ} (hN : 1 ≤ N) (dx : ℝ) (hdx : 0 < dx)
    (K_half : (Fin (N + 2) → ℝ) → Fin (N + 2) → ℝ) :
    (fluxGlobalizationPDS N dx hdx K_half).IsConservative := by
  rw [ProductionDestructionSystem.isConservative_iff]
  intro c j k
  rw [fluxGlobalizationPDS_prod_apply, fluxGlobalizationPDS_dest_apply]
  by_cases h1 : k = j - 1
  · have hj1 : j = k + 1 := (fin_eq_sub_one_iff j k).mp h1
    have hj2 : j ≠ k - 1 := by
      rw [hj1]
      exact (fin_sub_one_ne_add_one hN k).symm
    rw [ite_true_of h1, ite_false_of hj2, ite_true_of hj1, h1]
  · by_cases h2 : k = j + 1
    · have hj2 : j = k - 1 := (fin_eq_add_one_iff j k).mp h2
      rw [ite_false_of h1, ite_true_of h2, ite_true_of hj2, hj2]
    · have hj1 : j ≠ k + 1 := fun h ↦ h1 ((fin_eq_sub_one_iff j k).mpr h)
      have hj2 : j ≠ k - 1 := fun h ↦ h2 ((fin_eq_add_one_iff j k).mpr h)
      rw [ite_false_of h1, ite_false_of h2, ite_false_of hj2, ite_false_of hj1]

/-- Diagonal production terms vanish (`p_{j,j}(c) = 0`) because `j - 1 ≠ j` and `j + 1 ≠ j`. -/
theorem fluxGlobalizationPDS_prod_diag_zero (N : ℕ) (dx : ℝ) (hdx : 0 < dx)
    (K_half : (Fin (N + 2) → ℝ) → Fin (N + 2) → ℝ)
    (c : Fin (N + 2) → ℝ) (j : Fin (N + 2)) :
    (fluxGlobalizationPDS N dx hdx K_half).prod c j j = 0 := by
  rw [fluxGlobalizationPDS_prod_apply,
    ite_false_of (fin_sub_one_ne_self j).symm, ite_false_of (fin_add_one_ne_self j).symm]

/-- Diagonal destruction terms vanish (`d_{j,j}(c) = 0`) because `j - 1 ≠ j` and `j + 1 ≠ j`. -/
theorem fluxGlobalizationPDS_dest_diag_zero (N : ℕ) (dx : ℝ) (hdx : 0 < dx)
    (K_half : (Fin (N + 2) → ℝ) → Fin (N + 2) → ℝ)
    (c : Fin (N + 2) → ℝ) (j : Fin (N + 2)) :
    (fluxGlobalizationPDS N dx hdx K_half).dest c j j = 0 := by
  rw [fluxGlobalizationPDS_dest_apply,
    ite_false_of (fin_sub_one_ne_self j).symm, ite_false_of (fin_add_one_ne_self j).symm]

/-- Exact recovery of the quasi-conservative semi-discretization (`e:fd_semi_disc`):
`pdsRhs (fluxGlobalizationPDS N dx hdx K_half) c j =
-(1 / dx) * (K_half c j - K_half c (j - 1))`. -/
theorem fluxGlobalizationPDS_rhs_eq {N : ℕ} (hN : 1 ≤ N) (dx : ℝ) (hdx : 0 < dx)
    (K_half : (Fin (N + 2) → ℝ) → Fin (N + 2) → ℝ)
    (c : Fin (N + 2) → ℝ) (j : Fin (N + 2)) :
    pdsRhs (fluxGlobalizationPDS N dx hdx K_half) c j =
      -(1 / dx) * (K_half c j - K_half c (j - 1)) := by
  rw [pdsRhs_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (j - 1))]
  have hmem : j + 1 ∈ Finset.univ.erase (j - 1) :=
    Finset.mem_erase.mpr ⟨(fin_sub_one_ne_add_one hN j).symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ _ hmem]
  have hrest : ∑ k ∈ (Finset.univ.erase (j - 1)).erase (j + 1),
      ((fluxGlobalizationPDS N dx hdx K_half).prod c j k -
       (fluxGlobalizationPDS N dx hdx K_half).dest c j k) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 : k ≠ j + 1 := (Finset.mem_erase.mp hk).1
    have hk2 : k ≠ j - 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [fluxGlobalizationPDS_prod_apply, fluxGlobalizationPDS_dest_apply,
      ite_false_of hk2, ite_false_of hk1, ite_false_of hk2, ite_false_of hk1, sub_self]
  rw [hrest, add_zero]
  have hne : j + 1 ≠ j - 1 := (fin_sub_one_ne_add_one hN j).symm
  rw [fluxGlobalizationPDS_prod_apply, fluxGlobalizationPDS_dest_apply,
    fluxGlobalizationPDS_prod_apply, fluxGlobalizationPDS_dest_apply,
    ite_true_of (rfl : j - 1 = j - 1), ite_true_of (rfl : j - 1 = j - 1),
    ite_false_of hne, ite_true_of (rfl : j + 1 = j + 1),
    ite_false_of hne, ite_true_of (rfl : j + 1 = j + 1)]
  have hL : (1 / dx) * fluxPos (K_half c (j - 1)) - (1 / dx) * fluxNeg (K_half c (j - 1)) =
      (1 / dx) * K_half c (j - 1) := by
    rw [← mul_sub, fluxPos_sub_fluxNeg]
  have hR : (1 / dx) * fluxNeg (K_half c j) - (1 / dx) * fluxPos (K_half c j) =
      -(1 / dx) * K_half c j := by
    have hsub : fluxNeg (K_half c j) - fluxPos (K_half c j) = -K_half c j := by
      linarith [fluxPos_sub_fluxNeg (K_half c j)]
    calc (1 / dx) * fluxNeg (K_half c j) - (1 / dx) * fluxPos (K_half c j)
        = (1 / dx) * (fluxNeg (K_half c j) - fluxPos (K_half c j)) := by ring
      _ = (1 / dx) * (-K_half c j) := by rw [hsub]
      _ = -(1 / dx) * K_half c j := by ring
  rw [hL, hR]
  ring

/-- Whenever the spatial semi-discretization is well-balanced at `c_eq`
(`∀ j, K_half c_eq j = K_eq`), every component of
`pdsRhs (fluxGlobalizationPDS N dx hdx K_half) c_eq` vanishes identically. -/
theorem fluxGlobalizationPDS_rhs_zero_of_wb {N : ℕ} (hN : 1 ≤ N) (dx : ℝ) (hdx : 0 < dx)
    (K_half : (Fin (N + 2) → ℝ) → Fin (N + 2) → ℝ)
    {c_eq : Fin (N + 2) → ℝ} {K_eq : ℝ}
    (hwb : ∀ j : Fin (N + 2), K_half c_eq j = K_eq) (j : Fin (N + 2)) :
    pdsRhs (fluxGlobalizationPDS N dx hdx K_half) c_eq j = 0 := by
  rw [fluxGlobalizationPDS_rhs_eq hN dx hdx K_half c_eq j, hwb j, hwb (j - 1), sub_self, mul_zero]

/-! ### 3. Dry-region interface height adjustment -/

/-- Simultaneous dry-region adjustment of interface water heights `(h_j^E, h_{j+1}^W)`: if
`min(h_j^E, h_{j+1}^W) ≤ 10^{-15}`, both states are lifted to `10^{-16}`; otherwise they remain
unchanged. -/
noncomputable def adjustDryInterfaceHeights (hE hW : ℝ) : ℝ × ℝ :=
  if min hE hW ≤ 1e-15 then (1e-16, 1e-16) else (hE, hW)

/-- Whenever `hE = hW`, `adjustDryInterfaceHeights` preserves equality of the left and right
interface water heights, ensuring cancellation of numerical dissipation in `pccuFlux`. -/
theorem adjustDryInterfaceHeights_eq_of_eq {hE hW : ℝ} (h : hE = hW) :
    (adjustDryInterfaceHeights hE hW).1 = (adjustDryInterfaceHeights hE hW).2 := by
  unfold adjustDryInterfaceHeights
  split_ifs
  · rfl
  · exact h

/-! ### 4. Well-balancedness and unconditional positivity of mPDeC (`e:mP`, `e:mPDeC`) -/

/-- Well-balancedness of a single modified Patankar–Euler step (`e:mP`): if `0 < dx`, `0 ≤ dt`,
`∀ j, 0 < c_eq j`, and `∀ j, K_half c_eq j = K_eq` (covering both `0 ≤ K_eq` and `K_eq < 0`), then
`c_eq` is a fixed point of `IsMPEulerStep (fluxGlobalizationPDS N dx hdx K_half) dt` and is the
unique solution `y` of `mpdecMassMatrix ... *ᵥ y = c_eq`. -/
theorem mpEuler_well_balanced_of_semi_discrete_wb {N : ℕ} (hN : 1 ≤ N)
    {dx dt : ℝ} (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (K_half : (Fin (N + 2) → ℝ) → Fin (N + 2) → ℝ)
    {c_eq : Fin (N + 2) → ℝ} {K_eq : ℝ}
    (hc_pos : ∀ j : Fin (N + 2), 0 < c_eq j)
    (hwb : ∀ j : Fin (N + 2), K_half c_eq j = K_eq) :
    IsMPEulerStep (fluxGlobalizationPDS N dx hdx K_half) dt c_eq c_eq ∧
      (∀ y : Fin (N + 2) → ℝ,
        mpdecMassMatrix (fluxGlobalizationPDS N dx hdx K_half) ![![(1 : ℝ)]] dt c_eq
          (fun _ : Fin 1 ↦ c_eq) 0 *ᵥ y = c_eq → y = c_eq) := by
  refine ⟨?_, ?_⟩
  · rw [isMPEulerStep_iff]
    intro j
    have hdiv : ∀ k : Fin (N + 2), c_eq k / c_eq k = 1 := fun k ↦ div_self (hc_pos k).ne'
    simp_rw [hdiv, mul_one, ← Finset.sum_sub_distrib]
    have hrhs : ∑ k : Fin (N + 2),
        ((fluxGlobalizationPDS N dx hdx K_half).prod c_eq j k -
         (fluxGlobalizationPDS N dx hdx K_half).dest c_eq j k) = 0 := by
      rw [← pdsRhs_apply]
      exact fluxGlobalizationPDS_rhs_zero_of_wb hN dx hdx K_half hwb j
    rw [hrhs, mul_zero, add_zero]
  · intro y hy
    refine mpdecMassMatrix_eq_self_of_mulVec_eq_self_of_rhs_zero
      (fluxGlobalizationPDS_isConservative hN dx hdx K_half)
      (fluxGlobalizationPDS_prod_diag_zero N dx hdx K_half)
      ![![(1 : ℝ)]] hdt rfl hc_pos (fun _ : Fin 1 ↦ c_eq) ?_ 0 hy
    intro _ j
    rw [ProductionDestructionSystem.rhs_apply, ← pdsRhs_apply]
    exact fluxGlobalizationPDS_rhs_zero_of_wb hN dx hdx K_half hwb j

/-- Multi-iteration, multi-subnode mPDeC stage history `c^(m)` (`0 ≤ m ≤ M`) initialized at
`c^(0)_ℓ = c0` and advancing each iteration `m + 1` and subnode `ℓ` via the linearly implicit
mass-matrix system `mpdecMassMatrix pds θ dt (c m ℓ) (c m) ℓ *ᵥ c (m + 1) ℓ = c0` (`e:massmat`). -/
def IsMPDeCStageHistory {S r : ℕ} (pds : ProductionDestructionSystem S)
    (θ : Fin (r + 1) → Fin (r + 1) → ℝ) (dt : ℝ) (c0 : Fin S → ℝ)
    (M : ℕ) (c : ℕ → Fin (r + 1) → Fin S → ℝ) : Prop :=
  (∀ l : Fin (r + 1), c 0 l = c0) ∧
    ∀ m : ℕ, m < M → ∀ l : Fin (r + 1),
      mpdecMassMatrix pds θ dt (c m l) (c m) l *ᵥ c (m + 1) l = c0

/-- Definitional expansion of `IsMPDeCStageHistory`. -/
theorem isMPDeCStageHistory_def {S r : ℕ} (pds : ProductionDestructionSystem S)
    (θ : Fin (r + 1) → Fin (r + 1) → ℝ) (dt : ℝ) (c0 : Fin S → ℝ)
    (M : ℕ) (c : ℕ → Fin (r + 1) → Fin S → ℝ) :
    IsMPDeCStageHistory pds θ dt c0 M c ↔
      (∀ l : Fin (r + 1), c 0 l = c0) ∧
        ∀ m : ℕ, m < M → ∀ l : Fin (r + 1),
          mpdecMassMatrix pds θ dt (c m l) (c m) l *ᵥ c (m + 1) l = c0 := by
  unfold IsMPDeCStageHistory; rfl

/-- Characterization of `IsMPDeCStageHistory`. -/
@[simp, grind =]
theorem isMPDeCStageHistory_iff {S r : ℕ} {pds : ProductionDestructionSystem S}
    {θ : Fin (r + 1) → Fin (r + 1) → ℝ} {dt : ℝ} {c0 : Fin S → ℝ}
    {M : ℕ} {c : ℕ → Fin (r + 1) → Fin S → ℝ} :
    IsMPDeCStageHistory pds θ dt c0 M c ↔
      (∀ l : Fin (r + 1), c 0 l = c0) ∧
        ∀ m : ℕ, m < M → ∀ l : Fin (r + 1),
          mpdecMassMatrix pds θ dt (c m l) (c m) l *ᵥ c (m + 1) l = c0 := by
  unfold IsMPDeCStageHistory; rfl

/-- At any well-balanced equilibrium `c_eq > 0`, the constant stage trajectory `fun _ _ ↦ c_eq` is
a valid `IsMPDeCStageHistory`. -/
theorem mpdec_const_isStageHistory_of_semi_discrete_wb {N r M : ℕ} (hN : 1 ≤ N)
    {dx : ℝ} (hdx : 0 < dx) (dt : ℝ)
    (K_half : (Fin (N + 2) → ℝ) → Fin (N + 2) → ℝ)
    (θ : Fin (r + 1) → Fin (r + 1) → ℝ)
    {c_eq : Fin (N + 2) → ℝ} {K_eq : ℝ}
    (hc_pos : ∀ j : Fin (N + 2), 0 < c_eq j)
    (hwb : ∀ j : Fin (N + 2), K_half c_eq j = K_eq) :
    IsMPDeCStageHistory (fluxGlobalizationPDS N dx hdx K_half) θ dt c_eq M
      (fun _ _ ↦ c_eq) := by
  refine ⟨fun _ ↦ rfl, fun m _ l ↦ ?_⟩
  refine mpdecMassMatrix_mulVec_eq_self_of_rhs_zero
    (fluxGlobalizationPDS N dx hdx K_half)
    θ dt rfl hc_pos (fun _ ↦ c_eq) ?_ ?_ l
  · intro _ j
    exact ⟨fluxGlobalizationPDS_prod_diag_zero N dx hdx K_half c_eq j,
      fluxGlobalizationPDS_dest_diag_zero N dx hdx K_half c_eq j⟩
  · intro _ j
    rw [ProductionDestructionSystem.rhs_apply, ← pdsRhs_apply]
    exact fluxGlobalizationPDS_rhs_zero_of_wb hN dx hdx K_half hwb j

/-- Well-balancedness of the full mPDeC scheme (`e:mPDeC`): if `0 < dx`, `0 ≤ dt`,
`∀ j, 0 < c_eq j`, and `∀ j, K_half c_eq j = K_eq`, then every stage `c m l` (`m ≤ M`) in any
`IsMPDeCStageHistory` equals `c_eq`, so the final update satisfies `c M (Fin.last r) = c_eq`. -/
theorem mpdec_well_balanced_of_semi_discrete_wb {N r M : ℕ} (hN : 1 ≤ N)
    {dx dt : ℝ} (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (K_half : (Fin (N + 2) → ℝ) → Fin (N + 2) → ℝ)
    (θ : Fin (r + 1) → Fin (r + 1) → ℝ)
    {c_eq : Fin (N + 2) → ℝ} {K_eq : ℝ}
    (hc_pos : ∀ j : Fin (N + 2), 0 < c_eq j)
    (hwb : ∀ j : Fin (N + 2), K_half c_eq j = K_eq)
    {c : ℕ → Fin (r + 1) → Fin (N + 2) → ℝ}
    (hc : IsMPDeCStageHistory (fluxGlobalizationPDS N dx hdx K_half) θ dt c_eq M c) :
    (∀ m : ℕ, m ≤ M → ∀ l : Fin (r + 1), c m l = c_eq) ∧ c M (Fin.last r) = c_eq := by
  have hall : ∀ m : ℕ, m ≤ M → ∀ l : Fin (r + 1), c m l = c_eq := by
    intro m
    induction m with
    | zero =>
      intro _ l
      exact hc.1 l
    | succ m ih =>
      intro hm l
      have hprev : ∀ k : Fin (r + 1), c m k = c_eq := ih (Nat.le_of_succ_le hm)
      refine mpdecMassMatrix_eq_self_of_mulVec_eq_self_of_rhs_zero
        (fluxGlobalizationPDS_isConservative hN dx hdx K_half)
        (fluxGlobalizationPDS_prod_diag_zero N dx hdx K_half)
        θ hdt (hprev l) hc_pos (c m) ?_ l (hc.2 m (Nat.lt_of_succ_le hm) l)
      intro k j
      rw [hprev k, ProductionDestructionSystem.rhs_apply, ← pdsRhs_apply]
      exact fluxGlobalizationPDS_rhs_zero_of_wb hN dx hdx K_half hwb j
  exact ⟨hall, hall M le_rfl (Fin.last r)⟩

/-- Unconditional positivity and exact mass conservation of the flux-globalization mPDeC scheme:
for any `0 < dx`, `0 ≤ dt`, and strictly positive initial state `∀ j, 0 < c0 j`, every stage `c m l`
(`m ≤ M`) remains strictly positive (`∀ j, 0 < c m l j`) and preserves total mass
(`∑ j, c m l j = ∑ j, c0 j`). -/
theorem mpdec_unconditional_positivity_and_conservation {N r M : ℕ} (hN : 1 ≤ N)
    {dx dt : ℝ} (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (K_half : (Fin (N + 2) → ℝ) → Fin (N + 2) → ℝ)
    (θ : Fin (r + 1) → Fin (r + 1) → ℝ)
    {c0 : Fin (N + 2) → ℝ} (hc0 : ∀ j : Fin (N + 2), 0 < c0 j)
    {c : ℕ → Fin (r + 1) → Fin (N + 2) → ℝ}
    (hc : IsMPDeCStageHistory (fluxGlobalizationPDS N dx hdx K_half) θ dt c0 M c) :
    ∀ m : ℕ, m ≤ M → ∀ l : Fin (r + 1),
      (∀ j : Fin (N + 2), 0 < c m l j) ∧
        ∑ j : Fin (N + 2), c m l j = ∑ j : Fin (N + 2), c0 j := by
  have hpos : ∀ m : ℕ, m ≤ M → ∀ l : Fin (r + 1), ∀ j : Fin (N + 2), 0 < c m l j := by
    intro m
    induction m with
    | zero =>
      intro _ l j
      rw [hc.1 l]
      exact hc0 j
    | succ m ih =>
      intro hm l
      exact mpdecMassMatrix_mulVec_pos_of_pos
        (fluxGlobalizationPDS_isConservative hN dx hdx K_half)
        θ hdt (ih (Nat.le_of_succ_le hm) l) (c m) l hc0 (hc.2 m (Nat.lt_of_succ_le hm) l)
  intro m hm l
  refine ⟨hpos m hm l, ?_⟩
  cases m with
  | zero => rw [hc.1 l]
  | succ m' =>
    exact mpdecMassMatrix_sum_eq
      (fluxGlobalizationPDS_isConservative hN dx hdx K_half)
      (fluxGlobalizationPDS_prod_diag_zero N dx hdx K_half)
      θ dt (c m' l) (c m') l (hc.2 m' (Nat.lt_of_succ_le hm) l)

/-- Well-balancedness of the classical DeC evolution for momentum `q`: if the periodic spatial
semi-discretization `f q j = -(1 / dx) * (Kq_half q j - Kq_half q (j - 1))` has constant interface
fluxes at equilibrium (`∀ j, Kq_half q_eq j = Kq_eq`), then `decL2 f θ dt (fun _ ↦ q_eq) = 0` and
the constant equilibrium trajectory `fun _ _ ↦ q_eq` is a fixed point of `IsDecIteration`. -/
theorem dec_momentum_well_balanced_of_semi_discrete_wb {N r : ℕ} (dx : ℝ)
    (Kq_half : (Fin (N + 2) → ℝ) → Fin (N + 2) → ℝ)
    (η : Fin (r + 1) → ℝ) (θ : Fin (r + 1) → Fin (r + 1) → ℝ) (dt : ℝ)
    {q_eq : Fin (N + 2) → ℝ} {Kq_eq : ℝ}
    (hwb : ∀ j : Fin (N + 2), Kq_half q_eq j = Kq_eq) :
    let f : (Fin (N + 2) → ℝ) → Fin (N + 2) → ℝ :=
      fun q j ↦ -(1 / dx) * (Kq_half q j - Kq_half q (j - 1))
    decL2 f θ dt (fun _ ↦ q_eq) = 0 ∧
      IsDecIteration f η θ dt q_eq (fun _ _ ↦ q_eq) := by
  dsimp only
  set f : (Fin (N + 2) → ℝ) → Fin (N + 2) → ℝ :=
    fun q j ↦ -(1 / dx) * (Kq_half q j - Kq_half q (j - 1))
  have hf_eq : f q_eq = 0 := by
    ext j
    simp [f, hwb j, hwb (j - 1)]
  have hL2 : decL2 f θ dt (fun _ ↦ q_eq) = 0 := by
    ext l j
    simp [decL2_apply, hf_eq]
  refine ⟨hL2, ?_⟩
  rw [isDecIteration_iff]
  exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, DeferredCorrection.isIteration_const_of_eq_zero hL2⟩

end Papers.arxiv_2610_21857
