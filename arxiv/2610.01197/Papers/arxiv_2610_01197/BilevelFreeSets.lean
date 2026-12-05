module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kübra Tanınmış, Elisabeth Gaar, Jon
   Lee, Ivana Ljubić, Markus Sinnl, "On solving integer bilevel optimization problems with a
   non-convex quadratic follower objective function using disjunctive cuts", arXiv:2610.01197,
   https://arxiv.org/abs/2610.01197v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_01197.Basic

/-!
# Improving-Solution and Improving-Direction Bilevel-Free Sets

This module formalizes improving-solution bilevel-free sets and improving-direction bilevel-free
sets together with their polyhedral extensions from Sections 2.2 and 2.3 of Tanınmış, Gaar, Lee,
Ljubić, and Sinnl (`arXiv:2610.01197`).

## Main declarations

- `ILPQILP.improvingSolSet`, `ILPQILP.improvingSolSetEnlarged`, `ILPQILP.disjunctSolObj`,
  `ILPQILP.disjunctSolFollower`: improving-solution bilevel-free sets `S(ŷ)`, `S⁺(ŷ)`, and their
  quadratic and linear disjuncts `D̄₀(ŷ)`, `D̄ᵢ(ŷ)`.
- `ILPQILP.isBilevelFree_improvingSolSet`, `ILPQILP.feasibleSet_subset_improvingSol_disjuncts`,
  `ILPQILP.disjunctSolFollower_eq_empty_of_not_linking`,
  `ILPQILP.convex_disjunctSolObj_of_posSemidef`: bilevel-freeness, disjunctive coverage, emptiness
  of non-linking disjuncts, and convexity of `D̄₀(ŷ)` when `R` is positive semidefinite.
- `ILPQILP.tBar`, `ILPQILP.prop_wxBODY_old`: linear-follower improving-direction polyhedron
  `T̄(Δŷ)` and its bilevel-freeness when `R = 0` and `gᵀ Δŷ < 0`.
- `ILPQILP.tSet`, `ILPQILP.thm_wxBODY`, `ILPQILP.tSet_eq_tBar_of_R_eq_zero`,
  `ILPQILP.tSet_eq_empty_of_R_eq_zero_of_nonneg`: general quadratic-follower improving-direction
  set `T(Δŷ)`, its unconditional bilevel-freeness, and its reduction when `R = 0`.
- `ILPQILP.tPlus`, `ILPQILP.isConvexPolyhedron_tPlus`, `ILPQILP.isBilevelFree_interior_tPlus`,
  `ILPQILP.tSet_inter_int_subset_interior_tPlus`, `ILPQILP.interior_tPlus_inter_int_eq`,
  `ILPQILP.interior_tPlus_inter_int_eq_of_slrRel_nonempty`,
  `cor_Xdelta_zero_row_counterexample`: polyhedral extension `T⁺(Δŷ)`, bilevel-freeness of
  `int(T⁺(Δŷ))`, lattice-point equality `int(T⁺(Δŷ)) ∩ ℤ^n = T(Δŷ) ∩ ℤ^n`, and sharpness witness
  for contradictory zero rows `(Aᵢ, Bᵢ, fᵢ) = (0, 0, 1)`.
- `ILPQILP.thm_existence`: existence of an improving direction `Δŷ ∈ ℤ^{n₂}` placing any
  bilevel-infeasible solution in `int(T⁺(Δŷ))`.

## Source correspondence

- `\label{sec:GaarRecap}` (`arxiv.tex` lines 291–318): `ILPQILP.improvingSolSet`,
  `ILPQILP.improvingSolSetEnlarged`, `ILPQILP.isBilevelFree_improvingSolSet`,
  `ILPQILP.disjunctSolObj`, `ILPQILP.disjunctSolFollower`,
  `ILPQILP.feasibleSet_subset_improvingSol_disjuncts`,
  `ILPQILP.disjunctSolFollower_eq_empty_of_not_linking`,
  `ILPQILP.convex_disjunctSolObj_of_posSemidef`.
- `\label{prop:wxBODY_old}` (`arxiv.tex` lines 323–332, Proposition 2): `ILPQILP.tBar`,
  `ILPQILP.prop_wxBODY_old`.
- `\label{le:wxBODY}` (`arxiv.tex` lines 337–351, Theorem 3): `ILPQILP.tSet`,
  `ILPQILP.thm_wxBODY`, `ILPQILP.tSet_eq_tBar_of_R_eq_zero`,
  `ILPQILP.tSet_eq_empty_of_R_eq_zero_of_nonneg`.
- `\label{cor:Xdelta}` (`arxiv.tex` lines 357–387, Corollary 4): `ILPQILP.tPlus`,
  `ILPQILP.isConvexPolyhedron_tPlus`, `ILPQILP.isBilevelFree_interior_tPlus`,
  `ILPQILP.tSet_inter_int_subset_interior_tPlus`, `ILPQILP.interior_tPlus_inter_int_eq`,
  `ILPQILP.interior_tPlus_inter_int_eq_of_slrRel_nonempty`,
  `cor_Xdelta_zero_row_counterexample`.
- `\label{thm:existence}` (`arxiv.tex` lines 393–405, Theorem 5): `ILPQILP.thm_existence`.

## Formalization Notes

In `\label{cor:Xdelta}` (Corollary 4), polyhedrality of `T⁺(Δŷ)` and bilevel-freeness of
`int(T⁺(Δŷ))` hold unconditionally, and `T(Δŷ) ∩ ℤ^n ⊆ int(T⁺(Δŷ)) ∩ ℤ^n` holds for every
`Δŷ` with `R Δŷ ≠ 0` or `gᵀ Δŷ < 0`. For the reverse inclusion in
`int(T⁺(Δŷ)) ∩ ℤ^n = T(Δŷ) ∩ ℤ^n`, if a lower-level constraint row has `(Aᵢ, Bᵢ, fᵢ) = (0, 0, 1)`
(making `ccrSLR` empty), row `i` in `T⁺(Δŷ)` is `0 ≥ 0` (whose interior is all of `ℝ^n`), whereas
row `i` in `T(Δŷ)` is `0 ≥ 1` (empty); see `cor_Xdelta_zero_row_counterexample` and
`README.md#formalization-notes`.
Whenever `ccrSLR` is nonempty (`P.slrRel.Nonempty`) or `∀ i, Aᵢ ≠ 0 ∨ Bᵢ ≠ 0 ∨ fᵢ ≠ 1`, the full
equality holds (`ILPQILP.interior_tPlus_inter_int_eq_of_slrRel_nonempty`,
`ILPQILP.interior_tPlus_inter_int_eq`).
-/

public section

namespace Papers.arxiv_2610_01197

open scoped Matrix
open Set

private noncomputable def affOfLinearConst {n₁ n₂ : ℕ}
    (w₁ : Fin n₁ → ℝ) (w₂ : Fin n₂ → ℝ) (c₀ : ℝ) :
    ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) →ᴬ[ℝ] ℝ :=
  let L : ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) →L[ℝ] ℝ :=
    (∑ j, w₁ j • (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ _ _)) +
      (∑ j, w₂ j • (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _))
  L.toContinuousAffineMap + ContinuousAffineMap.const ℝ _ c₀

private lemma affOfLinearConst_apply {n₁ n₂ : ℕ}
    (w₁ : Fin n₁ → ℝ) (w₂ : Fin n₂ → ℝ) (c₀ : ℝ)
    (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    affOfLinearConst w₁ w₂ c₀ z = w₁ ⬝ᵥ z.1 + w₂ ⬝ᵥ z.2 + c₀ := by
  simp only [affOfLinearConst, ContinuousAffineMap.coe_add, Pi.add_apply,
    ContinuousAffineMap.coe_const, Function.const_apply,
    ContinuousLinearMap.coe_toContinuousAffineMap, add_apply, FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct]

private lemma affOfLinearConst_contLinear {n₁ n₂ : ℕ}
    (w₁ : Fin n₁ → ℝ) (w₂ : Fin n₂ → ℝ) (c₀ : ℝ)
    (v : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    (affOfLinearConst w₁ w₂ c₀).contLinear v = w₁ ⬝ᵥ v.1 + w₂ ⬝ᵥ v.2 := by
  have heval : (affOfLinearConst w₁ w₂ c₀).contLinear v =
      affOfLinearConst w₁ w₂ c₀ v - affOfLinearConst w₁ w₂ c₀ 0 := by
    have hv := (affOfLinearConst w₁ w₂ c₀).map_vadd 0 v
    rw [vadd_eq_add, vadd_eq_add, add_zero] at hv
    linarith
  rw [heval, affOfLinearConst_apply, affOfLinearConst_apply]
  simp

/-! ### Improving-solution bilevel-free sets and quadratic disjuncts -/

section ImprovingSolution

variable {n₁ n₂ m₁ m₂ : ℕ} (P : ILPQILP n₁ n₂ m₁ m₂)

/-- Improving-solution set `S(ŷ) = {(x, y) ∈ ℝ^n | A x + B ŷ ≥ f ∧ q(ŷ) < q(y)}`. -/
def ILPQILP.improvingSolSet (ŷ : Fin n₂ → ℤ) : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
  {z | (∀ i, (P.f i : ℝ) ≤
        (P.A.map Int.cast *ᵥ z.1) i +
          (P.B.map Int.cast *ᵥ Pi.intCastAddMonoidHom (Fin n₂) ŷ) i) ∧
      P.q (Pi.intCastAddMonoidHom (Fin n₂) ŷ) < P.q z.2}

@[simp]
lemma ILPQILP.mem_improvingSolSet_iff {ŷ : Fin n₂ → ℤ} {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    z ∈ P.improvingSolSet ŷ ↔
      (∀ i, (P.f i : ℝ) ≤
        (P.A.map Int.cast *ᵥ z.1) i +
          (P.B.map Int.cast *ᵥ Pi.intCastAddMonoidHom (Fin n₂) ŷ) i) ∧
      P.q (Pi.intCastAddMonoidHom (Fin n₂) ŷ) < P.q z.2 := by
  rfl

/-- Enlarged closed improving-solution set
`S⁺(ŷ) = {(x, y) ∈ ℝ^n | A x + B ŷ ≥ f - 1 ∧ q(ŷ) ≤ q(y)}`. -/
def ILPQILP.improvingSolSetEnlarged (ŷ : Fin n₂ → ℤ) : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
  {z | (∀ i, (P.f i : ℝ) - 1 ≤
        (P.A.map Int.cast *ᵥ z.1) i +
          (P.B.map Int.cast *ᵥ Pi.intCastAddMonoidHom (Fin n₂) ŷ) i) ∧
      P.q (Pi.intCastAddMonoidHom (Fin n₂) ŷ) ≤ P.q z.2}

@[simp]
lemma ILPQILP.mem_improvingSolSetEnlarged_iff {ŷ : Fin n₂ → ℤ}
    {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    z ∈ P.improvingSolSetEnlarged ŷ ↔
      (∀ i, (P.f i : ℝ) - 1 ≤
        (P.A.map Int.cast *ᵥ z.1) i +
          (P.B.map Int.cast *ᵥ Pi.intCastAddMonoidHom (Fin n₂) ŷ) i) ∧
      P.q (Pi.intCastAddMonoidHom (Fin n₂) ŷ) ≤ P.q z.2 := by
  rfl

/-- Whenever `ŷ` satisfies the follower box bounds `ℓ ≤ ŷ ≤ u`, `S(ŷ)` is bilevel-free. -/
theorem ILPQILP.isBilevelFree_improvingSolSet {ŷ : Fin n₂ → ℤ}
    (hbounds : ∀ j, P.ℓ j ≤ ŷ j ∧ ŷ j ≤ P.u j) :
    P.IsBilevelFree (P.improvingSolSet ŷ) := by
  rw [P.isBilevelFree_iff]
  rintro z ⟨hA, hq⟩ hzFeas
  obtain ⟨x, y, rfl, _, hyOpt⟩ := P.mem_feasibleSet_iff.mp hzFeas
  have hŷFeas : ŷ ∈ P.followerFeasible x := by
    rw [P.mem_followerFeasible_iff]
    refine ⟨fun i ↦ ?_, hbounds⟩
    have hi := hA i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.intCastAddMonoidHom_apply] at hi ⊢
    exact_mod_cast hi
  have hle := (P.mem_followerOpt_iff.mp hyOpt).2 ŷ hŷFeas
  simp only [P.q_intCast] at hq
  have hq' : P.qInt ŷ < P.qInt y := by exact_mod_cast hq
  omega

/-- Quadratic objective disjunct `D̄₀(ŷ) = {(x, y) | q(y) ≤ q(ŷ)}`. -/
def ILPQILP.disjunctSolObj (ŷ : Fin n₂ → ℤ) : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
  {z | P.q z.2 ≤ P.q (Pi.intCastAddMonoidHom (Fin n₂) ŷ)}

@[simp]
lemma ILPQILP.mem_disjunctSolObj_iff {ŷ : Fin n₂ → ℤ} {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    z ∈ P.disjunctSolObj ŷ ↔ P.q z.2 ≤ P.q (Pi.intCastAddMonoidHom (Fin n₂) ŷ) := by
  rfl

/-- Lower-level linear disjunct `D̄ᵢ(ŷ) = {(x, y) | Aᵢ x ≤ fᵢ - Bᵢ ŷ - 1}`. -/
def ILPQILP.disjunctSolFollower (ŷ : Fin n₂ → ℤ) (i : Fin m₂) :
    Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
  {z | (P.A.map Int.cast *ᵥ z.1) i ≤
    (P.f i : ℝ) - (P.B.map Int.cast *ᵥ Pi.intCastAddMonoidHom (Fin n₂) ŷ) i - 1}

@[simp]
lemma ILPQILP.mem_disjunctSolFollower_iff {ŷ : Fin n₂ → ℤ} {i : Fin m₂}
    {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    z ∈ P.disjunctSolFollower ŷ i ↔
      (P.A.map Int.cast *ᵥ z.1) i ≤
        (P.f i : ℝ) - (P.B.map Int.cast *ᵥ Pi.intCastAddMonoidHom (Fin n₂) ŷ) i - 1 := by
  rfl

/-- Whenever `ŷ` satisfies `ℓ ≤ ŷ ≤ u`, every bilevel-feasible point lies in
`D̄₀(ŷ) ∪ ⋃ᵢ D̄ᵢ(ŷ)`. -/
theorem ILPQILP.feasibleSet_subset_improvingSol_disjuncts {ŷ : Fin n₂ → ℤ}
    (hbounds : ∀ j, P.ℓ j ≤ ŷ j ∧ ŷ j ≤ P.u j) :
    P.feasibleSet ⊆ P.disjunctSolObj ŷ ∪ ⋃ i : Fin m₂, P.disjunctSolFollower ŷ i := by
  intro z hzFeas
  by_contra hnot
  rcases not_or.mp hnot with ⟨hnot0, hnotI⟩
  rw [mem_iUnion, not_exists] at hnotI
  obtain ⟨x, y, rfl, _, _⟩ := P.mem_feasibleSet_iff.mp hzFeas
  have hmemS : (Pi.intCastAddMonoidHom (Fin n₁) x, Pi.intCastAddMonoidHom (Fin n₂) y) ∈
      P.improvingSolSet ŷ := by
    rw [mem_improvingSolSet_iff]
    refine ⟨fun i ↦ ?_, not_le.mp (mt P.mem_disjunctSolObj_iff.mpr hnot0)⟩
    have hi := not_le.mp (mt P.mem_disjunctSolFollower_iff.mpr (hnotI i))
    have hint : ∃ m : ℤ, (m : ℝ) =
        (P.A.map Int.cast *ᵥ Pi.intCastAddMonoidHom (Fin n₁) x) i +
          (P.B.map Int.cast *ᵥ Pi.intCastAddMonoidHom (Fin n₂) ŷ) i := by
      refine ⟨(P.A *ᵥ x) i + (P.B *ᵥ ŷ) i, ?_⟩
      simp [Matrix.mulVec, dotProduct, Pi.intCastAddMonoidHom_apply]
    obtain ⟨m, hm⟩ := hint
    have hlt : (P.f i : ℝ) - 1 < (m : ℝ) := by linarith
    have hm' : P.f i - 1 < m := by exact_mod_cast hlt
    have hle : (P.f i : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show P.f i ≤ m by omega)
    linarith
  exact P.isBilevelFree_iff.mp (P.isBilevelFree_improvingSolSet hbounds) _ hmemS hzFeas

/-- For any non-linking lower-level constraint (`¬ P.IsLinkingConstraint i`, i.e., `Aᵢ = 0`) and
any feasible follower solution `ŷ ∈ Y(x₀)`, the disjunct `D̄ᵢ(ŷ)` is empty. -/
theorem ILPQILP.disjunctSolFollower_eq_empty_of_not_linking {x₀ : Fin n₁ → ℤ} {ŷ : Fin n₂ → ℤ}
    (hŷ : ŷ ∈ P.followerFeasible x₀) {i : Fin m₂} (hnotLink : ¬ P.IsLinkingConstraint i) :
    P.disjunctSolFollower ŷ i = ∅ := by
  have hA0 : P.A i = 0 := not_not.mp (mt P.isLinkingConstraint_iff.mpr hnotLink)
  ext z
  simp only [mem_disjunctSolFollower_iff, mem_empty_iff_false, iff_false, not_le]
  have hAx0 : (P.A.map Int.cast *ᵥ z.1) i = 0 := by
    simp [Matrix.mulVec, dotProduct, hA0]
  have hA0x : (P.A *ᵥ x₀) i = 0 := by
    simp [Matrix.mulVec, dotProduct, hA0]
  have hBi : P.f i ≤ (P.B *ᵥ ŷ) i := by
    have hi := (P.mem_followerFeasible_iff.mp hŷ).1 i
    omega
  have hBi_real : (P.f i : ℝ) ≤ (P.B.map Int.cast *ᵥ Pi.intCastAddMonoidHom (Fin n₂) ŷ) i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.intCastAddMonoidHom_apply]
    exact_mod_cast hBi
  linarith

/-- When `R` is positive semidefinite, the quadratic objective disjunct `D̄₀(ŷ)` is convex. -/
theorem ILPQILP.convex_disjunctSolObj_of_posSemidef (ŷ : Fin n₂ → ℤ)
    (hPSD : ∀ v : Fin n₂ → ℝ, 0 ≤ v ⬝ᵥ ((P.R.map Int.cast) *ᵥ v)) :
    Convex ℝ (P.disjunctSolObj ŷ) := by
  let Rr : Matrix (Fin n₂) (Fin n₂) ℝ := P.R.map Int.cast
  have hRsymm : Rrᵀ = Rr := by
    ext i j
    have hij := congr_fun (congr_fun P.R_symm i) j
    simpa [Rr] using congrArg (Int.cast : ℤ → ℝ) hij
  have hconv_q : ∀ (y₁ y₂ : Fin n₂ → ℝ) (a b : ℝ),
      0 ≤ a → 0 ≤ b → a + b = 1 → P.q (a • y₁ + b • y₂) ≤ a * P.q y₁ + b * P.q y₂ := by
    intro y₁ y₂ a b ha hb hab
    have hdiff_nn : 0 ≤ (a * b) * ((y₁ - y₂) ⬝ᵥ (Rr *ᵥ (y₁ - y₂))) :=
      mul_nonneg (mul_nonneg ha hb) (hPSD (y₁ - y₂))
    have hcross : y₁ ⬝ᵥ (Rr *ᵥ y₂) = y₂ ⬝ᵥ (Rr *ᵥ y₁) := by
      calc
        y₁ ⬝ᵥ (Rr *ᵥ y₂) = (y₁ ᵥ* Rr) ⬝ᵥ y₂ := Matrix.dotProduct_mulVec y₁ Rr y₂
        _ = (Rrᵀ *ᵥ y₁) ⬝ᵥ y₂ := by rw [Matrix.mulVec_transpose]
        _ = (Rr *ᵥ y₁) ⬝ᵥ y₂ := by rw [hRsymm]
        _ = y₂ ⬝ᵥ (Rr *ᵥ y₁) := dotProduct_comm _ _
    have hident :
        a * P.q y₁ + b * P.q y₂ - P.q (a • y₁ + b • y₂) =
          (a * b) * ((y₁ - y₂) ⬝ᵥ (Rr *ᵥ (y₁ - y₂))) := by
      let gR := Pi.intCastAddMonoidHom (Fin n₂) P.g
      rw [P.q_def y₁, P.q_def y₂, P.q_def (a • y₁ + b • y₂)]
      change a * (y₁ ⬝ᵥ (Rr *ᵥ y₁) + gR ⬝ᵥ y₁) + b * (y₂ ⬝ᵥ (Rr *ᵥ y₂) + gR ⬝ᵥ y₂) -
          ((a • y₁ + b • y₂) ⬝ᵥ (Rr *ᵥ (a • y₁ + b • y₂)) + gR ⬝ᵥ (a • y₁ + b • y₂)) =
        (a * b) * ((y₁ - y₂) ⬝ᵥ (Rr *ᵥ (y₁ - y₂)))
      simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
        add_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul,
        sub_dotProduct, dotProduct_sub, smul_eq_mul, hcross]
      have ha' : a - a ^ 2 = a * b := by
        calc a - a ^ 2 = a * (1 - a) := by ring
          _ = a * b := by rw [show 1 - a = b by linarith]
      have hb' : b - b ^ 2 = a * b := by
        calc b - b ^ 2 = b * (1 - b) := by ring
          _ = a * b := by rw [show 1 - b = a by linarith, mul_comm]
      have hLHS :
          a * (y₁ ⬝ᵥ (Rr *ᵥ y₁) + gR ⬝ᵥ y₁) + b * (y₂ ⬝ᵥ (Rr *ᵥ y₂) + gR ⬝ᵥ y₂) -
            (a * (a * (y₁ ⬝ᵥ (Rr *ᵥ y₁)) + b * (y₂ ⬝ᵥ (Rr *ᵥ y₁))) +
              b * (a * (y₂ ⬝ᵥ (Rr *ᵥ y₁)) + b * (y₂ ⬝ᵥ (Rr *ᵥ y₂))) +
              (a * (gR ⬝ᵥ y₁) + b * (gR ⬝ᵥ y₂))) =
          (a - a ^ 2) * (y₁ ⬝ᵥ (Rr *ᵥ y₁)) + (b - b ^ 2) * (y₂ ⬝ᵥ (Rr *ᵥ y₂)) -
            2 * (a * b) * (y₂ ⬝ᵥ (Rr *ᵥ y₁)) := by
        ring
      have hRHS :
          (a * b) * ((y₁ ⬝ᵥ (Rr *ᵥ y₁) - y₂ ⬝ᵥ (Rr *ᵥ y₁)) -
            (y₂ ⬝ᵥ (Rr *ᵥ y₁) - y₂ ⬝ᵥ (Rr *ᵥ y₂))) =
          (a * b) * (y₁ ⬝ᵥ (Rr *ᵥ y₁)) + (a * b) * (y₂ ⬝ᵥ (Rr *ᵥ y₂)) -
            2 * (a * b) * (y₂ ⬝ᵥ (Rr *ᵥ y₁)) := by
        ring
      rw [hLHS, hRHS, ha', hb']
    linarith
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  rw [P.mem_disjunctSolObj_iff] at hz₁ hz₂ ⊢
  simp only [Prod.snd_add, Prod.smul_snd]
  have h1 := hconv_q z₁.2 z₂.2 a b ha hb hab
  have h2 : a * P.q z₁.2 + b * P.q z₂.2 ≤
      a * P.q (Pi.intCastAddMonoidHom (Fin n₂) ŷ) +
        b * P.q (Pi.intCastAddMonoidHom (Fin n₂) ŷ) :=
    add_le_add (mul_le_mul_of_nonneg_left hz₁ ha) (mul_le_mul_of_nonneg_left hz₂ hb)
  linarith [show a * P.q (Pi.intCastAddMonoidHom (Fin n₂) ŷ) +
      b * P.q (Pi.intCastAddMonoidHom (Fin n₂) ŷ) =
      P.q (Pi.intCastAddMonoidHom (Fin n₂) ŷ) by
    rw [← add_mul, hab, one_mul]]

end ImprovingSolution

/-! ### Improving-direction bilevel-free sets and polyhedral extensions -/

section ImprovingDirection

variable {n₁ n₂ m₁ m₂ : ℕ} (P : ILPQILP n₁ n₂ m₁ m₂)

/-- Linear-follower improving-direction polyhedron
`T̄(Δŷ) = {(x, y) ∈ ℝ^n | A x + B(y + Δŷ) ≥ f ∧ ℓ ≤ y + Δŷ ≤ u}`. -/
def ILPQILP.tBar (Δŷ : Fin n₂ → ℤ) : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
  {z | (∀ i, (P.f i : ℝ) ≤
        (P.A.map Int.cast *ᵥ z.1) i +
          (P.B.map Int.cast *ᵥ (z.2 + Pi.intCastAddMonoidHom (Fin n₂) Δŷ)) i) ∧
      (∀ j, (P.ℓ j : ℝ) ≤ z.2 j + (Δŷ j : ℝ) ∧ z.2 j + (Δŷ j : ℝ) ≤ (P.u j : ℝ))}

@[simp]
lemma ILPQILP.mem_tBar_iff {Δŷ : Fin n₂ → ℤ} {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    z ∈ P.tBar Δŷ ↔
      (∀ i, (P.f i : ℝ) ≤
        (P.A.map Int.cast *ᵥ z.1) i +
          (P.B.map Int.cast *ᵥ (z.2 + Pi.intCastAddMonoidHom (Fin n₂) Δŷ)) i) ∧
      (∀ j, (P.ℓ j : ℝ) ≤ z.2 j + (Δŷ j : ℝ) ∧ z.2 j + (Δŷ j : ℝ) ≤ (P.u j : ℝ)) := by
  rfl

/-- When `R = 0` and `gᵀ Δŷ < 0`, the set `T̄(Δŷ)` is a bilevel-free convex polyhedron. -/
theorem ILPQILP.prop_wxBODY_old {Δŷ : Fin n₂ → ℤ} (hR : P.R = 0) (hg : P.g ⬝ᵥ Δŷ < 0) :
    TauCeti.IsConvexPolyhedron (P.tBar Δŷ) ∧ P.IsBilevelFree (P.tBar Δŷ) := by
  let cF (i : Fin m₂) :=
    affOfLinearConst (fun j ↦ -(P.A i j : ℝ)) (fun j ↦ -(P.B i j : ℝ))
      ((P.f i : ℝ) - (P.B.map Int.cast *ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ) i)
  let cLo (j : Fin n₂) :=
    affOfLinearConst (0 : Fin n₁ → ℝ) (Pi.single j (-1 : ℝ)) ((P.ℓ j : ℝ) - (Δŷ j : ℝ))
  let cHi (j : Fin n₂) :=
    affOfLinearConst (0 : Fin n₁ → ℝ) (Pi.single j (1 : ℝ)) (-((P.u j : ℝ) - (Δŷ j : ℝ)))
  let gAll : Fin m₂ ⊕ Fin n₂ ⊕ Fin n₂ →
      (((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) →ᴬ[ℝ] ℝ) := Sum.elim cF (Sum.elim cLo cHi)
  have hpoly : TauCeti.IsConvexPolyhedron (P.tBar Δŷ) := by
    have heq : P.tBar Δŷ = {z | ∀ k, gAll k z ≤ 0} := by
      ext z
      rw [mem_tBar_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩ k
        rcases k with i | j | j
        · simp only [gAll, Sum.elim_inl, cF, affOfLinearConst_apply, Matrix.mulVec, dotProduct,
            Matrix.map_apply, Pi.intCastAddMonoidHom_apply, neg_mul, Finset.sum_neg_distrib]
          have h1i := h1 i
          simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
            Pi.intCastAddMonoidHom_apply, mul_add, Finset.sum_add_distrib] at h1i
          linarith
        · simp only [gAll, Sum.elim_inr, Sum.elim_inl, cLo, affOfLinearConst_apply,
            zero_dotProduct, zero_add, single_dotProduct, neg_mul, one_mul]
          linarith [(h2 j).1]
        · simp only [gAll, Sum.elim_inr, Sum.elim_inr, cHi, affOfLinearConst_apply,
            zero_dotProduct, zero_add, single_dotProduct, one_mul]
          linarith [(h2 j).2]
      · intro hk
        refine ⟨fun i ↦ ?_, fun j ↦ ⟨?_, ?_⟩⟩
        · have hi := hk (Sum.inl i)
          simp only [gAll, Sum.elim_inl, cF, affOfLinearConst_apply, Matrix.mulVec, dotProduct,
            Matrix.map_apply, Pi.intCastAddMonoidHom_apply, neg_mul, Finset.sum_neg_distrib] at hi
          simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
            Pi.intCastAddMonoidHom_apply, mul_add, Finset.sum_add_distrib]
          linarith
        · have hj := hk (Sum.inr (Sum.inl j))
          simp only [gAll, Sum.elim_inr, Sum.elim_inl, cLo, affOfLinearConst_apply,
            zero_dotProduct, zero_add, single_dotProduct, neg_mul, one_mul] at hj
          linarith
        · have hj := hk (Sum.inr (Sum.inr j))
          simp only [gAll, Sum.elim_inr, Sum.elim_inr, cHi, affOfLinearConst_apply,
            zero_dotProduct, zero_add, single_dotProduct, one_mul] at hj
          linarith
    rw [heq]
    exact TauCeti.isConvexPolyhedron_setOf_forall gAll
  refine ⟨hpoly, ?_⟩
  rw [P.isBilevelFree_iff]
  rintro z ⟨hF, hB⟩ hzFeas
  obtain ⟨x, y, rfl, _, hyOpt⟩ := P.mem_feasibleSet_iff.mp hzFeas
  have hyPlus : y + Δŷ ∈ P.followerFeasible x := by
    rw [P.mem_followerFeasible_iff]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi := hF i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.intCastAddMonoidHom_apply,
        Pi.add_apply] at hi ⊢
      exact_mod_cast hi
    · have hj := hB j
      simp only [Pi.intCastAddMonoidHom_apply, Pi.add_apply] at hj ⊢
      exact ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
  have hle := (P.mem_followerOpt_iff.mp hyOpt).2 (y + Δŷ) hyPlus
  have hqdiff : P.qInt (y + Δŷ) - P.qInt y = P.g ⬝ᵥ Δŷ := by
    rw [P.qInt_add_sub_qInt, hR]
    simp
  omega

/-- Improving-direction bilevel-free set
`T(Δŷ) = {(x, y) ∈ ℝ^n | A x + B(y + Δŷ) ≥ f ∧ ℓ ≤ y + Δŷ ≤ u ∧ q(y + Δŷ) < q(y)}`. -/
def ILPQILP.tSet (Δŷ : Fin n₂ → ℤ) : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
  {z | (∀ i, (P.f i : ℝ) ≤
        (P.A.map Int.cast *ᵥ z.1) i +
          (P.B.map Int.cast *ᵥ (z.2 + Pi.intCastAddMonoidHom (Fin n₂) Δŷ)) i) ∧
      (∀ j, (P.ℓ j : ℝ) ≤ z.2 j + (Δŷ j : ℝ) ∧ z.2 j + (Δŷ j : ℝ) ≤ (P.u j : ℝ)) ∧
      P.q (z.2 + Pi.intCastAddMonoidHom (Fin n₂) Δŷ) < P.q z.2}

@[simp]
lemma ILPQILP.mem_tSet_iff {Δŷ : Fin n₂ → ℤ} {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    z ∈ P.tSet Δŷ ↔
      (∀ i, (P.f i : ℝ) ≤
        (P.A.map Int.cast *ᵥ z.1) i +
          (P.B.map Int.cast *ᵥ (z.2 + Pi.intCastAddMonoidHom (Fin n₂) Δŷ)) i) ∧
      (∀ j, (P.ℓ j : ℝ) ≤ z.2 j + (Δŷ j : ℝ) ∧ z.2 j + (Δŷ j : ℝ) ≤ (P.u j : ℝ)) ∧
      P.q (z.2 + Pi.intCastAddMonoidHom (Fin n₂) Δŷ) < P.q z.2 := by
  rfl

/-- For every integer direction `Δŷ ∈ ℤ^{n₂}`, the set `T(Δŷ)` is bilevel-free. -/
theorem ILPQILP.thm_wxBODY (Δŷ : Fin n₂ → ℤ) : P.IsBilevelFree (P.tSet Δŷ) := by
  rw [P.isBilevelFree_iff]
  rintro z ⟨hF, hB, hq⟩ hzFeas
  obtain ⟨x, y, rfl, _, hyOpt⟩ := P.mem_feasibleSet_iff.mp hzFeas
  have hyPlus : y + Δŷ ∈ P.followerFeasible x := by
    rw [P.mem_followerFeasible_iff]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have hi := hF i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.intCastAddMonoidHom_apply,
        Pi.add_apply] at hi ⊢
      exact_mod_cast hi
    · have hj := hB j
      simp only [Pi.intCastAddMonoidHom_apply, Pi.add_apply] at hj ⊢
      exact ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
  have hle := (P.mem_followerOpt_iff.mp hyOpt).2 (y + Δŷ) hyPlus
  have hcast :
      Pi.intCastAddMonoidHom (Fin n₂) y + Pi.intCastAddMonoidHom (Fin n₂) Δŷ =
        Pi.intCastAddMonoidHom (Fin n₂) (y + Δŷ) :=
    (map_add (Pi.intCastAddMonoidHom (Fin n₂)) y Δŷ).symm
  rw [hcast, P.q_intCast, P.q_intCast] at hq
  have hq' : P.qInt (y + Δŷ) < P.qInt y := by exact_mod_cast hq
  omega

/-- When `R = 0` and `gᵀ Δŷ < 0`, `T(Δŷ)` coincides with `T̄(Δŷ)`. -/
theorem ILPQILP.tSet_eq_tBar_of_R_eq_zero {Δŷ : Fin n₂ → ℤ}
    (hR : P.R = 0) (hg : P.g ⬝ᵥ Δŷ < 0) :
    P.tSet Δŷ = P.tBar Δŷ := by
  ext z
  rw [mem_tSet_iff, mem_tBar_iff]
  have hq : P.q (z.2 + Pi.intCastAddMonoidHom (Fin n₂) Δŷ) < P.q z.2 := by
    have hdiff := P.q_add_sub_q z.2 (Pi.intCastAddMonoidHom (Fin n₂) Δŷ)
    have hR0 : P.R.map (Int.cast : ℤ → ℝ) = 0 := by ext i j; simp [hR]
    rw [hR0] at hdiff
    simp only [Matrix.zero_mulVec, dotProduct_zero, mul_zero, add_zero, zero_add] at hdiff
    have hg_real : (Pi.intCastAddMonoidHom (Fin n₂) P.g) ⬝ᵥ
        Pi.intCastAddMonoidHom (Fin n₂) Δŷ < 0 := by
      have hg' : ((P.g ⬝ᵥ Δŷ : ℤ) : ℝ) < 0 := by exact_mod_cast hg
      simpa [dotProduct, Pi.intCastAddMonoidHom_apply] using hg'
    linarith
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, hq⟩⟩

/-- When `R = 0` and `0 ≤ gᵀ Δŷ`, `T(Δŷ)` is empty. -/
theorem ILPQILP.tSet_eq_empty_of_R_eq_zero_of_nonneg {Δŷ : Fin n₂ → ℤ}
    (hR : P.R = 0) (hg : 0 ≤ P.g ⬝ᵥ Δŷ) :
    P.tSet Δŷ = ∅ := by
  ext z
  simp only [mem_tSet_iff, mem_empty_iff_false, iff_false, not_and]
  intro _ _ hq
  have hdiff := P.q_add_sub_q z.2 (Pi.intCastAddMonoidHom (Fin n₂) Δŷ)
  have hR0 : P.R.map (Int.cast : ℤ → ℝ) = 0 := by ext i j; simp [hR]
  rw [hR0] at hdiff
  simp only [Matrix.zero_mulVec, dotProduct_zero, mul_zero, add_zero, zero_add] at hdiff
  have hg_real : 0 ≤ (Pi.intCastAddMonoidHom (Fin n₂) P.g) ⬝ᵥ
      Pi.intCastAddMonoidHom (Fin n₂) Δŷ := by
    have hg' : (0 : ℝ) ≤ ((P.g ⬝ᵥ Δŷ : ℤ) : ℝ) := by exact_mod_cast hg
    simpa [dotProduct, Pi.intCastAddMonoidHom_apply] using hg'
  linarith

/-- Enlarged closed polyhedral improving-direction set
`T⁺(Δŷ) = {(x, y) ∈ ℝ^n | A x + B(y + Δŷ) ≥ f - 1 ∧ ℓ - 1 ≤ y + Δŷ ≤ u + 1 ∧ q(y + Δŷ) ≤ q(y)}`. -/
def ILPQILP.tPlus (Δŷ : Fin n₂ → ℤ) : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
  {z | (∀ i, (P.f i : ℝ) - 1 ≤
        (P.A.map Int.cast *ᵥ z.1) i +
          (P.B.map Int.cast *ᵥ (z.2 + Pi.intCastAddMonoidHom (Fin n₂) Δŷ)) i) ∧
      (∀ j, (P.ℓ j : ℝ) - 1 ≤ z.2 j + (Δŷ j : ℝ) ∧
        z.2 j + (Δŷ j : ℝ) ≤ (P.u j : ℝ) + 1) ∧
      P.q (z.2 + Pi.intCastAddMonoidHom (Fin n₂) Δŷ) ≤ P.q z.2}

@[simp]
lemma ILPQILP.mem_tPlus_iff {Δŷ : Fin n₂ → ℤ} {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    z ∈ P.tPlus Δŷ ↔
      (∀ i, (P.f i : ℝ) - 1 ≤
        (P.A.map Int.cast *ᵥ z.1) i +
          (P.B.map Int.cast *ᵥ (z.2 + Pi.intCastAddMonoidHom (Fin n₂) Δŷ)) i) ∧
      (∀ j, (P.ℓ j : ℝ) - 1 ≤ z.2 j + (Δŷ j : ℝ) ∧
        z.2 j + (Δŷ j : ℝ) ≤ (P.u j : ℝ) + 1) ∧
      P.q (z.2 + Pi.intCastAddMonoidHom (Fin n₂) Δŷ) ≤ P.q z.2 := by
  rfl

private noncomputable def tPlusConstraint {n₁ n₂ m₁ m₂ : ℕ}
    (P : ILPQILP n₁ n₂ m₁ m₂) (Δŷ : Fin n₂ → ℤ) :
    Unit ⊕ Fin m₂ ⊕ Fin n₂ ⊕ Fin n₂ →
      (((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) →ᴬ[ℝ] ℝ)
  | Sum.inl () =>
      let w : Fin n₂ → ℝ :=
        (2 : ℝ) • ((P.R.map Int.cast) *ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ)
      let c₀ : ℝ :=
        (Pi.intCastAddMonoidHom (Fin n₂) Δŷ) ⬝ᵥ
          ((P.R.map Int.cast) *ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ) +
          (Pi.intCastAddMonoidHom (Fin n₂) P.g) ⬝ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ
      affOfLinearConst 0 w c₀
  | Sum.inr (Sum.inl i) =>
      affOfLinearConst (fun j ↦ -(P.A i j : ℝ)) (fun j ↦ -(P.B i j : ℝ))
        ((P.f i : ℝ) - 1 - (P.B.map Int.cast *ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ) i)
  | Sum.inr (Sum.inr (Sum.inl j)) =>
      affOfLinearConst 0 (Pi.single j (-1 : ℝ)) ((P.ℓ j : ℝ) - 1 - (Δŷ j : ℝ))
  | Sum.inr (Sum.inr (Sum.inr j)) =>
      affOfLinearConst 0 (Pi.single j (1 : ℝ)) (-((P.u j : ℝ) + 1 - (Δŷ j : ℝ)))

private lemma tPlusConstraint_inl_eval {n₁ n₂ m₁ m₂ : ℕ} (P : ILPQILP n₁ n₂ m₁ m₂)
    (Δŷ : Fin n₂ → ℤ) (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    tPlusConstraint P Δŷ (Sum.inl ()) z =
      P.q (z.2 + Pi.intCastAddMonoidHom (Fin n₂) Δŷ) - P.q z.2 := by
  have hq := P.q_add_sub_q z.2 (Pi.intCastAddMonoidHom (Fin n₂) Δŷ)
  have hsymm : (P.R.map (Int.cast : ℤ → ℝ))ᵀ = P.R.map (Int.cast : ℤ → ℝ) := by
    ext a b
    have hab := congr_fun (congr_fun P.R_symm a) b
    simpa using congrArg (Int.cast : ℤ → ℝ) hab
  have hcross : (Pi.intCastAddMonoidHom (Fin n₂) Δŷ) ⬝ᵥ
      ((P.R.map (Int.cast : ℤ → ℝ)) *ᵥ z.2) =
      ((P.R.map (Int.cast : ℤ → ℝ)) *ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ) ⬝ᵥ z.2 := by
    calc
      (Pi.intCastAddMonoidHom (Fin n₂) Δŷ) ⬝ᵥ ((P.R.map (Int.cast : ℤ → ℝ)) *ᵥ z.2) =
          ((Pi.intCastAddMonoidHom (Fin n₂) Δŷ) ᵥ* (P.R.map (Int.cast : ℤ → ℝ))) ⬝ᵥ z.2 :=
        Matrix.dotProduct_mulVec _ _ _
      _ = ((P.R.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ) ⬝ᵥ z.2 := by
        rw [Matrix.mulVec_transpose]
      _ = ((P.R.map (Int.cast : ℤ → ℝ)) *ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ) ⬝ᵥ z.2 := by
        rw [hsymm]
  simp only [tPlusConstraint, affOfLinearConst_apply, zero_dotProduct, zero_add,
    smul_dotProduct, smul_eq_mul]
  rw [hq, hcross]
  ring

private lemma tPlusConstraint_follower_eval {n₁ n₂ m₁ m₂ : ℕ} (P : ILPQILP n₁ n₂ m₁ m₂)
    (Δŷ : Fin n₂ → ℤ) (i : Fin m₂) (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    tPlusConstraint P Δŷ (Sum.inr (Sum.inl i)) z =
      (P.f i : ℝ) - 1 -
        ((P.A.map Int.cast *ᵥ z.1) i +
          (P.B.map Int.cast *ᵥ (z.2 + Pi.intCastAddMonoidHom (Fin n₂) Δŷ)) i) := by
  simp only [tPlusConstraint, affOfLinearConst_apply, Pi.add_apply,
    Matrix.mulVec, dotProduct, Matrix.map_apply]
  have h1 : (∑ j, -(P.A i j : ℝ) * z.1 j) = -(∑ j, (P.A i j : ℝ) * z.1 j) := by
    simp [Finset.sum_neg_distrib]
  have h2 : (∑ j, -(P.B i j : ℝ) * z.2 j) = -(∑ j, (P.B i j : ℝ) * z.2 j) := by
    simp [Finset.sum_neg_distrib]
  have h3 : (∑ j, (P.B i j : ℝ) * (z.2 j + Pi.intCastAddMonoidHom (Fin n₂) Δŷ j)) =
      (∑ j, (P.B i j : ℝ) * z.2 j) +
        (∑ j, (P.B i j : ℝ) * Pi.intCastAddMonoidHom (Fin n₂) Δŷ j) := by
    simp [mul_add, Finset.sum_add_distrib]
  rw [h1, h2, h3]
  ring

private lemma tPlusConstraint_lo_eval {n₁ n₂ m₁ m₂ : ℕ} (P : ILPQILP n₁ n₂ m₁ m₂)
    (Δŷ : Fin n₂ → ℤ) (j : Fin n₂) (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    tPlusConstraint P Δŷ (Sum.inr (Sum.inr (Sum.inl j))) z =
      (P.ℓ j : ℝ) - 1 - (z.2 j + (Δŷ j : ℝ)) := by
  simp only [tPlusConstraint, affOfLinearConst_apply, zero_dotProduct, zero_add]
  have hdot : Pi.single j (-1 : ℝ) ⬝ᵥ z.2 = -z.2 j := by
    rw [single_dotProduct, neg_mul, one_mul]
  rw [hdot]
  ring

private lemma tPlusConstraint_hi_eval {n₁ n₂ m₁ m₂ : ℕ} (P : ILPQILP n₁ n₂ m₁ m₂)
    (Δŷ : Fin n₂ → ℤ) (j : Fin n₂) (z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    tPlusConstraint P Δŷ (Sum.inr (Sum.inr (Sum.inr j))) z =
      (z.2 j + (Δŷ j : ℝ)) - ((P.u j : ℝ) + 1) := by
  simp only [tPlusConstraint, affOfLinearConst_apply, zero_dotProduct, zero_add]
  have hdot : Pi.single j (1 : ℝ) ⬝ᵥ z.2 = z.2 j := by
    rw [single_dotProduct, one_mul]
  rw [hdot]
  ring

private lemma tPlus_eq_iInter {n₁ n₂ m₁ m₂ : ℕ} (P : ILPQILP n₁ n₂ m₁ m₂)
    (Δŷ : Fin n₂ → ℤ) :
    P.tPlus Δŷ = ⋂ k, {z | tPlusConstraint P Δŷ k z ≤ 0} := by
  ext z
  rw [ILPQILP.mem_tPlus_iff, mem_iInter]
  constructor
  · rintro ⟨h1, h2, h3⟩ k
    rw [mem_ofPred_eq]
    rcases k with ⟨⟩ | i | j | j
    · rw [tPlusConstraint_inl_eval]; linarith
    · rw [tPlusConstraint_follower_eval]; linarith [h1 i]
    · rw [tPlusConstraint_lo_eval]; linarith [(h2 j).1]
    · rw [tPlusConstraint_hi_eval]; linarith [(h2 j).2]
  · intro hk
    refine ⟨fun i ↦ ?_, fun j ↦ ⟨?_, ?_⟩, ?_⟩
    · have hi := hk (Sum.inr (Sum.inl i))
      rw [mem_ofPred_eq, tPlusConstraint_follower_eval] at hi
      linarith
    · have hj := hk (Sum.inr (Sum.inr (Sum.inl j)))
      rw [mem_ofPred_eq, tPlusConstraint_lo_eval] at hj
      linarith
    · have hj := hk (Sum.inr (Sum.inr (Sum.inr j)))
      rw [mem_ofPred_eq, tPlusConstraint_hi_eval] at hj
      linarith
    · have h0 := hk (Sum.inl ())
      rw [mem_ofPred_eq, tPlusConstraint_inl_eval] at h0
      linarith

private lemma interior_affineMap_le_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E →ᴬ[ℝ] ℝ) :
    interior {z : E | a z ≤ 0} ⊆ {z : E | a z < 0} ∪ {z : E | a.contLinear = 0 ∧ a z ≤ 0} := by
  intro z hz
  by_cases hlin : a.contLinear = 0
  · right
    exact ⟨hlin, interior_subset hz⟩
  · left
    have hlt : a z ≤ 0 := interior_subset hz
    rcases lt_or_eq_of_le hlt with h | heq
    · exact h
    · exfalso
      obtain ⟨v, hv⟩ := DFunLike.ne_iff.mp hlin
      have hv_pos : 0 < a.contLinear v ∨ 0 < a.contLinear (-v) := by
        rcases lt_trichotomy (a.contLinear v) 0 with hneg | hzero | hpos
        · right; simpa using neg_pos.mpr hneg
        · exact False.elim (hv (by simpa using hzero))
        · left; exact hpos
      obtain ⟨w, hwpos⟩ : ∃ w : E, 0 < a.contLinear w := by
        rcases hv_pos with hpos | hpos
        · exact ⟨v, hpos⟩
        · exact ⟨-v, hpos⟩
      have hnhds : {y : E | a y ≤ 0} ∈ nhds z := mem_interior_iff_mem_nhds.mp hz
      obtain ⟨r, hrpos, hrsub⟩ := Metric.mem_nhds_iff.mp hnhds
      by_cases hw0 : w = 0
      · subst hw0; simp at hwpos
      · have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
        let t : ℝ := r / (2 * ‖w‖)
        have htpos : 0 < t := div_pos hrpos (mul_pos two_pos hnorm)
        have hdist : dist (z + t • w) z < r := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htpos.le]
          have : r / (2 * ‖w‖) * ‖w‖ = r / 2 := by field_simp
          rw [this]
          linarith
        have hmem : a (z + t • w) ≤ 0 := hrsub hdist
        have heval : a (z + t • w) = a z + t * a.contLinear w := by
          have hvadd := a.map_vadd z (t • w)
          rw [vadd_eq_add, vadd_eq_add] at hvadd
          rw [add_comm z (t • w), hvadd]
          simp [smul_eq_mul, add_comm]
        rw [heval, heq, zero_add] at hmem
        have hpos : 0 < t * a.contLinear w := mul_pos htpos hwpos
        linarith

private lemma interior_affineMap_lt_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E →ᴬ[ℝ] ℝ) :
    {z : E | a z < 0} ⊆ interior {z : E | a z ≤ 0} := by
  refine interior_maximal (fun _ hz ↦ le_of_lt (show a _ < 0 from hz)) ?_
  exact isOpen_lt a.continuous continuous_const

/-- For every integer direction `Δŷ ∈ ℤ^{n₂}`, the extended set `T⁺(Δŷ)` is a convex polyhedron,
even when the quadratic follower objective `q` is non-convex. -/
theorem ILPQILP.isConvexPolyhedron_tPlus (Δŷ : Fin n₂ → ℤ) :
    TauCeti.IsConvexPolyhedron (P.tPlus Δŷ) := by
  have heq : P.tPlus Δŷ = {z | ∀ k, tPlusConstraint P Δŷ k z ≤ 0} := by
    rw [tPlus_eq_iInter P Δŷ]
    ext z
    simp
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall (tPlusConstraint P Δŷ)

private lemma mem_tSet_bounds_of_mem_interior_tPlus {n₁ n₂ m₁ m₂ : ℕ} (P : ILPQILP n₁ n₂ m₁ m₂)
    {Δŷ : Fin n₂ → ℤ} {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)}
    (hdir : P.R *ᵥ Δŷ ≠ 0 ∨ P.g ⬝ᵥ Δŷ < 0)
    (hz : z ∈ interior (P.tPlus Δŷ)) (hzInt : z ∈ intProd n₁ n₂) :
    (∀ j, (P.ℓ j : ℝ) ≤ z.2 j + (Δŷ j : ℝ) ∧ z.2 j + (Δŷ j : ℝ) ≤ (P.u j : ℝ)) ∧
      P.q (z.2 + Pi.intCastAddMonoidHom (Fin n₂) Δŷ) < P.q z.2 := by
  rw [tPlus_eq_iInter P Δŷ, interior_iInter_of_finite] at hz
  have hzInt' := mem_intProd_iff.mp hzInt
  have hBj : ∀ j, (P.ℓ j : ℝ) ≤ z.2 j + (Δŷ j : ℝ) ∧ z.2 j + (Δŷ j : ℝ) ≤ (P.u j : ℝ) := by
    intro j
    obtain ⟨mj, hmj⟩ := mem_intPoints_iff.mp hzInt'.2 j
    have hlo := mem_iInter.mp hz (Sum.inr (Sum.inr (Sum.inl j)))
    have hhi := mem_iInter.mp hz (Sum.inr (Sum.inr (Sum.inr j)))
    have hlo_lt : (P.ℓ j : ℝ) - 1 < z.2 j + (Δŷ j : ℝ) := by
      rcases interior_affineMap_le_zero _ hlo with hlt | ⟨hlin, _⟩
      · have hlt' : tPlusConstraint P Δŷ (Sum.inr (Sum.inr (Sum.inl j))) z < 0 := hlt
        rw [tPlusConstraint_lo_eval] at hlt'
        linarith
      · have hj := congrArg (fun f ↦ f (0, Pi.single j 1)) hlin
        simp only [tPlusConstraint, affOfLinearConst_contLinear, zero_apply,
          zero_dotProduct, zero_add, dotProduct_single, mul_one] at hj
        norm_num at hj
    have hhi_lt : z.2 j + (Δŷ j : ℝ) < (P.u j : ℝ) + 1 := by
      rcases interior_affineMap_le_zero _ hhi with hlt | ⟨hlin, _⟩
      · have hlt' : tPlusConstraint P Δŷ (Sum.inr (Sum.inr (Sum.inr j))) z < 0 := hlt
        rw [tPlusConstraint_hi_eval] at hlt'
        linarith
      · have hj := congrArg (fun f ↦ f (0, Pi.single j 1)) hlin
        simp only [tPlusConstraint, affOfLinearConst_contLinear, zero_apply,
          zero_dotProduct, zero_add, dotProduct_single, mul_one] at hj
        norm_num at hj
    rw [← hmj] at hlo_lt hhi_lt ⊢
    have hlo_z : P.ℓ j - 1 < mj + Δŷ j := by exact_mod_cast hlo_lt
    have hhi_z : mj + Δŷ j < P.u j + 1 := by exact_mod_cast hhi_lt
    exact ⟨by exact_mod_cast (show P.ℓ j ≤ mj + Δŷ j by omega),
      by exact_mod_cast (show mj + Δŷ j ≤ P.u j by omega)⟩
  have hq_lt : P.q (z.2 + Pi.intCastAddMonoidHom (Fin n₂) Δŷ) < P.q z.2 := by
    have h0 := mem_iInter.mp hz (Sum.inl ())
    rcases interior_affineMap_le_zero _ h0 with hlt | ⟨hlin, _⟩
    · have hlt' : tPlusConstraint P Δŷ (Sum.inl ()) z < 0 := hlt
      rw [tPlusConstraint_inl_eval] at hlt'
      linarith
    · have hR0 : P.R.map (Int.cast : ℤ → ℝ) *ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ = 0 := by
        ext j
        have hj := congrArg (fun f ↦ f (0, Pi.single j 1)) hlin
        simp only [tPlusConstraint, affOfLinearConst_contLinear, zero_apply,
          zero_dotProduct, zero_add, dotProduct_single, mul_one, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply] at hj ⊢
        linarith
      have hRz : P.R *ᵥ Δŷ = 0 := by
        ext j
        have hj := congr_fun hR0 j
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.intCastAddMonoidHom_apply,
          Pi.zero_apply] at hj ⊢
        exact_mod_cast hj
      have hg_lt : P.g ⬝ᵥ Δŷ < 0 := hdir.resolve_left (not_not.mpr hRz)
      have hdot0 :
          Pi.intCastAddMonoidHom (Fin n₂) Δŷ ⬝ᵥ
            (P.R.map (Int.cast : ℤ → ℝ) *ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ) = 0 := by
        rw [hR0, dotProduct_zero]
      have hdot1 :
          Pi.intCastAddMonoidHom (Fin n₂) Δŷ ⬝ᵥ
            (P.R.map (Int.cast : ℤ → ℝ) *ᵥ z.2) = 0 := by
        have hsymm : (P.R.map (Int.cast : ℤ → ℝ))ᵀ = P.R.map (Int.cast : ℤ → ℝ) := by
          ext a b
          have hab := congr_fun (congr_fun P.R_symm a) b
          simpa using congrArg (Int.cast : ℤ → ℝ) hab
        calc
          Pi.intCastAddMonoidHom (Fin n₂) Δŷ ⬝ᵥ (P.R.map (Int.cast : ℤ → ℝ) *ᵥ z.2) =
              (Pi.intCastAddMonoidHom (Fin n₂) Δŷ ᵥ* P.R.map (Int.cast : ℤ → ℝ)) ⬝ᵥ z.2 :=
            Matrix.dotProduct_mulVec _ _ _
          _ = ((P.R.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ) ⬝ᵥ z.2 := by
            rw [Matrix.mulVec_transpose]
          _ = (P.R.map (Int.cast : ℤ → ℝ) *ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ) ⬝ᵥ z.2 := by
            rw [hsymm]
          _ = 0 := by rw [hR0, zero_dotProduct]
      have hdiff : P.q (z.2 + Pi.intCastAddMonoidHom (Fin n₂) Δŷ) - P.q z.2 =
          (Pi.intCastAddMonoidHom (Fin n₂) P.g) ⬝ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ := by
        rw [P.q_add_sub_q z.2 (Pi.intCastAddMonoidHom (Fin n₂) Δŷ), hdot0, hdot1]
        ring
      have hg_real : (Pi.intCastAddMonoidHom (Fin n₂) P.g) ⬝ᵥ
          Pi.intCastAddMonoidHom (Fin n₂) Δŷ < 0 := by
        have hg' : ((P.g ⬝ᵥ Δŷ : ℤ) : ℝ) < 0 := by exact_mod_cast hg_lt
        simpa [dotProduct, Pi.intCastAddMonoidHom_apply] using hg'
      linarith
  exact ⟨hBj, hq_lt⟩

private lemma follower_row_of_mem_interior_tPlus {n₁ n₂ m₁ m₂ : ℕ} (P : ILPQILP n₁ n₂ m₁ m₂)
    {Δŷ : Fin n₂ → ℤ} {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} (hz : z ∈ interior (P.tPlus Δŷ))
    {x : Fin n₁ → ℤ} {y : Fin n₂ → ℤ}
    (hx : Pi.intCastAddMonoidHom (Fin n₁) x = z.1)
    (hy : Pi.intCastAddMonoidHom (Fin n₂) y = z.2)
    (i : Fin m₂) :
    (P.f i : ℝ) ≤ (P.A.map Int.cast *ᵥ z.1) i +
        (P.B.map Int.cast *ᵥ (z.2 + Pi.intCastAddMonoidHom (Fin n₂) Δŷ)) i ∨
      (P.A i = 0 ∧ P.B i = 0) := by
  rw [tPlus_eq_iInter P Δŷ, interior_iInter_of_finite] at hz
  have hi_mem := mem_iInter.mp hz (Sum.inr (Sum.inl i))
  rcases interior_affineMap_le_zero _ hi_mem with hlt | ⟨hlin, _⟩
  · left
    have hlt' : tPlusConstraint P Δŷ (Sum.inr (Sum.inl i)) z < 0 := hlt
    rw [tPlusConstraint_follower_eval] at hlt'
    have hint : ∃ m : ℤ, (m : ℝ) =
        (P.A.map Int.cast *ᵥ z.1) i +
          (P.B.map Int.cast *ᵥ (z.2 + Pi.intCastAddMonoidHom (Fin n₂) Δŷ)) i := by
      refine ⟨(P.A *ᵥ x) i + (P.B *ᵥ (y + Δŷ)) i, ?_⟩
      rw [← hx, ← hy]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.intCastAddMonoidHom_apply,
        Pi.add_apply]
      push_cast
      ring
    obtain ⟨m, hm⟩ := hint
    rw [← hm] at hlt' ⊢
    have hlt'' : (P.f i : ℝ) - 1 < (m : ℝ) := by linarith
    have hm' : P.f i - 1 < m := by exact_mod_cast hlt''
    exact_mod_cast (show P.f i ≤ m by omega)
  · right
    refine ⟨?_, ?_⟩
    · ext j
      have hj := congrArg (fun f ↦ f (Pi.single j 1, 0)) hlin
      simp only [tPlusConstraint, affOfLinearConst_contLinear, zero_apply,
        dotProduct_zero, add_zero, dotProduct_single, mul_one] at hj
      exact_mod_cast neg_eq_zero.mp hj
    · ext j
      have hj := congrArg (fun f ↦ f (0, Pi.single j 1)) hlin
      simp only [tPlusConstraint, affOfLinearConst_contLinear, zero_apply,
        dotProduct_zero, zero_add, dotProduct_single, mul_one] at hj
      exact_mod_cast neg_eq_zero.mp hj

/-- For any `Δŷ ∈ ℤ^{n₂}` with `R Δŷ ≠ 0` or `gᵀ Δŷ < 0`, the interior `int(T⁺(Δŷ))` contains no
bilevel-feasible solution. -/
theorem ILPQILP.isBilevelFree_interior_tPlus {Δŷ : Fin n₂ → ℤ}
    (hdir : P.R *ᵥ Δŷ ≠ 0 ∨ P.g ⬝ᵥ Δŷ < 0) :
    P.IsBilevelFree (interior (P.tPlus Δŷ)) := by
  rw [P.isBilevelFree_iff]
  intro z hz hfeas
  have hz_int : z ∈ intProd n₁ n₂ := P.feasibleSet_subset_intProd hfeas
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := mem_intProd_iff.mp hz_int
  have hFi : ∀ i, (P.f i : ℝ) ≤
      (P.A.map Int.cast *ᵥ z.1) i +
        (P.B.map Int.cast *ᵥ (z.2 + Pi.intCastAddMonoidHom (Fin n₂) Δŷ)) i := by
    intro i
    rcases follower_row_of_mem_interior_tPlus P hz hx hy i with hi | ⟨hA0, hB0⟩
    · exact hi
    · have hz_slr := P.mem_slr_iff.mp (P.feasibleSet_subset_slr hfeas)
      have hF := (P.followerConstrReal_iff.mp (P.mem_slrRel_iff.mp hz_slr.1).2).1 i
      simpa [Matrix.mulVec, dotProduct, hA0, hB0] using hF
  obtain ⟨hBj, hq_lt⟩ := mem_tSet_bounds_of_mem_interior_tPlus P hdir hz hz_int
  exact P.isBilevelFree_iff.mp (P.thm_wxBODY Δŷ) z
    (P.mem_tSet_iff.mpr ⟨hFi, hBj, hq_lt⟩) hfeas

/-- For any `Δŷ ∈ ℤ^{n₂}` with `R Δŷ ≠ 0` or `gᵀ Δŷ < 0`, every integer point in `T(Δŷ)` belongs
to `int(T⁺(Δŷ))`. -/
theorem ILPQILP.tSet_inter_int_subset_interior_tPlus {Δŷ : Fin n₂ → ℤ}
    (hdir : P.R *ᵥ Δŷ ≠ 0 ∨ P.g ⬝ᵥ Δŷ < 0) :
    P.tSet Δŷ ∩ intProd n₁ n₂ ⊆ interior (P.tPlus Δŷ) ∩ intProd n₁ n₂ := by
  intro z ⟨hzT, hzInt⟩
  obtain ⟨hFT, hBT, hqT⟩ := P.mem_tSet_iff.mp hzT
  refine ⟨?_, hzInt⟩
  rw [tPlus_eq_iInter P Δŷ, interior_iInter_of_finite]
  refine mem_iInter.mpr fun k ↦ ?_
  rcases k with ⟨⟩ | i | j | j
  · by_cases hR0 : P.R *ᵥ Δŷ = 0
    · have hg : P.g ⬝ᵥ Δŷ < 0 := hdir.resolve_left (not_not.mpr hR0)
      have hR0' : P.R.map (Int.cast : ℤ → ℝ) *ᵥ Pi.intCastAddMonoidHom (Fin n₂) Δŷ = 0 := by
        ext a
        have ha := congr_fun hR0 a
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.intCastAddMonoidHom_apply,
          Pi.zero_apply] at ha ⊢
        exact_mod_cast ha
      have hopen : {w : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) |
          tPlusConstraint P Δŷ (Sum.inl ()) w ≤ 0} = Set.univ := by
        ext w
        simp only [mem_ofPred_eq, mem_univ, iff_true, tPlusConstraint, affOfLinearConst_apply,
          zero_dotProduct, zero_add, hR0', smul_zero, add_zero, dotProduct_zero]
        have hg' : ((P.g ⬝ᵥ Δŷ : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hg.le
        simpa [dotProduct, Pi.intCastAddMonoidHom_apply] using hg'
      rw [hopen, interior_univ]
      exact mem_univ _
    · refine interior_affineMap_lt_subset _ ?_
      rw [mem_ofPred_eq, tPlusConstraint_inl_eval]
      exact sub_neg.mpr hqT
  · refine interior_affineMap_lt_subset _ ?_
    rw [mem_ofPred_eq, tPlusConstraint_follower_eval]
    linarith [hFT i]
  · refine interior_affineMap_lt_subset _ ?_
    rw [mem_ofPred_eq, tPlusConstraint_lo_eval]
    linarith [(hBT j).1]
  · refine interior_affineMap_lt_subset _ ?_
    rw [mem_ofPred_eq, tPlusConstraint_hi_eval]
    linarith [(hBT j).2]

/-- Equality `int(T⁺(Δŷ)) ∩ ℤ^n = T(Δŷ) ∩ ℤ^n` holds whenever `R Δŷ ≠ 0 ∨ gᵀ Δŷ < 0` and no
lower-level row has `(Aᵢ, Bᵢ, fᵢ) = (0, 0, 1)`. -/
theorem ILPQILP.interior_tPlus_inter_int_eq {Δŷ : Fin n₂ → ℤ}
    (hdir : P.R *ᵥ Δŷ ≠ 0 ∨ P.g ⬝ᵥ Δŷ < 0)
    (hnondeg : ∀ i, P.A i ≠ 0 ∨ P.B i ≠ 0 ∨ P.f i ≠ 1) :
    interior (P.tPlus Δŷ) ∩ intProd n₁ n₂ = P.tSet Δŷ ∩ intProd n₁ n₂ := by
  refine Subset.antisymm ?_ (P.tSet_inter_int_subset_interior_tPlus hdir)
  intro z ⟨hz, hzInt⟩
  refine ⟨?_, hzInt⟩
  have hz_sub : z ∈ P.tPlus Δŷ := interior_subset hz
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := mem_intProd_iff.mp hzInt
  have hFi : ∀ i, (P.f i : ℝ) ≤
      (P.A.map Int.cast *ᵥ z.1) i +
        (P.B.map Int.cast *ᵥ (z.2 + Pi.intCastAddMonoidHom (Fin n₂) Δŷ)) i := by
    intro i
    rcases follower_row_of_mem_interior_tPlus P hz hx hy i with hi | ⟨hA0, hB0⟩
    · exact hi
    · have hf_ne : P.f i ≠ 1 := by
        rcases hnondeg i with hA | hB | hf
        · exact False.elim (hA hA0)
        · exact False.elim (hB hB0)
        · exact hf
      have hz_i := (P.mem_tPlus_iff.mp hz_sub).1 i
      have hzero : (P.A.map Int.cast *ᵥ z.1) i +
          (P.B.map Int.cast *ᵥ (z.2 + Pi.intCastAddMonoidHom (Fin n₂) Δŷ)) i = 0 := by
        simp [Matrix.mulVec, dotProduct, hA0, hB0]
      rw [hzero] at hz_i ⊢
      have hf_z : P.f i - 1 ≤ 0 := by exact_mod_cast hz_i
      have hf_le : P.f i ≤ 0 := by omega
      exact_mod_cast hf_le
  obtain ⟨hBj, hq_lt⟩ := mem_tSet_bounds_of_mem_interior_tPlus P hdir hz hzInt
  exact P.mem_tSet_iff.mpr ⟨hFi, hBj, hq_lt⟩

/-- Whenever the LP relaxation `ccrSLR` is nonempty, `int(T⁺(Δŷ)) ∩ ℤ^n = T(Δŷ) ∩ ℤ^n` holds for
every `Δŷ ∈ ℤ^{n₂}` with `R Δŷ ≠ 0 ∨ gᵀ Δŷ < 0`. -/
theorem ILPQILP.interior_tPlus_inter_int_eq_of_slrRel_nonempty {Δŷ : Fin n₂ → ℤ}
    (hne : P.slrRel.Nonempty) (hdir : P.R *ᵥ Δŷ ≠ 0 ∨ P.g ⬝ᵥ Δŷ < 0) :
    interior (P.tPlus Δŷ) ∩ intProd n₁ n₂ = P.tSet Δŷ ∩ intProd n₁ n₂ := by
  refine P.interior_tPlus_inter_int_eq hdir fun i ↦ ?_
  by_cases hA : P.A i = 0
  · by_cases hB : P.B i = 0
    · right; right
      obtain ⟨z₀, hz₀⟩ := hne
      have hF := (P.followerConstrReal_iff.mp (P.mem_slrRel_iff.mp hz₀).2).1 i
      have hzero : (P.A.map Int.cast *ᵥ z₀.1) i + (P.B.map Int.cast *ᵥ z₀.2) i = 0 := by
        simp [Matrix.mulVec, dotProduct, hA, hB]
      rw [hzero] at hF
      have hf0 : P.f i ≤ 0 := by exact_mod_cast hF
      omega
    · exact Or.inr (Or.inl hB)
  · exact Or.inl hA

/-- For every bilevel-infeasible solution `(x*, y*)`, there exists an integer direction
`Δŷ ∈ ℤ^{n₂}` with `R Δŷ ≠ 0 ∨ gᵀ Δŷ < 0` such that `(x*, y*) ∈ int(T⁺(Δŷ))`. -/
theorem ILPQILP.thm_existence {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)}
    (hz : P.IsBilevelInfeasible z) :
    ∃ Δŷ : Fin n₂ → ℤ, (P.R *ᵥ Δŷ ≠ 0 ∨ P.g ⬝ᵥ Δŷ < 0) ∧ z ∈ interior (P.tPlus Δŷ) := by
  obtain ⟨x, y, rfl, _, hyFeas, y', hy'Feas, hlt⟩ := P.isBilevelInfeasible_iff_exists.mp hz
  obtain ⟨ŷ, hŷOpt⟩ := P.exists_followerOpt_of_nonempty ⟨y', hy'Feas⟩
  have hŷ_lt : P.qInt ŷ < P.qInt y := ((P.mem_followerOpt_iff.mp hŷOpt).2 y' hy'Feas).trans_lt hlt
  let Δŷ : Fin n₂ → ℤ := ŷ - y
  have hdir : P.R *ᵥ Δŷ ≠ 0 ∨ P.g ⬝ᵥ Δŷ < 0 := by
    by_cases hR0 : P.R *ᵥ Δŷ = 0
    · right
      have hy_add : y + Δŷ = ŷ := by simp [Δŷ]
      have hdiff := P.qInt_add_sub_qInt y Δŷ
      rw [hy_add, hR0] at hdiff
      have hcross0 : Δŷ ⬝ᵥ (P.R *ᵥ y) = 0 := by
        calc
          Δŷ ⬝ᵥ (P.R *ᵥ y) = (Δŷ ᵥ* P.R) ⬝ᵥ y := Matrix.dotProduct_mulVec Δŷ P.R y
          _ = (P.Rᵀ *ᵥ Δŷ) ⬝ᵥ y := by rw [Matrix.mulVec_transpose]
          _ = (P.R *ᵥ Δŷ) ⬝ᵥ y := by rw [P.R_symm]
          _ = 0 := by rw [hR0, zero_dotProduct]
      rw [dotProduct_zero, hcross0] at hdiff
      omega
    · exact Or.inl hR0
  refine ⟨Δŷ, hdir, ?_⟩
  have hzT : (Pi.intCastAddMonoidHom (Fin n₁) x, Pi.intCastAddMonoidHom (Fin n₂) y) ∈
      P.tSet Δŷ := by
    have hadd : Pi.intCastAddMonoidHom (Fin n₂) y + Pi.intCastAddMonoidHom (Fin n₂) Δŷ =
        Pi.intCastAddMonoidHom (Fin n₂) ŷ := by
      rw [← map_add]
      congr 1
      simp [Δŷ]
    have hŷFeas := (P.mem_followerOpt_iff.mp hŷOpt).1
    rw [P.mem_followerFeasible_iff] at hŷFeas
    rw [P.mem_tSet_iff]
    refine ⟨fun i ↦ ?_, fun j ↦ ?_, ?_⟩
    · rw [hadd]
      have hi := hŷFeas.1 i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.intCastAddMonoidHom_apply] at hi ⊢
      exact_mod_cast hi
    · have hj := hŷFeas.2 j
      have hj_eq : (y j : ℝ) + (Δŷ j : ℝ) = (ŷ j : ℝ) := by
        have := congr_fun hadd j
        simpa [Pi.intCastAddMonoidHom_apply] using this
      simp only [Pi.intCastAddMonoidHom_apply]
      rw [hj_eq]
      exact ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
    · rw [hadd, P.q_intCast, P.q_intCast]
      exact_mod_cast hŷ_lt
  have hzInt : (Pi.intCastAddMonoidHom (Fin n₁) x, Pi.intCastAddMonoidHom (Fin n₂) y) ∈
      intProd n₁ n₂ := mem_intProd_iff.mpr ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
  exact (P.tSet_inter_int_subset_interior_tPlus hdir ⟨hzT, hzInt⟩).1

end ImprovingDirection

/-! ### Sharpness witness for contradictory zero lower-level rows -/

/-- When a lower-level constraint row has `(Aᵢ, Bᵢ, fᵢ) = (0, 0, 1)`, there exists an `ILPQILP`
instance with `n₁ = 1`, `n₂ = 1`, bounded `ccrSLR`, and `Δŷ ∈ ℤ¹` satisfying `R Δŷ ≠ 0` and
`gᵀ Δŷ < 0` for which `int(T⁺(Δŷ)) ∩ ℤ² ≠ T(Δŷ) ∩ ℤ²`. -/
theorem cor_Xdelta_zero_row_counterexample :
    ∃ (P : ILPQILP 1 1 2 1) (Δŷ : Fin 1 → ℤ),
      P.IsBoundedSLR ∧
      P.R *ᵥ Δŷ ≠ 0 ∧
      P.g ⬝ᵥ Δŷ < 0 ∧
      interior (P.tPlus Δŷ) ∩ intProd 1 1 ≠ P.tSet Δŷ ∩ intProd 1 1 := by
  let P : ILPQILP 1 1 2 1 :=
    { c := 0
      d := 0
      M := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
      N := 0
      h := fun i ↦ if i = 0 then 0 else -1
      A := 0
      B := 0
      f := fun _ ↦ 1
      ℓ := fun _ ↦ 0
      u := fun _ ↦ 2
      R := Matrix.of fun _ _ ↦ -1
      g := fun _ ↦ -1
      R_symm := by ext i j; fin_cases i; fin_cases j; rfl }
  let Δŷ : Fin 1 → ℤ := fun _ ↦ 1
  refine ⟨P, Δŷ, ?_, ?_, ?_, ?_⟩
  · have hempty : P.slrRel = ∅ := by
      ext z
      simp only [P.mem_slrRel_iff, P.followerConstrReal_iff, mem_empty_iff_false, iff_false,
        not_and]
      intro _ hF _
      have h0 := hF 0
      simp [P] at h0
      linarith
    rw [P.isBoundedSLR_iff, hempty]
    exact Bornology.isBounded_empty
  · intro h0
    have h00 := congr_fun h0 0
    simp [P, Δŷ, Matrix.mulVec, dotProduct] at h00
  · simp [P, Δŷ, dotProduct]
  · intro heq
    let z₀ : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (0, 0)
    have hz₀_int : z₀ ∈ intProd 1 1 :=
      mem_intProd_iff.mpr ⟨zero_mem_intPoints, zero_mem_intPoints⟩
    have hz₀_not_tSet : z₀ ∉ P.tSet Δŷ := by
      rw [P.mem_tSet_iff]
      rintro ⟨hF, _, _⟩
      have h0 := hF 0
      simp [P] at h0
      linarith
    have hz₀_mem_int : z₀ ∈ interior (P.tPlus Δŷ) := by
      have hopen : {z : (Fin 1 → ℝ) × (Fin 1 → ℝ) | -1 < z.2 0 ∧ z.2 0 < 2} ⊆ P.tPlus Δŷ := by
        intro z ⟨h1, h2⟩
        rw [P.mem_tPlus_iff]
        refine ⟨fun i ↦ ?_, fun j ↦ ?_, ?_⟩
        · fin_cases i
          simp [P, Matrix.mulVec, dotProduct]
        · fin_cases j
          change (P.ℓ 0 : ℝ) - 1 ≤ z.2 0 + (Δŷ 0 : ℝ) ∧ z.2 0 + (Δŷ 0 : ℝ) ≤ (P.u 0 : ℝ) + 1
          simp only [P, Δŷ, Int.cast_zero, zero_sub, Int.cast_one, Int.cast_ofNat]
          exact ⟨by linarith, by linarith⟩
        · rw [P.q_def, P.q_def]
          simp only [P, Δŷ, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
            Int.cast_neg, Int.cast_one, Pi.add_apply, Pi.intCastAddMonoidHom_apply,
            Fin.sum_univ_one]
          linarith
      have hisOpen : IsOpen {z : (Fin 1 → ℝ) × (Fin 1 → ℝ) | -1 < z.2 0 ∧ z.2 0 < 2} :=
        (isOpen_lt continuous_const ((continuous_apply 0).comp continuous_snd)).inter
          (isOpen_lt ((continuous_apply 0).comp continuous_snd) continuous_const)
      refine interior_maximal hopen hisOpen ?_
      simp [z₀]
    have hmem_lhs : z₀ ∈ interior (P.tPlus Δŷ) ∩ intProd 1 1 := ⟨hz₀_mem_int, hz₀_int⟩
    rw [heq] at hmem_lhs
    exact hz₀_not_tSet hmem_lhs.1

end Papers.arxiv_2610_01197
