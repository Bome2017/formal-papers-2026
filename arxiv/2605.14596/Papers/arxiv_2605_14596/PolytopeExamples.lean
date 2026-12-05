module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan A. Aledo, Concepción Domínguez, Juan
   de Dios Jaime-Alcántara, Mercedes Landete, "Uncovering latent consensus in heterogeneous
   populations: The Mixture Linear Ordering Problem", arXiv:2605.14596,
   https://arxiv.org/abs/2605.14596. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14596.Polytope

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Three-Item Linear Ordering Polytope and Geometric Examples for $\mathrm{MLOP}_g$

Formalization of the 3-item linear ordering polytope description and concrete geometric examples
from Section 3.3 of *Uncovering latent consensus in heterogeneous populations: The Mixture Linear
Ordering Problem* (Aledo, Domínguez, Jaime-Alcántara, Landete, `arXiv:2605.14596`).

## Main declarations

- **Three-item coordinate API and polytope description**: `upperPairFin3Equiv`,
  `upperL1Fin3Vec`, `mem_linearOrderingVertices_three_iff`,
  `mem_linearOrderingPolytope_three_iff`.
- **Interior-target 3-item geometric example**: `geomExample1Matrix`,
  `prefUpperVec_geomExample1Matrix_mem_interior`, `geomEx1Point1`–`geomEx1Point4`,
  `upperMixtureL1Opt_one_geomExample1Matrix`, `upperMixtureL1Opt_two_geomExample1Matrix`,
  `upperMixtureL1Opt_three_geomExample1Matrix`, `upperMixtureL1Opt_ge_four_geomExample1Matrix`.
- **Exterior-target 3-item geometric example**: `geomExample2Matrix`,
  `prefUpperVec_geomExample2Matrix_notMem_polytope`, `geomEx2Point1`–`geomEx2Point3`,
  `upperMixtureL1Opt_one_geomExample2Matrix`, `upperMixtureL1Opt_two_geomExample2Matrix`,
  `upperMixtureL1Opt_ge_three_geomExample2Matrix`, `geomExample2_polytope_sInf`.

## Source correspondence

- `\label{tab:orders}`: `upperPairFin3Equiv`, `upperL1Fin3Vec`, `permIncidence_fin3_id`,
  `permIncidence_fin3_swap12`, `permIncidence_fin3_swap01`, `permIncidence_fin3_cycle120`,
  `permIncidence_fin3_cycle201`, `permIncidence_fin3_rev`,
  `mem_linearOrderingVertices_three_iff`, `mem_linearOrderingPolytope_three_iff`.
- `\label{ej:geom_1}`: `geomExample1Matrix`, `prefUpperVec_geomExample1Matrix_mem_interior`,
  `geomEx1Point1`–`geomEx1Point4`, `upperMixtureL1Opt_one_geomExample1Matrix`–
  `upperMixtureL1Opt_ge_four_geomExample1Matrix`.
- `\label{ej:geom_2}`: `geomExample2Matrix`, `prefUpperVec_geomExample2Matrix_notMem_polytope`,
  `geomEx2Point1`–`geomEx2Point3`, `upperMixtureL1Opt_one_geomExample2Matrix`–
  `upperMixtureL1Opt_ge_three_geomExample2Matrix`, `geomExample2_polytope_sInf`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_14596

open Finset

/-! ### Three-item polytope description -/

section ThreeItemPolytope

/-- Explicit equivalence between strictly upper-triangular pairs in `Fin 3` and `Fin 3`,
ordering `(0, 1)`, `(0, 2)`, `(1, 2)` as `0`, `1`, `2`. -/
def upperPairFin3Equiv : UpperPair 3 ≃ Fin 3 where
  toFun e :=
    if e.1.1 = 0 ∧ e.1.2 = 1 then 0
    else if e.1.1 = 0 ∧ e.1.2 = 2 then 1
    else 2
  invFun k :=
    if k = 0 then ⟨(0, 1), by decide⟩
    else if k = 1 then ⟨(0, 2), by decide⟩
    else ⟨(1, 2), by decide⟩
  left_inv e := by
    rcases e with ⟨⟨r, s⟩, hrs⟩
    fin_cases r <;> fin_cases s <;> first | exact absurd hrs (by decide) | rfl
  right_inv k := by
    fin_cases k <;> rfl

lemma upperPairFin3Equiv_symm_zero :
    upperPairFin3Equiv.symm 0 = ⟨(0, 1), by decide⟩ := rfl

lemma upperPairFin3Equiv_symm_one :
    upperPairFin3Equiv.symm 1 = ⟨(0, 2), by decide⟩ := rfl

lemma upperPairFin3Equiv_symm_two :
    upperPairFin3Equiv.symm 2 = ⟨(1, 2), by decide⟩ := rfl

/-- Construct a vector `(x₁₂, x₁₃, x₂₃)` in `UpperL1Space 3`. -/
noncomputable def upperL1Fin3Vec (x y z : ℝ) : UpperL1Space 3 :=
  WithLp.toLp 1 fun e : UpperPair 3 ↦
    if upperPairFin3Equiv e = 0 then x else if upperPairFin3Equiv e = 1 then y else z

lemma upperL1Fin3Vec_def (x y z : ℝ) :
    upperL1Fin3Vec x y z = WithLp.toLp 1 fun e : UpperPair 3 ↦
      if upperPairFin3Equiv e = 0 then x else if upperPairFin3Equiv e = 1 then y else z := rfl

@[simp]
lemma upperL1Fin3Vec_zero (x y z : ℝ) :
    upperL1Fin3Vec x y z (upperPairFin3Equiv.symm 0) = x := by
  simp [upperL1Fin3Vec_def, upperPairFin3Equiv]

@[simp]
lemma upperL1Fin3Vec_one (x y z : ℝ) :
    upperL1Fin3Vec x y z (upperPairFin3Equiv.symm 1) = y := by
  simp [upperL1Fin3Vec_def, upperPairFin3Equiv]

@[simp]
lemma upperL1Fin3Vec_two (x y z : ℝ) :
    upperL1Fin3Vec x y z (upperPairFin3Equiv.symm 2) = z := by
  simp [upperL1Fin3Vec_def, upperPairFin3Equiv]

lemma upperL1Fin3_norm_sub_eq (p : UpperL1Space 3) (x y z : ℝ) :
    ‖p - upperL1Fin3Vec x y z‖ =
      |p (upperPairFin3Equiv.symm 0) - x| +
      |p (upperPairFin3Equiv.symm 1) - y| +
      |p (upperPairFin3Equiv.symm 2) - z| := by
  rw [upperL1Space_norm_sub_eq, ← Equiv.sum_comp upperPairFin3Equiv.symm, Fin.sum_univ_three]
  simp only [upperL1Fin3Vec_zero, upperL1Fin3Vec_one, upperL1Fin3Vec_two]

private lemma fin3_perm_eq_upperL1Fin3Vec (σ : Equiv.Perm (Fin 3)) (x y z : ℝ)
    (h01 : permPrecedence σ 0 1 = x) (h02 : permPrecedence σ 0 2 = y)
    (h12 : permPrecedence σ 1 2 = z) :
    permIncidence σ = upperL1Fin3Vec x y z := by
  ext e; rcases e with ⟨⟨r, s⟩, hrs⟩
  fin_cases r <;> fin_cases s <;>
    first | exact absurd hrs (by decide) |
      simp [permIncidence_apply, upperL1Fin3Vec_def, upperPairFin3Equiv, h01, h02, h12]

/-- Upper-triangular incidence vector `(1, 1, 1)` of the identity ranking `1 ≻ 2 ≻ 3`. -/
lemma permIncidence_fin3_id : permIncidence (Equiv.refl (Fin 3)) = upperL1Fin3Vec 1 1 1 :=
  fin3_perm_eq_upperL1Fin3Vec _ 1 1 1
    (by simp [permPrecedence_def]) (by simp [permPrecedence_def]) (by simp [permPrecedence_def])

private lemma symm_swap_mul_swap {α : Type*} [DecidableEq α] (a b c d x : α) :
    (Equiv.swap a b * Equiv.swap c d).symm x = Equiv.swap c d (Equiv.swap a b x) := by
  rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply]
  simp

/-- Upper-triangular incidence vector `(1, 1, 0)` of the ranking `1 ≻ 3 ≻ 2`. -/
lemma permIncidence_fin3_swap12 :
    permIncidence (Equiv.swap (1 : Fin 3) 2) = upperL1Fin3Vec 1 1 0 :=
  fin3_perm_eq_upperL1Fin3Vec _ 1 1 0
    (by simp only [permPrecedence_def, Equiv.symm_swap, Equiv.swap_apply_def, Fin.ext_iff,
      Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num)
    (by simp only [permPrecedence_def, Equiv.symm_swap, Equiv.swap_apply_def, Fin.ext_iff,
      Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num)
    (by simp only [permPrecedence_def, Equiv.symm_swap, Equiv.swap_apply_def, Fin.ext_iff,
      Fin.lt_def, Fin.val_one, Fin.val_two]; norm_num)

/-- Upper-triangular incidence vector `(0, 1, 1)` of the ranking `2 ≻ 1 ≻ 3`. -/
lemma permIncidence_fin3_swap01 :
    permIncidence (Equiv.swap (0 : Fin 3) 1) = upperL1Fin3Vec 0 1 1 :=
  fin3_perm_eq_upperL1Fin3Vec _ 0 1 1
    (by simp only [permPrecedence_def, Equiv.symm_swap, Equiv.swap_apply_def, Fin.ext_iff,
      Fin.lt_def, Fin.val_zero, Fin.val_one]; norm_num)
    (by simp only [permPrecedence_def, Equiv.symm_swap, Equiv.swap_apply_def, Fin.ext_iff,
      Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num)
    (by simp only [permPrecedence_def, Equiv.symm_swap, Equiv.swap_apply_def, Fin.ext_iff,
      Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num)

/-- Upper-triangular incidence vector `(0, 0, 1)` of the ranking `2 ≻ 3 ≻ 1`. -/
lemma permIncidence_fin3_cycle120 :
    permIncidence (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) =
      upperL1Fin3Vec 0 0 1 :=
  fin3_perm_eq_upperL1Fin3Vec _ 0 0 1
    (by simp only [permPrecedence_def, symm_swap_mul_swap, Equiv.swap_apply_def, Fin.ext_iff,
      Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num)
    (by simp only [permPrecedence_def, symm_swap_mul_swap, Equiv.swap_apply_def, Fin.ext_iff,
      Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num)
    (by simp only [permPrecedence_def, symm_swap_mul_swap, Equiv.swap_apply_def, Fin.ext_iff,
      Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num)

/-- Upper-triangular incidence vector `(1, 0, 0)` of the ranking `3 ≻ 1 ≻ 2`. -/
lemma permIncidence_fin3_cycle201 :
    permIncidence (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) =
      upperL1Fin3Vec 1 0 0 :=
  fin3_perm_eq_upperL1Fin3Vec _ 1 0 0
    (by simp only [permPrecedence_def, symm_swap_mul_swap, Equiv.swap_apply_def, Fin.ext_iff,
      Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num)
    (by simp only [permPrecedence_def, symm_swap_mul_swap, Equiv.swap_apply_def, Fin.ext_iff,
      Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num)
    (by simp only [permPrecedence_def, symm_swap_mul_swap, Equiv.swap_apply_def, Fin.ext_iff,
      Fin.lt_def, Fin.val_zero, Fin.val_one, Fin.val_two]; norm_num)

/-- Upper-triangular incidence vector `(0, 0, 0)` of the reversed ranking `3 ≻ 2 ≻ 1`. -/
lemma permIncidence_fin3_rev : permIncidence (revPerm 3) = upperL1Fin3Vec 0 0 0 :=
  fin3_perm_eq_upperL1Fin3Vec _ 0 0 0
    (by simp [permPrecedence_def])
    (by simp [permPrecedence_def])
    (by simp [permPrecedence_def])

/-- The six linear ordering vertices in `UpperL1Space 3`. -/
theorem mem_linearOrderingVertices_three_iff (p : UpperL1Space 3) :
    p ∈ linearOrderingVertices 3 ↔
      p = upperL1Fin3Vec 1 1 1 ∨ p = upperL1Fin3Vec 1 1 0 ∨
      p = upperL1Fin3Vec 0 1 1 ∨ p = upperL1Fin3Vec 0 0 1 ∨
      p = upperL1Fin3Vec 1 0 0 ∨ p = upperL1Fin3Vec 0 0 0 := by
  constructor
  · intro hp
    rw [linearOrderingVertices_eq_upperLOPBinaryOrder, Set.mem_ofPred_eq, isUpperLOPBinaryOrder_iff]
      at hp
    have h012 : (0 : Fin 3) < 1 := by decide
    have h123 : (1 : Fin 3) < 2 := by decide
    have h023 : (0 : Fin 3) < 2 := by decide
    have hle1 := hp.1 0 1 2 h012 h123
    have hge0 := hp.2.1 0 1 2 h012 h123
    have hb01 := hp.2.2 0 1 h012
    have hb02 := hp.2.2 0 2 h023
    have hb12 := hp.2.2 1 2 h123
    simp only [h012, h123, h023, ↓reduceDIte] at hle1 hge0 hb01 hb02 hb12
    have heq_vec : ∀ x y z : ℝ,
        p (upperPairFin3Equiv.symm 0) = x → p (upperPairFin3Equiv.symm 1) = y →
        p (upperPairFin3Equiv.symm 2) = z → p = upperL1Fin3Vec x y z := by
      intro x y z hx hy hz
      ext e; rcases e with ⟨⟨r, s⟩, hrs⟩
      fin_cases r <;> fin_cases s <;>
        first | exact absurd hrs (by decide) |
          simpa [upperL1Fin3Vec_def, upperPairFin3Equiv] using
            (by first | exact hx | exact hy | exact hz)
    rcases hb01 with h01 | h01 <;> rcases hb02 with h02 | h02 <;> rcases hb12 with h12 | h12
    · right; right; right; right; right; exact heq_vec 0 0 0 h01 h02 h12
    · right; right; right; left; exact heq_vec 0 0 1 h01 h02 h12
    · exfalso; linarith
    · right; right; left; exact heq_vec 0 1 1 h01 h02 h12
    · right; right; right; right; left; exact heq_vec 1 0 0 h01 h02 h12
    · exfalso; linarith
    · right; left; exact heq_vec 1 1 0 h01 h02 h12
    · left; exact heq_vec 1 1 1 h01 h02 h12
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · rw [← permIncidence_fin3_id]; exact ⟨_, rfl⟩
    · rw [← permIncidence_fin3_swap12]; exact ⟨_, rfl⟩
    · rw [← permIncidence_fin3_swap01]; exact ⟨_, rfl⟩
    · rw [← permIncidence_fin3_cycle120]; exact ⟨_, rfl⟩
    · rw [← permIncidence_fin3_cycle201]; exact ⟨_, rfl⟩
    · rw [← permIncidence_fin3_rev]; exact ⟨_, rfl⟩

private lemma mem_linearOrderingPolytope_three_of_sum_le_one {x y z : ℝ}
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hz0 : 0 ≤ z) (hxy : y ≤ x + z) (hxz : x + z ≤ 1) :
    upperL1Fin3Vec x y z ∈ linearOrderingPolytope 3 := by
  let v000 := upperL1Fin3Vec 0 0 0
  let v110 := upperL1Fin3Vec 1 1 0
  let v100 := upperL1Fin3Vec 1 0 0
  let v011 := upperL1Fin3Vec 0 1 1
  let v001 := upperL1Fin3Vec 0 0 1
  have hv000 : v000 ∈ linearOrderingPolytope 3 :=
    subset_linearOrderingPolytope 3 ((mem_linearOrderingVertices_three_iff _).mpr (by tauto))
  have hv110 : v110 ∈ linearOrderingPolytope 3 :=
    subset_linearOrderingPolytope 3 ((mem_linearOrderingVertices_three_iff _).mpr (by tauto))
  have hv100 : v100 ∈ linearOrderingPolytope 3 :=
    subset_linearOrderingPolytope 3 ((mem_linearOrderingVertices_three_iff _).mpr (by tauto))
  have hv011 : v011 ∈ linearOrderingPolytope 3 :=
    subset_linearOrderingPolytope 3 ((mem_linearOrderingVertices_three_iff _).mpr (by tauto))
  have hv001 : v001 ∈ linearOrderingPolytope 3 :=
    subset_linearOrderingPolytope 3 ((mem_linearOrderingVertices_three_iff _).mpr (by tauto))
  by_cases hsum : x + z = 0
  · have hx' : x = 0 := by linarith
    have hz' : z = 0 := by linarith
    have hy' : y = 0 := by linarith
    simpa [v000, hx', hy', hz'] using hv000
  · have hxz_pos : 0 < x + z := lt_of_le_of_ne (add_nonneg hx0 hz0) (Ne.symm hsum)
    let α : ℝ := y / (x + z)
    have hα0 : 0 ≤ α := div_nonneg hy0 hxz_pos.le
    have hα1 : α ≤ 1 := (div_le_one hxz_pos).mpr hxy
    let w000 : ℝ := 1 - x - z
    let w110 : ℝ := α * x
    let w100 : ℝ := (1 - α) * x
    let w011 : ℝ := α * z
    let w001 : ℝ := (1 - α) * z
    have hcombo : upperL1Fin3Vec x y z =
        (((w000 • v000 + w110 • v110) + w100 • v100) + w011 • v011) + w001 • v001 := by
      ext e
      have hαmul : α * (x + z) = y := div_mul_cancel₀ y hxz_pos.ne'
      rcases e with ⟨⟨r, s⟩, hrs⟩
      fin_cases r <;> fin_cases s <;>
        first | exact absurd hrs (by decide) |
          (simp only [v000, v110, v100, v011, v001, upperL1Fin3Vec_def, upperPairFin3Equiv,
            PiLp.add_apply, PiLp.smul_apply, smul_eq_mul];
           norm_num; linarith)
    rw [hcombo]
    have hsum_fin5 : ∑ k : Fin 5, ![w000, w110, w100, w011, w001] k = 1 := by
      simp [Fin.sum_univ_five]
      dsimp only [w000, w110, w100, w011, w001]
      ring
    have hw_nonneg : ∀ k : Fin 5, 0 ≤ ![w000, w110, w100, w011, w001] k := by
      intro k; fin_cases k
      · dsimp [w000]; linarith
      · exact mul_nonneg hα0 hx0
      · exact mul_nonneg (sub_nonneg.mpr hα1) hx0
      · exact mul_nonneg hα0 hz0
      · exact mul_nonneg (sub_nonneg.mpr hα1) hz0
    have hv_mem : ∀ k : Fin 5, ![v000, v110, v100, v011, v001] k ∈ linearOrderingPolytope 3 := by
      intro k; fin_cases k <;> assumption
    have h5 := Convex.sum_mem (convex_linearOrderingPolytope 3) (fun k _ ↦ hw_nonneg k)
      hsum_fin5 (fun k _ ↦ hv_mem k)
    simpa [Fin.sum_univ_five] using h5

/-- Explicit $H$-representation of the 3-item linear ordering polytope $\mathcal{P}$:
`0 ≤ x, y, z ≤ 1` and `0 ≤ x - y + z ≤ 1`. -/
theorem mem_linearOrderingPolytope_three_iff (p : UpperL1Space 3) :
    p ∈ linearOrderingPolytope 3 ↔
      0 ≤ p (upperPairFin3Equiv.symm 0) ∧ p (upperPairFin3Equiv.symm 0) ≤ 1 ∧
      0 ≤ p (upperPairFin3Equiv.symm 1) ∧ p (upperPairFin3Equiv.symm 1) ≤ 1 ∧
      0 ≤ p (upperPairFin3Equiv.symm 2) ∧ p (upperPairFin3Equiv.symm 2) ≤ 1 ∧
      0 ≤ p (upperPairFin3Equiv.symm 0) - p (upperPairFin3Equiv.symm 1) +
        p (upperPairFin3Equiv.symm 2) ∧
      p (upperPairFin3Equiv.symm 0) - p (upperPairFin3Equiv.symm 1) +
        p (upperPairFin3Equiv.symm 2) ≤ 1 := by
  constructor
  · intro hp
    have hx01 := mem_linearOrderingPolytope_zero_le_one hp (upperPairFin3Equiv.symm 0)
    have hy01 := mem_linearOrderingPolytope_zero_le_one hp (upperPairFin3Equiv.symm 1)
    have hz01 := mem_linearOrderingPolytope_zero_le_one hp (upperPairFin3Equiv.symm 2)
    let S : Set (UpperL1Space 3) := {q |
      0 ≤ q (upperPairFin3Equiv.symm 0) - q (upperPairFin3Equiv.symm 1) +
        q (upperPairFin3Equiv.symm 2) ∧
      q (upperPairFin3Equiv.symm 0) - q (upperPairFin3Equiv.symm 1) +
        q (upperPairFin3Equiv.symm 2) ≤ 1}
    have hconv : Convex ℝ S := by
      intro q₁ hq₁ q₂ hq₂ a b ha hb hab
      simp only [S, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hq₁ hq₂ ⊢
      constructor <;> nlinarith
    have hsub : linearOrderingVertices 3 ⊆ S := by
      intro v hv
      rw [mem_linearOrderingVertices_three_iff] at hv
      rcases hv with (rfl | rfl | rfl | rfl | rfl | rfl) <;>
        simp only [S, Set.mem_ofPred_eq, upperL1Fin3Vec_zero, upperL1Fin3Vec_one,
          upperL1Fin3Vec_two] <;> norm_num
    have hpS := convexHull_min hsub hconv hp
    exact ⟨hx01.1, hx01.2, hy01.1, hy01.2, hz01.1, hz01.2, hpS.1, hpS.2⟩
  · rintro ⟨hx0, hx1, hy0, hy1, hz0, hz1, htrans0, htrans1⟩
    let x := p (upperPairFin3Equiv.symm 0)
    let y := p (upperPairFin3Equiv.symm 1)
    let z := p (upperPairFin3Equiv.symm 2)
    have hp_eq : p = upperL1Fin3Vec x y z := by
      ext e; rcases e with ⟨⟨r, s⟩, hrs⟩
      fin_cases r <;> fin_cases s <;>
        first | exact absurd hrs (by decide) |
          simp [x, y, z, upperL1Fin3Vec_def, upperPairFin3Equiv]
    rw [hp_eq]
    by_cases hxz : x + z ≤ 1
    · exact mem_linearOrderingPolytope_three_of_sum_le_one hx0 hy0 hz0 (by linarith) hxz
    · have hxz' : (1 - x) + (1 - z) ≤ 1 := by linarith
      have hrefl := mem_linearOrderingPolytope_three_of_sum_le_one (x := 1 - x) (y := 1 - y)
        (z := 1 - z) (by linarith) (by linarith) (by linarith) (by linarith) hxz'
      rw [linearOrderingPolytope_def] at hrefl ⊢
      let reflMap : UpperL1Space 3 →ᵃ[ℝ] UpperL1Space 3 :=
        { toFun := fun q ↦ upperL1Fin3Vec 1 1 1 - q
          linear := -LinearMap.id
          map_vadd' := fun v q ↦ by simp [vadd_eq_add]; abel }
      have hrefl_vec : ∀ a b c : ℝ,
          reflMap (upperL1Fin3Vec a b c) = upperL1Fin3Vec (1 - a) (1 - b) (1 - c) := by
        intro a b c; ext e; rcases e with ⟨⟨r, s⟩, hrs⟩
        fin_cases r <;> fin_cases s <;>
          first | exact absurd hrs (by decide) |
            simp [reflMap, upperL1Fin3Vec_def, upperPairFin3Equiv]
      have himg : reflMap '' linearOrderingVertices 3 ⊆ linearOrderingVertices 3 := by
        rintro _ ⟨v, hv, rfl⟩
        rw [mem_linearOrderingVertices_three_iff] at hv ⊢
        rcases hv with (rfl | rfl | rfl | rfl | rfl | rfl) <;> rw [hrefl_vec] <;> norm_num
      have hsub_hull : reflMap '' convexHull ℝ (linearOrderingVertices 3) ⊆
          convexHull ℝ (linearOrderingVertices 3) := by
        calc
          reflMap '' convexHull ℝ (linearOrderingVertices 3)
            = convexHull ℝ (reflMap '' linearOrderingVertices 3) :=
              AffineMap.image_convexHull reflMap (linearOrderingVertices 3)
          _ ⊆ convexHull ℝ (linearOrderingVertices 3) := convexHull_mono himg
      have hmem_refl := hsub_hull (Set.mem_image_of_mem reflMap hrefl)
      have heq_refl : reflMap (upperL1Fin3Vec (1 - x) (1 - y) (1 - z)) = upperL1Fin3Vec x y z := by
        rw [hrefl_vec]; ring_nf
      rwa [heq_refl] at hmem_refl

end ThreeItemPolytope

/-! ### Dual certificate helper for 3-item $\ell_1$ lower bounds -/

section DualCertificate

private lemma dual_l1_lower_bound {g : ℕ} {x : Fin g → UpperL1Space 3} {ω : Fin g → ℝ}
    (hω : IsSimplexWeight ω) {cx cy cz s₁ s₂ s₃ b : ℝ}
    (hs₁ : |s₁| ≤ 1) (hs₂ : |s₂| ≤ 1) (hs₃ : |s₃| ≤ 1)
    (hcert : ∀ i : Fin g,
      b ≤ s₁ * (x i (upperPairFin3Equiv.symm 0) - cx) +
          s₂ * (x i (upperPairFin3Equiv.symm 1) - cy) +
          s₃ * (x i (upperPairFin3Equiv.symm 2) - cz)) :
    b ≤ ‖(∑ i : Fin g, ω i • x i) - upperL1Fin3Vec cx cy cz‖ := by
  rw [upperL1Fin3_norm_sub_eq]
  have hmul_le : ∀ s d : ℝ, |s| ≤ 1 → s * d ≤ |d| := fun s d hs ↦
    (le_abs_self (s * d)).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg d) hs)
  have heval : ∀ k : UpperPair 3,
      (∑ i : Fin g, ω i • x i) k = ∑ i : Fin g, ω i * x i k := fun k ↦ by
    induction (Finset.univ : Finset (Fin g)) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, ih, PiLp.smul_apply, smul_eq_mul]
  have h0 := hmul_le s₁ ((∑ i : Fin g, ω i • x i) (upperPairFin3Equiv.symm 0) - cx) hs₁
  have h1 := hmul_le s₂ ((∑ i : Fin g, ω i • x i) (upperPairFin3Equiv.symm 1) - cy) hs₂
  have h2 := hmul_le s₃ ((∑ i : Fin g, ω i • x i) (upperPairFin3Equiv.symm 2) - cz) hs₃
  have hpart : ∀ k : UpperPair 3, ∀ c s : ℝ,
      s * ((∑ i : Fin g, ω i * x i k) - c) = ∑ i : Fin g, ω i * (s * (x i k - c)) := by
    intro k c s
    calc
      s * ((∑ i : Fin g, ω i * x i k) - c)
        = (∑ i : Fin g, s * (ω i * x i k)) - s * c := by rw [mul_sub, Finset.mul_sum]
      _ = (∑ i : Fin g, ω i * (s * x i k)) - (∑ i : Fin g, ω i) * (s * c) := by
          rw [hω.sum_eq_one, one_mul]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin g, ω i * (s * (x i k - c)) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hcomb :
      s₁ * ((∑ i : Fin g, ω i • x i) (upperPairFin3Equiv.symm 0) - cx) +
      s₂ * ((∑ i : Fin g, ω i • x i) (upperPairFin3Equiv.symm 1) - cy) +
      s₃ * ((∑ i : Fin g, ω i • x i) (upperPairFin3Equiv.symm 2) - cz) =
        ∑ i : Fin g, ω i *
          (s₁ * (x i (upperPairFin3Equiv.symm 0) - cx) +
           s₂ * (x i (upperPairFin3Equiv.symm 1) - cy) +
           s₃ * (x i (upperPairFin3Equiv.symm 2) - cz)) := by
    rw [heval, heval, heval, hpart (upperPairFin3Equiv.symm 0) cx s₁,
      hpart (upperPairFin3Equiv.symm 1) cy s₂, hpart (upperPairFin3Equiv.symm 2) cz s₃,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum_b : b ≤ ∑ i : Fin g, ω i *
      (s₁ * (x i (upperPairFin3Equiv.symm 0) - cx) +
       s₂ * (x i (upperPairFin3Equiv.symm 1) - cy) +
       s₃ * (x i (upperPairFin3Equiv.symm 2) - cz)) := by
    calc
      b = (∑ i : Fin g, ω i) * b := by rw [hω.sum_eq_one, one_mul]
      _ = ∑ i : Fin g, ω i * b := Finset.sum_mul _ _ _
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcert i) (hω.nonneg i)
  linarith

end DualCertificate

/-! ### First concrete 3-item geometric example (interior target) -/

section GeomExample1

/-- Normalized preference matrix for the interior-point 3-item geometric example, with upper
vector `(0.7, 0.8, 0.4)`. -/
noncomputable def geomExample1Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r s ↦
    if r = 0 ∧ s = 1 then 7 / 10 else if r = 1 ∧ s = 0 then 3 / 10
    else if r = 0 ∧ s = 2 then 4 / 5 else if r = 2 ∧ s = 0 then 1 / 5
    else if r = 1 ∧ s = 2 then 2 / 5 else if r = 2 ∧ s = 1 then 3 / 5 else 0

/-- `geomExample1Matrix` is a normalized preference matrix. -/
theorem isNormalizedPrefMatrix_geomExample1Matrix :
    IsNormalizedPrefMatrix geomExample1Matrix := by
  refine ⟨fun r s hrs ↦ ?_, fun r s hrs ↦ ?_⟩ <;>
    fin_cases r <;> fin_cases s <;> simp_all [geomExample1Matrix] <;> norm_num

lemma prefUpperVec_geomExample1Matrix_eq :
    prefUpperVec geomExample1Matrix = upperL1Fin3Vec (7 / 10) (4 / 5) (2 / 5) := by
  ext e; rcases e with ⟨⟨r, s⟩, hrs⟩
  fin_cases r <;> fin_cases s <;>
    first | exact absurd hrs (by decide) |
      simp [prefUpperVec_apply, geomExample1Matrix, upperL1Fin3Vec_def, upperPairFin3Equiv]

/-- In the first 3-item example, the empirical upper-triangular vector lies in the interior of
$\mathcal{P}$. -/
theorem prefUpperVec_geomExample1Matrix_mem_interior :
    prefUpperVec geomExample1Matrix ∈ interior (linearOrderingPolytope 3) := by
  let f0 : UpperL1Space 3 → ℝ := fun q ↦ q (upperPairFin3Equiv.symm 0)
  let f1 : UpperL1Space 3 → ℝ := fun q ↦ q (upperPairFin3Equiv.symm 1)
  let f2 : UpperL1Space 3 → ℝ := fun q ↦ q (upperPairFin3Equiv.symm 2)
  have hf0 : Continuous f0 := PiLp.continuous_apply (p := 1) _ (upperPairFin3Equiv.symm 0)
  have hf1 : Continuous f1 := PiLp.continuous_apply (p := 1) _ (upperPairFin3Equiv.symm 1)
  have hf2 : Continuous f2 := PiLp.continuous_apply (p := 1) _ (upperPairFin3Equiv.symm 2)
  let U : Set (UpperL1Space 3) :=
    {q | 0 < f0 q ∧ f0 q < 1} ∩ {q | 0 < f1 q ∧ f1 q < 1} ∩
      ({q | 0 < f2 q ∧ f2 q < 1} ∩ {q | 0 < (f0 - f1 + f2) q ∧ (f0 - f1 + f2) q < 1})
  have hlt : ∀ {f : UpperL1Space 3 → ℝ}, Continuous f → IsOpen {q | 0 < f q ∧ f q < 1} :=
    fun hf ↦ (isOpen_lt continuous_const hf).inter (isOpen_lt hf continuous_const)
  have hU_open : IsOpen U :=
    ((hlt hf0).inter (hlt hf1)).inter ((hlt hf2).inter (hlt ((hf0.sub hf1).add hf2)))
  have hU_sub : U ⊆ linearOrderingPolytope 3 := by
    rintro q ⟨⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩, ⟨⟨h2l, h2u⟩, ⟨htl, htu⟩⟩⟩
    rw [mem_linearOrderingPolytope_three_iff]
    exact ⟨h0l.le, h0u.le, h1l.le, h1u.le, h2l.le, h2u.le, htl.le, htu.le⟩
  refine mem_interior.mpr ⟨U, hU_sub, hU_open, ?_⟩
  rw [prefUpperVec_geomExample1Matrix_eq]
  simp only [U, f0, f1, f2, Set.mem_inter_iff, Set.mem_ofPred_eq, Pi.add_apply, Pi.sub_apply,
    upperL1Fin3Vec_zero, upperL1Fin3Vec_one, upperL1Fin3Vec_two]
  norm_num

/-- Optimal $\mathcal{P}_1$ vertex `(1, 1, 0)` for `geomExample1Matrix`. -/
noncomputable def geomEx1Point1 : UpperL1Space 3 := upperL1Fin3Vec 1 1 0

/-- Optimal $\mathcal{P}_2$ mixture point `(0.7, 0.7, 0.3)` for `geomExample1Matrix`. -/
noncomputable def geomEx1Point2 : UpperL1Space 3 := upperL1Fin3Vec (7 / 10) (7 / 10) (3 / 10)

/-- Optimal $\mathcal{P}_3$ mixture point `(0.8, 0.8, 0.4)` for `geomExample1Matrix`. -/
noncomputable def geomEx1Point3 : UpperL1Space 3 := upperL1Fin3Vec (4 / 5) (4 / 5) (2 / 5)

/-- Exact $\mathcal{P}_4$ mixture point `(0.7, 0.8, 0.4)` matching `geomExample1Matrix`. -/
noncomputable def geomEx1Point4 : UpperL1Space 3 := upperL1Fin3Vec (7 / 10) (4 / 5) (2 / 5)

lemma geomEx1Point1_mem_restricted : geomEx1Point1 ∈ restrictedLinearOrderingPolytope 3 1 := by
  rw [restrictedLinearOrderingPolytope_one_eq, mem_linearOrderingVertices_three_iff]
  right; left; rfl

lemma geomEx1Point2_mem_restricted : geomEx1Point2 ∈ restrictedLinearOrderingPolytope 3 2 := by
  refine ⟨![upperL1Fin3Vec 1 1 0, upperL1Fin3Vec 0 0 1], ![7 / 10, 3 / 10], ?_, ⟨?_, ?_⟩, ?_⟩
  · intro i; rw [mem_linearOrderingVertices_three_iff]; fin_cases i <;> tauto
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_two]; norm_num
  · ext e; rcases e with ⟨⟨r, s⟩, hrs⟩
    fin_cases r <;> fin_cases s <;>
      first | exact absurd hrs (by decide) |
        simp [Fin.sum_univ_two, upperL1Fin3Vec_def, upperPairFin3Equiv, geomEx1Point2]

lemma geomEx1Point3_mem_restricted : geomEx1Point3 ∈ restrictedLinearOrderingPolytope 3 3 := by
  refine ⟨![upperL1Fin3Vec 1 1 1, upperL1Fin3Vec 1 1 0, upperL1Fin3Vec 0 0 0],
    ![2 / 5, 2 / 5, 1 / 5], ?_, ⟨?_, ?_⟩, ?_⟩
  · intro i; rw [mem_linearOrderingVertices_three_iff]; fin_cases i <;> tauto
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_three]; norm_num
  · ext e; rcases e with ⟨⟨r, s⟩, hrs⟩
    fin_cases r <;> fin_cases s <;>
      first | exact absurd hrs (by decide) |
        simp [Fin.sum_univ_three, upperL1Fin3Vec_def, upperPairFin3Equiv, geomEx1Point3]
    all_goals norm_num

lemma geomEx1Point4_mem_restricted {g : ℕ} (hg : 4 ≤ g) :
    geomEx1Point4 ∈ restrictedLinearOrderingPolytope 3 g := by
  refine restrictedLinearOrderingPolytope_mono hg ?_
  refine ⟨![upperL1Fin3Vec 1 1 0, upperL1Fin3Vec 0 0 1, upperL1Fin3Vec 0 1 1,
      upperL1Fin3Vec 1 1 1], ![3 / 5, 1 / 5, 1 / 10, 1 / 10], ?_, ⟨?_, ?_⟩, ?_⟩
  · intro i; rw [mem_linearOrderingVertices_three_iff]; fin_cases i <;> tauto
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_four]; norm_num
  · ext e; rcases e with ⟨⟨r, s⟩, hrs⟩
    fin_cases r <;> fin_cases s <;>
      first | exact absurd hrs (by decide) |
        (simp [Fin.sum_univ_four, upperL1Fin3Vec_def, upperPairFin3Equiv, geomEx1Point4]; norm_num)

lemma dist_geomEx1Point1 : ‖geomEx1Point1 - prefUpperVec geomExample1Matrix‖ = 9 / 10 := by
  rw [prefUpperVec_geomExample1Matrix_eq, geomEx1Point1, upperL1Fin3_norm_sub_eq]
  simp only [upperL1Fin3Vec_zero, upperL1Fin3Vec_one, upperL1Fin3Vec_two]; norm_num

lemma dist_geomEx1Point2 : ‖geomEx1Point2 - prefUpperVec geomExample1Matrix‖ = 1 / 5 := by
  rw [prefUpperVec_geomExample1Matrix_eq, geomEx1Point2, upperL1Fin3_norm_sub_eq]
  simp only [upperL1Fin3Vec_zero, upperL1Fin3Vec_one, upperL1Fin3Vec_two]; norm_num

lemma dist_geomEx1Point3 : ‖geomEx1Point3 - prefUpperVec geomExample1Matrix‖ = 1 / 10 := by
  rw [prefUpperVec_geomExample1Matrix_eq, geomEx1Point3, upperL1Fin3_norm_sub_eq]
  simp only [upperL1Fin3Vec_zero, upperL1Fin3Vec_one, upperL1Fin3Vec_two]; norm_num

lemma dist_geomEx1Point4 : ‖geomEx1Point4 - prefUpperVec geomExample1Matrix‖ = 0 := by
  rw [prefUpperVec_geomExample1Matrix_eq, geomEx1Point4, upperL1Fin3_norm_sub_eq]
  simp only [upperL1Fin3Vec_zero, upperL1Fin3Vec_one, upperL1Fin3Vec_two]; norm_num

/-- Optimal 1-group $\ell_1$ distance `9 / 10` for `geomExample1Matrix`. -/
theorem upperMixtureL1Opt_one_geomExample1Matrix :
    upperMixtureL1Opt 1 geomExample1Matrix = 9 / 10 := by
  refine le_antisymm ?_ ?_
  · rw [← dist_geomEx1Point1]
    exact upperMixtureL1Opt_le_of_mem_restricted (le_refl 1) geomEx1Point1_mem_restricted
  · refine le_upperMixtureL1Opt_of_forall_mem_restricted (le_refl 1) fun p hp ↦ ?_
    rw [restrictedLinearOrderingPolytope_one_eq, mem_linearOrderingVertices_three_iff] at hp
    rw [prefUpperVec_geomExample1Matrix_eq, upperL1Fin3_norm_sub_eq]
    rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp only [upperL1Fin3Vec_zero, upperL1Fin3Vec_one, upperL1Fin3Vec_two] <;> norm_num

/-- Optimal 2-group $\ell_1$ distance `1 / 5` for `geomExample1Matrix`. -/
theorem upperMixtureL1Opt_two_geomExample1Matrix :
    upperMixtureL1Opt 2 geomExample1Matrix = 1 / 5 := by
  refine le_antisymm ?_ ?_
  · rw [← dist_geomEx1Point2]
    exact upperMixtureL1Opt_le_of_mem_restricted (by norm_num) geomEx1Point2_mem_restricted
  · refine le_upperMixtureL1Opt_of_forall_mem_restricted (by norm_num) fun p hp ↦ ?_
    rcases hp with ⟨x, ω, hx, hω, rfl⟩
    rw [prefUpperVec_geomExample1Matrix_eq]
    by_cases h1 : ∀ i : Fin 2, x i (upperPairFin3Equiv.symm 1) = 1
    · refine dual_l1_lower_bound hω (s₁ := 0) (s₂ := 1) (s₃ := 0)
        (by norm_num) (by norm_num) (by norm_num) fun i ↦ by rw [h1 i]; norm_num
    · by_cases h12 : ∀ i : Fin 2,
          x i (upperPairFin3Equiv.symm 1) + x i (upperPairFin3Equiv.symm 2) ≤ 1
      · refine dual_l1_lower_bound hω (s₁ := 0) (s₂ := -1) (s₃ := -1)
          (by norm_num) (by norm_num) (by norm_num) fun i ↦ by linarith [h12 i]
      · refine dual_l1_lower_bound hω (s₁ := -1 / 2) (s₂ := -1) (s₃ := 1)
          (by norm_num) (by norm_num) (by norm_num) fun i ↦ ?_
        push Not at h1 h12
        obtain ⟨i₁, hi₁⟩ := h1
        obtain ⟨i₂, hi₂⟩ := h12
        have hv : ∀ j : Fin 2, x j ≠ upperL1Fin3Vec 1 1 0 := by
          intro j hj
          have hj_ne1 : j ≠ i₁ := fun heq ↦ by
            subst heq; apply hi₁; rw [hj]; simp only [upperL1Fin3Vec_one]
          have hj_ne2 : j ≠ i₂ := fun heq ↦ by
            subst heq; apply hi₂.not_ge; rw [hj]
            simp only [upperL1Fin3Vec_one, upperL1Fin3Vec_two]; norm_num
          have hi_ne : i₁ ≠ i₂ := fun heq ↦ by
            subst heq
            rcases (mem_linearOrderingVertices_three_iff _).mp (hx i₁) with
              (h | h | h | h | h | h) <;>
              rw [h] at hi₁ hi₂ <;>
              simp only [upperL1Fin3Vec_one, upperL1Fin3Vec_two] at hi₁ hi₂ <;>
              first | exact hi₁ rfl | linarith
          omega
        rcases (mem_linearOrderingVertices_three_iff _).mp (hx i) with (h | h | h | h | h | h) <;>
          first | exact absurd h (hv i) |
            (rw [h]; simp only [upperL1Fin3Vec_zero, upperL1Fin3Vec_one, upperL1Fin3Vec_two];
              norm_num)

/-- Optimal 3-group $\ell_1$ distance `1 / 10` for `geomExample1Matrix`. -/
theorem upperMixtureL1Opt_three_geomExample1Matrix :
    upperMixtureL1Opt 3 geomExample1Matrix = 1 / 10 := by
  refine le_antisymm ?_ ?_
  · rw [← dist_geomEx1Point3]
    exact upperMixtureL1Opt_le_of_mem_restricted (by norm_num) geomEx1Point3_mem_restricted
  · refine le_upperMixtureL1Opt_of_forall_mem_restricted (by norm_num) fun p hp ↦ ?_
    rcases hp with ⟨x, ω, hx, hω, rfl⟩
    rw [prefUpperVec_geomExample1Matrix_eq]
    by_cases h2 : ∀ i : Fin 3, x i ≠ upperL1Fin3Vec 1 1 0
    · refine dual_l1_lower_bound hω (s₁ := -1) (s₂ := -1) (s₃ := 1)
        (by norm_num) (by norm_num) (by norm_num) fun i ↦ ?_
      rcases (mem_linearOrderingVertices_three_iff _).mp (hx i) with (h | h | h | h | h | h) <;>
        first | exact absurd h (h2 i) |
          (rw [h]; simp only [upperL1Fin3Vec_zero, upperL1Fin3Vec_one, upperL1Fin3Vec_two];
            norm_num)
    · by_cases h1 : ∀ i : Fin 3, x i ≠ upperL1Fin3Vec 1 1 1
      · refine dual_l1_lower_bound hω (s₁ := -1) (s₂ := 0) (s₃ := -1)
          (by norm_num) (by norm_num) (by norm_num) fun i ↦ ?_
        rcases (mem_linearOrderingVertices_three_iff _).mp (hx i) with (h | h | h | h | h | h) <;>
          first | exact absurd h (h1 i) |
            (rw [h]; simp only [upperL1Fin3Vec_zero, upperL1Fin3Vec_one, upperL1Fin3Vec_two];
              norm_num)
      · by_cases h3 : ∀ i : Fin 3, x i ≠ upperL1Fin3Vec 0 1 1
        · refine dual_l1_lower_bound hω (s₁ := 1) (s₂ := -1) (s₃ := 0)
            (by norm_num) (by norm_num) (by norm_num) fun i ↦ ?_
          rcases (mem_linearOrderingVertices_three_iff _).mp (hx i) with (h | h | h | h | h | h) <;>
            first | exact absurd h (h3 i) |
              (rw [h]; simp only [upperL1Fin3Vec_zero, upperL1Fin3Vec_one, upperL1Fin3Vec_two];
                norm_num)
        · push Not at h1 h2 h3
          obtain ⟨i₁, hi₁⟩ := h1
          obtain ⟨i₂, hi₂⟩ := h2
          obtain ⟨i₃, hi₃⟩ := h3
          have hne12 : i₁ ≠ i₂ := fun heq ↦ by
            have h' := congrArg (fun q : UpperL1Space 3 ↦ q (upperPairFin3Equiv.symm 2))
              ((heq ▸ hi₁).symm.trans hi₂)
            simp only [upperL1Fin3Vec_two] at h'; norm_num at h'
          have hne13 : i₁ ≠ i₃ := fun heq ↦ by
            have h' := congrArg (fun q : UpperL1Space 3 ↦ q (upperPairFin3Equiv.symm 0))
              ((heq ▸ hi₁).symm.trans hi₃)
            simp only [upperL1Fin3Vec_zero] at h'; norm_num at h'
          have hne23 : i₂ ≠ i₃ := fun heq ↦ by
            have h' := congrArg (fun q : UpperL1Space 3 ↦ q (upperPairFin3Equiv.symm 0))
              ((heq ▸ hi₂).symm.trans hi₃)
            simp only [upperL1Fin3Vec_zero] at h'; norm_num at h'
          refine dual_l1_lower_bound hω (s₁ := 0) (s₂ := 1) (s₃ := 0)
            (by norm_num) (by norm_num) (by norm_num) fun i ↦ ?_
          have hmem : i = i₁ ∨ i = i₂ ∨ i = i₃ := by omega
          rcases hmem with rfl | rfl | rfl
          · rw [hi₁]; simp only [upperL1Fin3Vec_one]; norm_num
          · rw [hi₂]; simp only [upperL1Fin3Vec_one]; norm_num
          · rw [hi₃]; simp only [upperL1Fin3Vec_one]; norm_num

/-- Optimal `g`-group $\ell_1$ distance `0` for `geomExample1Matrix` whenever `4 ≤ g`. -/
theorem upperMixtureL1Opt_ge_four_geomExample1Matrix {g : ℕ} (hg : 4 ≤ g) :
    upperMixtureL1Opt g geomExample1Matrix = 0 := by
  refine le_antisymm ?_ ?_
  · rw [← dist_geomEx1Point4]
    exact upperMixtureL1Opt_le_of_mem_restricted (by omega) (geomEx1Point4_mem_restricted hg)
  · exact le_upperMixtureL1Opt_of_forall_mem_restricted (by omega) fun p _ ↦ norm_nonneg _

end GeomExample1

/-! ### Second concrete 3-item geometric example (outside target) -/

section GeomExample2

/-- Normalized preference matrix for the outside-polytope 3-item geometric example, with upper
vector `(0.3, 0.9, 0.2)`. -/
noncomputable def geomExample2Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r s ↦
    if r = 0 ∧ s = 1 then 3 / 10 else if r = 1 ∧ s = 0 then 7 / 10
    else if r = 0 ∧ s = 2 then 9 / 10 else if r = 2 ∧ s = 0 then 1 / 10
    else if r = 1 ∧ s = 2 then 1 / 5 else if r = 2 ∧ s = 1 then 4 / 5 else 0

/-- `geomExample2Matrix` is a normalized preference matrix. -/
theorem isNormalizedPrefMatrix_geomExample2Matrix :
    IsNormalizedPrefMatrix geomExample2Matrix := by
  refine ⟨fun r s hrs ↦ ?_, fun r s hrs ↦ ?_⟩ <;>
    fin_cases r <;> fin_cases s <;> simp_all [geomExample2Matrix] <;> norm_num

lemma prefUpperVec_geomExample2Matrix_eq :
    prefUpperVec geomExample2Matrix = upperL1Fin3Vec (3 / 10) (9 / 10) (1 / 5) := by
  ext e; rcases e with ⟨⟨r, s⟩, hrs⟩
  fin_cases r <;> fin_cases s <;>
    first | exact absurd hrs (by decide) |
      simp [prefUpperVec_apply, geomExample2Matrix, upperL1Fin3Vec_def, upperPairFin3Equiv]

/-- In the second 3-item example, `prefUpperVec geomExample2Matrix` lies outside $\mathcal{P}$. -/
theorem prefUpperVec_geomExample2Matrix_notMem_polytope :
    prefUpperVec geomExample2Matrix ∉ linearOrderingPolytope 3 := by
  rw [prefUpperVec_geomExample2Matrix_eq, mem_linearOrderingPolytope_three_iff]
  simp only [upperL1Fin3Vec_zero, upperL1Fin3Vec_one, upperL1Fin3Vec_two]
  intro h; linarith [h.2.2.2.2.2.2.1]

/-- Consequently, `prefUpperVec geomExample2Matrix` lies outside
`interior (linearOrderingPolytope 3)`. -/
theorem prefUpperVec_geomExample2Matrix_notMem_interior :
    prefUpperVec geomExample2Matrix ∉ interior (linearOrderingPolytope 3) :=
  fun h ↦ prefUpperVec_geomExample2Matrix_notMem_polytope (interior_subset h)

/-- Every point `p ∈ linearOrderingPolytope 3` has $\ell_1$ distance at least `2 / 5` from
`prefUpperVec geomExample2Matrix`. -/
theorem geomExample2_polytope_lower_bound (p : UpperL1Space 3)
    (hp : p ∈ linearOrderingPolytope 3) :
    (2 / 5 : ℝ) ≤ ‖p - prefUpperVec geomExample2Matrix‖ := by
  rw [mem_linearOrderingPolytope_three_iff] at hp
  rw [prefUpperVec_geomExample2Matrix_eq, upperL1Fin3_norm_sub_eq]
  have hx := le_abs_self (p (upperPairFin3Equiv.symm 0) - 3 / 10)
  have hy := neg_le_abs (p (upperPairFin3Equiv.symm 1) - 9 / 10)
  have hz := le_abs_self (p (upperPairFin3Equiv.symm 2) - 1 / 5)
  linarith [hp.2.2.2.2.2.2.1]

/-- Optimal $\mathcal{P}_1$ vertex `(1, 1, 0)` for `geomExample2Matrix`. -/
noncomputable def geomEx2Point1 : UpperL1Space 3 := upperL1Fin3Vec 1 1 0

/-- Optimal $\mathcal{P}_2$ mixture point `(0.5, 1, 0.5)` for `geomExample2Matrix`. -/
noncomputable def geomEx2Point2 : UpperL1Space 3 := upperL1Fin3Vec (1 / 2) 1 (1 / 2)

/-- Optimal $\mathcal{P}_3$ boundary projection `(0.3, 0.6, 0.3)` for `geomExample2Matrix`. -/
noncomputable def geomEx2Point3 : UpperL1Space 3 := upperL1Fin3Vec (3 / 10) (3 / 5) (3 / 10)

lemma geomEx2Point1_mem_restricted : geomEx2Point1 ∈ restrictedLinearOrderingPolytope 3 1 := by
  rw [restrictedLinearOrderingPolytope_one_eq, mem_linearOrderingVertices_three_iff]
  right; left; rfl

lemma geomEx2Point2_mem_restricted : geomEx2Point2 ∈ restrictedLinearOrderingPolytope 3 2 := by
  refine ⟨![upperL1Fin3Vec 1 1 0, upperL1Fin3Vec 0 1 1], ![1 / 2, 1 / 2], ?_, ⟨?_, ?_⟩, ?_⟩
  · intro i; rw [mem_linearOrderingVertices_three_iff]; fin_cases i <;> tauto
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_two]; norm_num
  · ext e; rcases e with ⟨⟨r, s⟩, hrs⟩
    fin_cases r <;> fin_cases s <;>
      first | exact absurd hrs (by decide) |
        simp [Fin.sum_univ_two, upperL1Fin3Vec_def, upperPairFin3Equiv, geomEx2Point2]
    norm_num

lemma geomEx2Point3_mem_restricted {g : ℕ} (hg : 3 ≤ g) :
    geomEx2Point3 ∈ restrictedLinearOrderingPolytope 3 g := by
  refine restrictedLinearOrderingPolytope_mono hg ?_
  refine ⟨![upperL1Fin3Vec 0 0 0, upperL1Fin3Vec 0 1 1, upperL1Fin3Vec 1 1 0],
    ![2 / 5, 3 / 10, 3 / 10], ?_, ⟨?_, ?_⟩, ?_⟩
  · intro i; rw [mem_linearOrderingVertices_three_iff]; fin_cases i <;> tauto
  · intro i; fin_cases i <;> norm_num
  · simp [Fin.sum_univ_three]; norm_num
  · ext e; rcases e with ⟨⟨r, s⟩, hrs⟩
    fin_cases r <;> fin_cases s <;>
      first | exact absurd hrs (by decide) |
        simp [Fin.sum_univ_three, upperL1Fin3Vec_def, upperPairFin3Equiv, geomEx2Point3]
    norm_num

lemma dist_geomEx2Point1 : ‖geomEx2Point1 - prefUpperVec geomExample2Matrix‖ = 1 := by
  rw [prefUpperVec_geomExample2Matrix_eq, geomEx2Point1, upperL1Fin3_norm_sub_eq]
  simp only [upperL1Fin3Vec_zero, upperL1Fin3Vec_one, upperL1Fin3Vec_two]; norm_num

lemma dist_geomEx2Point2 : ‖geomEx2Point2 - prefUpperVec geomExample2Matrix‖ = 3 / 5 := by
  rw [prefUpperVec_geomExample2Matrix_eq, geomEx2Point2, upperL1Fin3_norm_sub_eq]
  simp only [upperL1Fin3Vec_zero, upperL1Fin3Vec_one, upperL1Fin3Vec_two]; norm_num

lemma dist_geomEx2Point3 : ‖geomEx2Point3 - prefUpperVec geomExample2Matrix‖ = 2 / 5 := by
  rw [prefUpperVec_geomExample2Matrix_eq, geomEx2Point3, upperL1Fin3_norm_sub_eq]
  simp only [upperL1Fin3Vec_zero, upperL1Fin3Vec_one, upperL1Fin3Vec_two]; norm_num

/-- Optimal 1-group $\ell_1$ distance `1` for `geomExample2Matrix`. -/
theorem upperMixtureL1Opt_one_geomExample2Matrix :
    upperMixtureL1Opt 1 geomExample2Matrix = 1 := by
  refine le_antisymm ?_ ?_
  · rw [← dist_geomEx2Point1]
    exact upperMixtureL1Opt_le_of_mem_restricted (le_refl 1) geomEx2Point1_mem_restricted
  · refine le_upperMixtureL1Opt_of_forall_mem_restricted (le_refl 1) fun p hp ↦ ?_
    rw [restrictedLinearOrderingPolytope_one_eq, mem_linearOrderingVertices_three_iff] at hp
    rw [prefUpperVec_geomExample2Matrix_eq, upperL1Fin3_norm_sub_eq]
    rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) <;>
      simp only [upperL1Fin3Vec_zero, upperL1Fin3Vec_one, upperL1Fin3Vec_two] <;> norm_num

/-- Optimal 2-group $\ell_1$ distance `3 / 5` for `geomExample2Matrix`. -/
theorem upperMixtureL1Opt_two_geomExample2Matrix :
    upperMixtureL1Opt 2 geomExample2Matrix = 3 / 5 := by
  refine le_antisymm ?_ ?_
  · rw [← dist_geomEx2Point2]
    exact upperMixtureL1Opt_le_of_mem_restricted (by norm_num) geomEx2Point2_mem_restricted
  · refine le_upperMixtureL1Opt_of_forall_mem_restricted (by norm_num) fun p hp ↦ ?_
    rcases hp with ⟨x, ω, hx, hω, rfl⟩
    rw [prefUpperVec_geomExample2Matrix_eq]
    by_cases h2 : ∀ i : Fin 2, x i ≠ upperL1Fin3Vec 1 1 0
    · refine dual_l1_lower_bound hω (s₁ := 0) (s₂ := -1) (s₃ := 1)
        (by norm_num) (by norm_num) (by norm_num) fun i ↦ ?_
      rcases (mem_linearOrderingVertices_three_iff _).mp (hx i) with (h | h | h | h | h | h) <;>
        first | exact absurd h (h2 i) |
          (rw [h]; simp only [upperL1Fin3Vec_zero, upperL1Fin3Vec_one, upperL1Fin3Vec_two];
            norm_num)
    · by_cases h3 : ∀ i : Fin 2, x i ≠ upperL1Fin3Vec 0 1 1
      · refine dual_l1_lower_bound hω (s₁ := 1) (s₂ := -1) (s₃ := 0)
          (by norm_num) (by norm_num) (by norm_num) fun i ↦ ?_
        rcases (mem_linearOrderingVertices_three_iff _).mp (hx i) with (h | h | h | h | h | h) <;>
          first | exact absurd h (h3 i) |
            (rw [h]; simp only [upperL1Fin3Vec_zero, upperL1Fin3Vec_one, upperL1Fin3Vec_two];
              norm_num)
      · push Not at h2 h3
        obtain ⟨i₂, hi₂⟩ := h2
        obtain ⟨i₃, hi₃⟩ := h3
        have hne23 : i₂ ≠ i₃ := fun heq ↦ by
          have h' := congrArg (fun q : UpperL1Space 3 ↦ q (upperPairFin3Equiv.symm 0))
            ((heq ▸ hi₂).symm.trans hi₃)
          simp only [upperL1Fin3Vec_zero] at h'; norm_num at h'
        refine dual_l1_lower_bound hω (s₁ := 1) (s₂ := 1) (s₃ := 1)
          (by norm_num) (by norm_num) (by norm_num) fun i ↦ ?_
        have hmem : i = i₂ ∨ i = i₃ := by omega
        rcases hmem with rfl | rfl
        · rw [hi₂]; simp only [upperL1Fin3Vec_zero, upperL1Fin3Vec_one, upperL1Fin3Vec_two]
          norm_num
        · rw [hi₃]; simp only [upperL1Fin3Vec_zero, upperL1Fin3Vec_one, upperL1Fin3Vec_two]
          norm_num

/-- Optimal `g`-group $\ell_1$ distance `2 / 5` for `geomExample2Matrix` whenever `3 ≤ g`. -/
theorem upperMixtureL1Opt_ge_three_geomExample2Matrix {g : ℕ} (hg : 3 ≤ g) :
    upperMixtureL1Opt g geomExample2Matrix = 2 / 5 := by
  refine le_antisymm ?_ ?_
  · rw [← dist_geomEx2Point3]
    exact upperMixtureL1Opt_le_of_mem_restricted (by omega) (geomEx2Point3_mem_restricted hg)
  · exact le_upperMixtureL1Opt_of_forall_mem_restricted (by omega) fun p hp ↦
      geomExample2_polytope_lower_bound p
        (restrictedLinearOrderingPolytope_subset_linearOrderingPolytope 3 g hp)

/-- Minimum $\ell_1$ distance `2 / 5` from `prefUpperVec geomExample2Matrix` to the full polytope
$\mathcal{P}$. -/
theorem geomExample2_polytope_sInf :
    sInf ((fun p : UpperL1Space 3 ↦ ‖p - prefUpperVec geomExample2Matrix‖) ''
      linearOrderingPolytope 3) = 2 / 5 := by
  have hchoose : Nat.choose 3 2 ≤ 3 := by decide
  rw [← upperMixtureL1Opt_eq_sInf_linearOrderingPolytope_of_notMem_interior hchoose
    prefUpperVec_geomExample2Matrix_notMem_interior]
  exact upperMixtureL1Opt_ge_three_geomExample2Matrix (le_refl 3)

end GeomExample2

end Papers.arxiv_2605_14596
