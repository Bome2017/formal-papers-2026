module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Hofmann, Thomas F. Eibert,
   Francesco P. Andriulli, and Simon B. Adrian, "An Explicit Higher-Order Dual Basis for a
   Multiplicatively Calderón Preconditioned Electric Field Integral Equation",
   arXiv:2607.08848 (v1), https://arxiv.org/abs/2607.08848v1. Original paper copyright (c) 2026
   the authors, retained under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/);
   legal code and Section 5 disclaimer of warranties (work provided without warranties):
   https://creativecommons.org/licenses/by/4.0/legalcode. Modifications: mathematical
   statements, constructions, and proofs formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2607_08848.DualBasis

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Multi-Patch Closed-Surface Dual Basis, Lowest-Order RWG/BC Reduction, and Benchmarks

Formalizes Section III.B.1 (Closed Surfaces Cases a, b, c and corner weights
`\eqref{dualCorner}`) and Section III.D lowest-order (`p_u = p_v = 1`) reduction to
quadrilateral RWG/rooftop and Buffa–Christiansen (BC) functions of Hofmann, Eibert, Andriulli, and
Adrian (`arXiv:2607.08848v1`):

1. **Closed-surface multi-patch interface and corner dual basis**:
   - **Case a (`interfaceNormalDualPatch0`, `interfaceNormalDualPatch1`)**: normal trace continuity
     across shared patch interfaces (`interfaceNormalDual_trace_eq`) and `+1 + (-1) = 0` net-charge
     cancellation (`interfaceNormalDual_net_charge_eq_zero`).
   - **Case b (`interfaceTangentialDualPatch0`, `interfaceTangentialDualPatch1`)**: zero per-patch
     net charge (`interfaceTangentialDual_net_charge_eq_zero`) and total tangential flux
     preservation (`interfaceTangentialDual_total_flux_eq`).
   - **Case c (`cornerWeight`, `cornerDualSectorBasis`, `cornerDualSectorBasisDiv`)**: corner
     weights $\alpha_{\mathrm{c},i} = 1 - 2i / N_{\mathrm{c}}$ (`cornerWeight_symm`,
     `sum_cornerWeight_eq_zero`, `cornerWeight_step`), exact sector-by-sector net charge
     `(2 * (Nc - 1)) / Nc` and `-2 / Nc` (`integral_cornerDualSectorBasisDiv`), and multi-patch
     corner charge balance (`cornerDualDiff_net_charge_balance`) for arbitrary valence `Nc ≥ 2` and
     polynomial degrees `pu m, pv m ≥ 1`.
2. **Lowest-order (`p_u = p_v = 1`) RWG/rooftop and Buffa–Christiansen reduction**: explicit
   piecewise-constant and rooftop formulas on `uniformOpenKnot 1 N`, shared-edge normal flux
   density `Nv - 1` (`primalBasis_one_one_uDir_shared_edge_flux`), uniform barycentric refinement
   `clippedRefinedKnot 1 N 0 = refinedUniformKnot 1 N`, and 6-rooftop BC representation
   (`openDualBasis_one_one_eq_six_rooftop_bc`).
3. **Concrete intended-domain benchmark witnesses**: quadratic `p_u = p_v = 2, N_u = N_v = 5`
   dual-basis witness (`quadratic_five_dualBasis_witness`), 3-patch cube-corner witness
   (`cube_corner_three_patch_witness`), and lowest-order RWG/BC witness
   (`lowest_order_rwg_bc_witness`).

## Main declarations

* `Papers.arxiv_2607_08848.clampedRefinedBasis`, `Papers.arxiv_2607_08848.cornerZeroIdx`
* `Papers.arxiv_2607_08848.interfaceNormalDualPatch0`,
  `Papers.arxiv_2607_08848.interfaceNormalDualPatch1`,
  `Papers.arxiv_2607_08848.interfaceNormalDual_trace_eq`,
  `Papers.arxiv_2607_08848.interfaceNormalDual_net_charge_eq_zero`
* `Papers.arxiv_2607_08848.interfaceTangentialDualPatch0`,
  `Papers.arxiv_2607_08848.interfaceTangentialDualPatch1`,
  `Papers.arxiv_2607_08848.interfaceTangentialDual_net_charge_eq_zero`,
  `Papers.arxiv_2607_08848.interfaceTangentialDual_total_flux_eq`
* `Papers.arxiv_2607_08848.cornerWeight`, `Papers.arxiv_2607_08848.sum_cornerWeight_eq_zero`,
  `Papers.arxiv_2607_08848.cornerSector`, `Papers.arxiv_2607_08848.cornerDualSectorBasis`,
  `Papers.arxiv_2607_08848.cornerDualSectorBasisDiv`,
  `Papers.arxiv_2607_08848.integral_cornerDualSectorBasisDiv`,
  `Papers.arxiv_2607_08848.cornerDualDiff_net_charge_balance`
* `Papers.arxiv_2607_08848.primalBasis_one_one_uDir_shared_edge_flux`,
  `Papers.arxiv_2607_08848.clippedRefinedKnot_one_zero_eq_refinedUniformKnot`,
  `Papers.arxiv_2607_08848.openDualBasis_one_one_eq_six_rooftop_bc`
* `Papers.arxiv_2607_08848.quadratic_five_dualBasis_witness`,
  `Papers.arxiv_2607_08848.cube_corner_three_patch_witness`,
  `Papers.arxiv_2607_08848.lowest_order_rwg_bc_witness`

## Source correspondence & errata

* `main.tex`, Section III.B.1 and Section III.D. Source discrepancies: None.
-/

@[expose] public section

open Finset Matrix MeasureTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2607_08848

/-! ### 1. Closed-Surface Multi-Patch Interface and Corner Construction -/

/-- Closed-interval clamped extension of `refinedBasis` on `[0, 1]^2`. -/
noncomputable def clampedRefinedBasis (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {NbarU NbarV : ℕ}
    (r : RefinedDof NbarU NbarV) (uv : Fin 2 → ℝ) : Fin 2 → ℝ := match r with
  | .uDir s t => ![BSpline.clampedBasis kbarU pu (NbarU - 1) s.val (uv 0) *
      BSpline.currySchoenberg kbarV (pv - 1) (t.val + 1) (uv 1), 0]
  | .vDir s t => ![0, BSpline.currySchoenberg kbarU (pu - 1) (s.val + 1) (uv 0) *
      BSpline.clampedBasis kbarV pv (NbarV - 1) t.val (uv 1)]
theorem clampedRefinedBasis_def (kbarU kbarV : ℕ → ℝ) (pu pv : ℕ) {NbarU NbarV : ℕ}
    (r : RefinedDof NbarU NbarV) (uv : Fin 2 → ℝ) :
    clampedRefinedBasis kbarU kbarV pu pv r uv = match r with
      | .uDir s t => ![BSpline.clampedBasis kbarU pu (NbarU - 1) s.val (uv 0) *
          BSpline.currySchoenberg kbarV (pv - 1) (t.val + 1) (uv 1), 0]
      | .vDir s t => ![0, BSpline.currySchoenberg kbarU (pu - 1) (s.val + 1) (uv 0) *
          BSpline.clampedBasis kbarV pv (NbarV - 1) t.val (uv 1)] := rfl

private lemma IsOpenUnitKnot.clampedBasis_zero_eval_zero {k : ℕ → ℝ} {p N : ℕ}
    (hk : IsOpenUnitKnot k p N) : BSpline.clampedBasis k p (N - 1) 0 0 = 1 := by
  have hpN : p ≤ N - 1 := by have := hk.deg_succ_le; omega
  have h01 : k p = 0 ∧ k (N - 1 + 1) = 1 := by
    rw [Nat.sub_add_cancel hk.one_le_num]; exact ⟨hk.left_clamped le_rfl, hk.right_clamped le_rfl⟩
  have hsum := BSpline.sum_clampedBasis_eq_one hk.monotone hpN
    (h01.1.symm ▸ h01.2.symm ▸ zero_lt_one) ⟨h01.1.le, h01.2 ▸ zero_le_one⟩
  rw [Finset.sum_range_succ' _ (N - 1),
    Finset.sum_eq_zero fun i _ ↦ hk.clampedBasis_eval_zero (Nat.succ_pos i)] at hsum
  linarith

private lemma IsOpenUnitKnot.clampedBasis_last_eval_one {k : ℕ → ℝ} {p N : ℕ}
    (hk : IsOpenUnitKnot k p N) : BSpline.clampedBasis k p (N - 1) (N - 1) 1 = 1 := by
  have hN := hk.one_le_num
  have h1 : (1 : ℝ) = k (N - 1 + 1) := (hk.right_clamped (j := N - 1 + 1) (by omega)).symm
  conv_lhs => rw [h1]
  rw [BSpline.clampedBasis_right (by rw [hk.left_clamped le_rfl, ← h1]; exact zero_lt_one)]; simp

/-- Zero refined-index helper for interface and corner dual basis functions (`2 ≤ N`). -/
@[simp] def cornerZeroIdx {N : ℕ} (hN : 2 ≤ N) : Fin (refinedBasisCount N) :=
  ⟨0, by rw [refinedBasisCount_def]; omega⟩

/-- **Closed-surface Case a (patch 0)**: right-boundary refined half-spline contribution
(`s = 2 * Nu - 2`) with weight `(1 / 2) * stencilWeight τ` for an interior edge normal dual basis
function at `j : Fin (Nv - 2)`. -/
noncomputable def interfaceNormalDualPatch0 (kbarU₀ kbarV : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (hNu : 2 ≤ Nu) (j : Fin (Nv - 2)) (uv : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ∑ τ : Fin 3, ((1 / 2 : ℝ) * stencilWeight τ) • clampedRefinedBasis kbarU₀ kbarV pu pv
    (.uDir (NbarU := refinedBasisCount Nu) (NbarV := refinedBasisCount Nv)
      ⟨2 * Nu - 2, by rw [refinedBasisCount_def]; omega⟩
      ⟨2 * j.val + τ.val, by have := j.isLt; rw [refinedBasisCount_def]; omega⟩) uv

/-- **Closed-surface Case a (patch 1)**: left-boundary refined half-spline contribution (`s = 0`)
with weight `(1 / 2) * stencilWeight τ` for an interior edge normal dual basis function at
`j : Fin (Nv - 2)`. -/
noncomputable def interfaceNormalDualPatch1 (kbarU₁ kbarV : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (hNu : 2 ≤ Nu) (j : Fin (Nv - 2)) (uv : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ∑ τ : Fin 3, ((1 / 2 : ℝ) * stencilWeight τ) • clampedRefinedBasis kbarU₁ kbarV pu pv
    (.uDir (NbarV := refinedBasisCount Nv) (cornerZeroIdx hNu)
      ⟨2 * j.val + τ.val, by have := j.isLt; rw [refinedBasisCount_def]; omega⟩) uv

/-- **Case a normal trace continuity**: across a shared edge gluing `u = 1` of patch 0 to
`u = 0` of patch 1 with matching normal orientation, `interfaceNormalDualPatch0` at `![1, v]`
equals `interfaceNormalDualPatch1` at `![0, v]` for every `v : ℝ`. -/
theorem interfaceNormalDual_trace_eq {kbarU₀ kbarU₁ kbarV : ℕ → ℝ} {pu pv Nu Nv : ℕ}
    (hkU₀ : IsOpenUnitKnot kbarU₀ pu (refinedBasisCount Nu))
    (hkU₁ : IsOpenUnitKnot kbarU₁ pu (refinedBasisCount Nu))
    (hNu : 2 ≤ Nu) (j : Fin (Nv - 2)) (v : ℝ) :
    interfaceNormalDualPatch0 kbarU₀ kbarV pu pv hNu j ![1, v] 0 =
      interfaceNormalDualPatch1 kbarU₁ kbarV pu pv hNu j ![0, v] 0 := by
  have hNu_bar : refinedBasisCount Nu - 1 = 2 * Nu - 2 := refinedCurryCount_eq_two_mul_sub_two Nu
  have h0 := hkU₀.clampedBasis_last_eval_one; have h1 := hkU₁.clampedBasis_zero_eval_zero
  rw [hNu_bar] at h0 h1
  simp only [interfaceNormalDualPatch0, interfaceNormalDualPatch1, cornerZeroIdx,
    Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, clampedRefinedBasis_def, Matrix.cons_val_zero, Matrix.cons_val_one, hNu_bar, h0,
    h1, one_mul]

/-- **Case a boundary charge cancellation (`+1 + (-1) = 0`)**: pairing the right-boundary
refined half-splines (`s = 2 * Nu - 2`) on patch 0 (`+1`) with the left-boundary refined
half-splines (`s = 0`) on patch 1 (`-1`) cancels total net charge across the shared interface. -/
theorem interfaceNormalDual_net_charge_eq_zero {kbarU₀ kbarU₁ kbarV : ℕ → ℝ} {pu pv Nu Nv : ℕ}
    (hkU₀ : IsOpenUnitKnot kbarU₀ pu (refinedBasisCount Nu))
    (hkU₁ : IsOpenUnitKnot kbarU₁ pu (refinedBasisCount Nu))
    (hkV : IsOpenUnitKnot kbarV pv (refinedBasisCount Nv))
    (hNu : 2 ≤ Nu) (j : Fin (Nv - 2)) :
    let q0 := ∑ τ : Fin 3, ((1 / 2 : ℝ) * stencilWeight τ) *
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, refinedBasisDiv kbarU₀ kbarV pu pv
        (.uDir (NbarU := refinedBasisCount Nu) (NbarV := refinedBasisCount Nv)
          ⟨2 * Nu - 2, by rw [refinedBasisCount_def]; omega⟩
          ⟨2 * j.val + τ.val, by have := j.isLt; rw [refinedBasisCount_def]; omega⟩) ![u, v]
    let q1 := ∑ τ : Fin 3, ((1 / 2 : ℝ) * stencilWeight τ) *
      ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, refinedBasisDiv kbarU₁ kbarV pu pv
        (.uDir (NbarV := refinedBasisCount Nv) (cornerZeroIdx hNu)
          ⟨2 * j.val + τ.val, by have := j.isLt; rw [refinedBasisCount_def]; omega⟩) ![u, v]
    q0 = 1 ∧ q1 = -1 ∧ q0 + q1 = 0 := by
  intro q0 q1
  have hNu_bar : refinedBasisCount Nu = 2 * Nu - 1 := refinedBasisCount_apply Nu
  have hs0 : 2 * Nu - 1 - 1 ≠ 0 := by omega
  have hs1 : 2 * Nu - 2 = 2 * Nu - 1 - 1 := by omega
  have hq0 : q0 = 1 := by
    simp_rw [q0, integral_refinedBasisDiv_uDir hkU₀ hkV, hNu_bar, Fin.sum_univ_three]
    simp only [hs0, hs1, ↓reduceIte]; norm_num
  have hq1 : q1 = -1 := by
    simp_rw [q1, integral_refinedBasisDiv_uDir hkU₁ hkV, cornerZeroIdx, hNu_bar, Fin.sum_univ_three]
    simp only [↓reduceIte]; norm_num
  exact ⟨hq0, hq1, by linarith⟩

/-- **Closed-surface Case b (patch 0)**: tangential-to-interface dual basis half on patch 0
(`s = 2 * Nu - 3`, weight `1/2` on each of the two transverse refined functions). -/
noncomputable def interfaceTangentialDualPatch0 (kbarU₀ kbarV : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (hNu : 2 ≤ Nu) (j : Fin (Nv - 2)) (uv : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ∑ τ : Fin 2, (1 / 2 : ℝ) • refinedBasis kbarU₀ kbarV pu pv
    (.vDir (NbarU := refinedBasisCount Nu) (NbarV := refinedBasisCount Nv)
      ⟨2 * Nu - 3, by rw [refinedBasisCount_def]; omega⟩
      ⟨2 * j.val + 1 + τ.val, by have := j.isLt; rw [refinedBasisCount_def]; omega⟩) uv

/-- **Closed-surface Case b (patch 1)**: tangential-to-interface dual basis half on patch 1
(`s = 0`, weight `1/2` on each of the two transverse refined functions). -/
noncomputable def interfaceTangentialDualPatch1 (kbarU₁ kbarV : ℕ → ℝ) (pu pv : ℕ) {Nu Nv : ℕ}
    (hNu : 2 ≤ Nu) (j : Fin (Nv - 2)) (uv : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ∑ τ : Fin 2, (1 / 2 : ℝ) • refinedBasis kbarU₁ kbarV pu pv
    (.vDir (NbarU := refinedBasisCount Nu) (NbarV := refinedBasisCount Nv)
      ⟨0, by have := refinedBasisCount_apply Nu; omega⟩
      ⟨2 * j.val + 1 + τ.val, by have := j.isLt; rw [refinedBasisCount_def]; omega⟩) uv

/-- **Case b zero per-patch charge**: splitting the `(1/2, 1, 1/2)` stencil across the two
adjacent patches yields zero net charge on patch 0 and zero net charge on patch 1. -/
theorem interfaceTangentialDual_net_charge_eq_zero {kbarU₀ kbarU₁ kbarV : ℕ → ℝ} {pu pv Nu Nv : ℕ}
    (hkU₀ : IsOpenUnitKnot kbarU₀ pu (refinedBasisCount Nu))
    (hkU₁ : IsOpenUnitKnot kbarU₁ pu (refinedBasisCount Nu))
    (hkV : IsOpenUnitKnot kbarV pv (refinedBasisCount Nv))
    (hNu : 2 ≤ Nu) (j : Fin (Nv - 2)) :
    (∑ τ : Fin 2, (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      refinedBasisDiv kbarU₀ kbarV pu pv
        (.vDir (NbarU := refinedBasisCount Nu) (NbarV := refinedBasisCount Nv)
          ⟨2 * Nu - 3, by rw [refinedBasisCount_def]; omega⟩
          ⟨2 * j.val + 1 + τ.val, by have := j.isLt; rw [refinedBasisCount_def]; omega⟩)
        ![u, v]) = 0 ∧
    (∑ τ : Fin 2, (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      refinedBasisDiv kbarU₁ kbarV pu pv
        (.vDir (NbarU := refinedBasisCount Nu) (NbarV := refinedBasisCount Nv)
          ⟨0, by have := refinedBasisCount_apply Nu; omega⟩
          ⟨2 * j.val + 1 + τ.val, by have := j.isLt; rw [refinedBasisCount_def]; omega⟩)
        ![u, v]) = 0 := by
  have hj := j.isLt; have hNv_bar : refinedBasisCount Nv = 2 * Nv - 1 := refinedBasisCount_apply Nv
  have ht0 : 2 * j.val + 1 + 0 ≠ 0 ∧ 2 * j.val + 1 + 0 ≠ 2 * Nv - 1 - 1 := ⟨by omega, by omega⟩
  have ht1 : 2 * j.val + 1 + 1 ≠ 0 ∧ 2 * j.val + 1 + 1 ≠ 2 * Nv - 1 - 1 := ⟨by omega, by omega⟩
  simp_rw [integral_refinedBasisDiv_vDir hkU₀ hkV, integral_refinedBasisDiv_vDir hkU₁ hkV]
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, hNv_bar, ht0.1, ht0.2, ht1.1, ht1.2, ↓reduceIte]; norm_num

/-- **Case b total tangential flux preservation**: the `u`-integrated tangential (`v`-directed)
flux across `v = v₀` sums to `1 * (bar_B_{2j+1}(v₀) + bar_B_{2j+2}(v₀))` across both patches. -/
theorem interfaceTangentialDual_total_flux_eq {kbarU₀ kbarU₁ kbarV : ℕ → ℝ} {pu pv Nu Nv : ℕ}
    (hkU₀ : IsOpenUnitKnot kbarU₀ pu (refinedBasisCount Nu))
    (hkU₁ : IsOpenUnitKnot kbarU₁ pu (refinedBasisCount Nu))
    (hNu : 2 ≤ Nu) (j : Fin (Nv - 2)) (v₀ : ℝ) :
    (∫ u in (0 : ℝ)..1, interfaceTangentialDualPatch0 kbarU₀ kbarV pu pv hNu j ![u, v₀] 1) +
      (∫ u in (0 : ℝ)..1, interfaceTangentialDualPatch1 kbarU₁ kbarV pu pv hNu j ![u, v₀] 1) =
      BSpline.basis kbarV pv (2 * j.val + 1) v₀ +
        BSpline.basis kbarV pv (2 * j.val + 2) v₀ := by
  have hNu_bar : refinedBasisCount Nu = 2 * Nu - 1 := refinedBasisCount_apply Nu
  have hint0 := hkU₀.integral_currySchoenberg_eq_one (i := 2 * Nu - 2) (by omega) (by omega)
  have hint1 := hkU₁.integral_currySchoenberg_eq_one (i := 1) le_rfl (by omega)
  have hint_half : ∀ {k : ℕ → ℝ} (hk : Monotone k) (m : ℕ) (c₁ c₂ : ℝ),
      (∫ u in (0 : ℝ)..1, (1 / 2 : ℝ) * (BSpline.currySchoenberg k (pu - 1) m u * c₁) +
        (1 / 2 : ℝ) * (BSpline.currySchoenberg k (pu - 1) m u * c₂)) =
      (1 / 2 : ℝ) * ((∫ u in (0 : ℝ)..1, BSpline.currySchoenberg k (pu - 1) m u) * c₁) +
        (1 / 2 : ℝ) * ((∫ u in (0 : ℝ)..1, BSpline.currySchoenberg k (pu - 1) m u) * c₂) :=
    fun hk m c₁ c₂ ↦ by
      have hi := BSpline.intervalIntegrable_currySchoenberg hk (pu - 1) m 0 1
      rw [intervalIntegral.integral_add ((hi.mul_const _).const_mul _)
          ((hi.mul_const _).const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  simp only [interfaceTangentialDualPatch0, interfaceTangentialDualPatch1, Fin.sum_univ_two,
    Fin.val_zero, Fin.val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, refinedBasis_vDir,
    primalBasisV_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    show 2 * Nu - 3 + 1 = 2 * Nu - 2 by omega, show (0 : ℕ) + 1 = 1 from rfl]
  rw [hint_half hkU₀.monotone, hint_half hkU₁.monotone, hint0, hint1]; ring

/-- Closed-surface corner weighting coefficient `\alpha_{c,i} = 1 - 2 * i / N_c`
(`\eqref{dualCorner}`) at a multi-patch corner of valence `Nc`. -/
noncomputable def cornerWeight (Nc i : ℕ) : ℝ := 1 - (2 * (i : ℝ)) / (Nc : ℝ)
@[simp, grind =] theorem cornerWeight_apply (Nc i : ℕ) :
    cornerWeight Nc i = 1 - (2 * (i : ℝ)) / (Nc : ℝ) := rfl

/-- Antisymmetry `cornerWeight Nc (Nc - i) = -cornerWeight Nc i` for `i ≤ Nc` and `Nc ≠ 0`. -/
theorem cornerWeight_symm {Nc i : ℕ} (hNc : Nc ≠ 0) (hi : i ≤ Nc) :
    cornerWeight Nc (Nc - i) = -cornerWeight Nc i := by
  have hNc_ne : (Nc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNc
  rw [cornerWeight_apply, cornerWeight_apply, Nat.cast_sub hi]; field_simp [hNc_ne]; ring

/-- Zero sum `∑ i ∈ Finset.Icc 1 (Nc - 1), cornerWeight Nc i = 0` of corner weights around an
interior multi-patch corner (`\eqref{dualCorner}`). -/
theorem sum_cornerWeight_eq_zero (Nc : ℕ) :
    ∑ i ∈ Finset.Icc 1 (Nc - 1), cornerWeight Nc i = 0 := by
  rcases Nat.eq_zero_or_pos Nc with rfl | hNc
  · simp
  · have hNc_ne : (Nc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNc.ne'
    have hsum_id : ∀ m : ℕ, ∑ i ∈ Finset.Icc 1 m, (i : ℝ) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
          rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
              ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
            Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]; push_cast; ring
    simp_rw [cornerWeight_apply]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_one, ← Finset.sum_div, ← Finset.mul_sum, hsum_id, Nat.cast_sub hNc, Nat.cast_one]
    field_simp [hNc_ne]; ring

/-- Constant adjacent step `cornerWeight Nc (i - 1) - cornerWeight Nc i = 2 / (Nc : ℝ)` for
`1 ≤ i` and `Nc ≠ 0`. -/
theorem cornerWeight_step {Nc i : ℕ} (hNc : Nc ≠ 0) (hi : 1 ≤ i) :
    cornerWeight Nc (i - 1) - cornerWeight Nc i = 2 / (Nc : ℝ) := by
  have hNc_ne : (Nc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNc
  rw [cornerWeight_apply, cornerWeight_apply, Nat.cast_sub hi, Nat.cast_one]
  field_simp [hNc_ne]; ring

/-- Sector index `(k + d) % Nc` around a multi-patch corner of valence `Nc`. -/
def cornerSector (Nc : ℕ) (k d : ℕ) (hNc : 0 < Nc) : Fin Nc :=
  ⟨(k + d) % Nc, Nat.mod_lt _ hNc⟩

private lemma cornerSector_inj {Nc : ℕ} (hNc : 0 < Nc) (k : ℕ) {d₁ d₂ : ℕ}
    (hd₁ : d₁ < Nc) (hd₂ : d₂ < Nc)
    (heq : cornerSector Nc k d₁ hNc = cornerSector Nc k d₂ hNc) : d₁ = d₂ := by
  have hmod : (k + d₁) % Nc = (k + d₂) % Nc := congrArg Fin.val heq
  have h1 := Nat.div_add_mod (k + d₁) Nc; have h2 := Nat.div_add_mod (k + d₂) Nc
  have hq : (k + d₁) / Nc = (k + d₂) / Nc := by nlinarith
  rw [hq] at h1; omega

/-- Sector restriction on `[0, 1]^2` of the `k`-th corner dual basis function (`k : Fin Nc`) in
sector `m : Fin Nc` around a multi-patch corner of valence `Nc ≥ 2` and degrees `pu m, pv m`. -/
noncomputable def cornerDualSectorBasis {Nc : ℕ} (hNc : 2 ≤ Nc)
    (kbarU kbarV : Fin Nc → ℕ → ℝ) (pu pv Nu Nv : Fin Nc → ℕ)
    (hNu : ∀ m, 2 ≤ Nu m) (hNv : ∀ m, 2 ≤ Nv m) (k m : Fin Nc) (uv : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (if m = k then (1 : ℝ) else cornerWeight Nc ((m.val + Nc - k.val) % Nc)) •
    refinedBasis (kbarU m) (kbarV m) (pu m) (pv m)
      (.vDir (cornerZeroIdx (N := Nu m) (hNu m))
        (⟨0, by have := hNv m; rw [refinedBasisCount_def]; omega⟩ :
          Fin (refinedBasisCount (Nv m)))) uv -
    (if cornerSector Nc m.val 1 (by omega) = k then (1 : ℝ)
      else cornerWeight Nc (((m.val + 1) % Nc + Nc - k.val) % Nc)) •
    refinedBasis (kbarU m) (kbarV m) (pu m) (pv m)
      (.uDir (⟨0, by have := hNu m; rw [refinedBasisCount_def]; omega⟩ :
          Fin (refinedBasisCount (Nu m)))
        (cornerZeroIdx (N := Nv m) (hNv m))) uv

/-- Piecewise-polynomial parametric divergence of `cornerDualSectorBasis` in sector `m : Fin Nc`. -/
noncomputable def cornerDualSectorBasisDiv {Nc : ℕ} (hNc : 2 ≤ Nc)
    (kbarU kbarV : Fin Nc → ℕ → ℝ) (pu pv Nu Nv : Fin Nc → ℕ)
    (hNu : ∀ m, 2 ≤ Nu m) (hNv : ∀ m, 2 ≤ Nv m) (k m : Fin Nc) (uv : Fin 2 → ℝ) : ℝ :=
  (if m = k then (1 : ℝ) else cornerWeight Nc ((m.val + Nc - k.val) % Nc)) *
    refinedBasisDiv (kbarU m) (kbarV m) (pu m) (pv m)
      (.vDir (cornerZeroIdx (N := Nu m) (hNu m))
        (⟨0, by have := hNv m; rw [refinedBasisCount_def]; omega⟩ :
          Fin (refinedBasisCount (Nv m)))) uv -
    (if cornerSector Nc m.val 1 (by omega) = k then (1 : ℝ)
      else cornerWeight Nc (((m.val + 1) % Nc + Nc - k.val) % Nc)) *
    refinedBasisDiv (kbarU m) (kbarV m) (pu m) (pv m)
      (.uDir (⟨0, by have := hNu m; rw [refinedBasisCount_def]; omega⟩ :
          Fin (refinedBasisCount (Nu m)))
        (cornerZeroIdx (N := Nv m) (hNv m))) uv

private lemma intervalIntegrable_v_refinedBasisDiv {kbarU kbarV : ℕ → ℝ}
    {pu pv NbarU NbarV : ℕ} (hkV : Monotone kbarV) (r : RefinedDof NbarU NbarV) (u : ℝ) :
    IntervalIntegrable (fun v ↦ refinedBasisDiv kbarU kbarV pu pv r ![u, v]) volume 0 1 := by
  have hi := BSpline.intervalIntegrable_currySchoenberg hkV (pv - 1)
  cases r with
  | uDir s t =>
      simp only [refinedBasisDiv_uDir, primalDivU_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact (hi _ 0 1).const_mul _
  | vDir s t =>
      simp only [refinedBasisDiv_vDir, primalDivV_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      exact ((hi _ 0 1).sub (hi _ 0 1)).const_mul _

private lemma intervalIntegrable_integral_v_refinedBasisDiv {kbarU kbarV : ℕ → ℝ}
    {pu pv NbarU NbarV : ℕ} (hkU : Monotone kbarU) (r : RefinedDof NbarU NbarV) :
    IntervalIntegrable (fun u ↦ ∫ v in (0 : ℝ)..1, refinedBasisDiv kbarU kbarV pu pv r ![u, v])
      volume 0 1 := by
  have hi := BSpline.intervalIntegrable_currySchoenberg hkU (pu - 1)
  cases r with
  | uDir s t =>
      simp only [refinedBasisDiv_uDir, primalDivU_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, intervalIntegral.integral_const_mul]
      exact ((hi _ 0 1).sub (hi _ 0 1)).mul_const _
  | vDir s t =>
      simp only [refinedBasisDiv_vDir, primalDivV_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, intervalIntegral.integral_const_mul]
      exact (hi _ 0 1).mul_const _

private lemma cornerDualSectorBasisDiv_integrable {Nc : ℕ} (hNc : 2 ≤ Nc)
    {kbarU kbarV : Fin Nc → ℕ → ℝ} {pu pv Nu Nv : Fin Nc → ℕ}
    (hkU : ∀ m, Monotone (kbarU m)) (hkV : ∀ m, Monotone (kbarV m))
    (hNu : ∀ m, 2 ≤ Nu m) (hNv : ∀ m, 2 ≤ Nv m) (k m : Fin Nc) :
    (∀ u, IntervalIntegrable
      (fun v ↦ cornerDualSectorBasisDiv hNc kbarU kbarV pu pv Nu Nv hNu hNv k m ![u, v])
      volume 0 1) ∧
    IntervalIntegrable (fun u ↦ ∫ v in (0 : ℝ)..1,
      cornerDualSectorBasisDiv hNc kbarU kbarV pu pv Nu Nv hNu hNv k m ![u, v]) volume 0 1 := by
  let c1 : ℝ := if m = k then (1 : ℝ) else cornerWeight Nc ((m.val + Nc - k.val) % Nc)
  let c2 : ℝ := if cornerSector Nc m.val 1 (by omega) = k then (1 : ℝ)
    else cornerWeight Nc (((m.val + 1) % Nc + Nc - k.val) % Nc)
  let r1 : RefinedDof (refinedBasisCount (Nu m) + 1) (refinedBasisCount (Nv m)) :=
    .vDir (cornerZeroIdx (N := Nu m) (hNu m))
      (⟨0, by have := hNv m; rw [refinedBasisCount_def]; omega⟩ :
        Fin (refinedBasisCount (Nv m)))
  let r2 : RefinedDof (refinedBasisCount (Nu m)) (refinedBasisCount (Nv m) + 1) :=
    .uDir (⟨0, by have := hNu m; rw [refinedBasisCount_def]; omega⟩ :
        Fin (refinedBasisCount (Nu m)))
      (cornerZeroIdx (N := Nv m) (hNv m))
  have hv1 (u : ℝ) := (intervalIntegrable_v_refinedBasisDiv (kbarU := kbarU m) (pu := pu m)
    (pv := pv m) (hkV m) r1 u).const_mul c1
  have hv2 (u : ℝ) := (intervalIntegrable_v_refinedBasisDiv (kbarU := kbarU m) (pu := pu m)
    (pv := pv m) (hkV m) r2 u).const_mul c2
  have hu1 := (intervalIntegrable_integral_v_refinedBasisDiv (kbarV := kbarV m) (pu := pu m)
    (pv := pv m) (hkU m) r1).const_mul c1
  have hu2 := (intervalIntegrable_integral_v_refinedBasisDiv (kbarV := kbarV m) (pu := pu m)
    (pv := pv m) (hkU m) r2).const_mul c2
  refine ⟨fun u ↦ ?_, ?_⟩
  · dsimp only [cornerDualSectorBasisDiv]
    have h := (hv1 u).sub (hv2 u)
    dsimp only [c1, c2, r1, r2] at h
    exact h
  · exact (hu1.sub hu2).congr fun u _ ↦ by
      dsimp only [cornerDualSectorBasisDiv, Pi.sub_apply]
      have hsub := intervalIntegral.integral_sub (hv1 u) (hv2 u)
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hsub
      exact hsub.symm

private lemma add_mod_sub_eq_of_lt {Nc k x : ℕ} (hk : k < Nc) (hx : x < Nc) :
    ((k + x) % Nc + Nc - k) % Nc = x := by
  rcases Nat.lt_or_ge (k + x) Nc with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt, show k + x + Nc - k = x + Nc by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hx]
  · have hmod : (k + x) % Nc = k + x - Nc := by
      nth_rw 1 [show k + x = (k + x - Nc) + Nc by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show k + x - Nc + Nc - k = x by omega, Nat.mod_eq_of_lt hx]

/-- **Exact sector-by-sector net charge of a corner dual basis function**:
for arbitrary corner valence `Nc ≥ 2` and arbitrary degrees `pu m, pv m ≥ 1`, the `k`-th corner
dual basis function has net charge `(2 * (Nc - 1)) / Nc` in its preceding sector
`cornerSector Nc k.val (Nc - 1)` and `-2 / Nc` in each of the `Nc - 1` opposite sectors
`cornerSector Nc k.val d` (`d < Nc - 1`). -/
theorem integral_cornerDualSectorBasisDiv {Nc : ℕ} (hNc : 2 ≤ Nc)
    {kbarU kbarV : Fin Nc → ℕ → ℝ} {pu pv Nu Nv : Fin Nc → ℕ}
    (hkU : ∀ m, IsOpenUnitKnot (kbarU m) (pu m) (refinedBasisCount (Nu m)))
    (hkV : ∀ m, IsOpenUnitKnot (kbarV m) (pv m) (refinedBasisCount (Nv m)))
    (hNu : ∀ m, 2 ≤ Nu m) (hNv : ∀ m, 2 ≤ Nv m) (k : Fin Nc) {d : ℕ} (hd : d < Nc) :
    (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      cornerDualSectorBasisDiv hNc kbarU kbarV pu pv Nu Nv hNu hNv k
        (cornerSector Nc k.val d (by omega)) ![u, v]) =
      if d = Nc - 1 then (2 * ((Nc - 1 : ℕ) : ℝ)) / (Nc : ℝ) else -(2 / (Nc : ℝ)) := by
  have hk := k.isLt; have hNc_ne : (Nc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let m := cornerSector Nc k.val d (by omega)
  let c1 : ℝ := if m = k then (1 : ℝ) else cornerWeight Nc ((m.val + Nc - k.val) % Nc)
  let c2 : ℝ := if cornerSector Nc m.val 1 (by omega) = k then (1 : ℝ)
    else cornerWeight Nc (((m.val + 1) % Nc + Nc - k.val) % Nc)
  let r1 : RefinedDof (refinedBasisCount (Nu m) + 1) (refinedBasisCount (Nv m)) :=
    .vDir (cornerZeroIdx (N := Nu m) (hNu m))
      (⟨0, by have := hNv m; rw [refinedBasisCount_def]; omega⟩ :
        Fin (refinedBasisCount (Nv m)))
  let r2 : RefinedDof (refinedBasisCount (Nu m)) (refinedBasisCount (Nv m) + 1) :=
    .uDir (⟨0, by have := hNu m; rw [refinedBasisCount_def]; omega⟩ :
        Fin (refinedBasisCount (Nu m)))
      (cornerZeroIdx (N := Nv m) (hNv m))
  have hv_int : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      refinedBasisDiv (kbarU m) (kbarV m) (pu m) (pv m) r1 ![u, v]) = -1 := by
    have h := integral_refinedBasisDiv_vDir (hkU m) (hkV m)
      ⟨0, by have := hNu m; rw [refinedBasisCount_apply]; omega⟩
      ⟨0, by have := hNv m; rw [refinedBasisCount_apply]; omega⟩
    simpa [r1, cornerZeroIdx] using h
  have hu_int : (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      refinedBasisDiv (kbarU m) (kbarV m) (pu m) (pv m) r2 ![u, v]) = -1 := by
    have h := integral_refinedBasisDiv_uDir (hkU m) (hkV m)
      ⟨0, by have := hNu m; rw [refinedBasisCount_apply]; omega⟩
      ⟨0, by have := hNv m; rw [refinedBasisCount_apply]; omega⟩
    simpa [r2, cornerZeroIdx] using h
  have hv1 (u : ℝ) := (intervalIntegrable_v_refinedBasisDiv (kbarU := kbarU m) (pu := pu m)
    (pv := pv m) (hkV m).monotone r1 u).const_mul c1
  have hv2 (u : ℝ) := (intervalIntegrable_v_refinedBasisDiv (kbarU := kbarU m) (pu := pu m)
    (pv := pv m) (hkV m).monotone r2 u).const_mul c2
  have hu1 := (intervalIntegrable_integral_v_refinedBasisDiv (kbarV := kbarV m) (pu := pu m)
    (pv := pv m) (hkU m).monotone r1).const_mul c1
  have hu2 := (intervalIntegrable_integral_v_refinedBasisDiv (kbarV := kbarV m) (pu := pu m)
    (pv := pv m) (hkU m).monotone r2).const_mul c2
  have h_inner (u : ℝ) :
      (∫ v in (0 : ℝ)..1,
        cornerDualSectorBasisDiv hNc kbarU kbarV pu pv Nu Nv hNu hNv k m ![u, v]) =
        c1 * (∫ v in (0 : ℝ)..1,
          refinedBasisDiv (kbarU m) (kbarV m) (pu m) (pv m) r1 ![u, v]) -
        c2 * (∫ v in (0 : ℝ)..1,
          refinedBasisDiv (kbarU m) (kbarV m) (pu m) (pv m) r2 ![u, v]) := by
    dsimp only [cornerDualSectorBasisDiv]
    have hsub := intervalIntegral.integral_sub (hv1 u) (hv2 u)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hsub
    exact hsub
  rw [intervalIntegral.integral_congr fun u _ ↦ h_inner u,
    intervalIntegral.integral_sub hu1 hu2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hv_int, hu_int]
  dsimp only [c1, c2]
  have hmk_iff : m = k ↔ d = 0 := ⟨fun h ↦ cornerSector_inj (by omega) k.val hd (by omega) (d₂ := 0)
      (h.trans (by ext; exact (Nat.mod_eq_of_lt hk).symm)),
    fun h ↦ by subst h; ext; exact Nat.mod_eq_of_lt hk⟩
  have hm1k_iff : cornerSector Nc m.val 1 (by omega) = k ↔ d = Nc - 1 := by
    have hcs : cornerSector Nc m.val 1 (by omega) = cornerSector Nc k.val (d + 1) (by omega) := by
      ext; simp [m, cornerSector, Nat.add_assoc]
    rw [hcs]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases eq_or_lt_of_le (by omega : d ≤ Nc - 1) with rfl | hlt
      · rfl
      · have := cornerSector_inj (by omega) k.val (by omega : d + 1 < Nc) (by omega) (d₂ := 0)
          (h.trans (by ext; exact (Nat.mod_eq_of_lt hk).symm))
        omega
    · subst h; ext; simp [cornerSector, show k.val + (Nc - 1 + 1) = k.val + Nc by omega,
        Nat.mod_eq_of_lt hk]
  have hmod1 : (m.val + Nc - k.val) % Nc = d := add_mod_sub_eq_of_lt hk hd
  have hmod2 : ((m.val + 1) % Nc + Nc - k.val) % Nc = (d + 1) % Nc := by
    rw [show (m.val + 1) % Nc = (k.val + (d + 1) % Nc) % Nc by
      simp [m, cornerSector, Nat.add_assoc]]
    exact add_mod_sub_eq_of_lt hk (Nat.mod_lt _ (by omega))
  simp only [hmk_iff, hm1k_iff]
  rcases eq_or_ne d 0 with rfl | hd0
  · simp only [↓reduceIte, show (0 : ℕ) ≠ Nc - 1 by omega, hmod2, Nat.zero_add,
      Nat.mod_eq_of_lt (by omega : 1 < Nc), cornerWeight_apply, Nat.cast_one]
    field_simp [hNc_ne]; ring
  · rcases eq_or_ne d (Nc - 1) with rfl | hd_last
    · simp only [hd0, ↓reduceIte, hmod1, cornerWeight_apply, Nat.cast_sub (by omega : 1 ≤ Nc),
        Nat.cast_one]; field_simp [hNc_ne]; ring
    · simp only [hd0, hd_last, ↓reduceIte, hmod1, hmod2, Nat.mod_eq_of_lt (by omega : d + 1 < Nc),
        cornerWeight_apply, Nat.cast_add, Nat.cast_one]; field_simp [hNc_ne]; ring

/-- **Corner dual charge balance and Greville-face solenoidality**: for
arbitrary valence `Nc ≥ 2` and degrees `pu m, pv m ≥ 1`, every corner dual basis function has
zero total charge around the corner (`(2 * (Nc - 1)) / Nc + (Nc - 1) * (-2 / Nc) = 0`), and the
cyclic difference of any two adjacent corner dual basis functions concentrates `-2` and `+2`
charges in their two adjacent sectors (`0` in all other `Nc - 2` sectors), summing to `0`. -/
theorem cornerDualDiff_net_charge_balance {Nc : ℕ} (hNc : 2 ≤ Nc)
    {kbarU kbarV : Fin Nc → ℕ → ℝ} {pu pv Nu Nv : Fin Nc → ℕ}
    (hkU : ∀ m, IsOpenUnitKnot (kbarU m) (pu m) (refinedBasisCount (Nu m)))
    (hkV : ∀ m, IsOpenUnitKnot (kbarV m) (pv m) (refinedBasisCount (Nv m)))
    (hNu : ∀ m, 2 ≤ Nu m) (hNv : ∀ m, 2 ≤ Nv m) (k : Fin Nc) :
    (∑ d : Fin Nc, ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      cornerDualSectorBasisDiv hNc kbarU kbarV pu pv Nu Nv hNu hNv k
        (cornerSector Nc k.val d.val (by omega)) ![u, v]) = 0 ∧
    (∀ d : Fin Nc,
      (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        (cornerDualSectorBasisDiv hNc kbarU kbarV pu pv Nu Nv hNu hNv k
            (cornerSector Nc k.val d.val (by omega)) ![u, v] -
          cornerDualSectorBasisDiv hNc kbarU kbarV pu pv Nu Nv hNu hNv
            (cornerSector Nc k.val 1 (by omega))
            (cornerSector Nc k.val d.val (by omega)) ![u, v])) =
        if d.val = 0 then -2 else if d.val = Nc - 1 then 2 else 0) := by
  have hk := k.isLt; have hNc_ne : (Nc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htot : (∑ d : Fin Nc, ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
      cornerDualSectorBasisDiv hNc kbarU kbarV pu pv Nu Nv hNu hNv k
        (cornerSector Nc k.val d.val (by omega)) ![u, v]) = 0 := by
    simp_rw [integral_cornerDualSectorBasisDiv hNc hkU hkV hNu hNv k (Fin.isLt _)]
    have heq : ∀ x : Fin Nc, (x.val = Nc - 1) ↔ x = ⟨Nc - 1, by omega⟩ :=
      fun x ↦ ⟨fun h ↦ Fin.ext h, fun h ↦ congrArg Fin.val h⟩
    have hsplit : ∀ x : Fin Nc,
        (if x.val = Nc - 1 then (2 * ((Nc - 1 : ℕ) : ℝ)) / (Nc : ℝ) else -(2 / (Nc : ℝ))) =
        (if x = ⟨Nc - 1, by omega⟩ then
          (2 * ((Nc - 1 : ℕ) : ℝ)) / (Nc : ℝ) + 2 / (Nc : ℝ) else 0) - 2 / (Nc : ℝ) := by
      intro x; simp only [heq]; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    rw [Finset.sum_ite_eq' Finset.univ (⟨Nc - 1, by omega⟩ : Fin Nc)]
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ Nc), Nat.cast_one]
    field_simp [hNc_ne]; ring
  refine ⟨htot, fun d ↦ ?_⟩
  have hd := d.isLt
  have hmod_pos : 0 < d.val → (d.val + Nc - 1) % Nc = d.val - 1 := fun hp ↦ by
    rw [show d.val + Nc - 1 = (d.val - 1) + Nc by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  have hcs : cornerSector Nc k.val d.val (by omega) =
      cornerSector Nc (cornerSector Nc k.val 1 (by omega)).val ((d.val + Nc - 1) % Nc)
        (by omega) := by
    ext; dsimp [cornerSector]
    rcases Nat.eq_zero_or_pos d.val with hd0 | hp
    · rw [hd0, Nat.zero_add, Nat.add_zero, Nat.mod_eq_of_lt (by omega : Nc - 1 < Nc),
        Nat.mod_add_mod, show k.val + 1 + (Nc - 1) = k.val + Nc by omega, Nat.add_mod_right]
    · rw [hmod_pos hp, Nat.mod_add_mod, show k.val + 1 + (d.val - 1) = k.val + d.val by omega]
  have hq_k := integral_cornerDualSectorBasisDiv hNc hkU hkV hNu hNv k hd
  have hq_k1 := integral_cornerDualSectorBasisDiv hNc hkU hkV hNu hNv
    (cornerSector Nc k.val 1 (by omega)) (d := (d.val + Nc - 1) % Nc) (Nat.mod_lt _ (by omega))
  rw [← hcs] at hq_k1
  have hint := fun k' ↦ cornerDualSectorBasisDiv_integrable hNc (pu := pu) (pv := pv)
    (fun m ↦ (hkU m).monotone) (fun m ↦ (hkV m).monotone) hNu hNv k'
    (cornerSector Nc k.val d.val (by omega))
  have hmod_last_iff : (d.val + Nc - 1) % Nc = Nc - 1 ↔ d.val = 0 :=
    ⟨fun h ↦ by
      rcases Nat.eq_zero_or_pos d.val with h0 | hp
      · exact h0
      · rw [hmod_pos hp] at h; omega,
     fun h ↦ by rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by omega : Nc - 1 < Nc)]⟩
  simp_rw [intervalIntegral.integral_sub ((hint k).1 _) ((hint _).1 _)]
  rw [intervalIntegral.integral_sub (hint k).2 (hint _).2, hq_k, hq_k1]
  simp only [hmod_last_iff]
  split_ifs with hd_last hd0
  · omega
  · rw [Nat.cast_sub (by omega : 1 ≤ Nc), Nat.cast_one]; field_simp [hNc_ne]; ring
  · rw [Nat.cast_sub (by omega : 1 ≤ Nc), Nat.cast_one]; field_simp [hNc_ne]; ring
  · ring

/-! ### 2. Lowest-Order Reduction (`p_u = p_v = 1`) to RWG / Rooftop and BC Functions -/

private lemma uniformOpenKnot_one_eq {N m : ℕ} (hN : 2 ≤ N) (hm1 : 1 ≤ m) (hm2 : m ≤ N) :
    uniformOpenKnot 1 N m = ((m - 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) :=
  @uniformOpenKnot_eq_div_on_Icc 1 N m hN ⟨hm1, by omega⟩

private lemma uniformOpenKnot_one_diff {N m : ℕ} (hN : 2 ≤ N) (hm1 : 1 ≤ m) (hm2 : m + 1 ≤ N) :
    uniformOpenKnot 1 N (m + 1) - uniformOpenKnot 1 N m = 1 / ((N - 1 : ℕ) : ℝ) := by
  have hden : ((N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [uniformOpenKnot_one_eq hN hm1 (by omega), uniformOpenKnot_one_eq hN (by omega) hm2,
    Nat.add_sub_cancel, Nat.cast_sub hm1, Nat.cast_one]; field_simp [hden]; ring

private lemma uniformOpenKnot_one_ne {N a b : ℕ} (hN : 2 ≤ N) (hab : a < b) :
    (b : ℝ) / ((N - 1 : ℕ) : ℝ) ≠ (a : ℝ) / ((N - 1 : ℕ) : ℝ) :=
  ne_of_gt (div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (Nat.cast_pos.mpr (by omega)))

/-- Explicit piecewise-constant Curry–Schoenberg spline of degree `0` on `uniformOpenKnot 1 N`
(`2 ≤ N`, `1 ≤ j ≤ N - 1`): constant height `N - 1 = 1 / (1 / (N - 1))` on
`[(j - 1) / (N - 1), j / (N - 1))` and `0` elsewhere. -/
theorem currySchoenberg_uniformOpenKnot_one_zero {N j : ℕ} (hN : 2 ≤ N) (hj1 : 1 ≤ j)
    (hj2 : j ≤ N - 1) (x : ℝ) :
    BSpline.currySchoenberg (uniformOpenKnot 1 N) 0 j x =
      if ((j - 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) ≤ x ∧ x < (j : ℝ) / ((N - 1 : ℕ) : ℝ) then
        ((N - 1 : ℕ) : ℝ)
      else 0 := by
  have hkj1 : uniformOpenKnot 1 N (j + 1) = (j : ℝ) / ((N - 1 : ℕ) : ℝ) := by
    rw [uniformOpenKnot_one_eq hN (by omega) (by omega), Nat.add_sub_cancel]
  rw [BSpline.currySchoenberg_zero_apply, uniformOpenKnot_one_diff hN hj1 (by omega),
    uniformOpenKnot_one_eq hN hj1 (by omega), hkj1,
    ite_eq_right fun h ↦ absurd h (uniformOpenKnot_one_ne hN (by omega)), one_div, inv_inv]

/-- Explicit piecewise-linear rooftop / hat function `BSpline.basis (uniformOpenKnot 1 N) 1 i x`
(`3 ≤ N`, `1 ≤ i ≤ N - 2`) on `[(i - 1) / (N - 1), (i + 1) / (N - 1))`. -/
theorem basis_uniformOpenKnot_one_one {N i : ℕ} (hN : 3 ≤ N) (hi1 : 1 ≤ i) (hi2 : i ≤ N - 2)
    (x : ℝ) :
    BSpline.basis (uniformOpenKnot 1 N) 1 i x =
      if ((i - 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) ≤ x ∧ x < (i : ℝ) / ((N - 1 : ℕ) : ℝ) then
        ((N - 1 : ℕ) : ℝ) * x - ((i - 1 : ℕ) : ℝ)
      else if (i : ℝ) / ((N - 1 : ℕ) : ℝ) ≤ x ∧ x < ((i + 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) then
        ((i + 1 : ℕ) : ℝ) - ((N - 1 : ℕ) : ℝ) * x
      else 0 := by
  have hN2 : 2 ≤ N := by omega
  have hden : ((N - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hki1 : uniformOpenKnot 1 N (i + 1) = (i : ℝ) / ((N - 1 : ℕ) : ℝ) := by
    rw [uniformOpenKnot_one_eq hN2 (by omega) (by omega), Nat.add_sub_cancel]
  have hki2 : uniformOpenKnot 1 N (i + 2) = ((i + 1 : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ) := by
    rw [uniformOpenKnot_one_eq hN2 (by omega) (by omega), show i + 2 - 1 = i + 1 by omega]
  rw [BSpline.basis_succ_apply, BSpline.basis_zero_apply, BSpline.basis_zero_apply,
    Nat.add_zero, show i + 0 + 2 = i + 2 by omega,
    uniformOpenKnot_one_diff hN2 hi1 (by omega), uniformOpenKnot_one_diff hN2 (by omega) (by omega),
    uniformOpenKnot_one_eq hN2 hi1 (by omega), hki1, hki2,
    ite_eq_right fun h ↦ absurd h (uniformOpenKnot_one_ne hN2 (by omega)),
    ite_eq_right fun h ↦ absurd h (uniformOpenKnot_one_ne hN2 (by omega))]
  split_ifs with h1 h2 h3
  · exfalso; linarith [h1.2, h2.1]
  · simp only [mul_zero, add_zero]; field_simp [hden]
  · simp only [mul_zero, zero_add]; field_simp [hden]
  · simp

/-- **Lowest-order RWG / rooftop normal flux density (Section III.D)**: for `p_u = p_v = 1`, along
the shared interior edge `u = (i + 1) / (Nu - 1)` and transverse strip
`v ∈ [j / (Nv - 1), (j + 1) / (Nv - 1))`, `primalBasis` has normal flux density
`Nv - 1 = 1 / (1 / (Nv - 1))`. -/
theorem primalBasis_one_one_uDir_shared_edge_flux {Nu Nv : ℕ} (hNu : 3 ≤ Nu) (hNv : 2 ≤ Nv)
    (i : Fin (Nu - 2)) (j : Fin (Nv - 1)) {v : ℝ}
    (hv1 : (j.val : ℝ) / ((Nv - 1 : ℕ) : ℝ) ≤ v)
    (hv2 : v < ((j.val + 1 : ℕ) : ℝ) / ((Nv - 1 : ℕ) : ℝ)) :
    primalBasis (uniformOpenKnot 1 Nu) (uniformOpenKnot 1 Nv) 1 1 (.uDir i j)
      ![((i.val + 1 : ℕ) : ℝ) / ((Nu - 1 : ℕ) : ℝ), v] = ![((Nv - 1 : ℕ) : ℝ), 0] := by
  have hi := i.isLt; have hj := j.isLt
  have hNu_ne : ((Nu - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlt : ((i.val + 1 : ℕ) : ℝ) / ((Nu - 1 : ℕ) : ℝ) <
      ((i.val + 1 + 1 : ℕ) : ℝ) / ((Nu - 1 : ℕ) : ℝ) :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have hhat : BSpline.basis (uniformOpenKnot 1 Nu) 1 (i.val + 1)
      (((i.val + 1 : ℕ) : ℝ) / ((Nu - 1 : ℕ) : ℝ)) = 1 := by
    rw [basis_uniformOpenKnot_one_one hNu (by omega) (by omega),
      ite_eq_right fun h ↦ lt_irrefl _ h.2, ite_eq_left ⟨le_rfl, hlt⟩]
    field_simp [hNu_ne]; push_cast; ring
  have hcs : BSpline.currySchoenberg (uniformOpenKnot 1 Nv) 0 (j.val + 1) v =
      ((Nv - 1 : ℕ) : ℝ) := by
    rw [currySchoenberg_uniformOpenKnot_one_zero hNv (by omega) (by omega),
      ite_eq_left (by rw [Nat.add_sub_cancel]; exact ⟨hv1, hv2⟩)]
  ext c; fin_cases c
  · simp only [Fin.zero_eta, primalBasis_uDir, primalBasisU_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Nat.sub_self, hhat, hcs, one_mul]
  · simp [primalBasis_uDir, primalBasisU_one]

/-- **Uniform barycentric refinement at `p = 1` (Section III.D)**: for `p = 1`, zero shift slope
`grevilleSlopeClosed 1 N = 0` yields `clippedRefinedKnot 1 N 0 = refinedUniformKnot 1 N`. -/
theorem clippedRefinedKnot_one_zero_eq_refinedUniformKnot (N : ℕ) :
    grevilleSlopeClosed 1 N = 0 ∧ clippedRefinedKnot 1 N 0 = refinedUniformKnot 1 N := by
  refine ⟨by simp [grevilleSlopeClosed_def], ?_⟩; ext j; simp [clippedRefinedKnot_apply]

/-- **Lowest-order Buffa–Christiansen (BC) reduction (Section III.D)**: for `p_u = p_v = 1` on the
barycentrically refined knot sequences `(refinedUniformKnot 1 Nu, refinedUniformKnot 1 Nv)`, every
interior `openDualBasis` function (`1 ≤ j ≤ Nv - 3`) is an explicit 6-rooftop linear combination
with weights `(1/2, 1, 1/2)` across two transverse refined strips. -/
theorem openDualBasis_one_one_eq_six_rooftop_bc {Nu Nv : ℕ} (i : Fin (Nu - 2)) (j : Fin (Nv - 1))
    (hj1 : 1 ≤ j.val) (hj2 : j.val + 3 ≤ Nv) (uv : Fin 2 → ℝ) :
    openDualBasis (refinedUniformKnot 1 Nu) (refinedUniformKnot 1 Nv) 1 1 (.uDir i j) uv =
      ∑ σ : Fin 2, ∑ τ : Fin 3, stencilWeight τ •
        refinedBasis (refinedUniformKnot 1 Nu) (refinedUniformKnot 1 Nv) 1 1
          (.vDir (NbarU := refinedBasisCount Nu) (NbarV := refinedBasisCount Nv)
            ⟨2 * i.val + 1 + σ.val, by have := i.isLt; rw [refinedBasisCount_def]; omega⟩
            ⟨2 * j.val + τ.val, by have := j.isLt; rw [refinedBasisCount_def]; omega⟩) uv := by
  rw [openDualBasis_uDir, openDualBasisU_def]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [openDualLongWeight_eq_dualLongWeight_of_interior hj1 hj2, dualLongWeight_two_mul_add_fin,
    refinedBasis_vDir]; congr 1; congr 1; dsimp; omega

/-! ### 3. Concrete Intended-Domain Benchmark Witnesses -/

/-- **Quadratic `p_u = p_v = 2, N_u = N_v = 5` dual-basis benchmark**: verifies 6-term support on
all `24` primal DOFs, zero net charge on interior dual DOFs, 9-loop Greville-vertex solenoidality
across all `4` interior Greville vertices, and boundary edge/corner loop solenoidality. -/
theorem quadratic_five_dualBasis_witness (kbar : ℕ → ℝ)
    (hkbar_eq : kbar = clippedRefinedKnot 2 5 (grevilleSlopeQuot 2 5)) :
    IsOpenUnitKnot kbar 2 (refinedBasisCount 5) ∧
      (∀ d : PrimalDof 5 5,
        (Finset.univ.filter (fun r ↦ dualRefinedMatrixInterior 5 5 d r ≠ 0)).card = 6) ∧
      (∀ i : Fin 3, ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        interiorDualBasisDiv (Nu := 5) (Nv := 5) kbar kbar 2 2
          (.uDir i ⟨1, by decide⟩) ![u, v] = 0) ∧
      (∀ (a b : Fin 2) (uv : Fin 2 → ℝ),
        interiorDualBasisDiv (Nu := 5) (Nv := 5) kbar kbar 2 2
            (.uDir ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩) uv -
          interiorDualBasisDiv (Nu := 5) (Nv := 5) kbar kbar 2 2
            (.uDir ⟨a.val, by omega⟩ ⟨b.val + 1, by omega⟩) uv -
          interiorDualBasisDiv (Nu := 5) (Nv := 5) kbar kbar 2 2
            (.vDir ⟨a.val + 1, by omega⟩ ⟨b.val + 1, by omega⟩) uv +
          interiorDualBasisDiv (Nu := 5) (Nv := 5) kbar kbar 2 2
            (.vDir ⟨a.val + 1, by omega⟩ ⟨b.val, by omega⟩) uv = 0) ∧
      (∀ (a : Fin 2) (uv : Fin 2 → ℝ),
        openDualBasisDiv (Nu := 5) (Nv := 5) kbar kbar 2 2
            (.uDir ⟨a.val + 1, by omega⟩ ⟨0, by decide⟩) uv -
          openDualBasisDiv (Nu := 5) (Nv := 5) kbar kbar 2 2
            (.uDir ⟨a.val, by omega⟩ ⟨0, by decide⟩) uv -
          openDualBasisDiv (Nu := 5) (Nv := 5) kbar kbar 2 2
            (.vDir ⟨a.val + 1, by omega⟩ ⟨0, by decide⟩) uv = 0) ∧
      (∀ uv : Fin 2 → ℝ,
        openDualBasisDiv (Nu := 5) (Nv := 5) kbar kbar 2 2
            (.vDir ⟨0, by decide⟩ ⟨0, by decide⟩) uv -
          openDualBasisDiv (Nu := 5) (Nv := 5) kbar kbar 2 2
            (.uDir ⟨0, by decide⟩ ⟨0, by decide⟩) uv = 0) := by
  have hkbar : IsOpenUnitKnot kbar 2 (refinedBasisCount 5) := hkbar_eq ▸
    isOpenUnitKnot_of_isSimpleOpenKnot_add (by decide)
      (isSimpleOpenKnot_clippedRefinedKnot (by decide) (by decide))
  refine ⟨hkbar, fun d ↦ card_support_dualRefinedMatrixInterior (by decide) (by decide) d,
    fun i ↦ integral_interiorDualBasisDiv_eq_zero (Nu := 5) (Nv := 5) hkbar hkbar
      (.uDir i ⟨1, by decide⟩) ⟨by decide, by decide⟩,
    interiorDualBasisDiv_greville_loop_eq_zero (Nu := 5) (Nv := 5) kbar kbar 2 2,
    fun a ↦ openDualBasisDiv_boundary_edge_loop_eq_zero (kbarU := kbar) (Nu := 5) (Nv := 5)
      hkbar (by decide) a,
    openDualBasisDiv_boundary_corner_loop_eq_zero (Nu := 5) (Nv := 5) hkbar hkbar
      (by decide) (by decide)⟩

/-- **Three-patch cube-corner benchmark (`N_c = 3`)**: verifies `\alpha_{c,1} = 1/3`,
`\alpha_{c,2} = -1/3`, zero sum, and exact net charge distribution `(-2/3, -2/3, 4/3)` summing
to `0` around the corner of a 6-patch cube. -/
theorem cube_corner_three_patch_witness :
    let kbar := uniformOpenKnot 2 (refinedBasisCount 5)
    cornerWeight 3 1 = 1 / 3 ∧ cornerWeight 3 2 = -1 / 3 ∧ cornerWeight 3 1 + cornerWeight 3 2 = 0 ∧
      (∑ d : Fin 3, ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1,
        cornerDualSectorBasisDiv (Nc := 3) (by decide) (fun _ ↦ kbar) (fun _ ↦ kbar)
          (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 5) (fun _ ↦ 5) (fun _ ↦ by decide) (fun _ ↦ by decide)
          ⟨0, by decide⟩ (cornerSector 3 0 d.val (by decide)) ![u, v]) = 0 := by
  intro kbar
  have hkbar := isOpenUnitKnot_uniformOpenKnot (p := 2) (N := refinedBasisCount 5)
    (by decide) (by decide)
  exact ⟨by norm_num, by norm_num, by norm_num,
    (cornerDualDiff_net_charge_balance (Nc := 3) (by decide) (pu := fun _ ↦ 2) (pv := fun _ ↦ 2)
      (Nu := fun _ ↦ 5) (Nv := fun _ ↦ 5) (fun _ ↦ hkbar) (fun _ ↦ hkbar)
      (fun _ ↦ by decide) (fun _ ↦ by decide) ⟨0, by decide⟩).1⟩

/-- **Lowest-order RWG / rooftop and Buffa–Christiansen benchmark (`p_u = p_v = 1`, `N_u = N_v = 3`
and `N_u = N_v = 4`)**: verifies `Fintype.card (PrimalDof 3 3) = 4`, normal flux density `2` at
`![1/2, 1/4]`, barycentric refinement `clippedRefinedKnot 1 3 0 = refinedUniformKnot 1 3`, and
solenoidality of the lowest-order BC boundary loops. -/
theorem lowest_order_rwg_bc_witness :
    Fintype.card (PrimalDof 3 3) = 4 ∧ clippedRefinedKnot 1 3 0 = refinedUniformKnot 1 3 ∧
      primalBasis (Nu := 3) (Nv := 3) (uniformOpenKnot 1 3) (uniformOpenKnot 1 3) 1 1
        (.uDir ⟨0, by decide⟩ ⟨0, by decide⟩) ![1 / 2, 1 / 4] = ![2, 0] ∧
      (∀ uv : Fin 2 → ℝ,
        openDualBasisDiv (Nu := 4) (Nv := 4) (refinedUniformKnot 1 4) (refinedUniformKnot 1 4) 1 1
            (.uDir ⟨1, by decide⟩ ⟨0, by decide⟩) uv -
          openDualBasisDiv (Nu := 4) (Nv := 4) (refinedUniformKnot 1 4) (refinedUniformKnot 1 4) 1 1
            (.uDir ⟨0, by decide⟩ ⟨0, by decide⟩) uv -
          openDualBasisDiv (Nu := 4) (Nv := 4) (refinedUniformKnot 1 4) (refinedUniformKnot 1 4) 1 1
            (.vDir ⟨1, by decide⟩ ⟨0, by decide⟩) uv = 0) ∧
      (∀ uv : Fin 2 → ℝ,
        openDualBasisDiv (Nu := 3) (Nv := 3) (refinedUniformKnot 1 3) (refinedUniformKnot 1 3) 1 1
            (.vDir ⟨0, by decide⟩ ⟨0, by decide⟩) uv -
          openDualBasisDiv (Nu := 3) (Nv := 3) (refinedUniformKnot 1 3) (refinedUniformKnot 1 3) 1 1
            (.uDir ⟨0, by decide⟩ ⟨0, by decide⟩) uv = 0) := by
  have hk {N : ℕ} (hN : 2 ≤ N) : IsOpenUnitKnot (refinedUniformKnot 1 N) 1 (refinedBasisCount N) :=
    isOpenUnitKnot_of_isSimpleOpenKnot_add (by decide)
      (by rw [refinedBasisCount_def, show 2 * N - 1 + 1 + 1 = 2 * N + 1 by omega]
          exact isSimpleOpenKnot_refinedUniformKnot hN)
  refine ⟨by simp, (clippedRefinedKnot_one_zero_eq_refinedUniformKnot 3).2, ?_,
    openDualBasisDiv_boundary_edge_loop_eq_zero (Nu := 4) (Nv := 4) (hk (by decide))
      (by decide) ⟨0, by decide⟩,
    openDualBasisDiv_boundary_corner_loop_eq_zero (hk (by decide)) (hk (by decide))
      (by decide) (by decide)⟩
  simpa using primalBasis_one_one_uDir_shared_edge_flux (Nu := 3) (Nv := 3) (by decide) (by decide)
    ⟨0, by decide⟩ ⟨0, by decide⟩ (v := 1 / 4) (by norm_num) (by norm_num)

end Papers.arxiv_2607_08848
