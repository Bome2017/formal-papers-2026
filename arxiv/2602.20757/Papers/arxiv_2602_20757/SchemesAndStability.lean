module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chetan Singh, Harish Kumar, Deepak Bhoriya,
   Dinshaw S. Balsara, "Entropy stable numerical schemes for divergence diminishing Chew,
   Goldberger & Low equations for plasma flows", arXiv:2602.20757 (v2),
   https://arxiv.org/abs/2602.20757. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20757.ECFluxes
public import Papers.arxiv_2602_20757.RusanovAndReconstruction

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Order Entropy-Stable Schemes, Isotropic Relaxation Source, and Section 5 Sign Erratum

Formalization of Section 4.3 (`\ref{thm:ES_higher_order}`, `\eqref{eq:semi-disc_ent_stab}`,
`\eqref{eq:src_mhd}`) and the semi-discrete spatial operator `\mathcal{L}_{i,j}` of Section 5
(`cas-sc-main.tex:680-740`) of Singh, Kumar, Bhoriya, and Balsara (`arXiv:2602.20757v2`) under
standard Lean axioms:

1. Higher-order entropy-stable numerical fluxes `esFluxX`/`esFluxY` (`k = 2, 3, 4`) and associated
   numerical entropy fluxes `esEntropyFluxX`/`esEntropyFluxY`, with constant-state consistency.
2. Corrected semi-discrete finite-difference operator `semiDiscreteRhs` (`\mathcal{L}_{i,j}`) and
   exact Rusanov-dissipation entropy identity `entropyVar_dot_semiDiscreteRhs_eq`.
3. General and order-specialized semi-discrete entropy stability (`semiDiscreteES_entropy_le`,
   `thm_ES_higher_order`) paired with second- and fourth-order central-difference accuracy.
4. Isotropic CGL-to-MHD relaxation source `isoSource` (`\eqref{eq:src_mhd}`) and nonpositive
   entropy production (`entropyVar_dot_isoSource_nonpos`, `semiDiscreteWithSource_entropy_le`).
5. Formal refutation (`erratum_L737_plus_Cy_false`) of the printed `+ C_y` sign at
   `cas-sc-main.tex:737` against `\eqref{eq:semi-discrete_fd}` (`cas-sc-main.tex:597`).

## Source correspondence

* `cas-sc-main.tex` (`arXiv:2602.20757v2`):
  Section 4.3 (`cas-sc-main.tex:680-716`), Eqs. `\eqref{eq:entropy_stable_flux_x}`,
  `\eqref{eq:entropy_stable_flux_y}`, Theorem `\ref{thm:ES_higher_order}`
  (`\eqref{eq:semi-disc_ent_stab}`), Eq. `\eqref{eq:src_mhd}`, and Section 5
  Eq. `\eqref{fullydiscrete}` (`cas-sc-main.tex:724-740`).
  (`erratum_L737_plus_Cy_false` refutes the `+ C_y` sign printed in `arXiv:2602.20757v1` at
  line 737, which is already corrected to `- C_y` in `arXiv:2602.20757v2`).
-/

public section

namespace Papers.arxiv_2602_20757

open NumericalAnalysis
open scoped ContDiff Matrix Topology

section EntropyStableFluxes

/-- Order-`k` entropy-stable `x`-direction numerical flux `\hat{F}^k_{x,i+1/2,j}` built from the
`(2p)`-th order LMR EC flux and Rusanov scaled entropy-variable dissipation (`L682`). -/
noncomputable def esFluxX (ch : ℝ) (k p : ℕ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) : Fin 10 → ℝ :=
  ecFlux2pX ch p U i j -
    (1 / 2 : ℝ) •
      (rusanovDiffX ch (U i j) (U (i + 1) j) *ᵥ reconEntropyJumpX k (fun l ↦ U l j) i)

theorem esFluxX_def (ch : ℝ) (k p : ℕ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    esFluxX ch k p U i j =
      ecFlux2pX ch p U i j -
        (1 / 2 : ℝ) •
          (rusanovDiffX ch (U i j) (U (i + 1) j) *ᵥ reconEntropyJumpX k (fun l ↦ U l j) i) := by
  rfl

@[simp] theorem esFluxX_apply (ch : ℝ) (k p : ℕ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ)
    (m : Fin 10) :
    esFluxX ch k p U i j m =
      ecFlux2pX ch p U i j m -
        2⁻¹ *
          (rusanovDiffX ch (U i j) (U (i + 1) j) *ᵥ reconEntropyJumpX k (fun l ↦ U l j) i) m := by
  rw [esFluxX_def]; simp [Pi.sub_apply, Pi.smul_apply]

/-- Order-`k` entropy-stable `y`-direction numerical flux `\hat{F}^k_{y,i,j+1/2}` (`L691`). -/
noncomputable def esFluxY (ch : ℝ) (k p : ℕ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) : Fin 10 → ℝ :=
  ecFlux2pY ch p U i j -
    (1 / 2 : ℝ) •
      (rusanovDiffY ch (U i j) (U i (j + 1)) *ᵥ reconEntropyJumpY k (fun l ↦ U i l) j)

theorem esFluxY_def (ch : ℝ) (k p : ℕ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    esFluxY ch k p U i j =
      ecFlux2pY ch p U i j -
        (1 / 2 : ℝ) •
          (rusanovDiffY ch (U i j) (U i (j + 1)) *ᵥ reconEntropyJumpY k (fun l ↦ U i l) j) := by
  rfl

@[simp] theorem esFluxY_apply (ch : ℝ) (k p : ℕ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ)
    (m : Fin 10) :
    esFluxY ch k p U i j m =
      ecFlux2pY ch p U i j m -
        2⁻¹ *
          (rusanovDiffY ch (U i j) (U i (j + 1)) *ᵥ reconEntropyJumpY k (fun l ↦ U i l) j) m := by
  rw [esFluxY_def]; simp [Pi.sub_apply, Pi.smul_apply]

/-- Second-order (`k = 2, p = 1`) MinMod entropy-stable `x`-flux. -/
noncomputable def esFlux2X (ch : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) : Fin 10 → ℝ :=
  esFluxX ch 2 1 U i j

theorem esFlux2X_def (ch : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    esFlux2X ch U i j = esFluxX ch 2 1 U i j := by rfl

/-- Third-order (`k = 3, p = 2`) ENO entropy-stable `x`-flux. -/
noncomputable def esFlux3X (ch : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) : Fin 10 → ℝ :=
  esFluxX ch 3 2 U i j

theorem esFlux3X_def (ch : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    esFlux3X ch U i j = esFluxX ch 3 2 U i j := by rfl

/-- Fourth-order (`k = 4, p = 2`) ENO entropy-stable `x`-flux. -/
noncomputable def esFlux4X (ch : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) : Fin 10 → ℝ :=
  esFluxX ch 4 2 U i j

theorem esFlux4X_def (ch : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    esFlux4X ch U i j = esFluxX ch 4 2 U i j := by rfl

/-- Second-order (`k = 2, p = 1`) MinMod entropy-stable `y`-flux. -/
noncomputable def esFlux2Y (ch : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) : Fin 10 → ℝ :=
  esFluxY ch 2 1 U i j

theorem esFlux2Y_def (ch : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    esFlux2Y ch U i j = esFluxY ch 2 1 U i j := by rfl

/-- Third-order (`k = 3, p = 2`) ENO entropy-stable `y`-flux. -/
noncomputable def esFlux3Y (ch : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) : Fin 10 → ℝ :=
  esFluxY ch 3 2 U i j

theorem esFlux3Y_def (ch : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    esFlux3Y ch U i j = esFluxY ch 3 2 U i j := by rfl

/-- Fourth-order (`k = 4, p = 2`) ENO entropy-stable `y`-flux. -/
noncomputable def esFlux4Y (ch : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) : Fin 10 → ℝ :=
  esFluxY ch 4 2 U i j

theorem esFlux4Y_def (ch : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    esFlux4Y ch U i j = esFluxY ch 4 2 U i j := by rfl

/-- Consistency of `esFluxX` with `fluxX` on constant positive states. -/
theorem esFluxX_const (ch : ℝ) {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p)
    {u : Fin 10 → ℝ} (hu : IsPositiveState u) (i j : ℤ) :
    esFluxX ch k p (fun _ _ ↦ u) i j = fluxX ch u := by
  rw [esFluxX_def, ecFlux2pX_const ch hp hu i j, reconEntropyJumpX_const hk u i,
    Matrix.mulVec_zero, smul_zero, sub_zero]

/-- Consistency of `esFluxY` with `fluxY` on constant positive states. -/
theorem esFluxY_const (ch : ℝ) {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p)
    {u : Fin 10 → ℝ} (hu : IsPositiveState u) (i j : ℤ) :
    esFluxY ch k p (fun _ _ ↦ u) i j = fluxY ch u := by
  rw [esFluxY_def, ecFlux2pY_const ch hp hu i j, reconEntropyJumpY_const hk u j,
    Matrix.mulVec_zero, smul_zero, sub_zero]

/-- Order-`k` numerical entropy flux `\hat{q}^k_{x,i+1/2,j}` (`L704`). -/
noncomputable def esEntropyFluxX (ch : ℝ) (k p : ℕ) (U : ℤ → ℤ → Fin 10 → ℝ)
    (i j : ℤ) : ℝ :=
  ecEntropyFlux2pX ch p U i j -
    (1 / 2 : ℝ) *
      (((1 / 2 : ℝ) • (entropyVar (U i j) + entropyVar (U (i + 1) j))) ⬝ᵥ
        (rusanovDiffX ch (U i j) (U (i + 1) j) *ᵥ reconEntropyJumpX k (fun l ↦ U l j) i))

theorem esEntropyFluxX_def (ch : ℝ) (k p : ℕ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    esEntropyFluxX ch k p U i j =
      ecEntropyFlux2pX ch p U i j -
        (1 / 2 : ℝ) *
          (((1 / 2 : ℝ) • (entropyVar (U i j) + entropyVar (U (i + 1) j))) ⬝ᵥ
            (rusanovDiffX ch (U i j) (U (i + 1) j) *ᵥ
              reconEntropyJumpX k (fun l ↦ U l j) i)) := by rfl

@[simp] theorem esEntropyFluxX_apply (ch : ℝ) (k p : ℕ) (U : ℤ → ℤ → Fin 10 → ℝ)
    (i j : ℤ) :
    esEntropyFluxX ch k p U i j =
      ecEntropyFlux2pX ch p U i j -
        2⁻¹ *
          (((1 / 2 : ℝ) • (entropyVar (U i j) + entropyVar (U (i + 1) j))) ⬝ᵥ
            (rusanovDiffX ch (U i j) (U (i + 1) j) *ᵥ
              reconEntropyJumpX k (fun l ↦ U l j) i)) := by
  rw [esEntropyFluxX_def]; simp

/-- Order-`k` numerical entropy flux `\hat{q}^k_{y,i,j+1/2}` (`L709`). -/
noncomputable def esEntropyFluxY (ch : ℝ) (k p : ℕ) (U : ℤ → ℤ → Fin 10 → ℝ)
    (i j : ℤ) : ℝ :=
  ecEntropyFlux2pY ch p U i j -
    (1 / 2 : ℝ) *
      (((1 / 2 : ℝ) • (entropyVar (U i j) + entropyVar (U i (j + 1)))) ⬝ᵥ
        (rusanovDiffY ch (U i j) (U i (j + 1)) *ᵥ reconEntropyJumpY k (fun l ↦ U i l) j))

theorem esEntropyFluxY_def (ch : ℝ) (k p : ℕ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    esEntropyFluxY ch k p U i j =
      ecEntropyFlux2pY ch p U i j -
        (1 / 2 : ℝ) *
          (((1 / 2 : ℝ) • (entropyVar (U i j) + entropyVar (U i (j + 1)))) ⬝ᵥ
            (rusanovDiffY ch (U i j) (U i (j + 1)) *ᵥ
              reconEntropyJumpY k (fun l ↦ U i l) j)) := by rfl

@[simp] theorem esEntropyFluxY_apply (ch : ℝ) (k p : ℕ) (U : ℤ → ℤ → Fin 10 → ℝ)
    (i j : ℤ) :
    esEntropyFluxY ch k p U i j =
      ecEntropyFlux2pY ch p U i j -
        2⁻¹ *
          (((1 / 2 : ℝ) • (entropyVar (U i j) + entropyVar (U i (j + 1)))) ⬝ᵥ
            (rusanovDiffY ch (U i j) (U i (j + 1)) *ᵥ
              reconEntropyJumpY k (fun l ↦ U i l) j)) := by
  rw [esEntropyFluxY_def]; simp

/-- Second-order (`k = 2, p = 1`) numerical entropy `x`-flux. -/
noncomputable def esEntropyFlux2X (ch : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) : ℝ :=
  esEntropyFluxX ch 2 1 U i j

theorem esEntropyFlux2X_def (ch : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    esEntropyFlux2X ch U i j = esEntropyFluxX ch 2 1 U i j := by rfl

/-- Third-order (`k = 3, p = 2`) numerical entropy `x`-flux. -/
noncomputable def esEntropyFlux3X (ch : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) : ℝ :=
  esEntropyFluxX ch 3 2 U i j

theorem esEntropyFlux3X_def (ch : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    esEntropyFlux3X ch U i j = esEntropyFluxX ch 3 2 U i j := by rfl

/-- Fourth-order (`k = 4, p = 2`) numerical entropy `x`-flux. -/
noncomputable def esEntropyFlux4X (ch : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) : ℝ :=
  esEntropyFluxX ch 4 2 U i j

theorem esEntropyFlux4X_def (ch : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    esEntropyFlux4X ch U i j = esEntropyFluxX ch 4 2 U i j := by rfl

/-- Second-order (`k = 2, p = 1`) numerical entropy `y`-flux. -/
noncomputable def esEntropyFlux2Y (ch : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) : ℝ :=
  esEntropyFluxY ch 2 1 U i j

theorem esEntropyFlux2Y_def (ch : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    esEntropyFlux2Y ch U i j = esEntropyFluxY ch 2 1 U i j := by rfl

/-- Third-order (`k = 3, p = 2`) numerical entropy `y`-flux. -/
noncomputable def esEntropyFlux3Y (ch : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) : ℝ :=
  esEntropyFluxY ch 3 2 U i j

theorem esEntropyFlux3Y_def (ch : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    esEntropyFlux3Y ch U i j = esEntropyFluxY ch 3 2 U i j := by rfl

/-- Fourth-order (`k = 4, p = 2`) numerical entropy `y`-flux. -/
noncomputable def esEntropyFlux4Y (ch : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) : ℝ :=
  esEntropyFluxY ch 4 2 U i j

theorem esEntropyFlux4Y_def (ch : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    esEntropyFlux4Y ch U i j = esEntropyFluxY ch 4 2 U i j := by rfl

private lemma lmr_sum_range_mul_eq_one {p : ℕ} (hp : 1 ≤ p) :
    (∑ r ∈ Finset.Icc 1 p, lmrWeight p r * (r : ℝ)) = 1 := by
  have hm1 := sum_centeredDiffWeight_mul_pow (p := p) (k := 1) (m := 1) (by omega)
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, ↓reduceIte, centeredNodes_apply] at hm1
  let f : ℕ → ℝ := fun k ↦
    if hk : k < 2 * p + 1 then centeredDiffWeight p 1 ⟨k, hk⟩ * ((k : ℝ) - (p : ℝ)) else 0
  have hcast :
      (∑ j : Fin (2 * p + 1), centeredDiffWeight p 1 j * ((j : ℝ) - (p : ℝ))) =
        ∑ k ∈ Finset.range (2 * p + 1), f k := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [f]; simp [j.isLt]
  rw [hm1] at hcast
  rw [show 2 * p + 1 = p + (p + 1) by omega, Finset.sum_range_add, Finset.sum_range_succ',
    show f (p + 0) = 0 from by dsimp [f]; simp, add_zero] at hcast
  have hleft :
      (∑ k ∈ Finset.range p, f k) =
        ∑ r ∈ Finset.Icc 1 p, (lmrWeight p r / 2) * (r : ℝ) := by
    refine Finset.sum_bij' (fun k _ ↦ p - k) (fun r _ ↦ p - r)
      (fun _ hk ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hk; omega))
      (fun _ hr ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hr; omega))
      (fun _ hk ↦ by rw [Finset.mem_range] at hk; omega)
      (fun _ hr ↦ by rw [Finset.mem_Icc] at hr; omega) (fun k hk ↦ ?_)
    rw [Finset.mem_range] at hk
    have hrev := centeredDiffWeight_rev p 1 ⟨p + (p - k), by omega⟩
    rw [show (⟨p + (p - k), by omega⟩ : Fin (2 * p + 1)).rev = ⟨k, by omega⟩ from by
      ext; simp [Fin.val_rev]; omega, pow_one] at hrev
    have hw : centeredDiffWeight p 1 ⟨k, by omega⟩ = -(lmrWeight p (p - k) / 2) := by
      rw [lmrWeight_apply]; split_ifs with h <;> [linarith; omega]
    dsimp [f]
    simp only [show k < 2 * p + 1 by omega, ↓reduceDIte, hw]
    rw [show (k : ℝ) - (p : ℝ) = -((p - k : ℕ) : ℝ) by
      rw [Nat.cast_sub hk.le]; ring]
    ring
  have hright :
      (∑ k ∈ Finset.range p, f (p + (k + 1))) =
        ∑ r ∈ Finset.Icc 1 p, (lmrWeight p r / 2) * (r : ℝ) := by
    refine Finset.sum_bij' (fun k _ ↦ k + 1) (fun r _ ↦ r - 1)
      (fun _ hk ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_range] at hk; omega))
      (fun _ hr ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hr; omega))
      (fun _ _ ↦ by omega) (fun _ hr ↦ by rw [Finset.mem_Icc] at hr; omega) (fun k hk ↦ ?_)
    rw [Finset.mem_range] at hk
    have hw : centeredDiffWeight p 1 ⟨p + (k + 1), by omega⟩ = lmrWeight p (k + 1) / 2 := by
      rw [lmrWeight_apply]; split_ifs with h <;> [ring; omega]
    dsimp [f]
    simp only [show p + (k + 1) < 2 * p + 1 by omega, ↓reduceDIte, hw]
    push_cast; ring
  rw [hleft, hright, ← Finset.sum_add_distrib] at hcast
  rw [hcast]
  refine Finset.sum_congr rfl fun r _ ↦ by ring

/-- Consistency of `ecEntropyFlux2pX` with `entropyFluxX` on constant positive states. -/
theorem ecEntropyFlux2pX_const (ch : ℝ) {p : ℕ} (hp : 1 ≤ p)
    {u : Fin 10 → ℝ} (hu : IsPositiveState u) (i j : ℤ) :
    ecEntropyFlux2pX ch p (fun _ _ ↦ u) i j = entropyFluxX u := by
  rw [ecEntropyFlux2pX_apply]
  simp_rw [ecEntropyFluxX_self ch hu, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← mul_assoc, ← Finset.sum_mul, lmr_sum_range_mul_eq_one hp, one_mul]

/-- Consistency of `ecEntropyFlux2pY` with `entropyFluxY` on constant positive states. -/
theorem ecEntropyFlux2pY_const (ch : ℝ) {p : ℕ} (hp : 1 ≤ p)
    {u : Fin 10 → ℝ} (hu : IsPositiveState u) (i j : ℤ) :
    ecEntropyFlux2pY ch p (fun _ _ ↦ u) i j = entropyFluxY u := by
  rw [ecEntropyFlux2pY_apply]
  simp_rw [ecEntropyFluxY_self ch hu, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← mul_assoc, ← Finset.sum_mul, lmr_sum_range_mul_eq_one hp, one_mul]

/-- Consistency of `esEntropyFluxX` with `entropyFluxX` on constant positive states. -/
theorem esEntropyFluxX_const (ch : ℝ) {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p)
    {u : Fin 10 → ℝ} (hu : IsPositiveState u) (i j : ℤ) :
    esEntropyFluxX ch k p (fun _ _ ↦ u) i j = entropyFluxX u := by
  rw [esEntropyFluxX_def, ecEntropyFlux2pX_const ch hp hu i j, reconEntropyJumpX_const hk u i,
    Matrix.mulVec_zero, dotProduct_zero, mul_zero, sub_zero]

/-- Consistency of `esEntropyFluxY` with `entropyFluxY` on constant positive states. -/
theorem esEntropyFluxY_const (ch : ℝ) {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p)
    {u : Fin 10 → ℝ} (hu : IsPositiveState u) (i j : ℤ) :
    esEntropyFluxY ch k p (fun _ _ ↦ u) i j = entropyFluxY u := by
  rw [esEntropyFluxY_def, ecEntropyFlux2pY_const ch hp hu i j, reconEntropyJumpY_const hk u j,
    Matrix.mulVec_zero, dotProduct_zero, mul_zero, sub_zero]

end EntropyStableFluxes

section SemiDiscreteOperator

/-- Corrected semi-discrete spatial right-hand side operator `\mathcal{L}_{i,j}(U)` matching
`\eqref{eq:semi-discrete_fd}` (`cas-sc-main.tex:596-597, 727, 735-737` with the `- C_y` sign). -/
noncomputable def semiDiscreteRhs (ch : ℝ) (k p cp : ℕ) (dx dy : ℝ)
    (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) : Fin 10 → ℝ :=
  -(dx⁻¹ • (esFluxX ch k p U i j - esFluxX ch k p U (i - 1) j)) -
    dy⁻¹ • (esFluxY ch k p U i j - esFluxY ch k p U i (j - 1)) -
    (cdiff2pX cp dx (fun m n ↦ U m n 6) i j + cdiff2pY cp dy (fun m n ↦ U m n 7) i j) •
      phiDerivAt (U i j) -
    (cdiff2pX cp dx (fun m n ↦ U m n 9) i j • upsilonX (U i j) +
      cdiff2pY cp dy (fun m n ↦ U m n 9) i j • upsilonY (U i j)) -
    (ncMatX (U i j) *ᵥ cdiff2pX cp dx U i j + ncMatY (U i j) *ᵥ cdiff2pY cp dy U i j)

theorem semiDiscreteRhs_def (ch : ℝ) (k p cp : ℕ) (dx dy : ℝ)
    (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    semiDiscreteRhs ch k p cp dx dy U i j =
      -(dx⁻¹ • (esFluxX ch k p U i j - esFluxX ch k p U (i - 1) j)) -
        dy⁻¹ • (esFluxY ch k p U i j - esFluxY ch k p U i (j - 1)) -
        (cdiff2pX cp dx (fun m n ↦ U m n 6) i j + cdiff2pY cp dy (fun m n ↦ U m n 7) i j) •
          phiDerivAt (U i j) -
        (cdiff2pX cp dx (fun m n ↦ U m n 9) i j • upsilonX (U i j) +
          cdiff2pY cp dy (fun m n ↦ U m n 9) i j • upsilonY (U i j)) -
        (ncMatX (U i j) *ᵥ cdiff2pX cp dx U i j + ncMatY (U i j) *ᵥ cdiff2pY cp dy U i j) := by
  rfl

theorem semiDiscreteRhs_apply (ch : ℝ) (k p cp : ℕ) (dx dy : ℝ)
    (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) (m : Fin 10) :
    semiDiscreteRhs ch k p cp dx dy U i j m =
      -(dx⁻¹ * (esFluxX ch k p U i j m - esFluxX ch k p U (i - 1) j m)) -
        dy⁻¹ * (esFluxY ch k p U i j m - esFluxY ch k p U i (j - 1) m) -
        (cdiff2pX cp dx (fun r s ↦ U r s 6) i j + cdiff2pY cp dy (fun r s ↦ U r s 7) i j) *
          phiDerivAt (U i j) m -
        (cdiff2pX cp dx (fun r s ↦ U r s 9) i j * upsilonX (U i j) m +
          cdiff2pY cp dy (fun r s ↦ U r s 9) i j * upsilonY (U i j) m) -
        ((ncMatX (U i j) *ᵥ cdiff2pX cp dx U i j) m +
          (ncMatY (U i j) *ᵥ cdiff2pY cp dy U i j) m) := by
  rw [semiDiscreteRhs_def]
  simp [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply]

/-- Second-order (`k = 2, p = 1, cp = 1`) semi-discrete operator (`\ote`, `\oti`). -/
noncomputable def semiDiscreteRhs2 (ch dx dy : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    Fin 10 → ℝ :=
  semiDiscreteRhs ch 2 1 1 dx dy U i j

theorem semiDiscreteRhs2_def (ch dx dy : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    semiDiscreteRhs2 ch dx dy U i j = semiDiscreteRhs ch 2 1 1 dx dy U i j := by rfl

/-- Third-order (`k = 3, p = 2, cp = 2`) semi-discrete operator (`\othe`, `\othi`). -/
noncomputable def semiDiscreteRhs3 (ch dx dy : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    Fin 10 → ℝ :=
  semiDiscreteRhs ch 3 2 2 dx dy U i j

theorem semiDiscreteRhs3_def (ch dx dy : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    semiDiscreteRhs3 ch dx dy U i j = semiDiscreteRhs ch 3 2 2 dx dy U i j := by rfl

/-- Fourth-order (`k = 4, p = 2, cp = 2`) semi-discrete operator (`\ofe`, `\ofi`). -/
noncomputable def semiDiscreteRhs4 (ch dx dy : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    Fin 10 → ℝ :=
  semiDiscreteRhs ch 4 2 2 dx dy U i j

theorem semiDiscreteRhs4_def (ch dx dy : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    semiDiscreteRhs4 ch dx dy U i j = semiDiscreteRhs ch 4 2 2 dx dy U i j := by rfl

private lemma es_dissipation_split_vec (V0 V1 V2 dL dR : Fin 10 → ℝ) (dx qL qR : ℝ) :
    -(dx⁻¹ * (qR - (1 / 2 : ℝ) * (V1 ⬝ᵥ dR) - (qL - (1 / 2 : ℝ) * (V1 ⬝ᵥ dL)))) =
      -(dx⁻¹ *
        ((qR - (1 / 2 : ℝ) * (((1 / 2 : ℝ) • (V1 + V2)) ⬝ᵥ dR)) -
          (qL - (1 / 2 : ℝ) * (((1 / 2 : ℝ) • (V0 + V1)) ⬝ᵥ dL)))) -
      (1 / (4 * dx)) * ((V2 - V1) ⬝ᵥ dR + (V1 - V0) ⬝ᵥ dL) := by
  simp only [smul_dotProduct, add_dotProduct, sub_dotProduct, smul_eq_mul]
  rw [show (1 / (4 * dx) : ℝ) = dx⁻¹ * (1 / 4 : ℝ) by rw [one_div, mul_inv]; ring]
  ring

/-- Exact cell-level entropy production identity for `semiDiscreteRhs`, exhibiting the explicit
Rusanov numerical dissipation terms at interfaces `i ± 1/2` and `j ± 1/2`. -/
theorem entropyVar_dot_semiDiscreteRhs_eq (ch : ℝ) (k p : ℕ) (dx dy : ℝ)
    (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ)
    (hPosX : ∀ m ∈ Finset.Icc (i - (p : ℤ)) (i + (p : ℤ)), IsPositiveState (U m j))
    (hPosY : ∀ n ∈ Finset.Icc (j - (p : ℤ)) (j + (p : ℤ)), IsPositiveState (U i n))
    (hB : 0 < magSq (U i j)) :
    entropyVar (U i j) ⬝ᵥ semiDiscreteRhs ch k p p dx dy U i j =
      -(dx⁻¹ * (esEntropyFluxX ch k p U i j - esEntropyFluxX ch k p U (i - 1) j) +
        dy⁻¹ * (esEntropyFluxY ch k p U i j - esEntropyFluxY ch k p U i (j - 1))) -
      (1 / (4 * dx)) *
        ((entropyVar (U (i + 1) j) - entropyVar (U i j)) ⬝ᵥ
            (rusanovDiffX ch (U i j) (U (i + 1) j) *ᵥ
              reconEntropyJumpX k (fun l ↦ U l j) i) +
          (entropyVar (U i j) - entropyVar (U (i - 1) j)) ⬝ᵥ
            (rusanovDiffX ch (U (i - 1) j) (U i j) *ᵥ
              reconEntropyJumpX k (fun l ↦ U l j) (i - 1))) -
      (1 / (4 * dy)) *
        ((entropyVar (U i (j + 1)) - entropyVar (U i j)) ⬝ᵥ
            (rusanovDiffY ch (U i j) (U i (j + 1)) *ᵥ
              reconEntropyJumpY k (fun l ↦ U i l) j) +
          (entropyVar (U i j) - entropyVar (U i (j - 1))) ⬝ᵥ
            (rusanovDiffY ch (U i (j - 1)) (U i j) *ᵥ
              reconEntropyJumpY k (fun l ↦ U i l) (j - 1))) := by
  have hijPos := hPosX i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  obtain ⟨hρ, _, hp⟩ := isPositiveState_iff.mp hijPos
  have htx := semiDiscreteEC_telescopingX ch p dx U i j hPosX
  have hty := semiDiscreteEC_telescopingY ch p dy U i j hPosY
  simp only [dotProduct_smul, dotProduct_sub, smul_eq_mul] at htx hty
  have hspx := es_dissipation_split_vec (entropyVar (U (i - 1) j)) (entropyVar (U i j))
    (entropyVar (U (i + 1) j))
    (rusanovDiffX ch (U (i - 1) j) (U i j) *ᵥ reconEntropyJumpX k (fun l ↦ U l j) (i - 1))
    (rusanovDiffX ch (U i j) (U (i + 1) j) *ᵥ reconEntropyJumpX k (fun l ↦ U l j) i)
    dx (ecEntropyFlux2pX ch p U (i - 1) j) (ecEntropyFlux2pX ch p U i j)
  have hspy := es_dissipation_split_vec (entropyVar (U i (j - 1))) (entropyVar (U i j))
    (entropyVar (U i (j + 1)))
    (rusanovDiffY ch (U i (j - 1)) (U i j) *ᵥ reconEntropyJumpY k (fun l ↦ U i l) (j - 1))
    (rusanovDiffY ch (U i j) (U i (j + 1)) *ᵥ reconEntropyJumpY k (fun l ↦ U i l) j)
    dy (ecEntropyFlux2pY ch p U i (j - 1)) (ecEntropyFlux2pY ch p U i j)
  rw [semiDiscreteRhs_def]
  simp only [dotProduct_sub, dotProduct_neg, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [entropyVar_dot_upsilonX, entropyVar_dot_upsilonY, mul_zero, mul_zero, add_zero,
    Matrix.dotProduct_mulVec, entropyVar_vecMul_ncMatX hijPos hB, zero_dotProduct,
    Matrix.dotProduct_mulVec, entropyVar_vecMul_ncMatY hijPos hB, zero_dotProduct, add_zero,
    ← phiGodunov_eq_dot_phiDerivAt (U i j) hρ.ne' hp.ne']
  simp only [esFluxX_def, esFluxY_def, esEntropyFluxX_def, esEntropyFluxY_def,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_add_cancel]
  linarith

/-- Cell-level entropy inequality for `semiDiscreteRhs` (`1 ≤ k ≤ 4`, `0 < dx`, `0 < dy`). -/
theorem entropyVar_dot_semiDiscreteRhs_le (ch : ℝ) {k p : ℕ} {dx dy : ℝ}
    (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (hdx : 0 < dx) (hdy : 0 < dy)
    (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ)
    (hPosX : ∀ m ∈ Finset.Icc (i - max (p : ℤ) 1) (i + max (p : ℤ) 1),
      IsPositiveState (U m j))
    (hPosY : ∀ n ∈ Finset.Icc (j - max (p : ℤ) 1) (j + max (p : ℤ) 1),
      IsPositiveState (U i n))
    (hB : 0 < magSq (U i j)) :
    entropyVar (U i j) ⬝ᵥ semiDiscreteRhs ch k p p dx dy U i j ≤
      -(dx⁻¹ * (esEntropyFluxX ch k p U i j - esEntropyFluxX ch k p U (i - 1) j) +
        dy⁻¹ * (esEntropyFluxY ch k p U i j - esEntropyFluxY ch k p U i (j - 1))) := by
  have heq := entropyVar_dot_semiDiscreteRhs_eq ch k p dx dy U i j
    (fun m hm ↦ hPosX m (Finset.Icc_subset_Icc (by omega) (by omega) hm))
    (fun n hn ↦ hPosY n (Finset.Icc_subset_Icc (by omega) (by omega) hn)) hB
  have hxm1 : IsPositiveState (U (i - 1) j) :=
    hPosX (i - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hx0 : IsPositiveState (U i j) :=
    hPosX i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hxp1 : IsPositiveState (U (i + 1) j) :=
    hPosX (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hym1 : IsPositiveState (U i (j - 1)) :=
    hPosY (j - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hy0 : IsPositiveState (U i j) :=
    hPosY j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hyp1 : IsPositiveState (U i (j + 1)) :=
    hPosY (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hdxR := rusanov_recon_dot_nonneg_X ch hk1 hk4 (U := fun l ↦ U l j) (i := i) hx0 hxp1
  have hdxL := rusanov_recon_dot_nonneg_X ch hk1 hk4 (U := fun l ↦ U l j) (i := i - 1) hxm1
    (by simpa [sub_add_cancel] using hx0)
  have hdyR := rusanov_recon_dot_nonneg_Y ch hk1 hk4 (U := fun l ↦ U i l) (i := j) hy0 hyp1
  have hdyL := rusanov_recon_dot_nonneg_Y ch hk1 hk4 (U := fun l ↦ U i l) (i := j - 1) hym1
    (by simpa [sub_add_cancel] using hy0)
  simp only [sub_add_cancel] at hdxL hdyL
  have hdisX : 0 ≤ (1 / (4 * dx)) *
      ((entropyVar (U (i + 1) j) - entropyVar (U i j)) ⬝ᵥ
          (rusanovDiffX ch (U i j) (U (i + 1) j) *ᵥ
            reconEntropyJumpX k (fun l ↦ U l j) i) +
        (entropyVar (U i j) - entropyVar (U (i - 1) j)) ⬝ᵥ
          (rusanovDiffX ch (U (i - 1) j) (U i j) *ᵥ
            reconEntropyJumpX k (fun l ↦ U l j) (i - 1))) :=
    mul_nonneg (by positivity) (add_nonneg hdxR hdxL)
  have hdisY : 0 ≤ (1 / (4 * dy)) *
      ((entropyVar (U i (j + 1)) - entropyVar (U i j)) ⬝ᵥ
          (rusanovDiffY ch (U i j) (U i (j + 1)) *ᵥ
            reconEntropyJumpY k (fun l ↦ U i l) j) +
        (entropyVar (U i j) - entropyVar (U i (j - 1))) ⬝ᵥ
          (rusanovDiffY ch (U i (j - 1)) (U i j) *ᵥ
            reconEntropyJumpY k (fun l ↦ U i l) (j - 1))) :=
    mul_nonneg (by positivity) (add_nonneg hdyR hdyL)
  linarith

end SemiDiscreteOperator

section TheoremESHigherOrder

/-- Arbitrary `(2p)`-th order `y`-direction central-difference truncation accuracy `O(h^(2p))`. -/
theorem cdiff2pY_sub_deriv_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ} (hp : 1 ≤ p) {u : ℝ → ℝ → E} {x y : ℝ}
    (hu : ContDiffAt ℝ (1 + 2 * p : ℕ) (fun η ↦ u x η) y) (i j : ℤ) :
    (fun h : ℝ ↦ cdiff2pY p h (fun _ n ↦ u x (y + ((n - j : ℤ) : ℝ) * h)) i j -
      deriv (fun η ↦ u x η) y) =O[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ (2 * p) := by
  have hord : centeredAccuracyOrder p 1 = 2 * p := by simp [centeredAccuracyOrder_apply]
  have hbig := centeredStencilDeriv_sub_iteratedDeriv_isBigO (p := p) (k := 1) le_rfl
    (by omega) (by simpa [hord] using hu)
  have hfn : ∀ h : ℝ, (fun k : Fin (2 * p + 1) ↦
      u x (y + ((j + (k : ℤ) - (p : ℤ) - j : ℤ) : ℝ) * h)) =
      fun k ↦ u x (y + centeredNodes p k * h) := fun h ↦ by
    ext k; rw [centeredNodes_apply]; congr 3; push_cast; ring
  simpa only [cdiff2pY_apply, hfn, hord, iteratedDeriv_one] using hbig

/-- Second-order `y`-direction central-difference accuracy `O(h^2)`. -/
theorem cdiff2Y_sub_deriv_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → ℝ → E} {x y : ℝ} (hu : ContDiffAt ℝ 3 (fun η ↦ u x η) y) (i j : ℤ) :
    (fun h : ℝ ↦ cdiff2Y h (fun _ n ↦ u x (y + ((n - j : ℤ) : ℝ) * h)) i j -
      deriv (fun η ↦ u x η) y) =O[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ 2 := by
  simp_rw [cdiff2Y_eq_centeredStencilDeriv]; exact cdiff2pY_sub_deriv_isBigO le_rfl hu i j

/-- Fourth-order `y`-direction central-difference accuracy `O(h^4)`. -/
theorem cdiff4Y_sub_deriv_isBigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → ℝ → E} {x y : ℝ} (hu : ContDiffAt ℝ 5 (fun η ↦ u x η) y) (i j : ℤ) :
    (fun h : ℝ ↦ cdiff4Y h (fun _ n ↦ u x (y + ((n - j : ℤ) : ℝ) * h)) i j -
      deriv (fun η ↦ u x η) y) =O[𝓝[≠] (0 : ℝ)] fun h : ℝ ↦ h ^ 4 := by
  simp_rw [cdiff4Y_eq_centeredStencilDeriv]; exact cdiff2pY_sub_deriv_isBigO (by omega) hu i j

/-- General semi-discrete entropy stability `\eqref{eq:semi-disc_ent_stab}` for any LMR order `p`
and reconstruction order `1 ≤ k ≤ 4` (`cas-sc-main.tex:699`). -/
theorem semiDiscreteES_entropy_le {ch : ℝ} {k p : ℕ} {dx dy : ℝ}
    (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (hdx : 0 < dx) (hdy : 0 < dy)
    {U : ℝ → ℤ → ℤ → Fin 10 → ℝ} {U' : Fin 10 → ℝ} {t : ℝ} {i j : ℤ}
    (hU' : HasDerivAt (fun τ ↦ U τ i j) U' t)
    (hPosX : ∀ m ∈ Finset.Icc (i - max (p : ℤ) 1) (i + max (p : ℤ) 1),
      IsPositiveState (U t m j))
    (hPosY : ∀ n ∈ Finset.Icc (j - max (p : ℤ) 1) (j + max (p : ℤ) 1),
      IsPositiveState (U t i n))
    (hB : 0 < magSq (U t i j))
    (hscheme : U' = semiDiscreteRhs ch k p p dx dy (U t) i j) :
    HasDerivAt (fun τ ↦ entropyFun (U τ i j)) (entropyVar (U t i j) ⬝ᵥ U') t ∧
      entropyVar (U t i j) ⬝ᵥ U' +
        (esEntropyFluxX ch k p (U t) i j - esEntropyFluxX ch k p (U t) (i - 1) j) / dx +
        (esEntropyFluxY ch k p (U t) i j - esEntropyFluxY ch k p (U t) i (j - 1)) / dy ≤ 0 := by
  have hijPos := hPosX i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  refine ⟨hasDerivAt_entropyFun_comp hU' hijPos, ?_⟩
  have hle := entropyVar_dot_semiDiscreteRhs_le ch hk1 hk4 hdx hdy (U t) i j hPosX hPosY hB
  rw [← hscheme] at hle
  rw [div_eq_inv_mul, div_eq_inv_mul]
  linarith

/-- Second-order (`k = 2, p = cp = 1`) semi-discrete entropy stability (`\ote`). -/
theorem semiDiscreteES2_entropy_le {ch dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {U : ℝ → ℤ → ℤ → Fin 10 → ℝ} {U' : Fin 10 → ℝ} {t : ℝ} {i j : ℤ}
    (hU' : HasDerivAt (fun τ ↦ U τ i j) U' t)
    (hPosX : ∀ m ∈ Finset.Icc (i - 1) (i + 1), IsPositiveState (U t m j))
    (hPosY : ∀ n ∈ Finset.Icc (j - 1) (j + 1), IsPositiveState (U t i n))
    (hB : 0 < magSq (U t i j))
    (hscheme : U' = semiDiscreteRhs2 ch dx dy (U t) i j) :
    HasDerivAt (fun τ ↦ entropyFun (U τ i j)) (entropyVar (U t i j) ⬝ᵥ U') t ∧
      entropyVar (U t i j) ⬝ᵥ U' +
        (esEntropyFlux2X ch (U t) i j - esEntropyFlux2X ch (U t) (i - 1) j) / dx +
        (esEntropyFlux2Y ch (U t) i j - esEntropyFlux2Y ch (U t) i (j - 1)) / dy ≤ 0 :=
  semiDiscreteES_entropy_le (k := 2) (p := 1) (by omega) (by omega) hdx hdy hU'
    (by simpa using hPosX) (by simpa using hPosY) hB
    (by simpa [semiDiscreteRhs2_def] using hscheme)

/-- Third-order (`k = 3, p = cp = 2`) semi-discrete entropy stability (`\othe`). -/
theorem semiDiscreteES3_entropy_le {ch dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {U : ℝ → ℤ → ℤ → Fin 10 → ℝ} {U' : Fin 10 → ℝ} {t : ℝ} {i j : ℤ}
    (hU' : HasDerivAt (fun τ ↦ U τ i j) U' t)
    (hPosX : ∀ m ∈ Finset.Icc (i - 2) (i + 2), IsPositiveState (U t m j))
    (hPosY : ∀ n ∈ Finset.Icc (j - 2) (j + 2), IsPositiveState (U t i n))
    (hB : 0 < magSq (U t i j))
    (hscheme : U' = semiDiscreteRhs3 ch dx dy (U t) i j) :
    HasDerivAt (fun τ ↦ entropyFun (U τ i j)) (entropyVar (U t i j) ⬝ᵥ U') t ∧
      entropyVar (U t i j) ⬝ᵥ U' +
        (esEntropyFlux3X ch (U t) i j - esEntropyFlux3X ch (U t) (i - 1) j) / dx +
        (esEntropyFlux3Y ch (U t) i j - esEntropyFlux3Y ch (U t) i (j - 1)) / dy ≤ 0 :=
  semiDiscreteES_entropy_le (k := 3) (p := 2) (by omega) (by omega) hdx hdy hU'
    (by simpa using hPosX) (by simpa using hPosY) hB
    (by simpa [semiDiscreteRhs3_def] using hscheme)

/-- Fourth-order (`k = 4, p = cp = 2`) semi-discrete entropy stability (`\ofe`). -/
theorem semiDiscreteES4_entropy_le {ch dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {U : ℝ → ℤ → ℤ → Fin 10 → ℝ} {U' : Fin 10 → ℝ} {t : ℝ} {i j : ℤ}
    (hU' : HasDerivAt (fun τ ↦ U τ i j) U' t)
    (hPosX : ∀ m ∈ Finset.Icc (i - 2) (i + 2), IsPositiveState (U t m j))
    (hPosY : ∀ n ∈ Finset.Icc (j - 2) (j + 2), IsPositiveState (U t i n))
    (hB : 0 < magSq (U t i j))
    (hscheme : U' = semiDiscreteRhs4 ch dx dy (U t) i j) :
    HasDerivAt (fun τ ↦ entropyFun (U τ i j)) (entropyVar (U t i j) ⬝ᵥ U') t ∧
      entropyVar (U t i j) ⬝ᵥ U' +
        (esEntropyFlux4X ch (U t) i j - esEntropyFlux4X ch (U t) (i - 1) j) / dx +
        (esEntropyFlux4Y ch (U t) i j - esEntropyFlux4Y ch (U t) i (j - 1)) / dy ≤ 0 :=
  semiDiscreteES_entropy_le (k := 4) (p := 2) (by omega) (by omega) hdx hdy hU'
    (by simpa using hPosX) (by simpa using hPosY) hB
    (by simpa [semiDiscreteRhs4_def] using hscheme)

/-- **Theorem `\ref{thm:ES_higher_order}`** (`cas-sc-main.tex:696-710`): for `k = 2` (`p = 1`,
second-order central differences) and `k = 3, 4` (`p = 2`, fourth-order central differences), the
scheme satisfies the semi-discrete entropy stability inequality `\eqref{eq:semi-disc_ent_stab}`
and the corresponding `O(h^(2p))` central-difference accuracy bounds. -/
theorem thm_ES_higher_order {ch : ℝ} {k : ℕ} (hk : k = 2 ∨ k = 3 ∨ k = 4)
    {dx dy : ℝ} (hdx : 0 < dx) (hdy : 0 < dy)
    {U : ℝ → ℤ → ℤ → Fin 10 → ℝ} {U' : Fin 10 → ℝ} {t : ℝ} {i j : ℤ}
    (hU' : HasDerivAt (fun τ ↦ U τ i j) U' t)
    (hPosX : ∀ m ∈ Finset.Icc (i - if k = 2 then (1 : ℤ) else 2)
      (i + if k = 2 then (1 : ℤ) else 2), IsPositiveState (U t m j))
    (hPosY : ∀ n ∈ Finset.Icc (j - if k = 2 then (1 : ℤ) else 2)
      (j + if k = 2 then (1 : ℤ) else 2), IsPositiveState (U t i n))
    (hB : 0 < magSq (U t i j))
    (hscheme : U' = semiDiscreteRhs ch k (if k = 2 then 1 else 2)
      (if k = 2 then 1 else 2) dx dy (U t) i j) :
    (HasDerivAt (fun τ ↦ entropyFun (U τ i j)) (entropyVar (U t i j) ⬝ᵥ U') t ∧
      entropyVar (U t i j) ⬝ᵥ U' +
        (esEntropyFluxX ch k (if k = 2 then 1 else 2) (U t) i j -
          esEntropyFluxX ch k (if k = 2 then 1 else 2) (U t) (i - 1) j) / dx +
        (esEntropyFluxY ch k (if k = 2 then 1 else 2) (U t) i j -
          esEntropyFluxY ch k (if k = 2 then 1 else 2) (U t) i (j - 1)) / dy ≤ 0) ∧
    (∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {u : ℝ → ℝ → E} {x y : ℝ} (m₀ n₀ : ℤ),
      ContDiffAt ℝ (1 + 2 * (if k = 2 then 1 else 2) : ℕ) (fun ξ ↦ u ξ y) x →
      ContDiffAt ℝ (1 + 2 * (if k = 2 then 1 else 2) : ℕ) (fun η ↦ u x η) y →
      (fun h : ℝ ↦ cdiff2pX (if k = 2 then 1 else 2) h
        (fun m _ ↦ u (x + ((m - m₀ : ℤ) : ℝ) * h) y) m₀ n₀ -
        deriv (fun ξ ↦ u ξ y) x) =O[𝓝[≠] (0 : ℝ)]
        (fun h : ℝ ↦ h ^ (2 * (if k = 2 then 1 else 2))) ∧
      (fun h : ℝ ↦ cdiff2pY (if k = 2 then 1 else 2) h
        (fun _ n ↦ u x (y + ((n - n₀ : ℤ) : ℝ) * h)) m₀ n₀ -
        deriv (fun η ↦ u x η) y) =O[𝓝[≠] (0 : ℝ)]
        (fun h : ℝ ↦ h ^ (2 * (if k = 2 then 1 else 2)))) := by
  have hk1 : 1 ≤ k := by rcases hk with rfl | rfl | rfl <;> omega
  have hk4 : k ≤ 4 := by rcases hk with rfl | rfl | rfl <;> omega
  have hp1 : 1 ≤ (if k = 2 then 1 else 2) := by split_ifs <;> omega
  have hmax : max ((if k = 2 then 1 else 2 : ℕ) : ℤ) 1 = if k = 2 then (1 : ℤ) else 2 := by
    split_ifs <;> norm_num
  refine ⟨semiDiscreteES_entropy_le hk1 hk4 hdx hdy hU'
      (fun m hm ↦ hPosX m (by rwa [hmax] at hm))
      (fun n hn ↦ hPosY n (by rwa [hmax] at hn)) hB hscheme, ?_⟩
  intro E _ _ u x y m₀ n₀ hux huy
  exact ⟨cdiff2pX_sub_deriv_isBigO hp1 hux m₀ n₀, cdiff2pY_sub_deriv_isBigO hp1 huy m₀ n₀⟩

end TheoremESHigherOrder

section IsotropicRelaxationSource

/-- Isotropic CGL-to-MHD relaxation source `\mathbf{s}(\mathbf{U})` (`\eqref{eq:src_mhd}`,
`cas-sc-main.tex:714`). -/
noncomputable def isoSource (τ : ℝ) (U : Fin 10 → ℝ) : Fin 10 → ℝ := fun m ↦
  if m = 4 then (pPerp U - U 4) / τ else 0

theorem isoSource_def (τ : ℝ) (U : Fin 10 → ℝ) :
    isoSource τ U = fun m ↦ if m = 4 then (pPerp U - U 4) / τ else 0 := by rfl

@[simp] theorem isoSource_apply (τ : ℝ) (U : Fin 10 → ℝ) (m : Fin 10) :
    isoSource τ U m = if m = 4 then (pPerp U - U 4) / τ else 0 := by rfl

/-- `isoSource` vanishes on isotropic pressure states (`p_⊥ = p_∥`). -/
theorem isoSource_eq_zero_of_iso (τ : ℝ) {U : Fin 10 → ℝ} (hiso : pPerp U = U 4) :
    isoSource τ U = 0 := by
  ext m; rw [isoSource_apply, hiso, sub_self, zero_div]; split_ifs <;> rfl

/-- Exact entropy contraction of `isoSource` via `entropyVar_four`. -/
theorem entropyVar_dot_isoSource_eq (τ : ℝ) (U : Fin 10 → ℝ) :
    entropyVar U ⬝ᵥ isoSource τ U = (-betaPar U + betaPerp U) * ((pPerp U - U 4) / τ) := by
  rw [dotProduct, sum_fin10]
  simp only [isoSource_apply, Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, add_zero,
    entropyVar_four]

/-- Closed-form negative-square entropy dissipation formula for `isoSource` on positive states. -/
theorem entropyVar_dot_isoSource_eq_of_pos {τ : ℝ} (hτ : τ ≠ 0) {U : Fin 10 → ℝ}
    (hU : IsPositiveState U) :
    entropyVar U ⬝ᵥ isoSource τ U = -(U 0 * (pPerp U - U 4) ^ 2 / (τ * U 4 * pPerp U)) := by
  obtain ⟨_, h4, hp⟩ := isPositiveState_iff.mp hU
  rw [entropyVar_dot_isoSource_eq, betaPar_apply, betaPerp_apply]
  field_simp [hτ, h4.ne', hp.ne']
  ring

/-- Nonpositive entropy production of the isotropic relaxation source (`0 < τ`, positive state).
-/
theorem entropyVar_dot_isoSource_nonpos {τ : ℝ} (hτ : 0 < τ) {U : Fin 10 → ℝ}
    (hU : IsPositiveState U) :
    entropyVar U ⬝ᵥ isoSource τ U ≤ 0 := by
  obtain ⟨hρ, h4, hp⟩ := isPositiveState_iff.mp hU
  rw [entropyVar_dot_isoSource_eq_of_pos hτ.ne' hU, neg_nonpos]
  positivity

/-- Adding `isoSource τ` preserves semi-discrete entropy stability
`\eqref{eq:semi-disc_ent_stab}`. -/
theorem semiDiscreteWithSource_entropy_le {ch τ : ℝ} {k p : ℕ} {dx dy : ℝ}
    (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (hdx : 0 < dx) (hdy : 0 < dy) (hτ : 0 < τ)
    {U : ℝ → ℤ → ℤ → Fin 10 → ℝ} {U' : Fin 10 → ℝ} {t : ℝ} {i j : ℤ}
    (hU' : HasDerivAt (fun τ_ ↦ U τ_ i j) U' t)
    (hPosX : ∀ m ∈ Finset.Icc (i - max (p : ℤ) 1) (i + max (p : ℤ) 1),
      IsPositiveState (U t m j))
    (hPosY : ∀ n ∈ Finset.Icc (j - max (p : ℤ) 1) (j + max (p : ℤ) 1),
      IsPositiveState (U t i n))
    (hB : 0 < magSq (U t i j))
    (hscheme : U' = semiDiscreteRhs ch k p p dx dy (U t) i j + isoSource τ (U t i j)) :
    HasDerivAt (fun τ_ ↦ entropyFun (U τ_ i j)) (entropyVar (U t i j) ⬝ᵥ U') t ∧
      entropyVar (U t i j) ⬝ᵥ U' +
        (esEntropyFluxX ch k p (U t) i j - esEntropyFluxX ch k p (U t) (i - 1) j) / dx +
        (esEntropyFluxY ch k p (U t) i j - esEntropyFluxY ch k p (U t) i (j - 1)) / dy ≤ 0 := by
  have hijPos := hPosX i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  refine ⟨hasDerivAt_entropyFun_comp hU' hijPos, ?_⟩
  have h1 := entropyVar_dot_semiDiscreteRhs_le ch hk1 hk4 hdx hdy (U t) i j hPosX hPosY hB
  have h2 := entropyVar_dot_isoSource_nonpos hτ hijPos
  rw [hscheme, dotProduct_add, div_eq_inv_mul, div_eq_inv_mul]
  linarith

end IsotropicRelaxationSource

section Section5SignErratum

/-- Literal printed semi-discrete RHS at `cas-sc-main.tex:737`, containing `+ C_y(U) ∂_y U`
instead of `- C_y(U) ∂_y U`. -/
noncomputable def printedL737Rhs (ch : ℝ) (k p cp : ℕ) (dx dy : ℝ)
    (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) : Fin 10 → ℝ :=
  -(dx⁻¹ • (esFluxX ch k p U i j - esFluxX ch k p U (i - 1) j)) -
    dy⁻¹ • (esFluxY ch k p U i j - esFluxY ch k p U i (j - 1)) -
    (cdiff2pX cp dx (fun m n ↦ U m n 6) i j + cdiff2pY cp dy (fun m n ↦ U m n 7) i j) •
      phiDerivAt (U i j) -
    (cdiff2pX cp dx (fun m n ↦ U m n 9) i j • upsilonX (U i j) +
      cdiff2pY cp dy (fun m n ↦ U m n 9) i j • upsilonY (U i j)) -
    ncMatX (U i j) *ᵥ cdiff2pX cp dx U i j + ncMatY (U i j) *ᵥ cdiff2pY cp dy U i j

theorem printedL737Rhs_def (ch : ℝ) (k p cp : ℕ) (dx dy : ℝ)
    (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    printedL737Rhs ch k p cp dx dy U i j =
      -(dx⁻¹ • (esFluxX ch k p U i j - esFluxX ch k p U (i - 1) j)) -
        dy⁻¹ • (esFluxY ch k p U i j - esFluxY ch k p U i (j - 1)) -
        (cdiff2pX cp dx (fun m n ↦ U m n 6) i j + cdiff2pY cp dy (fun m n ↦ U m n 7) i j) •
          phiDerivAt (U i j) -
        (cdiff2pX cp dx (fun m n ↦ U m n 9) i j • upsilonX (U i j) +
          cdiff2pY cp dy (fun m n ↦ U m n 9) i j • upsilonY (U i j)) -
        ncMatX (U i j) *ᵥ cdiff2pX cp dx U i j + ncMatY (U i j) *ᵥ cdiff2pY cp dy U i j := by
  rfl

/-- Exact discrepancy between the printed `L737` RHS and `semiDiscreteRhs`. -/
theorem printedL737Rhs_sub_semiDiscreteRhs (ch : ℝ) (k p cp : ℕ) (dx dy : ℝ)
    (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) :
    printedL737Rhs ch k p cp dx dy U i j - semiDiscreteRhs ch k p cp dx dy U i j =
      (2 : ℝ) • (ncMatY (U i j) *ᵥ cdiff2pY cp dy U i j) := by
  rw [printedL737Rhs_def, semiDiscreteRhs_def]; module

/-- Equivalence between `U' = semiDiscreteRhs ...` (`L727`) and `\eqref{eq:semi-discrete_fd}`
(`cas-sc-main.tex:596-597`). -/
theorem semiDiscreteRhs_eq_iff_semiDiscreteFD (ch : ℝ) (k p cp : ℕ) (dx dy : ℝ)
    (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) (U' : Fin 10 → ℝ) :
    U' = semiDiscreteRhs ch k p cp dx dy U i j ↔
      U' +
        dx⁻¹ • (esFluxX ch k p U i j - esFluxX ch k p U (i - 1) j) +
        dy⁻¹ • (esFluxY ch k p U i j - esFluxY ch k p U i (j - 1)) +
        (cdiff2pX cp dx (fun m n ↦ U m n 6) i j +
          cdiff2pY cp dy (fun m n ↦ U m n 7) i j) • phiDerivAt (U i j) +
        (cdiff2pX cp dx (fun m n ↦ U m n 9) i j • upsilonX (U i j) +
          cdiff2pY cp dy (fun m n ↦ U m n 9) i j • upsilonY (U i j)) +
        (ncMatX (U i j) *ᵥ cdiff2pX cp dx U i j +
          ncMatY (U i j) *ᵥ cdiff2pY cp dy U i j) = 0 := by
  rw [semiDiscreteRhs_def]
  constructor <;> intro h
  · rw [h]; module
  · exact sub_eq_zero.mp (by rw [← h]; module)

private noncomputable def erratumPrim (y : ℝ) : Fin 10 → ℝ := fun m ↦
  match m.1 with
  | 0 => 1 | 2 => y / (1 + y ^ 2) | 4 => 1 | 5 => 1 | 7 => 1 | _ => 0

private noncomputable def erratumState (_ y : ℝ) : Fin 10 → ℝ :=
  primToCons (erratumPrim y)

private lemma erratumState_contDiff :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : ℝ × ℝ ↦ erratumState q.1 q.2) := by
  rw [contDiff_pi]
  intro m
  have hvy : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : ℝ × ℝ ↦ q.2 / (1 + q.2 ^ 2)) := by
    refine contDiff_snd.div (contDiff_const.add (contDiff_snd.pow 2)) fun q ↦ ?_
    nlinarith [sq_nonneg q.2]
  have hfn : ∀ q : ℝ × ℝ, erratumState q.1 q.2 m =
      match m.1 with
      | 0 => 1 | 1 => 0 | 2 => q.2 / (1 + q.2 ^ 2) | 3 => 0 | 4 => 1
      | 5 => (1 / 2 : ℝ) * (q.2 / (1 + q.2 ^ 2)) ^ 2 + 2
      | 6 => 0 | 7 => 1 | 8 => 0 | _ => 0 := by
    intro q
    fin_cases m <;> simp [erratumState, erratumPrim]; ring
  simp_rw [hfn]
  fin_cases m
  · exact contDiff_const
  · exact contDiff_const
  · exact hvy
  · exact contDiff_const
  · exact contDiff_const
  · exact ((hvy.pow 2).const_smul (1 / 2 : ℝ)).add contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const
  · exact contDiff_const

private lemma erratumState_admissible (x y : ℝ) :
    IsAdmissibleDomain (erratumState x y) ∧ 0 < magSq (erratumState x y) := by
  have hρ0 : erratumPrim y 0 ≠ 0 := by simp [erratumPrim]
  have hp5 : pPerp (erratumState x y) = 1 := by
    have h := congrFun (consToPrim_primToCons hρ0) 5
    simpa [erratumState, erratumPrim, consToPrim_five] using h
  have h0 : erratumState x y 0 = 1 := by simp [erratumState, erratumPrim]
  have h4 : erratumState x y 4 = 1 := by simp [erratumState, erratumPrim]
  have hB : magSq (erratumState x y) = 1 := by
    simp [magSq_apply, erratumState, erratumPrim]
  refine ⟨?_, by linarith⟩
  rw [isAdmissibleDomain_iff, isPositiveState_iff, pMin_apply, pMax_apply, h0, h4, hp5, hB]
  norm_num

private lemma cdiff2pY_eval (cp : ℕ) (dy : ℝ) (U : ℤ → ℤ → Fin 10 → ℝ) (i j : ℤ) (m : Fin 10) :
    cdiff2pY cp dy U i j m = cdiff2pY cp dy (fun r s ↦ U r s m) i j := by
  simp only [cdiff2pY_apply, centeredStencilDeriv_apply, Pi.smul_apply, Finset.sum_apply]

private lemma ncMatY_erratumState_zero_mulVec_four (d : Fin 10 → ℝ) :
    (ncMatY (erratumState 0 0) *ᵥ d) 4 = 2 * d 2 := by
  have h0 : erratumState 0 0 0 = 1 := by simp [erratumState, erratumPrim]
  have h1 : erratumState 0 0 1 = 0 := by simp [erratumState, erratumPrim]
  have h2 : erratumState 0 0 2 = 0 := by simp [erratumState, erratumPrim]
  have h3 : erratumState 0 0 3 = 0 := by simp [erratumState, erratumPrim]
  have h4 : erratumState 0 0 4 = 1 := by simp [erratumState, erratumPrim]
  have h6 : erratumState 0 0 6 = 0 := by simp [erratumState, erratumPrim]
  have h7 : erratumState 0 0 7 = 1 := by simp [erratumState, erratumPrim]
  have h8 : erratumState 0 0 8 = 0 := by simp [erratumState, erratumPrim]
  have hB : magNorm (erratumState 0 0) = 1 := by
    rw [magNorm_apply, h6, h7, h8]; norm_num
  rw [Matrix.mulVec, dotProduct, sum_fin10, ncMatY_def]
  simp only [Matrix.of_apply, unitBX_apply, unitBY_apply, unitBZ_apply,
    vx_apply, vy_apply, vz_apply, h0, h1, h2, h3, h4, h6, h7, h8, hB]
  norm_num

/-- **Erratum (`cas-sc-main.tex:737`)**: the printed `+ \bc_y` sign in `\mathcal{L}_{i,j}`
disagrees with `semiDiscreteRhs` and violates `\eqref{eq:semi-discrete_fd}`
(`cas-sc-main.tex:597`) on a smooth, divergence-free, strictly positive, Kato-admissible grid
state for both second-order (`cp = 1`) and fourth-order (`cp = 2`) central differences. -/
theorem erratum_L737_plus_Cy_false (ch : ℝ) (k p : ℕ) {cp : ℕ} (hcp : cp = 1 ∨ cp = 2) :
    ∃ (u : ℝ → ℝ → Fin 10 → ℝ) (dx dy : ℝ) (i j : ℤ),
      0 < dx ∧ 0 < dy ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q : ℝ × ℝ ↦ u q.1 q.2) ∧
      (∀ x y : ℝ, IsAdmissibleDomain (u x y) ∧ 0 < magSq (u x y)) ∧
      let U : ℤ → ℤ → Fin 10 → ℝ := fun m n ↦ u ((m : ℝ) * dx) ((n : ℝ) * dy)
      printedL737Rhs ch k p cp dx dy U i j ≠ semiDiscreteRhs ch k p cp dx dy U i j ∧
      printedL737Rhs ch k p cp dx dy U i j +
        dx⁻¹ • (esFluxX ch k p U i j - esFluxX ch k p U (i - 1) j) +
        dy⁻¹ • (esFluxY ch k p U i j - esFluxY ch k p U i (j - 1)) +
        (cdiff2pX cp dx (fun m n ↦ U m n 6) i j +
          cdiff2pY cp dy (fun m n ↦ U m n 7) i j) • phiDerivAt (U i j) +
        (cdiff2pX cp dx (fun m n ↦ U m n 9) i j • upsilonX (U i j) +
          cdiff2pY cp dy (fun m n ↦ U m n 9) i j • upsilonY (U i j)) +
        (ncMatX (U i j) *ᵥ cdiff2pX cp dx U i j +
          ncMatY (U i j) *ᵥ cdiff2pY cp dy U i j) ≠ 0 := by
  refine ⟨erratumState, 1, 1, 0, 0, one_pos, one_pos, erratumState_contDiff,
    erratumState_admissible, ?_⟩
  dsimp only
  let U : ℤ → ℤ → Fin 10 → ℝ := fun m n ↦ erratumState ((m : ℝ) * 1) ((n : ℝ) * 1)
  have h2 : ∀ n : ℤ, U 0 n 2 = (n : ℝ) / (1 + (n : ℝ) ^ 2) := fun n ↦ by
    simp [U, erratumState, erratumPrim]
  have hcd : cdiff2pY cp 1 U 0 0 2 ≠ 0 := by
    rw [cdiff2pY_eval]
    rcases hcp with rfl | rfl
    · rw [← cdiff2Y_eq_centeredStencilDeriv, cdiff2Y_apply]
      simp only [zero_add, zero_sub, h2, Int.cast_one, Int.cast_neg]
      norm_num
    · rw [← cdiff4Y_eq_centeredStencilDeriv, cdiff4Y_apply]
      simp only [zero_add, zero_sub, h2, Int.cast_ofNat, Int.cast_one, Int.cast_neg]
      norm_num
  have hU00 : U 0 0 = erratumState 0 0 := by simp [U]
  have hnc : (ncMatY (U 0 0) *ᵥ cdiff2pY cp 1 U 0 0) 4 ≠ 0 := by
    rw [hU00, ncMatY_erratumState_zero_mulVec_four]
    exact mul_ne_zero two_ne_zero hcd
  have hdiff : printedL737Rhs ch k p cp 1 1 U 0 0 ≠ semiDiscreteRhs ch k p cp 1 1 U 0 0 := by
    intro heq
    have hsub := congrFun (printedL737Rhs_sub_semiDiscreteRhs ch k p cp 1 1 U 0 0) 4
    rw [heq, sub_self, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, zero_eq_mul] at hsub
    rcases hsub with htwo | hzero
    · norm_num at htwo
    · exact hnc hzero
  refine ⟨hdiff, ?_⟩
  intro hfd
  exact hdiff ((semiDiscreteRhs_eq_iff_semiDiscreteFD ch k p cp 1 1 U 0 0 _).mpr hfd)

end Section5SignErratum

end Papers.arxiv_2602_20757
