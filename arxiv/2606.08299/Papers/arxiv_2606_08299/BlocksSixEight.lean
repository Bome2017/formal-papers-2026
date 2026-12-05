module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Grigorian, "Octonionic structure
   operator and its right spectrum", arXiv:2606.08299, https://arxiv.org/abs/2606.08299v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_08299.RealSpectrum
public import Papers.arxiv_2606_08299.SU3Reduction
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# The $\mathbf{6}^{\oplus 4}$ and $\mathbf{8}^{\oplus 2}$ Blocks of $H_{u, Q}$

Formalizes Sections 6.3 and 6.4 of Grigorian (arXiv:2606.08299) under standard Lean axioms:
- The $\mathbf{6}^{\oplus 4}$-block (`lem:six-block`, `eq:six-block-matrix`,
  `eq:six-block-Ru-matrix`, `eq:six-block-characteristic-polynomial`, `cor:six-block-no-nonreal`):
  explicit real action of `opH`, complex $4 \times 4$ matrix representation `sixBlockMatrix`,
  determinant formula `det_sixBlockMatrix_sub_smul`, and absence of real eigenvalues for $Q \neq 0$
  (`ker_opH_inf_su3BlockSix_eq_bot`).
- The $\mathbf{8}^{\oplus 2}$-block (`lem:eight-block`, `eq:eight-block-matrix`,
  `cor:eight-block-quadratic`): real $2 \times 2$ matrix representation `eightBlockMatrix`,
  circle equation `circlePoly`, eigenvalue criterion `exists_nonzero_mem_su3BlockEight_opH_iff`,
  explicit kernel embedding `eightEigEmbed`, and exact $8$-dimensional eigenspace
  (`finrank_ker_opH_inf_su3BlockEight`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_08299

open Module TauCeti TauCeti.CayleyDickson TauCeti.DivisionOctonionReal SpecialHolonomy
open scoped InnerProductSpace TensorProduct Matrix

section SixBlock

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem xi_mem_six_aux (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u x : V} (hx : x ∈ su3SixV V u) :
    xi0 x ∈ su3BlockSix iso u ∧ xi7 iso u x ∈ su3BlockSix iso u ∧
      xi14 iso u x ∈ su3BlockSix iso u ∧ xi27 iso u x ∈ su3BlockSix iso u := by
  rw [su3BlockSix_def]
  exact ⟨Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_sup_left ⟨⟨x, hx⟩, by simp⟩)),
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨⟨x, hx⟩, by simp⟩)),
    Submodule.mem_sup_left (Submodule.mem_sup_right ⟨⟨x, hx⟩, by simp⟩),
    Submodule.mem_sup_right ⟨⟨x, hx⟩, by simp⟩⟩

private theorem crossEnd_neg_left_aux (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (x : V) :
    crossEnd iso (-x) = -crossEnd iso x := by
  rw [← crossEndLM_apply, map_neg, crossEndLM_apply]

/-- Action of $h$ on $\xi_0(x)$ for $x \in u^\perp$. -/
theorem structureOp_xi0 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1) {x : V}
    (hx : x ∈ su3SixV V u) :
    structureOp iso (xi0 x) = -xi0 x - xi7 iso u (crossEnd iso u x) := by
  rw [xi0_def, structureOp_tensorOfReal, xi7_def,
    crossEnd_comp_crossEnd_of_mem_su3SixV iso hu hx, crossEnd_neg_left_aux, tensorOfEnd_neg,
    sub_neg_eq_add]

/-- Action of $h$ on $\xi_7(u, x)$. -/
theorem structureOp_xi7 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (u x : V) :
    structureOp iso (xi7 iso u x) =
      (6 : ℝ) • xi0 (crossEnd iso u x) + (2 : ℝ) • xi7 iso u x := by
  rw [xi7_def, structureOp_crossEnd, xi0_def]

/-- Action of $h$ on $\xi_{14}(u, x)$. -/
theorem structureOp_xi14 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (u x : V) :
    structureOp iso (xi14 iso u x) = (-4 : ℝ) • xi14 iso u x :=
  structureOp_on_g2Rep14 iso (xi14_mem_g2Rep14 iso u x)

/-- Action of $h$ on $\xi_{27}(u, x)$ for $x \in u^\perp$. -/
theorem structureOp_xi27 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u x : V} (hx : x ∈ su3SixV V u) :
    structureOp iso (xi27 iso u x) = 0 :=
  structureOp_on_g2Rep27 iso (xi27_mem_g2Rep27 iso hx)

/-- Action of $H_{u, Q}$ on $\xi_0(x)$ for $x \in u^\perp$. -/
theorem opH_xi0 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1) (Q : ℝ) {x : V}
    (hx : x ∈ su3SixV V u) :
    opH iso u Q (xi0 x) =
      -xi0 x - xi7 iso u (crossEnd iso u x) - (Q / 6 : ℝ) • xi7 iso u x -
        (Q / 3 : ℝ) • xi14 iso u x - (Q / 2 : ℝ) • xi27 iso u x := by
  rw [opH_apply, structureOp_xi0 iso hu hx, rightMulW_xi0]; module

/-- Action of $H_{u, Q}$ on $\xi_7(u, x)$ for $x \in u^\perp$. -/
theorem opH_xi7 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1) (Q : ℝ) {x : V}
    (hx : x ∈ su3SixV V u) :
    opH iso u Q (xi7 iso u x) =
      (6 : ℝ) • xi0 (crossEnd iso u x) + Q • xi0 x + (2 : ℝ) • xi7 iso u x -
        (Q / 2 : ℝ) • xi7 iso u (crossEnd iso u x) + Q • xi14 iso u (crossEnd iso u x) -
        (Q / 2 : ℝ) • xi27 iso u (crossEnd iso u x) := by
  rw [opH_apply, structureOp_xi7, rightMulW_xi7 iso hu hx]; module

/-- Action of $H_{u, Q}$ on $\xi_{14}(u, x)$ for $x \in u^\perp$. -/
theorem opH_xi14 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1) (Q : ℝ) {x : V}
    (hx : x ∈ su3SixV V u) :
    opH iso u Q (xi14 iso u x) =
      Q • xi0 x + (Q / 2 : ℝ) • xi7 iso u (crossEnd iso u x) - (4 : ℝ) • xi14 iso u x -
        (Q / 2 : ℝ) • xi27 iso u (crossEnd iso u x) := by
  rw [opH_apply, structureOp_xi14, rightMulW_xi14 iso hu hx]; module

/-- Action of $H_{u, Q}$ on $\xi_{27}(u, x)$ for $x \in u^\perp$. -/
theorem opH_xi27 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1) (Q : ℝ) {x : V}
    (hx : x ∈ su3SixV V u) :
    opH iso u Q (xi27 iso u x) =
      Q • xi0 x - (Q / 6 : ℝ) • xi7 iso u (crossEnd iso u x) -
        (Q / 3 : ℝ) • xi14 iso u (crossEnd iso u x) +
        (Q / 2 : ℝ) • xi27 iso u (crossEnd iso u x) := by
  rw [opH_apply, structureOp_xi27 iso hx, rightMulW_xi27 iso hu hx]; module

private theorem opH_sixBlock_sub (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1) (Q : ℝ)
    (x0 x7 x14 x27 : su3SixV V u) :
    let J (x : su3SixV V u) : su3SixV V u := ⟨crossEnd iso u x.1, crossEnd_mem_su3SixV iso u x.1⟩
    opH iso u Q (xi0Six V u x0 + xi7Six iso u x7 + xi14Six iso u x14 + xi27Six iso u x27) =
      xi0Six V u (-x0 + (6 : ℝ) • J x7 + Q • x7 + Q • x14 + Q • x27) +
      xi7Six iso u (-(Q / 6 : ℝ) • x0 - J x0 + (2 : ℝ) • x7 - (Q / 2 : ℝ) • J x7 +
        (Q / 2 : ℝ) • J x14 - (Q / 6 : ℝ) • J x27) +
      xi14Six iso u (-(Q / 3 : ℝ) • x0 + Q • J x7 - (4 : ℝ) • x14 - (Q / 3 : ℝ) • J x27) +
      xi27Six iso u (-(Q / 2 : ℝ) • x0 - (Q / 2 : ℝ) • J x7 - (Q / 2 : ℝ) • J x14 +
        (Q / 2 : ℝ) • J x27) := by
  intro J
  simp only [map_add, map_sub, map_neg, map_smul, xi0Six_apply, xi7Six_apply, xi14Six_apply,
    xi27Six_apply, opH_xi0 iso hu Q x0.2, opH_xi7 iso hu Q x7.2, opH_xi14 iso hu Q x14.2,
    opH_xi27 iso hu Q x27.2]
  module

/-- **Lemma `lem:six-block` (real coordinate form)**: explicit action of $H_{u, Q}$ on
$\xi_0(x_0) + \xi_7(x_7) + \xi_{14}(x_{14}) + \xi_{27}(x_{27})$ for
$x_0, x_7, x_{14}, x_{27} \in u^\perp$. -/
theorem opH_sixBlock_coords (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1) (Q : ℝ)
    {x0 x7 x14 x27 : V} (hx0 : x0 ∈ su3SixV V u) (hx7 : x7 ∈ su3SixV V u)
    (hx14 : x14 ∈ su3SixV V u) (hx27 : x27 ∈ su3SixV V u) :
    opH iso u Q (xi0 x0 + xi7 iso u x7 + xi14 iso u x14 + xi27 iso u x27) =
      xi0 (-x0 + (6 : ℝ) • crossEnd iso u x7 + Q • x7 + Q • x14 + Q • x27) +
      xi7 iso u (-(Q / 6 : ℝ) • x0 - crossEnd iso u x0 + (2 : ℝ) • x7 -
        (Q / 2 : ℝ) • crossEnd iso u x7 + (Q / 2 : ℝ) • crossEnd iso u x14 -
        (Q / 6 : ℝ) • crossEnd iso u x27) +
      xi14 iso u (-(Q / 3 : ℝ) • x0 + Q • crossEnd iso u x7 - (4 : ℝ) • x14 -
        (Q / 3 : ℝ) • crossEnd iso u x27) +
      xi27 iso u (-(Q / 2 : ℝ) • x0 - (Q / 2 : ℝ) • crossEnd iso u x7 -
        (Q / 2 : ℝ) • crossEnd iso u x14 + (Q / 2 : ℝ) • crossEnd iso u x27) := by
  simpa only [xi0Six_apply, xi7Six_apply, xi14Six_apply, xi27Six_apply, Submodule.coe_add,
    Submodule.coe_sub, Submodule.coe_neg, SetLike.val_smul] using
    opH_sixBlock_sub iso hu Q ⟨x0, hx0⟩ ⟨x7, hx7⟩ ⟨x14, hx14⟩ ⟨x27, hx27⟩

/-- Invariance of `su3BlockSix` under $H_{u, Q}$. -/
theorem opH_mem_su3BlockSix (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1) (Q : ℝ)
    {w : octW V} (hw : w ∈ su3BlockSix iso u) :
    opH iso u Q w ∈ su3BlockSix iso u := by
  have hstruct : structureOp iso w ∈ su3BlockSix iso u := by
    refine (show su3BlockSix iso u ≤ (su3BlockSix iso u).comap (structureOp iso) from ?_) hw
    conv_lhs => rw [su3BlockSix_def]
    let B := su3BlockSix iso u
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_ <;> rintro _ ⟨x, rfl⟩
    · simp only [Submodule.mem_comap, xi0Six_apply, structureOp_xi0 iso hu x.2]
      exact B.sub_mem (B.neg_mem (xi_mem_six_aux iso x.2).1)
        (xi_mem_six_aux iso (crossEnd_mem_su3SixV iso u x.1)).2.1
    · simp only [Submodule.mem_comap, xi7Six_apply, structureOp_xi7]
      exact B.add_mem (B.smul_mem _ (xi_mem_six_aux iso (crossEnd_mem_su3SixV iso u x.1)).1)
        (B.smul_mem _ (xi_mem_six_aux iso x.2).2.1)
    · simp only [Submodule.mem_comap, xi14Six_apply, structureOp_xi14]
      exact B.smul_mem _ (xi_mem_six_aux iso x.2).2.2.1
    · simp only [Submodule.mem_comap, xi27Six_apply, structureOp_xi27 iso x.2]
      exact B.zero_mem
  rw [opH_apply]
  exact (su3BlockSix iso u).sub_mem hstruct
    ((su3BlockSix iso u).smul_mem Q (rightMulW_mem_su3BlockSix iso hu hw))

private theorem eq_zero_of_sum_four_ortho {w0 w1 w2 w3 : octW V}
    {S0 S1 S2 S3 : Submodule ℝ (octW V)}
    (h0 : w0 ∈ S0) (h1 : w1 ∈ S1) (h2 : w2 ∈ S2) (h3 : w3 ∈ S3)
    (h01 : S0 ⟂ S1) (h02 : S0 ⟂ S2) (h03 : S0 ⟂ S3)
    (h12 : S1 ⟂ S2) (h13 : S1 ⟂ S3) (h23 : S2 ⟂ S3)
    (hsum : w0 + w1 + w2 + w3 = 0) :
    w0 = 0 ∧ w1 = 0 ∧ w2 = 0 ∧ w3 = 0 := by
  have hi {a b : octW V} {S T : Submodule ℝ (octW V)} (hST : S ⟂ T)
      (ha : a ∈ S) (hb : b ∈ T) : ⟪a, b⟫_ℝ = 0 :=
    Submodule.isOrtho_iff_inner_eq.mp hST a ha b hb
  have hs (z : octW V) : ⟪w0, z⟫_ℝ + ⟪w1, z⟫_ℝ + ⟪w2, z⟫_ℝ + ⟪w3, z⟫_ℝ = 0 := by
    simpa only [inner_add_left, inner_zero_left] using congrArg (fun w ↦ ⟪w, z⟫_ℝ) hsum
  have hz {w : octW V} (h : ⟪w, w⟫_ℝ = 0) : w = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp h
  refine ⟨hz ?_, hz ?_, hz ?_, hz ?_⟩
  · have := hs w0; rw [hi h01.symm h1 h0, hi h02.symm h2 h0, hi h03.symm h3 h0] at this; linarith
  · have := hs w1; rw [hi h01 h0 h1, hi h12.symm h2 h1, hi h13.symm h3 h1] at this; linarith
  · have := hs w2; rw [hi h02 h0 h2, hi h12 h1 h2, hi h23.symm h3 h2] at this; linarith
  · have := hs w3; rw [hi h03 h0 h3, hi h13 h1 h3, hi h23 h2 h3] at this; linarith

/-- Uniqueness of coordinates in `su3BlockSix`: the sum of the four $\mathbf{6}$-embeddings
vanishes iff all four coordinates vanish. -/
theorem sixBlock_sum_eq_zero_iff (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1)
    (x0 x7 x14 x27 : su3SixV V u) :
    xi0 x0.1 + xi7 iso u x7.1 + xi14 iso u x14.1 + xi27 iso u x27.1 = 0 ↔
      x0 = 0 ∧ x7 = 0 ∧ x14 = 0 ∧ x27 = 0 := by
  constructor
  · intro hsum
    obtain ⟨hw0, hw7, hw14, hw27⟩ := eq_zero_of_sum_four_ortho
      (xi0_mem_g2Rep7Real x0.1) (xi7_mem_g2Rep7Imag iso u x7.1)
      (xi14_mem_g2Rep14 iso u x14.1) (xi27_mem_g2Rep27 iso x27.2)
      (isOrtho_g2Rep7Real_g2Rep7Imag iso) (isOrtho_g2Rep7Real_g2Rep14 iso)
      (isOrtho_g2Rep7Real_g2Rep27 iso) (isOrtho_g2Rep7Imag_g2Rep14 iso)
      (isOrtho_g2Rep7Imag_g2Rep27 iso) (isOrtho_g2Rep14_g2Rep27 iso) hsum
    exact ⟨xi0Six_injective u (by rw [xi0Six_apply, hw0, map_zero]),
      xi7Six_injective iso hu (by rw [xi7Six_apply, hw7, map_zero]),
      xi14Six_injective iso hu (by rw [xi14Six_apply, hw14, map_zero]),
      xi27Six_injective iso hu (by rw [xi27Six_apply, hw27, map_zero])⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rw [← xi0Six_apply u 0, ← xi7Six_apply iso u 0, ← xi14Six_apply iso u 0,
      ← xi27Six_apply iso u 0, map_zero, map_zero, map_zero, map_zero, add_zero, add_zero,
      add_zero]

/-- Coordinate characterization of membership in `su3BlockSix`. -/
theorem mem_su3BlockSix_iff (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (u : V) {w : octW V} :
    w ∈ su3BlockSix iso u ↔
      ∃ x : Fin 4 → su3SixV V u,
        w = xi0 (x 0).1 + xi7 iso u (x 1).1 + xi14 iso u (x 2).1 + xi27 iso u (x 3).1 := by
  constructor
  · intro hw
    rw [su3BlockSix_def] at hw
    obtain ⟨w1, hw1, w27, hw27, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨w2, hw2, w14, hw14, rfl⟩ := Submodule.mem_sup.mp hw1
    obtain ⟨w0, hw0, w7, hw7, rfl⟩ := Submodule.mem_sup.mp hw2
    obtain ⟨x0, rfl⟩ := hw0; obtain ⟨x7, rfl⟩ := hw7
    obtain ⟨x14, rfl⟩ := hw14; obtain ⟨x27, rfl⟩ := hw27
    exact ⟨![x0, x7, x14, x27], by simp⟩
  · rintro ⟨x, rfl⟩
    let B := su3BlockSix iso u
    exact B.add_mem (B.add_mem (B.add_mem (xi_mem_six_aux iso (x 0).2).1
      (xi_mem_six_aux iso (x 1).2).2.1) (xi_mem_six_aux iso (x 2).2).2.2.1)
      (xi_mem_six_aux iso (x 3).2).2.2.2

/-- Every element of `su3BlockSix` admits a unique tuple of coordinates in `Fin 4 → su3SixV V u`. -/
theorem existsUnique_mem_su3BlockSix (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1)
    {w : octW V} (hw : w ∈ su3BlockSix iso u) :
    ∃! x : Fin 4 → su3SixV V u,
      w = xi0 (x 0).1 + xi7 iso u (x 1).1 + xi14 iso u (x 2).1 + xi27 iso u (x 3).1 := by
  obtain ⟨x, hx⟩ := (mem_su3BlockSix_iff iso u).mp hw
  refine ⟨x, hx, fun y hy ↦ ?_⟩
  have hsub : xi0 (y 0 - x 0).1 + xi7 iso u (y 1 - x 1).1 +
      xi14 iso u (y 2 - x 2).1 + xi27 iso u (y 3 - x 3).1 = 0 := by
    rw [← xi0Six_apply u, ← xi7Six_apply iso u, ← xi14Six_apply iso u, ← xi27Six_apply iso u,
      map_sub, map_sub, map_sub, map_sub, xi0Six_apply, xi0Six_apply, xi7Six_apply, xi7Six_apply,
      xi14Six_apply, xi14Six_apply, xi27Six_apply, xi27Six_apply]
    calc
      (xi0 (y 0).1 - xi0 (x 0).1) + (xi7 iso u (y 1).1 - xi7 iso u (x 1).1) +
          (xi14 iso u (y 2).1 - xi14 iso u (x 2).1) +
          (xi27 iso u (y 3).1 - xi27 iso u (x 3).1)
        = (xi0 (y 0).1 + xi7 iso u (y 1).1 + xi14 iso u (y 2).1 + xi27 iso u (y 3).1) -
          (xi0 (x 0).1 + xi7 iso u (x 1).1 + xi14 iso u (x 2).1 + xi27 iso u (x 3).1) := by abel
      _ = 0 := by rw [← hy, ← hx, sub_self]
  obtain ⟨h0, h1, h2, h3⟩ := (sixBlock_sum_eq_zero_iff iso hu _ _ _ _).mp hsub
  funext i; fin_cases i
  · exact sub_eq_zero.mp h0
  · exact sub_eq_zero.mp h1
  · exact sub_eq_zero.mp h2
  · exact sub_eq_zero.mp h3

/-! ### Complex $4 \times 4$ matrix representation and characteristic polynomial -/

/-- The $h$-part matrix on the $\mathbf{6}^{\oplus 4}$-multiplicity space (`eq:h6matrix`). -/
def sixBlockHMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  !![-1, 6 * Complex.I, 0, 0;
     -Complex.I, 2, 0, 0;
     0, 0, -4, 0;
     0, 0, 0, 0]

theorem sixBlockHMatrix_def :
    sixBlockHMatrix =
      !![-1, 6 * Complex.I, 0, 0;
         -Complex.I, 2, 0, 0;
         0, 0, -4, 0;
         0, 0, 0, 0] := by
  simp only [sixBlockHMatrix]

/-- The $R_{\hat u}$-part matrix on the $\mathbf{6}^{\oplus 4}$-multiplicity space
(`eq:six-block-Ru-matrix`). -/
def sixBlockRuMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, -1, -1, -1;
     1 / 6, Complex.I / 2, -Complex.I / 2, Complex.I / 6;
     1 / 3, -Complex.I, 0, Complex.I / 3;
     1 / 2, Complex.I / 2, Complex.I / 2, -Complex.I / 2]

theorem sixBlockRuMatrix_def :
    sixBlockRuMatrix =
      !![0, -1, -1, -1;
         1 / 6, Complex.I / 2, -Complex.I / 2, Complex.I / 6;
         1 / 3, -Complex.I, 0, Complex.I / 3;
         1 / 2, Complex.I / 2, Complex.I / 2, -Complex.I / 2] := by
  simp only [sixBlockRuMatrix]

/-- The complex $4 \times 4$ matrix $M_{\mathbf{6}}(Q) = [h] - Q [R_{\hat u}]$ representing
$H_{u, Q}$ on the $\mathbf{6}^{\oplus 4}$-block (`eq:six-block-matrix`). -/
def sixBlockMatrix (Q : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  sixBlockHMatrix - (Q : ℂ) • sixBlockRuMatrix

theorem sixBlockMatrix_def (Q : ℝ) :
    sixBlockMatrix Q = sixBlockHMatrix - (Q : ℂ) • sixBlockRuMatrix := by
  simp only [sixBlockMatrix]

/-- Entrywise form of `sixBlockMatrix Q` matching `eq:six-block-matrix`. -/
theorem sixBlockMatrix_eq (Q : ℝ) :
    sixBlockMatrix Q =
      !![-1, (Q : ℂ) + 6 * Complex.I, (Q : ℂ), (Q : ℂ);
         -(Q : ℂ) / 6 - Complex.I, 2 - Complex.I * (Q : ℂ) / 2,
           Complex.I * (Q : ℂ) / 2, -Complex.I * (Q : ℂ) / 6;
         -(Q : ℂ) / 3, Complex.I * (Q : ℂ), -4, -Complex.I * (Q : ℂ) / 3;
         -(Q : ℂ) / 2, -Complex.I * (Q : ℂ) / 2,
           -Complex.I * (Q : ℂ) / 2, Complex.I * (Q : ℂ) / 2] := by
  ext i j
  rw [sixBlockMatrix_def, sixBlockHMatrix_def, sixBlockRuMatrix_def]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Transport a tuple of four vectors in $u^\perp = \mathbf{6}$ to complex $3$-space
`UnitImagPerp (iso u) _`. -/
def sixCoordsToComplex (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1)
    (x : Fin 4 → su3SixV V u) :
    Fin 4 → UnitImagPerp (iso u) (by rw [iso.norm_map]; exact hu) :=
  fun i ↦ su3SixEquivUnitImagPerp iso u hu (x i)

@[simp]
theorem sixCoordsToComplex_apply (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1)
    (x : Fin 4 → su3SixV V u) (i : Fin 4) :
    sixCoordsToComplex iso hu x i = su3SixEquivUnitImagPerp iso u hu (x i) := by
  simp only [sixCoordsToComplex]

/-- **Lemma `lem:six-block` (eigenvalue equivalence)**: on `su3BlockSix`, the real eigenvalue
equation $H_{u, Q}(\hat w) = \mu \hat w$ is equivalent to the complex $4 \times 4$ linear system
$(M_{\mathbf{6}}(Q) - \mu I) z = 0$ on `UnitImagPerp (iso u) _`. -/
theorem opH_sixBlock_eq_smul_iff (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1)
    (μ Q : ℝ) (x : Fin 4 → su3SixV V u) :
    opH iso u Q (xi0 (x 0).1 + xi7 iso u (x 1).1 + xi14 iso u (x 2).1 + xi27 iso u (x 3).1) =
        μ • (xi0 (x 0).1 + xi7 iso u (x 1).1 + xi14 iso u (x 2).1 + xi27 iso u (x 3).1) ↔
      ∀ i : Fin 4,
        ∑ j : Fin 4, (sixBlockMatrix Q - (μ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) i j •
          sixCoordsToComplex iso hu x j = 0 := by
  let S := su3SixV V u
  let Jx (k : Fin 4) : S := ⟨crossEnd iso u (x k).1, crossEnd_mem_su3SixV iso u (x k).1⟩
  let y0 : S := -(x 0) + (6 : ℝ) • Jx 1 + Q • x 1 + Q • x 2 + Q • x 3 - μ • x 0
  let y1 : S := -(Q / 6 : ℝ) • x 0 - Jx 0 + (2 : ℝ) • x 1 - (Q / 2 : ℝ) • Jx 1 +
    (Q / 2 : ℝ) • Jx 2 - (Q / 6 : ℝ) • Jx 3 - μ • x 1
  let y2 : S := -(Q / 3 : ℝ) • x 0 + Q • Jx 1 - (4 : ℝ) • x 2 - (Q / 3 : ℝ) • Jx 3 - μ • x 2
  let y3 : S := -(Q / 2 : ℝ) • x 0 - (Q / 2 : ℝ) • Jx 1 - (Q / 2 : ℝ) • Jx 2 +
    (Q / 2 : ℝ) • Jx 3 - μ • x 3
  have hdiff :
      opH iso u Q (xi0 (x 0).1 + xi7 iso u (x 1).1 + xi14 iso u (x 2).1 + xi27 iso u (x 3).1) -
          μ • (xi0 (x 0).1 + xi7 iso u (x 1).1 + xi14 iso u (x 2).1 + xi27 iso u (x 3).1) =
        xi0 y0.1 + xi7 iso u y1.1 + xi14 iso u y2.1 + xi27 iso u y3.1 := by
    have hact := opH_sixBlock_sub iso hu Q (x 0) (x 1) (x 2) (x 3)
    rw [← xi0Six_apply u (x 0), ← xi7Six_apply iso u (x 1), ← xi14Six_apply iso u (x 2),
      ← xi27Six_apply iso u (x 3), hact, ← xi0Six_apply u y0, ← xi7Six_apply iso u y1,
      ← xi14Six_apply iso u y2, ← xi27Six_apply iso u y3]
    dsimp only [y0, y1, y2, y3, Jx]
    simp only [map_sub, map_smul, smul_add]
    abel
  rw [← sub_eq_zero, hdiff, sixBlock_sum_eq_zero_iff iso hu y0 y1 y2 y3]
  let e := su3SixEquivUnitImagPerp iso u hu
  let z (j : Fin 4) := sixCoordsToComplex iso hu x j
  have he (y : S) : y = 0 ↔ e y = 0 :=
    ⟨fun h ↦ by rw [h, map_zero], fun h ↦ e.injective (h.trans (map_zero e).symm)⟩
  have heJ (k : Fin 4) : e (Jx k) = Complex.I • z k :=
    su3SixEquivUnitImagPerp_crossEnd iso u hu (x k)
  have hcoe (r : ℝ) (w : UnitImagPerp (iso u) (by rw [iso.norm_map]; exact hu)) :
      r • w = (r : ℂ) • w :=
    (algebraMap_smul ℂ r w).symm
  have hr0 : e y0 = ∑ j : Fin 4,
      (sixBlockMatrix Q - (μ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) 0 j • z j := by
    simp only [Fin.isValue, map_sub, map_add, map_neg, map_smul, heJ, sixCoordsToComplex_apply,
      sixBlockMatrix_eq, Matrix.sub_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.cons_val, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four, ne_eq, Fin.reduceEq, zero_ne_one,
      not_false_eq_true, Matrix.one_apply_ne, Matrix.one_apply_eq, mul_zero, sub_zero, mul_one,
      hcoe, e, z, y0]
    module
  have hr1 : e y1 = ∑ j : Fin 4,
      (sixBlockMatrix Q - (μ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) 1 j • z j := by
    simp only [Fin.isValue, neg_smul, map_sub, map_add, map_neg, map_smul, heJ,
      sixCoordsToComplex_apply, sixBlockMatrix_eq, Matrix.sub_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four, ne_eq,
      Fin.reduceEq, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne, Matrix.one_apply_eq,
      mul_zero, sub_zero, mul_one, hcoe, Complex.ofReal_div, Complex.ofReal_ofNat, e, z, y1]
    module
  have hr2 : e y2 = ∑ j : Fin 4,
      (sixBlockMatrix Q - (μ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) 2 j • z j := by
    simp only [Fin.isValue, neg_smul, map_sub, map_add, map_neg, map_smul, heJ,
      sixCoordsToComplex_apply, sixBlockMatrix_eq, Matrix.sub_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four, ne_eq,
      Fin.reduceEq, not_false_eq_true, Matrix.one_apply_ne, Matrix.one_apply_eq, mul_zero,
      sub_zero, mul_one, hcoe, Complex.ofReal_div, Complex.ofReal_ofNat, e, z, y2]
    module
  have hr3 : e y3 = ∑ j : Fin 4,
      (sixBlockMatrix Q - (μ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) 3 j • z j := by
    simp only [Fin.isValue, neg_smul, map_sub, map_add, map_neg, map_smul, heJ,
      sixCoordsToComplex_apply, sixBlockMatrix_eq, Matrix.sub_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val, Matrix.cons_val_one,
      Matrix.cons_val_zero, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four, ne_eq,
      Fin.reduceEq, not_false_eq_true, Matrix.one_apply_ne, Matrix.one_apply_eq, mul_zero,
      sub_zero, mul_one, hcoe, Complex.ofReal_div, Complex.ofReal_ofNat, e, z, y3]
    module
  rw [he y0, he y1, he y2, he y3, hr0, hr1, hr2, hr3]
  exact ⟨fun ⟨h0, h1, h2, h3⟩ i ↦ by fin_cases i <;> assumption,
    fun h ↦ ⟨h 0, h 1, h 2, h 3⟩⟩

/-- Matrix-vector form of `opH_sixBlock_eq_smul_iff` in the $\mathrm{SU}(3)$-adapted complex
orthonormal basis `su3Basis (iso u) _`. -/
theorem sixBlockMatrix_mulVec_eq_zero_iff (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1)
    (μ Q : ℝ) (x : Fin 4 → su3SixV V u) :
    opH iso u Q (xi0 (x 0).1 + xi7 iso u (x 1).1 + xi14 iso u (x 2).1 + xi27 iso u (x 3).1) =
        μ • (xi0 (x 0).1 + xi7 iso u (x 1).1 + xi14 iso u (x 2).1 + xi27 iso u (x 3).1) ↔
      ∀ k : Fin 3,
        (sixBlockMatrix Q - (μ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) *ᵥ
          (fun j : Fin 4 ↦
            (su3Basis (iso u) (by rw [iso.norm_map]; exact hu)).repr
              (sixCoordsToComplex iso hu x j) k) = 0 := by
  let b := su3Basis (iso u) (by rw [iso.norm_map]; exact hu)
  rw [opH_sixBlock_eq_smul_iff iso hu μ Q x]
  constructor
  · intro hall k
    ext i
    have hi := congrArg (fun v ↦ (b.repr v).ofLp k) (hall i)
    simpa [Matrix.mulVec, dotProduct] using hi
  · intro hmv i
    apply b.repr.injective
    ext k
    have hki := congrFun (hmv k) i
    simpa [Matrix.mulVec, dotProduct] using hki

/-- Characteristic polynomial $p_{\mathbf{6}}(\mu, Q) = \det(M_{\mathbf{6}}(Q) - \mu I)$ of the
$\mathbf{6}^{\oplus 4}$-block (`eq:six-block-characteristic-polynomial`). -/
def sixBlockPoly (μ Q : ℝ) : ℂ :=
  ((μ ^ 4 + 3 * μ ^ 3 + (2 * Q ^ 2 - 12) * μ ^ 2 + (3 * Q ^ 2 - 32) * μ +
      Q ^ 4 + 4 * Q ^ 2 : ℝ) : ℂ) +
    ((Q * (3 * Q ^ 2 + 3 * μ ^ 2 + 16 * μ + 16) : ℝ) : ℂ) * Complex.I

theorem sixBlockPoly_def (μ Q : ℝ) :
    sixBlockPoly μ Q =
      ((μ ^ 4 + 3 * μ ^ 3 + (2 * Q ^ 2 - 12) * μ ^ 2 + (3 * Q ^ 2 - 32) * μ +
          Q ^ 4 + 4 * Q ^ 2 : ℝ) : ℂ) +
        ((Q * (3 * Q ^ 2 + 3 * μ ^ 2 + 16 * μ + 16) : ℝ) : ℂ) * Complex.I := by
  simp only [sixBlockPoly]

/-- Determinant formula (`eq:six-block-characteristic-polynomial`):
$\det(M_{\mathbf{6}}(Q) - \mu I) = p_{\mathbf{6}}(\mu, Q)$. -/
theorem det_sixBlockMatrix_sub_smul (μ Q : ℝ) :
    (sixBlockMatrix Q - (μ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)).det = sixBlockPoly μ Q := by
  let M : Matrix (Fin 4) (Fin 4) ℂ :=
    sixBlockMatrix Q - (μ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)
  have h00 : M 0 0 = -1 - (μ : ℂ) := by simp [M, sixBlockMatrix_eq]
  have h01 : M 0 1 = (Q : ℂ) + 6 * Complex.I := by simp [M, sixBlockMatrix_eq]
  have h02 : M 0 2 = (Q : ℂ) := by simp [M, sixBlockMatrix_eq]
  have h03 : M 0 3 = (Q : ℂ) := by simp [M, sixBlockMatrix_eq]
  have h10 : M 1 0 = -(Q : ℂ) / 6 - Complex.I := by simp [M, sixBlockMatrix_eq]
  have h11 : M 1 1 = 2 - Complex.I * (Q : ℂ) / 2 - (μ : ℂ) := by simp [M, sixBlockMatrix_eq]
  have h12 : M 1 2 = Complex.I * (Q : ℂ) / 2 := by simp [M, sixBlockMatrix_eq]
  have h13 : M 1 3 = -Complex.I * (Q : ℂ) / 6 := by simp [M, sixBlockMatrix_eq]
  have h20 : M 2 0 = -(Q : ℂ) / 3 := by simp [M, sixBlockMatrix_eq]
  have h21 : M 2 1 = Complex.I * (Q : ℂ) := by simp [M, sixBlockMatrix_eq]
  have h22 : M 2 2 = -4 - (μ : ℂ) := by simp [M, sixBlockMatrix_eq]
  have h23 : M 2 3 = -Complex.I * (Q : ℂ) / 3 := by simp [M, sixBlockMatrix_eq]
  have h30 : M 3 0 = -(Q : ℂ) / 2 := by simp [M, sixBlockMatrix_eq]
  have h31 : M 3 1 = -Complex.I * (Q : ℂ) / 2 := by simp [M, sixBlockMatrix_eq]
  have h32 : M 3 2 = -Complex.I * (Q : ℂ) / 2 := by simp [M, sixBlockMatrix_eq]
  have h33 : M 3 3 = Complex.I * (Q : ℂ) / 2 - (μ : ℂ) := by simp [M, sixBlockMatrix_eq]
  change M.det = sixBlockPoly μ Q
  rw [Matrix.det_fin_four, h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23,
    h30, h31, h32, h33, sixBlockPoly_def]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
      Complex.div_ofNat_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im, Complex.div_ofNat_im]
    ring
  · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re,
      Complex.div_ofNat_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.one_re, Complex.one_im,
      Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.neg_im, Complex.div_ofNat_im]
    ring

/-- For real $\mu$ and $Q \neq 0$, the characteristic polynomial $p_{\mathbf{6}}(\mu, Q)$ never
vanishes (`cor:six-block-no-nonreal`). -/
theorem sixBlockPoly_ne_zero_of_ne_zero {μ Q : ℝ} (hQ : Q ≠ 0) :
    sixBlockPoly μ Q ≠ 0 := by
  intro h0
  rw [sixBlockPoly_def] at h0
  have hre : μ ^ 4 + 3 * μ ^ 3 + (2 * Q ^ 2 - 12) * μ ^ 2 + (3 * Q ^ 2 - 32) * μ +
      Q ^ 4 + 4 * Q ^ 2 = 0 := by
    have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_re] at this
    linarith
  have him : Q * (3 * Q ^ 2 + 3 * μ ^ 2 + 16 * μ + 16) = 0 := by
    have := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.zero_im, mul_one, zero_mul, add_zero, zero_add] at this
    exact this
  have hQ2 : 3 * Q ^ 2 + 3 * μ ^ 2 + 16 * μ + 16 = 0 :=
    (mul_eq_zero.mp him).resolve_left hQ
  have hfac : -16 * (μ + 4) * (2 * μ - 1) = 0 := by
    have hid : -16 * (μ + 4) * (2 * μ - 1) =
        9 * (μ ^ 4 + 3 * μ ^ 3 + (2 * Q ^ 2 - 12) * μ ^ 2 + (3 * Q ^ 2 - 32) * μ +
          Q ^ 4 + 4 * Q ^ 2) -
        (3 * Q ^ 2 + 3 * μ ^ 2 + 16 * μ + 16) * (3 * Q ^ 2 + 3 * μ ^ 2 - 7 * μ - 4) := by ring
    rw [hid, hre, hQ2]; ring
  rcases mul_eq_zero.mp (show (μ + 4) * (2 * μ - 1) = 0 by linarith) with hμ | hμ
  · exact hQ (sq_eq_zero_iff.mp (by nlinarith))
  · nlinarith

/-- **Corollary `cor:six-block-no-nonreal` (elementwise)**: for $Q \neq 0$, the only eigenvector
of $H_{u, Q}$ in `su3BlockSix` for a real eigenvalue $\mu$ is $0$. -/
theorem eq_zero_of_opH_eq_smul_su3BlockSix (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1)
    {Q : ℝ} (hQ : Q ≠ 0) (μ : ℝ) {w : octW V} (hw : w ∈ su3BlockSix iso u)
    (heig : opH iso u Q w = μ • w) : w = 0 := by
  obtain ⟨x, rfl⟩ := (mem_su3BlockSix_iff iso u).mp hw
  have hmv := (sixBlockMatrix_mulVec_eq_zero_iff iso hu μ Q x).mp heig
  let M : Matrix (Fin 4) (Fin 4) ℂ :=
    sixBlockMatrix Q - (μ : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)
  have hdet : M.det ≠ 0 := by
    rw [det_sixBlockMatrix_sub_smul]
    exact sixBlockPoly_ne_zero_of_ne_zero hQ
  have hcol (k : Fin 3) :
      (fun j : Fin 4 ↦
        (su3Basis (iso u) (by rw [iso.norm_map]; exact hu)).repr
          (sixCoordsToComplex iso hu x j) k) = 0 := by
    have h1 : M.adjugate *ᵥ (M *ᵥ (fun j : Fin 4 ↦
        (su3Basis (iso u) (by rw [iso.norm_map]; exact hu)).repr
          (sixCoordsToComplex iso hu x j) k)) = 0 := by
      rw [hmv k, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
    ext j
    have hj := congrFun h1 j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
    exact (mul_eq_zero.mp hj).resolve_left hdet
  have hx0 (j : Fin 4) : x j = 0 := by
    apply (su3SixEquivUnitImagPerp iso u hu).injective
    rw [map_zero]
    apply (su3Basis (iso u) (by rw [iso.norm_map]; exact hu)).repr.injective
    ext k
    simpa [sixCoordsToComplex_apply] using congrFun (hcol k) j
  exact (sixBlock_sum_eq_zero_iff iso hu (x 0) (x 1) (x 2) (x 3)).mpr
    ⟨hx0 0, hx0 1, hx0 2, hx0 3⟩

/-- **Corollary `cor:six-block-no-nonreal` (submodule form)**: for $Q \neq 0$ and any real $\mu$,
$\ker(H_{u, Q} - \mu\,\mathrm{id}) \cap \mathbf{6}^{\oplus 4} = \{0\}$. -/
theorem ker_opH_inf_su3BlockSix_eq_bot (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1)
    {Q : ℝ} (hQ : Q ≠ 0) (μ : ℝ) :
    LinearMap.ker (opH iso u Q - μ • LinearMap.id) ⊓ su3BlockSix iso u = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w hw
  obtain ⟨hker, hsix⟩ := Submodule.mem_inf.mp hw
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at hker
  exact eq_zero_of_opH_eq_smul_su3BlockSix iso hu hQ μ hsix hker

end SixBlock

section EightBlock

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem fdV_bse (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : FiniteDimensional ℝ V :=
  iso.symm.toLinearEquiv.finiteDimensional

/-- The $2 \times 2$ real matrix $M_{\mathbf{8}}(Q)$ representing $H_{u, Q}$ on the
$\mathbf{8}^{\oplus 2}$-block (`eq:eight-block-matrix`). -/
def eightBlockMatrix (Q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, Q; -Q, -4]

theorem eightBlockMatrix_def (Q : ℝ) :
    eightBlockMatrix Q = !![0, Q; -Q, -4] := by
  simp only [eightBlockMatrix]

/-- Action of $R_{\hat u}$ on $\alpha \in \mathbf{8} \subset S^2_0(u^\perp)$:
$R_{\hat u}(\alpha) = \omega_\alpha$. -/
theorem rightMulW_su3EightSymm (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} {s : V →ₗ[ℝ] V}
    (hs : s ∈ su3EightSymm iso u) :
    rightMulW V (iso u).1 (tensorOfEnd iso s) = tensorOfEnd iso (omegaEnd iso u s) := by
  have hsu : s u = 0 := ((mem_su3EightSymm_iff iso u).mp hs).2.1
  rw [rightMulW_tensorOfEnd, hsu, tensorOfReal_zero, neg_zero, zero_add, omegaEnd_def]

/-- Action of $R_{\hat u}$ on $\omega_\beta \in \mathbf{8} \subset \mathfrak{g}_2$:
$R_{\hat u}(\omega_\beta) = -\beta$. -/
theorem rightMulW_omegaEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1) {s : V →ₗ[ℝ] V}
    (hs : s ∈ su3EightSymm iso u) :
    rightMulW V (iso u).1 (tensorOfEnd iso (omegaEnd iso u s)) = -tensorOfEnd iso s := by
  have hu0 : omegaEnd iso u s u = 0 := by rw [omegaEnd_apply, crossEnd_self, map_zero]
  rw [rightMulW_tensorOfEnd, hu0, tensorOfReal_zero, neg_zero, zero_add,
    omegaEnd_comp_crossEnd iso hu hs, tensorOfEnd_neg]

/-- **Lemma `lem:eight-block`**: action of $H_{u, Q}$ on $\alpha + \omega_\beta \in
\mathbf{8}^{\oplus 2}$. -/
theorem opH_eightBlock (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1) (Q : ℝ)
    {α β : V →ₗ[ℝ] V} (hα : α ∈ su3EightSymm iso u) (hβ : β ∈ su3EightSymm iso u) :
    opH iso u Q (tensorOfEnd iso α + tensorOfEnd iso (omegaEnd iso u β)) =
      tensorOfEnd iso (Q • β) -
        tensorOfEnd iso (Q • omegaEnd iso u α + (4 : ℝ) • omegaEnd iso u β) := by
  have hα27 : tensorOfEnd iso α ∈ g2Rep27 iso :=
    (mem_g2Rep27_iff iso).mpr ⟨α, ((mem_su3EightSymm_iff iso u).mp hα).1, rfl⟩
  have hβ14 : tensorOfEnd iso (omegaEnd iso u β) ∈ g2Rep14 iso :=
    (mem_g2Rep14_iff iso).mpr
      ⟨omegaEnd iso u β,
        ((mem_su3EightSkew_iff iso u).mp (omegaEnd_mem_su3EightSkew iso hu hβ)).1, rfl⟩
  rw [opH_apply, map_add, map_add, structureOp_on_g2Rep27 iso hα27,
    structureOp_on_g2Rep14 iso hβ14, rightMulW_su3EightSymm iso hα,
    rightMulW_omegaEnd iso hu hβ, tensorOfEnd_add, tensorOfEnd_smul, tensorOfEnd_smul,
    tensorOfEnd_smul]
  module

/-- Uniqueness of coordinates in `su3BlockEight`. -/
theorem eightBlock_sum_eq_zero_iff (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1)
    (α β : su3EightSymm iso u) :
    tensorOfEnd iso α.1 + tensorOfEnd iso (omegaEnd iso u β.1) = 0 ↔ α = 0 ∧ β = 0 := by
  constructor
  · intro hsum
    have hα27 : tensorOfEnd iso α.1 ∈ g2Rep27 iso :=
      (mem_g2Rep27_iff iso).mpr ⟨α.1, ((mem_su3EightSymm_iff iso u).mp α.2).1, rfl⟩
    have hβ14 : tensorOfEnd iso (omegaEnd iso u β.1) ∈ g2Rep14 iso :=
      (mem_g2Rep14_iff iso).mpr
        ⟨omegaEnd iso u β.1,
          ((mem_su3EightSkew_iff iso u).mp (omegaEnd_mem_su3EightSkew iso hu β.2)).1, rfl⟩
    have hortho : ⟪tensorOfEnd iso (omegaEnd iso u β.1), tensorOfEnd iso α.1⟫_ℝ = 0 :=
      Submodule.isOrtho_iff_inner_eq.mp (isOrtho_g2Rep14_g2Rep27 iso) _ hβ14 _ hα27
    have hαw : tensorOfEnd iso α.1 = 0 := by
      refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
      have h := congrArg (fun z ↦ ⟪z, tensorOfEnd iso α.1⟫_ℝ) hsum
      simp only [inner_add_left, inner_zero_left, hortho, add_zero] at h
      exact h
    have hβw : tensorOfEnd iso (omegaEnd iso u β.1) = 0 := by simpa [hαw] using hsum
    refine ⟨Subtype.ext (tensorOfEnd_injective iso (by simpa using hαw)), ?_⟩
    apply (omegaEndEquiv iso hu).injective
    apply Subtype.ext
    rw [omegaEndEquiv_apply, map_zero]
    exact tensorOfEnd_injective iso (by simpa using hβw)
  · rintro ⟨rfl, rfl⟩
    have h0 : omegaEnd iso u 0 = 0 := by ext v; simp
    simp [h0]

/-- Coordinate characterization of membership in `su3BlockEight`. -/
theorem mem_su3BlockEight_iff (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1) {w : octW V} :
    w ∈ su3BlockEight iso u ↔
      ∃ α β : su3EightSymm iso u,
        w = tensorOfEnd iso α.1 + tensorOfEnd iso (omegaEnd iso u β.1) := by
  constructor
  · intro hw
    rw [su3BlockEight_def] at hw
    obtain ⟨A, hA, rfl⟩ := hw
    obtain ⟨s, hs, B, hB, rfl⟩ := Submodule.mem_sup.mp hA
    let β := (omegaEndEquiv iso hu).symm ⟨B, hB⟩
    have hBβ : omegaEnd iso u β.1 = B := by
      simpa only [omegaEndEquiv_apply] using
        congrArg Subtype.val ((omegaEndEquiv iso hu).apply_symm_apply ⟨B, hB⟩)
    exact ⟨⟨s, hs⟩, β, by rw [tensorOfEndLM_apply, tensorOfEnd_add, hBβ]⟩
  · rintro ⟨α, β, rfl⟩
    rw [su3BlockEight_def]
    exact ⟨α.1 + omegaEnd iso u β.1, Submodule.add_mem_sup α.2
      (omegaEnd_mem_su3EightSkew iso hu β.2), by rw [tensorOfEndLM_apply, tensorOfEnd_add]⟩

/-- Invariance of `su3BlockEight` under $H_{u, Q}$. -/
theorem opH_mem_su3BlockEight (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1) (Q : ℝ)
    {w : octW V} (hw : w ∈ su3BlockEight iso u) :
    opH iso u Q w ∈ su3BlockEight iso u := by
  obtain ⟨α, β, rfl⟩ := (mem_su3BlockEight_iff iso hu).mp hw
  rw [opH_eightBlock iso hu Q α.2 β.2, mem_su3BlockEight_iff iso hu]
  refine ⟨Q • β, -(Q • α + (4 : ℝ) • β), ?_⟩
  have h1 : omegaEnd iso u (-(Q • α + (4 : ℝ) • β)).1 =
      -(Q • omegaEnd iso u α.1 + (4 : ℝ) • omegaEnd iso u β.1) := by
    ext v; simp [omegaEnd_apply]
  rw [h1, tensorOfEnd_neg, sub_eq_add_neg]
  rfl

/-- The circle polynomial $Q^2 + \mu^2 + 4\mu$ governing the $\mathbf{8}^{\oplus 2}$-block
(`cor:eight-block-quadratic`). -/
def circlePoly (μ Q : ℝ) : ℝ := Q ^ 2 + μ ^ 2 + 4 * μ

theorem circlePoly_def (μ Q : ℝ) : circlePoly μ Q = Q ^ 2 + μ ^ 2 + 4 * μ := by
  simp only [circlePoly]

/-- Completed-square form of `circlePoly`: $Q^2 + \mu^2 + 4\mu = (\mu + 2)^2 + Q^2 - 4$. -/
theorem circlePoly_eq (μ Q : ℝ) : circlePoly μ Q = (μ + 2) ^ 2 + Q ^ 2 - 4 := by
  rw [circlePoly_def]; ring

/-- Determinant of $M_{\mathbf{8}}(Q) - \mu I$ equals `circlePoly μ Q`. -/
theorem det_eightBlockMatrix_sub_smul (μ Q : ℝ) :
    (eightBlockMatrix Q - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = circlePoly μ Q := by
  simp only [eightBlockMatrix_def, circlePoly_def, Matrix.det_fin_two, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
  norm_num; ring

private theorem opH_eightBlock_eq_smul_iff (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1)
    (μ Q : ℝ) (α β : su3EightSymm iso u) :
    opH iso u Q (tensorOfEnd iso α.1 + tensorOfEnd iso (omegaEnd iso u β.1)) =
        μ • (tensorOfEnd iso α.1 + tensorOfEnd iso (omegaEnd iso u β.1)) ↔
      Q • β - μ • α = 0 ∧ -(Q • α) - (μ + 4) • β = 0 := by
  have hdiff :
      opH iso u Q (tensorOfEnd iso α.1 + tensorOfEnd iso (omegaEnd iso u β.1)) -
          μ • (tensorOfEnd iso α.1 + tensorOfEnd iso (omegaEnd iso u β.1)) =
        tensorOfEnd iso (Q • β - μ • α).1 +
          tensorOfEnd iso (omegaEnd iso u (-(Q • α) - (μ + 4) • β).1) := by
    rw [opH_eightBlock iso hu Q α.2 β.2]
    have h1 : (Q • β - μ • α).1 = Q • β.1 - μ • α.1 := rfl
    have h2 : omegaEnd iso u (-(Q • α) - (μ + 4) • β).1 =
        -(Q • omegaEnd iso u α.1 + (4 : ℝ) • omegaEnd iso u β.1) -
          μ • omegaEnd iso u β.1 := by
      ext v
      simp only [Submodule.coe_sub, Submodule.coe_neg, SetLike.val_smul, omegaEnd_apply,
        LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply]
      module
    simp only [h1, h2, tensorOfEnd_sub, tensorOfEnd_neg, tensorOfEnd_add, tensorOfEnd_smul,
      smul_add]
    module
  rw [← sub_eq_zero, hdiff, eightBlock_sum_eq_zero_iff iso hu]

/-- **Corollary `cor:eight-block-quadratic`**: $H_{u, Q}$ has a nonzero $\mu$-eigenvector in the
$\mathbf{8}^{\oplus 2}$-block iff $Q^2 + \mu^2 + 4\mu = 0$. -/
theorem exists_nonzero_mem_su3BlockEight_opH_iff (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V}
    (hu : ‖u‖ = 1) (μ Q : ℝ) :
    (∃ w ∈ su3BlockEight iso u, w ≠ 0 ∧ opH iso u Q w = μ • w) ↔ circlePoly μ Q = 0 := by
  constructor
  · rintro ⟨w, hw, hwne, heig⟩
    obtain ⟨α, β, rfl⟩ := (mem_su3BlockEight_iff iso hu).mp hw
    obtain ⟨h1, h2⟩ := (opH_eightBlock_eq_smul_iff iso hu μ Q α β).mp heig
    have hne : α ≠ 0 ∨ β ≠ 0 := by
      by_contra hboth; push Not at hboth
      exact hwne ((eightBlock_sum_eq_zero_iff iso hu α β).mpr hboth)
    have hα : circlePoly μ Q • α = 0 := by
      calc circlePoly μ Q • α
          = -Q • (-(Q • α) - (μ + 4) • β) - (μ + 4) • (Q • β - μ • α) := by
            rw [circlePoly_def]; module
        _ = 0 := by rw [h1, h2, smul_zero, smul_zero, sub_self]
    have hβ : circlePoly μ Q • β = 0 := by
      calc circlePoly μ Q • β
          = -μ • (-(Q • α) - (μ + 4) • β) + Q • (Q • β - μ • α) := by
            rw [circlePoly_def]; module
        _ = 0 := by rw [h1, h2, smul_zero, smul_zero, add_zero]
    rcases hne with hαne | hβne
    · exact (smul_eq_zero.mp hα).resolve_right hαne
    · exact (smul_eq_zero.mp hβ).resolve_right hβne
  · intro hc
    let _ := fdV_bse iso
    have hnt : Nontrivial (su3EightSymm iso u) :=
      Module.nontrivial_of_finrank_pos (by rw [finrank_su3EightSymm iso hu]; omega)
    obtain ⟨α, hαne⟩ := exists_ne (0 : su3EightSymm iso u)
    by_cases hQ : Q = 0
    · rw [circlePoly_def, hQ] at hc
      rcases mul_eq_zero.mp (show μ * (μ + 4) = 0 by linarith) with rfl | hμ4
      · refine ⟨tensorOfEnd iso α.1 + tensorOfEnd iso (omegaEnd iso u (0 : su3EightSymm iso u).1),
          (mem_su3BlockEight_iff iso hu).mpr ⟨α, 0, rfl⟩,
          fun h0 ↦ hαne ((eightBlock_sum_eq_zero_iff iso hu α 0).mp h0).1, ?_⟩
        rw [opH_eightBlock_eq_smul_iff iso hu, hQ]; simp
      · have hμ : μ = -4 := by linarith
        refine ⟨tensorOfEnd iso (0 : su3EightSymm iso u).1 + tensorOfEnd iso (omegaEnd iso u α.1),
          (mem_su3BlockEight_iff iso hu).mpr ⟨0, α, rfl⟩,
          fun h0 ↦ hαne ((eightBlock_sum_eq_zero_iff iso hu 0 α).mp h0).2, ?_⟩
        rw [opH_eightBlock_eq_smul_iff iso hu, hQ, hμ]; simp
    · refine ⟨tensorOfEnd iso (Q • α).1 + tensorOfEnd iso (omegaEnd iso u (μ • α).1),
        (mem_su3BlockEight_iff iso hu).mpr ⟨Q • α, μ • α, rfl⟩, ?_, ?_⟩
      · intro h0
        have hQa : Q • α = 0 :=
          ((eightBlock_sum_eq_zero_iff iso hu (Q • α) (μ • α)).mp h0).1
        exact hαne ((smul_eq_zero.mp hQa).resolve_left hQ)
      rw [opH_eightBlock_eq_smul_iff iso hu]
      refine ⟨by module, ?_⟩
      calc -(Q • (Q • α)) - (μ + 4) • (μ • α)
          = (-circlePoly μ Q) • α := by rw [circlePoly_def]; module
        _ = 0 := by rw [hc, neg_zero, zero_smul]

/-- Explicit linear embedding of `su3EightSymm iso u` into the $\mu$-eigenspace of $H_{u, Q}$ on
the $\mathbf{8}^{\oplus 2}$-block:
$\alpha \mapsto Q\,\mathrm{tensorOfEnd}(\alpha) + \mu\,\mathrm{tensorOfEnd}(\omega_\alpha)$. -/
def eightEigEmbed (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (u : V) (μ Q : ℝ) :
    su3EightSymm iso u →ₗ[ℝ] octW V where
  toFun α := Q • tensorOfEnd iso α.1 + μ • tensorOfEnd iso (omegaEnd iso u α.1)
  map_add' α β := by
    have hω : omegaEnd iso u (α + β).1 = omegaEnd iso u α.1 + omegaEnd iso u β.1 := by
      ext v; simp
    rw [hω, Submodule.coe_add, tensorOfEnd_add, tensorOfEnd_add]; module
  map_smul' r α := by
    have hω : omegaEnd iso u (r • α).1 = r • omegaEnd iso u α.1 := by ext v; simp
    rw [hω, SetLike.val_smul, tensorOfEnd_smul, tensorOfEnd_smul, RingHom.id_apply]; module

@[simp]
theorem eightEigEmbed_apply (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (u : V) (μ Q : ℝ)
    (α : su3EightSymm iso u) :
    eightEigEmbed iso u μ Q α =
      Q • tensorOfEnd iso α.1 + μ • tensorOfEnd iso (omegaEnd iso u α.1) := by
  simp only [eightEigEmbed, LinearMap.coe_mk, AddHom.coe_mk]

private theorem eightEigEmbed_eq_sum (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (u : V) (μ Q : ℝ)
    (α : su3EightSymm iso u) :
    eightEigEmbed iso u μ Q α =
      tensorOfEnd iso (Q • α).1 + tensorOfEnd iso (omegaEnd iso u (μ • α).1) := by
  have hω : omegaEnd iso u (μ • α).1 = μ • omegaEnd iso u α.1 := by ext v; simp
  rw [eightEigEmbed_apply, hω, SetLike.val_smul, tensorOfEnd_smul, tensorOfEnd_smul]

/-- For $Q \neq 0$, `eightEigEmbed iso u μ Q` is injective. -/
theorem eightEigEmbed_injective (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1)
    {μ Q : ℝ} (hQ : Q ≠ 0) :
    Function.Injective (eightEigEmbed iso u μ Q) :=
  (injective_iff_map_eq_zero _).mpr fun α hα ↦ by
    rw [eightEigEmbed_eq_sum] at hα
    have hQa : Q • α = 0 := ((eightBlock_sum_eq_zero_iff iso hu (Q • α) (μ • α)).mp hα).1
    exact (smul_eq_zero.mp hQa).resolve_left hQ

/-- For $Q \neq 0$ with $Q^2 + \mu^2 + 4\mu = 0$, the $\mu$-eigenspace of $H_{u, Q}$ in the
$\mathbf{8}^{\oplus 2}$-block is precisely `LinearMap.range (eightEigEmbed iso u μ Q)`. -/
theorem ker_opH_inf_su3BlockEight_eq_range (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1)
    {μ Q : ℝ} (hQ : Q ≠ 0) (hc : circlePoly μ Q = 0) :
    LinearMap.ker (opH iso u Q - μ • LinearMap.id) ⊓ su3BlockEight iso u =
      LinearMap.range (eightEigEmbed iso u μ Q) := by
  ext w
  simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero, LinearMap.mem_range]
  constructor
  · rintro ⟨heig, hw⟩
    obtain ⟨α, β, rfl⟩ := (mem_su3BlockEight_iff iso hu).mp hw
    obtain ⟨h1, _⟩ := (opH_eightBlock_eq_smul_iff iso hu μ Q α β).mp heig
    refine ⟨Q⁻¹ • α, ?_⟩
    rw [eightEigEmbed_eq_sum]
    have hQα : Q • (Q⁻¹ • α) = α := by rw [smul_smul, mul_inv_cancel₀ hQ, one_smul]
    have hμβ : μ • (Q⁻¹ • α) = β := by
      calc μ • (Q⁻¹ • α) = Q⁻¹ • (μ • α) := by rw [smul_comm]
        _ = Q⁻¹ • (Q • β) := by rw [← sub_eq_zero.mp h1]
        _ = β := by rw [smul_smul, inv_mul_cancel₀ hQ, one_smul]
    rw [hQα, hμβ]
  · rintro ⟨α, rfl⟩
    rw [eightEigEmbed_eq_sum]
    refine ⟨?_, (mem_su3BlockEight_iff iso hu).mpr ⟨Q • α, μ • α, rfl⟩⟩
    rw [opH_eightBlock_eq_smul_iff iso hu]
    refine ⟨by module, ?_⟩
    calc -(Q • (Q • α)) - (μ + 4) • (μ • α)
        = (-circlePoly μ Q) • α := by rw [circlePoly_def]; module
      _ = 0 := by rw [hc, neg_zero, zero_smul]

/-- For $Q \neq 0$ on the circle $Q^2 + \mu^2 + 4\mu = 0$, the $\mu$-eigenspace of $H_{u, Q}$ in
`su3BlockEight` has real dimension $8$ (`cor:right-eigenspace-dimensions`, item 2). -/
theorem finrank_ker_opH_inf_su3BlockEight (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1)
    {μ Q : ℝ} (hQ : Q ≠ 0) (hc : circlePoly μ Q = 0) :
    Module.finrank ℝ
      (LinearMap.ker (opH iso u Q - μ • LinearMap.id) ⊓ su3BlockEight iso u :
        Submodule ℝ (octW V)) = 8 := by
  let _ := fdV_bse iso
  rw [ker_opH_inf_su3BlockEight_eq_range iso hu hQ hc,
    LinearMap.finrank_range_of_inj (eightEigEmbed_injective iso hu hQ),
    finrank_su3EightSymm iso hu]

/-- Away from the circle $Q^2 + \mu^2 + 4\mu = 0$, $H_{u, Q}$ has trivial $\mu$-eigenspace on the
$\mathbf{8}^{\oplus 2}$-block. -/
theorem ker_opH_inf_su3BlockEight_eq_bot (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {u : V} (hu : ‖u‖ = 1)
    {μ Q : ℝ} (hc : circlePoly μ Q ≠ 0) :
    LinearMap.ker (opH iso u Q - μ • LinearMap.id) ⊓ su3BlockEight iso u = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w hw
  obtain ⟨hker, h8⟩ := Submodule.mem_inf.mp hw
  by_contra hwne
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at hker
  exact hc ((exists_nonzero_mem_su3BlockEight_opH_iff iso hu μ Q).mp ⟨w, h8, hwne, hker⟩)

end EightBlock

end Papers.arxiv_2606_08299

end
