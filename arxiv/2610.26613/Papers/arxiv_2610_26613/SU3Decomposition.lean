module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Grigorian, "The two-step spectral
   locus of the octonionic structure operator", arXiv:2610.26613,
   https://arxiv.org/abs/2610.26613v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26613.SU3Branching

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Full $\mathrm{SU}(3)_n$-Isotypic Decomposition of $W$

Construction of the $\mathbf{8}^{\oplus 2}$ and $\mathbf{12}$ $\mathrm{SU}(3)_n$-isotypic
components in $W = \mathbb{O} \otimes_{\mathbb{R}} V$, complete $G_2 \to \mathrm{SU}(3)_n$
branching rules ($\mathbf{7} = \mathbf{1} \oplus \mathbf{6}$,
$\mathbf{14} = \mathbf{8} \oplus \mathbf{6}$,
$\mathbf{27} = \mathbf{1} \oplus \mathbf{6} \oplus \mathbf{8} \oplus \mathbf{12}$), and the
orthogonal decomposition
$W = \mathbf{1}^{\oplus 4} \oplus \mathbf{6}^{\oplus 4} \oplus \mathbf{8}^{\oplus 2}
\oplus \mathbf{12}$, proved under standard Lean axioms.

## Source correspondence

* `sections/02-one-step-spectrum.tex` (`arXiv:2610.26613v1`):
  the $\mathbf{8}^{\oplus 2}$ and $\mathbf{12}$ summands, $G_2 \to \mathrm{SU}(3)_n$ branching,
  and `eq:su3-decomposition`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix TensorProduct
open DivisionOctonionReal
open TauCeti
open TauCeti.DivisionOctonionReal hiding stabUnit mem_stabUnit_iff

namespace Papers.arxiv_2610_26613

local notation "𝕆" => DivisionOctonionReal
local notation "Im𝕆" => Subtype (fun x : 𝕆 ↦ x ∈ (CayleyDickson.imaginary ℝ : Submodule ℝ 𝕆))

section SU3Decomposition

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ι : V ≃ₗᵢ[ℝ] Im𝕆)

/-! ### The $\mathbf{8}^{\oplus 2}$ and $\mathbf{12}$ components -/

private noncomputable def nSlotZeroSubmodule (n : V) : Submodule ℝ (𝕆 ⊗[ℝ] V) where
  carrier := {w | ∀ p : 𝕆, ⟪w, p ⊗ₜ[ℝ] n⟫_ℝ = 0}
  zero_mem' p := inner_zero_left _
  add_mem' h₁ h₂ p := by rw [inner_add_left, h₁ p, h₂ p, add_zero]
  smul_mem' r _ h p := by
    have := finiteDimensional_of_iso ι
    rw [real_inner_smul_left, h p, mul_zero]

/-- Skew-adjoint $\mathbf{8}$-summand $\mathfrak{su}(n^\perp, J_n) \subset \Lambda^2_{14} V$. -/
noncomputable def su3Comp8Skew (n : V) : Submodule ℝ (𝕆 ⊗[ℝ] V) :=
  g2Comp14 ι ⊓ nSlotZeroSubmodule ι n

/-- Symmetric $\mathbf{8}$-summand $R_{\hat{n}}(\mathfrak{su}(n^\perp, J_n)) \subset S^2_0 V$. -/
noncomputable def su3Comp8Sym (n : V) : Submodule ℝ (𝕆 ⊗[ℝ] V) :=
  Submodule.map (octRightMul V (ι n).1) (su3Comp8Skew ι n)

/-- The $16$-dimensional $\mathrm{SU}(3)_n$-isotypic component $\mathbf{8}^{\oplus 2} \subset W$. -/
noncomputable def su3Comp8 (n : V) : Submodule ℝ (𝕆 ⊗[ℝ] V) :=
  su3Comp8Skew ι n ⊔ su3Comp8Sym ι n

/-- Defining formula for `su3Comp8Sym`. -/
theorem su3Comp8Sym_def (n : V) :
    su3Comp8Sym ι n = Submodule.map (octRightMul V (ι n).1) (su3Comp8Skew ι n) := (rfl)

/-- Defining formula for `su3Comp8`. -/
theorem su3Comp8_def (n : V) : su3Comp8 ι n = su3Comp8Skew ι n ⊔ su3Comp8Sym ι n := (rfl)

/-- `su3Comp8Skew ι n` lies inside `g2Comp14 ι`. -/
theorem su3Comp8Skew_le_g2Comp14 (n : V) : su3Comp8Skew ι n ≤ g2Comp14 ι := fun _ hw ↦ hw.1

/-- Membership characterization for `su3Comp8Sym`. -/
@[simp, grind =] theorem mem_su3Comp8Sym_iff {n : V} {w : 𝕆 ⊗[ℝ] V} :
    w ∈ su3Comp8Sym ι n ↔ ∃ u ∈ su3Comp8Skew ι n, octRightMul V (ι n).1 u = w :=
  Submodule.mem_map

private lemma mem_su3Comp8Skew_iff_exists_der {n : V} {w : 𝕆 ⊗[ℝ] V} :
    w ∈ su3Comp8Skew ι n ↔ ∃ (D : Module.End ℝ 𝕆) (hD : D ∈ octDerSubmodule),
      D (ι n).1 = 0 ∧ w = tensorOfEnd ι (octDerRestrict D hD) := by
  constructor
  · rintro ⟨hw14, hw0⟩
    rcases (mem_g2Comp14_iff_exists_derivation ι).mp hw14 with ⟨D, hD, rfl⟩
    refine ⟨D, hD, ?_, rfl⟩
    have hp := hw0 (D (ι n).1)
    rw [inner_tensorOfEnd_tmul, octDerRestrict_apply_coe] at hp
    exact inner_self_eq_zero.mp hp
  · rintro ⟨D, hD, hDn, rfl⟩
    refine ⟨octDer_tensorOfEnd_mem_g2Comp14 ι hD, fun p ↦ ?_⟩
    rw [inner_tensorOfEnd_tmul, octDerRestrict_apply_coe, hDn, inner_zero_left]

/-- `su3Comp8Sym ι n` lies inside `g2Comp27 ι`. -/
theorem su3Comp8Sym_le_g2Comp27 (n : V) : su3Comp8Sym ι n ≤ g2Comp27 ι := by
  rintro _ ⟨w, hw, rfl⟩
  rcases (mem_su3Comp8Skew_iff_exists_der ι).mp hw with ⟨D, hD, hDn, rfl⟩
  have hDm := mem_octDerSubmodule_iff.mp hD
  have hperp : ∀ x : Im𝕆, ⟪(ι n).1, (octDerRestrict D hD x).1⟫_ℝ = 0 := fun x ↦ by
    rw [octDerRestrict_apply_coe, real_inner_comm, octDer_inner_skew hD x.2 (ι n).2, hDn,
      inner_zero_right, neg_zero]
  have hcomm : ∀ x : Im𝕆, octDerRestrict D hD (crossLeftEnd (ι n) x) =
      crossLeftEnd (ι n) (octDerRestrict D hD x) := fun x ↦ Subtype.ext <| by
    simp only [octDerRestrict_apply_coe, crossLeftEnd_apply_coe, CayleyDickson.cross_apply,
      map_smul, map_sub, hDm (ι n).1 x.1, hDm x.1 (ι n).1, hDn, zero_mul, mul_zero, zero_add,
      add_zero]
  rw [octRightMul_tensorOfEnd_of_perp ι n _ hperp]
  refine tensorOfEnd_mem_g2Comp27 ι (fun x y ↦ ?_) ?_
  · simp only [LinearMap.comp_apply, LinearMap.neg_apply, inner_neg_left, inner_neg_right,
      crossLeftEnd_inner_skew, neg_neg]
    change ⟪(octDerRestrict D hD x).1, (crossLeftEnd (ι n) y).1⟫_ℝ =
      -⟪x.1, (crossLeftEnd (ι n) (octDerRestrict D hD y)).1⟫_ℝ
    rw [← hcomm y, octDerRestrict_apply_coe, octDerRestrict_apply_coe]
    exact octDer_inner_skew hD x.2 (crossLeftEnd (ι n) y).2
  · rw [LinearMap.trace_eq_matrix_trace ℝ stdImagBasis.toBasis]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, LinearMap.comp_apply, LinearMap.neg_apply,
      inner_neg_right, Finset.sum_neg_distrib, neg_eq_zero]
    have hneg : ∑ i : Fin 7, ⟪stdImagBasis i, crossLeftEnd (ι n) (octDerRestrict D hD
        (stdImagBasis i))⟫_ℝ = -∑ i : Fin 7,
          ⟪(ι n).1, CayleyDickson.cross (stdImagBasis i).1 (D (stdImagBasis i).1)⟫_ℝ := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ⟪(stdImagBasis i).1,
        (crossLeftEnd (ι n) (octDerRestrict D hD (stdImagBasis i))).1⟫_ℝ = _
      rw [crossLeftEnd_apply_coe,
        inner_cross_cyclic_im (stdImagBasis i) (ι n) (octDerRestrict D hD (stdImagBasis i)),
        CayleyDickson.cross_swap (ι n).1 (stdImagBasis i).1, inner_neg_left,
        ← inner_cross_cyclic_im (ι n) (stdImagBasis i) (octDerRestrict D hD (stdImagBasis i)),
        octDerRestrict_apply_coe]
    rw [hneg, ← inner_sum, sum_cross_octDer_eq_zero hD, inner_zero_right, neg_zero]

/-- `octRightMul V (ι n).1` swaps `su3Comp8Skew ι n` and `su3Comp8Sym ι n`. -/
theorem octRightMul_su3Comp8Sym_mem_skew {n : V} (hn : ‖n‖ = 1) {w : 𝕆 ⊗[ℝ] V}
    (hw : w ∈ su3Comp8Sym ι n) : octRightMul V (ι n).1 w ∈ su3Comp8Skew ι n := by
  have hnorm : ‖(ι n).1‖ = 1 := by simpa using ι.norm_map n ▸ hn
  rcases hw with ⟨u, hu, rfl⟩
  have hsq := LinearMap.congr_fun (octRightMul_comp_self_unit (V := V) (ι n).2 hnorm) u
  rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply] at hsq
  rw [hsq]; exact Submodule.neg_mem _ hu

/-- `su3Comp8 ι n` is invariant under `slicePencil ι n Q`. -/
theorem slicePencil_mem_su3Comp8 {n : V} (hn : ‖n‖ = 1) (Q : ℝ) {w : 𝕆 ⊗[ℝ] V}
    (hw : w ∈ su3Comp8 ι n) : slicePencil ι n Q w ∈ su3Comp8 ι n := by
  rcases Submodule.mem_sup.mp hw with ⟨w1, hw1, w2, hw2, rfl⟩
  rw [map_add, slicePencil_apply, slicePencil_apply, structureOp_on_g2Comp14 ι hw1.1,
    structureOp_on_g2Comp27 ι (su3Comp8Sym_le_g2Comp27 ι n hw2), zero_sub]
  refine Submodule.add_mem _ (Submodule.sub_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ hw1))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ ⟨w1, hw1, rfl⟩)))
    (Submodule.neg_mem _ (Submodule.mem_sup_left
      (Submodule.smul_mem _ _ (octRightMul_su3Comp8Sym_mem_skew ι hn hw2))))

/-- $\mathrm{SU}(3)_n$-invariance of `su3Comp8Skew`. -/
theorem stabUnit_mem_su3Comp8Skew {n : V} {γ : RingAut 𝕆} (hγ : γ ∈ stabUnit (ι n).1)
    {w : 𝕆 ⊗[ℝ] V} (hw : w ∈ su3Comp8Skew ι n) : g2Act ι γ w ∈ su3Comp8Skew ι n := by
  have hgn : g2ActV ι γ n = n := ι.injective (Subtype.ext <| by
    rw [coe_apply_g2ActV, mem_stabUnit_iff.mp hγ])
  refine ⟨g2Act_mem_g2Comp14 ι γ hw.1, fun p ↦ ?_⟩
  have h1 := (g2Act ι γ).inner_map_map w (γ⁻¹ p ⊗ₜ[ℝ] n)
  rw [g2Act_tmul, show γ (γ⁻¹ p) = p from γ.right_inv p, hgn] at h1
  rw [h1]; exact hw.2 (γ⁻¹ p)

/-- $\mathrm{SU}(3)_n$-invariance of `su3Comp8Sym`. -/
theorem stabUnit_mem_su3Comp8Sym {n : V} {γ : RingAut 𝕆} (hγ : γ ∈ stabUnit (ι n).1)
    {w : 𝕆 ⊗[ℝ] V} (hw : w ∈ su3Comp8Sym ι n) : g2Act ι γ w ∈ su3Comp8Sym ι n := by
  rcases hw with ⟨u, hu, rfl⟩
  rw [stabUnit_octRightMul ι hγ]; exact ⟨g2Act ι γ u, stabUnit_mem_su3Comp8Skew ι hγ hu, rfl⟩

/-- $\mathrm{SU}(3)_n$-invariance of `su3Comp8`. -/
theorem stabUnit_mem_su3Comp8 {n : V} {γ : RingAut 𝕆} (hγ : γ ∈ stabUnit (ι n).1)
    {w : 𝕆 ⊗[ℝ] V} (hw : w ∈ su3Comp8 ι n) : g2Act ι γ w ∈ su3Comp8 ι n := by
  rcases Submodule.mem_sup.mp hw with ⟨w1, hw1, w2, hw2, rfl⟩
  rw [map_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (stabUnit_mem_su3Comp8Skew ι hγ hw1))
    (Submodule.mem_sup_right (stabUnit_mem_su3Comp8Sym ι hγ hw2))

/-- Branching $\Lambda^2_{14} V = \mathbf{8} \oplus \mathbf{6}$ (orthogonal). -/
theorem g2Comp14_eq_sup {n : V} (hn : ‖n‖ = 1) :
    g2Comp14 ι = su3Comp8Skew ι n ⊔ su3Comp6_14 ι n := by
  have hnorm : ‖ι n‖ = 1 := by simpa using ι.norm_map n ▸ hn
  refine le_antisymm (fun w hw ↦ ?_) (sup_le (fun _ h ↦ h.1) (by
    rw [su3Comp6_14_def]; rintro _ ⟨u, _, rfl⟩; exact su3Embed6Der_mem_g2Comp14 ι n u))
  rcases (mem_g2Comp14_iff_exists_derivation ι).mp hw with ⟨D, hD, rfl⟩
  let u : V := (1 / 2 : ℝ) • ι.symm (octDerRestrict D hD (ι n))
  have hu : u ∈ su3PerpV n := by
    rw [mem_su3PerpV_iff, ← ι.inner_map_map, map_smul, ι.apply_symm_apply, real_inner_smul_right]
    have hsk := octDer_inner_skew hD (ι n).2 (ι n).2
    have h0 : ⟪ι n, octDerRestrict D hD (ι n)⟫_ℝ = 0 := by
      change ⟪(ι n).1, (octDerRestrict D hD (ι n)).1⟫_ℝ = 0
      rw [octDerRestrict_apply_coe]; linarith [real_inner_comm (ι n).1 (D (ι n).1)]
    rw [h0, mul_zero]
  have hsub : tensorOfEnd ι (octDerRestrict D hD) - su3Embed6Der ι n u ∈ su3Comp8Skew ι n := by
    refine ⟨Submodule.sub_mem _ (octDer_tensorOfEnd_mem_g2Comp14 ι hD)
      (su3Embed6Der_mem_g2Comp14 ι n u), fun p ↦ ?_⟩
    rw [← tensorOfEnd_skewPairEnd, ← map_sub, inner_tensorOfEnd_tmul, LinearMap.sub_apply]
    have hnn : ⟪ι n, ι n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
    have hnu : ⟪ι n, ι u⟫_ℝ = 0 := by rw [ι.inner_map_map]; exact mem_su3PerpV_iff.mp hu
    have hnu' : ⟪ι u, ι n⟫_ℝ = 0 := by rw [real_inner_comm]; exact hnu
    have hval : skewPairEnd (ι n) (ι u) (ι n) = octDerRestrict D hD (ι n) := by
      simp only [skewPairEnd_apply,
        crossRightEnd_crossLeftEnd_self hnorm hnu, hnu', zero_smul, hnn, one_smul, zero_sub,
        smul_neg, sub_neg_eq_add]
      have h2 : -ι u + (3 : ℝ) • ι u = (2 : ℝ) • ι u := by module
      rw [h2, show ι u = (1 / 2 : ℝ) • octDerRestrict D hD (ι n) by simp [u], smul_smul]; norm_num
    rw [hval, sub_self, Submodule.coe_zero, inner_zero_left]
  rw [show tensorOfEnd ι (octDerRestrict D hD) =
      (tensorOfEnd ι (octDerRestrict D hD) - su3Embed6Der ι n u) + su3Embed6Der ι n u by abel]
  exact Submodule.add_mem _ (Submodule.mem_sup_left hsub)
    (Submodule.mem_sup_right (by rw [su3Comp6_14_def]; exact ⟨u, hu, rfl⟩))

private lemma su3Comp8Skew_orth_su3Comp6_14 {n : V} {x y : 𝕆 ⊗[ℝ] V}
    (hx : x ∈ su3Comp8Skew ι n) (hy : y ∈ su3Comp6_14 ι n) : ⟪x, y⟫_ℝ = 0 := by
  rcases (mem_su3Comp8Skew_iff_exists_der ι).mp hx with ⟨D, hD, hDn, rfl⟩
  rw [su3Comp6_14_def] at hy; rcases hy with ⟨u, _, rfl⟩
  rw [← tensorOfEnd_skewPairEnd, inner_tensorOfEnd_tensorOfEnd]
  simp only [skewPairEnd_apply, inner_sub_right,
    real_inner_smul_right, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 : ∑ i : Fin 7, ⟪octDerRestrict D hD (stdImagBasis i),
      crossRightEnd (crossLeftEnd (ι n) (ι u)) (stdImagBasis i)⟫_ℝ = 0 := by
    have hsum : ∑ i : Fin 7, ⟪octDerRestrict D hD (stdImagBasis i),
        crossRightEnd (crossLeftEnd (ι n) (ι u)) (stdImagBasis i)⟫_ℝ =
        -⟪(crossLeftEnd (ι n) (ι u)).1,
          ∑ i : Fin 7, CayleyDickson.cross (stdImagBasis i).1 (D (stdImagBasis i).1)⟫_ℝ := by
      rw [inner_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ⟪(octDerRestrict D hD (stdImagBasis i)).1,
        (crossRightEnd (crossLeftEnd (ι n) (ι u)) (stdImagBasis i)).1⟫_ℝ = _
      rw [crossRightEnd_apply_coe, inner_cross_cyclic_im (octDerRestrict D hD (stdImagBasis i))
          (stdImagBasis i) (crossLeftEnd (ι n) (ι u)),
        CayleyDickson.cross_swap (stdImagBasis i).1 (octDerRestrict D hD (stdImagBasis i)).1,
        inner_neg_left, real_inner_comm _ (crossLeftEnd (ι n) (ι u)).1, octDerRestrict_apply_coe]
    rw [hsum, sum_cross_octDer_eq_zero hD, inner_zero_right, neg_zero]
  have h2 (a b : Im𝕆) : ∑ i : Fin 7, ⟪b, stdImagBasis i⟫_ℝ *
      ⟪octDerRestrict D hD (stdImagBasis i), a⟫_ℝ = ⟪octDerRestrict D hD b, a⟫_ℝ := by
    have ht (i : Fin 7) : ⟪b, stdImagBasis i⟫_ℝ * ⟪octDerRestrict D hD (stdImagBasis i), a⟫_ℝ =
        ⟪octDerRestrict D hD (⟪stdImagBasis i, b⟫_ℝ • stdImagBasis i), a⟫_ℝ := by
      rw [map_smul, real_inner_smul_left, real_inner_comm b]
    rw [Finset.sum_congr rfl fun i _ ↦ ht i, ← sum_inner, ← map_sum, stdImagBasis.sum_repr' b]
  have hDn' : octDerRestrict D hD (ι n) = 0 :=
    Subtype.ext (by rw [octDerRestrict_apply_coe, hDn]; rfl)
  have hDu : ⟪octDerRestrict D hD (ι u), ι n⟫_ℝ = 0 := by
    change ⟪(octDerRestrict D hD (ι u)).1, (ι n).1⟫_ℝ = 0
    rw [octDerRestrict_apply_coe, octDer_inner_skew hD (ι u).2 (ι n).2, hDn, inner_zero_right,
      neg_zero]
  rw [h1, h2, h2, hDn', hDu, inner_zero_left]; ring

/-- Dimension of `su3Comp8Skew ι n` is $8$ for unit $n \in V$. -/
theorem finrank_su3Comp8Skew {n : V} (hn : ‖n‖ = 1) :
    Module.finrank ℝ (su3Comp8Skew ι n) = 8 := by
  have h14 := finrank_g2Comp14 ι
  rw [g2Comp14_eq_sup ι hn, finrank_sup_orth ι (fun _ hx _ hy ↦
    su3Comp8Skew_orth_su3Comp6_14 ι hx hy), finrank_su3Comp6_14 ι hn] at h14
  omega

/-- Dimension of `su3Comp8Sym ι n` is $8$ for unit $n \in V$. -/
theorem finrank_su3Comp8Sym {n : V} (hn : ‖n‖ = 1) :
    Module.finrank ℝ (su3Comp8Sym ι n) = 8 := by
  have hnorm : ‖(ι n).1‖ = 1 := by simpa using ι.norm_map n ▸ hn
  have hinj : Function.Injective ((octRightMul V (ι n).1).domRestrict (su3Comp8Skew ι n)) := by
    intro x y h; apply Subtype.ext; apply sub_eq_zero.mp; apply norm_eq_zero.mp
    have h' : octRightMul V (ι n).1 x.1 = octRightMul V (ι n).1 y.1 := h
    have h0 : ‖octRightMul V (ι n).1 (x.1 - y.1)‖ = 0 := by
      rw [map_sub, sub_eq_zero.mpr h', norm_zero]
    rwa [norm_octRightMul, hnorm, one_mul] at h0
  rw [su3Comp8Sym, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj,
    finrank_su3Comp8Skew ι hn]

/-- Dimension of `su3Comp8 ι n` is $16$ for unit $n \in V$. -/
theorem finrank_su3Comp8 {n : V} (hn : ‖n‖ = 1) : Module.finrank ℝ (su3Comp8 ι n) = 16 := by
  have horth : ∀ x ∈ su3Comp8Skew ι n, ∀ y ∈ su3Comp8Sym ι n, ⟪x, y⟫_ℝ = 0 :=
    fun _ hx _ hy ↦ g2Isotypic_pairwise_orth ι (i := 3) (j := 4) (by decide) hx.1
      (su3Comp8Sym_le_g2Comp27 ι n hy)
  rw [su3Comp8_def, finrank_sup_orth ι horth, finrank_su3Comp8Skew ι hn, finrank_su3Comp8Sym ι hn]

private noncomputable def symAntiJEnd (u : Im𝕆) : Submodule ℝ (Im𝕆 →ₗ[ℝ] Im𝕆) where
  carrier := {S | S.IsSymmetric ∧ S u = 0 ∧ ∀ x, S (crossLeftEnd u x) = -crossLeftEnd u (S x)}
  zero_mem' := ⟨fun _ _ ↦ by simp, rfl, fun _ ↦ by simp⟩
  add_mem' h₁ h₂ := ⟨fun x y ↦ by
    simp only [LinearMap.add_apply, inner_add_left, inner_add_right, h₁.1 x y, h₂.1 x y],
    by simp [h₁.2.1, h₂.2.1], fun x ↦ by
      simp only [LinearMap.add_apply, h₁.2.2 x, h₂.2.2 x, map_add]; abel⟩
  smul_mem' r _ h := ⟨fun x y ↦ by
    simp only [LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right, h.1 x y],
    by simp [h.2.1], fun x ↦ by simp [h.2.2 x]⟩

/-- The $12$-dimensional $\mathrm{SU}(3)_n$-isotypic component
$\mathbf{12} \subset S^2_0 V \subset W$. -/
noncomputable def su3Comp12 (n : V) : Submodule ℝ (𝕆 ⊗[ℝ] V) :=
  Submodule.map (tensorOfEnd ι) (symAntiJEnd (ι n))

/-- Membership characterization for `su3Comp12`. -/
@[simp, grind =] theorem mem_su3Comp12_iff {n : V} {w : 𝕆 ⊗[ℝ] V} :
    w ∈ su3Comp12 ι n ↔ ∃ S : Im𝕆 →ₗ[ℝ] Im𝕆, S.IsSymmetric ∧ S (ι n) = 0 ∧
      (∀ x, S (crossLeftEnd (ι n) x) = -crossLeftEnd (ι n) (S x)) ∧ tensorOfEnd ι S = w := by
  simp only [su3Comp12, Submodule.mem_map, symAntiJEnd, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, and_assoc]

/-- `su3Comp12 ι n` lies inside `g2Comp27 ι`. -/
theorem su3Comp12_le_g2Comp27 {n : V} (hn : ‖n‖ = 1) : su3Comp12 ι n ≤ g2Comp27 ι := by
  have hnorm : ‖ι n‖ = 1 := by simpa using ι.norm_map n ▸ hn
  rintro _ ⟨S, ⟨hSym, hSn, hAnti⟩, rfl⟩
  refine tensorOfEnd_mem_g2Comp27 ι hSym ?_
  have hcomp1 : (S.comp (crossLeftEnd (ι n))).comp (crossLeftEnd (ι n)) = -S :=
    LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, crossLeftEnd_comp_self hnorm,
        map_sub, map_smul, hSn, smul_zero, zero_sub]
  have hmul : (crossLeftEnd (ι n)).comp (S.comp (crossLeftEnd (ι n))) = S :=
    LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, hAnti, map_neg, crossLeftEnd_comp_self hnorm]
      have h0 : ⟪ι n, S x⟫_ℝ = 0 := by rw [← hSym, hSn, inner_zero_left]
      rw [h0, zero_smul, zero_sub, neg_neg]
  have htr := LinearMap.trace_mul_comm ℝ (S.comp (crossLeftEnd (ι n))) (crossLeftEnd (ι n))
  change LinearMap.trace ℝ Im𝕆 ((S.comp (crossLeftEnd (ι n))).comp (crossLeftEnd (ι n))) =
    LinearMap.trace ℝ Im𝕆 ((crossLeftEnd (ι n)).comp (S.comp (crossLeftEnd (ι n)))) at htr
  rw [hcomp1, hmul, map_neg] at htr; linarith

/-- $\mathrm{SU}(3)_n$-invariance of `su3Comp12`. -/
theorem stabUnit_mem_su3Comp12 {n : V} {γ : RingAut 𝕆} (hγ : γ ∈ stabUnit (ι n).1)
    {w : 𝕆 ⊗[ℝ] V} (hw : w ∈ su3Comp12 ι n) : g2Act ι γ w ∈ su3Comp12 ι n := by
  have hgn : imaginaryIsometry γ (ι n) = ι n := Subtype.ext <| by
    rw [imaginaryIsometry_apply, mem_stabUnit_iff.mp hγ]
  have hgn' : imaginaryIsometry γ⁻¹ (ι n) = ι n := Subtype.ext <| by
    rw [imaginaryIsometry_apply]
    simpa [mem_stabUnit_iff.mp hγ] using γ.left_inv (ι n).1
  have hinv1 (z : Im𝕆) : imaginaryIsometry γ⁻¹ (imaginaryIsometry γ z) = z :=
    Subtype.ext (by simp)
  have hinv2 (z : Im𝕆) : imaginaryIsometry γ (imaginaryIsometry γ⁻¹ z) = z :=
    Subtype.ext (by simp)
  rcases hw with ⟨S, ⟨hSym, hSn, hAnti⟩, rfl⟩
  rw [g2Act_tensorOfEnd]
  refine ⟨_, ⟨fun x y ↦ ?_, ?_, fun x ↦ ?_⟩, rfl⟩
  · change ⟪imaginaryIsometry γ (S (imaginaryIsometry γ⁻¹ x)), y⟫_ℝ =
      ⟪x, imaginaryIsometry γ (S (imaginaryIsometry γ⁻¹ y))⟫_ℝ
    rw [← (imaginaryIsometry γ⁻¹).inner_map_map, hinv1, hSym,
      ← (imaginaryIsometry γ).inner_map_map, hinv2]
  · change imaginaryIsometry γ (S (imaginaryIsometry γ⁻¹ (ι n))) = 0
    rw [hgn', hSn, map_zero]
  · change imaginaryIsometry γ (S (imaginaryIsometry γ⁻¹ (crossLeftEnd (ι n) x))) =
      -crossLeftEnd (ι n) (imaginaryIsometry γ (S (imaginaryIsometry γ⁻¹ x)))
    rw [show imaginaryIsometry γ⁻¹ (crossLeftEnd (ι n) x) =
        crossLeftEnd (ι n) (imaginaryIsometry γ⁻¹ x) by
      rw [imaginaryIsometry_crossLeftEnd, hgn'], hAnti, map_neg, imaginaryIsometry_crossLeftEnd,
      hgn]

/-- `su3Comp12 ι n` is invariant under $R_{\hat{n}}$. -/
theorem octRightMul_mem_su3Comp12 {n : V} {w : 𝕆 ⊗[ℝ] V}
    (hw : w ∈ su3Comp12 ι n) : octRightMul V (ι n).1 w ∈ su3Comp12 ι n := by
  rcases hw with ⟨S, ⟨hSym, hSn, hAnti⟩, rfl⟩
  have hperp : ∀ x : Im𝕆, ⟪(ι n).1, (S x).1⟫_ℝ = 0 := fun x ↦ by
    change ⟪ι n, S x⟫_ℝ = 0; rw [← hSym, hSn, inner_zero_left]
  rw [octRightMul_tensorOfEnd_of_perp ι n S hperp]
  refine ⟨_, ⟨fun x y ↦ ?_, by simp [hSn], fun x ↦ ?_⟩, rfl⟩
  · simp only [LinearMap.comp_apply, LinearMap.neg_apply, inner_neg_left, inner_neg_right,
      crossLeftEnd_inner_skew, neg_neg]
    rw [hSym, hAnti, inner_neg_right]
  · simp only [LinearMap.comp_apply, LinearMap.neg_apply, hAnti, map_neg, neg_neg]

/-- `su3Comp12 ι n` is invariant under `slicePencil ι n Q`. -/
theorem slicePencil_mem_su3Comp12 {n : V} (hn : ‖n‖ = 1) (Q : ℝ) {w : 𝕆 ⊗[ℝ] V}
    (hw : w ∈ su3Comp12 ι n) : slicePencil ι n Q w ∈ su3Comp12 ι n := by
  rw [slicePencil_apply, structureOp_on_g2Comp27 ι (su3Comp12_le_g2Comp27 ι hn hw), zero_sub]
  exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (octRightMul_mem_su3Comp12 ι hw))

private lemma sum_bilin_im_onb {E : Type*} [AddCommGroup E] [Module ℝ E]
    (e f : OrthonormalBasis (Fin 7) ℝ Im𝕆) (Φ : Im𝕆 →ₗ[ℝ] Im𝕆 →ₗ[ℝ] E) :
    ∑ i : Fin 7, Φ (e i) (e i) = ∑ k : Fin 7, Φ (f k) (f k) := by
  have hx (i : Fin 7) : Φ (e i) (e i) =
      ∑ k : Fin 7, ∑ l : Fin 7, (⟪f k, e i⟫_ℝ * ⟪e i, f l⟫_ℝ) • Φ (f k) (f l) := by
    conv_lhs => rw [← f.sum_repr' (e i)]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul, real_inner_comm (e i)]
    rw [Finset.sum_comm]; simp only [mul_comm]
  calc ∑ i : Fin 7, Φ (e i) (e i)
    _ = ∑ k, ∑ l, (∑ i, ⟪f k, e i⟫_ℝ * ⟪e i, f l⟫_ℝ) • Φ (f k) (f l) := by
      simp_rw [hx]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul]
    _ = ∑ k, Φ (f k) (f k) := by
      simp_rw [e.sum_inner_mul_inner, orthonormal_iff_ite.mp f.orthonormal]; simp

/-- Branching $S^2_0 V = \mathbf{1} \oplus \mathbf{6} \oplus \mathbf{8} \oplus \mathbf{12}$. -/
theorem g2Comp27_eq_sup {n : V} (hn : ‖n‖ = 1) :
    g2Comp27 ι = Submodule.span ℝ {(6 : ℝ) • su3Vec1B ι n - su3Vec1C ι n} ⊔ su3Comp6_27 ι n ⊔
      su3Comp8Sym ι n ⊔ su3Comp12 ι n := by
  have hnorm : ‖ι n‖ = 1 := by simpa using ι.norm_map n ▸ hn
  have hnorm' : ‖(ι n).1‖ = 1 := hnorm
  refine le_antisymm (fun w hw ↦ ?_) (sup_le (sup_le (sup_le
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (by rw [← tensorOfEnd_symRank1End]; exact symRank1End_mem_g2Comp27 ι hn)))
    (by rw [su3Comp6_27_def]; rintro _ ⟨u, hu, rfl⟩; exact su3Embed6Sym_mem_g2Comp27 ι hu))
    (su3Comp8Sym_le_g2Comp27 ι n)) (su3Comp12_le_g2Comp27 ι hn))
  rcases (mem_g2Comp27_iff ι).mp hw with ⟨T, hSym, hTr, rfl⟩
  let α : ℝ := ⟪ι n, T (ι n)⟫_ℝ / 6
  let T1 : Im𝕆 →ₗ[ℝ] Im𝕆 := α • symRank1End (ι n)
  let v : Im𝕆 := T (ι n) - ⟪ι n, T (ι n)⟫_ℝ • ι n
  have hvn : ⟪ι n, v⟫_ℝ = 0 := by
    simp only [v, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm,
      one_pow, mul_one, sub_self]
  let T6 : Im𝕆 →ₗ[ℝ] Im𝕆 := symPairEnd (ι n) v
  let R : Im𝕆 →ₗ[ℝ] Im𝕆 := T - T1 - T6
  have hRn : R (ι n) = 0 := by
    have hnn : ⟪ι n, ι n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
    have hvn' : ⟪v, ι n⟫_ℝ = 0 := by rw [real_inner_comm]; exact hvn
    simp only [R, T1, T6, symRank1End_apply, symPairEnd_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, hnn, mul_one, hvn', zero_smul, one_smul, zero_add]
    simp only [v, α]; module
  have hRSym : R.IsSymmetric := fun x y ↦ by
    have hT1s : T1.IsSymmetric := fun a b ↦ by
      simp only [T1, symRank1End_apply, LinearMap.smul_apply,
        real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
        real_inner_comm (ι n) a]; ring
    have hT6s : T6.IsSymmetric := fun a b ↦ by
      simp only [T6, symPairEnd_apply, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm (ι n) a, real_inner_comm v a]
      ring
    simp only [R, LinearMap.sub_apply, inner_sub_left, inner_sub_right, hSym x y, hT1s x y,
      hT6s x y]
  have hRperp (x : Im𝕆) : ⟪ι n, R x⟫_ℝ = 0 := by rw [← hRSym, hRn, inner_zero_left]
  let J := crossLeftEnd (ι n)
  let Rplus : Im𝕆 →ₗ[ℝ] Im𝕆 := (1 / 2 : ℝ) • (R - J.comp (R.comp J))
  let Rminus : Im𝕆 →ₗ[ℝ] Im𝕆 := (1 / 2 : ℝ) • (R + J.comp (R.comp J))
  have hRsplit : R = Rplus + Rminus := by simp only [Rplus, Rminus]; module
  have hJ2R (x : Im𝕆) : J (J (R x)) = -R x := by
    rw [crossLeftEnd_comp_self hnorm, hRperp x, zero_smul, zero_sub]
  have hRJ2 (x : Im𝕆) : R (J (J x)) = -R x := by
    rw [crossLeftEnd_comp_self hnorm, map_sub, map_smul, hRn, smul_zero, zero_sub]
  have hJRJ_sym : (J.comp (R.comp J)).IsSymmetric := fun x y ↦ by
    simp only [LinearMap.comp_apply]
    rw [crossLeftEnd_inner_skew, hRSym, crossLeftEnd_inner_skew, neg_neg]
  have hRminus_mem : tensorOfEnd ι Rminus ∈ su3Comp12 ι n := by
    refine ⟨Rminus, ⟨fun x y ↦ ?_, by simp [Rminus, J, hRn], fun x ↦ ?_⟩, rfl⟩
    · simp only [Rminus, LinearMap.smul_apply, LinearMap.add_apply, real_inner_smul_left,
        real_inner_smul_right, inner_add_left, inner_add_right, hRSym x y, hJRJ_sym x y]
    · simp only [Rminus, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply, map_smul,
        map_add]
      change (1 / 2 : ℝ) • (R (J x) + J (R (J (J x)))) =
        -((1 / 2 : ℝ) • (J (R x) + J (J (R (J x)))))
      rw [hRJ2 x, hJ2R (J x), map_neg]; module
  have hRplus_sym : Rplus.IsSymmetric := fun x y ↦ by
    simp only [Rplus, LinearMap.smul_apply, LinearMap.sub_apply, real_inner_smul_left,
      real_inner_smul_right, inner_sub_left, inner_sub_right, hRSym x y, hJRJ_sym x y]
  have hRplus_n : Rplus (ι n) = 0 := by simp [Rplus, J, hRn]
  have hRplus_comm (x : Im𝕆) : Rplus (J x) = J (Rplus x) := by
    simp only [Rplus, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_smul,
      map_sub]
    rw [hRJ2 x, hJ2R (J x), map_neg]; module
  have hRplus_tr : LinearMap.trace ℝ Im𝕆 Rplus = 0 := by
    have hT1_tr : LinearMap.trace ℝ Im𝕆 T1 = 0 := by
      rcases (mem_g2Comp27_iff ι).mp (symRank1End_mem_g2Comp27 ι hn) with ⟨S, _, hS, hEq⟩
      rw [show T1 = α • S by simp [T1, tensorOfEnd_injective ι hEq.symm], map_smul, hS, smul_zero]
    have hT6_tr : LinearMap.trace ℝ Im𝕆 T6 = 0 := by
      have h6 := su3Embed6Sym_mem_g2Comp27 ι (n := n) (u := ι.symm v) (by
        rw [mem_su3PerpV_iff, ← ι.inner_map_map, ι.apply_symm_apply]; exact hvn)
      rw [← tensorOfEnd_symPairEnd, ι.apply_symm_apply] at h6
      rcases (mem_g2Comp27_iff ι).mp h6 with ⟨S, _, hS, hEq⟩
      have hEq' : T6 = S := tensorOfEnd_injective ι hEq
      rw [hEq']; exact hS
    have h12 : LinearMap.trace ℝ Im𝕆 Rminus = 0 := by
      rcases (mem_g2Comp27_iff ι).mp (su3Comp12_le_g2Comp27 ι hn hRminus_mem) with ⟨S, _, hS, hEq⟩
      have hEq' : Rminus = S := tensorOfEnd_injective ι hEq
      rw [hEq']; exact hS
    have hRtr : LinearMap.trace ℝ Im𝕆 R = 0 := by simp [R, hTr, hT1_tr, hT6_tr]
    rw [hRsplit, map_add, h12, add_zero] at hRtr; exact hRtr
  have hRplus_mem : tensorOfEnd ι Rplus ∈ su3Comp8Sym ι n := by
    let A : Im𝕆 →ₗ[ℝ] Im𝕆 := J.comp Rplus
    have hAperp : ∀ x : Im𝕆, ⟪(ι n).1, (A x).1⟫_ℝ = 0 := fun x ↦ by
      change ⟪ι n, J (Rplus x)⟫_ℝ = 0
      rw [real_inner_comm, crossLeftEnd_inner_skew, crossLeftEnd_self, inner_zero_right, neg_zero]
    have hRA : octRightMul V (ι n).1 (tensorOfEnd ι A) = tensorOfEnd ι Rplus := by
      rw [octRightMul_tensorOfEnd_of_perp ι n A hAperp]; congr 1
      refine LinearMap.ext fun x ↦ ?_
      simp only [A, LinearMap.comp_apply, LinearMap.neg_apply, J, crossLeftEnd_comp_self hnorm]
      have h0 : ⟪ι n, Rplus x⟫_ℝ = 0 := by rw [← hRplus_sym, hRplus_n, inner_zero_left]
      rw [h0, zero_smul, zero_sub, neg_neg]
    rw [← hRA]; refine ⟨tensorOfEnd ι A, ⟨tensorOfEnd_mem_g2Comp14 ι (fun x y ↦ ?_) ?_, fun p ↦ ?_⟩,
      rfl⟩
    · simp only [A, LinearMap.comp_apply]
      rw [crossLeftEnd_inner_skew, hRplus_sym, hRplus_comm]
    · let s : 𝕆 := ∑ i : Fin 7, CayleyDickson.cross (stdImagBasis i).1 (A (stdImagBasis i)).1
      have hs_im : s ∈ CayleyDickson.imaginary ℝ :=
        Submodule.sum_mem _ fun _ _ ↦ CayleyDickson.cross_mem_imaginary _ _
      have hs_n : ⟪(ι n).1, s⟫_ℝ = 0 := by
        rw [inner_sum]
        have ht (i : Fin 7) : ⟪(ι n).1, CayleyDickson.cross (stdImagBasis i).1
            (A (stdImagBasis i)).1⟫_ℝ = ⟪stdImagBasis i, Rplus (stdImagBasis i)⟫_ℝ := by
          rw [inner_cross_cyclic_im (ι n) (stdImagBasis i) (A (stdImagBasis i))]
          rw [← crossLeftEnd_apply_coe]
          change ⟪J (stdImagBasis i), J (Rplus (stdImagBasis i))⟫_ℝ = _
          rw [crossLeftEnd_inner_skew, crossLeftEnd_comp_self hnorm,
            show ⟪ι n, Rplus (stdImagBasis i)⟫_ℝ = 0 from by
              rw [← hRplus_sym, hRplus_n, inner_zero_left], zero_smul, zero_sub, inner_neg_right,
            neg_neg]
        rw [Finset.sum_congr rfl fun i _ ↦ ht i]
        simpa [LinearMap.trace_eq_matrix_trace ℝ stdImagBasis.toBasis, Matrix.trace,
          LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
          OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
          using hRplus_tr
      have hs_perp (u : Im𝕆) (hun : ⟪ι n, u⟫_ℝ = 0) : ⟪u.1, s⟫_ℝ = 0 := by
        have hstd := (isCayleyDicksonTriple_def stdI stdJ stdL).mp isCayleyDicksonTriple_std
        obtain ⟨γ, hγ⟩ := exists_aut_map_unit_imaginary hstd.1 hstd.2.2.2.1 (ι n).2 hnorm'
        let f : OrthonormalBasis (Fin 7) ℝ Im𝕆 := stdImagBasis.map (imaginaryIsometry γ)
        have hf0 : f 0 = ι n := Subtype.ext <| by simp [f, stdImagVec_def, hγ]
        have hfJ : J (f 1) = f 2 ∧ J (f 3) = f 4 ∧ J (f 6) = f 5 := by
          have hc (a b : Fin 7) (h : CayleyDickson.cross stdI (stdImagVec a) = stdImagVec b) :
              J (f a) = f b := Subtype.ext <| by
            simp only [J, crossLeftEnd_apply_coe, f, OrthonormalBasis.map_apply,
              imaginaryIsometry_apply, stdImagBasis_apply_coe, ← hγ, ← map_cross, h]
          refine ⟨hc 1 2 ?_, hc 3 4 ?_, hc 6 5 ?_⟩ <;> ext <;>
            simp [stdImagVec_def, CayleyDickson.cross_apply, stdI_def, stdJ_def, stdK_def,
              stdL_def, CayleyDickson.inl_def, CayleyDickson.doublingUnit_def, invOf_eq_inv] <;>
            norm_num
        let Φ : Im𝕆 →ₗ[ℝ] Im𝕆 →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
          (fun x y ↦ ⟪u.1, CayleyDickson.cross x.1 (A y).1⟫_ℝ)
          (fun _ _ _ ↦ by simp [map_add, inner_add_right])
          (fun _ _ _ ↦ by simp [real_inner_smul_right])
          (fun _ _ _ ↦ by simp [map_add, inner_add_right])
          (fun _ _ _ ↦ by simp [real_inner_smul_right])
        have hsum_eq : ⟪u.1, s⟫_ℝ = ∑ i : Fin 7, Φ (f i) (f i) := by
          rw [inner_sum]; exact sum_bilin_im_onb stdImagBasis f Φ
        have hpair (x : Im𝕆) (hxn : ⟪ι n, x⟫_ℝ = 0) : Φ (J x) (J x) = -Φ x x := by
          have hperp_r : ⟪ι n, Rplus x⟫_ℝ = 0 := by rw [← hRplus_sym, hRplus_n, inner_zero_left]
          have hJ2 : J (Rplus (J x)) = -Rplus x := by
            rw [hRplus_comm, crossLeftEnd_comp_self hnorm, hperp_r, zero_smul, zero_sub]
          simp only [Φ, LinearMap.mk₂_apply, A, LinearMap.comp_apply, hJ2, Submodule.coe_neg,
            map_neg, inner_neg_right, neg_inj]
          rw [inner_cross_cyclic_im u (J x) (Rplus x), inner_cross_cyclic_im u x (J (Rplus x)),
            crossLeftEnd_apply_coe, crossLeftEnd_apply_coe]
          exact inner_cross_cross_perp (ι n).2 hnorm' u.2 hun x.2 hxn (Rplus x).2 hperp_r
        have hfor (i : Fin 7) (hi : i ≠ 0) : ⟪ι n, f i⟫_ℝ = 0 := by
          rw [← hf0, orthonormal_iff_ite.mp f.orthonormal]; simp [hi.symm]
        rw [hsum_eq, Fin.sum_univ_seven, hf0, show Φ (ι n) (ι n) = 0 by simp [Φ, A, hRplus_n],
          ← hfJ.1, ← hfJ.2.1, ← hfJ.2.2, hpair (f 1) (hfor 1 (by decide)),
          hpair (f 3) (hfor 3 (by decide)), hpair (f 6) (hfor 6 (by decide))]; ring
      exact inner_self_eq_zero.mp (hs_perp ⟨s, hs_im⟩ hs_n)
    · rw [inner_tensorOfEnd_tmul]; simp [A, hRplus_n]
  have hT_eq : tensorOfEnd ι T =
      α • ((6 : ℝ) • su3Vec1B ι n - su3Vec1C ι n) + su3Embed6Sym ι n (ι.symm v) +
        tensorOfEnd ι Rplus + tensorOfEnd ι Rminus := by
    rw [← tensorOfEnd_symRank1End, ← tensorOfEnd_symPairEnd, ι.apply_symm_apply, ← map_smul,
      ← map_add, ← map_add, ← map_add]
    congr 1; simp only [T1, T6, Rplus, Rminus, R]; module
  rw [hT_eq]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))))
    (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right
      (by rw [su3Comp6_27_def]; exact ⟨ι.symm v, (mem_su3PerpV_iff (n := n)).mpr (by
        rw [← ι.inner_map_map, ι.apply_symm_apply]; exact hvn), rfl⟩)))))
    (Submodule.mem_sup_left (Submodule.mem_sup_right hRplus_mem)))
    (Submodule.mem_sup_right hRminus_mem)

/-- Branching $1 \otimes V = \mathbf{1} \oplus \mathbf{6}$. -/
theorem g2Comp7Real_eq_sup {n : V} (hn : ‖n‖ = 1) :
    g2Comp7Real ι = Submodule.span ℝ {su3Vec1A n} ⊔ su3Comp6_7Real n := by
  refine le_antisymm (fun w hw ↦ ?_) (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    ((mem_g2Comp7Real_iff ι).mpr ⟨n, (su3Vec1A_def n).symm⟩)))
    (by rw [su3Comp6_7Real_def]; rintro _ ⟨u, _, rfl⟩
        exact (mem_g2Comp7Real_iff ι).mpr ⟨u, (su3Embed6A_apply u).symm⟩))
  rcases (mem_g2Comp7Real_iff ι).mp hw with ⟨v, rfl⟩
  let u : V := v - ⟪n, v⟫_ℝ • n
  have hu : u ∈ su3PerpV n := by
    rw [mem_su3PerpV_iff, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hn, one_pow, mul_one, sub_self]
  rw [show (1 : 𝕆) ⊗ₜ[ℝ] v = ⟪n, v⟫_ℝ • su3Vec1A n + su3Embed6A u by
    simp [su3Vec1A_def, su3Embed6A_apply, u, TensorProduct.tmul_sub, TensorProduct.tmul_smul]]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _
    (Submodule.subset_span rfl)))
    (Submodule.mem_sup_right (by rw [su3Comp6_7Real_def]; exact ⟨u, hu, rfl⟩))

/-- Branching $\Lambda^2_7 V = \mathbf{1} \oplus \mathbf{6}$. -/
theorem g2Comp7Imag_eq_sup {n : V} (hn : ‖n‖ = 1) :
    g2Comp7Imag ι = Submodule.span ℝ {su3Vec1D ι n} ⊔ su3Comp6_7Imag ι n := by
  rw [g2Comp7Imag_eq_range]
  refine le_antisymm (fun w hw ↦ ?_) (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    ⟨n, (su3Vec1D_def ι n).symm⟩))
    (by rw [su3Comp6_7Imag_def]; rintro _ ⟨u, _, rfl⟩; exact ⟨u, (su3Embed6D_apply ι u).symm⟩))
  rcases hw with ⟨v, rfl⟩
  let u : V := v - ⟪n, v⟫_ℝ • n
  have hu : u ∈ su3PerpV n := by
    rw [mem_su3PerpV_iff, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hn, one_pow, mul_one, sub_self]
  rw [show lambda27Embed ι v = ⟪n, v⟫_ℝ • su3Vec1D ι n + su3Embed6D ι u by
    simp [su3Vec1D_def, su3Embed6D_apply, u, map_sub, map_smul]]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _
    (Submodule.subset_span rfl)))
    (Submodule.mem_sup_right (by rw [su3Comp6_7Imag_def]; exact ⟨u, hu, rfl⟩))

/-- Full $\mathrm{SU}(3)_n$-isotypic decomposition
$W = \mathbf{1}^{\oplus 4} \oplus \mathbf{6}^{\oplus 4} \oplus \mathbf{8}^{\oplus 2}
\oplus \mathbf{12}$ (`eq:su3-decomposition`). -/
theorem su3Isotypic_sup_eq_top {n : V} (hn : ‖n‖ = 1) :
    su3Comp1 ι n ⊔ su3Comp6 ι n ⊔ su3Comp8 ι n ⊔ su3Comp12 ι n = ⊤ := by
  let S := su3Comp1 ι n ⊔ su3Comp6 ι n ⊔ su3Comp8 ι n ⊔ su3Comp12 ι n
  have hm (k : Fin 4) : su3Vec1 ι n k ∈ su3Comp1 ι n := by
    rw [su3Comp1_def]; exact Submodule.subset_span ⟨k, rfl⟩
  have h1 : g2Comp1 ι ≤ S := by
    rw [g2Comp1_eq_span ι, Submodule.span_le, Set.singleton_subset_iff]
    have htr : g2TraceVec ι = su3Vec1 ι n 1 + su3Vec1 ι n 2 := by
      rw [su3Vec1_one, su3Vec1_two, su3Vec1B_def, su3Vec1C_def]; abel
    rw [htr]; exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.add_mem _ (hm 1) (hm 2))))
  have h7r : g2Comp7Real ι ≤ S := by
    rw [g2Comp7Real_eq_sup ι hn]; refine sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
        (by rw [← su3Vec1_zero ι n]; exact hm 0)))))) ?_
    exact fun _ hx ↦ Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right
      (by rw [su3Comp6_def]
          exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left hx)))))
  have h7i : g2Comp7Imag ι ≤ S := by
    rw [g2Comp7Imag_eq_sup ι hn]; refine sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
        (by rw [← su3Vec1_three ι n]; exact hm 3)))))) ?_
    exact fun _ hx ↦ Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right
      (by rw [su3Comp6_def]
          exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right hx)))))
  have h14 : g2Comp14 ι ≤ S := by
    rw [g2Comp14_eq_sup ι hn]; refine sup_le (fun _ hx ↦ Submodule.mem_sup_left
      (Submodule.mem_sup_right (Submodule.mem_sup_left hx))) (fun _ hx ↦ Submodule.mem_sup_left
      (Submodule.mem_sup_left (Submodule.mem_sup_right (by
        rw [su3Comp6_def]; exact Submodule.mem_sup_left (Submodule.mem_sup_right hx)))))
  have h27 : g2Comp27 ι ≤ S := by
    rw [g2Comp27_eq_sup ι hn]
    refine sup_le (sup_le (sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
      (fun _ hx ↦ Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right
        (by rw [su3Comp6_def]; exact Submodule.mem_sup_right hx))))) (fun _ hx ↦
      Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_sup_right hx))))
      (fun _ hx ↦ Submodule.mem_sup_right hx)
    rw [← su3Vec1_one ι n, ← su3Vec1_two ι n]
    exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.sub_mem _ (Submodule.smul_mem _ _ (hm 1)) (hm 2))))
  exact top_unique (by
    rw [← g2Isotypic_sup_eq_top ι]
    exact sup_le (sup_le (sup_le (sup_le h1 h7r) h7i) h14) h27)

private lemma inner_sym_trace_eq (T₁ T₂ : Im𝕆 →ₗ[ℝ] Im𝕆) (h₁ : T₁.IsSymmetric) :
    ⟪tensorOfEnd ι T₁, tensorOfEnd ι T₂⟫_ℝ = LinearMap.trace ℝ Im𝕆 (T₁.comp T₂) := by
  rw [inner_tensorOfEnd_tensorOfEnd, LinearMap.trace_eq_matrix_trace ℝ stdImagBasis.toBasis]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, LinearMap.comp_apply]
  exact Finset.sum_congr rfl fun i _ ↦ h₁ _ _

/-- Pairwise orthogonality of the four $\mathrm{SU}(3)_n$-isotypic components
$\mathbf{1}^{\oplus 4}, \mathbf{6}^{\oplus 4}, \mathbf{8}^{\oplus 2}, \mathbf{12}$. -/
theorem su3Isotypic_pairwise_orth {n : V} (hn : ‖n‖ = 1) {i j : Fin 4} (hij : i ≠ j)
    {x y : 𝕆 ⊗[ℝ] V}
    (hx : x ∈ ![su3Comp1 ι n, su3Comp6 ι n, su3Comp8 ι n, su3Comp12 ι n] i)
    (hy : y ∈ ![su3Comp1 ι n, su3Comp6 ι n, su3Comp8 ι n, su3Comp12 ι n] j) :
    ⟪x, y⟫_ℝ = 0 := by
  have := finiteDimensional_of_iso ι
  have hnorm : ‖ι n‖ = 1 := by simpa using ι.norm_map n ▸ hn
  have hO1 : g2TraceVec ι ∈ g2Comp1 ι := by rw [g2Comp1_eq_span ι]; exact Submodule.subset_span rfl
  have h7i_mem (u : V) : lambda27Embed ι u ∈ g2Comp7Imag ι := by
    rw [g2Comp7Imag_eq_range]; exact ⟨u, rfl⟩
  have hS1_eq : su3Comp1 ι n = Submodule.span ℝ {su3Vec1A n, g2TraceVec ι,
      tensorOfEnd ι (symRank1End (ι n)), su3Vec1D ι n} := by
    rw [su3Comp1_def]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨k, rfl⟩
      have hm (z : 𝕆 ⊗[ℝ] V) (hz : z ∈ ({su3Vec1A n, g2TraceVec ι,
          tensorOfEnd ι (symRank1End (ι n)), su3Vec1D ι n} : Set (𝕆 ⊗[ℝ] V))) :
          z ∈ Submodule.span ℝ {su3Vec1A n, g2TraceVec ι,
            tensorOfEnd ι (symRank1End (ι n)), su3Vec1D ι n} := Submodule.subset_span hz
      have hA := hm (su3Vec1A n) (by simp); have hO := hm (g2TraceVec ι) (by simp)
      have hR := hm (tensorOfEnd ι (symRank1End (ι n))) (by simp)
      have hD := hm (su3Vec1D ι n) (by simp)
      fin_cases k
      · change su3Vec1 ι n 0 ∈ _; rw [su3Vec1_zero]; exact hA
      · have hB : su3Vec1 ι n 1 =
            (1 / 7 : ℝ) • (g2TraceVec ι + tensorOfEnd ι (symRank1End (ι n))) := by
          rw [tensorOfEnd_symRank1End, su3Vec1_one, su3Vec1B_def, su3Vec1C_def]; module
        change su3Vec1 ι n 1 ∈ _; rw [hB]; exact Submodule.smul_mem _ _ (Submodule.add_mem _ hO hR)
      · have hC : su3Vec1 ι n 2 =
            (1 / 7 : ℝ) • ((6 : ℝ) • g2TraceVec ι - tensorOfEnd ι (symRank1End (ι n))) := by
          rw [tensorOfEnd_symRank1End, su3Vec1_two, su3Vec1B_def, su3Vec1C_def]; module
        change su3Vec1 ι n 2 ∈ _; rw [hC]
        exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hO) hR)
      · change su3Vec1 ι n 3 ∈ _; rw [su3Vec1_three]; exact hD
    · intro z hz
      have hm (k : Fin 4) : su3Vec1 ι n k ∈ Submodule.span ℝ (Set.range (su3Vec1 ι n)) :=
        Submodule.subset_span ⟨k, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · rw [← su3Vec1_zero ι n]; exact hm 0
      · rw [show g2TraceVec ι = su3Vec1 ι n 1 + su3Vec1 ι n 2 by
          rw [su3Vec1_one, su3Vec1_two, su3Vec1B_def, su3Vec1C_def]; abel]
        exact Submodule.add_mem _ (hm 1) (hm 2)
      · rw [tensorOfEnd_symRank1End, ← su3Vec1_one ι n, ← su3Vec1_two ι n]
        exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (hm 1)) (hm 2)
      · rw [← su3Vec1_three ι n]; exact hm 3
  have h1_sym_orth {T : Im𝕆 →ₗ[ℝ] Im𝕆} (hTn : T (ι n) = 0) (hTr : LinearMap.trace ℝ Im𝕆 T = 0) :
      ⟪tensorOfEnd ι (symRank1End (ι n)), tensorOfEnd ι T⟫_ℝ = 0 := by
    rw [inner_tensorOfEnd_tensorOfEnd]
    simp only [symRank1End_apply, inner_sub_left,
      real_inner_smul_left, Finset.sum_sub_distrib]
    have h1 : ∑ i : Fin 7, 7 * ⟪ι n, stdImagBasis i⟫_ℝ * ⟪ι n, T (stdImagBasis i)⟫_ℝ =
        7 * ⟪ι n, T (ι n)⟫_ℝ := by
      have hr : T (ι n) = ∑ i : Fin 7, ⟪stdImagBasis i, ι n⟫_ℝ • T (stdImagBasis i) := by
        rw [Finset.sum_congr rfl fun i _ ↦ (map_smul T _ _).symm, ← map_sum,
          stdImagBasis.sum_repr' (ι n)]
      rw [hr, inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by
        rw [real_inner_smul_right, real_inner_comm (ι n)]; ring
    have h2 : ∑ i : Fin 7, ⟪stdImagBasis i, T (stdImagBasis i)⟫_ℝ = 0 := by
      simpa [LinearMap.trace_eq_matrix_trace ℝ stdImagBasis.toBasis, Matrix.trace,
        LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
        OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply] using hTr
    rw [h1, hTn, inner_zero_right, mul_zero, h2, sub_self]
  have h6_sym_orth {u : V} {T : Im𝕆 →ₗ[ℝ] Im𝕆} (hSym : T.IsSymmetric) (hTn : T (ι n) = 0) :
      ⟪su3Embed6Sym ι n u, tensorOfEnd ι T⟫_ℝ = 0 := by
    rw [← tensorOfEnd_symPairEnd, inner_tensorOfEnd_tensorOfEnd]
    simp only [symPairEnd_apply, inner_add_left,
      real_inner_smul_left, Finset.sum_add_distrib]
    have hsum (a b : Im𝕆) : ∑ i : Fin 7, ⟪b, stdImagBasis i⟫_ℝ * ⟪a, T (stdImagBasis i)⟫_ℝ =
        ⟪a, T b⟫_ℝ := by
      have hr : T b = ∑ i : Fin 7, ⟪stdImagBasis i, b⟫_ℝ • T (stdImagBasis i) := by
        rw [Finset.sum_congr rfl fun i _ ↦ (map_smul T _ _).symm, ← map_sum,
          stdImagBasis.sum_repr' b]
      rw [hr, inner_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [real_inner_smul_right, real_inner_comm b]
    rw [hsum, hsum, hTn, inner_zero_right, add_zero, ← hSym, hTn, inner_zero_left]
  have h8sym_char {w : 𝕆 ⊗[ℝ] V} (hw : w ∈ su3Comp8Sym ι n) :
      ∃ T : Im𝕆 →ₗ[ℝ] Im𝕆, T.IsSymmetric ∧ LinearMap.trace ℝ Im𝕆 T = 0 ∧ T (ι n) = 0 ∧
        (∀ z, T (crossLeftEnd (ι n) z) = crossLeftEnd (ι n) (T z)) ∧ w = tensorOfEnd ι T := by
    rcases hw with ⟨u, hu, rfl⟩
    rcases (mem_su3Comp8Skew_iff_exists_der ι).mp hu with ⟨D, hD, hDn, rfl⟩
    have hDm := mem_octDerSubmodule_iff.mp hD
    have hperp : ∀ z : Im𝕆, ⟪(ι n).1, (octDerRestrict D hD z).1⟫_ℝ = 0 := fun z ↦ by
      rw [octDerRestrict_apply_coe, real_inner_comm, octDer_inner_skew hD z.2 (ι n).2, hDn,
        inner_zero_right, neg_zero]
    rw [octRightMul_tensorOfEnd_of_perp ι n _ hperp]
    rcases (mem_g2Comp27_iff ι).mp (su3Comp8Sym_le_g2Comp27 ι n ⟨_, hu, rfl⟩) with ⟨S, hS, hTr, hEq⟩
    rw [octRightMul_tensorOfEnd_of_perp ι n _ hperp] at hEq
    have hT := tensorOfEnd_injective ι hEq
    have hDn' : octDerRestrict D hD (ι n) = 0 :=
      Subtype.ext (by rw [octDerRestrict_apply_coe, hDn]; rfl)
    refine ⟨_, hT ▸ hS, hT ▸ hTr, by simp [hDn'], fun z ↦ ?_, rfl⟩
    have hcomm : octDerRestrict D hD (crossLeftEnd (ι n) z) =
        crossLeftEnd (ι n) (octDerRestrict D hD z) := Subtype.ext <| by
      simp only [octDerRestrict_apply_coe, crossLeftEnd_apply_coe, CayleyDickson.cross_apply,
        map_smul, map_sub, hDm (ι n).1 z.1, hDm z.1 (ι n).1, hDn, zero_mul, mul_zero, zero_add,
        add_zero]
    simp [hcomm]
  have h12_tr {S : Im𝕆 →ₗ[ℝ] Im𝕆} (hSym : S.IsSymmetric) (hSn : S (ι n) = 0)
      (hAnti : ∀ z, S (crossLeftEnd (ι n) z) = -crossLeftEnd (ι n) (S z)) :
      LinearMap.trace ℝ Im𝕆 S = 0 := by
    rcases (mem_g2Comp27_iff ι).mp (su3Comp12_le_g2Comp27 ι hn ⟨S, ⟨hSym, hSn, hAnti⟩, rfl⟩) with
      ⟨S', _, hTr, hEq⟩
    have hEq' : S = S' := tensorOfEnd_injective ι hEq
    rw [hEq']; exact hTr
  have h16 : ∀ a ∈ su3Comp1 ι n, ∀ b ∈ su3Comp6 ι n, ⟪a, b⟫_ℝ = 0 := by
    intro a ha b hb; rw [hS1_eq] at ha; rw [su3Comp6_def] at hb
    refine Submodule.span_induction (p := fun z _ ↦ ⟪z, b⟫_ℝ = 0) ?_ (inner_zero_left _)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
      (fun r _ _ h ↦ by rw [real_inner_smul_left, h, mul_zero]) ha
    intro z hz
    rcases Submodule.mem_sup.mp hb with ⟨b1, hb1, b27, hb27, rfl⟩
    rcases Submodule.mem_sup.mp hb1 with ⟨b2, hb2, b14, hb14, rfl⟩
    rcases Submodule.mem_sup.mp hb2 with ⟨b7r, hb7r, b7i, hb7i, rfl⟩
    rw [su3Comp6_7Real_def] at hb7r; rw [su3Comp6_7Imag_def] at hb7i
    rw [su3Comp6_14_def] at hb14; rw [su3Comp6_27_def] at hb27
    simp only [inner_add_right]
    have g7r : b7r ∈ g2Comp7Real ι := by
      rcases hb7r with ⟨u, _, rfl⟩
      exact (mem_g2Comp7Real_iff ι).mpr ⟨u, (su3Embed6A_apply u).symm⟩
    have g7i : b7i ∈ g2Comp7Imag ι := by
      rcases hb7i with ⟨u, _, rfl⟩; rw [su3Embed6D_apply]; exact h7i_mem u
    have g14 : b14 ∈ g2Comp14 ι := by
      rcases hb14 with ⟨u, _, rfl⟩; exact su3Embed6Der_mem_g2Comp14 ι n u
    have g27 : b27 ∈ g2Comp27 ι := by
      rcases hb27 with ⟨u, hu, rfl⟩; exact su3Embed6Sym_mem_g2Comp27 ι hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · have hz7r : su3Vec1A n ∈ g2Comp7Real ι :=
        (mem_g2Comp7Real_iff ι).mpr ⟨n, (su3Vec1A_def n).symm⟩
      rw [g2Isotypic_pairwise_orth ι (i := 1) (j := 2) (by decide) hz7r g7i,
        g2Isotypic_pairwise_orth ι (i := 1) (j := 3) (by decide) hz7r g14,
        g2Isotypic_pairwise_orth ι (i := 1) (j := 4) (by decide) hz7r g27]
      rcases hb7r with ⟨u, hu, rfl⟩
      simp [su3Vec1A_def, su3Embed6A_apply, TensorProduct.inner_tmul, mem_su3PerpV_iff.mp hu]
    · rw [g2Isotypic_pairwise_orth ι (i := 0) (j := 1) (by decide) hO1 g7r,
        g2Isotypic_pairwise_orth ι (i := 0) (j := 2) (by decide) hO1 g7i,
        g2Isotypic_pairwise_orth ι (i := 0) (j := 3) (by decide) hO1 g14,
        g2Isotypic_pairwise_orth ι (i := 0) (j := 4) (by decide) hO1 g27]; ring
    · have hz27 := symRank1End_mem_g2Comp27 ι hn
      rw [g2Isotypic_pairwise_orth ι (i := 4) (j := 1) (by decide) hz27 g7r,
        g2Isotypic_pairwise_orth ι (i := 4) (j := 2) (by decide) hz27 g7i,
        g2Isotypic_pairwise_orth ι (i := 4) (j := 3) (by decide) hz27 g14]
      rcases hb27 with ⟨u, hu, rfl⟩
      have htr6 : LinearMap.trace ℝ Im𝕆 (symPairEnd (ι n) (ι u)) = 0 := by
        rcases (mem_g2Comp27_iff ι).mp (su3Embed6Sym_mem_g2Comp27 ι hu) with ⟨S, _, hTr, hEq⟩
        rw [← tensorOfEnd_symPairEnd] at hEq
        have hEq' : symPairEnd (ι n) (ι u) = S := tensorOfEnd_injective ι hEq
        rw [hEq']; exact hTr
      rw [← tensorOfEnd_symPairEnd, inner_tensorOfEnd_tensorOfEnd]
      simp only [symRank1End_apply, symPairEnd_apply, inner_sub_left,
        real_inner_smul_left, Finset.sum_sub_distrib]
      have h1 : ∑ k : Fin 7, 7 * ⟪ι n, stdImagBasis k⟫_ℝ *
          ⟪ι n, ⟪ι u, stdImagBasis k⟫_ℝ • ι n + ⟪ι n, stdImagBasis k⟫_ℝ • ι u⟫_ℝ = 0 := by
        have hnu : ⟪ι n, ι u⟫_ℝ = 0 := by rw [ι.inner_map_map]; exact mem_su3PerpV_iff.mp hu
        have hsum : ∑ k : Fin 7, ⟪ι n, stdImagBasis k⟫_ℝ * ⟪ι u, stdImagBasis k⟫_ℝ = 0 := by
          have ht (k : Fin 7) : ⟪ι n, stdImagBasis k⟫_ℝ * ⟪ι u, stdImagBasis k⟫_ℝ =
              ⟪ι n, stdImagBasis k⟫_ℝ * ⟪stdImagBasis k, ι u⟫_ℝ := by rw [real_inner_comm (ι u)]
          rw [Finset.sum_congr rfl fun k _ ↦ ht k, stdImagBasis.sum_inner_mul_inner, hnu]
        simp_rw [inner_add_right, real_inner_smul_right, hnu, mul_zero, add_zero,
          real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one, mul_assoc, ← Finset.mul_sum, hsum,
          mul_zero]
      have h2 : ∑ k : Fin 7, ⟪stdImagBasis k, symPairEnd (ι n) (ι u) (stdImagBasis k)⟫_ℝ = 0 := by
        rw [LinearMap.trace_eq_matrix_trace ℝ stdImagBasis.toBasis] at htr6
        simpa only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
          OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
          OrthonormalBasis.repr_apply_apply] using htr6
      have h2' : ∑ k : Fin 7, ⟪stdImagBasis k, ⟪ι u, stdImagBasis k⟫_ℝ • ι n +
          ⟪ι n, stdImagBasis k⟫_ℝ • ι u⟫_ℝ = 0 := by
        simpa only [symPairEnd_apply] using h2
      rw [h1, h2']; ring
    · rw [su3Vec1D_def, g2Isotypic_pairwise_orth ι (i := 2) (j := 1) (by decide) (h7i_mem n) g7r,
        g2Isotypic_pairwise_orth ι (i := 2) (j := 3) (by decide) (h7i_mem n) g14,
        g2Isotypic_pairwise_orth ι (i := 2) (j := 4) (by decide) (h7i_mem n) g27]
      rcases hb7i with ⟨u, hu, rfl⟩
      simp [su3Embed6D_apply, inner_lambda27Embed, mem_su3PerpV_iff.mp hu]
  have h1_27 {b : 𝕆 ⊗[ℝ] V} (hb : ∃ T : Im𝕆 →ₗ[ℝ] Im𝕆, T.IsSymmetric ∧
      LinearMap.trace ℝ Im𝕆 T = 0 ∧ T (ι n) = 0 ∧ b = tensorOfEnd ι T) :
      ∀ a ∈ su3Comp1 ι n, ⟪a, b⟫_ℝ = 0 := by
    rcases hb with ⟨T, hSym, hTr, hTn, rfl⟩
    have hb27 := tensorOfEnd_mem_g2Comp27 ι hSym hTr
    intro a ha; rw [hS1_eq] at ha
    refine Submodule.span_induction (p := fun z _ ↦ ⟪z, tensorOfEnd ι T⟫_ℝ = 0) ?_
      (inner_zero_left _) (fun _ _ _ _ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
      (fun r _ _ h ↦ by rw [real_inner_smul_left, h, mul_zero]) ha
    intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact g2Isotypic_pairwise_orth ι (i := 1) (j := 4) (by decide)
        ((mem_g2Comp7Real_iff ι).mpr ⟨n, (su3Vec1A_def n).symm⟩) hb27
    · exact g2Isotypic_pairwise_orth ι (i := 0) (j := 4) (by decide) hO1 hb27
    · exact h1_sym_orth hTn hTr
    · rw [su3Vec1D_def]
      exact g2Isotypic_pairwise_orth ι (i := 2) (j := 4) (by decide) (h7i_mem n) hb27
  have h18 : ∀ a ∈ su3Comp1 ι n, ∀ b ∈ su3Comp8 ι n, ⟪a, b⟫_ℝ = 0 := by
    intro a ha b hb; rcases Submodule.mem_sup.mp hb with ⟨b1, hb1, b2, hb2, rfl⟩
    rw [inner_add_right]
    have hb1_o : ⟪a, b1⟫_ℝ = 0 := by
      rw [hS1_eq] at ha
      refine Submodule.span_induction (p := fun z _ ↦ ⟪z, b1⟫_ℝ = 0) ?_ (inner_zero_left _)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
        (fun r _ _ h ↦ by rw [real_inner_smul_left, h, mul_zero]) ha
      intro z hz; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact g2Isotypic_pairwise_orth ι (i := 1) (j := 3) (by decide)
          ((mem_g2Comp7Real_iff ι).mpr ⟨n, (su3Vec1A_def n).symm⟩) hb1.1
      · exact g2Isotypic_pairwise_orth ι (i := 0) (j := 3) (by decide) hO1 hb1.1
      · exact g2Isotypic_pairwise_orth ι (i := 4) (j := 3) (by decide)
          (symRank1End_mem_g2Comp27 ι hn) hb1.1
      · rw [su3Vec1D_def]
        exact g2Isotypic_pairwise_orth ι (i := 2) (j := 3) (by decide) (h7i_mem n) hb1.1
    rcases h8sym_char hb2 with ⟨T, hS, hTr, hTn, _, rfl⟩
    rw [hb1_o, h1_27 ⟨T, hS, hTr, hTn, rfl⟩ a ha, add_zero]
  have h112 : ∀ a ∈ su3Comp1 ι n, ∀ b ∈ su3Comp12 ι n, ⟪a, b⟫_ℝ = 0 := fun a ha b hb ↦ by
    rcases hb with ⟨S, ⟨hSym, hSn, hAnti⟩, rfl⟩
    exact h1_27 ⟨S, hSym, h12_tr hSym hSn hAnti, hSn, rfl⟩ a ha
  have h6_27 {b : 𝕆 ⊗[ℝ] V} (hb : ∃ T : Im𝕆 →ₗ[ℝ] Im𝕆, T.IsSymmetric ∧
      LinearMap.trace ℝ Im𝕆 T = 0 ∧ T (ι n) = 0 ∧ b = tensorOfEnd ι T) :
      ∀ a ∈ su3Comp6 ι n, ⟪a, b⟫_ℝ = 0 := by
    rcases hb with ⟨T, hSym, hTr, hTn, rfl⟩
    have hb27 := tensorOfEnd_mem_g2Comp27 ι hSym hTr
    intro a ha; rw [su3Comp6_def] at ha
    rcases Submodule.mem_sup.mp ha with ⟨a1, ha1, a27, ha27, rfl⟩
    rcases Submodule.mem_sup.mp ha1 with ⟨a2, ha2, a14, ha14, rfl⟩
    rcases Submodule.mem_sup.mp ha2 with ⟨a7r, ha7r, a7i, ha7i, rfl⟩
    rw [su3Comp6_7Real_def] at ha7r; rw [su3Comp6_7Imag_def] at ha7i
    rw [su3Comp6_14_def] at ha14; rw [su3Comp6_27_def] at ha27
    simp only [inner_add_left]
    rw [g2Isotypic_pairwise_orth ι (i := 1) (j := 4) (by decide)
          (by rcases ha7r with ⟨u, _, rfl⟩
              exact (mem_g2Comp7Real_iff ι).mpr ⟨u, (su3Embed6A_apply u).symm⟩) hb27,
        g2Isotypic_pairwise_orth ι (i := 2) (j := 4) (by decide)
          (by rcases ha7i with ⟨u, _, rfl⟩; rw [su3Embed6D_apply]; exact h7i_mem u) hb27,
        g2Isotypic_pairwise_orth ι (i := 3) (j := 4) (by decide)
          (by rcases ha14 with ⟨u, _, rfl⟩; exact su3Embed6Der_mem_g2Comp14 ι n u) hb27]
    rcases ha27 with ⟨u, _, rfl⟩; rw [h6_sym_orth hSym hTn]; ring
  have h68 : ∀ a ∈ su3Comp6 ι n, ∀ b ∈ su3Comp8 ι n, ⟪a, b⟫_ℝ = 0 := by
    intro a ha b hb; rcases Submodule.mem_sup.mp hb with ⟨b1, hb1, b2, hb2, rfl⟩
    rw [inner_add_right]
    have hb1_o : ⟪a, b1⟫_ℝ = 0 := by
      have ha' := ha; rw [su3Comp6_def] at ha'
      rcases Submodule.mem_sup.mp ha' with ⟨a1, ha1, a27, ha27, rfl⟩
      rcases Submodule.mem_sup.mp ha1 with ⟨a2, ha2, a14, ha14, rfl⟩
      rcases Submodule.mem_sup.mp ha2 with ⟨a7r, ha7r, a7i, ha7i, rfl⟩
      rw [su3Comp6_7Real_def] at ha7r; rw [su3Comp6_7Imag_def] at ha7i
      rw [su3Comp6_27_def] at ha27
      have ga27 : a27 ∈ g2Comp27 ι := by
        rcases ha27 with ⟨u, hu, rfl⟩; exact su3Embed6Sym_mem_g2Comp27 ι hu
      simp only [inner_add_left]
      rw [g2Isotypic_pairwise_orth ι (i := 1) (j := 3) (by decide)
            (by rcases ha7r with ⟨u, _, rfl⟩
                exact (mem_g2Comp7Real_iff ι).mpr ⟨u, (su3Embed6A_apply u).symm⟩) hb1.1,
          g2Isotypic_pairwise_orth ι (i := 2) (j := 3) (by decide)
            (by rcases ha7i with ⟨u, _, rfl⟩; rw [su3Embed6D_apply]; exact h7i_mem u) hb1.1,
          g2Isotypic_pairwise_orth ι (i := 4) (j := 3) (by decide) ga27 hb1.1,
          real_inner_comm b1 a14, su3Comp8Skew_orth_su3Comp6_14 ι hb1 ha14]; ring
    rcases h8sym_char hb2 with ⟨T, hS, hTr, hTn, _, rfl⟩
    rw [hb1_o, h6_27 ⟨T, hS, hTr, hTn, rfl⟩ a ha, add_zero]
  have h612 : ∀ a ∈ su3Comp6 ι n, ∀ b ∈ su3Comp12 ι n, ⟪a, b⟫_ℝ = 0 := fun a ha b hb ↦ by
    rcases hb with ⟨S, ⟨hSym, hSn, hAnti⟩, rfl⟩
    exact h6_27 ⟨S, hSym, h12_tr hSym hSn hAnti, hSn, rfl⟩ a ha
  have h812 : ∀ a ∈ su3Comp8 ι n, ∀ b ∈ su3Comp12 ι n, ⟪a, b⟫_ℝ = 0 := by
    intro a ha b hb; rcases Submodule.mem_sup.mp ha with ⟨a1, ha1, a2, ha2, rfl⟩
    rw [inner_add_left, g2Isotypic_pairwise_orth ι (i := 3) (j := 4) (by decide) ha1.1
      (su3Comp12_le_g2Comp27 ι hn hb), zero_add]
    rcases h8sym_char ha2 with ⟨T, hTSym, _, hTn, hTcomm, rfl⟩
    rcases hb with ⟨S, ⟨hSSym, hSn, hSanti⟩, rfl⟩
    rw [inner_sym_trace_eq ι T S hTSym]
    let J := crossLeftEnd (ι n)
    have h1 : (T.comp (S.comp J)).comp J = -(T.comp S) := LinearMap.ext fun z ↦ by
      simp only [LinearMap.comp_apply, LinearMap.neg_apply, J, crossLeftEnd_comp_self hnorm,
        map_sub, map_smul, hSn, smul_zero, zero_sub, map_neg]
    have h2 : J.comp (T.comp (S.comp J)) = T.comp S := LinearMap.ext fun z ↦ by
      simp only [LinearMap.comp_apply, J, hSanti, map_neg, ← hTcomm, crossLeftEnd_comp_self hnorm]
      have h0 : ⟪ι n, S z⟫_ℝ = 0 := by rw [← hSSym, hSn, inner_zero_left]
      rw [h0, zero_smul, zero_sub, map_neg, neg_neg]
    have htr := LinearMap.trace_mul_comm ℝ (T.comp (S.comp J)) J
    change LinearMap.trace ℝ Im𝕆 ((T.comp (S.comp J)).comp J) =
      LinearMap.trace ℝ Im𝕆 (J.comp (T.comp (S.comp J))) at htr
    rw [h1, h2, map_neg] at htr; linarith
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | exact h16 x hx y hy
    | exact h18 x hx y hy
    | exact h112 x hx y hy
    | exact h68 x hx y hy
    | exact h612 x hx y hy
    | exact h812 x hx y hy
    | (rw [real_inner_comm]; exact h16 y hy x hx)
    | (rw [real_inner_comm]; exact h18 y hy x hx)
    | (rw [real_inner_comm]; exact h112 y hy x hx)
    | (rw [real_inner_comm]; exact h68 y hy x hx)
    | (rw [real_inner_comm]; exact h612 y hy x hx)
    | (rw [real_inner_comm]; exact h812 y hy x hx)

/-- Dimension of `su3Comp12 ι n` is $12$ for unit $n \in V$. -/
theorem finrank_su3Comp12 {n : V} (hn : ‖n‖ = 1) : Module.finrank ℝ (su3Comp12 ι n) = 12 := by
  have := finiteDimensional_of_iso ι
  have hsup {A B C : Submodule ℝ (𝕆 ⊗[ℝ] V)} (h1 : ∀ x ∈ A, ∀ z ∈ C, ⟪x, z⟫_ℝ = 0)
      (h2 : ∀ y ∈ B, ∀ z ∈ C, ⟪y, z⟫_ℝ = 0) : ∀ w ∈ A ⊔ B, ∀ z ∈ C, ⟪w, z⟫_ℝ = 0 :=
    fun _ hw z hz ↦ by
      rcases Submodule.mem_sup.mp hw with ⟨x, hx, y, hy, rfl⟩
      rw [inner_add_left, h1 x hx z hz, h2 y hy z hz, add_zero]
  have o01 : ∀ x ∈ su3Comp1 ι n, ∀ y ∈ su3Comp6 ι n, ⟪x, y⟫_ℝ = 0 :=
    fun _ hx _ hy ↦ su3Isotypic_pairwise_orth ι hn (i := 0) (j := 1) (by decide) hx hy
  have o02 : ∀ x ∈ su3Comp1 ι n, ∀ y ∈ su3Comp8 ι n, ⟪x, y⟫_ℝ = 0 :=
    fun _ hx _ hy ↦ su3Isotypic_pairwise_orth ι hn (i := 0) (j := 2) (by decide) hx hy
  have o12 : ∀ x ∈ su3Comp6 ι n, ∀ y ∈ su3Comp8 ι n, ⟪x, y⟫_ℝ = 0 :=
    fun _ hx _ hy ↦ su3Isotypic_pairwise_orth ι hn (i := 1) (j := 2) (by decide) hx hy
  have o03 : ∀ x ∈ su3Comp1 ι n, ∀ y ∈ su3Comp12 ι n, ⟪x, y⟫_ℝ = 0 :=
    fun _ hx _ hy ↦ su3Isotypic_pairwise_orth ι hn (i := 0) (j := 3) (by decide) hx hy
  have o13 : ∀ x ∈ su3Comp6 ι n, ∀ y ∈ su3Comp12 ι n, ⟪x, y⟫_ℝ = 0 :=
    fun _ hx _ hy ↦ su3Isotypic_pairwise_orth ι hn (i := 1) (j := 3) (by decide) hx hy
  have o23 : ∀ x ∈ su3Comp8 ι n, ∀ y ∈ su3Comp12 ι n, ⟪x, y⟫_ℝ = 0 :=
    fun _ hx _ hy ↦ su3Isotypic_pairwise_orth ι hn (i := 2) (j := 3) (by decide) hx hy
  have htop : Module.finrank ℝ
      ↥(su3Comp1 ι n ⊔ su3Comp6 ι n ⊔ su3Comp8 ι n ⊔ su3Comp12 ι n) = 56 := by
    rw [su3Isotypic_sup_eq_top ι hn, finrank_top, finrank_spaceW ι]
  rw [finrank_sup_orth ι (hsup (hsup o03 o13) o23), finrank_sup_orth ι (hsup o02 o12),
      finrank_sup_orth ι o01, finrank_su3Comp1 ι hn, finrank_su3Comp6 ι hn,
      finrank_su3Comp8 ι hn] at htop
  omega

end SU3Decomposition

end Papers.arxiv_2610_26613
