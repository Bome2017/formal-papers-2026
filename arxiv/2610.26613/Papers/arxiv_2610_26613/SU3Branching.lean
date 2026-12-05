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

public import PaperLib.Algebra.Octonion.CompactG2Stabilizers
public import Papers.arxiv_2610_26613.RealSpectrum
public import Papers.arxiv_2610_26613.StructureOperator

import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Complex Slices, Slice Pencil, and $\mathrm{SU}(3)_n$ Branching ($\mathbf{1}$ and $\mathbf{6}$)

Complex slice $\mathbb{C}_{\hat{n}} = \mathbb{R} \oplus \mathbb{R}\hat{n}$, slice pencil
$H_{n,Q} = h - Q R_{\hat{n}}$, $\mathrm{SU}(3)_n$-equivariance, cross-product complex structure
$J_n$, and explicit constructions of the $\mathrm{SU}(3)_n$-isotypic components
$\mathbf{1}^{\oplus 4}$ and $\mathbf{6}^{\oplus 4}$ in $W = \mathbb{O} \otimes_{\mathbb{R}} V$
together with the explicit actions of $h$ and $R_{\hat{n}}$, proved under standard Lean axioms.

## Source correspondence

* `sections/02-one-step-spectrum.tex` (`arXiv:2610.26613v1`):
  complex slice $\mathbb{C}_{\hat{n}}$, slice pencil $H_{n,Q}$, $\mathrm{SU}(3)_n$-equivariance,
  complex structure $J_n$, and the $\mathbf{1}^{\oplus 4}$ and $\mathbf{6}^{\oplus 4}$ summands
  in `eq:su3-decomposition`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix TensorProduct
open DivisionOctonionReal
open TauCeti
open TauCeti.DivisionOctonionReal hiding stabUnit mem_stabUnit_iff stdPerp mem_stdPerp_iff
  mem_stdPerp_iff_coords

namespace Papers.arxiv_2610_26613

local notation "𝕆" => DivisionOctonionReal
local notation "Im𝕆" => Subtype (fun x : 𝕆 ↦ x ∈ (CayleyDickson.imaginary ℝ : Submodule ℝ 𝕆))

/-! ### Complex slice $\mathbb{C}_{\hat{n}}$, slice pencil $H_{n,Q}$, and equivariance -/

section SliceAndPencil

/-- Complex slice $\mathbb{C}_{\hat{n}} = \mathbb{R} \oplus \mathbb{R}\hat{n} \subset \mathbb{O}$.
-/
def octSlice (nHat : 𝕆) : Submodule ℝ 𝕆 := Submodule.span ℝ {(1 : 𝕆), nHat}

/-- Defining formula for `octSlice`. -/
theorem octSlice_def (nHat : 𝕆) : octSlice nHat = Submodule.span ℝ {(1 : 𝕆), nHat} := (rfl)

/-- Membership in `octSlice nHat` is equivalent to $\lambda = \mu \cdot 1 + Q \hat{n}$. -/
@[simp, grind =] theorem mem_octSlice_iff {nHat lam : 𝕆} :
    lam ∈ octSlice nHat ↔ ∃ μ Q : ℝ, lam = μ • (1 : 𝕆) + Q • nHat := by
  rw [octSlice_def, Submodule.mem_span_pair]
  exact ⟨fun ⟨μ, Q, h⟩ ↦ ⟨μ, Q, h.symm⟩, fun ⟨μ, Q, h⟩ ↦ ⟨μ, Q, h.symm⟩⟩

/-- Uniqueness of coordinates $(\mu, Q)$ in $\mathbb{C}_{\hat{n}}$ for nonzero imaginary
$\hat{n}$. -/
theorem octSlice_coords_unique {nHat : 𝕆} (hn : nHat ∈ CayleyDickson.imaginary ℝ)
    (hne : nHat ≠ 0) {μ₁ Q₁ μ₂ Q₂ : ℝ}
    (h : μ₁ • (1 : 𝕆) + Q₁ • nHat = μ₂ • (1 : 𝕆) + Q₂ • nHat) :
    μ₁ = μ₂ ∧ Q₁ = Q₂ := by
  have hre := congrArg octRe h
  simp only [octRe_add, octRe_smul, octRe_one, mul_one, octRe_eq_zero_iff.mpr hn, mul_zero,
    add_zero] at hre
  subst hre
  have hq : (Q₁ - Q₂) • nHat = 0 := by rw [sub_smul]; exact sub_eq_zero.mpr (add_left_cancel h)
  exact ⟨rfl, sub_eq_zero.mp ((smul_eq_zero.mp hq).resolve_right hne)⟩

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ι : V ≃ₗᵢ[ℝ] Im𝕆)

/-- Level-$1$ slice pencil $H_{n,Q} = h - Q R_{\hat{n}}$ on $W = \mathbb{O} \otimes_{\mathbb{R}} V$.
-/
noncomputable def slicePencil (n : V) (Q : ℝ) : Module.End ℝ (𝕆 ⊗[ℝ] V) :=
  structureOp ι - Q • octRightMul V (ι n).1

/-- Defining formula for `slicePencil`. -/
theorem slicePencil_def (n : V) (Q : ℝ) :
    slicePencil ι n Q = structureOp ι - Q • octRightMul V (ι n).1 := (rfl)

/-- Pointwise evaluation of `slicePencil`. -/
@[simp, grind =] theorem slicePencil_apply (n : V) (Q : ℝ) (w : 𝕆 ⊗[ℝ] V) :
    slicePencil ι n Q w = structureOp ι w - Q • octRightMul V (ι n).1 w := (rfl)

/-- Spectral equivalence $h(w) = w(\mu + Q\hat{n}) \iff H_{n,Q} w = \mu w$. -/
theorem structureOp_eq_octRightMul_slice_iff (n : V) (μ Q : ℝ) (w : 𝕆 ⊗[ℝ] V) :
    structureOp ι w = octRightMul V (μ • (1 : 𝕆) + Q • (ι n).1) w ↔
      slicePencil ι n Q w = μ • w := by
  rw [octRightMul_add, octRightMul_real, octRightMul_smul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply, slicePencil_apply]
  exact ⟨fun h ↦ by rw [h, add_sub_cancel_right], fun h ↦ by rw [← h, sub_add_cancel]⟩

/-- Equality of shifted operators $h - R_{\mu + Q\hat{n}} = H_{n,Q} - \mu I$. -/
theorem structureOp_sub_octRightMul_slice (n : V) (μ Q : ℝ) :
    structureOp ι - octRightMul V (μ • (1 : 𝕆) + Q • (ι n).1) =
      slicePencil ι n Q - μ • LinearMap.id := by
  rw [octRightMul_add, octRightMul_real, octRightMul_smul, slicePencil_def]; abel

/-- Kernel equivalence $\ker(h - R_{\mu + Q\hat{n}}) = \ker(H_{n,Q} - \mu I)$. -/
theorem ker_structureOp_sub_octRightMul_slice (n : V) (μ Q : ℝ) :
    LinearMap.ker (structureOp ι - octRightMul V (μ • (1 : 𝕆) + Q • (ι n).1)) =
      LinearMap.ker (slicePencil ι n Q - μ • LinearMap.id) := by
  rw [structureOp_sub_octRightMul_slice]

private lemma slice_neg_neg (n : V) (μ Q : ℝ) :
    μ • (1 : 𝕆) + (-Q) • (ι (-n)).1 = μ • (1 : 𝕆) + Q • (ι n).1 := by
  simp [map_neg]

/-- Signed-$Q$ symmetry of the slice pencil: $H_{-n,-Q} = H_{n,Q}$. -/
theorem slicePencil_neg_neg (n : V) (Q : ℝ) : slicePencil ι (-n) (-Q) = slicePencil ι n Q := by
  simp [slicePencil_def, map_neg, octRightMul_neg]

/-- $G_2$-covariance of `slicePencil`: $\gamma \cdot H_{n,Q}(w) = H_{\gamma n, Q}(\gamma \cdot w)$.
-/
theorem g2Act_slicePencil (γ : RingAut 𝕆) (n : V) (Q : ℝ) (w : 𝕆 ⊗[ℝ] V) :
    g2Act ι γ (slicePencil ι n Q w) = slicePencil ι (g2ActV ι γ n) Q (g2Act ι γ w) := by
  simp [slicePencil_apply, structureOp_g2Act, g2Act_octRightMul]

/-- $\mathrm{SU}(3)_n$-equivariance of $R_{\hat{n}}$. -/
theorem stabUnit_octRightMul {n : V} {γ : RingAut 𝕆} (hγ : γ ∈ stabUnit (ι n).1)
    (w : 𝕆 ⊗[ℝ] V) :
    g2Act ι γ (octRightMul V (ι n).1 w) = octRightMul V (ι n).1 (g2Act ι γ w) := by
  rw [g2Act_octRightMul, mem_stabUnit_iff.mp hγ]

/-- $\mathrm{SU}(3)_n$-equivariance of the slice pencil $H_{n,Q}$. -/
theorem stabUnit_slicePencil {n : V} {γ : RingAut 𝕆} (hγ : γ ∈ stabUnit (ι n).1) (Q : ℝ)
    (w : 𝕆 ⊗[ℝ] V) :
    g2Act ι γ (slicePencil ι n Q w) = slicePencil ι n Q (g2Act ι γ w) := by
  rw [g2Act_slicePencil, show g2ActV ι γ n = n from ι.injective (Subtype.ext <| by
    rw [coe_apply_g2ActV, mem_stabUnit_iff.mp hγ])]

/-- Evenness in $Q$ of the slice right spectrum for any unit $n \in V$. -/
theorem slice_mem_rightSpectrum_neg_iff {n : V} (hn : ‖n‖ = 1) (μ Q : ℝ) :
    μ • (1 : 𝕆) + (-Q) • (ι n).1 ∈ rightSpectrum ι ↔
      μ • (1 : 𝕆) + Q • (ι n).1 ∈ rightSpectrum ι := by
  have hnorm : ‖(ι n).1‖ = 1 := by simpa using ι.norm_map n ▸ hn
  obtain ⟨γ, hγ⟩ := exists_aut_map_unit_imaginary (ι n).2 hnorm
    (Submodule.neg_mem _ (ι n).2) (by rw [norm_neg, hnorm])
  have hmap : γ (μ • (1 : 𝕆) + Q • (ι n).1) = μ • (1 : 𝕆) + (-Q) • (ι n).1 := by
    rw [map_add, map_smul_one, map_smul_real, hγ, smul_neg, neg_smul]
  rw [← hmap, g2Act_mem_rightSpectrum_iff]

end SliceAndPencil

/-! ### Imaginary cross-product endomorphism $J_{\hat{n}}$ and octonion identities -/

section CrossEndHelpers

/-- Left cross-product endomorphism $J_u(x) = u \times x$ on $\mathrm{Im}\,\mathbb{O}$. -/
noncomputable def crossLeftEnd (u : Im𝕆) : Im𝕆 →ₗ[ℝ] Im𝕆 := -crossRightEnd u

/-- Coercion value of `crossLeftEnd`. -/
@[simp, grind =] theorem crossLeftEnd_apply_coe (u x : Im𝕆) :
    (crossLeftEnd u x : 𝕆) = CayleyDickson.cross u.1 x.1 := by
  rw [crossLeftEnd, LinearMap.neg_apply, Submodule.coe_neg, crossRightEnd_apply_coe,
    CayleyDickson.cross_swap, neg_neg]

/-- Skew-adjointness of `crossLeftEnd u`. -/
theorem crossLeftEnd_inner_skew (u x y : Im𝕆) :
    ⟪crossLeftEnd u x, y⟫_ℝ = -⟪x, crossLeftEnd u y⟫_ℝ := by
  rw [crossLeftEnd, LinearMap.neg_apply, LinearMap.neg_apply, inner_neg_left, inner_neg_right,
    crossRightEnd_inner_skew, neg_neg]

/-- `crossLeftEnd u` annihilates `u`. -/
@[simp, grind =] theorem crossLeftEnd_self (u : Im𝕆) : crossLeftEnd u u = 0 :=
  Subtype.ext (by simp [CayleyDickson.cross_self])

/-- Double cross product $J_u(J_u(x)) = \langle u, x \rangle u - x$ for unit
$u \in \mathrm{Im}\,\mathbb{O}$. -/
theorem crossLeftEnd_comp_self {u : Im𝕆} (hu : ‖u‖ = 1) (x : Im𝕆) :
    crossLeftEnd u (crossLeftEnd u x) = ⟪u, x⟫_ℝ • u - x := by
  apply Subtype.ext
  have h := CayleyDickson.cross_cross_eq_smul_sub_smul u.2 x.2
  rw [← CayleyDickson.inner_eq_imaginaryForm_of_mem x.2,
    ← CayleyDickson.inner_eq_imaginaryForm_of_mem u.2, real_inner_self_eq_norm_sq,
    show ‖u.1‖ = 1 from hu, one_pow, one_smul] at h
  simpa [Submodule.coe_sub, SetLike.val_smul] using h

/-- $G_2$-covariance of `crossLeftEnd`. -/
theorem imaginaryIsometry_crossLeftEnd (γ : RingAut 𝕆) (u x : Im𝕆) :
    imaginaryIsometry γ (crossLeftEnd u x) =
      crossLeftEnd (imaginaryIsometry γ u) (imaginaryIsometry γ x) :=
  Subtype.ext (by simp [map_cross])

private lemma lambda27Embed_eq_tensorOfEnd {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (ι : V ≃ₗᵢ[ℝ] Im𝕆) (u : V) :
    lambda27Embed ι u = tensorOfEnd ι (crossRightEnd (ι u)) := by
  rw [lambda27Embed_apply, tensorOfEnd_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [crossRightEnd_apply_coe]

/-- For unit $u \perp x$ in $\mathrm{Im}\,\mathbb{O}$, $(u \times x) \times u = -x$ in right-cross
form `crossRightEnd (crossLeftEnd u x) u = -x`. -/
theorem crossRightEnd_crossLeftEnd_self {u x : Im𝕆} (hu : ‖u‖ = 1) (hux : ⟪u, x⟫_ℝ = 0) :
    crossRightEnd (crossLeftEnd u x) u = -x := Subtype.ext <| by
  rw [crossRightEnd_apply_coe, ← crossLeftEnd_apply_coe, crossLeftEnd_comp_self hu, hux, zero_smul,
    zero_sub]

/-- Compatibility of the $7$-dimensional cross product with the complex structure $J_{\hat{n}}$ on
$\hat{n}^\perp$. -/
theorem inner_cross_cross_perp {nHat u x y : 𝕆}
    (hn : nHat ∈ CayleyDickson.imaginary ℝ) (hnorm : ‖nHat‖ = 1)
    (hu : u ∈ CayleyDickson.imaginary ℝ) (hnu : ⟪nHat, u⟫_ℝ = 0)
    (hx : x ∈ CayleyDickson.imaginary ℝ) (hnx : ⟪nHat, x⟫_ℝ = 0)
    (hy : y ∈ CayleyDickson.imaginary ℝ) (hny : ⟪nHat, y⟫_ℝ = 0) :
    ⟪CayleyDickson.cross u (CayleyDickson.cross nHat x), y⟫_ℝ =
      ⟪CayleyDickson.cross u x, CayleyDickson.cross nHat y⟫_ℝ := by
  have hstd := (isCayleyDicksonTriple_def stdI stdJ stdL).mp isCayleyDicksonTriple_std
  obtain ⟨γ, hγ⟩ := exists_aut_map_unit_imaginary hstd.1 hstd.2.2.2.1 hn hnorm
  let u' := γ⁻¹ u; let x' := γ⁻¹ x; let y' := γ⁻¹ y
  have hperp (z : 𝕆) (hz : z ∈ CayleyDickson.imaginary ℝ) (hzn : ⟪nHat, z⟫_ℝ = 0) :
      (γ⁻¹ z).fst.re = 0 ∧ (γ⁻¹ z).fst.imI = 0 :=
    mem_stdPerp_iff_coords.mp (mem_stdPerp_iff.mpr ⟨(map_imaginary γ⁻¹ z).mp hz, by
      rw [real_inner_comm, ← show γ⁻¹ nHat = stdI by rw [← hγ]; exact γ.left_inv stdI,
        map_inner, hzn]⟩)
  obtain ⟨hu0, hu1⟩ := hperp u hu hnu
  obtain ⟨hx0, hx1⟩ := hperp x hx hnx
  obtain ⟨hy0, hy1⟩ := hperp y hy hny
  have hbase : ⟪CayleyDickson.cross u' (CayleyDickson.cross stdI x'), y'⟫_ℝ =
      ⟪CayleyDickson.cross u' x', CayleyDickson.cross stdI y'⟫_ℝ := by
    have hu0' : u'.fst.re = 0 := hu0; have hu1' : u'.fst.imI = 0 := hu1
    have hx0' : x'.fst.re = 0 := hx0; have hx1' : x'.fst.imI = 0 := hx1
    have hy0' : y'.fst.re = 0 := hy0; have hy1' : y'.fst.imI = 0 := hy1
    simp [inner_oct_eq_re_mul_star, octRe_def, CayleyDickson.cross_apply, stdI_def,
      CayleyDickson.inl_def, invOf_eq_inv, hu0', hu1', hx0', hx1', hy0', hy1']
    ring
  calc ⟪CayleyDickson.cross u (CayleyDickson.cross nHat x), y⟫_ℝ
    _ = ⟪γ (CayleyDickson.cross u' (CayleyDickson.cross stdI x')), γ y'⟫_ℝ := by
      dsimp [u', x', y']
      rw [map_cross, map_cross, hγ, γ.apply_symm_apply, γ.apply_symm_apply, γ.apply_symm_apply]
    _ = ⟪CayleyDickson.cross u' (CayleyDickson.cross stdI x'), y'⟫_ℝ := map_inner γ _ _
    _ = ⟪CayleyDickson.cross u' x', CayleyDickson.cross stdI y'⟫_ℝ := hbase
    _ = ⟪γ (CayleyDickson.cross u' x'), γ (CayleyDickson.cross stdI y')⟫_ℝ := (map_inner γ _ _).symm
    _ = ⟪CayleyDickson.cross u x, CayleyDickson.cross nHat y⟫_ℝ := by
      dsimp [u', x', y']
      rw [map_cross, map_cross, hγ, γ.apply_symm_apply, γ.apply_symm_apply, γ.apply_symm_apply]

/-- Right multiplication by $\hat{n}$ on an endomorphism tensor whose range is orthogonal to
$\hat{n}$. -/
theorem octRightMul_tensorOfEnd_of_perp {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (ι : V ≃ₗᵢ[ℝ] Im𝕆) (n : V) (T : Im𝕆 →ₗ[ℝ] Im𝕆)
    (hT : ∀ x : Im𝕆, ⟪(ι n).1, (T x).1⟫_ℝ = 0) :
    octRightMul V (ι n).1 (tensorOfEnd ι T) =
      tensorOfEnd ι ((-crossLeftEnd (ι n)).comp T) := by
  rw [tensorOfEnd_def, tensorOfEnd_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [octRightMul_tmul]; congr 1
  rw [CayleyDickson.mul_eq_cross_of_inner_eq_zero (T (stdImagBasis i)).2 (ι n).2
    (by rw [real_inner_comm]; exact hT (stdImagBasis i)), CayleyDickson.cross_swap]
  simp

private lemma octRightMul_lambda27Embed_perp {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (ι : V ≃ₗᵢ[ℝ] Im𝕆) {n u : V} (hn : ‖n‖ = 1) (hnu : ⟪n, u⟫_ℝ = 0) :
    let Ju : V := ι.symm (crossLeftEnd (ι n) (ι u))
    octRightMul V (ι n).1 (lambda27Embed ι u) =
      (1 : 𝕆) ⊗ₜ[ℝ] Ju - (ι n).1 ⊗ₜ[ℝ] u + (2 : ℝ) • ((ι u).1 ⊗ₜ[ℝ] n) +
        lambda27Embed ι Ju := by
  intro Ju
  by_cases hu0 : u = 0
  · subst hu0; simp [Ju]
  have hnu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hunit (n' u' : V) (hn' : ‖n'‖ = 1) (hu' : ‖u'‖ = 1) (hperp : ⟪n', u'⟫_ℝ = 0) :
      octRightMul V (ι n').1 (lambda27Embed ι u') =
        (1 : 𝕆) ⊗ₜ[ℝ] ι.symm (crossLeftEnd (ι n') (ι u')) - (ι n').1 ⊗ₜ[ℝ] u' +
          (2 : ℝ) • ((ι u').1 ⊗ₜ[ℝ] n') +
          lambda27Embed ι (ι.symm (crossLeftEnd (ι n') (ι u'))) := by
    have hpair2 : IsOrthonormalImagPair (ι n').1 (ι u').1 :=
      (isOrthonormalImagPair_def _ _).mpr ⟨(ι n').2, (ι u').2, by simpa using ι.norm_map n' ▸ hn',
        by simpa using ι.norm_map u' ▸ hu', by simpa using ι.inner_map_map n' u' ▸ hperp⟩
    obtain ⟨γ, hγI, hγJ⟩ :=
      exists_aut_map_orthonormal_pair isCayleyDicksonTriple_std.isOrthonormalImagPair hpair2
    let n₀ : V := ι.symm (stdImagBasis 0)
    let u₀ : V := ι.symm (stdImagBasis 1)
    let k₀ : V := ι.symm (stdImagBasis 2)
    have hI : (ι n₀).1 = stdI := by simp [n₀, stdImagVec_def]
    have hJ : (ι u₀).1 = stdJ := by simp [u₀, stdImagVec_def]
    have hK : (ι k₀).1 = stdK := by simp [k₀, stdImagVec_def]
    have hcrossIJ : crossLeftEnd (ι n₀) (ι u₀) = ι k₀ := Subtype.ext <| by
      rw [crossLeftEnd_apply_coe, hI, hJ, hK]
      ext <;> simp [CayleyDickson.cross_apply, stdI_def, stdJ_def, stdK_def, invOf_eq_inv];
        norm_num
    have hbase : octRightMul V (ι n₀).1 (lambda27Embed ι u₀) =
        (1 : 𝕆) ⊗ₜ[ℝ] k₀ - (ι n₀).1 ⊗ₜ[ℝ] u₀ + (2 : ℝ) • ((ι u₀).1 ⊗ₜ[ℝ] n₀) +
          lambda27Embed ι k₀ := by
      rw [lambda27Embed_apply, lambda27Embed_apply, map_sum]
      have hterm : ∀ i : Fin 7,
          (CayleyDickson.cross (stdImagBasis i).1 stdJ * stdI) =
            (if i = 2 then (1 : 𝕆) else 0) - (if i = 1 then stdI else 0) +
              (if i = 0 then (2 : ℝ) • stdJ else 0) +
              CayleyDickson.cross (stdImagBasis i).1 stdK := fun i ↦ by
        fin_cases i <;> ext <;>
          simp [stdImagVec_def, CayleyDickson.cross_apply, stdI_def, stdJ_def, stdK_def, stdL_def,
            CayleyDickson.inl_def, CayleyDickson.doublingUnit_def, invOf_eq_inv] <;> norm_num
      simp only [octRightMul_tmul, hI, hJ, hK, hterm, TensorProduct.add_tmul,
        TensorProduct.sub_tmul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hs (r : Fin 7) (p : 𝕆) :
          ∑ i : Fin 7, (if i = r then p else 0) ⊗ₜ[ℝ] ι.symm (stdImagBasis i) =
            p ⊗ₜ[ℝ] ι.symm (stdImagBasis r) := by
        rw [Finset.sum_eq_single r (fun i _ hi ↦ by simp [hi])
          (fun h ↦ absurd (Finset.mem_univ r) h)]
        simp
      rw [hs 2 1, hs 1 stdI, hs 0 ((2 : ℝ) • stdJ), TensorProduct.smul_tmul']
    have hgn : g2ActV ι γ n₀ = n' := ι.injective (Subtype.ext (by rw [coe_apply_g2ActV, hI, hγI]))
    have hgu : g2ActV ι γ u₀ = u' := ι.injective (Subtype.ext (by rw [coe_apply_g2ActV, hJ, hγJ]))
    have hgk : g2ActV ι γ k₀ = ι.symm (crossLeftEnd (ι n') (ι u')) := ι.injective <| by
      rw [apply_g2ActV, ← hcrossIJ, imaginaryIsometry_crossLeftEnd,
        show imaginaryIsometry γ (ι n₀) = ι n' by rw [← apply_g2ActV, hgn],
        show imaginaryIsometry γ (ι u₀) = ι u' by rw [← apply_g2ActV, hgu],
        ι.apply_symm_apply]
    have hmap := congrArg (g2Act ι γ) hbase
    simp only [map_add, map_sub, map_smul, g2Act_octRightMul, g2Act_lambda27Embed, g2Act_tmul,
      map_one, hI, hJ, hγI, hγJ, hgn, hgu, hgk] at hmap
    exact hmap
  have h1 := hunit n (‖u‖⁻¹ • u) hn (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos
    (inv_pos.mpr hnu_pos), inv_mul_cancel₀ hnu_pos.ne']) (by rw [inner_smul_right, hnu, mul_zero])
  have h2 := congrArg (‖u‖ • ·) h1
  rw [← map_smul (octRightMul V (ι n).1), ← map_smul (lambda27Embed ι),
    smul_smul, mul_inv_cancel₀ hnu_pos.ne', one_smul] at h2
  have hsc : ‖u‖ • (‖u‖⁻¹ • u) = u := by rw [smul_smul, mul_inv_cancel₀ hnu_pos.ne', one_smul]
  have hJu : ‖u‖ • ι.symm (crossLeftEnd (ι n) (ι (‖u‖⁻¹ • u))) = Ju := by
    rw [← map_smul ι.symm, ← map_smul (crossLeftEnd (ι n)), ← map_smul ι, hsc]
  have h2t : ‖u‖ • ((2 : ℝ) • ((ι (‖u‖⁻¹ • u)).1 ⊗ₜ[ℝ] n)) = (2 : ℝ) • ((ι u).1 ⊗ₜ[ℝ] n) := by
    rw [smul_comm ‖u‖ (2 : ℝ), TensorProduct.smul_tmul', ← SetLike.val_smul, ← map_smul ι, hsc]
  rw [h2, smul_add, smul_add, smul_sub, ← TensorProduct.tmul_smul, ← TensorProduct.tmul_smul,
    hJu, hsc, h2t, ← map_smul (lambda27Embed ι), hJu]

private lemma sum_cross_cross_im {u : 𝕆} (hu : u ∈ CayleyDickson.imaginary ℝ) :
    ∑ i : Fin 7, CayleyDickson.cross (stdImagBasis i).1
      (CayleyDickson.cross (stdImagBasis i).1 u) = (-6 : ℝ) • u := by
  have ht (i : Fin 7) : CayleyDickson.cross (stdImagBasis i).1
      (CayleyDickson.cross (stdImagBasis i).1 u) = ⟪(stdImagBasis i).1, u⟫_ℝ • (stdImagBasis i).1 -
        u := by
    have h := CayleyDickson.cross_cross_eq_smul_sub_smul (stdImagBasis i).2 hu
    rwa [← CayleyDickson.inner_eq_imaginaryForm_of_mem hu,
      ← CayleyDickson.inner_eq_imaginaryForm_of_mem (stdImagBasis i).2,
      real_inner_self_eq_norm_sq, show ‖(stdImagBasis i).1‖ = 1 from stdImagBasis.orthonormal.1 i,
      one_pow, one_smul] at h
  have hr : ∑ i : Fin 7, ⟪(stdImagBasis i).1, u⟫_ℝ • (stdImagBasis i).1 = u := by
    simpa [Submodule.coe_sum] using congrArg Subtype.val (stdImagBasis.sum_repr' ⟨u, hu⟩)
  rw [Finset.sum_congr rfl fun i _ ↦ ht i, Finset.sum_sub_distrib, hr, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ 7 u]; module

end CrossEndHelpers

/-! ### $\mathrm{SU}(3)_n$ components $\mathbf{1}^{\oplus 4}$ and $\mathbf{6}^{\oplus 4}$ -/

section SU3Branching

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Orthogonal complement $n^\perp \subset V$ of $n \in V$. -/
noncomputable def su3PerpV (n : V) : Submodule ℝ V := (Submodule.span ℝ {n})ᗮ

/-- Defining formula for `su3PerpV`. -/
theorem su3PerpV_def (n : V) : su3PerpV n = (Submodule.span ℝ {n})ᗮ := (rfl)

/-- Membership in `su3PerpV n` is equivalent to $\langle n, u \rangle = 0$. -/
@[simp, grind =] theorem mem_su3PerpV_iff {n u : V} : u ∈ su3PerpV n ↔ ⟪n, u⟫_ℝ = 0 := by
  rw [su3PerpV_def, Submodule.mem_orthogonal_singleton_iff_inner_right]

variable (ι : V ≃ₗᵢ[ℝ] Im𝕆)

/-- Complex structure $J_n : V \to V$ extended by $J_n(n) = 0$. -/
noncomputable def su3ComplexJ (n : V) : V →ₗ[ℝ] V :=
  ι.symm.toLinearMap ∘ₗ crossLeftEnd (ι n) ∘ₗ ι.toLinearMap

/-- Defining formula for `su3ComplexJ`. -/
theorem su3ComplexJ_def (n : V) :
    su3ComplexJ ι n = ι.symm.toLinearMap ∘ₗ crossLeftEnd (ι n) ∘ₗ ι.toLinearMap := (rfl)

/-- Coercion value of `su3ComplexJ` under $\iota$. -/
@[simp, grind =] theorem apply_su3ComplexJ (n u : V) :
    ι (su3ComplexJ ι n u) = crossLeftEnd (ι n) (ι u) := by
  simp [su3ComplexJ_def]

/-- `su3ComplexJ ι n` maps `V` into `su3PerpV n`. -/
theorem su3ComplexJ_mem_su3PerpV (n u : V) :
    su3ComplexJ ι n u ∈ su3PerpV n := by
  rw [mem_su3PerpV_iff, ← ι.inner_map_map, apply_su3ComplexJ]
  have h := crossLeftEnd_inner_skew (ι n) (ι u) (ι n)
  rw [crossLeftEnd_self, inner_zero_right, neg_zero] at h
  rw [real_inner_comm]; exact h

/-- On $n^\perp$, $J_n^2 = -I$ for unit $n \in V$. -/
theorem su3ComplexJ_comp_self_perp {n : V} (hn : ‖n‖ = 1) {u : V} (hu : u ∈ su3PerpV n) :
    su3ComplexJ ι n (su3ComplexJ ι n u) = -u := by
  apply ι.injective; rw [apply_su3ComplexJ, apply_su3ComplexJ, map_neg,
    crossLeftEnd_comp_self (by simpa using ι.norm_map n ▸ hn)]
  have h0 : ⟪ι n, ι u⟫_ℝ = 0 := by rw [ι.inner_map_map]; exact mem_su3PerpV_iff.mp hu
  rw [h0, zero_smul, zero_sub]

/-- $G_2$-covariance of `su3ComplexJ`. -/
theorem g2ActV_su3ComplexJ (γ : RingAut 𝕆) (n u : V) :
    g2ActV ι γ (su3ComplexJ ι n u) = su3ComplexJ ι (g2ActV ι γ n) (g2ActV ι γ u) := by
  apply ι.injective
  simp only [apply_g2ActV, apply_su3ComplexJ, imaginaryIsometry_crossLeftEnd]

/-- Dimension of `su3PerpV n` is $6$ for unit $n \in V$. -/
theorem finrank_su3PerpV (ι : V ≃ₗᵢ[ℝ] Im𝕆) {n : V} (hn : ‖n‖ = 1) :
    Module.finrank ℝ (su3PerpV n) = 6 := by
  have := finiteDimensional_of_iso ι
  have h := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({n} : Set V))
  rw [finrank_span_singleton (fun h0 ↦ by rw [h0, norm_zero] at hn; norm_num at hn),
    finrank_eq_seven ι] at h
  rw [su3PerpV_def]; omega

/-! #### The $\mathbf{1}^{\oplus 4}$ isotypic component -/

/-- First canonical $\mathrm{SU}(3)_n$-invariant vector $v_1 = 1 \otimes n \in 1 \otimes V$. -/
noncomputable def su3Vec1A (n : V) : 𝕆 ⊗[ℝ] V := (1 : 𝕆) ⊗ₜ[ℝ] n
/-- Second canonical $\mathrm{SU}(3)_n$-invariant vector $v_2 = \hat{n} \otimes n$. -/
noncomputable def su3Vec1B (n : V) : 𝕆 ⊗[ℝ] V := (ι n).1 ⊗ₜ[ℝ] n
/-- Third canonical $\mathrm{SU}(3)_n$-invariant vector $v_3 = \Omega - \hat{n} \otimes n$. -/
noncomputable def su3Vec1C (n : V) : 𝕆 ⊗[ℝ] V := g2TraceVec ι - (ι n).1 ⊗ₜ[ℝ] n
/-- Fourth canonical $\mathrm{SU}(3)_n$-invariant vector $v_4 = \Lambda^2_7(n)$. -/
noncomputable def su3Vec1D (n : V) : 𝕆 ⊗[ℝ] V := lambda27Embed ι n

/-- Defining formula for `su3Vec1A`. -/
theorem su3Vec1A_def (n : V) : su3Vec1A n = (1 : 𝕆) ⊗ₜ[ℝ] n := (rfl)
/-- Defining formula for `su3Vec1B`. -/
theorem su3Vec1B_def (n : V) : su3Vec1B ι n = (ι n).1 ⊗ₜ[ℝ] n := (rfl)
/-- Defining formula for `su3Vec1C`. -/
theorem su3Vec1C_def (n : V) : su3Vec1C ι n = g2TraceVec ι - (ι n).1 ⊗ₜ[ℝ] n := (rfl)
/-- Defining formula for `su3Vec1D`. -/
theorem su3Vec1D_def (n : V) : su3Vec1D ι n = lambda27Embed ι n := (rfl)

/-- Defining tuple $(v_1, v_2, v_3, v_4)$ of the $\mathbf{1}^{\oplus 4}$ component. -/
noncomputable def su3Vec1 (n : V) : Fin 4 → 𝕆 ⊗[ℝ] V :=
  ![su3Vec1A n, su3Vec1B ι n, su3Vec1C ι n, su3Vec1D ι n]

/-- Defining formula for `su3Vec1`. -/
theorem su3Vec1_def (n : V) :
    su3Vec1 ι n = ![su3Vec1A n, su3Vec1B ι n, su3Vec1C ι n, su3Vec1D ι n] := (rfl)

@[simp, grind =] theorem su3Vec1_zero (n : V) : su3Vec1 ι n 0 = su3Vec1A n := (rfl)
@[simp, grind =] theorem su3Vec1_one (n : V) : su3Vec1 ι n 1 = su3Vec1B ι n := (rfl)
@[simp, grind =] theorem su3Vec1_two (n : V) : su3Vec1 ι n 2 = su3Vec1C ι n := (rfl)
@[simp, grind =] theorem su3Vec1_three (n : V) : su3Vec1 ι n 3 = su3Vec1D ι n := (rfl)

/-- The $4$-dimensional $\mathrm{SU}(3)_n$-trivial isotypic component
$\mathbf{1}^{\oplus 4} \subset W$. -/
noncomputable def su3Comp1 (n : V) : Submodule ℝ (𝕆 ⊗[ℝ] V) :=
  Submodule.span ℝ (Set.range (su3Vec1 ι n))

/-- Defining formula for `su3Comp1`. -/
theorem su3Comp1_def (n : V) : su3Comp1 ι n = Submodule.span ℝ (Set.range (su3Vec1 ι n)) := (rfl)

/-- $G_2$-covariance of the four spanning vectors `su3Vec1`. -/
theorem g2Act_su3Vec1 (γ : RingAut 𝕆) (n : V) (k : Fin 4) :
    g2Act ι γ (su3Vec1 ι n k) = su3Vec1 ι (g2ActV ι γ n) k := by
  fin_cases k
  · simp [su3Vec1, su3Vec1A, map_one]
  · simp [su3Vec1, su3Vec1B]
  · simp [su3Vec1, su3Vec1C, g2Act_g2TraceVec]
  · simp [su3Vec1, su3Vec1D, g2Act_lambda27Embed]

/-- Every element of `su3Comp1 ι n` is fixed pointwise by $\mathrm{SU}(3)_n$. -/
theorem stabUnit_fix_su3Comp1 {n : V} {γ : RingAut 𝕆} (hγ : γ ∈ stabUnit (ι n).1)
    {w : 𝕆 ⊗[ℝ] V} (hw : w ∈ su3Comp1 ι n) : g2Act ι γ w = w := by
  have hgn : g2ActV ι γ n = n := ι.injective (Subtype.ext <| by
    rw [coe_apply_g2ActV, mem_stabUnit_iff.mp hγ])
  refine Submodule.span_induction (p := fun z _ ↦ g2Act ι γ z = z) ?_ (map_zero _)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂]) (fun r _ _ h ↦ by rw [map_smul, h]) hw
  rintro _ ⟨k, rfl⟩; rw [g2Act_su3Vec1, hgn]

/-- $\mathrm{SU}(3)_n$-invariance of `su3Comp1`. -/
theorem stabUnit_mem_su3Comp1 {n : V} {γ : RingAut 𝕆} (hγ : γ ∈ stabUnit (ι n).1)
    {w : 𝕆 ⊗[ℝ] V} (hw : w ∈ su3Comp1 ι n) : g2Act ι γ w ∈ su3Comp1 ι n := by
  rwa [stabUnit_fix_su3Comp1 ι hγ hw]

private lemma inner_su3Vec1 {n : V} (hn : ‖n‖ = 1) (i j : Fin 4) :
    ⟪su3Vec1 ι n i, su3Vec1 ι n j⟫_ℝ =
      if i = j then (![1, 1, 6, 6] : Fin 4 → ℝ) i else 0 := by
  have := finiteDimensional_of_iso ι
  have hnorm : ‖(ι n).1‖ = 1 := by simpa using ι.norm_map n ▸ hn
  have hn1 : ⟪n, n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hnh : ⟪(ι n).1, (ι n).1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
  have hn1' : ⟪(ι n).1, (1 : 𝕆)⟫_ℝ = 0 := mem_imaginary_iff_inner_one.mp (ι n).2
  have h1n : ⟪(1 : 𝕆), (ι n).1⟫_ℝ = 0 := by rw [real_inner_comm]; exact hn1'
  have h1O : ⟪(1 : 𝕆) ⊗ₜ[ℝ] n, g2TraceVec ι⟫_ℝ = 0 := by
    rw [real_inner_comm, g2TraceVec_def, inner_tensorOfEnd_tmul]; simp
  have hO1 : ⟪g2TraceVec ι, (1 : 𝕆) ⊗ₜ[ℝ] n⟫_ℝ = 0 := by rw [real_inner_comm]; exact h1O
  have h2O : ⟪(ι n).1 ⊗ₜ[ℝ] n, g2TraceVec ι⟫_ℝ = 1 := by
    rw [real_inner_comm, g2TraceVec_def, inner_tensorOfEnd_tmul]; simpa using hnh
  have hO2 : ⟪g2TraceVec ι, (ι n).1 ⊗ₜ[ℝ] n⟫_ℝ = 1 := by rw [real_inner_comm]; exact h2O
  have h1D : ⟪(1 : 𝕆) ⊗ₜ[ℝ] n, lambda27Embed ι n⟫_ℝ = 0 := by
    rw [real_inner_comm, lambda27Embed_eq_tensorOfEnd, inner_tensorOfEnd_tmul]
    simp [CayleyDickson.cross_self]
  have hD1 : ⟪lambda27Embed ι n, (1 : 𝕆) ⊗ₜ[ℝ] n⟫_ℝ = 0 := by rw [real_inner_comm]; exact h1D
  have h2D : ⟪(ι n).1 ⊗ₜ[ℝ] n, lambda27Embed ι n⟫_ℝ = 0 := by
    rw [real_inner_comm, lambda27Embed_eq_tensorOfEnd, inner_tensorOfEnd_tmul]
    simp [CayleyDickson.cross_self]
  have hD2 : ⟪lambda27Embed ι n, (ι n).1 ⊗ₜ[ℝ] n⟫_ℝ = 0 := by rw [real_inner_comm]; exact h2D
  have hOD : ⟪g2TraceVec ι, lambda27Embed ι n⟫_ℝ = 0 := by
    rw [g2TraceVec_def, lambda27Embed_eq_tensorOfEnd, inner_tensorOfEnd_tensorOfEnd]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk := crossRightEnd_inner_skew (ι n) (stdImagBasis k) (stdImagBasis k)
    rw [LinearMap.id_apply]; linarith [real_inner_comm (stdImagBasis k)
      (crossRightEnd (ι n) (stdImagBasis k))]
  have hDO : ⟪lambda27Embed ι n, g2TraceVec ι⟫_ℝ = 0 := by rw [real_inner_comm]; exact hOD
  have hCC : ‖g2TraceVec ι - (ι n).1 ⊗ₜ[ℝ] n‖ ^ 2 = 6 := by
    rw [norm_sub_sq_real, norm_sq_g2TraceVec, TensorProduct.norm_tmul, hnorm, hn, mul_one,
      one_pow, hO2]
    norm_num
  fin_cases i <;> fin_cases j <;>
    simp [su3Vec1, su3Vec1A, su3Vec1B, su3Vec1C, su3Vec1D, inner_sub_left, inner_sub_right,
      TensorProduct.inner_tmul, TensorProduct.norm_tmul, norm_sq_lambda27Embed, hCC, hn, hnorm,
      h1n, hn1', h1O, hO1, h2O, hO2, h1D, hD1, h2D, hD2, hOD, hDO]

/-- Linear independence of the four canonical $\mathrm{SU}(3)_n$-invariant vectors. -/
theorem linearIndependent_su3Vec1 {n : V} (hn : ‖n‖ = 1) :
    LinearIndependent ℝ (su3Vec1 ι n) := by
  have := finiteDimensional_of_iso ι
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hi := congrArg (fun w ↦ ⟪w, su3Vec1 ι n i⟫_ℝ) hc
  rw [sum_inner, inner_zero_left] at hi
  simp_rw [real_inner_smul_left, inner_su3Vec1 ι hn] at hi
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ i) h)]
    at hi
  simp only [↓reduceIte, mul_eq_zero] at hi
  exact hi.resolve_right (by fin_cases i <;> norm_num)

/-- Dimension of `su3Comp1 ι n` is $4$ for unit $n \in V$. -/
theorem finrank_su3Comp1 {n : V} (hn : ‖n‖ = 1) : Module.finrank ℝ (su3Comp1 ι n) = 4 := by
  rw [su3Comp1_def, finrank_span_eq_card (linearIndependent_su3Vec1 ι hn), Fintype.card_fin]

/-- Traceless symmetric rank-$1$ endomorphism $x \mapsto 7 \langle u, x \rangle u - x$ on
$\mathrm{Im}\,\mathbb{O}$. -/
noncomputable def symRank1End (u : Im𝕆) : Im𝕆 →ₗ[ℝ] Im𝕆 where
  toFun x := (7 * ⟪u, x⟫_ℝ) • u - x
  map_add' x y := by rw [inner_add_right, mul_add, add_smul]; abel
  map_smul' r x := by
    rw [real_inner_smul_right, RingHom.id_apply, smul_sub, smul_smul, ← mul_assoc,
      mul_comm 7 r, mul_assoc]

/-- Pointwise evaluation of `symRank1End`. -/
@[simp, grind =] theorem symRank1End_apply (u x : Im𝕆) :
    symRank1End u x = (7 * ⟪u, x⟫_ℝ) • u - x := (rfl)

/-- Tensor realization of `symRank1End (ι n)` in terms of `su3Vec1B` and `su3Vec1C`. -/
theorem tensorOfEnd_symRank1End (n : V) :
    tensorOfEnd ι (symRank1End (ι n)) = (6 : ℝ) • su3Vec1B ι n - su3Vec1C ι n := by
  have h1 : tensorOfEnd ι (symRank1End (ι n)) = (7 : ℝ) • ((ι n).1 ⊗ₜ[ℝ] n) - g2TraceVec ι := by
    rw [tensorOfEnd_def, g2TraceVec_def, tensorOfEnd_def]
    simp only [symRank1End_apply, Submodule.coe_sub, SetLike.val_smul,
      TensorProduct.sub_tmul, Finset.sum_sub_distrib, LinearMap.id_apply]
    congr 1
    have ht (i : Fin 7) : ((7 * ⟪ι n, stdImagBasis i⟫_ℝ) • (ι n).1) ⊗ₜ[ℝ]
        ι.symm (stdImagBasis i) = (7 : ℝ) • ((ι n).1 ⊗ₜ[ℝ]
          (⟪stdImagBasis i, ι n⟫_ℝ • ι.symm (stdImagBasis i))) := by
      rw [real_inner_comm (ι n), TensorProduct.smul_tmul', TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', smul_smul, mul_comm 7]
    simp_rw [ht, ← Finset.smul_sum, ← TensorProduct.tmul_sum, ← map_smul, ← map_sum,
      stdImagBasis.sum_repr' (ι n), ι.symm_apply_apply]
  rw [h1, su3Vec1B, su3Vec1C]; module

/-- For unit $n \in V$, `tensorOfEnd ι (symRank1End (ι n))` lies in `g2Comp27 ι`. -/
theorem symRank1End_mem_g2Comp27 {n : V} (hn : ‖n‖ = 1) :
    tensorOfEnd ι (symRank1End (ι n)) ∈ g2Comp27 ι := by
  refine tensorOfEnd_mem_g2Comp27 ι (fun x y ↦ ?_) ?_
  · simp only [symRank1End_apply, inner_sub_left, inner_sub_right]
    rw [real_inner_smul_left (ι n) y, real_inner_smul_right x (ι n), real_inner_comm (ι n) x]; ring
  · rw [LinearMap.trace_eq_matrix_trace ℝ stdImagBasis.toBasis]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, symRank1End_apply,
      inner_sub_right, Finset.sum_sub_distrib]
    have hsum : ∑ x : Fin 7, ⟪stdImagBasis x, (7 * ⟪ι n, stdImagBasis x⟫_ℝ) • ι n⟫_ℝ = 7 := by
      have ht (x : Fin 7) : ⟪stdImagBasis x, (7 * ⟪ι n, stdImagBasis x⟫_ℝ) • ι n⟫_ℝ =
          7 * (⟪ι n, stdImagBasis x⟫_ℝ * ⟪stdImagBasis x, ι n⟫_ℝ) := by
        rw [real_inner_smul_right (stdImagBasis x) (ι n)]; ring
      rw [Finset.sum_congr rfl fun x _ ↦ ht x, ← Finset.mul_sum,
        stdImagBasis.sum_inner_mul_inner, real_inner_self_eq_norm_sq,
        show ‖ι n‖ = 1 from by simpa using ι.norm_map n ▸ hn, one_pow, mul_one]
    have h7 : ∑ x : Fin 7, ⟪stdImagBasis x, stdImagBasis x⟫_ℝ = 7 := by
      simp [stdImagBasis.orthonormal.1]
    rw [hsum, h7, sub_self]

/-- Action of $h$ on the four basis vectors `su3Vec1`. -/
theorem structureOp_su3Vec1 {n : V} (hn : ‖n‖ = 1) :
    structureOp ι (su3Vec1A n) = -su3Vec1A n + su3Vec1D ι n ∧
    structureOp ι (su3Vec1B ι n) = -su3Vec1B ι n - su3Vec1C ι n ∧
    structureOp ι (su3Vec1C ι n) = (-6 : ℝ) • su3Vec1B ι n - (6 : ℝ) • su3Vec1C ι n ∧
    structureOp ι (su3Vec1D ι n) = (6 : ℝ) • su3Vec1A n + (2 : ℝ) • su3Vec1D ι n := by
  have hA : structureOp ι (su3Vec1A n) = -su3Vec1A n + su3Vec1D ι n := structureOp_one_tmul ι n
  have hD : structureOp ι (su3Vec1D ι n) = (6 : ℝ) • su3Vec1A n + (2 : ℝ) • su3Vec1D ι n :=
    structureOp_lambda27Embed ι n
  have htr : structureOp ι (su3Vec1B ι n + su3Vec1C ι n) =
      (-7 : ℝ) • (su3Vec1B ι n + su3Vec1C ι n) := by
    rw [show su3Vec1B ι n + su3Vec1C ι n = g2TraceVec ι by simp [su3Vec1B, su3Vec1C]]
    exact structureOp_g2TraceVec ι
  have h27 : structureOp ι ((6 : ℝ) • su3Vec1B ι n - su3Vec1C ι n) = 0 := by
    rw [← tensorOfEnd_symRank1End ι n]
    exact structureOp_on_g2Comp27 ι (symRank1End_mem_g2Comp27 ι hn)
  rw [map_add] at htr; rw [map_sub, map_smul] at h27
  have hB : structureOp ι (su3Vec1B ι n) = -su3Vec1B ι n - su3Vec1C ι n := by
    linear_combination (norm := module) (1 / 7 : ℝ) • (htr + h27)
  have hC : structureOp ι (su3Vec1C ι n) = (-6 : ℝ) • su3Vec1B ι n - (6 : ℝ) • su3Vec1C ι n := by
    linear_combination (norm := module) htr - hB
  exact ⟨hA, hB, hC, hD⟩

/-- Action of $R_{\hat{n}}$ on the four basis vectors `su3Vec1`. -/
theorem octRightMul_su3Vec1 {n : V} (hn : ‖n‖ = 1) :
    octRightMul V (ι n).1 (su3Vec1A n) = su3Vec1B ι n ∧
    octRightMul V (ι n).1 (su3Vec1B ι n) = -su3Vec1A n ∧
    octRightMul V (ι n).1 (su3Vec1C ι n) = su3Vec1D ι n ∧
    octRightMul V (ι n).1 (su3Vec1D ι n) = -su3Vec1C ι n := by
  have hnorm : ‖(ι n).1‖ = 1 := by simpa using ι.norm_map n ▸ hn
  have hA : octRightMul V (ι n).1 (su3Vec1A n) = su3Vec1B ι n := by
    simp [su3Vec1A, su3Vec1B]
  have hB : octRightMul V (ι n).1 (su3Vec1B ι n) = -su3Vec1A n := by
    simp [su3Vec1B, su3Vec1A, mul_self_eq_neg_one (ι n).2 hnorm, TensorProduct.neg_tmul]
  have hC : octRightMul V (ι n).1 (su3Vec1C ι n) = su3Vec1D ι n := by
    have htr : octRightMul V (ι n).1 (g2TraceVec ι) =
        -((1 : 𝕆) ⊗ₜ[ℝ] n) + lambda27Embed ι n := by
      rw [g2TraceVec_def, tensorOfEnd_def, lambda27Embed_apply, map_sum]
      have ht (i : Fin 7) : ((stdImagBasis i).1 * (ι n).1) ⊗ₜ[ℝ] ι.symm (stdImagBasis i) =
          -((⟪stdImagBasis i, ι n⟫_ℝ • (1 : 𝕆)) ⊗ₜ[ℝ] ι.symm (stdImagBasis i)) +
            CayleyDickson.cross (stdImagBasis i).1 (ι n).1 ⊗ₜ[ℝ] ι.symm (stdImagBasis i) := by
        rw [mul_eq_neg_inner_smul_one_add_cross (stdImagBasis i).2 (ι n).2,
          TensorProduct.add_tmul, neg_smul, TensorProduct.neg_tmul]; rfl
      simp only [LinearMap.id_apply, octRightMul_tmul, ht, Finset.sum_add_distrib,
        Finset.sum_neg_distrib]
      congr 1; congr 1
      simp_rw [TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, ← map_smul, ← map_sum]
      congr 1; exact (congrArg ι.symm (stdImagBasis.sum_repr' (ι n))).trans (ι.symm_apply_apply n)
    rw [su3Vec1C, map_sub, htr]
    change -su3Vec1A n + su3Vec1D ι n - octRightMul V (ι n).1 (su3Vec1B ι n) = _
    rw [hB]; abel
  have hD : octRightMul V (ι n).1 (su3Vec1D ι n) = -su3Vec1C ι n := by
    have hsq := LinearMap.congr_fun (octRightMul_comp_self_unit (V := V) (ι n).2 hnorm)
      (su3Vec1C ι n)
    rw [LinearMap.comp_apply, hC] at hsq
    exact hsq
  exact ⟨hA, hB, hC, hD⟩

/-- `su3Comp1 ι n` is invariant under `slicePencil ι n Q`. -/
theorem slicePencil_mem_su3Comp1 {n : V} (hn : ‖n‖ = 1) (Q : ℝ) {w : 𝕆 ⊗[ℝ] V}
    (hw : w ∈ su3Comp1 ι n) : slicePencil ι n Q w ∈ su3Comp1 ι n := by
  have hm (k : Fin 4) : su3Vec1 ι n k ∈ su3Comp1 ι n := Submodule.subset_span ⟨k, rfl⟩
  have hA : su3Vec1A n ∈ su3Comp1 ι n := hm 0
  have hB : su3Vec1B ι n ∈ su3Comp1 ι n := hm 1
  have hC : su3Vec1C ι n ∈ su3Comp1 ι n := hm 2
  have hD : su3Vec1D ι n ∈ su3Comp1 ι n := hm 3
  obtain ⟨h1, h2, h3, h4⟩ := structureOp_su3Vec1 ι hn
  obtain ⟨r1, r2, r3, r4⟩ := octRightMul_su3Vec1 ι hn
  refine Submodule.span_induction (p := fun z _ ↦ slicePencil ι n Q z ∈ su3Comp1 ι n) ?_
    (by simp) (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ ha) hw
  rintro _ ⟨k, rfl⟩; rw [slicePencil_apply]
  fin_cases k
  · change structureOp ι (su3Vec1A n) - Q • octRightMul V (ι n).1 (su3Vec1A n) ∈ su3Comp1 ι n
    rw [h1, r1]; exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.neg_mem _ hA) hD)
      (Submodule.smul_mem _ _ hB)
  · change structureOp ι (su3Vec1B ι n) - Q • octRightMul V (ι n).1 (su3Vec1B ι n) ∈ su3Comp1 ι n
    rw [h2, r2]; exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.neg_mem _ hB) hC)
      (Submodule.smul_mem _ _ (Submodule.neg_mem _ hA))
  · change structureOp ι (su3Vec1C ι n) - Q • octRightMul V (ι n).1 (su3Vec1C ι n) ∈ su3Comp1 ι n
    rw [h3, r3]; exact Submodule.sub_mem _
      (Submodule.sub_mem _ (Submodule.smul_mem _ _ hB) (Submodule.smul_mem _ _ hC))
      (Submodule.smul_mem _ _ hD)
  · change structureOp ι (su3Vec1D ι n) - Q • octRightMul V (ι n).1 (su3Vec1D ι n) ∈ su3Comp1 ι n
    rw [h4, r4]; exact Submodule.sub_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ hA) (Submodule.smul_mem _ _ hD))
      (Submodule.smul_mem _ _ (Submodule.neg_mem _ hC))

/-! #### The $\mathbf{6}^{\oplus 4}$ isotypic component -/

/-- Embedding $f_1(u) = 1 \otimes u$ of $V$ into $W$. -/
noncomputable def su3Embed6A : V →ₗ[ℝ] (𝕆 ⊗[ℝ] V) := TensorProduct.mk ℝ 𝕆 V (1 : 𝕆)
/-- Embedding $f_2(u) = \hat{n} \otimes u$ of $V$ into $W$. -/
noncomputable def su3Embed6B (n : V) : V →ₗ[ℝ] (𝕆 ⊗[ℝ] V) := TensorProduct.mk ℝ 𝕆 V (ι n).1
/-- Embedding $f_3(u) = \hat{u} \otimes n$ of $V$ into $W$. -/
noncomputable def su3Embed6C (n : V) : V →ₗ[ℝ] (𝕆 ⊗[ℝ] V) :=
  ((TensorProduct.mk ℝ 𝕆 V).flip n).comp
    ((CayleyDickson.imaginary ℝ).subtype.comp ι.toLinearMap)
/-- Embedding $f_4(u) = \Lambda^2_7(u)$ of $V$ into $W$. -/
noncomputable def su3Embed6D : V →ₗ[ℝ] (𝕆 ⊗[ℝ] V) := lambda27Embed ι
/-- Symmetric $S^2_0 V$-aligned embedding $u \mapsto \hat{n} \otimes u + \hat{u} \otimes n$. -/
noncomputable def su3Embed6Sym (n : V) : V →ₗ[ℝ] (𝕆 ⊗[ℝ] V) := su3Embed6B ι n + su3Embed6C ι n
/-- Derivation $\Lambda^2_{14} V$-aligned embedding
$u \mapsto \Lambda^2_7(J_n u) - 3(\hat{n} \otimes u - \hat{u} \otimes n)$. -/
noncomputable def su3Embed6Der (n : V) : V →ₗ[ℝ] (𝕆 ⊗[ℝ] V) :=
  (lambda27Embed ι).comp (su3ComplexJ ι n) - (3 : ℝ) • (su3Embed6B ι n - su3Embed6C ι n)

@[simp, grind =] theorem su3Embed6A_apply (u : V) : su3Embed6A u = (1 : 𝕆) ⊗ₜ[ℝ] u := (rfl)
@[simp, grind =] theorem su3Embed6B_apply (n u : V) : su3Embed6B ι n u = (ι n).1 ⊗ₜ[ℝ] u := (rfl)
@[simp, grind =] theorem su3Embed6C_apply (n u : V) : su3Embed6C ι n u = (ι u).1 ⊗ₜ[ℝ] n := (rfl)
@[simp, grind =] theorem su3Embed6D_apply (u : V) : su3Embed6D ι u = lambda27Embed ι u := (rfl)
@[simp, grind =] theorem su3Embed6Sym_apply (n u : V) :
    su3Embed6Sym ι n u = (ι n).1 ⊗ₜ[ℝ] u + (ι u).1 ⊗ₜ[ℝ] n := (rfl)
@[simp, grind =] theorem su3Embed6Der_apply (n u : V) :
    su3Embed6Der ι n u =
      lambda27Embed ι (su3ComplexJ ι n u) - (3 : ℝ) • ((ι n).1 ⊗ₜ[ℝ] u - (ι u).1 ⊗ₜ[ℝ] n) := (rfl)

/-- Symmetric rank-$2$ endomorphism $x \mapsto \langle b, x \rangle a + \langle a, x \rangle b$ on
$\mathrm{Im}\,\mathbb{O}$. -/
noncomputable def symPairEnd (a b : Im𝕆) : Im𝕆 →ₗ[ℝ] Im𝕆 where
  toFun x := ⟪b, x⟫_ℝ • a + ⟪a, x⟫_ℝ • b
  map_add' x y := by simp only [inner_add_right, add_smul]; abel
  map_smul' r x := by simp only [real_inner_smul_right, RingHom.id_apply, smul_add, smul_smul]

/-- Pointwise evaluation of `symPairEnd`. -/
@[simp, grind =] theorem symPairEnd_apply (a b x : Im𝕆) :
    symPairEnd a b x = ⟪b, x⟫_ℝ • a + ⟪a, x⟫_ℝ • b := (rfl)

/-- Skew-adjoint derivation-aligned endomorphism
$x \mapsto x \times (a \times b) - 3(\langle b, x \rangle a - \langle a, x \rangle b)$ on
$\mathrm{Im}\,\mathbb{O}$. -/
noncomputable def skewPairEnd (a b : Im𝕆) : Im𝕆 →ₗ[ℝ] Im𝕆 where
  toFun x := crossRightEnd (crossLeftEnd a b) x - (3 : ℝ) • (⟪b, x⟫_ℝ • a - ⟪a, x⟫_ℝ • b)
  map_add' x y := by simp only [map_add, inner_add_right, add_smul, smul_sub, smul_add]; abel
  map_smul' r x := by
    simp only [map_smul, real_inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]; module

/-- Pointwise evaluation of `skewPairEnd`. -/
@[simp, grind =] theorem skewPairEnd_apply (a b x : Im𝕆) :
    skewPairEnd a b x =
      crossRightEnd (crossLeftEnd a b) x - (3 : ℝ) • (⟪b, x⟫_ℝ • a - ⟪a, x⟫_ℝ • b) := (rfl)

private lemma sum_inner_tmul_stdImag (a b : V) :
    ∑ i : Fin 7, (⟪ι b, stdImagBasis i⟫_ℝ • (ι a).1) ⊗ₜ[ℝ] ι.symm (stdImagBasis i) =
      (ι a).1 ⊗ₜ[ℝ] b := by
  have ht (i : Fin 7) : (⟪ι b, stdImagBasis i⟫_ℝ • (ι a).1) ⊗ₜ[ℝ] ι.symm (stdImagBasis i) =
      (ι a).1 ⊗ₜ[ℝ] (⟪stdImagBasis i, ι b⟫_ℝ • ι.symm (stdImagBasis i)) := by
    rw [real_inner_comm (ι b), TensorProduct.smul_tmul]
  rw [Finset.sum_congr rfl fun i _ ↦ ht i, ← TensorProduct.tmul_sum]
  congr 1; simp_rw [← map_smul, ← map_sum, stdImagBasis.sum_repr' (ι b), ι.symm_apply_apply]

/-- Tensor realization of `symPairEnd (ι n) (ι u)` as `su3Embed6Sym ι n u`. -/
theorem tensorOfEnd_symPairEnd (n u : V) :
    tensorOfEnd ι (symPairEnd (ι n) (ι u)) = su3Embed6Sym ι n u := by
  rw [tensorOfEnd_def]
  simp only [symPairEnd_apply, Submodule.coe_add, SetLike.val_smul,
    TensorProduct.add_tmul, Finset.sum_add_distrib, sum_inner_tmul_stdImag, su3Embed6Sym_apply]

/-- Tensor realization of `skewPairEnd (ι n) (ι u)` as `su3Embed6Der ι n u`. -/
theorem tensorOfEnd_skewPairEnd (n u : V) :
    tensorOfEnd ι (skewPairEnd (ι n) (ι u)) = su3Embed6Der ι n u := by
  rw [tensorOfEnd_def]
  have ht (i : Fin 7) : ((skewPairEnd (ι n) (ι u) (stdImagBasis i) : 𝕆)) ⊗ₜ[ℝ]
      ι.symm (stdImagBasis i) =
      CayleyDickson.cross (stdImagBasis i).1 (crossLeftEnd (ι n) (ι u)).1 ⊗ₜ[ℝ]
        ι.symm (stdImagBasis i) -
      (3 : ℝ) • ((⟪ι u, stdImagBasis i⟫_ℝ • (ι n).1) ⊗ₜ[ℝ] ι.symm (stdImagBasis i) -
        (⟪ι n, stdImagBasis i⟫_ℝ • (ι u).1) ⊗ₜ[ℝ] ι.symm (stdImagBasis i)) := by
    simp only [skewPairEnd_apply, Submodule.coe_sub, SetLike.val_smul,
      crossRightEnd_apply_coe, TensorProduct.sub_tmul]
    rw [← TensorProduct.smul_tmul', TensorProduct.sub_tmul]
  rw [Finset.sum_congr rfl fun i _ ↦ ht i, Finset.sum_sub_distrib, ← Finset.smul_sum,
    Finset.sum_sub_distrib, sum_inner_tmul_stdImag, sum_inner_tmul_stdImag,
    su3Embed6Der_apply, lambda27Embed_apply, apply_su3ComplexJ]

/-- For $u \in n^\perp$, `su3Embed6Sym ι n u` lies in `g2Comp27 ι`. -/
theorem su3Embed6Sym_mem_g2Comp27 {n u : V} (hu : u ∈ su3PerpV n) :
    su3Embed6Sym ι n u ∈ g2Comp27 ι := by
  rw [← tensorOfEnd_symPairEnd]
  refine tensorOfEnd_mem_g2Comp27 ι (fun x y ↦ ?_) ?_
  · simp only [symPairEnd_apply, inner_add_left, inner_add_right]
    rw [real_inner_smul_left (ι n) y, real_inner_smul_left (ι u) y,
      real_inner_smul_right x (ι n), real_inner_smul_right x (ι u),
      real_inner_comm (ι n) x, real_inner_comm (ι u) x]; ring
  · rw [LinearMap.trace_eq_matrix_trace ℝ stdImagBasis.toBasis]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, symPairEnd_apply,
      inner_add_right, Finset.sum_add_distrib]
    have h1 (a b : Im𝕆) :
        ∑ x : Fin 7, ⟪stdImagBasis x, ⟪b, stdImagBasis x⟫_ℝ • a⟫_ℝ = ⟪b, a⟫_ℝ := by
      have ht (x : Fin 7) : ⟪stdImagBasis x, ⟪b, stdImagBasis x⟫_ℝ • a⟫_ℝ =
          ⟪b, stdImagBasis x⟫_ℝ * ⟪stdImagBasis x, a⟫_ℝ := by
        rw [real_inner_smul_right (stdImagBasis x) a]
      rw [Finset.sum_congr rfl fun x _ ↦ ht x, stdImagBasis.sum_inner_mul_inner]
    have h0 : ⟪ι u, ι n⟫_ℝ = 0 := by
      rw [real_inner_comm, ι.inner_map_map]; exact mem_su3PerpV_iff.mp hu
    rw [h1, h1, h0, zero_add, real_inner_comm, h0]

/-- `su3Embed6Der ι n u` lies in `g2Comp14 ι`. -/
theorem su3Embed6Der_mem_g2Comp14 (n u : V) : su3Embed6Der ι n u ∈ g2Comp14 ι := by
  rw [← tensorOfEnd_skewPairEnd]
  refine tensorOfEnd_mem_g2Comp14 ι (fun x y ↦ ?_) ?_
  · simp only [skewPairEnd_apply, inner_sub_left, inner_sub_right]
    rw [crossRightEnd_inner_skew, real_inner_smul_left _ y (3 : ℝ),
      real_inner_smul_right x _ (3 : ℝ), inner_sub_left, inner_sub_right,
      real_inner_smul_left (ι n) y, real_inner_smul_left (ι u) y,
      real_inner_smul_right x (ι n), real_inner_smul_right x (ι u),
      real_inner_comm (ι n) x, real_inner_comm (ι u) x]; ring
  · simp only [skewPairEnd_apply, Submodule.coe_sub, SetLike.val_smul,
      map_sub, map_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, crossRightEnd_apply_coe]
    have h1 : ∑ x : Fin 7, CayleyDickson.cross (stdImagBasis x).1
        (CayleyDickson.cross (stdImagBasis x).1 (crossLeftEnd (ι n) (ι u)).1) =
        (-6 : ℝ) • (crossLeftEnd (ι n) (ι u)).1 := sum_cross_cross_im (crossLeftEnd (ι n) (ι u)).2
    have h2 (a b : Im𝕆) : ∑ x : Fin 7, ⟪b, stdImagBasis x⟫_ℝ •
        CayleyDickson.cross (stdImagBasis x).1 a.1 = CayleyDickson.cross b.1 a.1 := by
      have ht (x : Fin 7) : ⟪b, stdImagBasis x⟫_ℝ • CayleyDickson.cross (stdImagBasis x).1 a.1 =
          CayleyDickson.cross.flip a.1 (⟪stdImagBasis x, b⟫_ℝ • stdImagBasis x).1 := by
        rw [LinearMap.flip_apply, real_inner_comm b, SetLike.val_smul, map_smul]; rfl
      rw [Finset.sum_congr rfl fun x _ ↦ ht x, ← map_sum (CayleyDickson.cross.flip a.1),
        ← Submodule.coe_sum, stdImagBasis.sum_repr' b, LinearMap.flip_apply]
    rw [h1, h2, h2, crossLeftEnd_apply_coe, CayleyDickson.cross_swap (ι u).1 (ι n).1]; module

/-- The $1 \otimes V$-copy of type $\mathbf{6}$. -/
noncomputable def su3Comp6_7Real (n : V) : Submodule ℝ (𝕆 ⊗[ℝ] V) :=
  Submodule.map su3Embed6A (su3PerpV n)
/-- The $\Lambda^2_7 V$-copy of type $\mathbf{6}$. -/
noncomputable def su3Comp6_7Imag (n : V) : Submodule ℝ (𝕆 ⊗[ℝ] V) :=
  Submodule.map (su3Embed6D ι) (su3PerpV n)
/-- The $\Lambda^2_{14} V$-copy of type $\mathbf{6}$. -/
noncomputable def su3Comp6_14 (n : V) : Submodule ℝ (𝕆 ⊗[ℝ] V) :=
  Submodule.map (su3Embed6Der ι n) (su3PerpV n)
/-- The $S^2_0 V$-copy of type $\mathbf{6}$. -/
noncomputable def su3Comp6_27 (n : V) : Submodule ℝ (𝕆 ⊗[ℝ] V) :=
  Submodule.map (su3Embed6Sym ι n) (su3PerpV n)

/-- Defining formula for `su3Comp6_7Real`. -/
theorem su3Comp6_7Real_def (n : V) :
    su3Comp6_7Real n = Submodule.map su3Embed6A (su3PerpV n) := (rfl)
/-- Defining formula for `su3Comp6_7Imag`. -/
theorem su3Comp6_7Imag_def (n : V) :
    su3Comp6_7Imag ι n = Submodule.map (su3Embed6D ι) (su3PerpV n) := (rfl)
/-- Defining formula for `su3Comp6_14`. -/
theorem su3Comp6_14_def (n : V) :
    su3Comp6_14 ι n = Submodule.map (su3Embed6Der ι n) (su3PerpV n) := (rfl)
/-- Defining formula for `su3Comp6_27`. -/
theorem su3Comp6_27_def (n : V) :
    su3Comp6_27 ι n = Submodule.map (su3Embed6Sym ι n) (su3PerpV n) := (rfl)

/-- The $24$-dimensional $\mathrm{SU}(3)_n$-isotypic component $\mathbf{6}^{\oplus 4} \subset W$. -/
noncomputable def su3Comp6 (n : V) : Submodule ℝ (𝕆 ⊗[ℝ] V) :=
  su3Comp6_7Real n ⊔ su3Comp6_7Imag ι n ⊔ su3Comp6_14 ι n ⊔ su3Comp6_27 ι n

/-- Defining formula for `su3Comp6`. -/
theorem su3Comp6_def (n : V) :
    su3Comp6 ι n = su3Comp6_7Real n ⊔ su3Comp6_7Imag ι n ⊔ su3Comp6_14 ι n ⊔ su3Comp6_27 ι n :=
  (rfl)

/-- Each of `su3Embed6A`, `su3Embed6B`, `su3Embed6C`, `su3Embed6D` maps `su3PerpV n` into
`su3Comp6 ι n`. -/
theorem su3Embed6_mem_su3Comp6 {n u : V} (hu : u ∈ su3PerpV n) :
    su3Embed6A u ∈ su3Comp6 ι n ∧ su3Embed6B ι n u ∈ su3Comp6 ι n ∧
    su3Embed6C ι n u ∈ su3Comp6 ι n ∧ su3Embed6D ι u ∈ su3Comp6 ι n := by
  have hA : su3Embed6A u ∈ su3Comp6 ι n :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left ⟨u, hu, rfl⟩))
  have hD : su3Embed6D ι u ∈ su3Comp6 ι n :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨u, hu, rfl⟩))
  have hDJ : su3Embed6D ι (su3ComplexJ ι n u) ∈ su3Comp6 ι n :=
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right
      ⟨su3ComplexJ ι n u, su3ComplexJ_mem_su3PerpV ι n u, rfl⟩))
  have h14 : su3Embed6Der ι n u ∈ su3Comp6 ι n :=
    Submodule.mem_sup_left (Submodule.mem_sup_right ⟨u, hu, rfl⟩)
  have h27 : su3Embed6Sym ι n u ∈ su3Comp6 ι n :=
    Submodule.mem_sup_right ⟨u, hu, rfl⟩
  have hB : su3Embed6B ι n u = (1 / 6 : ℝ) •
      ((3 : ℝ) • su3Embed6Sym ι n u - su3Embed6Der ι n u + su3Embed6D ι (su3ComplexJ ι n u)) := by
    simp only [su3Embed6B_apply, su3Embed6Sym_apply, su3Embed6Der_apply, su3Embed6D_apply]; module
  have hC : su3Embed6C ι n u = (1 / 6 : ℝ) •
      ((3 : ℝ) • su3Embed6Sym ι n u + su3Embed6Der ι n u - su3Embed6D ι (su3ComplexJ ι n u)) := by
    simp only [su3Embed6C_apply, su3Embed6Sym_apply, su3Embed6Der_apply, su3Embed6D_apply]; module
  exact ⟨hA, hB ▸ Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.sub_mem _
    (Submodule.smul_mem _ _ h27) h14) hDJ), hC ▸ Submodule.smul_mem _ _ (Submodule.sub_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ _ h27) h14) hDJ), hD⟩

/-- Action of $h$ on `su3Embed6{A,B,C,D} u` for $u \in n^\perp$. -/
theorem structureOp_su3Embed6 {n u : V} (hu : u ∈ su3PerpV n) :
    let Ju := su3ComplexJ ι n u
    structureOp ι (su3Embed6A u) = -su3Embed6A u + su3Embed6D ι u ∧
    structureOp ι (su3Embed6B ι n u) =
      su3Embed6A Ju - (2 : ℝ) • su3Embed6B ι n u + (2 : ℝ) • su3Embed6C ι n u + su3Embed6D ι Ju ∧
    structureOp ι (su3Embed6C ι n u) =
      -su3Embed6A Ju + (2 : ℝ) • su3Embed6B ι n u - (2 : ℝ) • su3Embed6C ι n u - su3Embed6D ι Ju ∧
    structureOp ι (su3Embed6D ι u) = (6 : ℝ) • su3Embed6A u + (2 : ℝ) • su3Embed6D ι u := by
  intro Ju
  have hA : structureOp ι (su3Embed6A u) = -su3Embed6A u + su3Embed6D ι u :=
    structureOp_one_tmul ι u
  have hD : structureOp ι (su3Embed6D ι u) = (6 : ℝ) • su3Embed6A u + (2 : ℝ) • su3Embed6D ι u :=
    structureOp_lambda27Embed ι u
  have hDJ : structureOp ι (su3Embed6D ι Ju) =
      (6 : ℝ) • su3Embed6A Ju + (2 : ℝ) • su3Embed6D ι Ju := structureOp_lambda27Embed ι Ju
  have h27 : structureOp ι (su3Embed6B ι n u + su3Embed6C ι n u) = 0 :=
    structureOp_on_g2Comp27 ι (su3Embed6Sym_mem_g2Comp27 ι hu)
  have h14 : structureOp ι (su3Embed6D ι Ju - (3 : ℝ) • (su3Embed6B ι n u - su3Embed6C ι n u)) =
      (-4 : ℝ) • (su3Embed6D ι Ju - (3 : ℝ) • (su3Embed6B ι n u - su3Embed6C ι n u)) :=
    structureOp_on_g2Comp14 ι (su3Embed6Der_mem_g2Comp14 ι n u)
  rw [map_add] at h27; rw [map_sub, map_smul, map_sub, hDJ] at h14
  have hB : structureOp ι (su3Embed6B ι n u) =
      su3Embed6A Ju - (2 : ℝ) • su3Embed6B ι n u + (2 : ℝ) • su3Embed6C ι n u +
        su3Embed6D ι Ju := by
    linear_combination (norm := module) (1 / 2 : ℝ) • h27 - (1 / 6 : ℝ) • h14
  have hC : structureOp ι (su3Embed6C ι n u) =
      -su3Embed6A Ju + (2 : ℝ) • su3Embed6B ι n u - (2 : ℝ) • su3Embed6C ι n u -
        su3Embed6D ι Ju := by
    linear_combination (norm := module) h27 - hB
  exact ⟨hA, hB, hC, hD⟩

/-- Action of $R_{\hat{n}}$ on `su3Embed6{A,B,C,D} u` for $u \in n^\perp$. -/
theorem octRightMul_su3Embed6 {n : V} (hn : ‖n‖ = 1) {u : V} (hu : u ∈ su3PerpV n) :
    let Ju := su3ComplexJ ι n u
    octRightMul V (ι n).1 (su3Embed6A u) = su3Embed6B ι n u ∧
    octRightMul V (ι n).1 (su3Embed6B ι n u) = -su3Embed6A u ∧
    octRightMul V (ι n).1 (su3Embed6C ι n u) = -su3Embed6C ι n Ju ∧
    octRightMul V (ι n).1 (su3Embed6D ι u) =
      su3Embed6A Ju - su3Embed6B ι n u + (2 : ℝ) • su3Embed6C ι n u + su3Embed6D ι Ju := by
  intro Ju
  have hnorm : ‖(ι n).1‖ = 1 := by simpa using ι.norm_map n ▸ hn
  have hA : octRightMul V (ι n).1 (su3Embed6A u) = su3Embed6B ι n u := by simp
  have hB : octRightMul V (ι n).1 (su3Embed6B ι n u) = -su3Embed6A u := by
    simp [mul_self_eq_neg_one (ι n).2 hnorm, TensorProduct.neg_tmul]
  have hC : octRightMul V (ι n).1 (su3Embed6C ι n u) = -su3Embed6C ι n Ju := by
    simp only [su3Embed6C_apply, octRightMul_tmul, ← TensorProduct.neg_tmul]
    congr 1
    rw [CayleyDickson.mul_eq_cross_of_inner_eq_zero (ι u).2 (ι n).2 (by
      rw [real_inner_comm]; exact ι.inner_map_map n u ▸ mem_su3PerpV_iff.mp hu),
      CayleyDickson.cross_swap]
    simp [Ju]
  have hD : octRightMul V (ι n).1 (su3Embed6D ι u) =
      su3Embed6A Ju - su3Embed6B ι n u + (2 : ℝ) • su3Embed6C ι n u + su3Embed6D ι Ju :=
    octRightMul_lambda27Embed_perp ι hn (mem_su3PerpV_iff.mp hu)
  exact ⟨hA, hB, hC, hD⟩

/-- `su3Comp6 ι n` is invariant under `slicePencil ι n Q`. -/
theorem slicePencil_mem_su3Comp6 {n : V} (hn : ‖n‖ = 1) (Q : ℝ) {w : 𝕆 ⊗[ℝ] V}
    (hw : w ∈ su3Comp6 ι n) : slicePencil ι n Q w ∈ su3Comp6 ι n := by
  have hstep (u : V) (hu : u ∈ su3PerpV n) :
      slicePencil ι n Q (su3Embed6A u) ∈ su3Comp6 ι n ∧
      slicePencil ι n Q (su3Embed6B ι n u) ∈ su3Comp6 ι n ∧
      slicePencil ι n Q (su3Embed6C ι n u) ∈ su3Comp6 ι n ∧
      slicePencil ι n Q (su3Embed6D ι u) ∈ su3Comp6 ι n := by
    obtain ⟨mA, mB, mC, mD⟩ := su3Embed6_mem_su3Comp6 ι hu
    obtain ⟨mAJ, _, mCJ, mDJ⟩ := su3Embed6_mem_su3Comp6 ι (su3ComplexJ_mem_su3PerpV ι n u)
    obtain ⟨hA, hB, hC, hD⟩ := structureOp_su3Embed6 ι hu
    obtain ⟨rA, rB, rC, rD⟩ := octRightMul_su3Embed6 ι hn hu
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [slicePencil_apply]
    · rw [hA, rA]; exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.neg_mem _ mA) mD)
        (Submodule.smul_mem _ _ mB)
    · rw [hB, rB]; exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.sub_mem _ mAJ (Submodule.smul_mem _ _ mB)) (Submodule.smul_mem _ _ mC)) mDJ)
        (Submodule.smul_mem _ _ (Submodule.neg_mem _ mA))
    · rw [hC, rC]; exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
        (Submodule.add_mem _ (Submodule.neg_mem _ mAJ) (Submodule.smul_mem _ _ mB))
        (Submodule.smul_mem _ _ mC)) mDJ) (Submodule.smul_mem _ _ (Submodule.neg_mem _ mCJ))
    · rw [hD, rD]; exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ mA)
        (Submodule.smul_mem _ _ mD)) (Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.add_mem _ (Submodule.sub_mem _ mAJ mB) (Submodule.smul_mem _ _ mC)) mDJ))
  rcases Submodule.mem_sup.mp hw with ⟨w1, hw1, w27, hw27, rfl⟩
  rcases Submodule.mem_sup.mp hw1 with ⟨w2, hw2, w14, hw14, rfl⟩
  rcases Submodule.mem_sup.mp hw2 with ⟨w7r, hw7r, w7i, hw7i, rfl⟩
  simp only [map_add]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
  · rcases hw7r with ⟨u, hu, rfl⟩; exact (hstep u hu).1
  · rcases hw7i with ⟨u, hu, rfl⟩; exact (hstep u hu).2.2.2
  · rcases hw14 with ⟨u, hu, rfl⟩
    rw [su3Embed6Der_apply, map_sub, map_smul, map_sub]
    exact Submodule.sub_mem _ (hstep _ (su3ComplexJ_mem_su3PerpV ι n u)).2.2.2
      (Submodule.smul_mem _ _ (Submodule.sub_mem _ (hstep u hu).2.1 (hstep u hu).2.2.1))
  · rcases hw27 with ⟨u, hu, rfl⟩
    rw [su3Embed6Sym_apply, map_add]
    exact Submodule.add_mem _ (hstep u hu).2.1 (hstep u hu).2.2.1

/-- $\mathrm{SU}(3)_n$-invariance of `su3Comp6`. -/
theorem stabUnit_mem_su3Comp6 {n : V} {γ : RingAut 𝕆} (hγ : γ ∈ stabUnit (ι n).1)
    {w : 𝕆 ⊗[ℝ] V} (hw : w ∈ su3Comp6 ι n) : g2Act ι γ w ∈ su3Comp6 ι n := by
  have hgn : g2ActV ι γ n = n := ι.injective (Subtype.ext <| by
    rw [coe_apply_g2ActV, mem_stabUnit_iff.mp hγ])
  have hperp {u : V} (hu : u ∈ su3PerpV n) : g2ActV ι γ u ∈ su3PerpV n := by
    rw [mem_su3PerpV_iff, ← hgn, (g2ActV ι γ).inner_map_map]; exact mem_su3PerpV_iff.mp hu
  rcases Submodule.mem_sup.mp hw with ⟨w1, hw1, w27, hw27, rfl⟩
  rcases Submodule.mem_sup.mp hw1 with ⟨w2, hw2, w14, hw14, rfl⟩
  rcases Submodule.mem_sup.mp hw2 with ⟨w7r, hw7r, w7i, hw7i, rfl⟩
  simp only [map_add]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
  · rcases hw7r with ⟨u, hu, rfl⟩
    exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left
      ⟨g2ActV ι γ u, hperp hu, by simp [map_one]⟩))
  · rcases hw7i with ⟨u, hu, rfl⟩
    exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right
      ⟨g2ActV ι γ u, hperp hu, (g2Act_lambda27Embed ι γ u).symm⟩))
  · rcases hw14 with ⟨u, hu, rfl⟩
    refine Submodule.mem_sup_left (Submodule.mem_sup_right ⟨g2ActV ι γ u, hperp hu, ?_⟩)
    simp only [su3Embed6Der_apply, map_sub, map_smul, g2Act_lambda27Embed, g2Act_tmul,
      g2ActV_su3ComplexJ, hgn, coe_apply_g2ActV, mem_stabUnit_iff.mp hγ]
  · rcases hw27 with ⟨u, hu, rfl⟩
    refine Submodule.mem_sup_right ⟨g2ActV ι γ u, hperp hu, ?_⟩
    simp only [su3Embed6Sym_apply, map_add, g2Act_tmul, coe_apply_g2ActV, mem_stabUnit_iff.mp hγ,
      hgn]

private lemma eq_zero_of_neg_tmul_sub_lambda27 {w : 𝕆 ⊗[ℝ] V} {u : Im𝕆}
    (h1 : structureOp ι w = (-4 : ℝ) • w)
    (h2 : structureOp ι w =
      -((1 : 𝕆) ⊗ₜ[ℝ] ι.symm u) - (4 : ℝ) • w - lambda27Embed ι (ι.symm u)) :
    u = 0 := by
  have := finiteDimensional_of_iso ι
  have h3 : (-4 : ℝ) • w =
      -((1 : 𝕆) ⊗ₜ[ℝ] ι.symm u) - (4 : ℝ) • w - lambda27Embed ι (ι.symm u) :=
    h1.symm.trans h2
  have hs0 : (1 : 𝕆) ⊗ₜ[ℝ] ι.symm u + lambda27Embed ι (ι.symm u) = 0 := by
    rw [neg_smul] at h3
    linear_combination (norm := abel) h3
  have horth : ⟪(1 : 𝕆) ⊗ₜ[ℝ] ι.symm u, lambda27Embed ι (ι.symm u)⟫_ℝ = 0 := by
    rw [real_inner_comm, lambda27Embed_eq_tensorOfEnd, inner_tensorOfEnd_tmul]
    exact mem_imaginary_iff_inner_one.mp (crossRightEnd _ _).2
  have hinner := congrArg (fun z ↦ ⟪(1 : 𝕆) ⊗ₜ[ℝ] ι.symm u, z⟫_ℝ) hs0
  rw [inner_add_right, horth, add_zero, inner_zero_right, TensorProduct.inner_tmul,
    real_inner_self_eq_norm_sq, norm_one, one_pow, one_mul, real_inner_self_eq_norm_sq,
    ι.symm.norm_map] at hinner
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hinner)

/-- Every octonion derivation $D \in \mathrm{Der}(\mathbb{O})$ satisfies
$\sum_i \hat{e}_i \times D(\hat{e}_i) = 0$. -/
theorem sum_cross_octDer_eq_zero {D : Module.End ℝ 𝕆}
    (hD : D ∈ octDerSubmodule) :
    ∑ i : Fin 7, CayleyDickson.cross (stdImagBasis i).1 (D (stdImagBasis i).1) = 0 := by
  let ι₀ : Im𝕆 ≃ₗᵢ[ℝ] Im𝕆 := LinearIsometryEquiv.refl ℝ Im𝕆
  have hskew : ∀ a b : Im𝕆, ⟪octDerRestrict D hD a, b⟫_ℝ = -⟪a, octDerRestrict D hD b⟫_ℝ := by
    intro a b
    change ⟪(octDerRestrict D hD a).1, b.1⟫_ℝ = -⟪a.1, (octDerRestrict D hD b).1⟫_ℝ
    simp only [octDerRestrict_apply_coe]
    exact octDer_inner_skew hD a.2 b.2
  have h := eq_zero_of_neg_tmul_sub_lambda27 ι₀
    (structureOp_on_g2Comp14 ι₀ (octDer_tensorOfEnd_mem_g2Comp14 ι₀ hD))
    (structureOp_tensorOfEnd_of_skew ι₀ (T := octDerRestrict D hD) hskew)
  simpa only [octDerRestrict_apply_coe, Submodule.coe_zero] using congrArg Subtype.val h

/-- Cyclic invariance of the scalar triple product on $\mathrm{Im}\,\mathbb{O}$. -/
theorem inner_cross_cyclic_im (a b c : Im𝕆) :
    ⟪a.1, CayleyDickson.cross b.1 c.1⟫_ℝ = ⟪CayleyDickson.cross a.1 b.1, c.1⟫_ℝ := by
  have h := crossRightEnd_inner_skew b a c
  change ⟪(crossRightEnd b a).1, c.1⟫_ℝ = -⟪a.1, (crossRightEnd b c).1⟫_ℝ at h
  rw [crossRightEnd_apply_coe, crossRightEnd_apply_coe, CayleyDickson.cross_swap b.1 c.1,
    inner_neg_right, neg_neg] at h
  exact h.symm

/-- `g2Comp1 ι` is the line spanned by `g2TraceVec ι`. -/
theorem g2Comp1_eq_span : g2Comp1 ι = Submodule.span ℝ {g2TraceVec ι} := by
  have := finiteDimensional_of_iso ι
  have hmem : g2TraceVec ι ∈ g2Comp1 ι := by
    have hk := ker_structureOp_sub_smul_eq ι (-7)
    simp only [↓reduceIte] at hk; rw [← hk, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.id_apply, structureOp_g2TraceVec, sub_self]
  refine (Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem)) ?_).symm
  rw [finrank_g2Comp1, finrank_span_singleton fun h0 ↦ by
    have h7 := norm_sq_g2TraceVec ι; rw [h0, norm_zero] at h7; norm_num at h7]

private lemma inner_lambda27Embed_tensorOfEnd_sym (u : V) {T : Im𝕆 →ₗ[ℝ] Im𝕆}
    (hT : T.IsSymmetric) : ⟪lambda27Embed ι u, tensorOfEnd ι T⟫_ℝ = 0 := by
  rw [lambda27Embed_eq_tensorOfEnd, inner_tensorOfEnd_tensorOfEnd]
  have h1 (i : Fin 7) : ⟪crossRightEnd (ι u) (stdImagBasis i), T (stdImagBasis i)⟫_ℝ =
      ∑ j : Fin 7, ⟪crossRightEnd (ι u) (stdImagBasis i), stdImagBasis j⟫_ℝ *
        ⟪stdImagBasis j, T (stdImagBasis i)⟫_ℝ :=
    (stdImagBasis.sum_inner_mul_inner _ _).symm
  have hs : ∑ i : Fin 7, ⟪crossRightEnd (ι u) (stdImagBasis i), T (stdImagBasis i)⟫_ℝ =
      -∑ i : Fin 7, ⟪crossRightEnd (ι u) (stdImagBasis i), T (stdImagBasis i)⟫_ℝ := by
    calc ∑ i : Fin 7, ⟪crossRightEnd (ι u) (stdImagBasis i), T (stdImagBasis i)⟫_ℝ
      _ = ∑ i : Fin 7, ∑ j : Fin 7,
            ⟪crossRightEnd (ι u) (stdImagBasis i), stdImagBasis j⟫_ℝ *
              ⟪stdImagBasis j, T (stdImagBasis i)⟫_ℝ :=
        Finset.sum_congr rfl fun i _ ↦ h1 i
      _ = ∑ j : Fin 7, ∑ i : Fin 7,
            ⟪crossRightEnd (ι u) (stdImagBasis i), stdImagBasis j⟫_ℝ *
              ⟪stdImagBasis j, T (stdImagBasis i)⟫_ℝ := Finset.sum_comm
      _ = ∑ j : Fin 7, ∑ i : Fin 7,
            -(⟪crossRightEnd (ι u) (stdImagBasis j), stdImagBasis i⟫_ℝ *
              ⟪stdImagBasis i, T (stdImagBasis j)⟫_ℝ) := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [crossRightEnd_inner_skew, real_inner_comm (stdImagBasis i), ← hT,
          real_inner_comm (T (stdImagBasis j))]
        ring
      _ = -∑ j : Fin 7, ∑ i : Fin 7,
            ⟪crossRightEnd (ι u) (stdImagBasis j), stdImagBasis i⟫_ℝ *
              ⟪stdImagBasis i, T (stdImagBasis j)⟫_ℝ := by
        simp_rw [Finset.sum_neg_distrib]
      _ = -∑ j : Fin 7, ⟪crossRightEnd (ι u) (stdImagBasis j), T (stdImagBasis j)⟫_ℝ := by
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ (h1 j).symm
  linarith

/-- `g2Comp7Imag ι` equals the range of `lambda27Embed ι`. -/
theorem g2Comp7Imag_eq_range : g2Comp7Imag ι = LinearMap.range (lambda27Embed ι) := by
  have := finiteDimensional_of_iso ι
  have hle : LinearMap.range (lambda27Embed ι) ≤ g2Comp7Imag ι := by
    rintro _ ⟨u, rfl⟩
    have htop : lambda27Embed ι u ∈ g2Comp1 ι ⊔ g2Comp7Real ι ⊔ g2Comp7Imag ι ⊔
        g2Comp14 ι ⊔ g2Comp27 ι := by rw [g2Isotypic_sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp htop with ⟨w4, hw4, w27, hw27, hEq⟩
    rcases Submodule.mem_sup.mp hw4 with ⟨w3, hw3, w14, hw14, rfl⟩
    rcases Submodule.mem_sup.mp hw3 with ⟨w2, hw2, w7i, hw7i, rfl⟩
    rcases Submodule.mem_sup.mp hw2 with ⟨w1, hw1, w7r, hw7r, rfl⟩
    have hz {i : Fin 5} {w : 𝕆 ⊗[ℝ] V}
        (h0 : ⟪w, lambda27Embed ι u⟫_ℝ = 0)
        (hsum : ⟪w, w1 + w7r + w7i + w14 + w27⟫_ℝ = ⟪w, w⟫_ℝ) : w = 0 :=
      inner_self_eq_zero.mp (by rw [← hsum, hEq, h0])
    have hw1_0 : w1 = 0 := hz (i := 0) (by
        rw [g2Comp1_eq_span ι] at hw1; rcases Submodule.mem_span_singleton.mp hw1 with ⟨c, rfl⟩
        rw [real_inner_smul_left, real_inner_comm, g2TraceVec_def,
          inner_lambda27Embed_tensorOfEnd_sym ι u (T := LinearMap.id) (fun _ _ ↦ rfl), mul_zero])
      (by simp only [inner_add_right,
        g2Isotypic_pairwise_orth ι (i := 0) (j := 1) (by decide) hw1 hw7r,
        g2Isotypic_pairwise_orth ι (i := 0) (j := 2) (by decide) hw1 hw7i,
        g2Isotypic_pairwise_orth ι (i := 0) (j := 3) (by decide) hw1 hw14,
        g2Isotypic_pairwise_orth ι (i := 0) (j := 4) (by decide) hw1 hw27, add_zero])
    have hw7r_0 : w7r = 0 := hz (i := 1) (by
        rcases (mem_g2Comp7Real_iff ι).mp hw7r with ⟨v, rfl⟩
        rw [real_inner_comm, lambda27Embed_eq_tensorOfEnd, inner_tensorOfEnd_tmul]
        exact mem_imaginary_iff_inner_one.mp (crossRightEnd _ _).2)
      (by simp only [inner_add_right,
        g2Isotypic_pairwise_orth ι (i := 1) (j := 0) (by decide) hw7r hw1,
        g2Isotypic_pairwise_orth ι (i := 1) (j := 2) (by decide) hw7r hw7i,
        g2Isotypic_pairwise_orth ι (i := 1) (j := 3) (by decide) hw7r hw14,
        g2Isotypic_pairwise_orth ι (i := 1) (j := 4) (by decide) hw7r hw27, zero_add, add_zero])
    have hw14_0 : w14 = 0 := hz (i := 3) (by
        rcases (mem_g2Comp14_iff_exists_derivation ι).mp hw14 with ⟨D, hD, rfl⟩
        rw [lambda27Embed_eq_tensorOfEnd, inner_tensorOfEnd_tensorOfEnd]
        have hs : ∑ i : Fin 7, ⟪octDerRestrict D hD (stdImagBasis i),
            crossRightEnd (ι u) (stdImagBasis i)⟫_ℝ =
            -⟪(ι u).1, ∑ i : Fin 7, CayleyDickson.cross (stdImagBasis i).1
              (D (stdImagBasis i).1)⟫_ℝ := by
          rw [inner_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          change ⟪(octDerRestrict D hD (stdImagBasis i)).1,
            (crossRightEnd (ι u) (stdImagBasis i)).1⟫_ℝ = _
          rw [crossRightEnd_apply_coe, inner_cross_cyclic_im (octDerRestrict D hD _) _ (ι u),
            CayleyDickson.cross_swap (stdImagBasis i).1 (octDerRestrict D hD _).1, inner_neg_left,
            real_inner_comm _ (ι u).1, octDerRestrict_apply_coe]
        rw [hs, sum_cross_octDer_eq_zero hD, inner_zero_right, neg_zero])
      (by simp only [inner_add_right,
        g2Isotypic_pairwise_orth ι (i := 3) (j := 0) (by decide) hw14 hw1,
        g2Isotypic_pairwise_orth ι (i := 3) (j := 1) (by decide) hw14 hw7r,
        g2Isotypic_pairwise_orth ι (i := 3) (j := 2) (by decide) hw14 hw7i,
        g2Isotypic_pairwise_orth ι (i := 3) (j := 4) (by decide) hw14 hw27, zero_add, add_zero])
    have hw27_0 : w27 = 0 := hz (i := 4) (by
        rcases (mem_g2Comp27_iff ι).mp hw27 with ⟨T, hT, _, rfl⟩
        rw [real_inner_comm]; exact inner_lambda27Embed_tensorOfEnd_sym ι u hT)
      (by simp only [inner_add_right,
        g2Isotypic_pairwise_orth ι (i := 4) (j := 0) (by decide) hw27 hw1,
        g2Isotypic_pairwise_orth ι (i := 4) (j := 1) (by decide) hw27 hw7r,
        g2Isotypic_pairwise_orth ι (i := 4) (j := 2) (by decide) hw27 hw7i,
        g2Isotypic_pairwise_orth ι (i := 4) (j := 3) (by decide) hw27 hw14, zero_add, add_zero])
    rw [hw1_0, hw7r_0, hw14_0, hw27_0] at hEq; simpa [← hEq] using hw7i
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [finrank_g2Comp7Imag, LinearMap.finrank_range_of_inj (fun a b h ↦ by
    have h0 : ‖lambda27Embed ι (a - b)‖ ^ 2 = 0 := by rw [map_sub, h, sub_self, norm_zero]; norm_num
    rw [norm_sq_lambda27Embed] at h0
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))), finrank_eq_seven ι]

/-- Additivity of `Module.finrank` for orthogonal submodules of $W$. -/
theorem finrank_sup_orth (ι : V ≃ₗᵢ[ℝ] Im𝕆) {A B : Submodule ℝ (𝕆 ⊗[ℝ] V)}
    (ho : ∀ x ∈ A, ∀ y ∈ B, ⟪x, y⟫_ℝ = 0) :
    Module.finrank ℝ ↥(A ⊔ B) = Module.finrank ℝ A + Module.finrank ℝ B := by
  have := finiteDimensional_of_iso ι
  have hd : Disjoint A B :=
    Submodule.disjoint_def.mpr fun x h1 h2 ↦ inner_self_eq_zero.mp (ho x h1 x h2)
  have h := Submodule.finrank_sup_add_finrank_inf_eq A B
  rwa [hd.eq_bot, finrank_bot, add_zero] at h

/-- Dimension of `su3Comp6_14 ι n` is $6$ for unit $n \in V$. -/
theorem finrank_su3Comp6_14 {n : V} (hn : ‖n‖ = 1) :
    Module.finrank ℝ (su3Comp6_14 ι n) = 6 := by
  have := finiteDimensional_of_iso ι
  have hnorm : ‖ι n‖ = 1 := by simpa using ι.norm_map n ▸ hn
  rw [su3Comp6_14, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj,
    finrank_su3PerpV ι hn]
  intro x y h; apply Subtype.ext; apply sub_eq_zero.mp; apply ι.injective
  have h' : su3Embed6Der ι n x.1 = su3Embed6Der ι n y.1 := h
  have hdiff : su3Embed6Der ι n (x.1 - y.1) = 0 := by rw [map_sub, sub_eq_zero.mpr h']
  rw [← tensorOfEnd_skewPairEnd] at hdiff
  have hT := congrArg (fun T : Im𝕆 →ₗ[ℝ] Im𝕆 ↦ T (ι n)) (tensorOfEnd_injective ι (by
    simpa using hdiff : tensorOfEnd ι (skewPairEnd (ι n) (ι (x.1 - y.1))) = tensorOfEnd ι 0))
  have hperp : ⟪ι n, ι (x.1 - y.1)⟫_ℝ = 0 := by
    rw [ι.inner_map_map]; exact mem_su3PerpV_iff.mp (Submodule.sub_mem _ x.2 y.2)
  have hperp' : ⟪ι (x.1 - y.1), ι n⟫_ℝ = 0 := by rw [real_inner_comm]; exact hperp
  have hnn : ⟪ι n, ι n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
  simp only [skewPairEnd_apply, LinearMap.zero_apply,
    crossRightEnd_crossLeftEnd_self hnorm hperp, hperp', zero_smul, hnn, one_smul, zero_sub,
    smul_neg, sub_neg_eq_add] at hT
  have h2 : (2 : ℝ) • ι (x.1 - y.1) = 0 := by linear_combination (norm := module) hT
  simpa [map_zero] using (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Dimension of `su3Comp6 ι n` is $24$ for unit $n \in V$. -/
theorem finrank_su3Comp6 {n : V} (hn : ‖n‖ = 1) : Module.finrank ℝ (su3Comp6 ι n) = 24 := by
  have := finiteDimensional_of_iso ι
  have hnorm : ‖ι n‖ = 1 := by simpa using ι.norm_map n ▸ hn
  have h6 := finrank_su3PerpV ι hn
  have h7r : Module.finrank ℝ (su3Comp6_7Real n) = 6 := by
    rw [su3Comp6_7Real, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj, h6]
    intro x y h; apply Subtype.ext; apply sub_eq_zero.mp; apply norm_eq_zero.mp
    have h' : (1 : 𝕆) ⊗ₜ[ℝ] x.1 = (1 : 𝕆) ⊗ₜ[ℝ] y.1 := h
    have h0 : ‖(1 : 𝕆) ⊗ₜ[ℝ] (x.1 - y.1)‖ = 0 := by
      rw [TensorProduct.tmul_sub, sub_eq_zero.mpr h', norm_zero]
    rwa [TensorProduct.norm_tmul, norm_one, one_mul] at h0
  have h7i : Module.finrank ℝ (su3Comp6_7Imag ι n) = 6 := by
    rw [su3Comp6_7Imag, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj, h6]
    intro x y h; apply Subtype.ext; apply sub_eq_zero.mp; apply norm_eq_zero.mp
    have h' : lambda27Embed ι x.1 = lambda27Embed ι y.1 := h
    have h0 : ‖lambda27Embed ι (x.1 - y.1)‖ ^ 2 = 0 := by
      rw [map_sub, sub_eq_zero.mpr h', norm_zero]; norm_num
    rw [norm_sq_lambda27Embed] at h0; exact sq_eq_zero_iff.mp (by linarith)
  have h27 : Module.finrank ℝ (su3Comp6_27 ι n) = 6 := by
    rw [su3Comp6_27, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj, h6]
    intro x y h; apply Subtype.ext; apply sub_eq_zero.mp; apply ι.injective
    have h' : su3Embed6Sym ι n x.1 = su3Embed6Sym ι n y.1 := h
    have hdiff : su3Embed6Sym ι n (x.1 - y.1) = 0 := by rw [map_sub, sub_eq_zero.mpr h']
    rw [← tensorOfEnd_symPairEnd] at hdiff
    have hT := congrArg (fun T : Im𝕆 →ₗ[ℝ] Im𝕆 ↦ T (ι n)) (tensorOfEnd_injective ι (by
      simpa using hdiff : tensorOfEnd ι (symPairEnd (ι n) (ι (x.1 - y.1))) = tensorOfEnd ι 0))
    have hperp : ⟪ι (x.1 - y.1), ι n⟫_ℝ = 0 := by
      rw [real_inner_comm, ι.inner_map_map]; exact mem_su3PerpV_iff.mp (Submodule.sub_mem _ x.2 y.2)
    have hnn : ⟪ι n, ι n⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
    simp only [symPairEnd_apply, LinearMap.zero_apply, hperp, zero_smul,
      hnn, one_smul, zero_add] at hT
    simpa [map_zero] using hT
  have le7r : su3Comp6_7Real n ≤ g2Comp7Real ι := by
    rintro _ ⟨u, _, rfl⟩; exact (mem_g2Comp7Real_iff ι).mpr ⟨u, rfl⟩
  have le7i : su3Comp6_7Imag ι n ≤ g2Comp7Imag ι := by
    rw [g2Comp7Imag_eq_range]; rintro _ ⟨u, _, rfl⟩; exact ⟨u, rfl⟩
  have le14 : su3Comp6_14 ι n ≤ g2Comp14 ι := by
    rintro _ ⟨u, _, rfl⟩; exact su3Embed6Der_mem_g2Comp14 ι n u
  have le27 : su3Comp6_27 ι n ≤ g2Comp27 ι := by
    rintro _ ⟨u, hu, rfl⟩; exact su3Embed6Sym_mem_g2Comp27 ι hu
  have orth (i j : Fin 5) (hij : i ≠ j) {A B : Submodule ℝ (𝕆 ⊗[ℝ] V)}
      (hA : A ≤ ![g2Comp1 ι, g2Comp7Real ι, g2Comp7Imag ι, g2Comp14 ι, g2Comp27 ι] i)
      (hB : B ≤ ![g2Comp1 ι, g2Comp7Real ι, g2Comp7Imag ι, g2Comp14 ι, g2Comp27 ι] j) :
      ∀ x ∈ A, ∀ y ∈ B, ⟪x, y⟫_ℝ = 0 := fun _ hx _ hy ↦
    g2Isotypic_pairwise_orth ι hij (hA hx) (hB hy)
  have hsup {A B C : Submodule ℝ (𝕆 ⊗[ℝ] V)} (h1 : ∀ x ∈ A, ∀ z ∈ C, ⟪x, z⟫_ℝ = 0)
      (h2 : ∀ y ∈ B, ∀ z ∈ C, ⟪y, z⟫_ℝ = 0) : ∀ w ∈ A ⊔ B, ∀ z ∈ C, ⟪w, z⟫_ℝ = 0 :=
    fun _ hw z hz ↦ by
      rcases Submodule.mem_sup.mp hw with ⟨x, hx, y, hy, rfl⟩
      rw [inner_add_left, h1 x hx z hz, h2 y hy z hz, add_zero]
  rw [su3Comp6_def,
    finrank_sup_orth ι (hsup (hsup (orth 1 4 (by decide) le7r le27)
      (orth 2 4 (by decide) le7i le27)) (orth 3 4 (by decide) le14 le27)),
    finrank_sup_orth ι (hsup (orth 1 3 (by decide) le7r le14) (orth 2 3 (by decide) le7i le14)),
    finrank_sup_orth ι (orth 1 2 (by decide) le7r le7i), h7r, h7i, finrank_su3Comp6_14 ι hn, h27]

end SU3Branching

end Papers.arxiv_2610_26613
