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

public import Papers.arxiv_2606_08299.G2Decomposition
public import Papers.arxiv_2606_08299.G2Irreducibility
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Master Formula, $G_2$-Block Action, and Real Spectrum of $h$

Formalizes Sections 4.2 and 4.3 of Grigorian (arXiv:2606.08299):
- Lemma `lem:h-master` (`structureOp_master`, `structureOp_tensorOfEnd`, component forms),
- Lemma `lem:h-block-computation` (`structureOp_on_g2Rep1`, `structureOp_on_g2Rep14`,
  `structureOp_on_g2Rep27`, `structureOp_on_g2Rep7`, `g2SevenBlockMatrix`,
  `g2CommutantEquiv_structureOp`),
- Theorem `thm:real-spectrum` (`realSpectrum_structureOp` and exact eigenspaces and
  multiplicities `1, 14, 27, 7, 7`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_08299

open Module TauCeti TauCeti.CayleyDickson TauCeti.DivisionOctonionReal SpecialHolonomy
open scoped InnerProductSpace TensorProduct

section RealSpectrum

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem fdV_rs (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) : FiniteDimensional ℝ V :=
  iso.symm.toLinearEquiv.finiteDimensional

private theorem inner_one_one_oct_rs : ⟪(1 : DivisionOctonionReal), 1⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_one, one_pow]

/-- `crossEnd iso` is injective since `crossContract iso (crossEnd iso u) = 6 • u`. -/
theorem crossEnd_injective (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    Function.Injective (crossEnd iso) := fun u v h ↦ by
  have h6 : (6 : ℝ) • u = (6 : ℝ) • v := by
    rw [← crossContract_crossEnd iso u, ← crossContract_crossEnd iso v, h]
  exact smul_right_injective V (by norm_num : (6 : ℝ) ≠ 0) h6

private theorem inner_tensorOfEnd_one_tmul (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (A : V →ₗ[ℝ] V) (y : V) :
    ⟪tensorOfEnd iso A, (1 : DivisionOctonionReal) ⊗ₜ[ℝ] y⟫_ℝ = 0 := by
  rw [← tensorOfReal_def, real_inner_comm]
  exact inner_tensorOfReal_tensorOfEnd_eq_zero iso y A

private theorem inner_tensorOfEnd_imag_tmul (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (A : V →ₗ[ℝ] V)
    (x y : V) :
    ⟪tensorOfEnd iso A, (iso x).1 ⊗ₜ[ℝ] y⟫_ℝ = ⟪A x, y⟫_ℝ := by
  let e := fanoBasis.map iso.symm
  rw [tensorOfEnd_def, sum_inner]
  have hterm (i : Fin 7) :
      ⟪(iso (e i)).1 ⊗ₜ[ℝ] A (e i), (iso x).1 ⊗ₜ[ℝ] y⟫_ℝ =
        ⟪⟪e i, x⟫_ℝ • A (e i), y⟫_ℝ := by
    rw [TensorProduct.inner_tmul, ← Submodule.coe_inner, iso.inner_map_map, real_inner_smul_left]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← sum_inner]
  congr 1
  conv_rhs => rw [← e.sum_repr' x]
  simp only [map_sum, map_smul]

private theorem inner_tensorOfReal_one_tmul (v y : V) :
    ⟪tensorOfReal v, (1 : DivisionOctonionReal) ⊗ₜ[ℝ] y⟫_ℝ = ⟪v, y⟫_ℝ := by
  rw [← tensorOfReal_def, inner_tensorOfReal_tensorOfReal]

private theorem inner_tensorOfReal_imag_tmul (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (v x y : V) :
    ⟪tensorOfReal v, (iso x).1 ⊗ₜ[ℝ] y⟫_ℝ = 0 := by
  rw [tensorOfReal_def, TensorProduct.inner_tmul,
    one_inner_of_mem_imaginary (iso x).2, zero_mul]

private theorem ext_inner_octW (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {w₁ w₂ : octW V}
    (hre : ∀ y : V, ⟪w₁, (1 : DivisionOctonionReal) ⊗ₜ[ℝ] y⟫_ℝ =
      ⟪w₂, (1 : DivisionOctonionReal) ⊗ₜ[ℝ] y⟫_ℝ)
    (him : ∀ x y : V, ⟪w₁, (iso x).1 ⊗ₜ[ℝ] y⟫_ℝ = ⟪w₂, (iso x).1 ⊗ₜ[ℝ] y⟫_ℝ) :
    w₁ = w₂ := by
  refine ext_inner_right ℝ fun z ↦ z.inductionOn (fun a y ↦ ?_)
    (fun z₁ z₂ h₁ h₂ ↦ by simp only [inner_add_right, h₁, h₂])
  have ha : a = a.fst.re • (1 : DivisionOctonionReal) + (iso (iso.symm (octImagPart a))).1 := by
    rw [iso.apply_symm_apply]; simp
  rw [ha, TensorProduct.add_tmul, ← TensorProduct.smul_tmul', inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, hre y, him (iso.symm (octImagPart a)) y]

private theorem inner_imag_mul_imag_mul_one (a b c : imaginary ℝ) :
    ⟪(a.1 * b.1) * c.1, (1 : DivisionOctonionReal)⟫_ℝ =
      ⟪imaginaryCross c b, a⟫_ℝ := by
  rw [mul_eq_neg_inner_smul_one_add_cross a.2 b.2, add_mul, neg_smul, neg_mul, smul_mul_assoc,
    one_mul, inner_add_left, inner_neg_left, real_inner_smul_left,
    real_inner_comm (1 : DivisionOctonionReal) c.1, one_inner_of_mem_imaginary c.2,
    mul_zero, neg_zero, zero_add, ← coe_imaginaryCross,
    mul_eq_neg_inner_smul_one_add_cross (imaginaryCross a b).2 c.2,
    inner_add_left, neg_smul, inner_neg_left, real_inner_smul_left, inner_one_one_oct_rs, mul_one,
    ← coe_imaginaryCross, real_inner_comm (1 : DivisionOctonionReal),
    one_inner_of_mem_imaginary (imaginaryCross (imaginaryCross a b) c).2, add_zero,
    ← Submodule.coe_inner, ← inner_imaginaryCross_rotate a b c, imaginaryCross_swap b c,
    inner_neg_left]

private theorem inner_imag_mul_imag_mul_imag (a b c x : imaginary ℝ) :
    ⟪(a.1 * b.1) * c.1, x.1⟫_ℝ =
      -⟪a, b⟫_ℝ * ⟪c, x⟫_ℝ + ⟪b, x⟫_ℝ * ⟪c, a⟫_ℝ - ⟪b, c⟫_ℝ * ⟪x, a⟫_ℝ +
        coassociativeForm x a c b := by
  rw [mul_eq_neg_inner_smul_one_add_cross a.2 b.2, add_mul, neg_smul, neg_mul, smul_mul_assoc,
    one_mul, inner_add_left, inner_neg_left, real_inner_smul_left, ← Submodule.coe_inner,
    ← Submodule.coe_inner, ← coe_imaginaryCross,
    mul_eq_neg_inner_smul_one_add_cross (imaginaryCross a b).2 c.2,
    inner_add_left, neg_smul, inner_neg_left, real_inner_smul_left,
    one_inner_of_mem_imaginary x.2, mul_zero, neg_zero, zero_add,
    ← coe_imaginaryCross, ← Submodule.coe_inner]
  have hrot : ⟪imaginaryCross (imaginaryCross a b) c, x⟫_ℝ =
      ⟪imaginaryCross a b, imaginaryCross c x⟫_ℝ := by
    rw [← inner_imaginaryCross_rotate (imaginaryCross a b) c x, real_inner_comm]
  have hperm : coassociativeForm a b c x = coassociativeForm x a c b := by
    rw [coassociativeForm_swap_last, coassociativeForm_swap_middle, coassociativeForm_swap_first,
      coassociativeForm_swap_last]; ring
  rw [hrot, inner_imaginaryCross_imaginaryCross, hperm, real_inner_comm a c, real_inner_comm a x]
  ring

/-- Action of $h$ on an imaginary tensor $\mathrm{tensorOfEnd}(A)$ (the $w$-part of
Lemma `lem:h-master`). -/
theorem structureOp_tensorOfEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (A : V →ₗ[ℝ] V) :
    have : FiniteDimensional ℝ V := iso.symm.toLinearEquiv.finiteDimensional
    structureOp iso (tensorOfEnd iso A) =
      tensorOfReal (crossContract iso A) +
        tensorOfEnd iso (-A + LinearMap.adjoint A - LinearMap.trace ℝ V A • LinearMap.id +
          psiContract iso A) := by
  let _ := fdV_rs iso
  let e := fanoBasis.map iso.symm
  refine ext_inner_octW iso (fun y ↦ ?_) (fun x y ↦ ?_)
  · rw [inner_add_left, inner_tensorOfReal_one_tmul, inner_tensorOfEnd_one_tmul, add_zero,
      tensorOfEnd_def, map_sum, sum_inner, crossContract_def, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_structureOp_tmul, inner_imag_mul_imag_mul_one, crossEnd_apply,
      ← iso.inner_map_map, iso.apply_symm_apply]
  · rw [inner_add_left, inner_tensorOfReal_imag_tmul, zero_add, inner_tensorOfEnd_imag_tmul,
      LinearMap.add_apply, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.smul_apply, LinearMap.id_apply, inner_add_left, inner_sub_left, inner_add_left,
      inner_neg_left, real_inner_smul_left, LinearMap.adjoint_inner_left,
      LinearMap.trace_eq_sum_inner A e, inner_psiContract_eq_sum iso e,
      tensorOfEnd_def, map_sum, sum_inner]
    have hterm (i : Fin 7) :
        ⟪structureOp iso ((iso (e i)).1 ⊗ₜ[ℝ] A (e i)), (iso x).1 ⊗ₜ[ℝ] y⟫_ℝ =
          -(⟪e i, x⟫_ℝ * ⟪A (e i), y⟫_ℝ) + ⟪A (e i), x⟫_ℝ * ⟪e i, y⟫_ℝ -
            ⟪e i, A (e i)⟫_ℝ * ⟪x, y⟫_ℝ +
            coassociativeForm (iso x) (iso y) (iso (e i)) (iso (A (e i))) := by
      rw [inner_structureOp_tmul, inner_imag_mul_imag_mul_imag, iso.inner_map_map,
        iso.inner_map_map, iso.inner_map_map, iso.inner_map_map, iso.inner_map_map,
        iso.inner_map_map, real_inner_comm (A (e i)) (e i), real_inner_comm y (A (e i))]
      ring
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, ← Finset.sum_mul]
    have hs1 : ∑ i : Fin 7, ⟪e i, x⟫_ℝ * ⟪A (e i), y⟫_ℝ = ⟪A x, y⟫_ℝ := by
      conv_rhs => rw [← e.sum_repr' x]
      simp_rw [map_sum, map_smul, sum_inner, real_inner_smul_left]
    have hs2 : ∑ i : Fin 7, ⟪A (e i), x⟫_ℝ * ⟪e i, y⟫_ℝ = ⟪x, A y⟫_ℝ := by
      conv_rhs => rw [← e.sum_repr' y]
      simp_rw [map_sum, map_smul, inner_sum, real_inner_smul_right, real_inner_comm x (A (e _)),
        mul_comm (⟪e _, y⟫_ℝ)]
    rw [hs1, hs2]

/-- **Lemma `lem:h-master`** (`eq:h-master`): master formula for $h(\hat w)$ in terms of
$v = \mathrm{re}(\hat w)$ and $w = A_{\mathrm{im}}(\hat w)$. -/
theorem structureOp_master (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (w : octW V) :
    have : FiniteDimensional ℝ V := iso.symm.toLinearEquiv.finiteDimensional
    let v := realPart V w
    let A := imagEndPart iso w
    structureOp iso w =
      tensorOfReal (-v + crossContract iso A) +
        tensorOfEnd iso (crossEnd iso v - A + LinearMap.adjoint A -
          LinearMap.trace ℝ V A • LinearMap.id + psiContract iso A) := by
  let _ := fdV_rs iso
  dsimp only
  conv_lhs => rw [eq_tensorOfReal_add_tensorOfEnd iso w]
  rw [map_add, structureOp_tensorOfReal, structureOp_tensorOfEnd iso (imagEndPart iso w)]
  simp only [tensorOfReal_add, tensorOfReal_neg, tensorOfEnd_add, tensorOfEnd_sub, tensorOfEnd_neg]
  abel

/-- Real part of **Lemma `lem:h-master`** (`eq:h-master-real`):
$(h(\hat w))^{\mathrm{re}} = -v + \varphi\lrcorner w$. -/
theorem realPart_structureOp (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (w : octW V) :
    realPart V (structureOp iso w) =
      -realPart V w + crossContract iso (imagEndPart iso w) := by
  let _ := fdV_rs iso
  rw [structureOp_master iso w, map_add, realPart_tensorOfReal, realPart_tensorOfEnd, add_zero]

/-- Imaginary endomorphism part of **Lemma `lem:h-master`** (`eq:h-master-imag`):
$(h(\hat w))^{\mathrm{im}} = J_v - w + w^* - \mathrm{tr}(w)\,\mathrm{id} + \psi\lrcorner w$. -/
theorem imagEndPart_structureOp (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (w : octW V) :
    have : FiniteDimensional ℝ V := iso.symm.toLinearEquiv.finiteDimensional
    imagEndPart iso (structureOp iso w) =
      crossEnd iso (realPart V w) - imagEndPart iso w + LinearMap.adjoint (imagEndPart iso w) -
        LinearMap.trace ℝ V (imagEndPart iso w) • LinearMap.id +
        psiContract iso (imagEndPart iso w) := by
  let _ := fdV_rs iso
  rw [structureOp_master iso w, map_add, imagEndPart_tensorOfReal, imagEndPart_tensorOfEnd,
    zero_add]

/-- Componentwise real part of **Lemma `lem:h-master`** (`eq:h-master-real`) in any finite
orthonormal basis `f` of `V`. -/
theorem inner_realPart_structureOp_of_basis (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {ι : Type*} [Fintype ι]
    (f : OrthonormalBasis ι ℝ V) (w : octW V) (p : ι) :
    ⟪realPart V (structureOp iso w), f p⟫_ℝ =
      -⟪realPart V w, f p⟫_ℝ +
        ∑ i : ι, ∑ j : ι,
          associativeForm (iso (f i)).1 (iso (f j)).1 (iso (f p)).1 *
            ⟪imagEndPart iso w (f i), f j⟫_ℝ := by
  rw [realPart_structureOp, inner_add_left, inner_neg_left,
    crossContract_eq_sum_of_basis iso f, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => rw [← f.sum_repr' (imagEndPart iso w (f i))]
  simp_rw [map_sum, map_smul, sum_inner, real_inner_smul_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm, real_inner_comm (f j), crossEnd_apply, ← iso.inner_map_map, iso.apply_symm_apply,
    inner_eq_imaginaryForm, coe_imaginaryCross, ← associativeForm_apply]

/-- Componentwise imaginary part of **Lemma `lem:h-master`** (`eq:h-master-imag`) in any finite
orthonormal basis `f` of `V`. -/
theorem inner_imagEndPart_structureOp_of_basis (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {ι : Type*} [Fintype ι]
    (f : OrthonormalBasis ι ℝ V) (w : octW V) (i q : ι) :
    ⟪imagEndPart iso (structureOp iso w) (f i), f q⟫_ℝ =
      ∑ j : ι, associativeForm (iso (f i)).1 (iso (f q)).1 (iso (f j)).1 *
          ⟪realPart V w, f j⟫_ℝ -
        ⟪imagEndPart iso w (f i), f q⟫_ℝ +
        ⟪imagEndPart iso w (f q), f i⟫_ℝ -
        ⟪f i, f q⟫_ℝ * (∑ p : ι, ⟪imagEndPart iso w (f p), f p⟫_ℝ) +
        ∑ l : ι, ∑ j : ι,
          coassociativeForm (iso (f i)) (iso (f q)) (iso (f l)) (iso (f j)) *
            ⟪imagEndPart iso w (f l), f j⟫_ℝ := by
  let _ := fdV_rs iso
  rw [imagEndPart_structureOp iso w]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    inner_add_left, inner_sub_left, real_inner_smul_left, LinearMap.adjoint_inner_left,
    real_inner_comm (f i) (imagEndPart iso w (f q)), LinearMap.trace_eq_sum_inner _ f,
    inner_psiContract_eq_sum iso f]
  have h1 : ⟪crossEnd iso (realPart V w) (f i), f q⟫_ℝ =
      ∑ j : ι, associativeForm (iso (f i)).1 (iso (f q)).1 (iso (f j)).1 *
        ⟪realPart V w, f j⟫_ℝ := by
    conv_lhs => rw [← f.sum_repr' (realPart V w)]
    simp_rw [← crossEndLM_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      sum_inner, real_inner_smul_left, crossEndLM_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm, real_inner_comm (f j), crossEnd_apply, ← iso.inner_map_map, iso.apply_symm_apply,
      inner_eq_imaginaryForm, coe_imaginaryCross, ← associativeForm_apply, associativeForm_rotate,
      associativeForm_rotate]
  have h2 : ∑ l : ι, coassociativeForm (iso (f i)) (iso (f q)) (iso (f l))
        (iso (imagEndPart iso w (f l))) =
      ∑ l : ι, ∑ j : ι, coassociativeForm (iso (f i)) (iso (f q)) (iso (f l)) (iso (f j)) *
        ⟪imagEndPart iso w (f l), f j⟫_ℝ := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    conv_lhs => rw [← f.sum_repr' (imagEndPart iso w (f l))]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm, real_inner_comm (f j)]
  rw [h1, h2, mul_comm (∑ p : ι, ⟪f p, imagEndPart iso w (f p)⟫_ℝ)]
  have htr : ∑ p : ι, ⟪f p, imagEndPart iso w (f p)⟫_ℝ =
      ∑ p : ι, ⟪imagEndPart iso w (f p), f p⟫_ℝ :=
    Finset.sum_congr rfl fun p _ ↦ real_inner_comm _ _
  rw [htr]

/-! ### Block computation on irreducible $G_2$-summands (Lemma `lem:h-block-computation`) -/

/-- The $2 \times 2$ matrix of $h$ on $\mathbf{7}_{\mathrm{re}} \oplus \mathbf{7}_{\mathrm{im}}$
(`eq:h-seven-block-matrix`). -/
def g2SevenBlockMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 6; 1, 2]

theorem g2SevenBlockMatrix_def : g2SevenBlockMatrix = !![-1, 6; 1, 2] := by
  simp only [g2SevenBlockMatrix]

/-- **Lemma `lem:h-block-computation` (1)**: $h$ acts on $\mathbf{1}$ by $-7$. -/
theorem structureOp_on_g2Rep1 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {w : octW V} (hw : w ∈ g2Rep1 iso) :
    structureOp iso w = (-7 : ℝ) • w := by
  let _ := fdV_rs iso
  obtain ⟨c, rfl⟩ := (mem_g2Rep1_iff iso).mp hw
  rw [map_smul, structureOp_tensorOfEnd iso LinearMap.id, crossContract_id, tensorOfReal_zero,
    zero_add, LinearMap.IsSymmetric.id.adjoint_eq, LinearMap.trace_id, finrank_eq_seven iso,
    psiContract_id, neg_add_cancel, zero_sub, add_zero, tensorOfEnd_neg, tensorOfEnd_smul]
  simp only [Nat.cast_ofNat]
  module

/-- **Lemma `lem:h-block-computation` (2)**: $h$ acts on $\mathbf{14}$ by $-4$. -/
theorem structureOp_on_g2Rep14 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {w : octW V} (hw : w ∈ g2Rep14 iso) :
    structureOp iso w = (-4 : ℝ) • w := by
  let _ := fdV_rs iso
  obtain ⟨A, hA, rfl⟩ := (mem_g2Rep14_iff iso).mp hw
  obtain ⟨hskew, hcc⟩ := (mem_g2SubalgebraEnd_iff iso).mp hA
  have hadj : LinearMap.adjoint A = -A :=
    ((LinearMap.eq_adjoint_iff (-A) A).mpr fun x y ↦ by
      rw [LinearMap.neg_apply, inner_neg_left, mem_skewEnd_iff.mp hskew x y, neg_neg,
        real_inner_comm]).symm
  have htr : LinearMap.trace ℝ V A = 0 := by
    rw [LinearMap.trace_eq_sum_inner A (fanoBasis.map iso.symm)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h0 := mem_skewEnd_iff.mp hskew (fanoBasis.map iso.symm i) (fanoBasis.map iso.symm i)
    linarith [real_inner_comm (A (fanoBasis.map iso.symm i)) (fanoBasis.map iso.symm i)]
  have hpsi : psiContract iso A = (-2 : ℝ) • A := by
    have hb := crossEnd_crossContract iso A
    dsimp only at hb
    rw [hcc, crossEnd_zero_left, hadj, sub_neg_eq_add] at hb
    ext v; have hv := LinearMap.congr_fun hb v
    simp only [LinearMap.zero_apply, LinearMap.add_apply, LinearMap.smul_apply] at hv ⊢
    linear_combination (norm := module) -hv
  rw [structureOp_tensorOfEnd iso A, hcc, tensorOfReal_zero, zero_add, hadj, htr, zero_smul,
    sub_zero, hpsi, ← tensorOfEnd_smul]
  congr 1; ext v; simp; module

/-- **Lemma `lem:h-block-computation` (3)**: $h$ acts on $\mathbf{27}$ by $0$. -/
theorem structureOp_on_g2Rep27 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {w : octW V} (hw : w ∈ g2Rep27 iso) :
    structureOp iso w = 0 := by
  let _ := fdV_rs iso
  obtain ⟨A, hA, rfl⟩ := (mem_g2Rep27_iff iso).mp hw
  obtain ⟨hsym, htr⟩ := mem_symmTracelessEnd_iff.mp hA
  rw [structureOp_tensorOfEnd iso A, crossContract_of_isSymmetric iso hsym, tensorOfReal_zero,
    zero_add, hsym.adjoint_eq, htr, zero_smul, sub_zero, neg_add_cancel,
    psiContract_of_isSymmetric iso hsym, zero_add, tensorOfEnd_zero]

/-- Action of $h$ on $\mathbf{7}_{\mathrm{im}}$:
$h(\mathrm{tensorOfEnd}(J_u)) = 6(1 \otimes u) + 2\,\mathrm{tensorOfEnd}(J_u)$. -/
theorem structureOp_crossEnd (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (u : V) :
    structureOp iso (tensorOfEnd iso (crossEnd iso u)) =
      (6 : ℝ) • tensorOfReal u + (2 : ℝ) • tensorOfEnd iso (crossEnd iso u) := by
  let _ := fdV_rs iso
  have hadj : LinearMap.adjoint (crossEnd iso u) = -crossEnd iso u :=
    ((LinearMap.eq_adjoint_iff (-crossEnd iso u) (crossEnd iso u)).mpr fun x y ↦ by
      rw [LinearMap.neg_apply, inner_neg_left, inner_crossEnd_skew, neg_neg,
        real_inner_comm]).symm
  have htr : LinearMap.trace ℝ V (crossEnd iso u) = 0 := by
    rw [LinearMap.trace_eq_sum_inner (crossEnd iso u) (fanoBasis.map iso.symm)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h0 := inner_crossEnd_skew iso u (fanoBasis.map iso.symm i) (fanoBasis.map iso.symm i)
    linarith [real_inner_comm (crossEnd iso u (fanoBasis.map iso.symm i))
      (fanoBasis.map iso.symm i)]
  rw [structureOp_tensorOfEnd iso (crossEnd iso u), crossContract_crossEnd, tensorOfReal_smul,
    hadj, htr, zero_smul, sub_zero, psiContract_crossEnd, ← tensorOfEnd_smul]
  congr 2; ext v; simp; module

/-- **Lemma `lem:h-block-computation` (4)**: $h$ acts on $\mathbf{7} \oplus \mathbf{7}$ by
`g2SevenBlockMatrix = !![-1, 6; 1, 2]`. -/
theorem structureOp_on_g2Rep7 (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (v u : V) :
    structureOp iso (tensorOfReal v + tensorOfEnd iso (crossEnd iso u)) =
      tensorOfReal (-v + (6 : ℝ) • u) +
        tensorOfEnd iso (crossEnd iso (v + (2 : ℝ) • u)) := by
  rw [map_add, structureOp_tensorOfReal, structureOp_crossEnd, tensorOfReal_add, tensorOfReal_neg,
    tensorOfReal_smul, crossEnd_add_left, crossEnd_smul_left, tensorOfEnd_add, tensorOfEnd_smul]
  abel

/-- `structureOp iso` belongs to the $G_2$-commutant algebra `g2Commutant iso`. -/
theorem structureOp_mem_g2Commutant (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    structureOp iso ∈ g2Commutant iso :=
  (g2Commutant_mem_iff iso).mpr ((isG2Equivariant_iff_forall_apply iso _).mpr fun g w ↦
    LinearMap.congr_fun (structureOp_comm_diagAction iso g) w)

/-- Coordinates of $h$ under the Schur commutant equivalence `g2CommutantEquiv`. -/
theorem g2CommutantEquiv_structureOp (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    g2CommutantEquiv iso ⟨structureOp iso, structureOp_mem_g2Commutant iso⟩ =
      (-7, g2SevenBlockMatrix, -4, 0) := by
  refine (g2CommutantEquiv iso).symm.injective ?_
  rw [AlgEquiv.symm_apply_apply]
  refine Subtype.ext (LinearMap.ext fun w ↦ ?_)
  conv_lhs => rw [eq_sum_g2Proj iso w]
  conv_rhs => rw [eq_sum_g2Proj iso w]
  have h1 : proj1Coeff iso w • tensorOfEnd iso LinearMap.id ∈ g2Rep1 iso :=
    (mem_g2Rep1_iff iso).mpr ⟨proj1Coeff iso w, rfl⟩
  have h14 : tensorOfEnd iso (proj14End iso w).1 ∈ g2Rep14 iso :=
    (mem_g2Rep14_iff iso).mpr ⟨(proj14End iso w).1, (proj14End iso w).2, rfl⟩
  have h27 : tensorOfEnd iso (proj27End iso w).1 ∈ g2Rep27 iso :=
    (mem_g2Rep27_iff iso).mpr ⟨(proj27End iso w).1, (proj27End iso w).2, rfl⟩
  simp only [map_add, structureOp_on_g2Rep1 iso h1, structureOp_tensorOfReal,
    structureOp_crossEnd, structureOp_on_g2Rep14 iso h14, structureOp_on_g2Rep27 iso h27,
    coe_g2CommutantEquiv_symm_apply_g2Rep1 iso _ h1,
    coe_g2CommutantEquiv_symm_apply_tensorOfReal iso,
    coe_g2CommutantEquiv_symm_apply_crossEnd iso,
    coe_g2CommutantEquiv_symm_apply_g2Rep14 iso _ h14,
    coe_g2CommutantEquiv_symm_apply_g2Rep27 iso _ h27,
    g2SevenBlockMatrix_def, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_smul]
  module

/-! ### Real eigenvalues, eigenspaces, and multiplicities (Theorem `thm:real-spectrum`) -/

/-- The smaller real eigenvalue $\mu_- = \frac{1 - \sqrt{33}}{2}$ from the
$\mathbf{7} \oplus \mathbf{7}$ block. -/
def realEigMinus : ℝ := (1 - Real.sqrt 33) / 2

/-- The larger real eigenvalue $\mu_+ = \frac{1 + \sqrt{33}}{2}$ from the
$\mathbf{7} \oplus \mathbf{7}$ block. -/
def realEigPlus : ℝ := (1 + Real.sqrt 33) / 2

theorem realEigMinus_def : realEigMinus = (1 - Real.sqrt 33) / 2 := by simp only [realEigMinus]

theorem realEigPlus_def : realEigPlus = (1 + Real.sqrt 33) / 2 := by simp only [realEigPlus]

theorem det_g2SevenBlockMatrix_sub_smul (μ : ℝ) :
    (g2SevenBlockMatrix - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = μ ^ 2 - μ - 8 := by
  simp only [g2SevenBlockMatrix_def, Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num; ring

theorem realEig_quad_iff (μ : ℝ) :
    μ ^ 2 - μ - 8 = 0 ↔ μ = realEigMinus ∨ μ = realEigPlus := by
  have hsq : Real.sqrt 33 ^ 2 = 33 := Real.sq_sqrt (by norm_num)
  constructor
  · intro h
    have h1 : (2 * μ - 1) ^ 2 = Real.sqrt 33 ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with hpos | hneg
    · right; rw [realEigPlus_def]; linarith
    · left; rw [realEigMinus_def]; linarith
  · rintro (rfl | rfl)
    · rw [realEigMinus_def]; nlinarith
    · rw [realEigPlus_def]; nlinarith

private theorem sqrt_33_bounds : (5 : ℝ) < Real.sqrt 33 ∧ Real.sqrt 33 < 6 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private theorem realEigMinus_bounds : (-5 / 2 : ℝ) < realEigMinus ∧ realEigMinus < -2 := by
  rw [realEigMinus_def]; constructor <;> linarith [sqrt_33_bounds]

private theorem realEigPlus_bounds : (3 : ℝ) < realEigPlus ∧ realEigPlus < 7 / 2 := by
  rw [realEigPlus_def]; constructor <;> linarith [sqrt_33_bounds]

private theorem eq_zero_of_sum_g2Five (iso : V ≃ₗᵢ[ℝ] imaginary ℝ)
    {w1 w7r w7i w14 w27 : octW V}
    (h1 : w1 ∈ g2Rep1 iso) (h7r : w7r ∈ g2Rep7Real V) (h7i : w7i ∈ g2Rep7Imag iso)
    (h14 : w14 ∈ g2Rep14 iso) (h27 : w27 ∈ g2Rep27 iso)
    (hsum : w1 + w7r + w7i + w14 + w27 = 0) :
    w1 = 0 ∧ w7r = 0 ∧ w7i = 0 ∧ w14 = 0 ∧ w27 = 0 := by
  have hi {x y : octW V} {S T : Submodule ℝ (octW V)} (hST : S ⟂ T) (hx : x ∈ S) (hy : y ∈ T) :
      ⟪x, y⟫_ℝ = 0 := Submodule.isOrtho_iff_inner_eq.mp hST x hx y hy
  have hz (w : octW V) (h : ⟪w, w⟫_ℝ = 0) : w = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp h
  have hs (z : octW V) : ⟪w1, z⟫_ℝ + ⟪w7r, z⟫_ℝ + ⟪w7i, z⟫_ℝ + ⟪w14, z⟫_ℝ + ⟪w27, z⟫_ℝ = 0 := by
    have := congrArg (fun u ↦ ⟪u, z⟫_ℝ) hsum
    simpa only [inner_add_left, inner_zero_left] using this
  refine ⟨hz w1 ?_, hz w7r ?_, hz w7i ?_, hz w14 ?_, hz w27 ?_⟩
  · have := hs w1
    rw [hi (isOrtho_g2Rep7Real_g2Rep1 iso) h7r h1,
      hi (isOrtho_g2Rep1_g2Rep7Imag iso).symm h7i h1,
      hi (isOrtho_g2Rep1_g2Rep14 iso).symm h14 h1,
      hi (isOrtho_g2Rep1_g2Rep27 iso).symm h27 h1] at this; linarith
  · have := hs w7r
    rw [hi (isOrtho_g2Rep7Real_g2Rep1 iso).symm h1 h7r,
      hi (isOrtho_g2Rep7Real_g2Rep7Imag iso).symm h7i h7r,
      hi (isOrtho_g2Rep7Real_g2Rep14 iso).symm h14 h7r,
      hi (isOrtho_g2Rep7Real_g2Rep27 iso).symm h27 h7r] at this; linarith
  · have := hs w7i
    rw [hi (isOrtho_g2Rep1_g2Rep7Imag iso) h1 h7i,
      hi (isOrtho_g2Rep7Real_g2Rep7Imag iso) h7r h7i,
      hi (isOrtho_g2Rep7Imag_g2Rep14 iso).symm h14 h7i,
      hi (isOrtho_g2Rep7Imag_g2Rep27 iso).symm h27 h7i] at this; linarith
  · have := hs w14
    rw [hi (isOrtho_g2Rep1_g2Rep14 iso) h1 h14,
      hi (isOrtho_g2Rep7Real_g2Rep14 iso) h7r h14,
      hi (isOrtho_g2Rep7Imag_g2Rep14 iso) h7i h14,
      hi (isOrtho_g2Rep14_g2Rep27 iso).symm h27 h14] at this; linarith
  · have := hs w27
    rw [hi (isOrtho_g2Rep1_g2Rep27 iso) h1 h27,
      hi (isOrtho_g2Rep7Real_g2Rep27 iso) h7r h27,
      hi (isOrtho_g2Rep7Imag_g2Rep27 iso) h7i h27,
      hi (isOrtho_g2Rep14_g2Rep27 iso) h14 h27] at this; linarith

/-- Characterizes `h w = μ • w` on the five orthogonal $G_2$-components of `w`. -/
theorem structureOp_eq_smul_iff (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (μ : ℝ) (w : octW V) :
    structureOp iso w = μ • w ↔
      (-7 - μ) * proj1Coeff iso w = 0 ∧
      (-1 - μ) • realPart V w + (6 : ℝ) • proj7ImagVec iso w = 0 ∧
      realPart V w + (2 - μ) • proj7ImagVec iso w = 0 ∧
      (-4 - μ) • (proj14End iso w).1 = 0 ∧
      (-μ) • (proj27End iso w).1 = 0 := by
  have h1 : proj1Coeff iso w • tensorOfEnd iso LinearMap.id ∈ g2Rep1 iso :=
    (mem_g2Rep1_iff iso).mpr ⟨proj1Coeff iso w, rfl⟩
  have h14 : tensorOfEnd iso (proj14End iso w).1 ∈ g2Rep14 iso :=
    (mem_g2Rep14_iff iso).mpr ⟨(proj14End iso w).1, (proj14End iso w).2, rfl⟩
  have h27 : tensorOfEnd iso (proj27End iso w).1 ∈ g2Rep27 iso :=
    (mem_g2Rep27_iff iso).mpr ⟨(proj27End iso w).1, (proj27End iso w).2, rfl⟩
  have hsub : structureOp iso w - μ • w =
      ((-7 - μ) * proj1Coeff iso w) • tensorOfEnd iso LinearMap.id +
      tensorOfReal ((-1 - μ) • realPart V w + (6 : ℝ) • proj7ImagVec iso w) +
      tensorOfEnd iso (crossEnd iso (realPart V w + (2 - μ) • proj7ImagVec iso w)) +
      tensorOfEnd iso ((-4 - μ) • (proj14End iso w).1) +
      tensorOfEnd iso ((-μ) • (proj27End iso w).1) := by
    conv_lhs => rw [eq_sum_g2Proj iso w]
    simp only [map_add, structureOp_on_g2Rep1 iso h1, structureOp_tensorOfReal,
      structureOp_crossEnd, structureOp_on_g2Rep14 iso h14, structureOp_on_g2Rep27 iso h27,
      tensorOfReal_add, tensorOfReal_smul, crossEnd_add_left, crossEnd_smul_left,
      tensorOfEnd_add, tensorOfEnd_smul, smul_add, smul_smul]
    module
  rw [← sub_eq_zero, hsub]
  have hid0 : tensorOfEnd iso (LinearMap.id : V →ₗ[ℝ] V) ≠ 0 := fun h ↦ by
    have hid : (LinearMap.id : V →ₗ[ℝ] V) = 0 := tensorOfEnd_injective iso (by simpa using h)
    have hv := LinearMap.congr_fun hid (iso.symm (fanoBasis 0))
    have h0 := congrArg norm hv
    simp only [LinearMap.id_apply, LinearMap.zero_apply, norm_zero, iso.symm.norm_map,
      fanoBasis.orthonormal.1 0] at h0
    norm_num at h0
  constructor
  · intro h0
    obtain ⟨hw1, hw7r, hw7i, hw14, hw27⟩ := eq_zero_of_sum_g2Five iso
      ((mem_g2Rep1_iff iso).mpr ⟨_, rfl⟩)
      (mem_g2Rep7Real_iff.mpr ⟨_, rfl⟩)
      ((mem_g2Rep7Imag_iff iso).mpr ⟨_, rfl⟩)
      ((mem_g2Rep14_iff iso).mpr ⟨_, (g2SubalgebraEnd iso).smul_mem _ (proj14End iso w).2, rfl⟩)
      ((mem_g2Rep27_iff iso).mpr ⟨_, (symmTracelessEnd V).smul_mem _ (proj27End iso w).2, rfl⟩)
      h0
    exact ⟨(smul_eq_zero.mp hw1).resolve_right hid0,
      tensorOfReal_injective (by simpa using hw7r),
      crossEnd_injective iso (tensorOfEnd_injective iso (by simpa using hw7i)),
      tensorOfEnd_injective iso (by simpa using hw14),
      tensorOfEnd_injective iso (by simpa using hw27)⟩
  · rintro ⟨h0, h1', h2', h3', h4'⟩
    simp [h0, h1', h2', h3', h4']

private theorem g2Rep7_eig_zero_of_ne {μ : ℝ}
    (hquad : μ ^ 2 - μ - 8 ≠ 0) {v u : V}
    (h1 : (-1 - μ) • v + (6 : ℝ) • u = 0) (h2 : v + (2 - μ) • u = 0) :
    v = 0 ∧ u = 0 := by
  have hu0 : (μ ^ 2 - μ - 8) • u = 0 := by
    have := congrArg (fun x ↦ (1 + μ) • x + ((-1 - μ) • v + (6 : ℝ) • u)) h2
    simp only [h1, smul_zero, add_zero] at this
    calc (μ ^ 2 - μ - 8) • u
        = -((1 + μ) • (v + (2 - μ) • u) + ((-1 - μ) • v + (6 : ℝ) • u)) := by module
      _ = 0 := by rw [this, h1, add_zero, neg_zero]
  have hu : u = 0 := (smul_eq_zero.mp hu0).resolve_left hquad
  refine ⟨?_, hu⟩
  rw [hu, smul_zero, add_zero] at h2; exact h2

/-- Embedding of $V$ into the $\mu$-eigenspace of $h$ for $\mu = \mu_\pm$:
$v \mapsto (\mu - 2)(1 \otimes v) + \mathrm{tensorOfEnd}(J_v)$. -/
def realEig7Embed (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (μ : ℝ) : V →ₗ[ℝ] octW V :=
  (μ - 2) • tensorOfRealLM V + tensorOfEndLM iso ∘ₗ crossEndLM iso

@[simp] theorem realEig7Embed_apply (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (μ : ℝ) (v : V) :
    realEig7Embed iso μ v =
      (μ - 2) • tensorOfReal v + tensorOfEnd iso (crossEnd iso v) := by
  simp only [realEig7Embed, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    tensorOfRealLM_apply, crossEndLM_apply, tensorOfEndLM_apply]

theorem realEig7Embed_injective (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (μ : ℝ) :
    Function.Injective (realEig7Embed iso μ) :=
  (injective_iff_map_eq_zero _).mpr fun v hv ↦ by
    have h := congrArg (imagEndPart iso) hv
    simp only [realEig7Embed_apply, map_add, map_smul, imagEndPart_tensorOfReal, smul_zero,
      zero_add, imagEndPart_tensorOfEnd, map_zero] at h
    exact crossEnd_injective iso (by simpa using h)

/-- Eigenspace of $h$ for $\lambda = -7$ is $\mathbf{1}$. -/
theorem ker_structureOp_sub_neg_seven (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    LinearMap.ker (structureOp iso - (-7 : ℝ) • LinearMap.id) = g2Rep1 iso := by
  ext w
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero,
    structureOp_eq_smul_iff]
  constructor
  · rintro ⟨_, h1, h2, h14, h27⟩
    obtain ⟨hv, hu⟩ := g2Rep7_eig_zero_of_ne (by norm_num) h1 h2
    have h14' : (proj14End iso w).1 = 0 := (smul_eq_zero.mp h14).resolve_left (by norm_num)
    have h27' : (proj27End iso w).1 = 0 := (smul_eq_zero.mp h27).resolve_left (by norm_num)
    rw [eq_sum_g2Proj iso w, hv, hu, h14', h27']
    simp [(mem_g2Rep1_iff iso).mpr ⟨proj1Coeff iso w, rfl⟩]
  · intro hw
    rw [← structureOp_eq_smul_iff]
    exact structureOp_on_g2Rep1 iso hw

/-- Eigenspace of $h$ for $\lambda = -4$ is $\mathbf{14}$. -/
theorem ker_structureOp_sub_neg_four (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    LinearMap.ker (structureOp iso - (-4 : ℝ) • LinearMap.id) = g2Rep14 iso := by
  ext w
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero,
    structureOp_eq_smul_iff]
  constructor
  · rintro ⟨h1c, h1, h2, _, h27⟩
    obtain ⟨hv, hu⟩ := g2Rep7_eig_zero_of_ne (by norm_num) h1 h2
    have h1c' : proj1Coeff iso w = 0 := (mul_eq_zero.mp h1c).resolve_left (by norm_num)
    have h27' : (proj27End iso w).1 = 0 := (smul_eq_zero.mp h27).resolve_left (by norm_num)
    rw [eq_sum_g2Proj iso w, h1c', hv, hu, h27']
    simp [(mem_g2Rep14_iff iso).mpr ⟨(proj14End iso w).1, (proj14End iso w).2, rfl⟩]
  · intro hw
    rw [← structureOp_eq_smul_iff]
    exact structureOp_on_g2Rep14 iso hw

/-- Eigenspace of $h$ for $\lambda = 0$ is $\mathbf{27}$. -/
theorem ker_structureOp_zero (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    LinearMap.ker (structureOp iso - (0 : ℝ) • LinearMap.id) = g2Rep27 iso := by
  ext w
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero,
    structureOp_eq_smul_iff]
  constructor
  · rintro ⟨h1c, h1, h2, h14, _⟩
    obtain ⟨hv, hu⟩ := g2Rep7_eig_zero_of_ne (by norm_num) h1 h2
    have h1c' : proj1Coeff iso w = 0 := (mul_eq_zero.mp h1c).resolve_left (by norm_num)
    have h14' : (proj14End iso w).1 = 0 := (smul_eq_zero.mp h14).resolve_left (by norm_num)
    rw [eq_sum_g2Proj iso w, h1c', hv, hu, h14']
    simp [(mem_g2Rep27_iff iso).mpr ⟨(proj27End iso w).1, (proj27End iso w).2, rfl⟩]
  · intro hw
    rw [← structureOp_eq_smul_iff, zero_smul]
    exact structureOp_on_g2Rep27 iso hw

/-- Eigenspace of $h$ for $\mu = \mu_\pm$ (roots of $\mu^2 - \mu - 8 = 0$) is the range of
`realEig7Embed iso μ`, of dimension $7$. -/
theorem ker_structureOp_sub_of_quad (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {μ : ℝ}
    (hμ : μ ^ 2 - μ - 8 = 0) :
    LinearMap.ker (structureOp iso - μ • LinearMap.id) = LinearMap.range (realEig7Embed iso μ) := by
  have hne7 : -7 - μ ≠ 0 := fun h ↦ by nlinarith
  have hne4 : -4 - μ ≠ 0 := fun h ↦ by nlinarith
  have hne0 : -μ ≠ 0 := fun h ↦ by nlinarith
  ext w
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  constructor
  · intro hw
    rw [structureOp_eq_smul_iff] at hw
    obtain ⟨h1c, _, h2, h14, h27⟩ := hw
    have h1c' : proj1Coeff iso w = 0 := (mul_eq_zero.mp h1c).resolve_left hne7
    have h14' : (proj14End iso w).1 = 0 := (smul_eq_zero.mp h14).resolve_left hne4
    have h27' : (proj27End iso w).1 = 0 := (smul_eq_zero.mp h27).resolve_left hne0
    have hvu : realPart V w = (μ - 2) • proj7ImagVec iso w := by
      have : realPart V w + (2 - μ) • proj7ImagVec iso w = 0 := h2
      calc realPart V w = (realPart V w + (2 - μ) • proj7ImagVec iso w) +
            (μ - 2) • proj7ImagVec iso w := by module
        _ = (μ - 2) • proj7ImagVec iso w := by rw [this, zero_add]
    refine ⟨proj7ImagVec iso w, ?_⟩
    conv_rhs => rw [eq_sum_g2Proj iso w]
    rw [h1c', h14', h27', hvu]
    simp [realEig7Embed_apply, tensorOfReal_smul]
  · rintro ⟨v, rfl⟩
    rw [realEig7Embed_apply, ← tensorOfReal_smul, structureOp_on_g2Rep7]
    have hc : -((μ - 2) • v) + (6 : ℝ) • v = (μ * (μ - 2)) • v := by
      have hcoef : -(μ - 2) + 6 = μ * (μ - 2) := by linarith
      calc -((μ - 2) • v) + (6 : ℝ) • v = (-(μ - 2) + 6) • v := by module
        _ = (μ * (μ - 2)) • v := by rw [hcoef]
    have hd : (μ - 2) • v + (2 : ℝ) • v = μ • v := by module
    rw [hc, hd, tensorOfReal_smul, tensorOfReal_smul, crossEnd_smul_left, tensorOfEnd_smul,
      smul_add, smul_smul]

theorem finrank_ker_structureOp_neg_seven (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    Module.finrank ℝ (LinearMap.ker (structureOp iso - (-7 : ℝ) • LinearMap.id)) = 1 := by
  rw [ker_structureOp_sub_neg_seven, finrank_g2Rep1]

theorem finrank_ker_structureOp_neg_four (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    Module.finrank ℝ (LinearMap.ker (structureOp iso - (-4 : ℝ) • LinearMap.id)) = 14 := by
  rw [ker_structureOp_sub_neg_four, finrank_g2Rep14]

theorem finrank_ker_structureOp_zero (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    Module.finrank ℝ (LinearMap.ker (structureOp iso - (0 : ℝ) • LinearMap.id)) = 27 := by
  rw [ker_structureOp_zero, finrank_g2Rep27]

theorem finrank_ker_structureOp_of_quad (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) {μ : ℝ}
    (hμ : μ ^ 2 - μ - 8 = 0) :
    Module.finrank ℝ (LinearMap.ker (structureOp iso - μ • LinearMap.id)) = 7 := by
  let _ := fdV_rs iso
  rw [ker_structureOp_sub_of_quad iso hμ,
    LinearMap.finrank_range_of_inj (realEig7Embed_injective iso μ), finrank_eq_seven iso]

theorem finrank_ker_structureOp_realEigMinus (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    Module.finrank ℝ (LinearMap.ker (structureOp iso - realEigMinus • LinearMap.id)) = 7 :=
  finrank_ker_structureOp_of_quad iso ((realEig_quad_iff _).mpr (Or.inl rfl))

theorem finrank_ker_structureOp_realEigPlus (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    Module.finrank ℝ (LinearMap.ker (structureOp iso - realEigPlus • LinearMap.id)) = 7 :=
  finrank_ker_structureOp_of_quad iso ((realEig_quad_iff _).mpr (Or.inr rfl))

/-- **Theorem `thm:real-spectrum`** (`eq:real-spectrum-set`): the real spectrum of $h$ is
$\{-7, -4, 0, \frac{1 - \sqrt{33}}{2}, \frac{1 + \sqrt{33}}{2}\}$. -/
theorem realSpectrum_structureOp (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) :
    {μ : ℝ | LinearMap.ker (structureOp iso - μ • LinearMap.id) ≠ ⊥} =
      {-7, -4, 0, realEigMinus, realEigPlus} := by
  ext μ
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hne
    by_contra hnot
    push Not at hnot
    obtain ⟨h7, h4, h0, hm, hp⟩ := hnot
    have hq : μ ^ 2 - μ - 8 ≠ 0 := fun h ↦ by
      rcases (realEig_quad_iff μ).mp h with rfl | rfl
      · exact hm rfl
      · exact hp rfl
    apply hne
    rw [Submodule.eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero, structureOp_eq_smul_iff] at hw
    obtain ⟨hc1, h7a, h7b, h14, h27⟩ := hw
    obtain ⟨hv, hu⟩ := g2Rep7_eig_zero_of_ne hq h7a h7b
    have hc1' : proj1Coeff iso w = 0 := (mul_eq_zero.mp hc1).resolve_left fun h ↦ h7 (by linarith)
    have h14' : (proj14End iso w).1 = 0 :=
      (smul_eq_zero.mp h14).resolve_left fun h ↦ h4 (by linarith)
    have h27' : (proj27End iso w).1 = 0 :=
      (smul_eq_zero.mp h27).resolve_left fun h ↦ h0 (by linarith)
    rw [eq_sum_g2Proj iso w, hc1', hv, hu, h14', h27']
    simp
  · have ne_bot_of_finrank_pos {S : Submodule ℝ (octW V)} (h : 0 < Module.finrank ℝ S) :
        S ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at h; exact lt_irrefl 0 h
    rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ne_bot_of_finrank_pos (by rw [finrank_ker_structureOp_neg_seven]; omega)
    · exact ne_bot_of_finrank_pos (by rw [finrank_ker_structureOp_neg_four]; omega)
    · exact ne_bot_of_finrank_pos (by rw [finrank_ker_structureOp_zero]; omega)
    · exact ne_bot_of_finrank_pos (by rw [finrank_ker_structureOp_realEigMinus]; omega)
    · exact ne_bot_of_finrank_pos (by rw [finrank_ker_structureOp_realEigPlus]; omega)

/-- **Theorem `thm:real-spectrum`** phrased via `Module.End.HasEigenvalue`. -/
theorem hasEigenvalue_structureOp_iff (iso : V ≃ₗᵢ[ℝ] imaginary ℝ) (μ : ℝ) :
    Module.End.HasEigenvalue (structureOp iso) μ ↔
      μ = -7 ∨ μ = -4 ∨ μ = 0 ∨ μ = realEigMinus ∨ μ = realEigPlus := by
  have hmem := Set.ext_iff.mp (realSpectrum_structureOp iso) μ
  simpa only [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def, Module.End.one_eq_id,
    Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff] using hmem

end RealSpectrum

end Papers.arxiv_2606_08299

end
