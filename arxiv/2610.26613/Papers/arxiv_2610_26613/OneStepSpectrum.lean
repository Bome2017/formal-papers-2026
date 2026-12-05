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

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Papers.arxiv_2610_26613.Invariants
public import Papers.arxiv_2610_26613.SU3Decomposition

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Level-$1$ Slice Spectrum of the Octonionic Structure Operator

Complete characterization of the level-$1$ right spectrum of $h$ on every complex slice
$\mathbb{C}_{\hat{n}} = \mathbb{R} \oplus \mathbb{R}\hat{n}$ via the orthogonal
$\mathrm{SU}(3)_n$-isotypic decomposition
$W = \mathbf{1}^{\oplus 4} \oplus \mathbf{6}^{\oplus 4} \oplus \mathbf{8}^{\oplus 2}
\oplus \mathbf{12}$:

1. On $\mathbf{1}^{\oplus 4}$, $H_{n,Q} - \mu I$ has real $4 \times 4$ determinant
   $p_{\mathbf{1}}(\mu, Q)$ (`det_slicePencilSubComp1`), giving a right eigenvalue iff
   $p_{\mathbf{1}}(\mu, Q) = 0$.
2. On $\mathbf{8}^{\oplus 2}$, $H_{n,Q} - \mu I$ has real determinant
   $((\mu + 2)^2 + Q^2 - 4)^8$ (`det_slicePencilSubComp8`), giving a right eigenvalue iff
   $(\mu + 2)^2 + Q^2 = 4$.
3. For $Q \neq 0$, $H_{n,Q} - \mu I$ is injective on $\mathbf{12}$ and on $\mathbf{6}^{\oplus 4}$;
   on $\mathbf{6}^{\oplus 4}$ the complex $4 \times 4$ multiplicity matrix $M_{\mathbf{6}}(\mu, Q)$
   has determinant $p_{\mathbf{6}}(\mu, Q)$ satisfying
   $|p_{\mathbf{6}}(\mu, Q)|^2 = E_8(\mu, Q^2) > 0$.
4. The full slice locus is
   $\mathcal{L} = \{p_{\mathbf{1}} = 0\} \cup \{(\mu + 2)^2 + Q^2 = 4\}$, whose real slice
   $Q = 0$ is precisely $\mathrm{Spec}_{\mathbb{R}}(h)$.

All results are proved under standard Lean axioms.

## Source correspondence

* `sections/02-one-step-spectrum.tex` (`arXiv:2610.26613v1`):
  `prop:level1-spectrum` (parts 1--4), `eq:p1`, `eq:circle`, `eq:slice-locus`.
* `sections/04-determinant-and-locus.tex` (`arXiv:2610.26613v1`):
  `rem:one-step-specialization` ($p_{\mathbf{6}}$ and
  $E_8(a_0, x) = |p_{\mathbf{6}}(a_0, \sqrt{x})|^2$).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix Kronecker TensorProduct
open TauCeti DivisionOctonionReal

namespace Papers.arxiv_2610_26613

local notation "𝕆" => DivisionOctonionReal
local notation "Im𝕆" => Subtype (fun x : 𝕆 ↦ x ∈ (CayleyDickson.imaginary ℝ : Submodule ℝ 𝕆))

section OneStepBlocks

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ι : V ≃ₗᵢ[ℝ] Im𝕆)

/-! ### Shifted slice pencil $H_{n,Q} - \mu I$ and $\mathrm{SU}(3)_n$-block invariance -/

/-- Shifted level-$1$ slice pencil $H_{n,Q} - \mu I$ on $W = \mathbb{O} \otimes_{\mathbb{R}} V$. -/
noncomputable def slicePencilSub (n : V) (μ Q : ℝ) : Module.End ℝ (𝕆 ⊗[ℝ] V) :=
  slicePencil ι n Q - μ • LinearMap.id

/-- Defining formula for `slicePencilSub`. -/
theorem slicePencilSub_def (n : V) (μ Q : ℝ) :
    slicePencilSub ι n μ Q = slicePencil ι n Q - μ • LinearMap.id := (rfl)

/-- Pointwise evaluation of `slicePencilSub`. -/
@[simp, grind =] theorem slicePencilSub_apply (n : V) (μ Q : ℝ) (w : 𝕆 ⊗[ℝ] V) :
    slicePencilSub ι n μ Q w = slicePencil ι n Q w - μ • w := (rfl)

/-- `su3Comp1 ι n` is invariant under $H_{n,Q} - \mu I$. -/
theorem slicePencilSub_mem_su3Comp1 {n : V} (hn : ‖n‖ = 1) (μ Q : ℝ) {w : 𝕆 ⊗[ℝ] V}
    (hw : w ∈ su3Comp1 ι n) : slicePencilSub ι n μ Q w ∈ su3Comp1 ι n :=
  Submodule.sub_mem _ (slicePencil_mem_su3Comp1 ι hn Q hw) (Submodule.smul_mem _ _ hw)

/-- `su3Comp6 ι n` is invariant under $H_{n,Q} - \mu I$. -/
theorem slicePencilSub_mem_su3Comp6 {n : V} (hn : ‖n‖ = 1) (μ Q : ℝ) {w : 𝕆 ⊗[ℝ] V}
    (hw : w ∈ su3Comp6 ι n) : slicePencilSub ι n μ Q w ∈ su3Comp6 ι n :=
  Submodule.sub_mem _ (slicePencil_mem_su3Comp6 ι hn Q hw) (Submodule.smul_mem _ _ hw)

/-- `su3Comp8 ι n` is invariant under $H_{n,Q} - \mu I$. -/
theorem slicePencilSub_mem_su3Comp8 {n : V} (hn : ‖n‖ = 1) (μ Q : ℝ) {w : 𝕆 ⊗[ℝ] V}
    (hw : w ∈ su3Comp8 ι n) : slicePencilSub ι n μ Q w ∈ su3Comp8 ι n :=
  Submodule.sub_mem _ (slicePencil_mem_su3Comp8 ι hn Q hw) (Submodule.smul_mem _ _ hw)

/-- `su3Comp12 ι n` is invariant under $H_{n,Q} - \mu I$. -/
theorem slicePencilSub_mem_su3Comp12 {n : V} (hn : ‖n‖ = 1) (μ Q : ℝ) {w : 𝕆 ⊗[ℝ] V}
    (hw : w ∈ su3Comp12 ι n) : slicePencilSub ι n μ Q w ∈ su3Comp12 ι n :=
  Submodule.sub_mem _ (slicePencil_mem_su3Comp12 ι hn Q hw) (Submodule.smul_mem _ _ hw)

private lemma ker_ne_bot_iff_det_toMatrix_eq_zero {M ι' : Type*} [AddCommGroup M] [Module ℝ M]
    [Fintype ι'] [DecidableEq ι'] (b : Module.Basis ι' ℝ M) (f : Module.End ℝ M) :
    LinearMap.ker f ≠ ⊥ ↔ (LinearMap.toMatrix b b f).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · intro hne
    obtain ⟨x, hxker, hx0⟩ : ∃ x ∈ LinearMap.ker f, x ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (by rw [Submodule.eq_bot_iff]; exact hall)
    refine ⟨b.equivFun x, fun h0 ↦ hx0 (b.equivFun.injective (by simpa using h0)), ?_⟩
    have hmul := LinearMap.toMatrix_mulVec_repr b b f x
    rw [LinearMap.mem_ker.mp hxker, map_zero] at hmul; exact hmul
  · rintro ⟨v, hv0, hMv⟩
    have hx0 : b.equivFun.symm v ≠ 0 := fun h0 ↦ hv0 <| by
      have h := congrArg b.equivFun h0; rwa [b.equivFun.apply_symm_apply, map_zero] at h
    have hxker : b.equivFun.symm v ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker]; apply b.equivFun.injective
      have hmul := LinearMap.toMatrix_mulVec_repr b b f (b.equivFun.symm v)
      have hv_eq : (b.repr (b.equivFun.symm v) : ι' → ℝ) = v := by
        ext i; exact congrFun (b.equivFun.apply_symm_apply v) i
      rw [hv_eq, hMv] at hmul; exact hmul.symm.trans (by simp)
    intro hbot; rw [hbot, Submodule.mem_bot] at hxker; exact hx0 hxker

private lemma ker_restrict_ne_bot_iff {S : Submodule ℝ (𝕆 ⊗[ℝ] V)} {n : V} {μ Q : ℝ}
    (hS : ∀ w ∈ S, slicePencilSub ι n μ Q w ∈ S) :
    LinearMap.ker ((slicePencilSub ι n μ Q).restrict hS) ≠ ⊥ ↔
      ∃ w ∈ S, w ≠ 0 ∧ slicePencil ι n Q w = μ • w := by
  constructor
  · intro hne
    obtain ⟨x, hxker, hx0⟩ : ∃ x ∈ LinearMap.ker ((slicePencilSub ι n μ Q).restrict hS), x ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (by rw [Submodule.eq_bot_iff]; exact hall)
    refine ⟨x.1, x.2, fun h0 ↦ hx0 (Subtype.ext h0), sub_eq_zero.mp ?_⟩
    simpa using congrArg Subtype.val (LinearMap.mem_ker.mp hxker)
  · rintro ⟨w, hw, hne, heq⟩ hbot
    have hmem : (⟨w, hw⟩ : S) ∈ LinearMap.ker ((slicePencilSub ι n μ Q).restrict hS) := by
      rw [LinearMap.mem_ker]; apply Subtype.ext; simp [heq]
    rw [hbot, Submodule.mem_bot] at hmem; exact hne (congrArg Subtype.val hmem)

/-! ### Part (1): The $\mathbf{1}^{\oplus 4}$ block and $p_{\mathbf{1}}(\mu, Q)$ -/

/-- Explicit $4 \times 4$ real matrix of $H_{n,Q} - \mu I$ on $\mathbf{1}^{\oplus 4}$ in the
basis `su3Vec1 ι n`. -/
def comp1Matrix (μ Q : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1 - μ, Q, 0, 6; -Q, -1 - μ, -6, 0; 0, -1, -6 - μ, Q; 1, 0, -Q, 2 - μ]

/-- Defining formula for `comp1Matrix`. -/
theorem comp1Matrix_def (μ Q : ℝ) :
    comp1Matrix μ Q =
      !![-1 - μ, Q, 0, 6; -Q, -1 - μ, -6, 0; 0, -1, -6 - μ, Q; 1, 0, -Q, 2 - μ] := (rfl)

/-- Determinant of `comp1Matrix μ Q` equals the singlet quartic `p1Poly μ Q` (`eq:p1`). -/
theorem det_comp1Matrix (μ Q : ℝ) : (comp1Matrix μ Q).det = p1Poly μ Q := by
  rw [Matrix.det_succ_row_zero, comp1Matrix_def, p1Poly_def]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove]
  ring

/-- Restriction of $H_{n,Q} - \mu I$ to the $\mathbf{1}^{\oplus 4}$ summand `su3Comp1 ι n`. -/
noncomputable def slicePencilSubComp1 {n : V} (hn : ‖n‖ = 1) (μ Q : ℝ) :
    Module.End ℝ (su3Comp1 ι n) :=
  (slicePencilSub ι n μ Q).restrict (fun _ hw ↦ slicePencilSub_mem_su3Comp1 ι hn μ Q hw)

/-- Defining formula for `slicePencilSubComp1`. -/
theorem slicePencilSubComp1_def {n : V} (hn : ‖n‖ = 1) (μ Q : ℝ) :
    slicePencilSubComp1 ι hn μ Q =
      (slicePencilSub ι n μ Q).restrict (fun _ hw ↦ slicePencilSub_mem_su3Comp1 ι hn μ Q hw) :=
  (rfl)

private noncomputable def su3Basis1 {n : V} (hn : ‖n‖ = 1) :
    Module.Basis (Fin 4) ℝ (su3Comp1 ι n) :=
  (Module.Basis.span (linearIndependent_su3Vec1 ι hn)).map
    (LinearEquiv.ofEq _ _ (su3Comp1_def ι n).symm)

private lemma su3Basis1_apply_val {n : V} (hn : ‖n‖ = 1) (k : Fin 4) :
    (su3Basis1 ι hn k : 𝕆 ⊗[ℝ] V) = su3Vec1 ι n k := by
  simp [su3Basis1, Module.Basis.span_apply]

private lemma toMatrix_slicePencilSubComp1 {n : V} (hn : ‖n‖ = 1) (μ Q : ℝ) :
    LinearMap.toMatrix (su3Basis1 ι hn) (su3Basis1 ι hn) (slicePencilSubComp1 ι hn μ Q) =
      comp1Matrix μ Q := by
  have hcol (j : Fin 4) :
      slicePencilSubComp1 ι hn μ Q (su3Basis1 ι hn j) =
        ∑ i : Fin 4, comp1Matrix μ Q i j • su3Basis1 ι hn i := by
    apply Subtype.ext; rw [Submodule.coe_sum, Fin.sum_univ_four]
    obtain ⟨h0, h1, h2, h3⟩ := structureOp_su3Vec1 ι hn
    obtain ⟨r0, r1, r2, r3⟩ := octRightMul_su3Vec1 ι hn
    fin_cases j
    · simp [su3Basis1_apply_val, slicePencilSubComp1_def, comp1Matrix_def, h0, r0]; module
    · simp [su3Basis1_apply_val, slicePencilSubComp1_def, comp1Matrix_def, h1, r1]; module
    · simp [su3Basis1_apply_val, slicePencilSubComp1_def, comp1Matrix_def, h2, r2]; module
    · simp [su3Basis1_apply_val, slicePencilSubComp1_def, comp1Matrix_def, h3, r3]; module
  ext i j
  rw [LinearMap.toMatrix_apply, hcol j, Fin.sum_univ_four, map_add, map_add, map_add]
  simp only [map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  fin_cases i <;> simp

/-- Part (1) of `prop:level1-spectrum`: the real $4 \times 4$ determinant of $H_{n,Q} - \mu I$
on $\mathbf{1}^{\oplus 4}$ equals $p_{\mathbf{1}}(\mu, Q)$ (`eq:p1`). -/
theorem det_slicePencilSubComp1 {n : V} (hn : ‖n‖ = 1) (μ Q : ℝ) :
    LinearMap.det (slicePencilSubComp1 ι hn μ Q) = p1Poly μ Q := by
  rw [← LinearMap.det_toMatrix (su3Basis1 ι hn), toMatrix_slicePencilSubComp1, det_comp1Matrix]

/-- Part (1) of `prop:level1-spectrum`: the $\mathbf{1}^{\oplus 4}$ block has a nontrivial kernel
of $H_{n,Q} - \mu I$ iff $p_{\mathbf{1}}(\mu, Q) = 0$. -/
theorem ker_slicePencilSubComp1_ne_bot_iff {n : V} (hn : ‖n‖ = 1) (μ Q : ℝ) :
    LinearMap.ker (slicePencilSubComp1 ι hn μ Q) ≠ ⊥ ↔ p1Poly μ Q = 0 := by
  rw [ker_ne_bot_iff_det_toMatrix_eq_zero (su3Basis1 ι hn), toMatrix_slicePencilSubComp1,
    det_comp1Matrix]

/-- Vector form of Part (1) of `prop:level1-spectrum`. -/
theorem exists_ker_su3Comp1_iff {n : V} (hn : ‖n‖ = 1) (μ Q : ℝ) :
    (∃ w ∈ su3Comp1 ι n, w ≠ 0 ∧ slicePencil ι n Q w = μ • w) ↔ p1Poly μ Q = 0 := by
  rw [← ker_slicePencilSubComp1_ne_bot_iff ι hn μ Q, slicePencilSubComp1_def,
    ker_restrict_ne_bot_iff]

/-! ### Part (2): The $\mathbf{8}^{\oplus 2}$ block and the circle $(\mu + 2)^2 + Q^2 = 4$ -/

/-- Restriction of $H_{n,Q} - \mu I$ to the $\mathbf{8}^{\oplus 2}$ summand `su3Comp8 ι n`. -/
noncomputable def slicePencilSubComp8 {n : V} (hn : ‖n‖ = 1) (μ Q : ℝ) :
    Module.End ℝ (su3Comp8 ι n) :=
  (slicePencilSub ι n μ Q).restrict (fun _ hw ↦ slicePencilSub_mem_su3Comp8 ι hn μ Q hw)

/-- Defining formula for `slicePencilSubComp8`. -/
theorem slicePencilSubComp8_def {n : V} (hn : ‖n‖ = 1) (μ Q : ℝ) :
    slicePencilSubComp8 ι hn μ Q =
      (slicePencilSub ι n μ Q).restrict (fun _ hw ↦ slicePencilSub_mem_su3Comp8 ι hn μ Q hw) :=
  (rfl)

private noncomputable def su3Basis8Skew {n : V} (hn : ‖n‖ = 1) :
    Module.Basis (Fin 8) ℝ (su3Comp8Skew ι n) :=
  have : Module.Finite ℝ (su3Comp8Skew ι n) :=
    Module.finite_of_finrank_pos (by rw [finrank_su3Comp8Skew ι hn]; norm_num)
  Module.finBasisOfFinrankEq ℝ (su3Comp8Skew ι n) (finrank_su3Comp8Skew ι hn)

private noncomputable def su3Basis8 {n : V} (hn : ‖n‖ = 1) :
    Module.Basis (Fin 8 × Fin 2) ℝ (su3Comp8 ι n) := by
  have : Module.Finite ℝ (su3Comp8 ι n) :=
    Module.finite_of_finrank_pos (by rw [finrank_su3Comp8 ι hn]; norm_num)
  let e := su3Basis8Skew ι hn
  let v : Fin 8 × Fin 2 → su3Comp8 ι n := fun p ↦
    if p.2 = 0 then
      ⟨(e p.1).1, by rw [su3Comp8_def]; exact Submodule.mem_sup_left (e p.1).2⟩
    else
      ⟨octRightMul V (ι n).1 (e p.1).1, by
        rw [su3Comp8_def]
        exact Submodule.mem_sup_right ((mem_su3Comp8Sym_iff ι).mpr ⟨(e p.1).1, (e p.1).2, rfl⟩)⟩
  have hnorm : ‖(ι n).1‖ = 1 := by simpa using ι.norm_map n ▸ hn
  have hv : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hval := congrArg Subtype.val hc
    rw [Submodule.coe_zero, Submodule.coe_sum] at hval
    have hsplit : (∑ i : Fin 8, c (i, 0) • (e i).1) +
        octRightMul V (ι n).1 (∑ i : Fin 8, c (i, 1) • (e i).1) = 0 := by
      rw [map_sum, ← Finset.sum_add_distrib]
      simpa [Fintype.sum_prod_type, Fin.sum_univ_two, v, map_smul] using hval
    have hmem1 : ∑ i : Fin 8, c (i, 0) • (e i).1 ∈ su3Comp8Skew ι n :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (e i).2
    have hmem2 : octRightMul V (ι n).1 (∑ i : Fin 8, c (i, 1) • (e i).1) ∈ su3Comp8Sym ι n :=
      (mem_su3Comp8Sym_iff ι).mpr
        ⟨_, Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (e i).2, rfl⟩
    have hzero1 : ∑ i : Fin 8, c (i, 0) • (e i).1 = 0 := by
      have := finiteDimensional_of_iso ι
      have horth : ⟪∑ i : Fin 8, c (i, 0) • (e i).1,
          octRightMul V (ι n).1 (∑ i : Fin 8, c (i, 1) • (e i).1)⟫_ℝ = 0 :=
        g2Isotypic_pairwise_orth ι (i := 3) (j := 4) (by decide)
          (su3Comp8Skew_le_g2Comp14 ι n hmem1) (su3Comp8Sym_le_g2Comp27 ι n hmem2)
      have hi := congrArg (fun z ↦ ⟪∑ i : Fin 8, c (i, 0) • (e i).1, z⟫_ℝ) hsplit
      rw [inner_add_right, horth, add_zero, inner_zero_right] at hi
      exact inner_self_eq_zero.mp hi
    have hzero2 : ∑ i : Fin 8, c (i, 1) • (e i).1 = 0 := by
      have hR0 : octRightMul V (ι n).1 (∑ i : Fin 8, c (i, 1) • (e i).1) = 0 := by
        rwa [hzero1, zero_add] at hsplit
      have hsq := LinearMap.congr_fun (octRightMul_comp_self_unit (V := V) (ι n).2 hnorm)
        (∑ i : Fin 8, c (i, 1) • (e i).1)
      rw [LinearMap.comp_apply, hR0, map_zero, LinearMap.neg_apply, LinearMap.id_apply] at hsq
      exact neg_eq_zero.mp hsq.symm
    have hc0 : ∀ i : Fin 8, c (i, 0) = 0 :=
      Fintype.linearIndependent_iff.mp e.linearIndependent (fun i ↦ c (i, 0))
        (Subtype.ext (by simpa [Submodule.coe_sum] using hzero1))
    have hc1 : ∀ i : Fin 8, c (i, 1) = 0 :=
      Fintype.linearIndependent_iff.mp e.linearIndependent (fun i ↦ c (i, 1))
        (Subtype.ext (by simpa [Submodule.coe_sum] using hzero2))
    rintro ⟨i, k⟩; fin_cases k
    · exact hc0 i
    · exact hc1 i
  exact basisOfLinearIndependentOfCardEqFinrank hv (by simp [finrank_su3Comp8 ι hn])

private lemma toMatrix_slicePencilSubComp8 {n : V} (hn : ‖n‖ = 1) (μ Q : ℝ) :
    LinearMap.toMatrix (su3Basis8 ι hn) (su3Basis8 ι hn) (slicePencilSubComp8 ι hn μ Q) =
      (1 : Matrix (Fin 8) (Fin 8) ℝ) ⊗ₖ !![-4 - μ, Q; -Q, -μ] := by
  let e := su3Basis8Skew ι hn
  have hnorm : ‖(ι n).1‖ = 1 := by simpa using ι.norm_map n ▸ hn
  have hb0 (i : Fin 8) : (su3Basis8 ι hn (i, 0) : 𝕆 ⊗[ℝ] V) = (e i).1 := by
    simp [su3Basis8, e]
  have hb1 (i : Fin 8) : (su3Basis8 ι hn (i, 1) : 𝕆 ⊗[ℝ] V) = octRightMul V (ι n).1 (e i).1 := by
    simp [su3Basis8, e]
  have hact0 (j : Fin 8) :
      slicePencilSubComp8 ι hn μ Q (su3Basis8 ι hn (j, 0)) =
        (-4 - μ) • su3Basis8 ι hn (j, 0) + (-Q) • su3Basis8 ι hn (j, 1) := by
    apply Subtype.ext
    simp only [slicePencilSubComp8_def, LinearMap.restrict_apply, slicePencilSub_apply,
      slicePencil_apply, Submodule.coe_add, SetLike.val_smul, hb0, hb1,
      structureOp_on_g2Comp14 ι (su3Comp8Skew_le_g2Comp14 ι n (e j).2)]
    module
  have hact1 (j : Fin 8) :
      slicePencilSubComp8 ι hn μ Q (su3Basis8 ι hn (j, 1)) =
        Q • su3Basis8 ι hn (j, 0) + (-μ) • su3Basis8 ι hn (j, 1) := by
    apply Subtype.ext
    have h27 : octRightMul V (ι n).1 (e j).1 ∈ g2Comp27 ι :=
      su3Comp8Sym_le_g2Comp27 ι n ((mem_su3Comp8Sym_iff ι).mpr ⟨(e j).1, (e j).2, rfl⟩)
    have hsq := LinearMap.congr_fun (octRightMul_comp_self_unit (V := V) (ι n).2 hnorm) (e j).1
    rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply] at hsq
    simp only [slicePencilSubComp8_def, LinearMap.restrict_apply, slicePencilSub_apply,
      slicePencil_apply, Submodule.coe_add, SetLike.val_smul, hb0, hb1,
      structureOp_on_g2Comp27 ι h27, hsq]
    module
  ext ⟨i, a⟩ ⟨j, c⟩
  rw [LinearMap.toMatrix_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  fin_cases c
  · change ((su3Basis8 ι hn).repr (slicePencilSubComp8 ι hn μ Q (su3Basis8 ι hn (j, 0)))) (i, a) =
      (if i = j then 1 else 0) * !![-4 - μ, Q; -Q, -μ] a 0
    rw [hact0 j, map_add, map_smul, map_smul]
    fin_cases a <;> by_cases hij : i = j <;> simp [hij, eq_comm]
  · change ((su3Basis8 ι hn).repr (slicePencilSubComp8 ι hn μ Q (su3Basis8 ι hn (j, 1)))) (i, a) =
      (if i = j then 1 else 0) * !![-4 - μ, Q; -Q, -μ] a 1
    rw [hact1 j, map_add, map_smul, map_smul]
    fin_cases a <;> by_cases hij : i = j <;> simp [hij, eq_comm]

/-- Determinant of $H_{n,Q} - \mu I$ on the $\mathbf{8}^{\oplus 2}$ summand equals
$((\mu + 2)^2 + Q^2 - 4)^8$. -/
theorem det_slicePencilSubComp8 {n : V} (hn : ‖n‖ = 1) (μ Q : ℝ) :
    LinearMap.det (slicePencilSubComp8 ι hn μ Q) = ((μ + 2) ^ 2 + Q ^ 2 - 4) ^ 8 := by
  rw [← LinearMap.det_toMatrix (su3Basis8 ι hn), toMatrix_slicePencilSubComp8,
    Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul, Fintype.card_fin, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  congr 1; ring

/-- Part (2) of `prop:level1-spectrum`: the $\mathbf{8}^{\oplus 2}$ block has a nontrivial kernel
of $H_{n,Q} - \mu I$ iff $(\mu + 2)^2 + Q^2 = 4$ (`eq:circle`). -/
theorem ker_slicePencilSubComp8_ne_bot_iff {n : V} (hn : ‖n‖ = 1) (μ Q : ℝ) :
    LinearMap.ker (slicePencilSubComp8 ι hn μ Q) ≠ ⊥ ↔ (μ + 2) ^ 2 + Q ^ 2 = 4 := by
  rw [ker_ne_bot_iff_det_toMatrix_eq_zero (su3Basis8 ι hn), LinearMap.det_toMatrix,
    det_slicePencilSubComp8, pow_eq_zero_iff (by norm_num), sub_eq_zero]

/-- Vector form of Part (2) of `prop:level1-spectrum`. -/
theorem exists_ker_su3Comp8_iff {n : V} (hn : ‖n‖ = 1) (μ Q : ℝ) :
    (∃ w ∈ su3Comp8 ι n, w ≠ 0 ∧ slicePencil ι n Q w = μ • w) ↔ (μ + 2) ^ 2 + Q ^ 2 = 4 := by
  rw [← ker_slicePencilSubComp8_ne_bot_iff ι hn μ Q, slicePencilSubComp8_def,
    ker_restrict_ne_bot_iff]

/-! ### Part (3): The $\mathbf{12}$ block, $\mathbf{6}^{\oplus 4}$ block, $p_{\mathbf{6}}$, and
$E_8$ -/

/-- Restriction of $H_{n,Q} - \mu I$ to the $\mathbf{12}$ summand `su3Comp12 ι n`. -/
noncomputable def slicePencilSubComp12 {n : V} (hn : ‖n‖ = 1) (μ Q : ℝ) :
    Module.End ℝ (su3Comp12 ι n) :=
  (slicePencilSub ι n μ Q).restrict (fun _ hw ↦ slicePencilSub_mem_su3Comp12 ι hn μ Q hw)

/-- Defining formula for `slicePencilSubComp12`. -/
theorem slicePencilSubComp12_def {n : V} (hn : ‖n‖ = 1) (μ Q : ℝ) :
    slicePencilSubComp12 ι hn μ Q =
      (slicePencilSub ι n μ Q).restrict (fun _ hw ↦ slicePencilSub_mem_su3Comp12 ι hn μ Q hw) :=
  (rfl)

/-- Part (3) of `prop:level1-spectrum` on $\mathbf{12}$: for $Q \neq 0$, $H_{n,Q} - \mu I$ has
trivial kernel on `su3Comp12 ι n`. -/
theorem eq_zero_of_su3Comp12_ker {n : V} (hn : ‖n‖ = 1) (μ : ℝ) {Q : ℝ} (hQ : Q ≠ 0)
    {w : 𝕆 ⊗[ℝ] V} (hw : w ∈ su3Comp12 ι n) (hker : slicePencil ι n Q w = μ • w) : w = 0 := by
  have hnorm : ‖(ι n).1‖ = 1 := by simpa using ι.norm_map n ▸ hn
  rw [slicePencil_apply, structureOp_on_g2Comp27 ι (su3Comp12_le_g2Comp27 ι hn hw),
    zero_sub] at hker
  have hR : octRightMul V (ι n).1 (-(Q • octRightMul V (ι n).1 w)) =
      octRightMul V (ι n).1 (μ • w) := congrArg (octRightMul V (ι n).1) hker
  have hsq := LinearMap.congr_fun (octRightMul_comp_self_unit (V := V) (ι n).2 hnorm) w
  rw [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.id_apply] at hsq
  rw [map_neg, map_smul, hsq, smul_neg, neg_neg, map_smul] at hR
  have hQ2 : (Q ^ 2 + μ ^ 2) • w = 0 := by
    have h1 : Q • (Q • w) = Q • (μ • octRightMul V (ι n).1 w) := congrArg (Q • ·) hR
    have h2 : Q • (μ • octRightMul V (ι n).1 w) = -(μ • (μ • w)) := by
      rw [smul_comm Q μ, ← neg_neg (Q • octRightMul V (ι n).1 w), hker, smul_neg]
    rw [h2, smul_smul, smul_smul] at h1
    linear_combination (norm := module) h1
  have hpos : Q ^ 2 + μ ^ 2 ≠ 0 := by positivity
  exact (smul_eq_zero.mp hQ2).resolve_left hpos

/-- Kernel form of Part (3) of `prop:level1-spectrum` on $\mathbf{12}$. -/
theorem ker_slicePencilSubComp12_eq_bot {n : V} (hn : ‖n‖ = 1) (μ : ℝ) {Q : ℝ} (hQ : Q ≠ 0) :
    LinearMap.ker (slicePencilSubComp12 ι hn μ Q) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx; apply Subtype.ext
  exact eq_zero_of_su3Comp12_ker ι hn μ hQ x.2 (sub_eq_zero.mp <| by
    simpa [slicePencilSubComp12_def] using congrArg Subtype.val (LinearMap.mem_ker.mp hx))

/-- Complex $4 \times 4$ multiplicity matrix $M_{\mathbf{6}}(\mu, Q)$ of $H_{n,Q} - \mu I$ on the
$\mathbf{6}^{\oplus 4}$ block with respect to the complex structure $J_n$ on $n^\perp$. -/
noncomputable def comp6Matrix (μ Q : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![((-1 - μ : ℝ) : ℂ), (Q : ℂ) + Complex.I, -Complex.I, (6 : ℂ) - (Q : ℂ) * Complex.I;
     ((-Q : ℝ) : ℂ), ((-2 - μ : ℝ) : ℂ), (2 : ℂ), (Q : ℂ);
     (0 : ℂ), (2 : ℂ), ((-2 - μ : ℝ) : ℂ) + (Q : ℂ) * Complex.I, ((-2 * Q : ℝ) : ℂ);
     (1 : ℂ), Complex.I, -Complex.I, ((2 - μ : ℝ) : ℂ) - (Q : ℂ) * Complex.I]

/-- Defining formula for `comp6Matrix`. -/
theorem comp6Matrix_def (μ Q : ℝ) :
    comp6Matrix μ Q =
      !![((-1 - μ : ℝ) : ℂ), (Q : ℂ) + Complex.I, -Complex.I, (6 : ℂ) - (Q : ℂ) * Complex.I;
         ((-Q : ℝ) : ℂ), ((-2 - μ : ℝ) : ℂ), (2 : ℂ), (Q : ℂ);
         (0 : ℂ), (2 : ℂ), ((-2 - μ : ℝ) : ℂ) + (Q : ℂ) * Complex.I, ((-2 * Q : ℝ) : ℂ);
         (1 : ℂ), Complex.I, -Complex.I, ((2 - μ : ℝ) : ℂ) - (Q : ℂ) * Complex.I] := (rfl)

/-- Complex quartic determinant $p_{\mathbf{6}}(\mu, Q)$ of the one-step $\mathbf{6}^{\oplus 4}$
multiplicity block (`rem:one-step-specialization`). -/
def p6Poly (μ Q : ℝ) : ℂ :=
  let N₀ : ℝ := μ ^ 2 + Q ^ 2
  ⟨N₀ ^ 2 + (3 * μ + 4) * N₀ - 16 * μ * (μ + 2), Q * (3 * N₀ + 16 * μ + 16)⟩

/-- Defining formula for `p6Poly`. -/
theorem p6Poly_def (μ Q : ℝ) :
    p6Poly μ Q =
      ⟨(μ ^ 2 + Q ^ 2) ^ 2 + (3 * μ + 4) * (μ ^ 2 + Q ^ 2) - 16 * μ * (μ + 2),
        Q * (3 * (μ ^ 2 + Q ^ 2) + 16 * μ + 16)⟩ := (rfl)

/-- Real part of `p6Poly`. -/
@[simp, grind =] theorem p6Poly_re (μ Q : ℝ) :
    (p6Poly μ Q).re =
      (μ ^ 2 + Q ^ 2) ^ 2 + (3 * μ + 4) * (μ ^ 2 + Q ^ 2) - 16 * μ * (μ + 2) := (rfl)

/-- Imaginary part of `p6Poly`. -/
@[simp, grind =] theorem p6Poly_im (μ Q : ℝ) :
    (p6Poly μ Q).im = Q * (3 * (μ ^ 2 + Q ^ 2) + 16 * μ + 16) := (rfl)

/-- The determinant of $M_{\mathbf{6}}(\mu, Q)$ equals $p_{\mathbf{6}}(\mu, Q)$. -/
theorem det_comp6Matrix (μ Q : ℝ) : (comp6Matrix μ Q).det = p6Poly μ Q := by
  rw [Matrix.det_succ_row_zero, comp6Matrix_def]
  apply Complex.ext <;>
    simp [Fin.sum_univ_four, Matrix.det_fin_three, Fin.succAbove, p6Poly_re, p6Poly_im] <;>
    norm_num <;> ring

/-- One-step specialization identity `Complex.normSq (p6Poly μ Q) = E8Poly μ (Q ^ 2)`
(`rem:one-step-specialization`). -/
theorem normSq_p6Poly (μ Q : ℝ) : Complex.normSq (p6Poly μ Q) = E8Poly μ (Q ^ 2) := by
  rw [Complex.normSq_apply, p6Poly_re, p6Poly_im, E8Poly_def]; ring

/-- Norm-squared form $|p_{\mathbf{6}}(\mu, Q)|^2 = E_8(\mu, Q^2)$
(`rem:one-step-specialization`). -/
theorem norm_sq_p6Poly (μ Q : ℝ) : ‖p6Poly μ Q‖ ^ 2 = E8Poly μ (Q ^ 2) := by
  rw [← Complex.normSq_eq_norm_sq, normSq_p6Poly]

/-- Nonvanishing of $p_{\mathbf{6}}(\mu, Q)$ for all real $\mu$ and $Q \neq 0$. -/
theorem p6Poly_ne_zero {μ Q : ℝ} (hQ : Q ≠ 0) : p6Poly μ Q ≠ 0 := by
  intro h0
  have hpos : 0 < E8Poly μ (Q ^ 2) := E8Poly_pos (sq_pos_of_ne_zero hQ)
  rw [← normSq_p6Poly, h0, map_zero] at hpos; exact lt_irrefl 0 hpos

/-- Restriction of $H_{n,Q} - \mu I$ to the $\mathbf{6}^{\oplus 4}$ summand `su3Comp6 ι n`. -/
noncomputable def slicePencilSubComp6 {n : V} (hn : ‖n‖ = 1) (μ Q : ℝ) :
    Module.End ℝ (su3Comp6 ι n) :=
  (slicePencilSub ι n μ Q).restrict (fun _ hw ↦ slicePencilSub_mem_su3Comp6 ι hn μ Q hw)

/-- Defining formula for `slicePencilSubComp6`. -/
theorem slicePencilSubComp6_def {n : V} (hn : ‖n‖ = 1) (μ Q : ℝ) :
    slicePencilSubComp6 ι hn μ Q =
      (slicePencilSub ι n μ Q).restrict (fun _ hw ↦ slicePencilSub_mem_su3Comp6 ι hn μ Q hw) :=
  (rfl)

private noncomputable def cSmulPerp {n : V} (z : ℂ) (u : su3PerpV n) : su3PerpV n :=
  z.re • u + z.im • ⟨su3ComplexJ ι n u.1, su3ComplexJ_mem_su3PerpV ι n u.1⟩

private lemma cSmulPerp_val {n : V} (z : ℂ) (u : su3PerpV n) :
    (cSmulPerp ι z u : V) = z.re • u.1 + z.im • su3ComplexJ ι n u.1 := (rfl)

private lemma cSmulPerp_mul {n : V} (hn : ‖n‖ = 1) (z₁ z₂ : ℂ) (u : su3PerpV n) :
    cSmulPerp ι (z₁ * z₂) u = cSmulPerp ι z₁ (cSmulPerp ι z₂ u) := by
  apply Subtype.ext
  simp only [cSmulPerp_val, Complex.mul_re, Complex.mul_im, map_add, map_smul,
    su3ComplexJ_comp_self_perp ι hn u.2]; module

private lemma cSmulPerp_sum_left {n : V} {κ : Type*} (s : Finset κ) (f : κ → ℂ) (u : su3PerpV n) :
    cSmulPerp ι (∑ i ∈ s, f i) u = ∑ i ∈ s, cSmulPerp ι (f i) u := by
  classical
  induction s using Finset.induction_on with
  | empty => apply Subtype.ext; simp [cSmulPerp_val]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; apply Subtype.ext
    simp [cSmulPerp_val]; module

private lemma cSmulPerp_sum_right {n : V} {κ : Type*} (s : Finset κ) (z : ℂ)
    (f : κ → su3PerpV n) : cSmulPerp ι z (∑ i ∈ s, f i) = ∑ i ∈ s, cSmulPerp ι z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => apply Subtype.ext; simp [cSmulPerp_val]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; apply Subtype.ext
    simp [cSmulPerp_val, map_add]; module

private lemma cSmulPerp_cramer {n : V} (hn : ‖n‖ = 1) (M : Matrix (Fin 4) (Fin 4) ℂ)
    (hdet : M.det ≠ 0) (u : Fin 4 → su3PerpV n)
    (h0 : ∀ i : Fin 4, ∑ j : Fin 4, cSmulPerp ι (M i j) (u j) = 0) : ∀ i : Fin 4, u i = 0 := by
  intro i
  have hzero (z : ℂ) : cSmulPerp ι z (0 : su3PerpV n) = 0 := by
    apply Subtype.ext; simp [cSmulPerp_val]
  have h1 : ∑ k : Fin 4, cSmulPerp ι (M.adjugate i k)
      (∑ j : Fin 4, cSmulPerp ι (M k j) (u j)) = 0 := by simp [h0, hzero]
  have h2 : ∑ k : Fin 4, cSmulPerp ι (M.adjugate i k)
      (∑ j : Fin 4, cSmulPerp ι (M k j) (u j)) = cSmulPerp ι M.det (u i) := by
    simp_rw [cSmulPerp_sum_right, ← cSmulPerp_mul ι hn]
    rw [Finset.sum_comm]; simp_rw [← cSmulPerp_sum_left]
    have hmul (j : Fin 4) :
        ∑ k : Fin 4, M.adjugate i k * M k j = if i = j then M.det else 0 := by
      simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] using
        congrFun (congrFun (Matrix.adjugate_mul M) i) j
    simp_rw [hmul]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by
      simp only [hj.symm, ↓reduceIte]; apply Subtype.ext; simp [cSmulPerp_val])
      (fun h ↦ absurd (Finset.mem_univ i) h)]
    simp
  rw [h2] at h1
  have hinv := congrArg (cSmulPerp ι M.det⁻¹) h1
  rw [← cSmulPerp_mul ι hn, inv_mul_cancel₀ hdet, hzero] at hinv
  exact (Subtype.ext (by simp [cSmulPerp_val]) : cSmulPerp ι 1 (u i) = u i).symm.trans hinv

private noncomputable def su3Comp6FromTuple (n : V) :
    (Fin 4 → su3PerpV n) →ₗ[ℝ] su3Comp6 ι n where
  toFun u :=
    ⟨su3Embed6A (u 0).1 + su3Embed6B ι n (u 1).1 + su3Embed6C ι n (u 2).1 + su3Embed6D ι (u 3).1,
      Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
        (su3Embed6_mem_su3Comp6 ι (u 0).2).1
        (su3Embed6_mem_su3Comp6 ι (u 1).2).2.1)
        (su3Embed6_mem_su3Comp6 ι (u 2).2).2.2.1)
        (su3Embed6_mem_su3Comp6 ι (u 3).2).2.2.2⟩
  map_add' u₁ u₂ := by
    apply Subtype.ext; simp only [Pi.add_apply, Submodule.coe_add, map_add]; abel
  map_smul' r u := by
    apply Subtype.ext
    simp only [Pi.smul_apply, SetLike.val_smul, map_smul, RingHom.id_apply]; module

private lemma su3Comp6FromTuple_bijective {n : V} (hn : ‖n‖ = 1) :
    Function.Bijective (su3Comp6FromTuple ι n) := by
  have : Module.Finite ℝ (su3PerpV n) :=
    Module.finite_of_finrank_pos (by rw [finrank_su3PerpV ι hn]; norm_num)
  have : Module.Finite ℝ (su3Comp6 ι n) :=
    Module.finite_of_finrank_pos (by rw [finrank_su3Comp6 ι hn]; norm_num)
  have hsurj : Function.Surjective (su3Comp6FromTuple ι n) := by
    rintro ⟨w, hw⟩; rw [su3Comp6_def] at hw
    rcases Submodule.mem_sup.mp hw with ⟨w1, hw1, w27, hw27, rfl⟩
    rcases Submodule.mem_sup.mp hw1 with ⟨w2, hw2, w14, hw14, rfl⟩
    rcases Submodule.mem_sup.mp hw2 with ⟨w7r, hw7r, w7i, hw7i, rfl⟩
    rw [su3Comp6_7Real_def] at hw7r; rcases hw7r with ⟨uA, huA, rfl⟩
    rw [su3Comp6_7Imag_def] at hw7i; rcases hw7i with ⟨uD, huD, rfl⟩
    rw [su3Comp6_14_def] at hw14; rcases hw14 with ⟨u14, hu14, rfl⟩
    rw [su3Comp6_27_def] at hw27; rcases hw27 with ⟨u27, hu27, rfl⟩
    refine ⟨![⟨uA, huA⟩,
      ⟨(-3 : ℝ) • u14 + u27, Submodule.add_mem _ (Submodule.smul_mem _ _ hu14) hu27⟩,
      ⟨(3 : ℝ) • u14 + u27, Submodule.add_mem _ (Submodule.smul_mem _ _ hu14) hu27⟩,
      ⟨uD + su3ComplexJ ι n u14,
        Submodule.add_mem _ huD (su3ComplexJ_mem_su3PerpV ι n u14)⟩], ?_⟩
    apply Subtype.ext
    simp only [su3Comp6FromTuple, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, map_add, map_smul]
    simp only [su3Embed6Der_apply, su3Embed6Sym_apply, su3Embed6A_apply, su3Embed6B_apply,
      su3Embed6C_apply, su3Embed6D_apply]
    module
  have hfin : Module.finrank ℝ (Fin 4 → su3PerpV n) = Module.finrank ℝ (su3Comp6 ι n) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, finrank_su3PerpV ι hn, finrank_su3Comp6 ι hn]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr hsurj, hsurj⟩

private lemma slicePencilSubComp6_fromTuple {n : V} (hn : ‖n‖ = 1) (μ Q : ℝ)
    (u : Fin 4 → su3PerpV n) :
    slicePencilSubComp6 ι hn μ Q (su3Comp6FromTuple ι n u) =
      su3Comp6FromTuple ι n (fun i ↦ ∑ j : Fin 4, cSmulPerp ι (comp6Matrix μ Q i j) (u j)) := by
  apply Subtype.ext
  have hA := structureOp_su3Embed6 ι (u 0).2; have hB := structureOp_su3Embed6 ι (u 1).2
  have hC := structureOp_su3Embed6 ι (u 2).2; have hD := structureOp_su3Embed6 ι (u 3).2
  have rA := octRightMul_su3Embed6 ι hn (u 0).2; have rB := octRightMul_su3Embed6 ι hn (u 1).2
  have rC := octRightMul_su3Embed6 ι hn (u 2).2; have rD := octRightMul_su3Embed6 ι hn (u 3).2
  simp only [slicePencilSubComp6_def, LinearMap.restrict_apply, slicePencilSub_apply,
    slicePencil_apply, su3Comp6FromTuple, LinearMap.coe_mk, AddHom.coe_mk, map_add, hA.1, hB.2.1,
    hC.2.2.1, hD.2.2.2, rA.1, rB.2.1, rC.2.2.1, rD.2.2.2, Fin.sum_univ_four, Submodule.coe_add,
    cSmulPerp_val, comp6Matrix_def, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im,
    Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, map_smul]
  module

/-- Part (3) of `prop:level1-spectrum` on $\mathbf{6}^{\oplus 4}$: for $Q \neq 0$,
$H_{n,Q} - \mu I$ has trivial kernel on `su3Comp6 ι n`. -/
theorem eq_zero_of_su3Comp6_ker {n : V} (hn : ‖n‖ = 1) (μ : ℝ) {Q : ℝ} (hQ : Q ≠ 0)
    {w : 𝕆 ⊗[ℝ] V} (hw : w ∈ su3Comp6 ι n) (hker : slicePencil ι n Q w = μ • w) : w = 0 := by
  obtain ⟨hinj, hsurj⟩ := su3Comp6FromTuple_bijective ι hn
  obtain ⟨u, hu⟩ := hsurj ⟨w, hw⟩
  have hsub : slicePencilSubComp6 ι hn μ Q (su3Comp6FromTuple ι n u) = 0 := by
    rw [hu]; apply Subtype.ext; simp [slicePencilSubComp6_def, hker]
  rw [slicePencilSubComp6_fromTuple, ← map_zero (su3Comp6FromTuple ι n)] at hsub
  have hfun : (fun i ↦ ∑ j : Fin 4, cSmulPerp ι (comp6Matrix μ Q i j) (u j)) = 0 := hinj hsub
  have hu0 : ∀ i : Fin 4, u i = 0 :=
    cSmulPerp_cramer ι hn (comp6Matrix μ Q)
      (by rw [det_comp6Matrix]; exact p6Poly_ne_zero hQ) u (fun i ↦ congrFun hfun i)
  have hu' : u = 0 := funext hu0
  rw [hu', map_zero] at hu; exact (congrArg Subtype.val hu).symm

/-- Kernel form of Part (3) of `prop:level1-spectrum` on $\mathbf{6}^{\oplus 4}$. -/
theorem ker_slicePencilSubComp6_eq_bot {n : V} (hn : ‖n‖ = 1) (μ : ℝ) {Q : ℝ} (hQ : Q ≠ 0) :
    LinearMap.ker (slicePencilSubComp6 ι hn μ Q) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro x hx; apply Subtype.ext
  exact eq_zero_of_su3Comp6_ker ι hn μ hQ x.2 (sub_eq_zero.mp <| by
    simpa [slicePencilSubComp6_def] using congrArg Subtype.val (LinearMap.mem_ker.mp hx))

/-! ### Part (4): Full slice locus $\mathcal{L}$ (`eq:slice-locus`) -/

/-- Level-$1$ slice locus
$\mathcal{L} = \{p_{\mathbf{1}}(\mu, Q) = 0\} \cup \{(\mu + 2)^2 + Q^2 = 4\} \subset \mathbb{R}^2$
(`eq:slice-locus`). -/
def sliceLocus : Set (ℝ × ℝ) :=
  {p | p1Poly p.1 p.2 = 0 ∨ (p.1 + 2) ^ 2 + p.2 ^ 2 = 4}

/-- Defining formula for `sliceLocus`. -/
theorem sliceLocus_def :
    sliceLocus = {p | p1Poly p.1 p.2 = 0 ∨ (p.1 + 2) ^ 2 + p.2 ^ 2 = 4} := (rfl)

/-- Membership characterization for `sliceLocus`. -/
@[simp, grind =] theorem mem_sliceLocus_iff {μ Q : ℝ} :
    (μ, Q) ∈ sliceLocus ↔ p1Poly μ Q = 0 ∨ (μ + 2) ^ 2 + Q ^ 2 = 4 := Iff.rfl

/-- Evenness in $Q$ of the level-$1$ slice locus $\mathcal{L}$. -/
theorem sliceLocus_even (μ Q : ℝ) : (μ, -Q) ∈ sliceLocus ↔ (μ, Q) ∈ sliceLocus := by
  simp only [mem_sliceLocus_iff, p1Poly_def]
  have h1 : (-Q) ^ 2 = Q ^ 2 := neg_sq Q
  have h2 : (-Q) ^ 4 = Q ^ 4 := by ring
  rw [h1, h2]

/-- Part (4) of `prop:level1-spectrum` (real points): the points of $\mathcal{L}$ with $Q = 0$
are precisely $\mathrm{Spec}_{\mathbb{R}}(h) = \{-7, -4, 0, r_-, r_+\}$. -/
theorem sliceLocus_real_points : {μ : ℝ | (μ, (0 : ℝ)) ∈ sliceLocus} = realSpectrum ι := by
  rw [realSpectrum_eq]; ext μ
  simp only [Set.mem_ofPred_eq, mem_sliceLocus_iff, p1Poly_def, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  have hp1 : μ ^ 4 + 6 * μ ^ 3 + (2 * (0 : ℝ) ^ 2 - 15) * μ ^ 2 + (6 * (0 : ℝ) ^ 2 - 56) * μ +
      (0 : ℝ) ^ 4 + (0 : ℝ) ^ 2 = μ * (μ + 7) * (μ ^ 2 - μ - 8) := by ring
  have hcirc : (μ + 2) ^ 2 + (0 : ℝ) ^ 2 = 4 ↔ μ * (μ + 4) = 0 := by
    constructor <;> intro h <;> nlinarith
  rw [hp1, hcirc, mul_eq_zero, mul_eq_zero, mul_eq_zero, sq_sub_sub_eight_eq_zero_iff]
  constructor
  · rintro (((rfl | h7) | (rfl | rfl)) | (rfl | h4))
    · simp
    · left; linarith
    · simp
    · simp
    · simp
    · right; left; linarith
  · rintro (rfl | rfl | rfl | rfl | rfl) <;> norm_num

/-- Part (4) of `prop:level1-spectrum`: for every unit $n \in V$ and $\mu, Q \in \mathbb{R}$,
$\mu + Q\hat{n} \in \mathrm{Spec}_{\mathrm{right}}(h)$ iff $(\mu, Q) \in \mathcal{L}$. -/
theorem mem_rightSpectrum_slice_iff {n : V} (hn : ‖n‖ = 1) (μ Q : ℝ) :
    μ • (1 : 𝕆) + Q • (ι n).1 ∈ rightSpectrum ι ↔ (μ, Q) ∈ sliceLocus := by
  by_cases hQ : Q = 0
  · subst hQ
    rw [zero_smul, add_zero, real_mem_rightSpectrum_iff]
    exact (Set.ext_iff.mp (sliceLocus_real_points ι) μ).symm
  · have := finiteDimensional_of_iso ι
    rw [mem_rightSpectrum_iff, mem_sliceLocus_iff]
    simp_rw [structureOp_eq_octRightMul_slice_iff]
    constructor
    · rintro ⟨w, hw0, hker⟩
      have hmem : w ∈ su3Comp1 ι n ⊔ su3Comp6 ι n ⊔ su3Comp8 ι n ⊔ su3Comp12 ι n := by
        rw [su3Isotypic_sup_eq_top ι hn]; trivial
      rcases Submodule.mem_sup.mp hmem with ⟨w168, hw168, w12, hw12, rfl⟩
      rcases Submodule.mem_sup.mp hw168 with ⟨w16, hw16, w8, hw8, rfl⟩
      rcases Submodule.mem_sup.mp hw16 with ⟨w1, hw1, w6, hw6, rfl⟩
      let c : Fin 4 → 𝕆 ⊗[ℝ] V := ![w1, w6, w8, w12]
      let P : Module.End ℝ (𝕆 ⊗[ℝ] V) := slicePencilSub ι n μ Q
      have hPc (k : Fin 4) :
          P (c k) ∈ ![su3Comp1 ι n, su3Comp6 ι n, su3Comp8 ι n, su3Comp12 ι n] k := by
        fin_cases k
        · exact slicePencilSub_mem_su3Comp1 ι hn μ Q hw1
        · exact slicePencilSub_mem_su3Comp6 ι hn μ Q hw6
        · exact slicePencilSub_mem_su3Comp8 ι hn μ Q hw8
        · exact slicePencilSub_mem_su3Comp12 ι hn μ Q hw12
      have hPsum : ∑ k : Fin 4, P (c k) = 0 := by
        rw [Fin.sum_univ_four, ← map_add, ← map_add, ← map_add]
        simpa [P, c] using sub_eq_zero.mpr hker
      have hPk (k : Fin 4) : slicePencil ι n Q (c k) = μ • c k := by
        apply sub_eq_zero.mp; change P (c k) = 0
        apply (inner_self_eq_zero (𝕜 := ℝ)).mp
        have hi := congrArg (fun z ↦ ⟪z, P (c k)⟫_ℝ) hPsum
        rw [sum_inner, inner_zero_left] at hi
        rw [Finset.sum_eq_single k
          (fun j _ hjk ↦ su3Isotypic_pairwise_orth ι hn hjk (hPc j) (hPc k))
          (fun h ↦ absurd (Finset.mem_univ k) h)] at hi
        exact hi
      have hw6_0 : w6 = 0 := eq_zero_of_su3Comp6_ker ι hn μ hQ hw6 (hPk 1)
      have hw12_0 : w12 = 0 := eq_zero_of_su3Comp12_ker ι hn μ hQ hw12 (hPk 3)
      by_cases hw1_0 : w1 = 0
      · right
        have hw8_0 : w8 ≠ 0 := fun h8 ↦ hw0 (by simp [hw1_0, hw6_0, h8, hw12_0])
        exact (exists_ker_su3Comp8_iff ι hn μ Q).mp ⟨w8, hw8, hw8_0, hPk 2⟩
      · left; exact (exists_ker_su3Comp1_iff ι hn μ Q).mp ⟨w1, hw1, hw1_0, hPk 0⟩
    · rintro (hp1 | hcirc)
      · obtain ⟨w, _, hne, heq⟩ := (exists_ker_su3Comp1_iff ι hn μ Q).mpr hp1
        exact ⟨w, hne, heq⟩
      · obtain ⟨w, _, hne, heq⟩ := (exists_ker_su3Comp8_iff ι hn μ Q).mpr hcirc
        exact ⟨w, hne, heq⟩

end OneStepBlocks

end Papers.arxiv_2610_26613
