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

public import Papers.arxiv_2610_26613.FaceLemma
public import Papers.arxiv_2610_26613.FixedSector
public import Papers.arxiv_2610_26613.FourSector
public import Papers.arxiv_2610_26613.OneStepSpectrum
public import Papers.arxiv_2610_26613.ThreeSector

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full Two-Step Determinant, Real Singular Locus, and Genuinely Two-Step Spectral Points

Assembly of the full $56$-dimensional two-step determinant, determination of the real singular
locus $\Sigma = Z \cup S$, one-step specialization and invariant-image map $\pi$, general
octonion-pair invariants, exact right-eigenvalue residual minimization for two-step kernel
vectors, and the explicit genuinely two-step spectral point $(\lambda_1^*, \lambda_2^*)$ whose
products both lie outside the one-step right spectrum. All results are proved under standard
Lean axioms.

## Source correspondence

* `sections/04-determinant-and-locus.tex` (`arXiv:2610.26613v1`):
  `thm:two-step-determinant` (`eq:two-step-determinant`), `thm:real-locus`,
  `rem:one-step-specialization`, invariant-image map $\pi$, `cor:general-pairs`
  (`eq:general-pair-sphere`), `cor:neither-product` (`eq:right-eigenvalue-residual`,
  `eq:weighted-right-residual`), and `rem:new-spectrum-point`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix Quaternion TensorProduct
open TauCeti DivisionOctonionReal

namespace Papers.arxiv_2610_26613

local notation "𝕆" => DivisionOctonionReal
local notation "Im𝕆" => Subtype (fun x : 𝕆 ↦ x ∈ (CayleyDickson.imaginary ℝ : Submodule ℝ 𝕆))

/-! ### Full determinant and real singular locus (`thm:two-step-determinant`, `thm:real-locus`) -/

section DeterminantAndLocus

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ι : V ≃ₗᵢ[ℝ] Im𝕆)
local notation "W" => 𝕆 ⊗[ℝ] V

/-- Full $56$-dimensional two-step determinant formula (`thm:two-step-determinant`,
`eq:two-step-determinant`):
$\det_{56} P_{\mathbf{a}} = N^6 Q_{14}(a_0, x, y) (N + 4 a_0)^3 Q_{12}(a_0, x, y)^2$. -/
theorem det_twoStepPencil {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (a : Fin 4 → ℝ) :
    LinearMap.det (twoStepPencil ι u v a) =
      invN a ^ 6 * Q14Poly (a 0) (invX a) (invY a) *
        (invN a + 4 * a 0) ^ 3 * Q12Poly (a 0) (invX a) (invY a) ^ 2 := by
  rw [det_twoStepPencil_eq_mul ι huv a, detW1_eq ι huv a, detW3_eq_p3Poly_pow_three ι huv a,
    p3Poly_def, detW4_eq_sq_invN_mul_Q12 ι huv a]
  ring

/-- Full real singular locus $\Sigma = \{\mathbf{a} \in \mathbb{R}^4 : \ker P_{\mathbf{a}} \ne 0\}$
(`thm:real-locus`). -/
def singularLocus (u v : 𝕆) : Set (Fin 4 → ℝ) :=
  {a | LinearMap.ker (twoStepPencil ι u v a) ≠ ⊥}
/-- Defining formula for `singularLocus`. -/
theorem singularLocus_def (u v : 𝕆) :
    singularLocus ι u v = {a | LinearMap.ker (twoStepPencil ι u v a) ≠ ⊥} := (rfl)
/-- Membership criterion for `singularLocus`. -/
@[simp, grind =] theorem mem_singularLocus_iff {u v : 𝕆} {a : Fin 4 → ℝ} :
    a ∈ singularLocus ι u v ↔ LinearMap.ker (twoStepPencil ι u v a) ≠ ⊥ := Iff.rfl

/-- Fixed-sector singular locus $\Sigma_{\mathbf{1}}$. -/
def singularLocusW1 (u v : 𝕆) : Set (Fin 4 → ℝ) := {a | LinearMap.ker (pencilW1 ι u v a) ≠ ⊥}
/-- Defining formula for `singularLocusW1`. -/
theorem singularLocusW1_def (u v : 𝕆) :
    singularLocusW1 ι u v = {a | LinearMap.ker (pencilW1 ι u v a) ≠ ⊥} := (rfl)
/-- Membership criterion for `singularLocusW1`. -/
@[simp, grind =] theorem mem_singularLocusW1_iff {u v : 𝕆} {a : Fin 4 → ℝ} :
    a ∈ singularLocusW1 ι u v ↔ LinearMap.ker (pencilW1 ι u v a) ≠ ⊥ := Iff.rfl

/-- Three-sector singular locus $\Sigma_{\mathbf{3}}$. -/
def singularLocusW3 {u v : 𝕆} (huv : IsOrthonormalImagPair u v) : Set (Fin 4 → ℝ) :=
  {a | LinearMap.ker (pencilW3 ι huv a) ≠ ⊥}
/-- Defining formula for `singularLocusW3`. -/
theorem singularLocusW3_def {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    singularLocusW3 ι huv = {a | LinearMap.ker (pencilW3 ι huv a) ≠ ⊥} := (rfl)
/-- Membership criterion for `singularLocusW3`. -/
@[simp, grind =] theorem mem_singularLocusW3_iff {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    {a : Fin 4 → ℝ} : a ∈ singularLocusW3 ι huv ↔ LinearMap.ker (pencilW3 ι huv a) ≠ ⊥ := Iff.rfl

/-- Four-sector singular locus $\Sigma_{\mathbf{4}}$. -/
def singularLocusW4 {u v : 𝕆} (huv : IsOrthonormalImagPair u v) : Set (Fin 4 → ℝ) :=
  {a | LinearMap.ker (pencilW4 ι huv a) ≠ ⊥}
/-- Defining formula for `singularLocusW4`. -/
theorem singularLocusW4_def {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    singularLocusW4 ι huv = {a | LinearMap.ker (pencilW4 ι huv a) ≠ ⊥} := (rfl)
/-- Membership criterion for `singularLocusW4`. -/
@[simp, grind =] theorem mem_singularLocusW4_iff {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    {a : Fin 4 → ℝ} : a ∈ singularLocusW4 ι huv ↔ LinearMap.ker (pencilW4 ι huv a) ≠ ⊥ := Iff.rfl

private lemma twoStepPencil_sectorsEquiv {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (a : Fin 4 → ℝ) (w₁ : sectorW1 ι u v) (w₃ : sectorW3 ι u v) (w₄ : sectorW4 ι u v) :
    twoStepPencil ι u v a (sectorsEquiv ι huv (w₁, w₃, w₄)) =
      sectorsEquiv ι huv (pencilW1 ι u v a w₁, pencilW3 ι huv a w₃, pencilW4 ι huv a w₄) := by
  simp [sectorsEquiv_apply, map_add, pencilW1_apply_coe, pencilW3_apply_coe, pencilW4_apply_coe]

/-- Sector direct-sum equivalence for $\ker P_{\mathbf{a}}$. -/
noncomputable def kerTwoStepEquiv {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (a : Fin 4 → ℝ) :
    LinearMap.ker (twoStepPencil ι u v a) ≃ₗ[ℝ]
      LinearMap.ker (pencilW1 ι u v a) × LinearMap.ker (pencilW3 ι huv a) ×
        LinearMap.ker (pencilW4 ι huv a) := by
  let e := sectorsEquiv ι huv
  refine
    { toFun := fun w ↦
        let t := e.symm w.1
        have ht : twoStepPencil ι u v a (e t) = 0 := by
          rw [e.apply_symm_apply]; exact LinearMap.mem_ker.mp w.2
        have h0 : (pencilW1 ι u v a t.1, pencilW3 ι huv a t.2.1, pencilW4 ι huv a t.2.2) = 0 := by
          apply e.injective
          rw [← twoStepPencil_sectorsEquiv ι huv a t.1 t.2.1 t.2.2, ht, map_zero]
        (⟨t.1, LinearMap.mem_ker.mpr (congrArg Prod.fst h0)⟩,
         ⟨t.2.1, LinearMap.mem_ker.mpr (congrArg (fun p ↦ p.2.1) h0)⟩,
         ⟨t.2.2, LinearMap.mem_ker.mpr (congrArg (fun p ↦ p.2.2) h0)⟩)
      invFun := fun p ↦
        ⟨e (p.1.1, p.2.1.1, p.2.2.1), by
          rw [LinearMap.mem_ker, twoStepPencil_sectorsEquiv ι huv a, LinearMap.mem_ker.mp p.1.2,
            LinearMap.mem_ker.mp p.2.1.2, LinearMap.mem_ker.mp p.2.2.2]
          exact map_zero e⟩
      map_add' := fun _ _ ↦ Prod.ext (Subtype.ext (by simp [e]))
        (Prod.ext (Subtype.ext (by simp [e])) (Subtype.ext (by simp [e])))
      map_smul' := fun _ _ ↦ Prod.ext (Subtype.ext (by simp [e]))
        (Prod.ext (Subtype.ext (by simp [e])) (Subtype.ext (by simp [e])))
      left_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1)
      right_inv := fun p ↦ by
        have h := e.symm_apply_apply (p.1.1, p.2.1.1, p.2.2.1)
        exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
          (Prod.ext (Subtype.ext (congrArg (fun q ↦ q.2.1) h))
            (Subtype.ext (congrArg (fun q ↦ q.2.2) h))) }

/-- Dimension additivity $\dim_{\mathbb{R}} \ker P_{\mathbf{a}} =
\dim_{\mathbb{R}} \ker(P_{\mathbf{a}}|_{W_{\mathbf{1}}}) +
\dim_{\mathbb{R}} \ker(P_{\mathbf{a}}|_{W_{\mathbf{3}}}) +
\dim_{\mathbb{R}} \ker(P_{\mathbf{a}}|_{W_{\mathbf{4}}})$. -/
theorem finrank_ker_twoStepPencil_eq_add_sectors {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (a : Fin 4 → ℝ) :
    Module.finrank ℝ (LinearMap.ker (twoStepPencil ι u v a)) =
      Module.finrank ℝ (LinearMap.ker (pencilW1 ι u v a)) +
        Module.finrank ℝ (LinearMap.ker (pencilW3 ι huv a)) +
        Module.finrank ℝ (LinearMap.ker (pencilW4 ι huv a)) := by
  have := finiteDimensional_of_iso ι
  rw [(kerTwoStepEquiv ι huv a).finrank_eq, Module.finrank_prod, Module.finrank_prod, add_assoc]

/-- Nontriviality of $\ker P_{\mathbf{a}}$ decomposes across the three sectors
$W_{\mathbf{1}}, W_{\mathbf{3}}, W_{\mathbf{4}}$ (`thm:real-locus`). -/
theorem ker_twoStepPencil_ne_bot_iff_sectors {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (a : Fin 4 → ℝ) :
    LinearMap.ker (twoStepPencil ι u v a) ≠ ⊥ ↔
      LinearMap.ker (pencilW1 ι u v a) ≠ ⊥ ∨ LinearMap.ker (pencilW3 ι huv a) ≠ ⊥ ∨
        LinearMap.ker (pencilW4 ι huv a) ≠ ⊥ := by
  have := finiteDimensional_of_iso ι
  simp only [ne_eq, ← Submodule.finrank_eq_zero, finrank_ker_twoStepPencil_eq_add_sectors ι huv a]
  omega

/-- Part (i) of `thm:real-locus`: $\Sigma_{\mathbf{1}} = Z$. -/
theorem singularLocusW1_eq {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    singularLocusW1 ι u v = locusZ :=
  Set.ext fun a ↦ ker_pencilW1_ne_bot_iff ι huv a

/-- Part (i) of `thm:real-locus`: $\Sigma_{\mathbf{3}} = S$. -/
theorem singularLocusW3_eq {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    singularLocusW3 ι huv = sphereS :=
  Set.ext fun a ↦ ker_pencilW3_ne_bot_iff ι huv a

/-- Face characterization (`thm:real-locus`): $\Sigma \cap \{a_3 = 0\} = Z \cap \{a_3 = 0\}$. -/
theorem singularLocus_inter_a3_zero {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    singularLocus ι u v ∩ {a | a 3 = 0} = locusZ ∩ {a | a 3 = 0} := by
  ext a
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_singularLocus_iff,
    ← ker_pencilW1_ne_bot_iff ι huv a]
  exact ⟨fun ⟨hker, ha3⟩ ↦ ⟨(ker_pencilW1_ne_bot_iff_of_a3_zero ι huv ha3).mpr hker, ha3⟩,
    fun ⟨h1, ha3⟩ ↦ ⟨(ker_pencilW1_ne_bot_iff_of_a3_zero ι huv ha3).mp h1, ha3⟩⟩

/-- Part (i) of `thm:real-locus`: $\Sigma_{\mathbf{4}} \subset Z \cap \{a_3 = 0\}$. -/
theorem singularLocusW4_subset {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    singularLocusW4 ι huv ⊆ locusZ ∩ {a | a 3 = 0} := fun a ha ↦ by
  have ha3 : a 3 = 0 := by_contra fun hne ↦ ha (ker_pencilW4_eq_bot ι huv hne)
  exact singularLocus_inter_a3_zero ι huv ▸
    ⟨(ker_twoStepPencil_ne_bot_iff_sectors ι huv a).mpr (Or.inr (Or.inr ha)), ha3⟩

/-- Part (ii) of `thm:real-locus`: $\Sigma = Z \cup S$. -/
theorem singularLocus_eq {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    singularLocus ι u v = locusZ ∪ sphereS := by
  ext a
  rw [mem_singularLocus_iff, ker_twoStepPencil_ne_bot_iff_sectors ι huv a,
    ker_pencilW1_ne_bot_iff ι huv a, ker_pencilW3_ne_bot_iff ι huv a, Set.mem_union]
  exact ⟨fun h ↦ h.elim Or.inl fun h' ↦ h'.elim Or.inr fun h4 ↦
    Or.inl (singularLocusW4_subset ι huv h4).1,
    fun h ↦ h.elim Or.inl fun hS ↦ Or.inr (Or.inl hS)⟩

end DeterminantAndLocus

/-! ### One-step specialization and invariant-image map (`rem:one-step-specialization`) -/

section OneStepSpecialization

/-- Specialization of $Q_{14}$ at $y = 0$ in terms of $|p_{\mathbf{6}}(a_0, \sqrt{x})|^2$
(`rem:one-step-specialization`). -/
theorem Q14Poly_y_zero_eq_p6 (a₀ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    Q14Poly a₀ x 0 =
      (a₀ ^ 2 + x + 4 * a₀) * p1Tilde a₀ x * ‖p6Poly a₀ (Real.sqrt x)‖ ^ 2 := by
  rw [Q14Poly_y_zero, norm_sq_p6Poly, Real.sq_sqrt hx]

/-- Specialization of $Q_{12}$ at $y = 0$ in terms of $|p_{\mathbf{6}}(a_0, \sqrt{x})|^2$
(`rem:one-step-specialization`). -/
theorem Q12Poly_y_zero_eq_p6 (a₀ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    Q12Poly a₀ x 0 =
      (a₀ ^ 2 + x + 4 * a₀) ^ 2 * ‖p6Poly a₀ (Real.sqrt x)‖ ^ 2 := by
  rw [Q12Poly_y_zero_eq_E8, norm_sq_p6Poly, Real.sq_sqrt hx]

/-- Strict positivity $|p_{\mathbf{6}}(a_0, \sqrt{x})|^2 > 0$ for $x > 0$
(`rem:one-step-specialization`). -/
theorem norm_sq_p6Poly_sqrt_pos (a₀ : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < ‖p6Poly a₀ (Real.sqrt x)‖ ^ 2 := by
  rw [norm_sq_p6Poly, Real.sq_sqrt hx.le]; exact E8Poly_pos hx

/-- Invariant-image map $\pi(\mathbf{a}) = (a_0, x(\mathbf{a}), y(\mathbf{a}))$. -/
def invariantImageMap (a : Fin 4 → ℝ) : ℝ × ℝ × ℝ := (a 0, invX a, invY a)
/-- Defining formula for `invariantImageMap`. -/
theorem invariantImageMap_def (a : Fin 4 → ℝ) :
    invariantImageMap a = (a 0, invX a, invY a) := (rfl)

/-- Invariant image of the $3$-sphere $S$ is the parabolic cylinder region
$\{(a_0, x, y) : x, y \ge 0,\; x + y = 4 - (a_0 + 2)^2\}$. -/
theorem invariantImageMap_sphereS :
    invariantImageMap '' sphereS =
      {p : ℝ × ℝ × ℝ | 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.2.1 + p.2.2 = 4 - (p.1 + 2) ^ 2} := by
  ext ⟨a₀, x, y⟩
  simp only [Set.mem_image, Set.mem_ofPred_eq, mem_sphereS_iff, invariantImageMap_def,
    Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, rfl, rfl, rfl⟩
    refine ⟨by rw [invX_def]; positivity, by rw [invY_def]; positivity, ?_⟩
    rw [invX_def, invY_def]; linarith
  · rintro ⟨hx, hy, hsum⟩
    refine ⟨![a₀, Real.sqrt x, 0, Real.sqrt y], ?_, rfl, ?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [Real.sq_sqrt hx, Real.sq_sqrt hy]; linarith
    · simp only [invX_def, Matrix.cons_val_one, Matrix.cons_val]
      rw [Real.sq_sqrt hx]; ring
    · simp only [invY_def, Matrix.cons_val]; rw [Real.sq_sqrt hy]

/-- Boundary trace $y = 0$ of the invariant image of $\Sigma$: it is the image of the level-$1$
slice locus $\mathcal{L}$ under $(\mu, Q) \mapsto (\mu, Q^2, 0)$. -/
theorem invariantImageMap_trace_y_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    invariantImageMap '' (singularLocus ι u v ∩ {a | a 3 = 0}) =
      {p : ℝ × ℝ × ℝ | p.2.2 = 0 ∧ ∃ Q : ℝ, p.2.1 = Q ^ 2 ∧ (p.1, Q) ∈ sliceLocus} := by
  ext ⟨a₀, x, y⟩
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_singularLocus_iff,
    invariantImageMap_def, Prod.mk.injEq]
  have hface_iff (a : Fin 4 → ℝ) (ha3 : a 3 = 0) :
      LinearMap.ker (twoStepPencil ι u v a) ≠ ⊥ ↔ (a 0, Real.sqrt (invX a)) ∈ sliceLocus := by
    rw [← mem_rightSpectrum_slice_iff ι (norm_faceUnit ι huv a), mem_rightSpectrum_iff,
      twoStepPencil_eq_slicePencil_sub ι huv ha3]
    constructor
    · intro hne
      obtain ⟨w, hwker, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero] at hwker
      exact ⟨w, hw0, (structureOp_eq_octRightMul_slice_iff ι _ _ _ w).mpr hwker⟩
    · rintro ⟨w, hw0, hspec⟩ hbot
      have hwker : w ∈ LinearMap.ker (slicePencil ι (faceUnit ι huv a)
          (Real.sqrt (invX a)) - a 0 • LinearMap.id) := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          sub_eq_zero]
        exact (structureOp_eq_octRightMul_slice_iff ι _ _ _ w).mp hspec
      exact hw0 ((Submodule.mem_bot ℝ).mp (hbot ▸ hwker))
  constructor
  · rintro ⟨a, ⟨hker, ha3⟩, rfl, rfl, rfl⟩
    exact ⟨by rw [invY_def, ha3]; ring, Real.sqrt (invX a),
      (Real.sq_sqrt (by rw [invX_def]; positivity)).symm, (hface_iff a ha3).mp hker⟩
  · rintro ⟨rfl, Q, rfl, hQ⟩
    let a : Fin 4 → ℝ := ![a₀, Q, 0, 0]
    have hX : invX a = Q ^ 2 := by simp [a, invX_def]
    have habs : (a₀, |Q|) ∈ sliceLocus := by
      rcases abs_cases Q with ⟨h, _⟩ | ⟨h, _⟩
      · rwa [h]
      · rwa [h, sliceLocus_even]
    refine ⟨a, ⟨(hface_iff a rfl).mpr ?_, rfl⟩, rfl, hX, by simp [a, invY_def]⟩
    simpa [a, hX, Real.sqrt_sq_eq_abs] using habs

end OneStepSpecialization

/-! ### General octonion pairs (`cor:general-pairs`) -/

section GeneralPairs

/-- Real part invariant $a_0(\lambda_1, \lambda_2) = \mathrm{Re}(\lambda_1 \lambda_2)$. -/
def pairInvA0 (lam₁ lam₂ : 𝕆) : ℝ := octRe (lam₁ * lam₂)
/-- Defining formula for `pairInvA0`. -/
theorem pairInvA0_def (lam₁ lam₂ : 𝕆) : pairInvA0 lam₁ lam₂ = octRe (lam₁ * lam₂) := (rfl)

/-- Norm-squared invariant $N(\lambda_1, \lambda_2) = \|\lambda_1\|^2 \|\lambda_2\|^2$. -/
noncomputable def pairInvN (lam₁ lam₂ : 𝕆) : ℝ := ‖lam₁‖ ^ 2 * ‖lam₂‖ ^ 2
/-- Defining formula for `pairInvN`. -/
theorem pairInvN_def (lam₁ lam₂ : 𝕆) : pairInvN lam₁ lam₂ = ‖lam₁‖ ^ 2 * ‖lam₂‖ ^ 2 := (rfl)

/-- Gram determinant invariant
$y(\lambda_1, \lambda_2) = \|\mathrm{Im}\,\lambda_1\|^2 \|\mathrm{Im}\,\lambda_2\|^2 -
\langle\mathrm{Im}\,\lambda_1, \mathrm{Im}\,\lambda_2\rangle^2$. -/
noncomputable def pairInvY (lam₁ lam₂ : 𝕆) : ℝ :=
  ‖octIm lam₁‖ ^ 2 * ‖octIm lam₂‖ ^ 2 - ⟪octIm lam₁, octIm lam₂⟫_ℝ ^ 2
/-- Defining formula for `pairInvY`. -/
theorem pairInvY_def (lam₁ lam₂ : 𝕆) :
    pairInvY lam₁ lam₂ = ‖octIm lam₁‖ ^ 2 * ‖octIm lam₂‖ ^ 2 - ⟪octIm lam₁, octIm lam₂⟫_ℝ ^ 2 :=
  (rfl)

/-- Transverse invariant $x(\lambda_1, \lambda_2) = N - a_0^2 - y$. -/
noncomputable def pairInvX (lam₁ lam₂ : 𝕆) : ℝ :=
  pairInvN lam₁ lam₂ - pairInvA0 lam₁ lam₂ ^ 2 - pairInvY lam₁ lam₂
/-- Defining formula for `pairInvX`. -/
theorem pairInvX_def (lam₁ lam₂ : 𝕆) :
    pairInvX lam₁ lam₂ = pairInvN lam₁ lam₂ - pairInvA0 lam₁ lam₂ ^ 2 - pairInvY lam₁ lam₂ := (rfl)

/-- In an adapted frame, the reduced coordinates realize all four intrinsic pair invariants. -/
theorem pairInv_eq_reducedCoords {u v lam₁ lam₂ : 𝕆} {μ₁ Q₁ μ₂ α β : ℝ}
    (huv : IsOrthonormalImagPair u v) (h₁ : lam₁ = μ₁ • (1 : 𝕆) + Q₁ • u)
    (h₂ : lam₂ = μ₂ • (1 : 𝕆) + α • u + β • v) :
    reducedCoords μ₁ Q₁ μ₂ α β 0 = pairInvA0 lam₁ lam₂ ∧
      invN (reducedCoords μ₁ Q₁ μ₂ α β) = pairInvN lam₁ lam₂ ∧
      invY (reducedCoords μ₁ Q₁ μ₂ α β) = pairInvY lam₁ lam₂ ∧
      invX (reducedCoords μ₁ Q₁ μ₂ α β) = pairInvX lam₁ lam₂ := by
  have ha0 := (reducedCoords_zero_eq huv h₁ h₂).1
  have hN := invN_reducedCoords huv h₁ h₂
  have hY := (invY_reducedCoords_intrinsic huv h₁ h₂).1
  exact ⟨ha0, hN, hY, by rw [invX_eq_invN_sub_sub, hN, ha0, hY, pairInvX_def, pairInvN_def,
    pairInvA0_def, pairInvY_def]⟩

/-- Sphere characterization (`eq:general-pair-sphere`):
$\|\lambda_2 \lambda_1 + 2\| = 2 \iff \|\lambda_1\|^2 \|\lambda_2\|^2 +
4 \mathrm{Re}(\lambda_1 \lambda_2) = 0$. -/
theorem norm_mul_add_two_eq_two_iff (lam₁ lam₂ : 𝕆) :
    ‖lam₂ * lam₁ + (2 : 𝕆)‖ = 2 ↔
      ‖lam₁‖ ^ 2 * ‖lam₂‖ ^ 2 + 4 * octRe (lam₁ * lam₂) = 0 := by
  have h2 : (2 : 𝕆) = (2 : ℝ) • (1 : 𝕆) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul, one_add_one_eq_two]
  have hsq : ‖lam₂ * lam₁ + (2 : 𝕆)‖ ^ 2 =
      ‖lam₁‖ ^ 2 * ‖lam₂‖ ^ 2 + 4 * octRe (lam₁ * lam₂) + 4 := by
    rw [norm_add_sq_real, norm_mul, mul_pow, h2, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), norm_one, mul_one, real_inner_smul_right,
      inner_oct_eq_re_mul_star, star_one, mul_one, octRe_def, CayleyDickson.re_mul_comm,
      ← octRe_def]
    ring
  rw [show (‖lam₂ * lam₁ + (2 : 𝕆)‖ = 2 ↔ ‖lam₂ * lam₁ + (2 : 𝕆)‖ ^ 2 = 4) from
    ⟨fun h ↦ by rw [h]; norm_num, fun h ↦ by nlinarith [norm_nonneg (lam₂ * lam₁ + (2 : 𝕆))]⟩,
    hsq]
  constructor <;> intro h <;> linarith

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ι : V ≃ₗᵢ[ℝ] Im𝕆)
local notation "W" => 𝕆 ⊗[ℝ] V

/-- Part (1) of `cor:general-pairs`: full $56$-dimensional determinant of
$h - R_{\lambda_2} R_{\lambda_1}$ for every octonion pair $(\lambda_1, \lambda_2)$. -/
theorem det_twoStepOp (lam₁ lam₂ : 𝕆) :
    LinearMap.det (twoStepOp ι lam₁ lam₂) =
      pairInvN lam₁ lam₂ ^ 6 *
        Q14Poly (pairInvA0 lam₁ lam₂) (pairInvX lam₁ lam₂) (pairInvY lam₁ lam₂) *
        (pairInvN lam₁ lam₂ + 4 * pairInvA0 lam₁ lam₂) ^ 3 *
        Q12Poly (pairInvA0 lam₁ lam₂) (pairInvX lam₁ lam₂) (pairInvY lam₁ lam₂) ^ 2 := by
  obtain ⟨u, v, μ₁, Q₁, μ₂, α, β, huv, h₁, h₂⟩ := exists_adapted_frame lam₁ lam₂
  obtain ⟨ha0, hN, hY, hX⟩ := pairInv_eq_reducedCoords huv h₁ h₂
  rw [twoStepOp_eq_twoStepPencil huv h₁ h₂ ι, det_twoStepPencil ι huv, ha0, hN, hX, hY]

/-- Part (2) of `cor:general-pairs` (adapted-frame reduced-point form):
$h(w) = (w \lambda_1) \lambda_2$ has a nonzero solution iff the reduced point lies in $Z \cup S$.
-/
theorem exists_nonzero_twoStep_iff_adapted {u v lam₁ lam₂ : 𝕆} {μ₁ Q₁ μ₂ α β : ℝ}
    (huv : IsOrthonormalImagPair u v) (h₁ : lam₁ = μ₁ • (1 : 𝕆) + Q₁ • u)
    (h₂ : lam₂ = μ₂ • (1 : 𝕆) + α • u + β • v) :
    (∃ w : W, w ≠ 0 ∧ structureOp ι w = octRightMul V lam₂ (octRightMul V lam₁ w)) ↔
      reducedCoords μ₁ Q₁ μ₂ α β ∈ locusZ ∪ sphereS := by
  rw [← hasTwoStepSolution_def, hasTwoStepSolution_iff_ker_ne_bot,
    twoStepOp_eq_twoStepPencil huv h₁ h₂ ι, ← mem_singularLocus_iff, singularLocus_eq ι huv]

/-- Part (2) of `cor:general-pairs` (intrinsic form):
$h(w) = (w \lambda_1) \lambda_2$ has a nonzero solution iff $Q_{14}(a_0, x, y) = 0$ or
$\|\lambda_2 \lambda_1 + 2\| = 2$. -/
theorem exists_nonzero_twoStep_iff (lam₁ lam₂ : 𝕆) :
    (∃ w : W, w ≠ 0 ∧ structureOp ι w = octRightMul V lam₂ (octRightMul V lam₁ w)) ↔
      Q14Poly (pairInvA0 lam₁ lam₂) (pairInvX lam₁ lam₂) (pairInvY lam₁ lam₂) = 0 ∨
        ‖lam₂ * lam₁ + (2 : 𝕆)‖ = 2 := by
  obtain ⟨u, v, μ₁, Q₁, μ₂, α, β, huv, h₁, h₂⟩ := exists_adapted_frame lam₁ lam₂
  obtain ⟨ha0, hN, hY, hX⟩ := pairInv_eq_reducedCoords huv h₁ h₂
  have hS : reducedCoords μ₁ Q₁ μ₂ α β ∈ sphereS ↔
      invN (reducedCoords μ₁ Q₁ μ₂ α β) + 4 * reducedCoords μ₁ Q₁ μ₂ α β 0 = 0 := by
    rw [mem_sphereS_iff, invN_def, invX_def, invY_def]; constructor <;> intro h <;> linarith
  rw [exists_nonzero_twoStep_iff_adapted ι huv h₁ h₂, Set.mem_union, mem_locusZ_iff, hS,
    norm_mul_add_two_eq_two_iff, ha0, hX, hY, hN, pairInvN_def, pairInvA0_def]

/-- Part (3) of `cor:general-pairs`: if $\mathrm{Im}\,\lambda_1$ and $\mathrm{Im}\,\lambda_2$ are
linearly independent, then $a_3 \ne 0$ and the $W_{\mathbf{4}}$ block is invertible. -/
theorem isUnit_pencilW4_of_linearIndependent_im {u v lam₁ lam₂ : 𝕆} {μ₁ Q₁ μ₂ α β : ℝ}
    (huv : IsOrthonormalImagPair u v) (h₁ : lam₁ = μ₁ • (1 : 𝕆) + Q₁ • u)
    (h₂ : lam₂ = μ₂ • (1 : 𝕆) + α • u + β • v)
    (hli : LinearIndependent ℝ ![octIm lam₁, octIm lam₂]) :
    reducedCoords μ₁ Q₁ μ₂ α β 3 ≠ 0 ∧
      IsUnit (pencilW4 ι huv (reducedCoords μ₁ Q₁ μ₂ α β)) := by
  have hy : invY (reducedCoords μ₁ Q₁ μ₂ α β) ≠ 0 :=
    mt (invY_reducedCoords_eq_zero_iff huv h₁ h₂).mp (not_not.mpr hli)
  have ha3 : reducedCoords μ₁ Q₁ μ₂ α β 3 ≠ 0 := fun h0 ↦ hy (by rw [invY_def, h0]; ring)
  exact ⟨ha3, isUnit_pencilW4 ι huv ha3⟩

end GeneralPairs

/-! ### Right-eigenvalue residual minimization (`cor:neither-product`) -/

section NeitherProduct

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ι : V ≃ₗᵢ[ℝ] Im𝕆)
local notation "W" => 𝕆 ⊗[ℝ] V

private lemma projPlus_add_projMinus_apply (u v : 𝕆) (w : W) :
    projPlus V u v w + projMinus V u v w = w := by
  simpa only [LinearMap.add_apply, LinearMap.id_apply] using
    LinearMap.congr_fun (projPlus_add_projMinus (V := V) u v) w

private lemma projPlus_of_mem_halfPlus {u v : 𝕆} {w : W} (hw : w ∈ halfPlus V u v) :
    projPlus V u v w = w ∧ projMinus V u v w = 0 := by
  obtain ⟨y, rfl⟩ := (range_projPlus (V := V) u v).symm ▸ hw
  exact ⟨LinearMap.congr_fun (projPlus_comp_projPlus (V := V) u v) y,
    LinearMap.congr_fun (projMinus_comp_projPlus (V := V) u v) y⟩

private lemma projMinus_of_mem_halfMinus {u v : 𝕆} {w : W} (hw : w ∈ halfMinus V u v) :
    projPlus V u v w = 0 ∧ projMinus V u v w = w := by
  obtain ⟨y, rfl⟩ := (range_projMinus (V := V) u v).symm ▸ hw
  exact ⟨LinearMap.congr_fun (projPlus_comp_projMinus (V := V) u v) y,
    LinearMap.congr_fun (projMinus_comp_projMinus (V := V) u v) y⟩

private lemma norm_sq_eq_projPlus_add_projMinus (u v : 𝕆) (w : W) :
    ‖w‖ ^ 2 = ‖projPlus V u v w‖ ^ 2 + ‖projMinus V u v w‖ ^ 2 := by
  have horth : ⟪projPlus V u v w, projMinus V u v w⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal (halfPlus V u v) _).mp
      ((halfMinus_eq_orthogonal_halfPlus (V := V) u v) ▸
        ((range_projMinus (V := V) u v) ▸ LinearMap.mem_range_self _ w))
      _ ((range_projPlus (V := V) u v) ▸ LinearMap.mem_range_self _ w)
  conv_lhs => rw [← projPlus_add_projMinus_apply u v w]
  rw [norm_add_sq_real, horth, mul_zero, add_zero]

private lemma inner_octRightMul_subHA_subBB {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (p q : 𝕆) {x y : W} (hx : x ∈ subHA ι u v) (hy : y ∈ subBB ι u v) :
    ⟪octRightMul V p x, octRightMul V q y⟫_ℝ = 0 := by
  rw [subHA_def] at hx; rw [subBB_def] at hy
  obtain ⟨zx, rfl⟩ := hx; obtain ⟨zy, rfl⟩ := hy
  induction zx using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, inner_add_left, ha, hb, add_zero]
  | tmul px vx =>
    induction zy using TensorProduct.inductionOn with
    | add c d hc hd => simp only [map_add, inner_add_right, hc, hd, add_zero]
    | tmul py vy =>
      have hv : ⟪vx.1, vy.1⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal (subA ι u v) _).mp
          ((subB_eq_orthogonal_subA ι huv) ▸ vy.2) vx.1 vx.2
      simp only [TensorProduct.map_tmul, Submodule.coe_subtype, octRightMul_tmul,
        TensorProduct.inner_tmul, hv, mul_zero]

private lemma norm_sq_qHat_sub_qCheck {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (a : Fin 4 → ℝ) :
    ‖qHatOct u v a - qCheckOct u v a‖ ^ 2 = 4 * a 3 ^ 2 := by
  obtain ⟨_, _, hnu, hnv, _⟩ := (isOrthonormalImagPair_def u v).mp huv
  have hdiff : qHatOct u v a - qCheckOct u v a = (2 * a 3) • (u * v) := by
    rw [qHatOct_def, qCheckOct_def]; module
  rw [hdiff, norm_smul, norm_mul u v, hnu, hnv, mul_one, mul_one, Real.norm_eq_abs, sq_abs]
  ring

private lemma sector_decomp_ker {u v : 𝕆} (huv : IsOrthonormalImagPair u v) {a : Fin 4 → ℝ}
    {w w₁ w₃ w₄ : W} (hw₁ : w₁ ∈ sectorW1 ι u v) (hw₃ : w₃ ∈ sectorW3 ι u v)
    (hw₄ : w₄ ∈ sectorW4 ι u v) (hw_eq : w = w₁ + w₃ + w₄)
    (hwker : twoStepPencil ι u v a w = 0) :
    pencilW1 ι u v a ⟨w₁, hw₁⟩ = 0 ∧ pencilW3 ι huv a ⟨w₃, hw₃⟩ = 0 ∧
      pencilW4 ι huv a ⟨w₄, hw₄⟩ = 0 := by
  have hp : (pencilW1 ι u v a ⟨w₁, hw₁⟩, pencilW3 ι huv a ⟨w₃, hw₃⟩,
      pencilW4 ι huv a ⟨w₄, hw₄⟩) = 0 :=
    (sectorsEquiv ι huv).injective (by
      rw [← twoStepPencil_sectorsEquiv ι huv a, sectorsEquiv_apply, ← hw_eq, hwker, map_zero])
  exact ⟨congrArg Prod.fst hp, congrArg (fun p ↦ p.2.1) hp, congrArg (fun p ↦ p.2.2) hp⟩

private lemma projPlus_projMinus_of_sectorW1 {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    {w₁ : W} (hw₁ : w₁ ∈ sectorW1 ι u v) :
    projPlus V u v w₁ ∈ subHA ι u v ∧
      projMinus V u v w₁ ∈ LinearMap.range (epsilonElemLinear ι u v) := by
  rw [sectorW1_eq_subHA_sup_range_epsilonElem ι huv] at hw₁
  obtain ⟨xA, hxA, xE, hxE, rfl⟩ := Submodule.mem_sup.mp hw₁
  have hxA_p : xA ∈ halfPlus V u v :=
    (subHA_sup_subHB_eq_halfPlus ι huv ▸ le_sup_left : subHA ι u v ≤ halfPlus V u v) hxA
  have hxE_B : xE ∈ subBB ι u v := by
    obtain ⟨γ, rfl⟩ := hxE; rw [epsilonElemLinear_apply]; exact epsilonElem_mem_subBB ι huv γ
  have hxE_m : xE ∈ halfMinus V u v :=
    (subBA_sup_subBB_eq_halfMinus ι huv ▸ le_sup_right : subBB ι u v ≤ halfMinus V u v) hxE_B
  rw [map_add, map_add, (projPlus_of_mem_halfPlus hxA_p).1, (projMinus_of_mem_halfMinus hxE_m).1,
    add_zero, (projPlus_of_mem_halfPlus hxA_p).2, (projMinus_of_mem_halfMinus hxE_m).2, zero_add]
  exact ⟨hxA, hxE⟩

/-- Weighted right-eigenvalue residual identity (`eq:weighted-right-residual`):
$\|h(w) - w \lambda\|^2 = \|\Pi_+ w\|^2 \|\hat{q} - \lambda\|^2 +
\|\Pi_- w\|^2 \|\check{q} - \lambda\|^2$ for every $w \in \ker P_{\mathbf{a}}$ and
$\lambda \in \mathbb{O}$. -/
theorem weighted_right_residual {u v : 𝕆} (huv : IsOrthonormalImagPair u v) {a : Fin 4 → ℝ}
    {w : W} (hwker : twoStepPencil ι u v a w = 0) (lam : 𝕆) :
    ‖structureOp ι w - octRightMul V lam w‖ ^ 2 =
      ‖projPlus V u v w‖ ^ 2 * ‖qHatOct u v a - lam‖ ^ 2 +
        ‖projMinus V u v w‖ ^ 2 * ‖qCheckOct u v a - lam‖ ^ 2 := by
  have hsplit : structureOp ι w - octRightMul V lam w =
      octRightMul V (qHatOct u v a - lam) (projPlus V u v w) +
        octRightMul V (qCheckOct u v a - lam) (projMinus V u v w) := by
    have hhw : structureOp ι w =
        octRightMul V (qHatOct u v a) (projPlus V u v w) +
          octRightMul V (qCheckOct u v a) (projMinus V u v w) := by
      have h := LinearMap.congr_fun (twoStepPencil_eq_halves ι huv a) w
      rw [hwker] at h
      simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h
      rw [sub_sub] at h
      exact sub_eq_zero.mp h.symm
    have hlam : octRightMul V lam w =
        octRightMul V lam (projPlus V u v w) + octRightMul V lam (projMinus V u v w) := by
      rw [← map_add, projPlus_add_projMinus_apply]
    rw [hhw, hlam, octRightMul_sub, octRightMul_sub]
    simp only [LinearMap.sub_apply]; abel
  by_cases ha3 : a 3 = 0
  · have hqeq : qCheckOct u v a = qHatOct u v a := by rw [qHatOct_def, qCheckOct_def, ha3]; simp
    have hdiff : structureOp ι w - octRightMul V lam w = octRightMul V (qHatOct u v a - lam) w := by
      rw [hsplit, hqeq, ← map_add, projPlus_add_projMinus_apply]
    rw [hdiff, hqeq, norm_octRightMul, mul_pow, norm_sq_eq_projPlus_add_projMinus u v w]; ring
  · obtain ⟨⟨w₁, w₃, w₄⟩, hw_eq⟩ := (sectorsEquiv ι huv).surjective w
    have hsec := sector_decomp_ker ι huv w₁.2 w₃.2 w₄.2
      (sectorsEquiv_apply ι huv w₁ w₃ w₄ ▸ hw_eq.symm) hwker
    have hw4_0 : w₄ = 0 := by
      have hmem : w₄ ∈ LinearMap.ker (pencilW4 ι huv a) := LinearMap.mem_ker.mpr hsec.2.2
      rwa [ker_pencilW4_eq_bot ι huv ha3, Submodule.mem_bot] at hmem
    have hw_13 : w = w₁.1 + w₃.1 := by
      rw [← hw_eq, sectorsEquiv_apply, hw4_0, Submodule.coe_zero, add_zero]
    have h1 := projPlus_projMinus_of_sectorW1 ι huv w₁.2
    have h3_m : w₃.1 ∈ halfMinus V u v := sectorW3_le_halfMinus ι huv w₃.2
    have hp_w : projPlus V u v w ∈ subHA ι u v := by
      rw [hw_13, map_add, (projMinus_of_mem_halfMinus h3_m).1, add_zero]; exact h1.1
    have hm_w : projMinus V u v w ∈ subBB ι u v := by
      rw [hw_13, map_add, (projMinus_of_mem_halfMinus h3_m).2]
      obtain ⟨γ, hγ⟩ := h1.2
      rw [epsilonElemLinear_apply] at hγ
      exact Submodule.add_mem _ (hγ ▸ epsilonElem_mem_subBB ι huv γ)
        (sectorW3_le_subBB ι huv w₃.2)
    rw [hsplit, norm_add_sq_real, inner_octRightMul_subHA_subBB ι huv _ _ hp_w hm_w,
      mul_zero, add_zero, norm_octRightMul, norm_octRightMul, mul_pow, mul_pow]
    ring

private lemma weighted_residual_complete_square {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    {a : Fin 4 → ℝ} {w : W} (hw0 : w ≠ 0) (hwker : twoStepPencil ι u v a w = 0) (lam : 𝕆) :
    ‖structureOp ι w - octRightMul V lam w‖ ^ 2 =
      (‖projPlus V u v w‖ ^ 2 + ‖projMinus V u v w‖ ^ 2) *
          ‖lam - ((‖projPlus V u v w‖ ^ 2 / (‖projPlus V u v w‖ ^ 2 + ‖projMinus V u v w‖ ^ 2)) •
              qHatOct u v a +
            (‖projMinus V u v w‖ ^ 2 / (‖projPlus V u v w‖ ^ 2 + ‖projMinus V u v w‖ ^ 2)) •
              qCheckOct u v a)‖ ^ 2 +
        4 * a 3 ^ 2 * ‖projPlus V u v w‖ ^ 2 * ‖projMinus V u v w‖ ^ 2 /
          (‖projPlus V u v w‖ ^ 2 + ‖projMinus V u v w‖ ^ 2) := by
  set α := ‖projPlus V u v w‖ ^ 2
  set β := ‖projMinus V u v w‖ ^ 2
  set p := qHatOct u v a
  set q := qCheckOct u v a
  set lamStar := (α / (α + β)) • p + (β / (α + β)) • q
  set d := lam - lamStar
  have hsum_ne : α + β ≠ 0 := by
    rw [← norm_sq_eq_projPlus_add_projMinus u v w]
    exact (sq_pos_of_pos (norm_pos_iff.mpr hw0)).ne'
  have hp_sub : p - lamStar = (β / (α + β)) • (p - q) := by
    have h1 : (1 : ℝ) - α / (α + β) = β / (α + β) := by field_simp; ring
    calc p - lamStar = ((1 : ℝ) - α / (α + β)) • p - (β / (α + β)) • q := by
          simp only [lamStar, sub_smul, one_smul]; abel
      _ = (β / (α + β)) • (p - q) := by rw [h1, smul_sub]
  have hq_sub : q - lamStar = (-(α / (α + β))) • (p - q) := by
    have h1 : (1 : ℝ) - β / (α + β) = α / (α + β) := by field_simp; ring
    calc q - lamStar = ((1 : ℝ) - β / (α + β)) • q - (α / (α + β)) • p := by
          simp only [lamStar, sub_smul, one_smul]; abel
      _ = (-(α / (α + β))) • (p - q) := by rw [h1, neg_smul, smul_sub]; abel
  have hcross : α * ⟪p - lamStar, d⟫_ℝ + β * ⟪q - lamStar, d⟫_ℝ = 0 := by
    rw [hp_sub, hq_sub, real_inner_smul_left, real_inner_smul_left]; ring
  have hconst : α * ‖p - lamStar‖ ^ 2 + β * ‖q - lamStar‖ ^ 2 =
      4 * a 3 ^ 2 * α * β / (α + β) := by
    rw [hp_sub, hq_sub, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs, norm_sq_qHat_sub_qCheck huv a]
    field_simp; ring
  have hw := weighted_right_residual ι huv hwker lam
  change ‖structureOp ι w - octRightMul V lam w‖ ^ 2 = α * ‖p - lam‖ ^ 2 + β * ‖q - lam‖ ^ 2 at hw
  rw [hw, show p - lam = (p - lamStar) - d by simp [d],
    show q - lam = (q - lamStar) - d by simp [d],
    norm_sub_sq_real (p - lamStar) d, norm_sub_sq_real (q - lamStar) d]
  linarith

/-- Value of the right-eigenvalue residual at the minimizer $\lambda_*$
(`cor:neither-product`, `eq:right-eigenvalue-residual`). -/
theorem right_eigenvalue_residual_at_minimizer {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    {a : Fin 4 → ℝ} {w : W} (hw0 : w ≠ 0) (hwker : twoStepPencil ι u v a w = 0) :
    let α := ‖projPlus V u v w‖ ^ 2
    let β := ‖projMinus V u v w‖ ^ 2
    let lamStar := (α / (α + β)) • qHatOct u v a + (β / (α + β)) • qCheckOct u v a
    ‖structureOp ι w - octRightMul V lamStar w‖ ^ 2 = 4 * a 3 ^ 2 * α * β / (α + β) := by
  intro α β lamStar
  rw [weighted_residual_complete_square ι huv hw0 hwker lamStar]
  simp [α, β, lamStar]

/-- Lower bound for the right-eigenvalue residual (`cor:neither-product`). -/
theorem right_eigenvalue_residual_le {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    {a : Fin 4 → ℝ} {w : W} (hw0 : w ≠ 0) (hwker : twoStepPencil ι u v a w = 0) (lam : 𝕆) :
    let α := ‖projPlus V u v w‖ ^ 2
    let β := ‖projMinus V u v w‖ ^ 2
    4 * a 3 ^ 2 * α * β / (α + β) ≤ ‖structureOp ι w - octRightMul V lam w‖ ^ 2 := by
  intro α β
  rw [weighted_residual_complete_square ι huv hw0 hwker lam]
  have hnn : 0 ≤ (α + β) * ‖lam - ((α / (α + β)) • qHatOct u v a +
      (β / (α + β)) • qCheckOct u v a)‖ ^ 2 := by positivity
  linarith

/-- Minimum characterization `IsLeast` for the right-eigenvalue residual
(`cor:neither-product`, `eq:right-eigenvalue-residual`). -/
theorem right_eigenvalue_residual_min {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    {a : Fin 4 → ℝ} {w : W} (hw0 : w ≠ 0) (hwker : twoStepPencil ι u v a w = 0) :
    let α := ‖projPlus V u v w‖ ^ 2
    let β := ‖projMinus V u v w‖ ^ 2
    IsLeast (Set.range fun lam : 𝕆 ↦ ‖structureOp ι w - octRightMul V lam w‖ ^ 2)
      (4 * a 3 ^ 2 * α * β / (α + β)) := by
  intro α β
  refine ⟨⟨(α / (α + β)) • qHatOct u v a + (β / (α + β)) • qCheckOct u v a,
      right_eigenvalue_residual_at_minimizer ι huv hw0 hwker⟩, ?_⟩
  rintro _ ⟨lam, rfl⟩
  exact right_eigenvalue_residual_le ι huv hw0 hwker lam

/-- Uniqueness of the minimizing octonion $\lambda_*$ (`cor:neither-product`). -/
theorem right_eigenvalue_residual_unique_min {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    {a : Fin 4 → ℝ} {w : W} (hw0 : w ≠ 0) (hwker : twoStepPencil ι u v a w = 0) (lam : 𝕆) :
    let α := ‖projPlus V u v w‖ ^ 2
    let β := ‖projMinus V u v w‖ ^ 2
    let lamStar := (α / (α + β)) • qHatOct u v a + (β / (α + β)) • qCheckOct u v a
    ‖structureOp ι w - octRightMul V lam w‖ ^ 2 = 4 * a 3 ^ 2 * α * β / (α + β) ↔
      lam = lamStar := by
  intro α β lamStar
  have hsum_pos : 0 < α + β := by
    rw [← norm_sq_eq_projPlus_add_projMinus u v w]
    exact sq_pos_of_pos (norm_pos_iff.mpr hw0)
  rw [weighted_residual_complete_square ι huv hw0 hwker lam]
  change (α + β) * ‖lam - lamStar‖ ^ 2 + 4 * a 3 ^ 2 * α * β / (α + β) =
      4 * a 3 ^ 2 * α * β / (α + β) ↔ lam = lamStar
  constructor
  · intro h
    have h0 : (α + β) * ‖lam - lamStar‖ ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (sq_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_left hsum_pos.ne')))
  · rintro rfl; simp

/-- Absence of any octonionic right eigenvalue for a nonzero kernel vector $w = w_1 + w_3 + w_4$
holds iff $a_3 \ne 0$ and $w_1 \ne 0$ (`cor:neither-product`). -/
theorem no_right_eigenvalue_iff_a3_and_w1 {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    {a : Fin 4 → ℝ} {w w₁ w₃ w₄ : W} (hw0 : w ≠ 0)
    (hw₁ : w₁ ∈ sectorW1 ι u v) (hw₃ : w₃ ∈ sectorW3 ι u v) (hw₄ : w₄ ∈ sectorW4 ι u v)
    (hw_eq : w = w₁ + w₃ + w₄) (hwker : twoStepPencil ι u v a w = 0) :
    (∀ lam : 𝕆, structureOp ι w ≠ octRightMul V lam w) ↔ a 3 ≠ 0 ∧ w₁ ≠ 0 := by
  set α := ‖projPlus V u v w‖ ^ 2
  set β := ‖projMinus V u v w‖ ^ 2
  have hsum_pos : 0 < α + β := by
    rw [← norm_sq_eq_projPlus_add_projMinus u v w]
    exact sq_pos_of_pos (norm_pos_iff.mpr hw0)
  have hno_iff_pos : (∀ lam : 𝕆, structureOp ι w ≠ octRightMul V lam w) ↔
      0 < 4 * a 3 ^ 2 * α * β / (α + β) := by
    refine ⟨fun hno ↦ lt_of_le_of_ne (by positivity) fun h0 ↦ ?_, fun hpos lam heq ↦ ?_⟩
    · let lamStar := (α / (α + β)) • qHatOct u v a + (β / (α + β)) • qCheckOct u v a
      have hres : ‖structureOp ι w - octRightMul V lamStar w‖ ^ 2 = 0 :=
        (right_eigenvalue_residual_at_minimizer ι huv hw0 hwker).trans h0.symm
      exact hno lamStar (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hres)))
    · have hle := right_eigenvalue_residual_le ι huv hw0 hwker lam
      rw [heq, sub_self, norm_zero, zero_pow two_ne_zero] at hle
      linarith
  rw [hno_iff_pos]
  have hsec := sector_decomp_ker ι huv hw₁ hw₃ hw₄ hw_eq hwker
  have hw4_zero (ha3 : a 3 ≠ 0) : w₄ = 0 := by
    have hmem : (⟨w₄, hw₄⟩ : sectorW4 ι u v) ∈ LinearMap.ker (pencilW4 ι huv a) :=
      LinearMap.mem_ker.mpr hsec.2.2
    rw [ker_pencilW4_eq_bot ι huv ha3, Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  constructor
  · intro hpos
    have ha3 : a 3 ≠ 0 := fun h0 ↦ by rw [h0] at hpos; simp at hpos
    have hα_pos : 0 < α := by
      by_contra hle
      rw [le_antisymm (not_lt.mp hle) (sq_nonneg _)] at hpos; simp at hpos
    refine ⟨ha3, fun h10 ↦ ?_⟩
    have hw_m : w ∈ halfMinus V u v := by
      rw [hw_eq, h10, hw4_zero ha3, zero_add, add_zero]; exact sectorW3_le_halfMinus ι huv hw₃
    have hp0 : projPlus V u v w = 0 := (projMinus_of_mem_halfMinus hw_m).1
    rw [show α = 0 by simp [α, hp0]] at hα_pos; exact lt_irrefl 0 hα_pos
  · rintro ⟨ha3, hw1_ne⟩
    obtain ⟨hp1, hm1⟩ := projPlus_and_projMinus_ne_zero_of_mem_ker_pencilW1 ι huv ha3
      (fun h ↦ hw1_ne (congrArg Subtype.val h)) hsec.1
    have h3_m : w₃ ∈ halfMinus V u v := sectorW3_le_halfMinus ι huv hw₃
    have hp_eq : projPlus V u v w = projPlus V u v w₁ := by
      rw [hw_eq, hw4_zero ha3, add_zero, map_add, (projMinus_of_mem_halfMinus h3_m).1, add_zero]
    have hm_eq : projMinus V u v w = projMinus V u v w₁ + w₃ := by
      rw [hw_eq, hw4_zero ha3, add_zero, map_add, (projMinus_of_mem_halfMinus h3_m).2]
    have horth : ⟪projMinus V u v w₁, w₃⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal (sectorW3 ι u v) _).mp
        (range_epsilonElem_le_orthogonal_sectorW3 ι huv
          (projPlus_projMinus_of_sectorW1 ι huv hw₁).2) w₃ hw₃
    have hα_pos : 0 < α := by
      have hα_eq : α = ‖projPlus V u v w₁‖ ^ 2 := by dsimp [α]; rw [hp_eq]
      rw [hα_eq]; exact sq_pos_of_pos (norm_pos_iff.mpr hp1)
    have hβ_pos : 0 < β := by
      have hsq : β = ‖projMinus V u v w₁‖ ^ 2 + ‖w₃‖ ^ 2 := by
        simp only [β, hm_eq, norm_add_sq_real, horth, mul_zero, add_zero]
      rw [hsq]; linarith [sq_pos_of_pos (norm_pos_iff.mpr hm1), sq_nonneg ‖w₃‖]
    have ha3_pos : 0 < a 3 ^ 2 := sq_pos_of_ne_zero ha3
    positivity

/-- Absence of any right eigenvalue for $w \in \ker P_{\mathbf{a}}$ is equivalent to satisfying
neither $h(w) = w\hat{q}$ nor $h(w) = w\check{q}$ (`cor:neither-product`). -/
theorem no_right_eigenvalue_iff_neither_product {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    {a : Fin 4 → ℝ} {w : W} (hw0 : w ≠ 0) (hwker : twoStepPencil ι u v a w = 0) :
    (∀ lam : 𝕆, structureOp ι w ≠ octRightMul V lam w) ↔
      structureOp ι w ≠ octRightMul V (qHatOct u v a) w ∧
        structureOp ι w ≠ octRightMul V (qCheckOct u v a) w := by
  refine ⟨fun h ↦ ⟨h _, h _⟩, ?_⟩
  rintro ⟨hhat, hcheck⟩ lam heq
  set α := ‖projPlus V u v w‖ ^ 2
  set β := ‖projMinus V u v w‖ ^ 2
  have hsum_pos : 0 < α + β := by
    rw [← norm_sq_eq_projPlus_add_projMinus u v w]
    exact sq_pos_of_pos (norm_pos_iff.mpr hw0)
  have hhat_pos : 0 < β * (4 * a 3 ^ 2) := by
    have h := weighted_right_residual ι huv hwker (qHatOct u v a)
    rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add,
      norm_sub_rev (qCheckOct u v a) (qHatOct u v a), norm_sq_qHat_sub_qCheck huv a] at h
    rw [← h]; exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hhat))
  have hcheck_pos : 0 < α * (4 * a 3 ^ 2) := by
    have h := weighted_right_residual ι huv hwker (qCheckOct u v a)
    rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero,
      norm_sq_qHat_sub_qCheck huv a] at h
    rw [← h]; exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hcheck))
  have ha3 : 0 < 4 * a 3 ^ 2 := by
    by_contra hle
    rw [le_antisymm (not_lt.mp hle) (by positivity), mul_zero] at hhat_pos
    exact lt_irrefl 0 hhat_pos
  have hα_pos : 0 < α := pos_of_mul_pos_left hcheck_pos ha3.le
  have hβ_pos : 0 < β := pos_of_mul_pos_left hhat_pos ha3.le
  have hmin_pos : 0 < 4 * a 3 ^ 2 * α * β / (α + β) := by positivity
  have hle := right_eigenvalue_residual_le ι huv hw0 hwker lam
  rw [heq, sub_self, norm_zero, zero_pow two_ne_zero] at hle
  linarith

/-- Existence of a two-step kernel vector with no octonionic right eigenvalue holds precisely on
$Z \cap \{a_3 \ne 0\}$ (`cor:neither-product`). -/
theorem exists_no_right_eigenvalue_ker_iff {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (a : Fin 4 → ℝ) :
    (∃ w : W, w ≠ 0 ∧ twoStepPencil ι u v a w = 0 ∧
        ∀ lam : 𝕆, structureOp ι w ≠ octRightMul V lam w) ↔
      a ∈ locusZ ∧ a 3 ≠ 0 := by
  constructor
  · rintro ⟨w, hw0, hwker, hno⟩
    obtain ⟨⟨w₁, w₃, w₄⟩, hw_eq⟩ := (sectorsEquiv ι huv).surjective w
    have hweq : w = w₁.1 + w₃.1 + w₄.1 := sectorsEquiv_apply ι huv w₁ w₃ w₄ ▸ hw_eq.symm
    obtain ⟨ha3, hw1_ne⟩ :=
      (no_right_eigenvalue_iff_a3_and_w1 ι huv hw0 w₁.2 w₃.2 w₄.2 hweq hwker).mp hno
    have hsec := sector_decomp_ker ι huv w₁.2 w₃.2 w₄.2 hweq hwker
    have hker1 : LinearMap.ker (pencilW1 ι u v a) ≠ ⊥ := fun hbot ↦ hw1_ne <| by
      have hmem : w₁ ∈ LinearMap.ker (pencilW1 ι u v a) := LinearMap.mem_ker.mpr hsec.1
      rw [hbot, Submodule.mem_bot] at hmem; exact congrArg Subtype.val hmem
    exact ⟨(ker_pencilW1_ne_bot_iff ι huv a).mp hker1, ha3⟩
  · rintro ⟨hZ, ha3⟩
    obtain ⟨w₁, hw₁_ker, hw₁_ne⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot ((ker_pencilW1_ne_bot_iff ι huv a).mpr hZ)
    have hw0 : w₁.1 ≠ 0 := fun h0 ↦ hw₁_ne (Subtype.ext h0)
    have hwker : twoStepPencil ι u v a w₁.1 = 0 := by
      simpa [pencilW1_apply_coe] using congrArg Subtype.val (LinearMap.mem_ker.mp hw₁_ker)
    exact ⟨w₁.1, hw0, hwker, (no_right_eigenvalue_iff_a3_and_w1 ι huv hw0 w₁.2
      (Submodule.zero_mem _) (Submodule.zero_mem _) (by simp) hwker).mpr ⟨ha3, hw0⟩⟩

end NeitherProduct

/-! ### Genuinely two-step spectral point (`rem:new-spectrum-point`) -/

section NewSpectrumPoint

/-- Parameter $b_* = \sqrt{6} / 4$ (`rem:new-spectrum-point`). -/
noncomputable def bStar : ℝ := Real.sqrt 6 / 4
/-- Defining formula for `bStar`. -/
theorem bStar_def : bStar = Real.sqrt 6 / 4 := (rfl)

/-- Parameter $c_* = \sqrt{22} / 4$ (`rem:new-spectrum-point`). -/
noncomputable def cStar : ℝ := Real.sqrt 22 / 4
/-- Defining formula for `cStar`. -/
theorem cStar_def : cStar = Real.sqrt 22 / 4 := (rfl)

/-- First octonion $\lambda_1^* = c_* u$ of the genuinely two-step example
(`rem:new-spectrum-point`). -/
noncomputable def lambda1Star (u : 𝕆) : 𝕆 := cStar • u
/-- Defining formula for `lambda1Star`. -/
theorem lambda1Star_def (u : 𝕆) : lambda1Star u = cStar • u := (rfl)

/-- Second octonion $\lambda_2^* = \sqrt{3/11} + (6 / \sqrt{22}) u + v$ of the genuinely two-step
example (`rem:new-spectrum-point`). -/
noncomputable def lambda2Star (u v : 𝕆) : 𝕆 :=
  Real.sqrt (3 / 11) • (1 : 𝕆) + (6 / Real.sqrt 22) • u + v
/-- Defining formula for `lambda2Star`. -/
theorem lambda2Star_def (u v : 𝕆) :
    lambda2Star u v = Real.sqrt (3 / 11) • (1 : 𝕆) + (6 / Real.sqrt 22) • u + v := (rfl)

private lemma lambda1Star_adapted (u : 𝕆) :
    lambda1Star u = (0 : ℝ) • (1 : 𝕆) + cStar • u := by
  rw [lambda1Star_def, zero_smul, zero_add]

private lemma lambda2Star_adapted (u v : 𝕆) :
    lambda2Star u v = Real.sqrt (3 / 11) • (1 : 𝕆) + (6 / Real.sqrt 22) • u + (1 : ℝ) • v := by
  rw [lambda2Star_def, one_smul]

private lemma reducedCoords_lambdaStar :
    reducedCoords 0 cStar (Real.sqrt (3 / 11)) (6 / Real.sqrt 22) 1 = aStar := by
  have h22_pos : (0 : ℝ) < Real.sqrt 22 := Real.sqrt_pos.mpr (by norm_num)
  have h0 : -(cStar * (6 / Real.sqrt 22)) = -3 / 2 := by
    rw [cStar_def]; field_simp [h22_pos.ne']; ring
  have h1 : cStar * Real.sqrt (3 / 11) = Real.sqrt 6 / 4 := by
    rw [cStar_def, div_mul_eq_mul_div, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 22)]
    norm_num
  ext i
  fin_cases i
  · simp [aStar_def, h0]
  · change reducedCoords 0 cStar (Real.sqrt (3 / 11)) (6 / Real.sqrt 22) 1 1 = aStar 1
    rw [reducedCoords_one, aStar_def]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, zero_mul, add_zero, h1]
  · simp [aStar_def]
  · simp [aStar_def, cStar_def]

/-- The imaginary parts of $\lambda_1^*$ and $\lambda_2^*$ are linearly independent
(`rem:new-spectrum-point`). -/
theorem linearIndependent_im_lambdaStar {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    LinearIndependent ℝ ![octIm (lambda1Star u), octIm (lambda2Star u v)] := by
  by_contra hndep
  have hy0 : invY aStar = 0 := by
    rw [← reducedCoords_lambdaStar]
    exact (invY_reducedCoords_eq_zero_iff huv (lambda1Star_adapted u)
      (lambda2Star_adapted u v)).mpr hndep
  rw [invY_aStar] at hy0; norm_num at hy0

/-- The imaginary parts of $\lambda_1^*$ and $\lambda_2^*$ are nonorthogonal
(`rem:new-spectrum-point`). -/
theorem inner_im_lambdaStar_ne_zero {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    ⟪octIm (lambda1Star u), octIm (lambda2Star u v)⟫_ℝ ≠ 0 := by
  have h0 := (reducedCoords_zero_eq huv (lambda1Star_adapted u) (lambda2Star_adapted u v)).2
  rw [reducedCoords_lambdaStar, aStar_def] at h0
  simp only [Matrix.cons_val_zero, zero_mul, zero_sub] at h0
  intro hinner; rw [hinner, neg_zero] at h0; norm_num at h0

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ι : V ≃ₗᵢ[ℝ] Im𝕆)

/-- The two-step operator of $(\lambda_1^*, \lambda_2^*)$ equals $P_{\mathbf{a}_*}$
(`rem:new-spectrum-point`). -/
theorem twoStepOp_lambdaStar_eq_aStar {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    twoStepOp ι (lambda1Star u) (lambda2Star u v) = twoStepPencil ι u v aStar := by
  rw [← reducedCoords_lambdaStar]
  exact twoStepOp_eq_twoStepPencil huv (lambda1Star_adapted u) (lambda2Star_adapted u v) ι

/-- Forward product identity $\hat{q}(\mathbf{a}_*) = \lambda_1^* \lambda_2^*$
(`rem:new-spectrum-point`). -/
theorem qHatOct_aStar_eq {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    qHatOct u v aStar = lambda1Star u * lambda2Star u v := by
  rw [← reducedCoords_lambdaStar]
  exact qHatOct_reducedCoords huv (lambda1Star_adapted u) (lambda2Star_adapted u v)

/-- Reversed product identity $\check{q}(\mathbf{a}_*) = \lambda_2^* \lambda_1^*$
(`rem:new-spectrum-point`). -/
theorem qCheckOct_aStar_eq {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    qCheckOct u v aStar = lambda2Star u v * lambda1Star u := by
  rw [← reducedCoords_lambdaStar]
  exact qCheckOct_reducedCoords huv (lambda1Star_adapted u) (lambda2Star_adapted u v)

/-- At $(\lambda_1^*, \lambda_2^*)$, the two-step kernel is one-dimensional
(`rem:new-spectrum-point`). -/
theorem finrank_ker_twoStepOp_lambdaStar {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    Module.finrank ℝ (LinearMap.ker (twoStepOp ι (lambda1Star u) (lambda2Star u v))) = 1 := by
  have haStar_not_S : aStar ∉ sphereS := by
    rw [mem_sphereS_iff]
    have hN : invN aStar = 4 := invN_aStar
    rw [invN_def, invX_def, invY_def] at hN
    have ha0 : aStar 0 = -3 / 2 := by simp [aStar_def]
    linarith
  have haStar_3 : aStar 3 ≠ 0 := by simp only [aStar_def, Matrix.cons_val]; positivity
  rw [twoStepOp_lambdaStar_eq_aStar ι huv, finrank_ker_twoStepPencil_eq_add_sectors ι huv aStar,
    finrank_ker_pencilW1_aStar ι huv, finrank_ker_pencilW3_of_not_mem_sphereS ι huv haStar_not_S,
    ker_pencilW4_eq_bot ι huv haStar_3, finrank_bot]

private lemma not_mem_rightSpectrum_aStar_sign {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (s : ℝ) (hs : s ^ 2 = 1) :
    (-3 / 2 : ℝ) • (1 : 𝕆) + bStar • u + (s * cStar) • (u * v) ∉ rightSpectrum ι := by
  obtain ⟨hu, hv, hnu, hnv, hinner⟩ := (isOrthonormalImagPair_def u v).mp huv
  set qIm : 𝕆 := bStar • u + (s * cStar) • (u * v)
  have huv_im : u * v ∈ CayleyDickson.imaginary ℝ :=
    mul_mem_imaginary_of_inner_eq_zero hu hv hinner
  have hqIm_mem : qIm ∈ CayleyDickson.imaginary ℝ :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ huv_im)
  have hu_uv : ⟪u, u * v⟫_ℝ = 0 := by
    rw [inner_oct_eq_re_mul_star, star_mul, CayleyDickson.mem_imaginary_iff_star_eq_neg.mp hv,
      CayleyDickson.mem_imaginary_iff_star_eq_neg.mp hu, neg_mul_neg, octRe_def,
      ← CayleyDickson.re_mul_mul, CayleyDickson.re_mul_comm, ← CayleyDickson.re_mul_mul,
      mul_self_eq_neg_one hu hnu, neg_one_mul, ← octRe_def, octRe_neg,
      octRe_eq_zero_iff.mpr hv, neg_zero]
  have hqIm_sq : ‖qIm‖ ^ 2 = 7 / 4 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, norm_mul u v, hnu, hnv, mul_one, mul_one,
      mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right, hu_uv, mul_zero, mul_zero, mul_zero, add_zero, mul_pow, hs, one_mul,
      bStar_def, cStar_def, div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 22)]
    norm_num
  have hQ_pos : (0 : ℝ) < Real.sqrt 7 / 2 := by positivity
  have hqIm_norm : ‖qIm‖ = Real.sqrt 7 / 2 := (sq_eq_sq₀ (norm_nonneg _) hQ_pos.le).mp <| by
    rw [hqIm_sq, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]; norm_num
  let n : V := ι.symm ⟨(Real.sqrt 7 / 2)⁻¹ • qIm, Submodule.smul_mem _ _ hqIm_mem⟩
  have hn : ‖n‖ = 1 := by
    rw [← ι.norm_map]
    change ‖(ι n).1‖ = 1
    simp only [n, LinearIsometryEquiv.apply_symm_apply]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hQ_pos, hqIm_norm,
      inv_mul_cancel₀ hQ_pos.ne']
  have hdecomp : (-3 / 2 : ℝ) • (1 : 𝕆) + bStar • u + (s * cStar) • (u * v) =
      (-3 / 2 : ℝ) • (1 : 𝕆) + (Real.sqrt 7 / 2) • (ι n).1 := by
    have hιn : (ι n).1 = (Real.sqrt 7 / 2)⁻¹ • qIm := by simp [n]
    rw [hιn, smul_smul, mul_inv_cancel₀ hQ_pos.ne', one_smul, add_assoc]
  rw [hdecomp, mem_rightSpectrum_slice_iff ι hn (-3 / 2) (Real.sqrt 7 / 2), mem_sliceLocus_iff]
  rintro (hp1 | hcirc)
  · rw [p1Poly_aStar_imNorm] at hp1; norm_num at hp1
  · rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)] at hcirc; norm_num at hcirc

/-- The forward product $\lambda_1^* \lambda_2^*$ lies outside the one-step right spectrum
(`rem:new-spectrum-point`). -/
theorem mul_lambdaStar_not_mem_rightSpectrum {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    lambda1Star u * lambda2Star u v ∉ rightSpectrum ι := by
  rw [← qHatOct_aStar_eq huv]
  have h : qHatOct u v aStar = (-3 / 2 : ℝ) • (1 : 𝕆) + bStar • u + (1 * cStar) • (u * v) := by
    simp [qHatOct_def, aStar_def, bStar_def, cStar_def]
  rw [h]
  exact not_mem_rightSpectrum_aStar_sign ι huv 1 (by norm_num)

/-- The reversed product $\lambda_2^* \lambda_1^*$ lies outside the one-step right spectrum
(`rem:new-spectrum-point`). -/
theorem mul_lambdaStar_rev_not_mem_rightSpectrum {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    lambda2Star u v * lambda1Star u ∉ rightSpectrum ι := by
  rw [← qCheckOct_aStar_eq huv]
  have h : qCheckOct u v aStar =
      (-3 / 2 : ℝ) • (1 : 𝕆) + bStar • u + ((-1) * cStar) • (u * v) := by
    simp [qCheckOct_def, aStar_def, bStar_def, cStar_def, sub_eq_add_neg]
  rw [h]
  exact not_mem_rightSpectrum_aStar_sign ι huv (-1) (by norm_num)

end NewSpectrumPoint

/-! ### Canonical intended-domain non-vacuity witness -/

section NonVacuity

/-- The standard imaginary units `(stdI, stdJ)` form an orthonormal imaginary pair in $\mathbb{O}$.
-/
theorem isOrthonormalImagPair_stdI_stdJ : IsOrthonormalImagPair stdI stdJ :=
  isCayleyDicksonTriple_std.isOrthonormalImagPair

/-- Intended-domain non-vacuity witness on $V = \mathrm{Im}\,\mathbb{O}$ with the canonical
isometry $\iota = \mathrm{id}$ and frame `(stdI, stdJ)`. -/
theorem canonical_nonvacuity_example :
    Module.finrank ℝ (LinearMap.ker (twoStepOp (LinearIsometryEquiv.refl ℝ Im𝕆)
      (lambda1Star stdI) (lambda2Star stdI stdJ))) = 1 ∧
    lambda1Star stdI * lambda2Star stdI stdJ ∉
      rightSpectrum (LinearIsometryEquiv.refl ℝ Im𝕆) ∧
    lambda2Star stdI stdJ * lambda1Star stdI ∉
      rightSpectrum (LinearIsometryEquiv.refl ℝ Im𝕆) ∧
    aStar ∈ singularLocus (LinearIsometryEquiv.refl ℝ Im𝕆) stdI stdJ := by
  have huv := isOrthonormalImagPair_stdI_stdJ
  refine ⟨finrank_ker_twoStepOp_lambdaStar (.refl ℝ Im𝕆) huv,
    mul_lambdaStar_not_mem_rightSpectrum (.refl ℝ Im𝕆) huv,
    mul_lambdaStar_rev_not_mem_rightSpectrum (.refl ℝ Im𝕆) huv, ?_⟩
  rw [singularLocus_eq (.refl ℝ Im𝕆) huv]
  exact Or.inl (mem_locusZ_iff.mpr Q14Poly_aStar)

end NonVacuity

end Papers.arxiv_2610_26613
