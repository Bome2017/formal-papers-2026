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

public import Papers.arxiv_2610_26613.FixedSectorDeterminant
public import Papers.arxiv_2610_26613.SectorInvariants

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Fixed Sector Normal Form, Block Structure of $h$, and Determinant Factorization

Quaternionic normal form $\Phi : W_{\mathbf{1}} \simeq_{\mathbb{R}} \mathbb{H}^3 \oplus
\mathbb{H}$ with its coordinate metric $\|\Phi^{-1}(\boldsymbol{\vartheta}; \eta)\|^2 =
\sum_{j=1}^3 |\vartheta_j|^2 + 4 |\eta|^2$, uniform right-multiplication action of the scalar
part of $P_{\mathbf{a}}$, explicit four-block form of $\Phi h \Phi^{-1}$ and
$\Phi (P_{\mathbf{a}}|_{W_{\mathbf{1}}}) \Phi^{-1}$, global determinant factorization
$D_{\mathbf{1}}(\mathbf{a}) = N(\mathbf{a})\,Q_{14}(a_0, x(\mathbf{a}), y(\mathbf{a}))$, real
vanishing locus $Z$, one-dimensional kernel at $\mathbf{a}_*$, and nonvanishing of both
half-projections on fixed-sector kernel vectors when $a_3 \ne 0$, proved under standard Lean
axioms.

## Main declarations

* `rhoVec`, `w1NormalFormInv`, `norm_sq_w1NormalFormInv`, `w1NormalForm`,
  `w1NormalForm_symm_apply`, `w1NormalForm_apply_epsilonElem`, `w1NormalForm_apply_tmul`:
  quaternionic normal form $\Phi : W_{\mathbf{1}} \simeq_{\mathbb{R}} \mathbb{H}^3 \times
  \mathbb{H}$ and coordinate metric.
* `octRightMul_quatEmbed_epsilonElem`, `octRightMul_v_comp_u_epsilonElem`,
  `scalarPart_w1NormalForm`: action of right multiplication and the scalar part of $P_{\mathbf{a}}$
  in normal-form coordinates.
* `structureOp_w1NormalForm`, `pencilW1_conj_w1NormalForm`: block matrix representation of $h$
  and $P_{\mathbf{a}}|_{W_{\mathbf{1}}}$ in $\mathbb{H}^3 \times \mathbb{H}$.
* `detW1_eq`, `detW1_eq_schur`, `locusZ`, `zero_mem_locusZ`, `ker_pencilW1_ne_bot_iff`,
  `finrank_ker_pencilW1_aStar`, `projPlus_and_projMinus_ne_zero_of_mem_ker_pencilW1`:
  fixed-sector determinant factorization, zero locus $Z$, kernel characterization, and
  half-projection nonvanishing.

## Source correspondence

* `sections/03-two-step-pencil.tex` (`arXiv:2610.26613v1`):
  - `prop:w1-normal-form`, `eq:w1-scalar-part`: `w1NormalForm`, `norm_sq_w1NormalFormInv`,
    `octRightMul_quatEmbed_epsilonElem`, `octRightMul_v_comp_u_epsilonElem`,
    `scalarPart_w1NormalForm`.
* `sections/B-block-1-16.tex` (`arXiv:2610.26613v1`):
  - `lem:fixed-sector-h`, `eq:fixed-sector-h-blocks`, `lem:fixed-sector-schur`,
    `prop:fixed-sector-q14-determinant`: `structureOp_w1NormalForm`, `pencilW1_conj_w1NormalForm`,
    `detW1_eq_schur`.
* `sections/04-determinant-and-locus.tex` (`arXiv:2610.26613v1`):
  - `thm:fixed-sector-determinant`, `eq:fixed-sector-determinant`, `eq:def-Z`: `detW1_eq`,
    `locusZ`, `zero_mem_locusZ`, `ker_pencilW1_ne_bot_iff`.
  - `cor:neither-product`, `rem:new-spectrum-point`:
    `projPlus_and_projMinus_ne_zero_of_mem_ker_pencilW1`, `finrank_ker_pencilW1_aStar`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix Quaternion TensorProduct
open TauCeti DivisionOctonionReal

namespace Papers.arxiv_2610_26613

local notation "𝕆" => DivisionOctonionReal
local notation "Im𝕆" => Subtype (fun x : 𝕆 ↦ x ∈ (CayleyDickson.imaginary ℝ : Submodule ℝ 𝕆))

/-! ### Quaternionic normal form on $W_{\mathbf{1}}$ (`prop:w1-normal-form`) -/

section NormalForm

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "W" => 𝕆 ⊗[ℝ] V

private lemma inner_qBasis_fs (i j : Fin 4) :
    ⟪qBasis i, qBasis j⟫_ℝ = if i = j then 1 else 0 := by
  rw [Quaternion.inner_def]
  fin_cases i <;> fin_cases j <;> simp [qBasis_def, qi_def, qj_def, qk_def]

private lemma inner_qImagBasis_fs (i j : Fin 3) :
    ⟪qImagBasis i, qImagBasis j⟫_ℝ = if i = j then 1 else 0 := by
  rw [Quaternion.inner_def]
  fin_cases i <;> fin_cases j <;> simp [qImagBasis_def, qi_def, qj_def, qk_def]

private lemma normSq_star_qk_mul_mul_qk (η : ℍ[ℝ]) :
    Quaternion.normSq (star qk * η * qk) = Quaternion.normSq η := by
  rw [map_mul, map_mul, Quaternion.normSq_star]
  have hqk : Quaternion.normSq qk = 1 := by simp [Quaternion.normSq_def', qk_def]
  rw [hqk, one_mul, mul_one]

private lemma star_qk_mul_qk_conj (γ : ℍ[ℝ]) :
    star qk * (qk * γ * star qk) * qk = γ := by
  ext <;> simp [qk_def]

private lemma qk_mul_star_qk_conj (η : ℍ[ℝ]) :
    qk * (star qk * η * qk) * star qk = η := by
  ext <;> simp [qk_def]

private lemma star_qBasis_mul_self (β : Fin 4) : star (qBasis β) * qBasis β = 1 := by
  fin_cases β <;> ext <;> simp [qBasis_def, qi_def, qj_def, qk_def]

private lemma re_star_qk_mul_mul_qk (η : ℍ[ℝ]) : (star qk * η * qk).re = η.re := by
  simp [qk_def]

private lemma inner_orth_fs {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S T : Submodule ℝ E} (h : S ≤ Tᗮ) {x y : E} (hx : x ∈ S) (hy : y ∈ T) :
    ⟪x, y⟫_ℝ = 0 := by
  rw [real_inner_comm]; exact (Submodule.mem_orthogonal T x).mp (h hx) y hy

/-- Adapted orthonormal frame vector $\rho_j = \iota^{-1}(\hat{\rho}_j) \in A \subset V$ for
$j \in \{0, 1, 2\}$. -/
noncomputable def rhoVec (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (j : Fin 3) : V :=
  ι.symm ⟨quatEmbed huv (qImagBasis j),
    (hatA_eq_quatH_inf_imaginary huv ▸ quatEmbed_qImagBasis_mem_hatA huv j).2⟩

/-- Defining formula for `rhoVec`. -/
theorem rhoVec_def (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v) (j : Fin 3) :
    rhoVec ι huv j = ι.symm ⟨quatEmbed huv (qImagBasis j),
      (hatA_eq_quatH_inf_imaginary huv ▸ quatEmbed_qImagBasis_mem_hatA huv j).2⟩ := (rfl)

/-- Image of `rhoVec ι huv j` under $\iota$ in $\mathbb{O}$. -/
@[simp, grind =] theorem apply_rhoVec (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆}
    (huv : IsOrthonormalImagPair u v) (j : Fin 3) :
    (ι (rhoVec ι huv j) : 𝕆) = quatEmbed huv (qImagBasis j) := by
  rw [rhoVec_def, LinearIsometryEquiv.apply_symm_apply]

/-- Each frame vector `rhoVec ι huv j` belongs to $A \subset V$. -/
theorem rhoVec_mem_subA (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (j : Fin 3) : rhoVec ι huv j ∈ subA ι u v := by
  rw [mem_subA_iff, apply_rhoVec]; exact quatEmbed_qImagBasis_mem_hatA huv j

/-- Orthonormality of the adapted frame vectors $\rho_0, \rho_1, \rho_2 \in A$. -/
theorem inner_rhoVec (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (i j : Fin 3) : ⟪rhoVec ι huv i, rhoVec ι huv j⟫_ℝ = if i = j then 1 else 0 := by
  rw [← ι.inner_map_map]
  change ⟪(ι (rhoVec ι huv i) : 𝕆), (ι (rhoVec ι huv j) : 𝕆)⟫_ℝ = _
  rw [apply_rhoVec, apply_rhoVec, quatEmbed_inner, inner_qImagBasis_fs]

/-- Pure tensor $\vartheta \otimes \rho_j$ belongs to the fixed sector $W_{\mathbf{1}}$. -/
theorem tmul_rhoVec_mem_sectorW1 (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (θ : ℍ[ℝ]) (j : Fin 3) : quatEmbed huv θ ⊗ₜ[ℝ] rhoVec ι huv j ∈ sectorW1 ι u v :=
  sectorW1_eq_subHA_sup_range_epsilonElem ι huv ▸ Submodule.mem_sup_left
    (tmul_mem_subHA ι (quatEmbed_mem_quatH huv θ) (rhoVec_mem_subA ι huv j))

/-- Every $\varepsilon_\gamma$ belongs to the fixed sector $W_{\mathbf{1}}$. -/
theorem epsilonElem_mem_sectorW1 (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (γ : ℍ[ℝ]) : epsilonElem ι u v γ ∈ sectorW1 ι u v :=
  sectorW1_eq_subHA_sup_range_epsilonElem ι huv ▸
    Submodule.mem_sup_right ⟨γ, epsilonElemLinear_apply ι u v γ⟩

/-- Inverse normal-form map $\Phi^{-1} : \mathbb{H}^3 \times \mathbb{H} \to W_{\mathbf{1}}$
sending $(\boldsymbol{\vartheta}, \eta) \mapsto \sum_j \vartheta_j \otimes \rho_j +
\varepsilon_{\bar{z} \eta z}$. -/
noncomputable def w1NormalFormInv (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆}
    (huv : IsOrthonormalImagPair u v) : ((Fin 3 → ℍ[ℝ]) × ℍ[ℝ]) →ₗ[ℝ] sectorW1 ι u v where
  toFun x :=
    ⟨(∑ j : Fin 3, quatEmbed huv (x.1 j) ⊗ₜ[ℝ] rhoVec ι huv j) +
        epsilonElem ι u v (star qk * x.2 * qk),
      Submodule.add_mem _ (Submodule.sum_mem _ fun j _ ↦ tmul_rhoVec_mem_sectorW1 ι huv (x.1 j) j)
        (epsilonElem_mem_sectorW1 ι huv _)⟩
  map_add' x y := Subtype.ext <| by
    simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply,
      ← epsilonElemLinear_apply, map_add, mul_add, add_mul, TensorProduct.add_tmul,
      Finset.sum_add_distrib]
    abel
  map_smul' c x := Subtype.ext <| by
    simp only [Submodule.coe_smul_of_tower, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      ← epsilonElemLinear_apply, quatEmbed_map_smul, ← TensorProduct.smul_tmul',
      ← Finset.smul_sum, mul_smul_comm, smul_mul_assoc, map_smul, RingHom.id_apply, smul_add]

/-- Evaluation formula for `w1NormalFormInv`. -/
@[simp, grind =] theorem w1NormalFormInv_apply (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆}
    (huv : IsOrthonormalImagPair u v) (θ : Fin 3 → ℍ[ℝ]) (η : ℍ[ℝ]) :
    (w1NormalFormInv ι huv (θ, η) : W) =
      (∑ j : Fin 3, quatEmbed huv (θ j) ⊗ₜ[ℝ] rhoVec ι huv j) +
        epsilonElem ι u v (star qk * η * qk) := (rfl)

/-- Coordinate metric on $W_{\mathbf{1}}$ (`prop:w1-normal-form`):
$\|\Phi^{-1}(\boldsymbol{\vartheta}; \eta)\|^2 = \sum_{j=1}^3 |\vartheta_j|^2 + 4 |\eta|^2$. -/
theorem norm_sq_w1NormalFormInv (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (θ : Fin 3 → ℍ[ℝ]) (η : ℍ[ℝ]) :
    ‖(w1NormalFormInv ι huv (θ, η) : W)‖ ^ 2 =
      (∑ j : Fin 3, Quaternion.normSq (θ j)) + 4 * Quaternion.normSq η := by
  set sA : W := ∑ j : Fin 3, quatEmbed huv (θ j) ⊗ₜ[ℝ] rhoVec ι huv j
  set sE : W := epsilonElem ι u v (star qk * η * qk)
  have hsA : sA ∈ subHA ι u v :=
    Submodule.sum_mem _ fun j _ ↦ tmul_mem_subHA ι (quatEmbed_mem_quatH huv _)
      (rhoVec_mem_subA ι huv j)
  have hsE : sE ∈ LinearMap.range (epsilonElemLinear ι u v) :=
    ⟨star qk * η * qk, epsilonElemLinear_apply ι u v _⟩
  have horth : ⟪sA, sE⟫_ℝ = 0 := inner_orth_fs (subHA_le_orthogonal_range_epsilonElem ι huv) hsA hsE
  have hnormA : ⟪sA, sA⟫_ℝ = ∑ j : Fin 3, Quaternion.normSq (θ j) := by
    simp only [sA, sum_inner, inner_sum, TensorProduct.inner_tmul, quatEmbed_inner, inner_rhoVec,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Quaternion.inner_self]
  rw [w1NormalFormInv_apply, ← real_inner_self_eq_norm_sq]
  change ⟪sA + sE, sA + sE⟫_ℝ = _
  rw [inner_add_left, inner_add_right, inner_add_right, horth, real_inner_comm sA sE, horth,
    add_zero, zero_add, hnormA, real_inner_self_eq_norm_sq, norm_sq_epsilonElem ι huv,
    normSq_star_qk_mul_mul_qk]

private lemma w1NormalFormInv_injective (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆}
    (huv : IsOrthonormalImagPair u v) : Function.Injective (w1NormalFormInv ι huv) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨θ, η⟩ h0
  have hsq := norm_sq_w1NormalFormInv ι huv θ η
  rw [h0, ZeroMemClass.coe_zero, norm_zero, zero_pow two_ne_zero] at hsq
  have hsum_nonneg : 0 ≤ ∑ j : Fin 3, Quaternion.normSq (θ j) :=
    Finset.sum_nonneg fun j _ ↦ Quaternion.normSq_nonneg
  have hη_nonneg : 0 ≤ Quaternion.normSq η := Quaternion.normSq_nonneg
  have hsum0 : ∑ j : Fin 3, Quaternion.normSq (θ j) = 0 := by linarith
  have hη0 : Quaternion.normSq η = 0 := by linarith
  refine Prod.ext (funext fun j ↦ ?_) (Quaternion.normSq_eq_zero.mp hη0)
  have hj0 : Quaternion.normSq (θ j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Quaternion.normSq_nonneg).mp hsum0 j
      (Finset.mem_univ j)
  exact Quaternion.normSq_eq_zero.mp hj0

/-- Quaternionic normal form $\Phi : W_{\mathbf{1}} \simeq_{\mathbb{R}} \mathbb{H}^3 \times
\mathbb{H}$ (`prop:w1-normal-form`). -/
noncomputable def w1NormalForm (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v) :
    sectorW1 ι u v ≃ₗ[ℝ] ((Fin 3 → ℍ[ℝ]) × ℍ[ℝ]) := by
  have := finiteDimensional_of_iso ι
  have hfinH : Module.finrank ℝ ℍ[ℝ] = 4 := by
    rw [Module.finrank_eq_card_basis qRealBasis, Fintype.card_fin]
  have hfin : Module.finrank ℝ ((Fin 3 → ℍ[ℝ]) × ℍ[ℝ]) = Module.finrank ℝ (sectorW1 ι u v) := by
    rw [Module.finrank_prod, Module.finrank_pi_fintype, finrank_sectorW1 ι huv]
    simp [hfinH]
  exact (LinearEquiv.ofBijective (w1NormalFormInv ι huv)
    ⟨w1NormalFormInv_injective ι huv,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp
        (w1NormalFormInv_injective ι huv)⟩).symm

/-- Inverse evaluation of `w1NormalForm` (`prop:w1-normal-form`). -/
@[simp, grind =] theorem w1NormalForm_symm_apply (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆}
    (huv : IsOrthonormalImagPair u v) (θ : Fin 3 → ℍ[ℝ]) (η : ℍ[ℝ]) :
    ((w1NormalForm ι huv).symm (θ, η) : W) =
      (∑ j : Fin 3, quatEmbed huv (θ j) ⊗ₜ[ℝ] rhoVec ι huv j) +
        epsilonElem ι u v (star qk * η * qk) := (rfl)

/-- Normal-form coordinates of $\varepsilon_\gamma$: $\Phi(\varepsilon_\gamma) =
(0, z \gamma \bar{z})$. -/
theorem w1NormalForm_apply_epsilonElem (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆}
    (huv : IsOrthonormalImagPair u v) (γ : ℍ[ℝ]) (hγ : epsilonElem ι u v γ ∈ sectorW1 ι u v) :
    w1NormalForm ι huv ⟨epsilonElem ι u v γ, hγ⟩ = (0, qk * γ * star qk) := by
  apply (w1NormalForm ι huv).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  rw [w1NormalForm_symm_apply, star_qk_mul_qk_conj]
  simp

/-- Normal-form coordinates of $\vartheta \otimes \rho_j$: $\Phi(\vartheta \otimes \rho_j) =
(\mathrm{single}\,j\,\vartheta, 0)$. -/
theorem w1NormalForm_apply_tmul (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (θ : ℍ[ℝ]) (j : Fin 3) (h : quatEmbed huv θ ⊗ₜ[ℝ] rhoVec ι huv j ∈ sectorW1 ι u v) :
    w1NormalForm ι huv ⟨quatEmbed huv θ ⊗ₜ[ℝ] rhoVec ι huv j, h⟩ = (Pi.single j θ, 0) := by
  apply (w1NormalForm ι huv).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  rw [w1NormalForm_symm_apply]
  have heps0 : epsilonElem ι u v (star qk * (0 : ℍ[ℝ]) * qk) = 0 := by
    rw [mul_zero, zero_mul, ← epsilonElemLinear_apply, map_zero]
  rw [heps0, add_zero]
  have hterm : ∀ i : Fin 3,
      quatEmbed huv ((Pi.single j θ : Fin 3 → ℍ[ℝ]) i) ⊗ₜ[ℝ] rhoVec ι huv i =
        if i = j then quatEmbed huv θ ⊗ₜ[ℝ] rhoVec ι huv j else 0 := fun i ↦ by
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  simp_rw [hterm]
  simp

/-! ### Scalar part on $W_{\mathbf{1}}$ (`eq:w1-scalar-part`, `prop:w1-normal-form`) -/

/-- Right multiplication on $\varepsilon_\gamma$: $R_p \varepsilon_\gamma =
\varepsilon_{\gamma \bar{p}}$ for $p \in \mathbb{H}$. -/
theorem octRightMul_quatEmbed_epsilonElem (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆}
    (huv : IsOrthonormalImagPair u v) (p γ : ℍ[ℝ]) :
    octRightMul V (quatEmbed huv p) (epsilonElem ι u v γ) = epsilonElem ι u v (γ * star p) := by
  let e := stdOrthonormalBasis ℝ (hatB u v)
  rw [epsilonElem_eq_sum ι huv e γ, epsilonElem_eq_sum ι huv e (γ * star p), map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [octRightMul_tmul]
  have hmem : (e α).1 ∈ (quatSubspace u v)ᗮ := by
    rw [← quatH_def, ← hatB_def]; exact (e α).2
  rw [quatEmbed_mul_perp_mul_quatEmbed huv hmem γ p]

/-- Composite right multiplication on $\varepsilon_\gamma$: $R_v R_u \varepsilon_\gamma =
\varepsilon_{\gamma \mathbf{k}}$. -/
theorem octRightMul_v_comp_u_epsilonElem (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆}
    (huv : IsOrthonormalImagPair u v) (γ : ℍ[ℝ]) :
    (octRightMul V v ∘ₗ octRightMul V u) (epsilonElem ι u v γ) = epsilonElem ι u v (γ * qk) := by
  have hu : quatEmbed huv qi = u := by simp [quatEmbed_apply, qi_def]
  have hv : quatEmbed huv qj = v := by simp [quatEmbed_apply, qj_def]
  have h1 : octRightMul V u (epsilonElem ι u v γ) = epsilonElem ι u v (γ * star qi) := by
    simpa only [hu] using octRightMul_quatEmbed_epsilonElem ι huv qi γ
  have h2 : octRightMul V v (epsilonElem ι u v (γ * star qi)) =
      epsilonElem ι u v (γ * star qi * star qj) := by
    simpa only [hv] using octRightMul_quatEmbed_epsilonElem ι huv qj (γ * star qi)
  rw [LinearMap.comp_apply, h1, h2, mul_assoc]
  congr 2
  ext <;> simp [qi_def, qj_def, qk_def]

/-- Action of the scalar part of $P_{\mathbf{a}}$ in normal-form coordinates (`eq:w1-scalar-part`):
$a_0 I + a_1 R_u + a_2 R_v + a_3 R_v R_u$ acts by right multiplication by $\hat{q}(\mathbf{a})$ on
all four quaternionic slots. -/
theorem scalarPart_w1NormalForm (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (a : Fin 4 → ℝ) (θ : Fin 3 → ℍ[ℝ]) (η : ℍ[ℝ]) :
    (a 0 • (LinearMap.id : Module.End ℝ W) + a 1 • octRightMul V u + a 2 • octRightMul V v +
        a 3 • (octRightMul V v ∘ₗ octRightMul V u))
      ((w1NormalForm ι huv).symm (θ, η)).1 =
    ((w1NormalForm ι huv).symm (fun j ↦ θ j * qHatQuat a, η * qHatQuat a)).1 := by
  have hu : quatEmbed huv qi = u := by simp [quatEmbed_apply, qi_def]
  have hv : quatEmbed huv qj = v := by simp [quatEmbed_apply, qj_def]
  have hqHat : qHatQuat a = a 0 • (1 : ℍ[ℝ]) + a 1 • qi + a 2 • qj + a 3 • qk := by
    ext <;> simp [qHatQuat_def, qi_def, qj_def, qk_def]
  have hqConj : star qk * qHatQuat a * qk =
      a 0 • (1 : ℍ[ℝ]) + a 1 • star qi + a 2 • star qj + a 3 • qk := by
    ext <;> simp [qHatQuat_def, qi_def, qj_def, qk_def]
  rw [w1NormalForm_symm_apply, w1NormalForm_symm_apply, map_add, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.comp_apply,
      octRightMul_tmul, TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
    congr 1
    have hmul_u : quatEmbed huv (θ j) * u = quatEmbed huv (θ j * qi) := by rw [map_mul, hu]
    have hmul_v : quatEmbed huv (θ j) * v = quatEmbed huv (θ j * qj) := by rw [map_mul, hv]
    have hmul_uv : quatEmbed huv (θ j) * u * v = quatEmbed huv (θ j * qk) := by
      have h1 : quatEmbed huv (θ j * qi) * v = quatEmbed huv (θ j * qi * qj) := by
        rw [map_mul (quatEmbed huv) (θ j * qi) qj, hv]
      rw [hmul_u, h1, mul_assoc,
        show qi * qj = qk by ext <;> simp [qi_def, qj_def, qk_def]]
    rw [hmul_uv, hmul_u, hmul_v, hqHat]
    simp only [mul_add, mul_smul_comm, mul_one, map_add, quatEmbed_map_smul]
  · set γ : ℍ[ℝ] := star qk * η * qk
    have hRu : octRightMul V u (epsilonElem ι u v γ) = epsilonElem ι u v (γ * star qi) := by
      simpa only [hu] using octRightMul_quatEmbed_epsilonElem ι huv qi γ
    have hRv : octRightMul V v (epsilonElem ι u v γ) = epsilonElem ι u v (γ * star qj) := by
      simpa only [hv] using octRightMul_quatEmbed_epsilonElem ι huv qj γ
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [hRu, hRv, octRightMul_v_comp_u_epsilonElem ι huv γ]
    simp only [← epsilonElemLinear_apply, ← map_smul, ← map_add]
    congr 1
    have hmul : γ * (star qk * qHatQuat a * qk) = star qk * (η * qHatQuat a) * qk := by
      simp only [γ, mul_assoc]
      congr 1
      rw [← mul_assoc qk, show qk * star qk = 1 by ext <;> simp [qk_def], one_mul]
    rw [← hmul, hqConj]
    simp only [mul_add, mul_smul_comm, mul_one]

end NormalForm

/-! ### Block matrix of $h$ and $P_{\mathbf{a}}$ on $W_{\mathbf{1}}$ (`lem:fixed-sector-h`) -/

section BlockMatrix

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "W" => 𝕆 ⊗[ℝ] V

private noncomputable def hatBBasisOfTriple_fs {u v l : 𝕆} (ht : IsCayleyDicksonTriple u v l) :
    OrthonormalBasis (Fin 4) ℝ (hatB u v) := by
  have huv := ht.isOrthonormalImagPair
  have hl : l ∈ hatB u v := by
    rw [hatB_def, quatH_def]; exact ht.mem_quatSubspace_orthogonal
  let f : Fin 4 → hatB u v := fun α ↦
    ⟨quatEmbed huv (qBasis α) * l, quatEmbed_mul_mem_hatB huv hl (qBasis α)⟩
  have hnorml : ‖l‖ = 1 := ((isCayleyDicksonTriple_def u v l).mp ht).2.2.2.2.2.1
  have horth : Orthonormal ℝ f := orthonormal_iff_ite.mpr fun i j ↦ by
    change ⟪quatEmbed huv (qBasis i) * l, quatEmbed huv (qBasis j) * l⟫_ℝ = _
    rw [CayleyDickson.inner_mul_mul_right, hnorml, one_pow, one_mul, quatEmbed_inner,
      inner_qBasis_fs]
  exact (basisOfOrthonormalOfCardEqFinrank horth
    (by simp [finrank_hatB huv])).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact horth)

private lemma hatBBasisOfTriple_fs_apply {u v l : 𝕆} (ht : IsCayleyDicksonTriple u v l)
    (α : Fin 4) :
    (hatBBasisOfTriple_fs ht α : 𝕆) = quatEmbed ht.isOrthonormalImagPair (qBasis α) * l := by
  simp [hatBBasisOfTriple_fs, Module.Basis.coe_toOrthonormalBasis,
    coe_basisOfOrthonormalOfCardEqFinrank]

private noncomputable def adaptedVBasis (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v l : 𝕆}
    (ht : IsCayleyDicksonTriple u v l) : OrthonormalBasis (Fin 3 ⊕ Fin 4) ℝ V := by
  have huv := ht.isOrthonormalImagPair
  let eB := hatBBasisOfTriple_fs ht
  let f : Fin 3 ⊕ Fin 4 → V :=
    Sum.elim (rhoVec ι huv) (fun α ↦ ι.symm ⟨(eB α).1, hatB_le_imaginary u v (eB α).2⟩)
  have horth : Orthonormal ℝ f := orthonormal_iff_ite.mpr fun a b ↦ by
    cases a with
    | inl i => cases b with
      | inl j => simp [f, inner_rhoVec]
      | inr β =>
        have hor : ⟪quatEmbed huv (qImagBasis i), (eB β).1⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal (quatH u v) (eB β).1).mp (hatB_def u v ▸ (eB β).2) _
            (quatEmbed_mem_quatH huv (qImagBasis i))
        simp only [f, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
        rw [← ι.inner_map_map]
        change ⟪(ι (rhoVec ι huv i) : 𝕆), (ι (ι.symm _) : 𝕆)⟫_ℝ = 0
        rw [apply_rhoVec, LinearIsometryEquiv.apply_symm_apply]
        exact hor
    | inr α => cases b with
      | inl j =>
        have hor : ⟪quatEmbed huv (qImagBasis j), (eB α).1⟫_ℝ = 0 :=
          (Submodule.mem_orthogonal (quatH u v) (eB α).1).mp (hatB_def u v ▸ (eB α).2) _
            (quatEmbed_mem_quatH huv (qImagBasis j))
        simp only [f, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
        rw [← ι.inner_map_map]
        change ⟪(ι (ι.symm _) : 𝕆), (ι (rhoVec ι huv j) : 𝕆)⟫_ℝ = 0
        rw [apply_rhoVec, LinearIsometryEquiv.apply_symm_apply, real_inner_comm]
        exact hor
      | inr β =>
        simp only [f, Sum.elim_inr, Sum.inr.injEq]
        rw [ι.symm.inner_map_map]
        exact orthonormal_iff_ite.mp eB.orthonormal α β
  exact (basisOfOrthonormalOfCardEqFinrank horth
    (by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      finrank_eq_seven ι])).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact horth)

private lemma adaptedVBasis_inl (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v l : 𝕆} (ht : IsCayleyDicksonTriple u v l)
    (i : Fin 3) : adaptedVBasis ι ht (Sum.inl i) = rhoVec ι ht.isOrthonormalImagPair i := by
  simp [adaptedVBasis, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]

private lemma adaptedVBasis_inr (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v l : 𝕆} (ht : IsCayleyDicksonTriple u v l)
    (α : Fin 4) :
    adaptedVBasis ι ht (Sum.inr α) =
      ι.symm ⟨(hatBBasisOfTriple_fs ht α).1,
        hatB_le_imaginary u v (hatBBasisOfTriple_fs ht α).2⟩ := by
  simp [adaptedVBasis, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]

private lemma structureOp_subHA_w1 (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (θ : Fin 3 → ℍ[ℝ]) :
    structureOp ι (∑ j : Fin 3, quatEmbed huv (θ j) ⊗ₜ[ℝ] rhoVec ι huv j) =
      (∑ i : Fin 3, quatEmbed huv (hAA θ i) ⊗ₜ[ℝ] rhoVec ι huv i) +
        epsilonElem ι u v (∑ j : Fin 3, star (θ j * qImagBasis j)) := by
  obtain ⟨l, ht⟩ := exists_cdTriple_of_orthonormal_pair huv
  have hl : l ∈ (quatSubspace u v)ᗮ := ht.mem_quatSubspace_orthogonal
  rw [map_sum]
  simp_rw [structureOp_tmul_of_orthonormalBasis ι (adaptedVBasis ι ht), Fintype.sum_sum_type,
    Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [adaptedVBasis_inl, apply_rhoVec, ← TensorProduct.sum_tmul, hAA_apply, map_sum, map_mul]
  · rw [epsilonElem_eq_sum ι huv (hatBBasisOfTriple_fs ht), Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp_rw [adaptedVBasis_inr, LinearIsometryEquiv.apply_symm_apply, apply_rhoVec,
      ← TensorProduct.sum_tmul, map_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hatBBasisOfTriple_fs_apply ht α, quatEmbed_mul_perp_mul_quatEmbed huv hl,
      quatEmbed_mul_perp_mul_quatEmbed huv hl, quatEmbed_mul_quatEmbed_mul_perp huv hl,
      star_mul, mul_assoc]

private lemma structureOp_epsilonElem_w1 (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆}
    (huv : IsOrthonormalImagPair u v) (γ : ℍ[ℝ]) :
    structureOp ι (epsilonElem ι u v γ) =
      (∑ i : Fin 3, quatEmbed huv ((-4 : ℝ) • (star γ * qImagBasis i)) ⊗ₜ[ℝ] rhoVec ι huv i) +
        epsilonElem ι u v ((-4 * γ.re : ℝ) : ℍ[ℝ]) := by
  obtain ⟨l, ht⟩ := exists_cdTriple_of_orthonormal_pair huv
  have hl : l ∈ (quatSubspace u v)ᗮ := ht.mem_quatSubspace_orthogonal
  have hnorml : ‖l‖ = 1 := ((isCayleyDicksonTriple_def u v l).mp ht).2.2.2.2.2.1
  conv_lhs => rw [epsilonElem_eq_sum ι huv (hatBBasisOfTriple_fs ht) γ]
  rw [map_sum]
  simp_rw [structureOp_tmul_of_orthonormalBasis ι (adaptedVBasis ι ht), Fintype.sum_sum_type,
    Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [adaptedVBasis_inl, apply_rhoVec, LinearIsometryEquiv.apply_symm_apply,
      ← TensorProduct.sum_tmul]
    congr 1
    have hterm : ∀ β : Fin 4,
        (quatEmbed huv (qImagBasis i) * (hatBBasisOfTriple_fs ht β).1) *
            (quatEmbed huv γ * (hatBBasisOfTriple_fs ht β).1) =
          -quatEmbed huv (star γ * qImagBasis i) := fun β ↦ by
      rw [hatBBasisOfTriple_fs_apply ht β, quatEmbed_mul_quatEmbed_mul_perp huv hl,
        quatEmbed_mul_quatEmbed_mul_perp huv hl,
        quatEmbed_mul_perp_mul_quatEmbed_mul_perp huv hl, hnorml, one_pow, neg_smul, one_smul,
        star_mul, mul_assoc, ← mul_assoc (star (qBasis β)), star_qBasis_mul_self, one_mul]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_neg, ← neg_smul, quatEmbed_map_smul]
    norm_num
  · rw [epsilonElem_eq_sum ι huv (hatBBasisOfTriple_fs ht), Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp_rw [adaptedVBasis_inr, LinearIsometryEquiv.apply_symm_apply, ← TensorProduct.sum_tmul]
    congr 1
    have hterm : ∀ β : Fin 4,
        ((hatBBasisOfTriple_fs ht α).1 * (hatBBasisOfTriple_fs ht β).1) *
            (quatEmbed huv γ * (hatBBasisOfTriple_fs ht β).1) =
          -(quatEmbed huv ((qBasis β * γ * star (qBasis β)) * qBasis α) * l) := fun β ↦ by
      rw [hatBBasisOfTriple_fs_apply ht α, hatBBasisOfTriple_fs_apply ht β,
        quatEmbed_mul_perp_mul_quatEmbed_mul_perp huv hl, hnorml, one_pow, neg_smul, one_smul,
        quatEmbed_mul_quatEmbed_mul_perp huv hl, neg_mul,
        quatEmbed_mul_quatEmbed_mul_perp huv hl, mul_assoc (qBasis β * γ), mul_assoc (qBasis β)]
    simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.sum_mul, ← map_sum, ← Finset.sum_mul,
      sum_qBasis_mul_mul_star γ]
    rw [hatBBasisOfTriple_fs_apply ht α, quatEmbed_mul_quatEmbed_mul_perp huv hl, ← neg_mul,
      ← map_neg]
    congr 2
    ext <;> simp <;> ring

/-- Four-block formula for $\Phi h \Phi^{-1}$ on $\mathbb{H}^3 \times \mathbb{H}$
(`lem:fixed-sector-h`, `eq:fixed-sector-h-blocks`). -/
theorem structureOp_w1NormalForm (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (x : (Fin 3 → ℍ[ℝ]) × ℍ[ℝ]) :
    w1NormalForm ι huv ⟨structureOp ι ((w1NormalForm ι huv).symm x).1,
        structureOp_mapsTo_sectorW1 ι u v _ ((w1NormalForm ι huv).symm x).2⟩ =
      (hAA x.1 + hA0 x.2, h0A x.1 + h00 x.2) := by
  rcases x with ⟨θ, η⟩
  apply (w1NormalForm ι huv).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  change structureOp ι ((w1NormalForm ι huv).symm (θ, η)).1 =
    ((w1NormalForm ι huv).symm (hAA θ + hA0 η, h0A θ + h00 η)).1
  rw [w1NormalForm_symm_apply, map_add, structureOp_subHA_w1 ι huv θ,
    structureOp_epsilonElem_w1 ι huv (star qk * η * qk), w1NormalForm_symm_apply]
  have hA : (∑ i : Fin 3, quatEmbed huv (hAA θ i) ⊗ₜ[ℝ] rhoVec ι huv i) +
      (∑ i : Fin 3, quatEmbed huv ((-4 : ℝ) • (star (star qk * η * qk) * qImagBasis i)) ⊗ₜ[ℝ]
        rhoVec ι huv i) =
      ∑ i : Fin 3, quatEmbed huv ((hAA θ + hA0 η) i) ⊗ₜ[ℝ] rhoVec ι huv i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← TensorProduct.add_tmul, ← map_add, Pi.add_apply, hA0_apply, star_mul, star_mul,
      star_star]
    simp only [mul_assoc]
  have hE : epsilonElem ι u v (∑ j : Fin 3, star (θ j * qImagBasis j)) +
      epsilonElem ι u v ((-4 * (star qk * η * qk).re : ℝ) : ℍ[ℝ]) =
      epsilonElem ι u v (star qk * (h0A θ + h00 η) * qk) := by
    rw [← epsilonElemLinear_apply, ← epsilonElemLinear_apply, ← map_add, epsilonElemLinear_apply]
    congr 1
    rw [mul_add, add_mul, h0A_apply, star_qk_mul_qk_conj, h00_apply, re_star_qk_mul_mul_qk]
    congr 1
    ext <;> simp [qk_def]
  rw [← hA, ← hE]
  abel

/-- Conjugation of the fixed-sector pencil $P_{\mathbf{a}}|_{W_{\mathbf{1}}}$ by the normal form
$\Phi$ equals `fixedSectorBlockOp a`. -/
theorem pencilW1_conj_w1NormalForm (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (a : Fin 4 → ℝ) :
    (w1NormalForm ι huv).conj (pencilW1 ι u v a) = fixedSectorBlockOp a := by
  refine LinearMap.ext fun ⟨θ, η⟩ ↦ ?_
  rw [LinearEquiv.conj_apply]
  change w1NormalForm ι huv (pencilW1 ι u v a ((w1NormalForm ι huv).symm (θ, η))) =
    fixedSectorBlockOp a (θ, η)
  apply (w1NormalForm ι huv).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  rw [pencilW1_apply_coe]
  have hpen : twoStepPencil ι u v a ((w1NormalForm ι huv).symm (θ, η)).1 =
      structureOp ι ((w1NormalForm ι huv).symm (θ, η)).1 -
        (a 0 • (LinearMap.id : Module.End ℝ W) + a 1 • octRightMul V u + a 2 • octRightMul V v +
          a 3 • (octRightMul V v ∘ₗ octRightMul V u))
          ((w1NormalForm ι huv).symm (θ, η)).1 := by
    simp only [twoStepPencil_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, LinearMap.comp_apply]
    abel
  have hstr : structureOp ι ((w1NormalForm ι huv).symm (θ, η)).1 =
      ((w1NormalForm ι huv).symm (hAA θ + hA0 η, h0A θ + h00 η)).1 := by
    have hs := congrArg (fun y ↦ ((w1NormalForm ι huv).symm y : W))
      (structureOp_w1NormalForm ι huv (θ, η))
    simpa using hs
  rw [hpen, hstr, scalarPart_w1NormalForm ι huv a θ η, ← Submodule.coe_sub, ← map_sub]
  congr 2
  rw [fixedSectorBlockOp_apply]
  refine Prod.ext (funext fun i ↦ ?_) ?_
  · simp only [Prod.fst_sub, Pi.sub_apply, Pi.add_apply]; abel
  · simp only [Prod.snd_sub]

end BlockMatrix

/-! ### Fixed-sector determinant, locus $Z$, and kernel properties -/

section FixedSectorDeterminantAndLocus

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
local notation "W" => 𝕆 ⊗[ℝ] V

/-- Global determinant formula on the fixed sector (`thm:fixed-sector-determinant`,
`eq:fixed-sector-determinant`):
$D_{\mathbf{1}}(\mathbf{a}) = N(\mathbf{a})\,Q_{14}(a_0, x(\mathbf{a}), y(\mathbf{a}))$. -/
theorem detW1_eq (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (a : Fin 4 → ℝ) :
    detW1 ι u v a = invN a * Q14Poly (a 0) (invX a) (invY a) := by
  have hconj : (w1NormalForm ι huv).toLinearMap ∘ₗ pencilW1 ι u v a ∘ₗ
      (w1NormalForm ι huv).symm.toLinearMap = fixedSectorBlockOp a := by
    rw [← pencilW1_conj_w1NormalForm ι huv a]
    exact LinearMap.ext fun x ↦ by simp [LinearEquiv.conj_apply]
  rw [detW1_def, ← LinearMap.det_conj (pencilW1 ι u v a) (w1NormalForm ι huv), hconj,
    det_fixedSectorBlockOp]

/-- Schur complement determinant formula on $W_{\mathbf{1}}$ (`lem:fixed-sector-schur`):
$D_{\mathbf{1}}(\mathbf{a}) = N(\mathbf{a})^4 N_3(\mathbf{a})^2 \det_{\mathbb{R}}
\mathcal{S}(\mathbf{a})$ on $N N_3 \ne 0$. -/
theorem detW1_eq_schur (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (a : Fin 4 → ℝ) (hN : invN a ≠ 0) (hN3 : invN3 a ≠ 0) :
    detW1 ι u v a = (invN a) ^ 4 * (invN3 a) ^ 2 * LinearMap.det (schurOp a) := by
  rw [detW1_eq ι huv a, Q14Poly_eq_schur a hN hN3]; ring

/-- Real fixed-sector vanishing locus
$Z = \{\mathbf{a} \in \mathbb{R}^4 : Q_{14}(a_0, x(\mathbf{a}), y(\mathbf{a})) = 0\}$
(`eq:def-Z`). -/
def locusZ : Set (Fin 4 → ℝ) := {a | Q14Poly (a 0) (invX a) (invY a) = 0}

/-- Defining formula for `locusZ`. -/
theorem locusZ_def : locusZ = {a | Q14Poly (a 0) (invX a) (invY a) = 0} := (rfl)

/-- Membership criterion in `locusZ`. -/
@[simp, grind =] theorem mem_locusZ_iff {a : Fin 4 → ℝ} :
    a ∈ locusZ ↔ Q14Poly (a 0) (invX a) (invY a) = 0 := Iff.rfl

/-- The origin belongs to the fixed-sector locus $Z$. -/
theorem zero_mem_locusZ : (0 : Fin 4 → ℝ) ∈ locusZ := by
  rw [mem_locusZ_iff, ← det_Mpol_eq_Q14, Mpol_zero, Matrix.det_zero]

/-- The fixed-sector pencil $P_{\mathbf{a}}|_{W_{\mathbf{1}}}$ has nontrivial kernel iff
$\mathbf{a} \in Z$. -/
theorem ker_pencilW1_ne_bot_iff (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆} (huv : IsOrthonormalImagPair u v)
    (a : Fin 4 → ℝ) :
    LinearMap.ker (pencilW1 ι u v a) ≠ ⊥ ↔ a ∈ locusZ := by
  have := finiteDimensional_of_iso ι
  have hker_det : LinearMap.ker (pencilW1 ι u v a) ≠ ⊥ ↔ detW1 ι u v a = 0 := by
    rw [detW1_def, not_iff_comm, ← LinearMap.isUnit_iff_ker_eq_bot,
      LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [hker_det, detW1_eq ι huv a, mul_eq_zero, mem_locusZ_iff]
  constructor
  · rintro (hN | hQ)
    · have ha0 : a = 0 := funext fun i ↦ by
        rw [invN_def, invX_def, invY_def] at hN
        have h0 : a 0 = 0 := sq_eq_zero_iff.mp (by
          nlinarith [sq_nonneg (a 1), sq_nonneg (a 2), sq_nonneg (a 3)])
        have h1 : a 1 = 0 := sq_eq_zero_iff.mp (by
          nlinarith [sq_nonneg (a 0), sq_nonneg (a 2), sq_nonneg (a 3)])
        have h2 : a 2 = 0 := sq_eq_zero_iff.mp (by
          nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 3)])
        have h3 : a 3 = 0 := sq_eq_zero_iff.mp (by
          nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)])
        fin_cases i <;> simp [h0, h1, h2, h3]
      rw [ha0]
      exact zero_mem_locusZ
    · exact hQ
  · exact Or.inr

/-- At the genuinely two-step spectral point $\mathbf{a}_*$, the fixed-sector kernel has real
dimension $1$ (`rem:new-spectrum-point`). -/
theorem finrank_ker_pencilW1_aStar (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆}
    (huv : IsOrthonormalImagPair u v) :
    Module.finrank ℝ (LinearMap.ker (pencilW1 ι u v aStar)) = 1 := by
  let e := w1NormalForm ι huv
  have hconj : ∀ w : sectorW1 ι u v,
      e (pencilW1 ι u v aStar w) = fixedSectorBlockOp aStar (e w) := fun w ↦ by
    have h := LinearMap.congr_fun (pencilW1_conj_w1NormalForm ι huv aStar) (e w)
    simpa [e, LinearEquiv.conj_apply] using h
  let eKer : LinearMap.ker (pencilW1 ι u v aStar) ≃ₗ[ℝ]
      LinearMap.ker (fixedSectorBlockOp aStar) :=
    { toFun := fun w ↦ ⟨e w.1, by
        rw [LinearMap.mem_ker, ← hconj w.1, LinearMap.mem_ker.mp w.2, map_zero]⟩
      invFun := fun x ↦ ⟨e.symm x.1, by
        rw [LinearMap.mem_ker]
        apply e.injective
        rw [hconj, LinearEquiv.apply_symm_apply, LinearMap.mem_ker.mp x.2, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul e _ _)
      left_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext (e.apply_symm_apply _) }
  rw [LinearEquiv.finrank_eq eKer, finrank_ker_fixedSectorBlockOp_aStar]

/-- When $a_3 \ne 0$, every nonzero fixed-sector kernel vector
$w \in \ker(P_{\mathbf{a}}|_{W_{\mathbf{1}}})$ has both $\Pi_+ w \ne 0$ and $\Pi_- w \ne 0$
(`cor:neither-product`). -/
theorem projPlus_and_projMinus_ne_zero_of_mem_ker_pencilW1 (ι : V ≃ₗᵢ[ℝ] Im𝕆) {u v : 𝕆}
    (huv : IsOrthonormalImagPair u v) {a : Fin 4 → ℝ} (ha3 : a 3 ≠ 0)
    {w : sectorW1 ι u v} (hw0 : w ≠ 0) (hker : pencilW1 ι u v a w = 0) :
    projPlus V u v w.1 ≠ 0 ∧ projMinus V u v w.1 ≠ 0 := by
  let e := w1NormalForm ι huv
  set θ := (e w).1
  set η := (e w).2
  have hw_eq : w = e.symm (θ, η) := (e.symm_apply_apply w).symm
  have hw_val : w.1 = (∑ j : Fin 3, quatEmbed huv (θ j) ⊗ₜ[ℝ] rhoVec ι huv j) +
      epsilonElem ι u v (star qk * η * qk) := by
    rw [hw_eq, w1NormalForm_symm_apply]
  have hsA_plus : (∑ j : Fin 3, quatEmbed huv (θ j) ⊗ₜ[ℝ] rhoVec ι huv j) ∈ halfPlus V u v :=
    (subHA_sup_subHB_eq_halfPlus ι huv ▸ le_sup_left : subHA ι u v ≤ halfPlus V u v)
      (Submodule.sum_mem _ fun j _ ↦
        tmul_mem_subHA ι (quatEmbed_mem_quatH huv (θ j)) (rhoVec_mem_subA ι huv j))
  have hsE_minus : epsilonElem ι u v (star qk * η * qk) ∈ halfMinus V u v :=
    (subBA_sup_subBB_eq_halfMinus ι huv ▸ le_sup_right : subBB ι u v ≤ halfMinus V u v)
      (epsilonElem_mem_subBB ι huv _)
  have hpA : projPlus V u v (∑ j : Fin 3, quatEmbed huv (θ j) ⊗ₜ[ℝ] rhoVec ι huv j) =
      ∑ j : Fin 3, quatEmbed huv (θ j) ⊗ₜ[ℝ] rhoVec ι huv j := by
    obtain ⟨y, hy⟩ := (range_projPlus (V := V) u v).symm ▸ hsA_plus
    rw [← hy]; exact LinearMap.congr_fun (projPlus_comp_projPlus (V := V) u v) y
  have hmA : projMinus V u v (∑ j : Fin 3, quatEmbed huv (θ j) ⊗ₜ[ℝ] rhoVec ι huv j) = 0 := by
    obtain ⟨y, hy⟩ := (range_projPlus (V := V) u v).symm ▸ hsA_plus
    rw [← hy]; exact LinearMap.congr_fun (projMinus_comp_projPlus (V := V) u v) y
  have hpE : projPlus V u v (epsilonElem ι u v (star qk * η * qk)) = 0 := by
    obtain ⟨y, hy⟩ := (range_projMinus (V := V) u v).symm ▸ hsE_minus
    rw [← hy]; exact LinearMap.congr_fun (projPlus_comp_projMinus (V := V) u v) y
  have hmE : projMinus V u v (epsilonElem ι u v (star qk * η * qk)) =
      epsilonElem ι u v (star qk * η * qk) := by
    obtain ⟨y, hy⟩ := (range_projMinus (V := V) u v).symm ▸ hsE_minus
    rw [← hy]; exact LinearMap.congr_fun (projMinus_comp_projMinus (V := V) u v) y
  have hprojP : projPlus V u v w.1 = (e.symm (θ, 0) : W) := by
    rw [hw_val, map_add, hpA, hpE, add_zero, w1NormalForm_symm_apply]
    have he0 : epsilonElem ι u v (star qk * (0 : ℍ[ℝ]) * qk) = 0 := by
      rw [mul_zero, zero_mul, ← epsilonElemLinear_apply, map_zero]
    rw [he0, add_zero]
  have hprojM : projMinus V u v w.1 = (e.symm (0, η) : W) := by
    rw [hw_val, map_add, hmA, hmE, zero_add, w1NormalForm_symm_apply]
    simp
  have hblk : fixedSectorBlockOp a (θ, η) = 0 := by
    have h := LinearMap.congr_fun (pencilW1_conj_w1NormalForm ι huv a) (θ, η)
    rw [LinearEquiv.conj_apply] at h
    change e (pencilW1 ι u v a (e.symm (θ, η))) = fixedSectorBlockOp a (θ, η) at h
    rw [← hw_eq, hker, map_zero] at h
    exact h.symm
  have hPAA : PAA a θ + hA0 η = 0 := by
    have h1 := congrArg Prod.fst hblk
    rw [fixedSectorBlockOp_apply] at h1
    funext i
    simpa [PAA_apply] using congr_fun h1 i
  have hN : invN a ≠ 0 := by
    have h3 : 0 < a 3 ^ 2 := sq_pos_of_ne_zero ha3
    rw [invN_def, invX_def, invY_def]
    nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]
  have hN3 : invN3 a ≠ 0 := by
    have h3 : 0 < a 3 ^ 2 := sq_pos_of_ne_zero ha3
    have hsq : invN3 a = (a 0 + 3) ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 := by
      rw [invN3_def, invN_def, invX_def, invY_def]; ring
    nlinarith [sq_nonneg (a 0 + 3), sq_nonneg (a 1), sq_nonneg (a 2)]
  constructor
  · intro hp0
    rw [hprojP] at hp0
    have h0 : e.symm (θ, 0) = e.symm (0, 0) := Subtype.ext <| by
      rw [hp0, show (e.symm (0, 0) : sectorW1 ι u v) = 0 from map_zero e.symm,
        ZeroMemClass.coe_zero]
    have hθ0 : θ = 0 := congrArg Prod.fst (e.symm.injective h0)
    rw [hθ0, map_zero, zero_add] at hPAA
    have hη0 : η = 0 := hA0_injective (by simpa using hPAA)
    exact hw0 (by rw [hw_eq, hθ0, hη0]; exact map_zero e.symm)
  · intro hm0
    rw [hprojM] at hm0
    have h0 : e.symm (0, η) = e.symm (0, 0) := Subtype.ext <| by
      rw [hm0, show (e.symm (0, 0) : sectorW1 ι u v) = 0 from map_zero e.symm,
        ZeroMemClass.coe_zero]
    have hη0 : η = 0 := congrArg Prod.snd (e.symm.injective h0)
    rw [hη0, map_zero, add_zero] at hPAA
    have hθ0 : θ = 0 := by
      have h1 := congrArg (PAAInv a) hPAA
      have h2 := LinearMap.congr_fun (PAAInv_comp_PAA a hN hN3) θ
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at h2
      rw [map_zero] at h1
      exact h2.symm.trans h1
    exact hw0 (by rw [hw_eq, hθ0, hη0]; exact map_zero e.symm)

end FixedSectorDeterminantAndLocus

end Papers.arxiv_2610_26613
