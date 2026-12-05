module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Jeschke, Dirk Lorenz, "Enhanced
   attenuation modelling for multispectral computed tomography", arXiv:2609.25926,
   https://arxiv.org/abs/2609.25926, DOI: https://doi.org/10.1007/s11220-026-00873-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2609_25926.BinUniqueness
public import Papers.arxiv_2609_25926.ForwardModel

import Mathlib.Algebra.Module.Submodule.Ker

/-!
# Bin-Sinogram Decomposition and Reduced Material-Energy Matrix

This module formalizes the material-energy decomposition step and the resulting uniqueness
theorems for the full bin-sinogram decomposition problem, both in the ideal full-support regime
and in the non-ideal tail-support regime governed by the reduced material-energy matrix $A^{(k)}$.
All results are proved under standard Lean axioms.

## Main declarations

- `reducedMatrix`, `reducedMatrix_def`, `reducedMatrix_apply`, `reducedMatrix_mulVec_apply`,
  `reducedMatrix_mulVec_eq_iff`, `injective_mulVec_iff_ker_eq_bot`,
  `injective_reducedMatrix_mulVec_iff`, `ker_le_ker_reducedMatrix`,
  `ker_eq_bot_of_ker_reducedMatrix_eq_bot`: the tail submatrix $A^{(k)}$ retaining rows
  $k, \dots, n_{\mathrm{spec}} - 1$, its matrix-vector action, and kernel/injectivity equivalence.
- `binSinogram_piecewiseAttenuation_eq_iff_binReading`: equivalence between equality of full
  `binSinogram` values and equality of composed `binReading ∘ A.mulVec` values via cancellation of
  the constant sub-edge integral $\int_0^{E_0} s_b(x)\,dx$.
- `theo_bin_sinogram_decomposition_ideal_binReading`,
  `theo_bin_sinogram_decomposition_ideal_binReading_existsUnique`,
  `theo_bin_sinogram_decomposition_ideal`, `theo_bin_sinogram_decomposition_ideal_existsUnique`:
  uniqueness and injectivity for the ideal bin-sinogram decomposition problem when
  $\ker A = \{0\}$ and every spectral interval is covered.
- `theo_bin_sinogram_decomposition_non_ideal_binReading`,
  `theo_bin_sinogram_decomposition_non_ideal_binReading_existsUnique`,
  `theo_bin_sinogram_decomposition_non_ideal`,
  `theo_bin_sinogram_decomposition_non_ideal_existsUnique`: uniqueness and injectivity for the
  non-ideal bin-sinogram decomposition problem when $\ker A^{(k)} = \{0\}$ and tail intervals
  $i \ge k$ are covered.

## Source correspondence

- `article_revised.tex` (`sec:bin-sino-decomp`, lines 543–566):
  `theo:bin_sinogram_decomposition_ideal`, `eq:A_reduced`,
  `theo:bin_sinogram_decomposition_non_ideal`.

## Formalization Notes

- As noted for the forward-model factorization, identifying $\Phi(z)$ with $\Psi(Az)$ requires the
  sub-edge integral $\int_0^{E_0} s_b(E)\,dE$ to vanish; however,
  `binSinogram_piecewiseAttenuation_eq_iff_binReading` shows that this constant offset cancels in
  $\Phi(z) = \Phi(w)$, so injectivity of the full `binSinogram` map holds without assuming
  $\int_0^{E_0} s_b(E)\,dE = 0$.
- The standing hypotheses $s_b \ge 0$ on $I_i$, integrability, and $0 < E_0$ are explicit; the
  composed `binReading` formulations hold for `Monotone E`, arbitrary `c : ℝ`, and arbitrary bin
  counts satisfying the support conditions.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_25926

open MeasureTheory Set Matrix

/-! ### Reduced Material-Energy Matrix and Linear Injectivity -/

section ReducedMatrix

/-- The reduced material-energy matrix retaining rows $k, \dots, n_{\mathrm{spec}} - 1$ of
$A \in \mathbb{R}^{n_{\mathrm{spec}} \times n_{\mathrm{mat}}}$. -/
def reducedMatrix {n_spec n_mat : ℕ} (A : Matrix (Fin n_spec) (Fin n_mat) ℝ)
    (k : Fin n_spec) : Matrix (Fin (n_spec - k.1)) (Fin n_mat) ℝ :=
  fun i m ↦ A ⟨k.1 + i.1, by omega⟩ m

/-- Function-level unfolding of `reducedMatrix`. -/
lemma reducedMatrix_def {n_spec n_mat : ℕ} (A : Matrix (Fin n_spec) (Fin n_mat) ℝ)
    (k : Fin n_spec) :
    reducedMatrix A k = fun i m ↦ A ⟨k.1 + i.1, by omega⟩ m := by
  unfold reducedMatrix; rfl

/-- Pointwise entry evaluation of `reducedMatrix`. -/
@[simp] lemma reducedMatrix_apply {n_spec n_mat : ℕ} (A : Matrix (Fin n_spec) (Fin n_mat) ℝ)
    (k : Fin n_spec) (i : Fin (n_spec - k.1)) (m : Fin n_mat) :
    reducedMatrix A k i m = A ⟨k.1 + i.1, by omega⟩ m := by
  unfold reducedMatrix; rfl

/-- Row-wise action of `reducedMatrix A k` on a vector $z$ shifts the row index by $k$. -/
theorem reducedMatrix_mulVec_apply {n_spec n_mat : ℕ} (A : Matrix (Fin n_spec) (Fin n_mat) ℝ)
    (k : Fin n_spec) (z : Fin n_mat → ℝ) (i : Fin (n_spec - k.1)) :
    (reducedMatrix A k *ᵥ z) i = (A *ᵥ z) ⟨k.1 + i.1, by omega⟩ := by
  simp [Matrix.mulVec, dotProduct]

/-- Equality of `reducedMatrix A k *ᵥ z` and `reducedMatrix A k *ᵥ w` holds if and only if
$(Az)_i = (Aw)_i$ on all tail indices $i \ge k$. -/
theorem reducedMatrix_mulVec_eq_iff {n_spec n_mat : ℕ} (A : Matrix (Fin n_spec) (Fin n_mat) ℝ)
    (k : Fin n_spec) (z w : Fin n_mat → ℝ) :
    reducedMatrix A k *ᵥ z = reducedMatrix A k *ᵥ w ↔
      ∀ i : Fin n_spec, k ≤ i → (A *ᵥ z) i = (A *ᵥ w) i := by
  constructor
  · intro h i hi
    let i' : Fin (n_spec - k.1) := ⟨i.1 - k.1, by omega⟩
    have hi' : (⟨k.1 + i'.1, by omega⟩ : Fin n_spec) = i := by
      ext; exact Nat.add_sub_of_le hi
    have hrow := congrFun h i'
    rwa [reducedMatrix_mulVec_apply, reducedMatrix_mulVec_apply, hi'] at hrow
  · intro h
    ext i
    rw [reducedMatrix_mulVec_apply, reducedMatrix_mulVec_apply]
    exact h ⟨k.1 + i.1, by omega⟩ (Fin.mk_le_mk.mpr (Nat.le_add_right k.1 i.1))

/-- Injectivity of matrix-vector multiplication `A.mulVec` is equivalent to trivial kernel of
`A.mulVecLin`. -/
theorem injective_mulVec_iff_ker_eq_bot {n_spec n_mat : ℕ}
    (A : Matrix (Fin n_spec) (Fin n_mat) ℝ) :
    Function.Injective A.mulVec ↔ LinearMap.ker A.mulVecLin = ⊥ := by
  rw [← Matrix.coe_mulVecLin A, LinearMap.ker_eq_bot]

/-- Injectivity of `(reducedMatrix A k).mulVec` is equivalent to trivial kernel of
`(reducedMatrix A k).mulVecLin`. -/
theorem injective_reducedMatrix_mulVec_iff {n_spec n_mat : ℕ}
    (A : Matrix (Fin n_spec) (Fin n_mat) ℝ) (k : Fin n_spec) :
    Function.Injective (reducedMatrix A k).mulVec ↔
      LinearMap.ker (reducedMatrix A k).mulVecLin = ⊥ :=
  injective_mulVec_iff_ker_eq_bot (reducedMatrix A k)

/-- The kernel of `A.mulVecLin` is contained in the kernel of `(reducedMatrix A k).mulVecLin`.
-/
theorem ker_le_ker_reducedMatrix {n_spec n_mat : ℕ} (A : Matrix (Fin n_spec) (Fin n_mat) ℝ)
    (k : Fin n_spec) :
    LinearMap.ker A.mulVecLin ≤ LinearMap.ker (reducedMatrix A k).mulVecLin := by
  intro z hz
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hz ⊢
  ext i
  rw [reducedMatrix_mulVec_apply, hz]
  rfl

/-- Trivial kernel of `(reducedMatrix A k).mulVecLin` implies trivial kernel of `A.mulVecLin`. -/
theorem ker_eq_bot_of_ker_reducedMatrix_eq_bot {n_spec n_mat : ℕ}
    (A : Matrix (Fin n_spec) (Fin n_mat) ℝ) (k : Fin n_spec)
    (hAk : LinearMap.ker (reducedMatrix A k).mulVecLin = ⊥) :
    LinearMap.ker A.mulVecLin = ⊥ :=
  eq_bot_iff.mpr ((ker_le_ker_reducedMatrix A k).trans (eq_bot_iff.mp hAk))

end ReducedMatrix

/-! ### Cancellation of the Sub-Edge Offset and Integrability Bridge -/

section SubEdgeCancellation

private lemma integrableOn_spectralInterval_of_Ico {n_spec : ℕ} {E : Fin (n_spec + 1) → ℝ}
    (hE : Monotone E) (hE_pos : 0 ≤ E 0) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ico 0 (E (Fin.last n_spec)))) (i : Fin n_spec) :
    IntegrableOn g (spectralInterval E i) := by
  rw [spectralInterval_def]
  exact hg.mono_set (Set.Ico_subset_Ico (hE_pos.trans (hE (Fin.zero_le _)))
    (hE (Fin.le_last _)))

/-- Two material sinogram vectors produce identical `binSinogram` values under
`piecewiseAttenuation` if and only if their images under `A` produce identical `binReading`
values, because the sub-edge integral $\int_0^{E_0} s_b(x)\,dx$ is independent of the material
vector and cancels. -/
theorem binSinogram_piecewiseAttenuation_eq_iff_binReading
    {n_spec n_bin n_mat : ℕ} (c : ℝ) {E : Fin (n_spec + 1) → ℝ}
    (hE : StrictMono E) (hE_pos : 0 < E 0) (s : Fin n_bin → ℝ → ℝ)
    (A : Matrix (Fin n_spec) (Fin n_mat) ℝ) (z w : Fin n_mat → ℝ)
    (hs_full_int : ∀ b : Fin n_bin, IntegrableOn (s b) (Set.Ico 0 (E (Fin.last n_spec)))) :
    binSinogram (E (Fin.last n_spec)) s (piecewiseAttenuation c E A) z =
        binSinogram (E (Fin.last n_spec)) s (piecewiseAttenuation c E A) w ↔
      binReading c E s (A *ᵥ z) = binReading c E s (A *ᵥ w) := by
  constructor <;> intro h <;> ext b
  · have hb := congrFun h b
    rw [binSinogram_piecewiseAttenuation_eq_subinterval_add_binReading c hE hE_pos s A z b
        (hs_full_int b),
      binSinogram_piecewiseAttenuation_eq_subinterval_add_binReading c hE hE_pos s A w b
        (hs_full_int b)] at hb
    exact add_left_cancel hb
  · rw [binSinogram_piecewiseAttenuation_eq_subinterval_add_binReading c hE hE_pos s A z b
        (hs_full_int b),
      binSinogram_piecewiseAttenuation_eq_subinterval_add_binReading c hE hE_pos s A w b
        (hs_full_int b),
      congrFun h b]

end SubEdgeCancellation

/-! ### Ideal Bin-Sinogram Decomposition -/

section IdealDecomposition

/-- Injectivity of the composed map $z \mapsto \Psi(Az)$ when $\ker(A) = \{0\}$ and every
spectral interval $I_i$ is covered by a bin sensitivity $s_{b_i}$ with
$\int_{I_j} s_{b_i}(E)\,dE \ne 0 \iff i \le j$. -/
theorem theo_bin_sinogram_decomposition_ideal_binReading
    {n_spec n_bin n_mat : ℕ} {c : ℝ} {E : Fin (n_spec + 1) → ℝ}
    (hE : Monotone E) (hE_pos : 0 < E 0) {s : Fin n_bin → ℝ → ℝ}
    (hs_nonneg : ∀ b : Fin n_bin, ∀ i : Fin n_spec, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_int : ∀ b : Fin n_bin, ∀ i : Fin n_spec, IntegrableOn (s b) (spectralInterval E i))
    (hs_sub : ∀ i : Fin n_spec, ∃ b : Fin n_bin, ∀ j : Fin n_spec,
      (∫ x in spectralInterval E j, s b x) ≠ 0 ↔ i ≤ j)
    {A : Matrix (Fin n_spec) (Fin n_mat) ℝ} (hA : LinearMap.ker A.mulVecLin = ⊥) :
    Function.Injective (fun z ↦ binReading c E s (A *ᵥ z)) := by
  have hPsi : Function.Injective (binReading c E s) :=
    theo_uniqueness_overdetermined hE hE_pos hs_nonneg hs_int hs_sub
  have hA_inj : Function.Injective A.mulVec := (injective_mulVec_iff_ker_eq_bot A).mpr hA
  intro z w hzw
  exact hA_inj (hPsi hzw)

/-- Unique preimage formulation for $z \mapsto \Psi(Az)$ under ideal support and trivial kernel
of $A$. -/
theorem theo_bin_sinogram_decomposition_ideal_binReading_existsUnique
    {n_spec n_bin n_mat : ℕ} {c : ℝ} {E : Fin (n_spec + 1) → ℝ}
    (hE : Monotone E) (hE_pos : 0 < E 0) {s : Fin n_bin → ℝ → ℝ}
    (hs_nonneg : ∀ b : Fin n_bin, ∀ i : Fin n_spec, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_int : ∀ b : Fin n_bin, ∀ i : Fin n_spec, IntegrableOn (s b) (spectralInterval E i))
    (hs_sub : ∀ i : Fin n_spec, ∃ b : Fin n_bin, ∀ j : Fin n_spec,
      (∫ x in spectralInterval E j, s b x) ≠ 0 ↔ i ≤ j)
    {A : Matrix (Fin n_spec) (Fin n_mat) ℝ} (hA : LinearMap.ker A.mulVecLin = ⊥) :
    ∀ y ∈ Set.range (fun z ↦ binReading c E s (A *ᵥ z)),
      ∃! z : Fin n_mat → ℝ, binReading c E s (A *ᵥ z) = y := by
  rintro y ⟨z, rfl⟩
  exact ⟨z, rfl, fun w hw ↦
    theo_bin_sinogram_decomposition_ideal_binReading hE hE_pos hs_nonneg hs_int hs_sub hA hw⟩

/-- Injectivity of the full bin-sinogram map $\Phi$ (`binSinogram`) with `piecewiseAttenuation`
when $\ker(A) = \{0\}$ and every spectral interval $I_i$ is covered by a bin sensitivity
$s_{b_i}$ satisfying $\int_{I_j} s_{b_i}(E)\,dE \ne 0 \iff i \le j$. -/
theorem theo_bin_sinogram_decomposition_ideal
    {n_spec n_bin n_mat : ℕ} {c : ℝ} {E : Fin (n_spec + 1) → ℝ}
    (hE : StrictMono E) (hE_pos : 0 < E 0) {s : Fin n_bin → ℝ → ℝ}
    (hs_nonneg : ∀ b : Fin n_bin, ∀ i : Fin n_spec, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_full_int : ∀ b : Fin n_bin, IntegrableOn (s b) (Set.Ico 0 (E (Fin.last n_spec))))
    (hs_sub : ∀ i : Fin n_spec, ∃ b : Fin n_bin, ∀ j : Fin n_spec,
      (∫ x in spectralInterval E j, s b x) ≠ 0 ↔ i ≤ j)
    {A : Matrix (Fin n_spec) (Fin n_mat) ℝ} (hA : LinearMap.ker A.mulVecLin = ⊥) :
    Function.Injective (binSinogram (E (Fin.last n_spec)) s (piecewiseAttenuation c E A)) := by
  have hs_int : ∀ b : Fin n_bin, ∀ i : Fin n_spec, IntegrableOn (s b) (spectralInterval E i) :=
    fun b i ↦ integrableOn_spectralInterval_of_Ico hE.monotone hE_pos.le (hs_full_int b) i
  intro z w hzw
  rw [binSinogram_piecewiseAttenuation_eq_iff_binReading c hE hE_pos s A z w hs_full_int] at hzw
  exact theo_bin_sinogram_decomposition_ideal_binReading
    hE.monotone hE_pos hs_nonneg hs_int hs_sub hA hzw

/-- Unique preimage formulation of injectivity for the full bin-sinogram map $\Phi$ under
ideal support and $\ker(A) = \{0\}$. -/
theorem theo_bin_sinogram_decomposition_ideal_existsUnique
    {n_spec n_bin n_mat : ℕ} {c : ℝ} {E : Fin (n_spec + 1) → ℝ}
    (hE : StrictMono E) (hE_pos : 0 < E 0) {s : Fin n_bin → ℝ → ℝ}
    (hs_nonneg : ∀ b : Fin n_bin, ∀ i : Fin n_spec, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_full_int : ∀ b : Fin n_bin, IntegrableOn (s b) (Set.Ico 0 (E (Fin.last n_spec))))
    (hs_sub : ∀ i : Fin n_spec, ∃ b : Fin n_bin, ∀ j : Fin n_spec,
      (∫ x in spectralInterval E j, s b x) ≠ 0 ↔ i ≤ j)
    {A : Matrix (Fin n_spec) (Fin n_mat) ℝ} (hA : LinearMap.ker A.mulVecLin = ⊥) :
    ∀ y ∈ Set.range (binSinogram (E (Fin.last n_spec)) s (piecewiseAttenuation c E A)),
      ∃! z : Fin n_mat → ℝ,
        binSinogram (E (Fin.last n_spec)) s (piecewiseAttenuation c E A) z = y := by
  rintro y ⟨z, rfl⟩
  exact ⟨z, rfl, fun w hw ↦
    theo_bin_sinogram_decomposition_ideal hE hE_pos hs_nonneg hs_full_int hs_sub hA hw⟩

end IdealDecomposition

/-! ### Non-Ideal Bin-Sinogram Decomposition -/

section NonIdealDecomposition

/-- Injectivity of $z \mapsto \Psi(Az)$ in the non-ideal tail-support regime: if
$\ker(A^{(k)}) = \{0\}$ and every tail interval $i \ge k$ is covered by a bin $s_{b_i}$ with
$\int_{I_j} s_{b_i}(E)\,dE \ne 0 \iff i \le j$, then `fun z ↦ binReading c E s (A *ᵥ z)` is
injective. -/
theorem theo_bin_sinogram_decomposition_non_ideal_binReading
    {n_spec n_bin n_mat : ℕ} {c : ℝ} {E : Fin (n_spec + 1) → ℝ}
    (hE : Monotone E) (hE_pos : 0 < E 0) {s : Fin n_bin → ℝ → ℝ}
    (hs_nonneg : ∀ b : Fin n_bin, ∀ i : Fin n_spec, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_int : ∀ b : Fin n_bin, ∀ i : Fin n_spec, IntegrableOn (s b) (spectralInterval E i))
    (k : Fin n_spec)
    (hs_tail : ∀ i : Fin n_spec, k ≤ i → ∃ b : Fin n_bin, ∀ j : Fin n_spec,
      (∫ x in spectralInterval E j, s b x) ≠ 0 ↔ i ≤ j)
    {A : Matrix (Fin n_spec) (Fin n_mat) ℝ}
    (hAk : LinearMap.ker (reducedMatrix A k).mulVecLin = ⊥) :
    Function.Injective (fun z ↦ binReading c E s (A *ᵥ z)) := by
  intro z w hzw
  have htail : ∀ i : Fin n_spec, k ≤ i → (A *ᵥ z) i = (A *ᵥ w) i :=
    theo_uniqueness_underdetermined hE hE_pos hs_nonneg hs_int k hs_tail hzw
  have hred : reducedMatrix A k *ᵥ z = reducedMatrix A k *ᵥ w :=
    (reducedMatrix_mulVec_eq_iff A k z w).mpr htail
  exact (injective_reducedMatrix_mulVec_iff A k).mpr hAk hred

/-- Unique preimage formulation for $z \mapsto \Psi(Az)$ in the non-ideal tail-support regime
when $\ker(A^{(k)}) = \{0\}$. -/
theorem theo_bin_sinogram_decomposition_non_ideal_binReading_existsUnique
    {n_spec n_bin n_mat : ℕ} {c : ℝ} {E : Fin (n_spec + 1) → ℝ}
    (hE : Monotone E) (hE_pos : 0 < E 0) {s : Fin n_bin → ℝ → ℝ}
    (hs_nonneg : ∀ b : Fin n_bin, ∀ i : Fin n_spec, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_int : ∀ b : Fin n_bin, ∀ i : Fin n_spec, IntegrableOn (s b) (spectralInterval E i))
    (k : Fin n_spec)
    (hs_tail : ∀ i : Fin n_spec, k ≤ i → ∃ b : Fin n_bin, ∀ j : Fin n_spec,
      (∫ x in spectralInterval E j, s b x) ≠ 0 ↔ i ≤ j)
    {A : Matrix (Fin n_spec) (Fin n_mat) ℝ}
    (hAk : LinearMap.ker (reducedMatrix A k).mulVecLin = ⊥) :
    ∀ y ∈ Set.range (fun z ↦ binReading c E s (A *ᵥ z)),
      ∃! z : Fin n_mat → ℝ, binReading c E s (A *ᵥ z) = y := by
  rintro y ⟨z, rfl⟩
  exact ⟨z, rfl, fun w hw ↦
    theo_bin_sinogram_decomposition_non_ideal_binReading
      hE hE_pos hs_nonneg hs_int k hs_tail hAk hw⟩

/-- Injectivity of the full bin-sinogram map $\Phi$ (`binSinogram`) with `piecewiseAttenuation`
in the non-ideal tail-support regime when $\ker(A^{(k)}) = \{0\}$ and every tail interval
$i \ge k$ is covered by a bin $s_{b_i}$ with $\int_{I_j} s_{b_i}(E)\,dE \ne 0 \iff i \le j$. -/
theorem theo_bin_sinogram_decomposition_non_ideal
    {n_spec n_bin n_mat : ℕ} {c : ℝ} {E : Fin (n_spec + 1) → ℝ}
    (hE : StrictMono E) (hE_pos : 0 < E 0) {s : Fin n_bin → ℝ → ℝ}
    (hs_nonneg : ∀ b : Fin n_bin, ∀ i : Fin n_spec, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_full_int : ∀ b : Fin n_bin, IntegrableOn (s b) (Set.Ico 0 (E (Fin.last n_spec))))
    (k : Fin n_spec)
    (hs_tail : ∀ i : Fin n_spec, k ≤ i → ∃ b : Fin n_bin, ∀ j : Fin n_spec,
      (∫ x in spectralInterval E j, s b x) ≠ 0 ↔ i ≤ j)
    {A : Matrix (Fin n_spec) (Fin n_mat) ℝ}
    (hAk : LinearMap.ker (reducedMatrix A k).mulVecLin = ⊥) :
    Function.Injective (binSinogram (E (Fin.last n_spec)) s (piecewiseAttenuation c E A)) := by
  have hs_int : ∀ b : Fin n_bin, ∀ i : Fin n_spec, IntegrableOn (s b) (spectralInterval E i) :=
    fun b i ↦ integrableOn_spectralInterval_of_Ico hE.monotone hE_pos.le (hs_full_int b) i
  intro z w hzw
  rw [binSinogram_piecewiseAttenuation_eq_iff_binReading c hE hE_pos s A z w hs_full_int] at hzw
  exact theo_bin_sinogram_decomposition_non_ideal_binReading
    hE.monotone hE_pos hs_nonneg hs_int k hs_tail hAk hzw

/-- Unique preimage formulation of injectivity for the full bin-sinogram map $\Phi$ in the
non-ideal tail-support regime when $\ker(A^{(k)}) = \{0\}$. -/
theorem theo_bin_sinogram_decomposition_non_ideal_existsUnique
    {n_spec n_bin n_mat : ℕ} {c : ℝ} {E : Fin (n_spec + 1) → ℝ}
    (hE : StrictMono E) (hE_pos : 0 < E 0) {s : Fin n_bin → ℝ → ℝ}
    (hs_nonneg : ∀ b : Fin n_bin, ∀ i : Fin n_spec, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_full_int : ∀ b : Fin n_bin, IntegrableOn (s b) (Set.Ico 0 (E (Fin.last n_spec))))
    (k : Fin n_spec)
    (hs_tail : ∀ i : Fin n_spec, k ≤ i → ∃ b : Fin n_bin, ∀ j : Fin n_spec,
      (∫ x in spectralInterval E j, s b x) ≠ 0 ↔ i ≤ j)
    {A : Matrix (Fin n_spec) (Fin n_mat) ℝ}
    (hAk : LinearMap.ker (reducedMatrix A k).mulVecLin = ⊥) :
    ∀ y ∈ Set.range (binSinogram (E (Fin.last n_spec)) s (piecewiseAttenuation c E A)),
      ∃! z : Fin n_mat → ℝ,
        binSinogram (E (Fin.last n_spec)) s (piecewiseAttenuation c E A) z = y := by
  rintro y ⟨z, rfl⟩
  exact ⟨z, rfl, fun w hw ↦
    theo_bin_sinogram_decomposition_non_ideal hE hE_pos hs_nonneg hs_full_int k hs_tail hAk hw⟩

end NonIdealDecomposition

end Papers.arxiv_2609_25926

end
