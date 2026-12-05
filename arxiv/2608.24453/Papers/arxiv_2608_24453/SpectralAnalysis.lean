module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kuehn, Giacomo Landi, "Unstable
   Manifolds for the Kuramoto Model: Convergence to the Ott-Antonsen Manifold",
   arXiv:2608.24453, https://arxiv.org/abs/2608.24453. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Papers.arxiv_2608_24453.KuramotoModel

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Spectral Analysis of Coherent and Partially Coherent Kuramoto Equilibria

Formalizes Section 2 (`Spectral_Analysis.tex`: Proposition 0.2 Parts (i)–(iv)) and shared basis
vectors and Jacobian symmetry/block formulas of Kuehn and Landi (`arXiv:2608.24453`), proved
under standard Lean axioms. Proposition 0.2 Part (v), Remark 0.1, and Appendix B are formalized
in `Papers.arxiv_2608_24453.SpectralIncoherent`.

## Main declarations

- `onesVec`, `cosVec`, `sinVec`, `harmonicCosVec`, `harmonicSinVec`, `circulantFourierVec`:
  basis and mode vectors on `EuclideanSpace ℝ (Fin N)` and `Fin N → ℂ`.
- `kuramotoJacobian_isHermitian`, `kuramotoJacobianCLM_isSymmetric`,
  `kuramotoJacobian_coherentEquilibrium`, `kuramotoJacobian_partiallyCoherentEquilibrium`:
  symmetry and explicit block formulas for the Kuramoto Jacobian.
- `eigenspace_zero_coherentEquilibrium`, `eigenspace_neg_coherentEquilibrium`,
  `hasEigenvalue_coherentEquilibrium_iff`: coherent equilibrium spectrum (`0` and `-K`).
- `eigenspace_zero_partiallyCoherent`, `eigenspace_K_partiallyCoherent`,
  `eigenspace_pos_partiallyCoherent`, `eigenspace_neg_partiallyCoherent`,
  `eigenspace_zero_onePartiallyCoherent`, `eigenspace_K_onePartiallyCoherent`,
  `eigenspace_third_onePartiallyCoherent`, `hasEigenvalue_onePartiallyCoherent_iff`,
  `hasEigenvalue_partiallyCoherent_iff`, `eigenspace_zero_halfPartiallyCoherent`,
  `eigenspace_K_halfPartiallyCoherent`, `hasEigenvalue_halfPartiallyCoherent_iff`,
  `hasEigenvalue_partiallyCoherent_two_one_iff`: `J`-partially coherent spectra for `1 ≤ J ≤ N/2`.

## Source correspondence (`arXiv:2608.24453`)

- `Spectral_Analysis.tex` (`\label{prop_spectral}`, Parts (i)–(iv))

## Formalization Notes

Proposition 0.2(ii) implicitly assumes `N ≥ 3` (`N = 2, J = 1` lies in Part (iv),
`hasEigenvalue_partiallyCoherent_two_one_iff`).
-/

public section

open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2608_24453

/-! ### 1. Basis Vectors, Symmetry, and Explicit Jacobian Formulas -/

section BasicVectorsAndJacobian

/-- All-ones vector `\underline{1} ∈ ℝ^N`. -/
noncomputable def onesVec (N : ℕ) : EuclideanSpace ℝ (Fin N) :=
  (WithLp.equiv 2 (Fin N → ℝ)).symm fun _ ↦ 1

@[simp, grind =]
theorem onesVec_apply (N : ℕ) (i : Fin N) : onesVec N i = 1 := by rfl

/-- Cosine vector `\underline{c}(θ) = (cos θ_j)_j`. -/
noncomputable def cosVec {N : ℕ} (θ : Fin N → ℝ) : EuclideanSpace ℝ (Fin N) :=
  (WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ Real.cos (θ i)

@[simp, grind =]
theorem cosVec_apply {N : ℕ} (θ : Fin N → ℝ) (i : Fin N) : cosVec θ i = Real.cos (θ i) := by rfl

/-- Sine vector `\underline{s}(θ) = (sin θ_j)_j`. -/
noncomputable def sinVec {N : ℕ} (θ : Fin N → ℝ) : EuclideanSpace ℝ (Fin N) :=
  (WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ Real.sin (θ i)

@[simp, grind =]
theorem sinVec_apply {N : ℕ} (θ : Fin N → ℝ) (i : Fin N) : sinVec θ i = Real.sin (θ i) := by rfl

/-- Canonical harmonic cosine vector `(cos(2π j / N))_{j=0}^{N-1}` (Remark 0.1). -/
noncomputable def harmonicCosVec (N : ℕ) : EuclideanSpace ℝ (Fin N) :=
  (WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ Real.cos (2 * Real.pi * (i : ℝ) / N)

@[simp, grind =]
theorem harmonicCosVec_apply (N : ℕ) (i : Fin N) :
    harmonicCosVec N i = Real.cos (2 * Real.pi * (i : ℝ) / N) := by rfl

/-- Canonical harmonic sine vector `(sin(2π j / N))_{j=0}^{N-1}` (Remark 0.1). -/
noncomputable def harmonicSinVec (N : ℕ) : EuclideanSpace ℝ (Fin N) :=
  (WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ Real.sin (2 * Real.pi * (i : ℝ) / N)

@[simp, grind =]
theorem harmonicSinVec_apply (N : ℕ) (i : Fin N) :
    harmonicSinVec N i = Real.sin (2 * Real.pi * (i : ℝ) / N) := by rfl

/-- Complex Fourier mode `w^{(k)}_j = exp(2π i k j / N)` (Appendix B). -/
noncomputable def circulantFourierVec (N : ℕ) (k : Fin N) : Fin N → ℂ :=
  fun j ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ))

@[simp, grind =]
theorem circulantFourierVec_apply (N : ℕ) (k j : Fin N) :
    circulantFourierVec N k j =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (j : ℂ) / (N : ℂ)) := by rfl

/-- The Kuramoto Jacobian matrix `DV(θ)` is real symmetric (`IsHermitian`). -/
theorem kuramotoJacobian_isHermitian (K : ℝ) (N : ℕ) (θ : Fin N → ℝ) :
    (kuramotoJacobian K N θ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial]
  by_cases hij : j = i
  · subst hij; rfl
  · rw [kuramotoJacobian_apply_ne K N θ hij, kuramotoJacobian_apply_ne K N θ (Ne.symm hij),
      ← Real.cos_neg, neg_sub]

/-- `kuramotoJacobianCLM K N θ` is symmetric on `EuclideanSpace ℝ (Fin N)`. -/
theorem kuramotoJacobianCLM_isSymmetric (K : ℝ) (N : ℕ) (θ : EuclideanSpace ℝ (Fin N)) :
    (kuramotoJacobianCLM K N θ).toLinearMap.IsSymmetric := by
  intro u v
  simp only [ContinuousLinearMap.coe_coe, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    kuramotoJacobianCLM_apply, Matrix.mulVec, dotProduct]
  have hsym : ∀ i j : Fin N, kuramotoJacobian K N θ j i = kuramotoJacobian K N θ i j :=
    fun i j ↦ by simpa using (kuramotoJacobian_isHermitian K N θ).apply i j
  calc ∑ i : Fin N, v i * ∑ j : Fin N, kuramotoJacobian K N θ i j * u j
      = ∑ i : Fin N, ∑ j : Fin N, v i * (kuramotoJacobian K N θ i j * u j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum ..
    _ = ∑ j : Fin N, ∑ i : Fin N, (kuramotoJacobian K N θ j i * v i) * u j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
            rw [hsym i j]; ring
    _ = ∑ j : Fin N, (∑ i : Fin N, kuramotoJacobian K N θ j i * v i) * u j :=
          Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul ..).symm

/-- Explicit Jacobian at a coherent equilibrium: `DV(θ^\star) = (K / N)(𝟙 - N I)`. -/
theorem kuramotoJacobian_coherentEquilibrium (K : ℝ) (N : ℕ) (q : ℝ) :
    kuramotoJacobian K N (coherentEquilibrium N q) =
      (K / N) • (Matrix.of (fun _ _ ↦ (1 : ℝ)) - (N : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; rw [kuramotoJacobian_apply_diag]
    have hsum : (∑ k ∈ Finset.univ.erase i,
        Real.cos (coherentEquilibrium N q k - coherentEquilibrium N q i)) = (N : ℝ) - 1 := by
      simp [coherentEquilibrium_apply, Finset.card_erase_of_mem (Finset.mem_univ i),
        Nat.cast_sub (Fin.pos i)]
    rw [hsum]; simp only [↓reduceIte]; ring
  · rw [kuramotoJacobian_apply_ne K N _ hij]; simp [coherentEquilibrium_apply, hij]

private lemma card_filter_lt {N J : ℕ} (hJN : J ≤ N) :
    (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < J).card = J := by
  have hbi : (Finset.univ.filter fun k : Fin N ↦ (k : ℕ) < J) =
      Finset.univ.map ⟨fun x : Fin J ↦ ⟨x.1, lt_of_lt_of_le x.isLt hJN⟩,
        fun x y h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hk ↦ ⟨⟨k.1, hk⟩, rfl⟩, by rintro ⟨x, -, rfl⟩; exact x.isLt⟩
  rw [hbi, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma card_filter_not_lt {N J : ℕ} (hJN : J ≤ N) :
    (Finset.univ.filter fun j : Fin N ↦ ¬(j : ℕ) < J).card = N - J := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
    (p := fun k : Fin N ↦ (k : ℕ) < J)
  rw [card_filter_lt hJN, Finset.card_univ, Fintype.card_fin] at h; omega

/-- Explicit 2×2 block Jacobian at a `J`-partially coherent equilibrium (`J ≤ N`). -/
theorem kuramotoJacobian_partiallyCoherentEquilibrium (K : ℝ) {N J : ℕ} (hJN : J ≤ N) (q : ℝ) :
    kuramotoJacobian K N (partiallyCoherentEquilibrium N J q) =
      (K / N) • Matrix.of fun i j : Fin N ↦
        (if (i : ℕ) < J ↔ (j : ℕ) < J then (1 : ℝ) else -1) +
          if i = j then (if (i : ℕ) < J then (N : ℝ) - 2 * J else 2 * J - (N : ℝ)) else 0 := by
  ext i j
  have hcos : ∀ a b : Fin N,
      Real.cos (partiallyCoherentEquilibrium N J q a - partiallyCoherentEquilibrium N J q b) =
        if (a : ℕ) < J ↔ (b : ℕ) < J then 1 else -1 := fun a b ↦ by
    simp only [partiallyCoherentEquilibrium_apply]
    by_cases ha : (a : ℕ) < J <;> by_cases hb : (b : ℕ) < J <;> simp [ha, hb]
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; rw [kuramotoJacobian_apply_diag]; simp only [↓reduceIte, iff_self]; congr 1
    have hfull : (∑ k : Fin N, Real.cos (partiallyCoherentEquilibrium N J q k -
        partiallyCoherentEquilibrium N J q i)) = 1 + ∑ k ∈ Finset.univ.erase i,
          Real.cos (partiallyCoherentEquilibrium N J q k -
            partiallyCoherentEquilibrium N J q i) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]; simp
    have hsgn : (∑ k : Fin N, if (k : ℕ) < J then (1 : ℝ) else -1) = 2 * (J : ℝ) - N := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, card_filter_lt hJN,
        card_filter_not_lt hJN, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hJN]; ring
    by_cases hi : (i : ℕ) < J
    · have hsum_all : (∑ k : Fin N, Real.cos (partiallyCoherentEquilibrium N J q k -
          partiallyCoherentEquilibrium N J q i)) = 2 * (J : ℝ) - N := by
        simpa only [hcos, hi, iff_true] using hsgn
      simp only [hi, ↓reduceIte]; linarith
    · have hsum_all : (∑ k : Fin N, Real.cos (partiallyCoherentEquilibrium N J q k -
          partiallyCoherentEquilibrium N J q i)) = (N : ℝ) - 2 * J := by
        have hneg : (∑ k : Fin N, if ¬(k : ℕ) < J then (1 : ℝ) else -1) =
            -(∑ k : Fin N, if (k : ℕ) < J then (1 : ℝ) else -1) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
        simpa only [hcos, hi, iff_false] using hneg.trans (by rw [hsgn]; ring)
      simp only [hi, ↓reduceIte]; linarith
  · rw [kuramotoJacobian_apply_ne K N _ hij, hcos j i]
    simp only [hij, ↓reduceIte, add_zero, iff_comm]

end BasicVectorsAndJacobian

/-! ### 2. Shared Linear-Algebra Helpers -/

section Helpers

private lemma hasEigenvalue_of_finrank_pos {N : ℕ}
    (T : Module.End ℝ (EuclideanSpace ℝ (Fin N))) (μ : ℝ)
    (hpos : 0 < Module.finrank ℝ (Module.End.eigenspace T μ)) :
    Module.End.HasEigenvalue T μ := by
  rw [Module.End.hasEigenvalue_iff]
  intro hbot; rw [hbot, finrank_bot] at hpos; exact lt_irrefl 0 hpos

private lemma finrank_span_single_add_ref {N : ℕ} (S : Finset (Fin N)) (j₀ : Fin N)
    (hj₀ : j₀ ∉ S) (c : Fin N → ℝ) :
    Module.finrank ℝ (Submodule.span ℝ {v : EuclideanSpace ℝ (Fin N) |
      ∃ j ∈ S, v = EuclideanSpace.single j (1 : ℝ) +
        c j • EuclideanSpace.single j₀ (1 : ℝ)}) = S.card := by
  let f : {j : Fin N // j ∈ S} → EuclideanSpace ℝ (Fin N) :=
    fun j ↦ EuclideanSpace.single j.1 (1 : ℝ) + c j.1 • EuclideanSpace.single j₀ (1 : ℝ)
  have hrange : Set.range f = {v : EuclideanSpace ℝ (Fin N) |
      ∃ j ∈ S, v = EuclideanSpace.single j (1 : ℝ) +
        c j • EuclideanSpace.single j₀ (1 : ℝ)} := by
    ext v; simp only [Set.mem_range, Set.mem_ofPred_eq, f]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j.1, j.2, hj.symm⟩, fun ⟨j, hjS, hv⟩ ↦ ⟨⟨j, hjS⟩, hv.symm⟩⟩
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]; intro g hg k
    have hk := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x.ofLp k.1) hg
    have hk_ne : k.1 ≠ j₀ := fun h ↦ hj₀ (h ▸ k.2)
    change (∑ j : {j : Fin N // j ∈ S}, g j • f j).ofLp k.1 = 0 at hk
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k] at hk
    · simpa [f, hk_ne] using hk
    · intro j _ hjk
      have hne : j.1 ≠ k.1 := fun h ↦ hjk (Subtype.ext h)
      simp [f, hne.symm, hk_ne]
    · intro hk'; exact absurd (Finset.mem_univ k) hk'
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe]

private lemma single_combo_apply {N : ℕ} (S : Finset (Fin N)) (j₀ : Fin N) (hj₀ : j₀ ∉ S)
    (v : EuclideanSpace ℝ (Fin N)) (c : ℝ) (i : Fin N) :
    (∑ j ∈ S, v j • (EuclideanSpace.single j (1 : ℝ) +
        c • EuclideanSpace.single j₀ (1 : ℝ))) i =
      if i = j₀ then c * ∑ j ∈ S, v j else if i ∈ S then v i else 0 := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  split_ifs with hij₀ hiS
  · subst hij₀; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjne : j ≠ i := fun h ↦ hj₀ (h ▸ hj)
    simp [hjne]; ring
  · rw [Finset.sum_eq_single i]
    · simp [hij₀]
    · intro j _ hji; simp [hji.symm, hij₀]
    · intro h; exact absurd hiS h
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hji : j ≠ i := fun h ↦ hiS (h ▸ hj)
    simp [hji.symm, hij₀]

private lemma mem_span_sub_single_of_sum_eq_zero {N : ℕ} (S : Finset (Fin N)) (j₀ : Fin N)
    (hj₀ : j₀ ∉ S) (v : EuclideanSpace ℝ (Fin N))
    (hout : ∀ i : Fin N, i ∉ S → i ≠ j₀ → v i = 0) (hsum : v j₀ + ∑ j ∈ S, v j = 0) :
    v ∈ Submodule.span ℝ {w : EuclideanSpace ℝ (Fin N) |
      ∃ j ∈ S, w = EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single j₀ (1 : ℝ)} := by
  have hrep : v = ∑ j ∈ S,
      v j • (EuclideanSpace.single j (1 : ℝ) + (-1 : ℝ) • EuclideanSpace.single j₀ (1 : ℝ)) := by
    ext i; rw [single_combo_apply S j₀ hj₀ v (-1) i]
    split_ifs with hij₀ hiS
    · subst hij₀; linarith
    · rfl
    · exact hout i hiS hij₀
  rw [hrep]
  refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, ?_⟩)
  rw [neg_one_smul, sub_eq_add_neg]

private lemma sum_sub_single_on_filter {N : ℕ} (j j₀ : Fin N) (P : Fin N → Prop)
    [DecidablePred P] (hj : P j) (hj₀ : P j₀) :
    ∑ k ∈ Finset.univ.filter P,
      (EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single j₀ (1 : ℝ)) k = 0 := by
  have hj_in : j ∈ Finset.univ.filter P := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
  have hj0_in : j₀ ∈ Finset.univ.filter P := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩
  simp [PiLp.sub_apply, Finset.sum_sub_distrib, hj_in, hj0_in]

private lemma sum_sub_single_off_filter {N : ℕ} (j j₀ : Fin N) (P : Fin N → Prop)
    [DecidablePred P] (hj : ¬P j) (hj₀ : ¬P j₀) :
    ∑ k ∈ Finset.univ.filter P,
      (EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single j₀ (1 : ℝ)) k = 0 :=
  Finset.sum_eq_zero fun k hk ↦ by
    have hP := (Finset.mem_filter.mp hk).2
    have hkj : k ≠ j := fun h ↦ hj (h ▸ hP)
    have hkj₀ : k ≠ j₀ := fun h ↦ hj₀ (h ▸ hP)
    simp [PiLp.sub_apply, hkj, hkj₀]

private lemma kuramotoJacobianCLM_partiallyCoherent_apply (K : ℝ) {N J : ℕ} (hJN : J ≤ N) (q : ℝ)
    (v : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    kuramotoJacobianCLM K N (partiallyCoherentEquilibrium N J q) v i =
      (K / N) * ((if (i : ℕ) < J then (1 : ℝ) else -1) *
          ((∑ j ∈ Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < J, v j) -
            ∑ j ∈ Finset.univ.filter fun j : Fin N ↦ ¬(j : ℕ) < J, v j) +
          (if (i : ℕ) < J then (N : ℝ) - 2 * J else 2 * J - (N : ℝ)) * v i) := by
  rw [kuramotoJacobianCLM_apply, kuramotoJacobian_partiallyCoherentEquilibrium K hJN q,
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  congr 1; simp only [Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  have hdiag : (∑ j : Fin N, (if i = j then
        (if (i : ℕ) < J then (N : ℝ) - 2 * J else 2 * J - (N : ℝ)) else 0) * v j) =
      (if (i : ℕ) < J then (N : ℝ) - 2 * J else 2 * J - (N : ℝ)) * v i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hdiag]; congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin N)))
    (p := fun j : Fin N ↦ (j : ℕ) < J)]
  by_cases hi : (i : ℕ) < J
  · simp only [hi, true_iff, ↓reduceIte, one_mul]
    have h1 : (∑ x ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < J),
        (if (x : ℕ) < J then (1 : ℝ) else -1) * v x) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < J), v j :=
      Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
    have h2 : (∑ x ∈ Finset.univ.filter (fun j : Fin N ↦ ¬(j : ℕ) < J),
        (if (x : ℕ) < J then (1 : ℝ) else -1) * v x) =
        -(∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬(j : ℕ) < J), v j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
    rw [h1, h2, sub_eq_add_neg]
  · simp only [hi, false_iff, ↓reduceIte, neg_one_mul]
    have h1 : (∑ x ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < J),
        (if ¬(x : ℕ) < J then (1 : ℝ) else -1) * v x) =
        -(∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < J), v j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
    have h2 : (∑ x ∈ Finset.univ.filter (fun j : Fin N ↦ ¬(j : ℕ) < J),
        (if ¬(x : ℕ) < J then (1 : ℝ) else -1) * v x) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬(j : ℕ) < J), v j :=
      Finset.sum_congr rfl fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
    rw [h1, h2]; ring

private lemma mem_eigenspace_partiallyCoherent_iff {K : ℝ} (hK : K ≠ 0) {N J : ℕ}
    (hJN : J ≤ N) (hN : 0 < N) (q μ : ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    v ∈ Module.End.eigenspace
        (kuramotoJacobianCLM K N (partiallyCoherentEquilibrium N J q)).toLinearMap μ ↔
      let D := (∑ j ∈ Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < J, v j) -
        ∑ j ∈ Finset.univ.filter fun j : Fin N ↦ ¬(j : ℕ) < J, v j
      let ν := (N : ℝ) * μ / K
      let c := (N : ℝ) - 2 * (J : ℝ)
      ∀ i : Fin N,
        ((i : ℕ) < J → (ν - c) * v i = D) ∧ (¬(i : ℕ) < J → (ν + c) * v i = -D) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hKN : K / (N : ℝ) ≠ 0 := div_ne_zero hK hN0
  rw [Module.End.mem_eigenspace_iff]
  simp only [ContinuousLinearMap.coe_coe, PiLp.ext_iff, PiLp.smul_apply, smul_eq_mul,
    kuramotoJacobianCLM_partiallyCoherent_apply K hJN q]
  refine forall_congr' fun i ↦ ?_
  have hμ : μ * v i = (K / N) * (((N : ℝ) * μ / K) * v i) := by field_simp [hK, hN0]
  set D := (∑ j ∈ Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < J, v j) -
    ∑ j ∈ Finset.univ.filter fun j : Fin N ↦ ¬(j : ℕ) < J, v j
  by_cases hi : (i : ℕ) < J
  · simp only [hi, ↓reduceIte, one_mul, true_implies, not_true_eq_false, false_implies, and_true]
    rw [hμ]
    constructor
    · intro h; have h' := mul_left_cancel₀ hKN h; linarith
    · intro h; congr 1; linarith
  · simp only [hi, ↓reduceIte, neg_one_mul, false_implies, not_false_eq_true, true_implies,
      true_and]
    rw [hμ]
    constructor
    · intro h; have h' := mul_left_cancel₀ hKN h; linarith
    · intro h; congr 1; linarith

end Helpers

/-! ### 3. Proposition 0.2 Part (i): Coherent Equilibrium -/

section CoherentSpectrum

private lemma kuramotoJacobianCLM_coherent_apply (K : ℝ) (N : ℕ) (q : ℝ)
    (v : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    kuramotoJacobianCLM K N (coherentEquilibrium N q) v i =
      (K / N) * ((∑ x : Fin N, v x) - (N : ℝ) * v i) := by
  rw [kuramotoJacobianCLM_apply, kuramotoJacobian_coherentEquilibrium, Matrix.mulVec, dotProduct]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
  have hterm : ∀ x : Fin N,
      (K / N) * (1 - (N : ℝ) * if i = x then 1 else 0) * v x =
      (K / N) * v x - (K / N) * ((N : ℝ) * if i = x then v x else 0) := fun x ↦ by
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_ite_eq Finset.univ i fun x ↦ v x]; simp; ring

/-- Prop. 0.2 (i), `λ₁ = 0`: the zero eigenspace of a coherent equilibrium is `span {onesVec N}`. -/
theorem eigenspace_zero_coherentEquilibrium {K : ℝ} (hK : K ≠ 0) {N : ℕ} (hN : 2 ≤ N) (q : ℝ) :
    Module.End.eigenspace (kuramotoJacobianCLM K N (coherentEquilibrium N q)).toLinearMap 0 =
      Submodule.span ℝ {onesVec N} := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hKN : K / (N : ℝ) ≠ 0 := div_ne_zero hK hN0
  ext v
  rw [Module.End.mem_eigenspace_iff, Submodule.mem_span_singleton]
  simp only [ContinuousLinearMap.coe_coe, zero_smul, PiLp.ext_iff, PiLp.zero_apply,
    PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one, kuramotoJacobianCLM_coherent_apply]
  constructor
  · intro hv
    refine ⟨(∑ j : Fin N, v j) / N, fun i ↦ ?_⟩
    have hsub := (mul_eq_zero.mp (hv i)).resolve_left hKN
    field_simp [hN0]; linarith
  · rintro ⟨c, hc⟩ i
    simp_rw [← hc]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

/-- Multiplicity `1` of `λ₁ = 0` at a coherent equilibrium (`Prop. 0.2 (i)`). -/
theorem finrank_eigenspace_zero_coherentEquilibrium {K : ℝ} (hK : K ≠ 0) {N : ℕ} (hN : 2 ≤ N)
    (q : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace
      (kuramotoJacobianCLM K N (coherentEquilibrium N q)).toLinearMap 0) = 1 := by
  rw [eigenspace_zero_coherentEquilibrium hK hN q]
  refine finrank_span_singleton fun h ↦ ?_
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x ⟨0, by omega⟩) h
  simp at h0

/-- Prop. 0.2 (i), `λ₂ = -K`: `-K`-eigenspace of a coherent equilibrium. -/
theorem eigenspace_neg_coherentEquilibrium {K : ℝ} (hK : K ≠ 0) {N : ℕ} (hN : 2 ≤ N) (q : ℝ) :
    Module.End.eigenspace (kuramotoJacobianCLM K N (coherentEquilibrium N q)).toLinearMap (-K) =
      Submodule.span ℝ {v : EuclideanSpace ℝ (Fin N) | ∃ j : Fin N, j.1 ≠ 0 ∧
        v = EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)} := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hKN : K / (N : ℝ) ≠ 0 := div_ne_zero hK hN0
  let j₀ : Fin N := ⟨0, by omega⟩
  let S : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ j.1 ≠ 0
  have hset : {v : EuclideanSpace ℝ (Fin N) | ∃ j : Fin N, j.1 ≠ 0 ∧
        v = EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single j₀ (1 : ℝ)} =
      {v : EuclideanSpace ℝ (Fin N) | ∃ j ∈ S,
        v = EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single j₀ (1 : ℝ)} := by
    ext v; simp [S]
  rw [hset]
  apply le_antisymm
  · intro v hv; rw [Module.End.mem_eigenspace_iff] at hv
    have hv0 := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x j₀) hv
    simp only [ContinuousLinearMap.coe_coe, PiLp.smul_apply, smul_eq_mul,
      kuramotoJacobianCLM_coherent_apply] at hv0
    have hsum0 : ∑ j : Fin N, v j = 0 := by
      have hKN_N : (K / N) * ((N : ℝ) * v j₀) = K * v j₀ := by field_simp [hN0]
      exact (mul_eq_zero.mp (by linarith : (K / N) * (∑ j : Fin N, v j) = 0)).resolve_left hKN
    have hS : v j₀ + ∑ j ∈ S, v j = 0 := by
      have hsplit := (Finset.add_sum_erase Finset.univ (fun j ↦ v j) (Finset.mem_univ j₀)).symm
      have hSe : S = Finset.univ.erase j₀ := by ext j; simp [S, j₀, Fin.ext_iff]
      rw [← hSe] at hsplit; linarith
    exact mem_span_sub_single_of_sum_eq_zero S j₀ (by simp [S, j₀]) v
      (fun i hiS hij₀ ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun h ↦
        hij₀ (Fin.ext h)⟩) hiS) hS
  · rw [Submodule.span_le]; rintro _ ⟨j, hjS, rfl⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]; ext i
    simp only [ContinuousLinearMap.coe_coe, PiLp.smul_apply, smul_eq_mul,
      kuramotoJacobianCLM_coherent_apply]
    have hsum : ∑ k : Fin N,
        (EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single j₀ (1 : ℝ)) k = 0 := by
      simp [PiLp.sub_apply, Finset.sum_sub_distrib]
    rw [hsum, zero_sub]; field_simp [hN0]

/-- Multiplicity `N - 1` of `λ₂ = -K` at a coherent equilibrium (`Prop. 0.2 (i)`). -/
theorem finrank_eigenspace_neg_coherentEquilibrium {K : ℝ} (hK : K ≠ 0) {N : ℕ} (hN : 2 ≤ N)
    (q : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace
      (kuramotoJacobianCLM K N (coherentEquilibrium N q)).toLinearMap (-K)) = N - 1 := by
  rw [eigenspace_neg_coherentEquilibrium hK hN q]
  let j₀ : Fin N := ⟨0, by omega⟩
  let S : Finset (Fin N) := Finset.univ.erase j₀
  have hset : {v : EuclideanSpace ℝ (Fin N) | ∃ j : Fin N, j.1 ≠ 0 ∧
        v = EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single j₀ (1 : ℝ)} =
      {v : EuclideanSpace ℝ (Fin N) | ∃ j ∈ S, v = EuclideanSpace.single j (1 : ℝ) +
        (-1 : ℝ) • EuclideanSpace.single j₀ (1 : ℝ)} := by
    ext v; simp [S, j₀, Fin.ext_iff, sub_eq_add_neg]
  rw [hset, finrank_span_single_add_ref S j₀ (Finset.notMem_erase j₀ _) (fun _ ↦ -1)]
  simp [S]

/-- Complete spectrum characterization for a coherent equilibrium (`Prop. 0.2 (i)`):
`μ` is an eigenvalue iff `μ = 0 ∨ μ = -K`. -/
theorem hasEigenvalue_coherentEquilibrium_iff {K : ℝ} (hK : K ≠ 0) {N : ℕ} (hN : 2 ≤ N)
    (q μ : ℝ) :
    Module.End.HasEigenvalue (kuramotoJacobianCLM K N (coherentEquilibrium N q)).toLinearMap μ ↔
      μ = 0 ∨ μ = -K := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · intro hμ; by_contra hne; push Not at hne; obtain ⟨hμ0, hμK⟩ := hne
    rw [Module.End.hasEigenvalue_iff] at hμ; apply hμ; rw [Submodule.eq_bot_iff]
    intro v hv; rw [Module.End.mem_eigenspace_iff] at hv
    have hcoord : ∀ i : Fin N, (K / N) * (∑ j : Fin N, v j) = (μ + K) * v i := fun i ↦ by
      have hi := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x i) hv
      simp only [ContinuousLinearMap.coe_coe, PiLp.smul_apply, smul_eq_mul,
        kuramotoJacobianCLM_coherent_apply] at hi
      have hKN_N : K / (N : ℝ) * ((N : ℝ) * v i) = K * v i := by field_simp [hN0]
      linarith
    have hsum : (K : ℝ) * (∑ j : Fin N, v j) = (μ + K) * (∑ j : Fin N, v j) := by
      have h1 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hcoord i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        at h1
      have : (N : ℝ) * (K / (N : ℝ) * ∑ j : Fin N, v j) = K * ∑ j : Fin N, v j := by
        field_simp [hN0]
      linarith
    have hS0 : ∑ j : Fin N, v j = 0 :=
      (mul_eq_zero.mp (by linarith : μ * (∑ j : Fin N, v j) = 0)).resolve_left hμ0
    ext i
    have hi := hcoord i; rw [hS0, mul_zero] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left (fun h ↦ hμK (by linarith))
  · rintro (rfl | rfl)
    · exact hasEigenvalue_of_finrank_pos _ 0
        (by rw [finrank_eigenspace_zero_coherentEquilibrium hK hN q]; omega)
    · exact hasEigenvalue_of_finrank_pos _ (-K)
        (by rw [finrank_eigenspace_neg_coherentEquilibrium hK hN q]; omega)

end CoherentSpectrum

/-! ### 4. Proposition 0.2 Parts (ii)–(iii): `J`-Partially Coherent Equilibria (`2J < N`) -/

section PartiallyCoherentSpectrum

/-- Shared `λ₁ = 0` eigenspace for `1 ≤ J` and `2 * J < N` (`Prop. 0.2 (ii) & (iii)`). -/
theorem eigenspace_zero_partiallyCoherent {K : ℝ} (hK : K ≠ 0) {N J : ℕ}
    (hJ : 1 ≤ J) (hJN : 2 * J < N) (q : ℝ) :
    Module.End.eigenspace
        (kuramotoJacobianCLM K N (partiallyCoherentEquilibrium N J q)).toLinearMap 0 =
      Submodule.span ℝ {onesVec N} := by
  have hJNle : J ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hc : (N : ℝ) - 2 * (J : ℝ) ≠ 0 := by
    have : (2 * J : ℝ) < (N : ℝ) := by exact_mod_cast hJN
    linarith
  ext v
  rw [mem_eigenspace_partiallyCoherent_iff hK hJNle hNpos q 0 v, Submodule.mem_span_singleton]
  simp only [mul_zero, zero_div, zero_sub, zero_add]
  constructor
  · intro hv
    let D := (∑ j ∈ Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < J, v j) -
      ∑ j ∈ Finset.univ.filter fun j : Fin N ↦ ¬(j : ℕ) < J, v j
    refine ⟨-D / ((N : ℝ) - 2 * J), ?_⟩
    ext i; simp only [PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one]
    by_cases hi : (i : ℕ) < J
    · have h1 := (hv i).1 hi; field_simp [hc]; linarith
    · have h2 := (hv i).2 hi; field_simp [hc]; linarith
  · rintro ⟨a, rfl⟩ i
    have hD : (∑ j ∈ Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < J, (a • onesVec N) j) -
        (∑ j ∈ Finset.univ.filter fun j : Fin N ↦ ¬(j : ℕ) < J, (a • onesVec N) j) =
        -((N : ℝ) - 2 * J) * a := by
      simp only [PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one, Finset.sum_const,
        card_filter_lt hJNle, card_filter_not_lt hJNle, nsmul_eq_mul, Nat.cast_sub hJNle]; ring
    have hcoord : (a • onesVec N) i = a := by simp [PiLp.smul_apply]
    rw [hD, hcoord]
    exact ⟨fun _ ↦ by ring, fun _ ↦ by ring⟩

/-- Multiplicity `1` of `λ₁ = 0` for `1 ≤ J` and `2 * J < N`. -/
theorem finrank_eigenspace_zero_partiallyCoherent {K : ℝ} (hK : K ≠ 0) {N J : ℕ}
    (hJ : 1 ≤ J) (hJN : 2 * J < N) (q : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace
      (kuramotoJacobianCLM K N (partiallyCoherentEquilibrium N J q)).toLinearMap 0) = 1 := by
  rw [eigenspace_zero_partiallyCoherent hK hJ hJN q]
  refine finrank_span_singleton fun h ↦ ?_
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x ⟨0, by omega⟩) h
  simp at h0

/-- Shared `λ₂ = K` eigenspace for `1 ≤ J` and `2 * J < N` (`Prop. 0.2 (ii) & (iii)`). -/
theorem eigenspace_K_partiallyCoherent {K : ℝ} (hK : K ≠ 0) {N J : ℕ}
    (hJ : 1 ≤ J) (hJN : 2 * J < N) (q : ℝ) :
    Module.End.eigenspace
        (kuramotoJacobianCLM K N (partiallyCoherentEquilibrium N J q)).toLinearMap K =
      Submodule.span ℝ {onesVec N - ((N : ℝ) / J) •
        ∑ i ∈ Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < J, EuclideanSpace.single i (1 : ℝ)} :=
  by
  have hJNle : J ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hJ0 : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNJ0 : (N : ℝ) - (J : ℝ) ≠ 0 := by
    have : (J : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : J < N)
    linarith
  set w : EuclideanSpace ℝ (Fin N) := onesVec N - ((N : ℝ) / J) •
    ∑ i ∈ Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < J, EuclideanSpace.single i (1 : ℝ)
  have hw_apply : ∀ i : Fin N, w i = if (i : ℕ) < J then 1 - (N : ℝ) / J else 1 := fun i ↦ by
    have hsum_apply : (∑ j ∈ Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < J,
        EuclideanSpace.single j (1 : ℝ)) i = if (i : ℕ) < J then 1 else 0 := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      by_cases hi : (i : ℕ) < J
      · simp only [hi, ↓reduceIte]; rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji.symm]
        · intro hi'; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) hi'
      · simp only [hi, ↓reduceIte]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hji : j ≠ i := fun h ↦ hi (h ▸ (Finset.mem_filter.mp hj).2)
        simp [hji.symm]
    simp only [w, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply, hsum_apply]
    split_ifs <;> ring
  ext v
  rw [mem_eigenspace_partiallyCoherent_iff hK hJNle hNpos q K v, Submodule.mem_span_singleton]
  have hν : (N : ℝ) * K / K = (N : ℝ) := by field_simp [hK]
  simp only [hν]
  constructor
  · intro hv
    let D := (∑ j ∈ Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < J, v j) -
      ∑ j ∈ Finset.univ.filter fun j : Fin N ↦ ¬(j : ℕ) < J, v j
    refine ⟨-D / (2 * ((N : ℝ) - J)), ?_⟩
    ext i; simp only [PiLp.smul_apply, smul_eq_mul]; rw [hw_apply i]
    by_cases hi : (i : ℕ) < J
    · have h1 := (hv i).1 hi; simp only [hi, ↓reduceIte]
      have h2J : 2 * (J : ℝ) * v i = D := by linarith
      field_simp [hJ0, hNJ0]; nlinarith
    · have h2 := (hv i).2 hi; simp only [hi, ↓reduceIte]
      have h2NJ : 2 * ((N : ℝ) - J) * v i = -D := by linarith
      field_simp [hNJ0]; linarith
  · rintro ⟨a, rfl⟩ i
    have hD : (∑ j ∈ Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < J, (a • w) j) -
        (∑ j ∈ Finset.univ.filter fun j : Fin N ↦ ¬(j : ℕ) < J, (a • w) j) =
        -2 * ((N : ℝ) - J) * a := by
      have h1 : (∑ j ∈ Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < J, (a • w) j) =
          (J : ℝ) * (a * (1 - (N : ℝ) / J)) := by
        have hc1 : ∀ j ∈ Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < J,
            (a • w) j = a * (1 - (N : ℝ) / J) := fun j hj ↦ by
          simp [PiLp.smul_apply, hw_apply, (Finset.mem_filter.mp hj).2]
        rw [Finset.sum_congr rfl hc1, Finset.sum_const, card_filter_lt hJNle, nsmul_eq_mul]
      have h2 : (∑ j ∈ Finset.univ.filter fun j : Fin N ↦ ¬(j : ℕ) < J, (a • w) j) =
          ((N : ℝ) - J) * a := by
        have hc2 : ∀ j ∈ Finset.univ.filter fun j : Fin N ↦ ¬(j : ℕ) < J, (a • w) j = a :=
          fun j hj ↦ by simp [PiLp.smul_apply, hw_apply, (Finset.mem_filter.mp hj).2]
        rw [Finset.sum_congr rfl hc2, Finset.sum_const, card_filter_not_lt hJNle, nsmul_eq_mul,
          Nat.cast_sub hJNle]
      rw [h1, h2]; field_simp [hJ0]; ring
    rw [hD]
    refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
    · rw [PiLp.smul_apply, smul_eq_mul, hw_apply i]; simp only [hi, ↓reduceIte]
      field_simp [hJ0]; ring
    · rw [PiLp.smul_apply, smul_eq_mul, hw_apply i]; simp only [hi, ↓reduceIte]; ring

/-- Multiplicity `1` of `λ₂ = K` for `1 ≤ J` and `2 * J < N`. -/
theorem finrank_eigenspace_K_partiallyCoherent {K : ℝ} (hK : K ≠ 0) {N J : ℕ}
    (hJ : 1 ≤ J) (hJN : 2 * J < N) (q : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace
      (kuramotoJacobianCLM K N (partiallyCoherentEquilibrium N J q)).toLinearMap K) = 1 := by
  rw [eigenspace_K_partiallyCoherent hK hJ hJN q]
  refine finrank_span_singleton fun h ↦ ?_
  have hJlt : J < N := by omega
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x ⟨J, hJlt⟩) h
  have hsum0 : (∑ i ∈ Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < J,
      EuclideanSpace.single i (1 : ℝ)) ⟨J, hJlt⟩ = 0 := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hne : i ≠ ⟨J, hJlt⟩ := fun heq ↦ by
      have := (Finset.mem_filter.mp hi).2; rw [heq] at this; exact lt_irrefl J this
    simp [hne.symm]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply, PiLp.zero_apply] at h0
  rw [hsum0, mul_zero, sub_zero] at h0; exact one_ne_zero h0

/-- Prop. 0.2 (iii), `λ₃ = K (N - 2J) / N`: eigenspace `span {e_j - e_0 | 0 < j < J}`. -/
theorem eigenspace_pos_partiallyCoherent {K : ℝ} (hK : K ≠ 0) {N J : ℕ}
    (hJ : 2 ≤ J) (hJN : 2 * J < N) (q : ℝ) :
    Module.End.eigenspace
        (kuramotoJacobianCLM K N (partiallyCoherentEquilibrium N J q)).toLinearMap
        (K * (((N : ℝ) - 2 * J) / N)) =
      Submodule.span ℝ {v : EuclideanSpace ℝ (Fin N) | ∃ j : Fin N, 0 < j.1 ∧ j.1 < J ∧
        v = EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)} := by
  have hJNle : J ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hc : (N : ℝ) - 2 * (J : ℝ) ≠ 0 := by
    have : (2 * J : ℝ) < (N : ℝ) := by exact_mod_cast hJN
    linarith
  let j₀ : Fin N := ⟨0, by omega⟩
  let S : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ 0 < j.1 ∧ j.1 < J
  have hset : {v : EuclideanSpace ℝ (Fin N) | ∃ j : Fin N, 0 < j.1 ∧ j.1 < J ∧
        v = EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single j₀ (1 : ℝ)} =
      {v : EuclideanSpace ℝ (Fin N) | ∃ j ∈ S,
        v = EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single j₀ (1 : ℝ)} := by
    ext v; simp only [Set.mem_ofPred_eq, S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, h1, h2, hv⟩ ↦ ⟨j, ⟨h1, h2⟩, hv⟩, fun ⟨j, ⟨h1, h2⟩, hv⟩ ↦ ⟨j, h1, h2, hv⟩⟩
  rw [hset]
  have hν : (N : ℝ) * (K * (((N : ℝ) - 2 * J) / N)) / K = (N : ℝ) - 2 * J := by
    field_simp [hK, hN0]
  apply le_antisymm
  · intro v hv
    rw [mem_eigenspace_partiallyCoherent_iff hK hJNle hNpos q _ v] at hv
    simp only [hν, sub_self, zero_mul] at hv
    have hD0 : (∑ j ∈ Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < J, v j) -
        (∑ j ∈ Finset.univ.filter fun j : Fin N ↦ ¬(j : ℕ) < J, v j) = 0 := by
      have h0 := (hv j₀).1 (by simp [j₀]; omega); linarith
    have hge0 : ∀ i : Fin N, ¬(i : ℕ) < J → v i = 0 := fun i hi ↦ by
      have h2 := (hv i).2 hi; rw [hD0, neg_zero] at h2
      have : 2 * ((N : ℝ) - 2 * J) * v i = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hc)
    have hS2 : ∑ j ∈ Finset.univ.filter fun j : Fin N ↦ ¬(j : ℕ) < J, v j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hge0 j (Finset.mem_filter.mp hj).2
    have hS1 : ∑ j ∈ Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < J, v j = 0 := by linarith
    have hsum : v j₀ + ∑ j ∈ S, v j = 0 := by
      have hmem : j₀ ∈ Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < J := by simp [j₀]; omega
      have herase : (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < J).erase j₀ = S := by
        ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, S, j₀]
        exact ⟨fun ⟨hne, hlt⟩ ↦ ⟨Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0), hlt⟩,
          fun ⟨h0, hlt⟩ ↦ ⟨fun h ↦ by subst h; simp at h0, hlt⟩⟩
      rw [← Finset.add_sum_erase _ _ hmem, herase] at hS1; exact hS1
    exact mem_span_sub_single_of_sum_eq_zero S j₀ (by simp [S, j₀]) v
      (fun i hiS hij₀ ↦ hge0 i fun hilt ↦ hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        Nat.pos_of_ne_zero fun h ↦ hij₀ (Fin.ext h), hilt⟩)) hsum
  · rw [Submodule.span_le]; rintro _ ⟨j, hjS, rfl⟩
    rw [SetLike.mem_coe, mem_eigenspace_partiallyCoherent_iff hK hJNle hNpos q]
    simp only [hν, sub_self, zero_mul]
    have hj_lt : (j : ℕ) < J := (Finset.mem_filter.mp hjS).2.2
    have hj0_lt : (j₀ : ℕ) < J := by simp [j₀]; omega
    have hS1 := sum_sub_single_on_filter j j₀ (fun k : Fin N ↦ (k : ℕ) < J) hj_lt hj0_lt
    have hS2 := sum_sub_single_off_filter j j₀ (fun k : Fin N ↦ ¬(k : ℕ) < J)
      (not_not.mpr hj_lt) (not_not.mpr hj0_lt)
    intro i; rw [hS1, hS2, sub_self, neg_zero]
    refine ⟨fun _ ↦ rfl, fun hi ↦ ?_⟩
    have hij : i ≠ j := fun h ↦ hi (h ▸ hj_lt)
    have hij₀ : i ≠ j₀ := fun h ↦ hi (h ▸ hj0_lt)
    simp [PiLp.sub_apply, hij, hij₀]

/-- Multiplicity `J - 1` of `λ₃ = K (N - 2J) / N` (`Prop. 0.2 (iii)`). -/
theorem finrank_eigenspace_pos_partiallyCoherent {K : ℝ} (hK : K ≠ 0) {N J : ℕ}
    (hJ : 2 ≤ J) (hJN : 2 * J < N) (q : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace
      (kuramotoJacobianCLM K N (partiallyCoherentEquilibrium N J q)).toLinearMap
      (K * (((N : ℝ) - 2 * J) / N))) = J - 1 := by
  rw [eigenspace_pos_partiallyCoherent hK hJ hJN q]
  let j₀ : Fin N := ⟨0, by omega⟩
  let S : Finset (Fin N) := (Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < J).erase j₀
  have hset : {v : EuclideanSpace ℝ (Fin N) | ∃ j : Fin N, 0 < j.1 ∧ j.1 < J ∧
        v = EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single j₀ (1 : ℝ)} =
      {v : EuclideanSpace ℝ (Fin N) | ∃ j ∈ S, v = EuclideanSpace.single j (1 : ℝ) +
        (-1 : ℝ) • EuclideanSpace.single j₀ (1 : ℝ)} := by
    ext v
    simp only [Set.mem_ofPred_eq, S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
      true_and, neg_one_smul, sub_eq_add_neg]
    exact ⟨fun ⟨j, h1, h2, hv⟩ ↦ ⟨j, ⟨fun h ↦ by subst h; simp [j₀] at h1, h2⟩, hv⟩,
      fun ⟨j, ⟨h1, h2⟩, hv⟩ ↦ ⟨j, Nat.pos_of_ne_zero fun h ↦ h1 (Fin.ext (by simp [j₀, h])), h2,
        hv⟩⟩
  rw [hset, finrank_span_single_add_ref S j₀ (Finset.notMem_erase j₀ _) (fun _ ↦ -1)]
  have hmem : j₀ ∈ Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < J := by simp [j₀]; omega
  rw [Finset.card_erase_of_mem hmem, card_filter_lt (by omega)]

/-- Shared `λ₄ = K (2J - N) / N` eigenspace (`Prop. 0.2 (ii) & (iii)`). -/
theorem eigenspace_neg_partiallyCoherent {K : ℝ} (hK : K ≠ 0) {N J : ℕ}
    (hJ : 1 ≤ J) (hJN : 2 * J < N) (q : ℝ) :
    Module.End.eigenspace
        (kuramotoJacobianCLM K N (partiallyCoherentEquilibrium N J q)).toLinearMap
        (K * ((2 * (J : ℝ) - N) / N)) =
      Submodule.span ℝ {v : EuclideanSpace ℝ (Fin N) | ∃ j : Fin N, J < j.1 ∧
        v = EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single ⟨J, by omega⟩ (1 : ℝ)} := by
  have hJNle : J ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  have hc : (N : ℝ) - 2 * (J : ℝ) ≠ 0 := by
    have : (2 * J : ℝ) < (N : ℝ) := by exact_mod_cast hJN
    linarith
  let j₀ : Fin N := ⟨J, by omega⟩
  let S : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ J < j.1
  have hset : {v : EuclideanSpace ℝ (Fin N) | ∃ j : Fin N, J < j.1 ∧
        v = EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single j₀ (1 : ℝ)} =
      {v : EuclideanSpace ℝ (Fin N) | ∃ j ∈ S,
        v = EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single j₀ (1 : ℝ)} := by
    ext v; simp [S]
  rw [hset]
  have hν : (N : ℝ) * (K * ((2 * (J : ℝ) - N) / N)) / K = 2 * (J : ℝ) - N := by
    field_simp [hK, hN0]
  apply le_antisymm
  · intro v hv
    rw [mem_eigenspace_partiallyCoherent_iff hK hJNle hNpos q _ v] at hv; simp only [hν] at hv
    have hD0 : (∑ j ∈ Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < J, v j) -
        (∑ j ∈ Finset.univ.filter fun j : Fin N ↦ ¬(j : ℕ) < J, v j) = 0 := by
      have h0 := (hv j₀).2 (by simp [j₀]); linarith
    have hlt0 : ∀ i : Fin N, (i : ℕ) < J → v i = 0 := fun i hi ↦ by
      have h1 := (hv i).1 hi; rw [hD0] at h1
      have : -2 * ((N : ℝ) - 2 * J) * v i = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hc)
    have hS1 : ∑ j ∈ Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < J, v j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hlt0 j (Finset.mem_filter.mp hj).2
    have hS2 : ∑ j ∈ Finset.univ.filter fun j : Fin N ↦ ¬(j : ℕ) < J, v j = 0 := by linarith
    have hsum : v j₀ + ∑ j ∈ S, v j = 0 := by
      have hmem : j₀ ∈ Finset.univ.filter fun j : Fin N ↦ ¬(j : ℕ) < J := by simp [j₀]
      have herase : (Finset.univ.filter fun j : Fin N ↦ ¬(j : ℕ) < J).erase j₀ = S := by
        ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, S, j₀]
        exact ⟨fun ⟨hne, hge⟩ ↦ lt_of_le_of_ne (Nat.le_of_not_lt hge)
            (fun h ↦ hne (Fin.ext h.symm)),
          fun hgt ↦ ⟨fun h ↦ by subst h; simp at hgt, Nat.not_lt_of_gt hgt⟩⟩
      rw [← Finset.add_sum_erase _ _ hmem, herase] at hS2; exact hS2
    exact mem_span_sub_single_of_sum_eq_zero S j₀ (by simp [S, j₀]) v
      (fun i hiS hij₀ ↦ hlt0 i (by
        by_contra hge; apply hiS; refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
        have : i.1 ≠ J := fun h ↦ hij₀ (Fin.ext h)
        omega)) hsum
  · rw [Submodule.span_le]; rintro _ ⟨j, hjS, rfl⟩
    rw [SetLike.mem_coe, mem_eigenspace_partiallyCoherent_iff hK hJNle hNpos q]; simp only [hν]
    have hj_gt : J < (j : ℕ) := (Finset.mem_filter.mp hjS).2
    have hj0_ge : ¬(j₀ : ℕ) < J := by simp [j₀]
    have hS1 := sum_sub_single_off_filter j j₀ (fun k : Fin N ↦ (k : ℕ) < J)
      (Nat.not_lt_of_gt hj_gt) hj0_ge
    have hS2 := sum_sub_single_on_filter j j₀ (fun k : Fin N ↦ ¬(k : ℕ) < J)
      (Nat.not_lt_of_gt hj_gt) hj0_ge
    intro i; rw [hS1, hS2, sub_self, neg_zero]
    refine ⟨fun hi ↦ ?_, fun _ ↦ by ring⟩
    have hij : i ≠ j := fun h ↦ by rw [h] at hi; omega
    have hij₀ : i ≠ j₀ := fun h ↦ by rw [h] at hi; exact hj0_ge hi
    simp [PiLp.sub_apply, hij, hij₀]

/-- Multiplicity `N - J - 1` of `λ₄ = K (2J - N) / N` (`Prop. 0.2 (ii) & (iii)`). -/
theorem finrank_eigenspace_neg_partiallyCoherent {K : ℝ} (hK : K ≠ 0) {N J : ℕ}
    (hJ : 1 ≤ J) (hJN : 2 * J < N) (q : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace
      (kuramotoJacobianCLM K N (partiallyCoherentEquilibrium N J q)).toLinearMap
      (K * ((2 * (J : ℝ) - N) / N))) = N - J - 1 := by
  rw [eigenspace_neg_partiallyCoherent hK hJ hJN q]
  let j₀ : Fin N := ⟨J, by omega⟩
  let S : Finset (Fin N) := (Finset.univ.filter fun j : Fin N ↦ ¬(j : ℕ) < J).erase j₀
  have hset : {v : EuclideanSpace ℝ (Fin N) | ∃ j : Fin N, J < j.1 ∧
        v = EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single j₀ (1 : ℝ)} =
      {v : EuclideanSpace ℝ (Fin N) | ∃ j ∈ S, v = EuclideanSpace.single j (1 : ℝ) +
        (-1 : ℝ) • EuclideanSpace.single j₀ (1 : ℝ)} := by
    ext v
    simp only [Set.mem_ofPred_eq, S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
      true_and, neg_one_smul, sub_eq_add_neg]
    exact ⟨fun ⟨j, hgt, hv⟩ ↦ ⟨j, ⟨fun h ↦ by subst h; simp [j₀] at hgt, by omega⟩, hv⟩,
      fun ⟨j, ⟨hne, hge⟩, hv⟩ ↦ ⟨j, lt_of_le_of_ne (Nat.le_of_not_lt hge)
        (fun h ↦ hne (Fin.ext (by simp [j₀, h]))), hv⟩⟩
  rw [hset, finrank_span_single_add_ref S j₀ (Finset.notMem_erase j₀ _) (fun _ ↦ -1)]
  have hmem : j₀ ∈ Finset.univ.filter fun j : Fin N ↦ ¬(j : ℕ) < J := by simp [j₀]
  rw [Finset.card_erase_of_mem hmem, card_filter_not_lt (by omega)]

private lemma eq_eigenvalue_of_partiallyCoherent {K : ℝ} (hK : K ≠ 0) {N J : ℕ}
    (hJ : 1 ≤ J) (hJN : 2 * J < N) (q μ : ℝ)
    (hμ : Module.End.HasEigenvalue
      (kuramotoJacobianCLM K N (partiallyCoherentEquilibrium N J q)).toLinearMap μ) :
    μ = 0 ∨ μ = K ∨ (2 ≤ J ∧ μ = K * (((N : ℝ) - 2 * J) / N)) ∨
      μ = K * ((2 * (J : ℝ) - N) / N) := by
  have hJNle : J ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
  by_contra hnot; push Not at hnot; obtain ⟨hμ0, hμK, hμ3, hμ4⟩ := hnot
  rw [Module.End.hasEigenvalue_iff] at hμ; apply hμ; rw [Submodule.eq_bot_iff]
  intro v hv; rw [mem_eigenspace_partiallyCoherent_iff hK hJNle hNpos q μ v] at hv
  set D := (∑ j ∈ Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < J, v j) -
    ∑ j ∈ Finset.univ.filter fun j : Fin N ↦ ¬(j : ℕ) < J, v j
  set ν := (N : ℝ) * μ / K
  set c := (N : ℝ) - 2 * (J : ℝ)
  have hν0 : ν ≠ 0 := fun h ↦ hμ0 <| by
    have : (N : ℝ) * μ = 0 := by rwa [div_eq_zero_iff, or_iff_left hK] at h
    exact (mul_eq_zero.mp this).resolve_left hN0
  have hνN : ν ≠ (N : ℝ) := fun h ↦ hμK <| by
    have : (N : ℝ) * μ = (N : ℝ) * K := by have := (div_eq_iff hK).mp h; linarith
    exact mul_left_cancel₀ hN0 this
  have hν_neg_c : ν + c ≠ 0 := fun h ↦ hμ4 <| by
    have hνeq : ν = 2 * (J : ℝ) - N := by linarith
    have : (N : ℝ) * μ = K * (2 * (J : ℝ) - N) := by have := (div_eq_iff hK).mp hνeq; linarith
    field_simp [hN0]; linarith
  by_cases hνc : ν - c = 0
  · have hJ1 : J = 1 := by
      by_contra hne; apply hμ3 (by omega)
      have hνeq : ν = (N : ℝ) - 2 * J := by linarith
      have : (N : ℝ) * μ = K * ((N : ℝ) - 2 * J) := by have := (div_eq_iff hK).mp hνeq; linarith
      field_simp [hN0]; linarith
    have hD0 : D = 0 := by
      have h0 := (hv ⟨0, by omega⟩).1 (by simp; omega); rw [hνc, zero_mul] at h0; exact h0.symm
    have hge0 : ∀ i : Fin N, ¬(i : ℕ) < J → v i = 0 := fun i hi ↦ by
      have h2 := (hv i).2 hi; rw [hD0, neg_zero] at h2
      exact (mul_eq_zero.mp h2).resolve_left hν_neg_c
    have hS2 : ∑ j ∈ Finset.univ.filter fun j : Fin N ↦ ¬(j : ℕ) < J, v j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hge0 j (Finset.mem_filter.mp hj).2
    have hS1 : ∑ j ∈ Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < J, v j = 0 := by linarith
    have hlt_eq : Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < J) = {⟨0, by omega⟩} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff, hJ1]
      exact ⟨fun h ↦ Nat.lt_one_iff.mp h, fun h ↦ by omega⟩
    rw [hlt_eq, Finset.sum_singleton] at hS1
    ext i
    by_cases hi : (i : ℕ) < J
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi0, hS1]; rfl
    · rw [hge0 i hi]; rfl
  · have hS1 : (ν - c) * ∑ j ∈ Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < J, v j =
        (J : ℝ) * D := by
      rw [Finset.mul_sum]
      calc ∑ j ∈ Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < J, (ν - c) * v j
          = ∑ _j ∈ Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < J, D :=
              Finset.sum_congr rfl fun j hj ↦ (hv j).1 (Finset.mem_filter.mp hj).2
        _ = (J : ℝ) * D := by rw [Finset.sum_const, card_filter_lt hJNle, nsmul_eq_mul]
    have hS2 : (ν + c) * ∑ j ∈ Finset.univ.filter fun j : Fin N ↦ ¬(j : ℕ) < J, v j =
        -((N : ℝ) - J) * D := by
      rw [Finset.mul_sum]
      calc ∑ j ∈ Finset.univ.filter fun j : Fin N ↦ ¬(j : ℕ) < J, (ν + c) * v j
          = ∑ _j ∈ Finset.univ.filter fun j : Fin N ↦ ¬(j : ℕ) < J, (-D) :=
              Finset.sum_congr rfl fun j hj ↦ (hv j).2 (Finset.mem_filter.mp hj).2
        _ = -((N : ℝ) - J) * D := by
              rw [Finset.sum_const, card_filter_not_lt hJNle, nsmul_eq_mul, Nat.cast_sub hJNle]
              ring
    have hD0 : D = 0 := by
      have hpoly : ν * (ν - (N : ℝ)) * D = 0 := by
        have hcomb : (ν - c) * (ν + c) * D =
            (ν + c) * ((ν - c) * ∑ j ∈ Finset.univ.filter fun j : Fin N ↦ (j : ℕ) < J, v j) -
              (ν - c) * ((ν + c) * ∑ j ∈ Finset.univ.filter fun j : Fin N ↦ ¬(j : ℕ) < J, v j) :=
          by dsimp [D]; ring
        rw [hS1, hS2] at hcomb
        have hcdef : c = (N : ℝ) - 2 * J := rfl
        have hdiff : ((ν - c) * (ν + c) - ((ν + c) * J + (ν - c) * ((N : ℝ) - J))) * D = 0 := by
          linarith
        have hid : (ν - c) * (ν + c) - ((ν + c) * J + (ν - c) * ((N : ℝ) - J)) =
            ν * (ν - (N : ℝ)) := by rw [hcdef]; ring
        rwa [hid] at hdiff
      exact (mul_eq_zero.mp hpoly).resolve_left (mul_ne_zero hν0 (sub_ne_zero.mpr hνN))
    ext i
    by_cases hi : (i : ℕ) < J
    · have h1 := (hv i).1 hi; rw [hD0] at h1; exact (mul_eq_zero.mp h1).resolve_left hνc
    · have h2 := (hv i).2 hi; rw [hD0, neg_zero] at h2
      exact (mul_eq_zero.mp h2).resolve_left hν_neg_c

/-- Prop. 0.2 (ii), `λ₁ = 0` (`3 ≤ N`). -/
theorem eigenspace_zero_onePartiallyCoherent {K : ℝ} (hK : K ≠ 0) {N : ℕ} (hN : 3 ≤ N) (q : ℝ) :
    Module.End.eigenspace
        (kuramotoJacobianCLM K N (partiallyCoherentEquilibrium N 1 q)).toLinearMap 0 =
      Submodule.span ℝ {onesVec N} :=
  eigenspace_zero_partiallyCoherent hK le_rfl (by omega) q

/-- Prop. 0.2 (ii), `λ₂ = K` (`3 ≤ N`). -/
theorem eigenspace_K_onePartiallyCoherent {K : ℝ} (hK : K ≠ 0) {N : ℕ} (hN : 3 ≤ N) (q : ℝ) :
    Module.End.eigenspace
        (kuramotoJacobianCLM K N (partiallyCoherentEquilibrium N 1 q)).toLinearMap K =
      Submodule.span ℝ {onesVec N - (N : ℝ) • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)} := by
  have h := eigenspace_K_partiallyCoherent hK (N := N) (J := 1) le_rfl (by omega) q
  have hfilt : (Finset.univ.filter fun i : Fin N ↦ (i : ℕ) < 1) = {⟨0, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    exact ⟨fun h0 ↦ Nat.lt_one_iff.mp h0, fun h0 ↦ by omega⟩
  rw [hfilt, Finset.sum_singleton] at h; simpa using h

/-- Prop. 0.2 (ii), `λ₃ = K (2 - N) / N` (`3 ≤ N`). -/
theorem eigenspace_third_onePartiallyCoherent {K : ℝ} (hK : K ≠ 0) {N : ℕ} (hN : 3 ≤ N) (q : ℝ) :
    Module.End.eigenspace
        (kuramotoJacobianCLM K N (partiallyCoherentEquilibrium N 1 q)).toLinearMap
        (K * ((2 - (N : ℝ)) / N)) =
      Submodule.span ℝ {v : EuclideanSpace ℝ (Fin N) | ∃ j : Fin N, 2 ≤ j.1 ∧
        v = EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)} := by
  have h := eigenspace_neg_partiallyCoherent hK (N := N) (J := 1) le_rfl (by omega) q
  have hset : {v : EuclideanSpace ℝ (Fin N) | ∃ j : Fin N, 1 < j.1 ∧
        v = EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)} =
      {v : EuclideanSpace ℝ (Fin N) | ∃ j : Fin N, 2 ≤ j.1 ∧
        v = EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)} := by
    ext v; simp only [Set.mem_ofPred_eq]; exact exists_congr fun j ↦ and_congr_left' (by omega)
  have hlam : K * ((2 * ((1 : ℕ) : ℝ) - N) / N) = K * ((2 - (N : ℝ)) / N) := by norm_num
  rwa [hset, hlam] at h

/-- Multiplicity `N - 2` of `λ₃ = K (2 - N) / N` (`Prop. 0.2 (ii)`). -/
theorem finrank_eigenspace_third_onePartiallyCoherent {K : ℝ} (hK : K ≠ 0) {N : ℕ} (hN : 3 ≤ N)
    (q : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace
      (kuramotoJacobianCLM K N (partiallyCoherentEquilibrium N 1 q)).toLinearMap
      (K * ((2 - (N : ℝ)) / N))) = N - 2 := by
  have h := finrank_eigenspace_neg_partiallyCoherent hK (N := N) (J := 1) le_rfl (by omega) q
  have hlam : K * ((2 * ((1 : ℕ) : ℝ) - N) / N) = K * ((2 - (N : ℝ)) / N) := by norm_num
  rw [hlam] at h; exact h

/-- Complete spectrum characterization for a `1`-partially coherent equilibrium (`Prop. 0.2 (ii)`,
`3 ≤ N`). -/
theorem hasEigenvalue_onePartiallyCoherent_iff {K : ℝ} (hK : K ≠ 0) {N : ℕ} (hN : 3 ≤ N)
    (q μ : ℝ) :
    Module.End.HasEigenvalue
        (kuramotoJacobianCLM K N (partiallyCoherentEquilibrium N 1 q)).toLinearMap μ ↔
      μ = 0 ∨ μ = K ∨ μ = K * ((2 - (N : ℝ)) / N) := by
  constructor
  · intro hμ
    rcases eq_eigenvalue_of_partiallyCoherent hK le_rfl (by omega) q μ hμ with
      h0 | hKeq | ⟨h2, _⟩ | h4
    · exact Or.inl h0
    · exact Or.inr (Or.inl hKeq)
    · omega
    · right; right; rw [h4]; norm_num
  · rintro (h0 | hKeq | h3)
    · rw [h0]; exact hasEigenvalue_of_finrank_pos _ 0
        (by rw [finrank_eigenspace_zero_partiallyCoherent hK le_rfl (by omega) q]; omega)
    · rw [hKeq]; exact hasEigenvalue_of_finrank_pos _ K
        (by rw [finrank_eigenspace_K_partiallyCoherent hK le_rfl (by omega) q]; omega)
    · rw [h3]; exact hasEigenvalue_of_finrank_pos _ (K * ((2 - (N : ℝ)) / N))
        (by rw [finrank_eigenspace_third_onePartiallyCoherent hK hN q]; omega)

/-- Complete spectrum characterization for a `J`-partially coherent equilibrium (`2 ≤ J`,
`2 * J < N`, `Prop. 0.2 (iii)`). -/
theorem hasEigenvalue_partiallyCoherent_iff {K : ℝ} (hK : K ≠ 0) {N J : ℕ}
    (hJ : 2 ≤ J) (hJN : 2 * J < N) (q μ : ℝ) :
    Module.End.HasEigenvalue
        (kuramotoJacobianCLM K N (partiallyCoherentEquilibrium N J q)).toLinearMap μ ↔
      μ = 0 ∨ μ = K ∨ μ = K * (((N : ℝ) - 2 * J) / N) ∨
        μ = K * ((2 * (J : ℝ) - N) / N) := by
  constructor
  · intro hμ
    rcases eq_eigenvalue_of_partiallyCoherent hK (by omega) hJN q μ hμ with
      h0 | hKeq | ⟨_, h3⟩ | h4
    · exact Or.inl h0
    · exact Or.inr (Or.inl hKeq)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h4))
  · rintro (h0 | hKeq | h3 | h4)
    · rw [h0]; exact hasEigenvalue_of_finrank_pos _ 0
        (by rw [finrank_eigenspace_zero_partiallyCoherent hK (by omega) hJN q]; omega)
    · rw [hKeq]; exact hasEigenvalue_of_finrank_pos _ K
        (by rw [finrank_eigenspace_K_partiallyCoherent hK (by omega) hJN q]; omega)
    · rw [h3]; exact hasEigenvalue_of_finrank_pos _ (K * (((N : ℝ) - 2 * J) / N))
        (by rw [finrank_eigenspace_pos_partiallyCoherent hK hJ hJN q]; omega)
    · rw [h4]; exact hasEigenvalue_of_finrank_pos _ (K * ((2 * (J : ℝ) - N) / N))
        (by rw [finrank_eigenspace_neg_partiallyCoherent hK (by omega) hJN q]; omega)

end PartiallyCoherentSpectrum

/-! ### 5. Proposition 0.2 Part (iv): `⌊N/2⌋`-Partially Coherent Equilibrium (`N` even) -/

section HalfPartiallyCoherentSpectrum

/-- Prop. 0.2 (iv), `λ₁ = 0`: zero eigenspace for `N = 2 * m` (`1 ≤ m`). -/
theorem eigenspace_zero_halfPartiallyCoherent {K : ℝ} (hK : K ≠ 0) {m : ℕ} (hm : 1 ≤ m) (q : ℝ) :
    Module.End.eigenspace
        (kuramotoJacobianCLM K (2 * m) (partiallyCoherentEquilibrium (2 * m) m q)).toLinearMap 0 =
      Submodule.span ℝ
        ({v : EuclideanSpace ℝ (Fin (2 * m)) | ∃ j : Fin (2 * m), 0 < j.1 ∧ j.1 < m ∧
            v = EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)} ∪
          {v : EuclideanSpace ℝ (Fin (2 * m)) | ∃ j : Fin (2 * m), m ≤ j.1 ∧
            v = EuclideanSpace.single j (1 : ℝ) + EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)}) :=
  by
  let j₀ : Fin (2 * m) := ⟨0, by omega⟩
  have hmem0 : ∀ v : EuclideanSpace ℝ (Fin (2 * m)),
      v ∈ Module.End.eigenspace (kuramotoJacobianCLM K (2 * m)
          (partiallyCoherentEquilibrium (2 * m) m q)).toLinearMap 0 ↔
        (∑ j ∈ Finset.univ.filter fun j : Fin (2 * m) ↦ (j : ℕ) < m, v j) =
          ∑ j ∈ Finset.univ.filter fun j : Fin (2 * m) ↦ ¬(j : ℕ) < m, v j := fun v ↦ by
    rw [mem_eigenspace_partiallyCoherent_iff hK (by omega) (by omega) q 0 v]
    have hc0 : ((2 * m : ℕ) : ℝ) - 2 * (m : ℝ) = 0 := by push_cast; ring
    simp only [mul_zero, zero_div, hc0, sub_zero, add_zero, zero_mul]
    exact ⟨fun hv ↦ by have h0 := (hv j₀).1 (by simp [j₀]; omega); linarith,
      fun heq _ ↦ ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩⟩
  let S₁ : Finset (Fin (2 * m)) := Finset.univ.filter fun j : Fin (2 * m) ↦ 0 < j.1 ∧ j.1 < m
  let S₂ : Finset (Fin (2 * m)) := Finset.univ.filter fun j : Fin (2 * m) ↦ m ≤ j.1
  have hj₀1 : j₀ ∉ S₁ := by simp [S₁, j₀]
  have hj₀2 : j₀ ∉ S₂ := by simp [S₂, j₀]; omega
  apply le_antisymm
  · intro v hv; rw [hmem0] at hv
    have hrep : v =
        (∑ j ∈ S₁, v j • (EuclideanSpace.single j (1 : ℝ) +
          (-1 : ℝ) • EuclideanSpace.single j₀ (1 : ℝ))) +
        (∑ j ∈ S₂, v j • (EuclideanSpace.single j (1 : ℝ) +
          (1 : ℝ) • EuclideanSpace.single j₀ (1 : ℝ))) := by
      ext i
      change v i = (∑ j ∈ S₁, v j • (EuclideanSpace.single j (1 : ℝ) +
          (-1 : ℝ) • EuclideanSpace.single j₀ (1 : ℝ))) i +
        (∑ j ∈ S₂, v j • (EuclideanSpace.single j (1 : ℝ) +
          (1 : ℝ) • EuclideanSpace.single j₀ (1 : ℝ))) i
      rw [single_combo_apply S₁ j₀ hj₀1 v (-1) i, single_combo_apply S₂ j₀ hj₀2 v 1 i]
      by_cases hi0 : i = j₀
      · have hS1_eq : (∑ j ∈ Finset.univ.filter fun j : Fin (2 * m) ↦ (j : ℕ) < m, v j) =
            v j₀ + ∑ j ∈ S₁, v j := by
          have hmem : j₀ ∈ Finset.univ.filter fun j : Fin (2 * m) ↦ (j : ℕ) < m := by
            simp [j₀]; omega
          have he : (Finset.univ.filter fun j : Fin (2 * m) ↦ (j : ℕ) < m).erase j₀ = S₁ := by
            ext j
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, S₁, j₀]
            exact ⟨fun ⟨hne, hlt⟩ ↦ ⟨Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0), hlt⟩,
              fun ⟨h0, hlt⟩ ↦ ⟨fun h ↦ by subst h; simp at h0, hlt⟩⟩
          rw [← Finset.add_sum_erase _ _ hmem, he]
        have hS2_eq : (Finset.univ.filter fun j : Fin (2 * m) ↦ ¬(j : ℕ) < m) = S₂ := by
          ext j; simp [S₂]
        rw [hS1_eq, hS2_eq] at hv; simp only [hi0, ↓reduceIte]; linarith
      · have hi1_iff : i ∈ S₁ ↔ (i : ℕ) < m := by
          simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h ↦ h.2, fun hlt ↦ ⟨Nat.pos_of_ne_zero fun h0 ↦ hi0 (Fin.ext h0), hlt⟩⟩
        have hi2_iff : i ∈ S₂ ↔ ¬(i : ℕ) < m := by simp [S₂]
        simp only [hi0, ↓reduceIte, hi1_iff, hi2_iff]; split_ifs <;> ring
    rw [hrep]
    refine Submodule.add_mem _ ?_ ?_
    · refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (Submodule.subset_span
        (Or.inl ⟨j, (Finset.mem_filter.mp hj).2.1, (Finset.mem_filter.mp hj).2.2, ?_⟩))
      rw [neg_one_smul, sub_eq_add_neg]
    · refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (Submodule.subset_span
        (Or.inr ⟨j, (Finset.mem_filter.mp hj).2, ?_⟩))
      rw [one_smul]
  · rw [Submodule.span_le]; rintro _ (⟨j, hj0, hjm, rfl⟩ | ⟨j, hjm, rfl⟩)
    · rw [SetLike.mem_coe, hmem0]
      have hj0_lt : (j₀ : ℕ) < m := by simp [j₀]; omega
      rw [sum_sub_single_on_filter j j₀ (fun k : Fin (2 * m) ↦ (k : ℕ) < m) hjm hj0_lt,
        sum_sub_single_off_filter j j₀ (fun k : Fin (2 * m) ↦ ¬(k : ℕ) < m)
          (not_not.mpr hjm) (not_not.mpr hj0_lt)]
    · rw [SetLike.mem_coe, hmem0]
      have h1 : (∑ k ∈ Finset.univ.filter fun k : Fin (2 * m) ↦ (k : ℕ) < m,
          (EuclideanSpace.single j (1 : ℝ) + EuclideanSpace.single j₀ (1 : ℝ)) k) = 1 := by
        rw [Finset.sum_eq_single j₀]
        · have hj_ne : j₀ ≠ j := fun h ↦ by rw [← h] at hjm; simp [j₀] at hjm; omega
          simp [PiLp.add_apply, hj_ne]
        · intro k hk hkj0
          have hk_lt := (Finset.mem_filter.mp hk).2
          have hkj : k ≠ j := fun h ↦ by rw [h] at hk_lt; omega
          simp [PiLp.add_apply, hkj, hkj0]
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, by simp [j₀]; omega⟩) h
      have h2 : (∑ k ∈ Finset.univ.filter fun k : Fin (2 * m) ↦ ¬(k : ℕ) < m,
          (EuclideanSpace.single j (1 : ℝ) + EuclideanSpace.single j₀ (1 : ℝ)) k) = 1 := by
        rw [Finset.sum_eq_single j]
        · have hj_ne : j ≠ j₀ := fun h ↦ by rw [h] at hjm; simp [j₀] at hjm; omega
          simp [PiLp.add_apply, hj_ne]
        · intro k hk hkj
          have hk_ge := (Finset.mem_filter.mp hk).2
          have hkj₀ : k ≠ j₀ := fun h ↦ hk_ge (by rw [h]; simp [j₀]; omega)
          simp [PiLp.add_apply, hkj, hkj₀]
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by omega⟩) h
      rw [h1, h2]

/-- Multiplicity `2 * m - 1` of `λ₁ = 0` (`Prop. 0.2 (iv)`). -/
theorem finrank_eigenspace_zero_halfPartiallyCoherent {K : ℝ} (hK : K ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (q : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace (kuramotoJacobianCLM K (2 * m)
      (partiallyCoherentEquilibrium (2 * m) m q)).toLinearMap 0) = 2 * m - 1 := by
  rw [eigenspace_zero_halfPartiallyCoherent hK hm q]
  let j₀ : Fin (2 * m) := ⟨0, by omega⟩
  let S : Finset (Fin (2 * m)) := Finset.univ.erase j₀
  have hset :
      ({v : EuclideanSpace ℝ (Fin (2 * m)) | ∃ j : Fin (2 * m), 0 < j.1 ∧ j.1 < m ∧
          v = EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single j₀ (1 : ℝ)} ∪
        {v : EuclideanSpace ℝ (Fin (2 * m)) | ∃ j : Fin (2 * m), m ≤ j.1 ∧
          v = EuclideanSpace.single j (1 : ℝ) + EuclideanSpace.single j₀ (1 : ℝ)}) =
      {v : EuclideanSpace ℝ (Fin (2 * m)) | ∃ j ∈ S, v = EuclideanSpace.single j (1 : ℝ) +
        (if j.1 < m then (-1 : ℝ) else 1) • EuclideanSpace.single j₀ (1 : ℝ)} := by
    ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, S, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro (⟨j, h0, hlt, rfl⟩ | ⟨j, hge, rfl⟩)
      · exact ⟨j, fun h ↦ by subst h; simp [j₀] at h0, by simp [hlt, sub_eq_add_neg]⟩
      · exact ⟨j, fun h ↦ by subst h; simp [j₀] at hge; omega, by simp [show ¬j.1 < m by omega]⟩
    · rintro ⟨j, hne, rfl⟩
      by_cases hlt : j.1 < m
      · exact Or.inl ⟨j, Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext (by simp [j₀, h])), hlt,
          by simp [hlt, sub_eq_add_neg]⟩
      · exact Or.inr ⟨j, Nat.le_of_not_lt hlt, by simp [hlt]⟩
  rw [hset, finrank_span_single_add_ref S j₀ (Finset.notMem_erase j₀ _)
    (fun j ↦ if j.1 < m then -1 else 1)]
  simp [S]

/-- Prop. 0.2 (iv), `λ₂ = K`: `K`-eigenspace for `N = 2 * m` (`1 ≤ m`). -/
theorem eigenspace_K_halfPartiallyCoherent {K : ℝ} (hK : K ≠ 0) {m : ℕ} (hm : 1 ≤ m) (q : ℝ) :
    Module.End.eigenspace
        (kuramotoJacobianCLM K (2 * m) (partiallyCoherentEquilibrium (2 * m) m q)).toLinearMap K =
      Submodule.span ℝ {∑ j : Fin (2 * m),
        (if j.1 < m then (-1 : ℝ) else 1) • EuclideanSpace.single j (1 : ℝ)} := by
  set w : EuclideanSpace ℝ (Fin (2 * m)) :=
    ∑ j : Fin (2 * m), (if j.1 < m then (-1 : ℝ) else 1) • EuclideanSpace.single j (1 : ℝ)
  have hw_apply : ∀ i : Fin (2 * m), w i = if i.1 < m then -1 else 1 := fun i ↦ by
    dsimp only [w]
    rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · rw [PiLp.smul_apply]; simp
    · intro j _ hji; rw [PiLp.smul_apply]; simp [hji.symm]
    · intro h; exact absurd (Finset.mem_univ i) h
  have h2m0 : (2 * (m : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  ext v
  rw [mem_eigenspace_partiallyCoherent_iff hK (by omega) (by omega) q K v,
    Submodule.mem_span_singleton]
  have hc0 : ((2 * m : ℕ) : ℝ) - 2 * (m : ℝ) = 0 := by push_cast; ring
  have hν : ((2 * m : ℕ) : ℝ) * K / K = 2 * (m : ℝ) := by push_cast; field_simp [hK]
  simp only [hc0, hν, sub_zero, add_zero]
  constructor
  · intro hv
    let D := (∑ j ∈ Finset.univ.filter fun j : Fin (2 * m) ↦ (j : ℕ) < m, v j) -
      ∑ j ∈ Finset.univ.filter fun j : Fin (2 * m) ↦ ¬(j : ℕ) < m, v j
    refine ⟨-D / (2 * (m : ℝ)), ?_⟩
    ext i; simp only [PiLp.smul_apply, smul_eq_mul]; rw [hw_apply i]
    by_cases hi : (i : ℕ) < m
    · have h1 := (hv i).1 hi; simp only [hi, ↓reduceIte]; field_simp [h2m0]; linarith
    · have h2 := (hv i).2 hi; simp only [hi, ↓reduceIte]; field_simp [h2m0]; linarith
  · rintro ⟨a, rfl⟩ i
    have hD : (∑ j ∈ Finset.univ.filter fun j : Fin (2 * m) ↦ (j : ℕ) < m, (a • w) j) -
        (∑ j ∈ Finset.univ.filter fun j : Fin (2 * m) ↦ ¬(j : ℕ) < m, (a • w) j) =
        -2 * (m : ℝ) * a := by
      have h1 : (∑ j ∈ Finset.univ.filter fun j : Fin (2 * m) ↦ (j : ℕ) < m, (a • w) j) =
          -(m : ℝ) * a := by
        have hc1 : ∀ j ∈ Finset.univ.filter fun j : Fin (2 * m) ↦ (j : ℕ) < m,
            (a • w) j = -a := fun j hj ↦ by
          simp [PiLp.smul_apply, hw_apply, (Finset.mem_filter.mp hj).2]
        rw [Finset.sum_congr rfl hc1, Finset.sum_const, card_filter_lt (by omega), nsmul_eq_mul]
        ring
      have h2 : (∑ j ∈ Finset.univ.filter fun j : Fin (2 * m) ↦ ¬(j : ℕ) < m, (a • w) j) =
          (m : ℝ) * a := by
        have hc2 : ∀ j ∈ Finset.univ.filter fun j : Fin (2 * m) ↦ ¬(j : ℕ) < m, (a • w) j = a :=
          fun j hj ↦ by simp [PiLp.smul_apply, hw_apply, (Finset.mem_filter.mp hj).2]
        rw [Finset.sum_congr rfl hc2, Finset.sum_const, card_filter_not_lt (by omega),
          show 2 * m - m = m by omega, nsmul_eq_mul]
      linarith
    rw [hD]
    refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
    · rw [PiLp.smul_apply, smul_eq_mul, hw_apply i]; simp only [hi, ↓reduceIte]; ring
    · rw [PiLp.smul_apply, smul_eq_mul, hw_apply i]; simp only [hi, ↓reduceIte]; ring

/-- Multiplicity `1` of `λ₂ = K` (`Prop. 0.2 (iv)`). -/
theorem finrank_eigenspace_K_halfPartiallyCoherent {K : ℝ} (hK : K ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (q : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace (kuramotoJacobianCLM K (2 * m)
      (partiallyCoherentEquilibrium (2 * m) m q)).toLinearMap K) = 1 := by
  rw [eigenspace_K_halfPartiallyCoherent hK hm q]
  refine finrank_span_singleton fun h ↦ ?_
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin (2 * m)) ↦ x.ofLp ⟨0, by omega⟩) h
  change (∑ j : Fin (2 * m),
    (if j.1 < m then (-1 : ℝ) else 1) • EuclideanSpace.single j (1 : ℝ)).ofLp ⟨0, by omega⟩ = 0
    at h0
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single ⟨0, by omega⟩] at h0
  · rw [PiLp.smul_apply] at h0; simp [show 0 < m by omega] at h0
  · intro j _ hji; rw [PiLp.smul_apply]; simp [hji.symm]
  · intro h'; exact absurd (Finset.mem_univ _) h'

/-- Complete spectrum characterization for `m`-partially coherent equilibrium with `N = 2 * m`
(`Prop. 0.2 (iv)`). -/
theorem hasEigenvalue_halfPartiallyCoherent_iff {K : ℝ} (hK : K ≠ 0) {m : ℕ} (hm : 1 ≤ m)
    (q μ : ℝ) :
    Module.End.HasEigenvalue
        (kuramotoJacobianCLM K (2 * m) (partiallyCoherentEquilibrium (2 * m) m q)).toLinearMap μ ↔
      μ = 0 ∨ μ = K := by
  have h2m0 : (2 * (m : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  constructor
  · intro hμ; by_contra hnot; push Not at hnot; obtain ⟨hμ0, hμK⟩ := hnot
    rw [Module.End.hasEigenvalue_iff] at hμ; apply hμ; rw [Submodule.eq_bot_iff]
    intro v hv; rw [mem_eigenspace_partiallyCoherent_iff hK (by omega) (by omega) q μ v] at hv
    have hc0 : ((2 * m : ℕ) : ℝ) - 2 * (m : ℝ) = 0 := by push_cast; ring
    simp only [hc0, sub_zero, add_zero] at hv
    set D := (∑ j ∈ Finset.univ.filter fun j : Fin (2 * m) ↦ (j : ℕ) < m, v j) -
      ∑ j ∈ Finset.univ.filter fun j : Fin (2 * m) ↦ ¬(j : ℕ) < m, v j
    set ν := ((2 * m : ℕ) : ℝ) * μ / K
    have hν0 : ν ≠ 0 := fun h ↦ hμ0 <| by
      have : ((2 * m : ℕ) : ℝ) * μ = 0 := by rwa [div_eq_zero_iff, or_iff_left hK] at h
      have hcast : ((2 * m : ℕ) : ℝ) ≠ 0 := by push_cast; exact h2m0
      exact (mul_eq_zero.mp this).resolve_left hcast
    have hν2m : ν ≠ 2 * (m : ℝ) := fun h ↦ hμK <| by
      have h1 := (div_eq_iff hK).mp h; push_cast at h1; exact mul_left_cancel₀ h2m0 (by linarith)
    have hS1 : ν * ∑ j ∈ Finset.univ.filter fun j : Fin (2 * m) ↦ (j : ℕ) < m, v j =
        (m : ℝ) * D := by
      rw [Finset.mul_sum]
      calc ∑ j ∈ Finset.univ.filter fun j : Fin (2 * m) ↦ (j : ℕ) < m, ν * v j
          = ∑ _j ∈ Finset.univ.filter fun j : Fin (2 * m) ↦ (j : ℕ) < m, D :=
              Finset.sum_congr rfl fun j hj ↦ (hv j).1 (Finset.mem_filter.mp hj).2
        _ = (m : ℝ) * D := by rw [Finset.sum_const, card_filter_lt (by omega), nsmul_eq_mul]
    have hS2 : ν * ∑ j ∈ Finset.univ.filter fun j : Fin (2 * m) ↦ ¬(j : ℕ) < m, v j =
        -(m : ℝ) * D := by
      rw [Finset.mul_sum]
      calc ∑ j ∈ Finset.univ.filter fun j : Fin (2 * m) ↦ ¬(j : ℕ) < m, ν * v j
          = ∑ _j ∈ Finset.univ.filter fun j : Fin (2 * m) ↦ ¬(j : ℕ) < m, (-D) :=
              Finset.sum_congr rfl fun j hj ↦ (hv j).2 (Finset.mem_filter.mp hj).2
        _ = -(m : ℝ) * D := by
              rw [Finset.sum_const, card_filter_not_lt (by omega), show 2 * m - m = m by omega,
                nsmul_eq_mul]; ring
    have hD0 : D = 0 :=
      (mul_eq_zero.mp (by dsimp [D]; linarith : (ν - 2 * (m : ℝ)) * D = 0)).resolve_left
        (sub_ne_zero.mpr hν2m)
    ext i
    by_cases hi : (i : ℕ) < m
    · have h1 := (hv i).1 hi; rw [hD0] at h1; exact (mul_eq_zero.mp h1).resolve_left hν0
    · have h2 := (hv i).2 hi; rw [hD0, neg_zero] at h2; exact (mul_eq_zero.mp h2).resolve_left hν0
  · rintro (h0 | hKeq)
    · rw [h0]; exact hasEigenvalue_of_finrank_pos _ 0
        (by rw [finrank_eigenspace_zero_halfPartiallyCoherent hK hm q]; omega)
    · rw [hKeq]; exact hasEigenvalue_of_finrank_pos _ K
        (by rw [finrank_eigenspace_K_halfPartiallyCoherent hK hm q]; omega)

/-- Boundary case `N = 2, J = 1`: coincides with Part (iv) (`m = 1`). -/
theorem hasEigenvalue_partiallyCoherent_two_one_iff {K : ℝ} (hK : K ≠ 0) (q μ : ℝ) :
    Module.End.HasEigenvalue
        (kuramotoJacobianCLM K 2 (partiallyCoherentEquilibrium 2 1 q)).toLinearMap μ ↔
      μ = 0 ∨ μ = K :=
  hasEigenvalue_halfPartiallyCoherent_iff hK (m := 1) le_rfl q μ

end HalfPartiallyCoherentSpectrum

end Papers.arxiv_2608_24453
