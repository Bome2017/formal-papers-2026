module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan-Hong Bao, Yi-Zheng Fan, Lili Liao,
   "Fourier Decomposition and E-Eigenvalues of Hypergraph Polynomials over Finite Abelian
   Groups", arXiv:2610.28177v1, https://arxiv.org/abs/2610.28177v1. Original paper copyright (c)
   2026 Yan-Hong Bao, Yi-Zheng Fan, and Lili Liao, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28177.AbelianFourier
public import Papers.arxiv_2610_28177.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.GroupTheory.Index
import Papers.arxiv_2610_28177.DualSpectrum
import Papers.arxiv_2610_28177.FourierDecomposition
import Papers.arxiv_2610_28177.OrthogonalReduction
import Papers.arxiv_2610_28177.Preliminaries

/-!
# Complex E-Spectrum, Real Z-Spectrum, and Special Cases of $\mathrm{k\text{-}Cay}(G, S)$

This module formalizes Section 4 (main spectral theorems, special cases, and worked example) of
Bao–Fan–Liao, *Fourier Decomposition and E-Eigenvalues of Hypergraph Polynomials over Finite
Abelian Groups* (`arXiv:2610.28177v1`), combining the orthogonal Fourier reduction from
`Papers.arxiv_2610_28177.OrthogonalReduction` with the dual-hypergraph spectra from
`Papers.arxiv_2610_28177.DualSpectrum`:

1. **Complex E-eigenvalues (main theorem)**: computing the complete set
   $\mathrm{Spec}_E(\mathcal{A}_K)$ for any finite abelian group `G`, subgroup `S ≤ G` with
   `G ⧸ S` an elementary abelian $2$-group, and `3 ≤ k`, in both the `c = |S| * |G|^((k - 2) / 2)`
   and quotient-index `q^k / r^2` normalizations.
2. **Real Z-eigenvalues**: deriving the complete real Z-spectrum
   $\mathrm{Spec}_Z(\mathcal{A}_K)$ in both `|S| * q^((k - 2) / 2)` and `q^(k / 2) / r` forms.
3. **Special cases**:
   - `(1)` $S = \bot$: $r = |G|$, $G \⧸ \bot$ is an elementary abelian $2$-group iff $G$ is, and
     the explicit Z-spectrum formula `specZ_adjTensor_kCay_bot`.
   - `(2)` $k = 3$: coincidence $\mathrm{Spec}_E(\mathcal{A}_K) = \mathrm{Spec}_Z(\mathcal{A}_K)$
     and the explicit square-root spectrum
     $\{0\} \cup \bigcup_{s=1}^r \{\pm |S|\sqrt{q}/\sqrt{3s}\}$.
   - `(3)` $G = (\mathrm{Fin}\;m \to \mathrm{ZMod}\;2)$: unconditional spectral formulas for every
     subgroup `S`, explicit identification of the Walsh–Hadamard matrix
     `R := (Matrix.walshHadamardMatrix m).submatrix (AddChar.walshCharEquiv m).symm id` with the
     complex Fourier matrix $U$, equality of block-diagonal transformations $Q = P$, and direct
     Walsh–Hadamard polynomial and tensor reduction.
4. **Worked example on $\mathbb{Z}_2^3$ (`k = 4`)**: proving $|G| = 8$, $|S| = 2$, $[G : S] = 4$,
   $c = 16$, Walsh–Hadamard polynomial reduction to $16\,f_{\widetilde{K}}$,
   $\bigcup_{s=1}^4 \Sigma_s(2) = \{\pm 1, \pm 2, \pm 3, \pm 4\}$, and the explicit complex E- and
   real Z-spectra $\{0, \pm 4, \pm 2, \pm \frac{4}{3}, \pm 1\}$.

## Main declarations

- `Hypergraph.specE_adjTensor_kCay`, `Hypergraph.specE_adjTensor_kCay_div_index_sq`.
- `Hypergraph.specZ_adjTensor_kCay`, `Hypergraph.specZ_adjTensor_kCay_div_index`.
- `AddCommGroup.isElementaryAbelianTwoGroup_quotient_bot`, `Hypergraph.specZ_adjTensor_kCay_bot`,
  `Hypergraph.specZ_adjTensor_kCay_three`, `Hypergraph.specE_eq_specZ_adjTensor_kCay_three`,
  `Hypergraph.specE_adjTensor_kCay_three`.
- `AddCommGroup.isElementaryAbelianTwoGroup_quotient_pi_zmod_two`,
  `AddChar.walshHadamardMatrixReindex`, `AddChar.walshHadamardMatrixReindex_mul_transpose`,
  `AddChar.walshHadamardMatrixReindex_transpose_mul`,
  `AddChar.walshHadamardMatrixReindex_map_ofReal`,
  `AddChar.walshHadamardBlock_map_ofReal`, `Hypergraph.linearSubst_poly_kCay_walshHadamard`,
  `Hypergraph.allModeMatrixProd_adjTensor_kCay_walshHadamard`,
  `Hypergraph.specE_adjTensor_kCay_pi_zmod_two`,
  `Hypergraph.specZ_adjTensor_kCay_pi_zmod_two`.
- `Hypergraph.zmodTwoThree_card`, `Hypergraph.zmodTwoThree_subgroup_card`,
  `Hypergraph.zmodTwoThree_subgroup_index`, `Hypergraph.exFour_fourierScale`,
  `Hypergraph.exFour_walshHadamard_poly`, `Hypergraph.exFour_iUnion_rootOfUnitySums`,
  `Hypergraph.exFour_specE`, `Hypergraph.exFour_specZ`.

## Source correspondence

- `arXiv:2610.28177v1` (Section 4):
  - Theorem 4.2 (Equation (4.3)):
    `Hypergraph.specE_adjTensor_kCay`, `Hypergraph.specE_adjTensor_kCay_div_index_sq`.
  - Corollary 4.3 (Equation (4.7)):
    `Hypergraph.specZ_adjTensor_kCay`, `Hypergraph.specZ_adjTensor_kCay_div_index`.
  - Corollary 4.4(1):
    `AddCommGroup.isElementaryAbelianTwoGroup_quotient_bot`,
    `Hypergraph.specZ_adjTensor_kCay_bot`.
  - Corollary 4.4(2):
    `Hypergraph.specZ_adjTensor_kCay_three`,
    `Hypergraph.specE_eq_specZ_adjTensor_kCay_three`,
    `Hypergraph.specE_adjTensor_kCay_three`.
  - Corollary 4.4(3):
    `AddCommGroup.isElementaryAbelianTwoGroup_quotient_pi_zmod_two`,
    `AddChar.walshHadamardMatrixReindex`,
    `AddChar.walshHadamardMatrixReindex_mul_transpose`,
    `AddChar.walshHadamardMatrixReindex_transpose_mul`,
    `AddChar.walshHadamardMatrixReindex_map_ofReal`,
    `AddChar.walshHadamardBlock_map_ofReal`,
    `Hypergraph.linearSubst_poly_kCay_walshHadamard`,
    `Hypergraph.allModeMatrixProd_adjTensor_kCay_walshHadamard`,
    `Hypergraph.specE_adjTensor_kCay_pi_zmod_two`,
    `Hypergraph.specZ_adjTensor_kCay_pi_zmod_two`.
  - Example 4.5:
    `Hypergraph.zmodTwoThree_card`, `Hypergraph.zmodTwoThree_subgroup_card`,
    `Hypergraph.zmodTwoThree_subgroup_index`, `Hypergraph.exFour_fourierScale`,
    `Hypergraph.exFour_walshHadamard_poly`, `Hypergraph.exFour_iUnion_rootOfUnitySums`,
    `Hypergraph.exFour_specE`, `Hypergraph.exFour_specZ`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2610_28177

/-! ### Section 1: Main Complex E-Spectrum and Real Z-Spectrum Theorems -/

namespace Hypergraph

section MainSpectra

private lemma fourierScale_div_index_eq {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) (k : ℕ) :
    (Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2) =
      (Fintype.card G : ℝ) ^ ((k : ℝ) / 2) / (S.index : ℝ) := by
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hr_ne : (S.index : ℝ) ≠ 0 := by
    have hmul : S.index * Nat.card S = Fintype.card G := by
      simpa [Nat.card_eq_fintype_card] using S.index_mul_card
    have h0 : S.index ≠ 0 := fun hz ↦ by
      rw [hz, zero_mul] at hmul
      exact Fintype.card_ne_zero hmul.symm
    exact Nat.cast_ne_zero.mpr h0
  have hS_eq : (Nat.card S : ℝ) = (Fintype.card G : ℝ) / (S.index : ℝ) := by
    have hmul : (S.index : ℝ) * (Nat.card S : ℝ) = (Fintype.card G : ℝ) := by
      exact_mod_cast (by simpa [Nat.card_eq_fintype_card] using S.index_mul_card :
        S.index * Nat.card S = Fintype.card G)
    exact eq_div_of_mul_eq hr_ne (by simpa [mul_comm] using hmul)
  calc
    (Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2)
        = ((Fintype.card G : ℝ) / (S.index : ℝ)) *
            (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2) := by rw [hS_eq]
    _ = ((Fintype.card G : ℝ) ^ (1 : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2)) /
          (S.index : ℝ) := by
        rw [Real.rpow_one]
        ring
    _ = (Fintype.card G : ℝ) ^ ((k : ℝ) / 2) / (S.index : ℝ) := by
        rw [← Real.rpow_add hG_pos]
        congr 2
        ring

private lemma fourierScale_sq_eq {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) (k : ℕ) :
    ((Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2)) ^ 2 =
      (Fintype.card G : ℝ) ^ k / (S.index : ℝ) ^ 2 := by
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [fourierScale_div_index_eq S k, div_pow, ← Real.rpow_two, ← Real.rpow_mul hG_pos.le,
    show ((k : ℝ) / 2) * 2 = (k : ℝ) by ring, Real.rpow_natCast]

/-- **Complex E-eigenvalues**: when `G` is a finite abelian group, `S ≤ G` is a subgroup such that
`G ⧸ S` is an elementary abelian $2$-group, and `3 ≤ k`,
$$\mathrm{Spec}_E(\mathcal{A}_K) = \{0\} \cup \bigcup_{s=1}^{[G:S]}
\left\{\lambda \in \mathbb{C} : \lambda^2 = c^2 (k\zeta)^{-(k-2)},\
\zeta \in \Sigma_s(k-2)\right\}$$
where $c = |S|\,|G|^{(k-2)/2}$. -/
theorem specE_adjTensor_kCay {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) (hS : AddCommGroup.IsElementaryAbelianTwoGroup (G ⧸ S))
    {k : ℕ} (hk : 3 ≤ k) :
    Hypermatrix.specE ((kCay G S k).adjTensor k).toComplex =
      {0} ∪ ⋃ s ∈ Finset.Icc 1 S.index,
        {lam : ℂ | ∃ ζ ∈ AddChar.rootOfUnitySums (k - 2) s,
          lam ^ 2 =
            (((Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) ^ 2 *
              ((k : ℂ) * ζ) ^ (-(k - 2 : ℤ))} := by
  let c : ℝ := (Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2)
  have hc_pos : 0 < c :=
    mul_pos (Nat.cast_pos.mpr Nat.card_pos)
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr Fintype.card_pos) _)
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  rw [specE_adjTensor_kCay_eq_smul S hS hk, specE_adjTensor_kCayFourier S hk]
  ext lam
  simp only [Set.mem_image, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
    Finset.mem_Icc, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨μ, rfl | ⟨s, hs, ζ, hζ, hμ_sq⟩, rfl⟩
    · exact Or.inl (mul_zero _)
    · refine Or.inr ⟨s, hs, ζ, hζ, ?_⟩
      calc
        ((c : ℂ) * μ) ^ 2 = (c : ℂ) ^ 2 * μ ^ 2 := mul_pow _ _ _
        _ = (c : ℂ) ^ 2 * ((k : ℂ) * ζ) ^ (-(k - 2 : ℤ)) := by rw [hμ_sq]
  · rintro (rfl | ⟨s, hs, ζ, hζ, hlam_sq⟩)
    · exact ⟨0, Or.inl rfl, mul_zero _⟩
    · refine ⟨(c : ℂ)⁻¹ * lam, Or.inr ⟨s, hs, ζ, hζ, ?_⟩, mul_inv_cancel_left₀ hc_ne lam⟩
      calc
        ((c : ℂ)⁻¹ * lam) ^ 2 = ((c : ℂ) ^ 2)⁻¹ * lam ^ 2 := by rw [mul_pow, inv_pow]
        _ = ((c : ℂ) ^ 2)⁻¹ * ((c : ℂ) ^ 2 * ((k : ℂ) * ζ) ^ (-(k - 2 : ℤ))) := by rw [hlam_sq]
        _ = ((k : ℂ) * ζ) ^ (-(k - 2 : ℤ)) := inv_mul_cancel_left₀ (pow_ne_zero 2 hc_ne) _

/-- Quotient-index variant of `Hypergraph.specE_adjTensor_kCay`, replacing $c^2$ by
$q^k / r^2$ where $q = |G|$ and $r = [G : S]$. -/
theorem specE_adjTensor_kCay_div_index_sq {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) (hS : AddCommGroup.IsElementaryAbelianTwoGroup (G ⧸ S))
    {k : ℕ} (hk : 3 ≤ k) :
    Hypermatrix.specE ((kCay G S k).adjTensor k).toComplex =
      {0} ∪ ⋃ s ∈ Finset.Icc 1 S.index,
        {lam : ℂ | ∃ ζ ∈ AddChar.rootOfUnitySums (k - 2) s,
          lam ^ 2 =
            ((Fintype.card G : ℂ) ^ k / (S.index : ℂ) ^ 2) *
              ((k : ℂ) * ζ) ^ (-(k - 2 : ℤ))} := by
  rw [specE_adjTensor_kCay S hS hk]
  have hcast :
      (((Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) ^ 2 =
        (Fintype.card G : ℂ) ^ k / (S.index : ℂ) ^ 2 := by
    have hsq := congrArg ((↑) : ℝ → ℂ) (fourierScale_sq_eq S k)
    simpa using hsq
  simp_rw [hcast]

/-- **Real Z-eigenvalues**: under the hypotheses of `Hypergraph.specE_adjTensor_kCay`,
$$\mathrm{Spec}_Z(\mathcal{A}_K) = \{0\} \cup \bigcup_{s=1}^{[G:S]}
\left\{\pm |S|\,|G|^{\frac{k-2}{2}} (sk)^{-\frac{k-2}{2}}\right\}.$$ -/
theorem specZ_adjTensor_kCay {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) (hS : AddCommGroup.IsElementaryAbelianTwoGroup (G ⧸ S))
    {k : ℕ} (hk : 3 ≤ k) :
    Hypermatrix.specZ ((kCay G S k).adjTensor k) =
      {0} ∪ ⋃ s ∈ Finset.Icc 1 S.index,
        {(Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2) *
            ((s * k : ℕ) : ℝ) ^ (-(((k : ℝ) - 2) / 2)),
          -((Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2) *
            ((s * k : ℕ) : ℝ) ^ (-(((k : ℝ) - 2) / 2)))} := by
  rw [specZ_adjTensor_kCay_eq_smul S hS hk, specZ_adjTensor_kCayFourier S hk]
  ext lam
  simp only [Set.mem_image, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
    Finset.mem_Icc, Set.mem_insert_iff, exists_prop]
  constructor
  · rintro ⟨μ, rfl | ⟨s, hs, rfl | rfl⟩, rfl⟩
    · exact Or.inl (mul_zero _)
    · exact Or.inr ⟨s, hs, Or.inl rfl⟩
    · exact Or.inr ⟨s, hs, Or.inr (by ring)⟩
  · rintro (rfl | ⟨s, hs, rfl | rfl⟩)
    · exact ⟨0, Or.inl rfl, mul_zero _⟩
    · exact ⟨((s * k : ℕ) : ℝ) ^ (-(((k : ℝ) - 2) / 2)), Or.inr ⟨s, hs, Or.inl rfl⟩, rfl⟩
    · refine ⟨-(((s * k : ℕ) : ℝ) ^ (-(((k : ℝ) - 2) / 2))), Or.inr ⟨s, hs, Or.inr rfl⟩, ?_⟩
      ring

/-- Quotient-index variant of `Hypergraph.specZ_adjTensor_kCay`, writing
$(|G|^{k/2} / [G : S]) (sk)^{-(k-2)/2}$. -/
theorem specZ_adjTensor_kCay_div_index {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) (hS : AddCommGroup.IsElementaryAbelianTwoGroup (G ⧸ S))
    {k : ℕ} (hk : 3 ≤ k) :
    Hypermatrix.specZ ((kCay G S k).adjTensor k) =
      {0} ∪ ⋃ s ∈ Finset.Icc 1 S.index,
        {((Fintype.card G : ℝ) ^ ((k : ℝ) / 2) / (S.index : ℝ)) *
            ((s * k : ℕ) : ℝ) ^ (-(((k : ℝ) - 2) / 2)),
          -(((Fintype.card G : ℝ) ^ ((k : ℝ) / 2) / (S.index : ℝ)) *
            ((s * k : ℕ) : ℝ) ^ (-(((k : ℝ) - 2) / 2)))} := by
  rw [specZ_adjTensor_kCay S hS hk, fourierScale_div_index_eq S k]

end MainSpectra

end Hypergraph

/-! ### Section 2: Special Cases (`S = ⊥`, `k = 3`, and $G = \mathbb{Z}_2^m$) -/

namespace AddCommGroup

/-- The quotient `G ⧸ ⊥` is an elementary abelian $2$-group iff `G` itself is an elementary
abelian $2$-group. -/
theorem isElementaryAbelianTwoGroup_quotient_bot {G : Type*} [AddCommGroup G] :
    IsElementaryAbelianTwoGroup (G ⧸ (⊥ : AddSubgroup G)) ↔ IsElementaryAbelianTwoGroup G := by
  rw [isElementaryAbelianTwoGroup_quotient_iff, isElementaryAbelianTwoGroup_iff_two_nsmul_eq_zero]
  simp

/-- For every subgroup `S` of `Fin m → ZMod 2`, the quotient `(Fin m → ZMod 2) ⧸ S` is an
elementary abelian $2$-group. -/
theorem isElementaryAbelianTwoGroup_quotient_pi_zmod_two (m : ℕ)
    (S : AddSubgroup (Fin m → ZMod 2)) :
    IsElementaryAbelianTwoGroup ((Fin m → ZMod 2) ⧸ S) := by
  rw [isElementaryAbelianTwoGroup_quotient_iff]
  intro g
  rw [(isElementaryAbelianTwoGroup_iff_two_nsmul_eq_zero _).mp
    (isElementaryAbelianTwoGroup_pi_zmod_two m) g]
  exact S.zero_mem

end AddCommGroup

namespace AddChar

section WalshHadamardBlock

/-- The real normalized Walsh–Hadamard matrix indexed on rows by `AddChar (Fin m → ZMod 2) ℂ`
via `(walshCharEquiv m).symm`. -/
noncomputable def walshHadamardMatrixReindex (m : ℕ) :
    Matrix (AddChar (Fin m → ZMod 2) ℂ) (Fin m → ZMod 2) ℝ :=
  (Matrix.walshHadamardMatrix m).submatrix (walshCharEquiv m).symm id

/-- Definitional formula for `AddChar.walshHadamardMatrixReindex`. -/
theorem walshHadamardMatrixReindex_def (m : ℕ) :
    walshHadamardMatrixReindex m =
      (Matrix.walshHadamardMatrix m).submatrix (walshCharEquiv m).symm id := rfl

/-- Entry evaluation formula for `AddChar.walshHadamardMatrixReindex`. -/
@[simp, grind =]
theorem walshHadamardMatrixReindex_apply (m : ℕ)
    (χ : AddChar (Fin m → ZMod 2) ℂ) (h : Fin m → ZMod 2) :
    walshHadamardMatrixReindex m χ h =
      Matrix.walshHadamardMatrix m ((walshCharEquiv m).symm χ) h := rfl

/-- Right orthogonality `R * Rᵀ = 1` for `AddChar.walshHadamardMatrixReindex m`. -/
theorem walshHadamardMatrixReindex_mul_transpose (m : ℕ) :
    walshHadamardMatrixReindex m * (walshHadamardMatrixReindex m)ᵀ = 1 := by
  rw [walshHadamardMatrixReindex_def, Matrix.transpose_submatrix,
    ← Matrix.submatrix_mul _ _ (walshCharEquiv m).symm id (walshCharEquiv m).symm
      Function.bijective_id,
    Matrix.walshHadamardMatrix_mul_transpose]
  exact Matrix.submatrix_one_equiv (walshCharEquiv m).symm.toEquiv

/-- Left orthogonality `Rᵀ * R = 1` for `AddChar.walshHadamardMatrixReindex m`. -/
theorem walshHadamardMatrixReindex_transpose_mul (m : ℕ) :
    (walshHadamardMatrixReindex m)ᵀ * walshHadamardMatrixReindex m = 1 := by
  rw [walshHadamardMatrixReindex_def, Matrix.transpose_submatrix,
    ← Matrix.submatrix_mul _ _ id (walshCharEquiv m).symm id
      (walshCharEquiv m).symm.bijective,
    Matrix.walshHadamardMatrix_transpose_mul]
  rfl

/-- Cast to `ℂ`, `AddChar.walshHadamardMatrixReindex m` coincides entrywise with the complex
normalized Fourier matrix `AddChar.normalizedFourierMatrix (Fin m → ZMod 2)` ($R = U$). -/
theorem walshHadamardMatrixReindex_map_ofReal (m : ℕ) :
    (walshHadamardMatrixReindex m).map ((↑) : ℝ → ℂ) =
      normalizedFourierMatrix (Fin m → ZMod 2) := by
  ext χ h
  rw [Matrix.map_apply, walshHadamardMatrixReindex_apply]
  have hrow := congrArg (fun M : Matrix _ _ ℂ ↦ M ((walshCharEquiv m).symm χ) h)
    (Matrix.walshHadamardMatrix_map_ofReal m)
  rw [Matrix.map_apply, Matrix.submatrix_apply, id_eq] at hrow
  have hwalsh : walshChar ((walshCharEquiv m).symm χ) = χ :=
    (walshCharEquiv m).apply_symm_apply χ
  simpa [hwalsh] using hrow

/-- Cast to `ℂ`, the uniform block-diagonal Walsh–Hadamard matrix
`Matrix.blockDiagUniform k (AddChar.walshHadamardMatrixReindex m)` equals
`AddChar.normalizedFourierBlock (Fin m → ZMod 2) k` ($Q = P$). -/
theorem walshHadamardBlock_map_ofReal (m k : ℕ) :
    (Matrix.blockDiagUniform k (walshHadamardMatrixReindex m)).map ((↑) : ℝ → ℂ) =
      normalizedFourierBlock (Fin m → ZMod 2) k := by
  ext ⟨i₁, χ⟩ ⟨i₂, h⟩
  rw [Matrix.map_apply, Matrix.blockDiagUniform_apply, normalizedFourierBlock_apply]
  by_cases hi : i₁ = i₂
  · subst hi
    simp only [↓reduceIte]
    have hcell := congrArg (fun M : Matrix _ _ ℂ ↦ M χ h)
      (walshHadamardMatrixReindex_map_ofReal m)
    simpa [Matrix.map_apply] using hcell
  · simp [hi]

end WalshHadamardBlock

end AddChar

namespace Hypergraph

section SpecialCases

/-- **Special case (1)**: when `S = ⊥` and `G` is an elementary abelian $2$-group (`3 ≤ k`),
$r = |G|$ and
$$\mathrm{Spec}_Z(\mathcal{A}_K) = \{0\} \cup \bigcup_{s=1}^{|G|}
\left\{\pm |G|^{\frac{k-2}{2}} (sk)^{-\frac{k-2}{2}}\right\}.$$ -/
theorem specZ_adjTensor_kCay_bot {G : Type*} [AddCommGroup G] [Fintype G]
    (hG : AddCommGroup.IsElementaryAbelianTwoGroup G) {k : ℕ} (hk : 3 ≤ k) :
    (⊥ : AddSubgroup G).index = Fintype.card G ∧
      Hypermatrix.specZ ((kCay G ⊥ k).adjTensor k) =
        {0} ∪ ⋃ s ∈ Finset.Icc 1 (Fintype.card G),
          {(Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2) *
              ((s * k : ℕ) : ℝ) ^ (-(((k : ℝ) - 2) / 2)),
            -((Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2) *
              ((s * k : ℕ) : ℝ) ^ (-(((k : ℝ) - 2) / 2)))} := by
  have hidx : (⊥ : AddSubgroup G).index = Fintype.card G := by
    rw [AddSubgroup.index_bot, Nat.card_eq_fintype_card]
  have hS : AddCommGroup.IsElementaryAbelianTwoGroup (G ⧸ (⊥ : AddSubgroup G)) :=
    AddCommGroup.isElementaryAbelianTwoGroup_quotient_bot.mpr hG
  have hcard : Nat.card (⊥ : AddSubgroup G) = 1 := by simp
  refine ⟨hidx, ?_⟩
  rw [specZ_adjTensor_kCay ⊥ hS hk, hidx, hcard]
  simp only [Nat.cast_one, one_mul]

/-- **Special case (2a)**: explicit real Z-spectrum of `(kCay G S 3).adjTensor 3` when
`G ⧸ S` is an elementary abelian $2$-group:
$$\mathrm{Spec}_Z(\mathcal{A}_K) = \{0\} \cup \bigcup_{s=1}^{[G:S]}
\left\{\pm \frac{|S|\sqrt{|G|}}{\sqrt{3s}}\right\}.$$ -/
theorem specZ_adjTensor_kCay_three {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) (hS : AddCommGroup.IsElementaryAbelianTwoGroup (G ⧸ S)) :
    Hypermatrix.specZ ((kCay G S 3).adjTensor 3) =
      {0} ∪ ⋃ s ∈ Finset.Icc 1 S.index,
        {((Nat.card S : ℝ) * Real.sqrt (Fintype.card G : ℝ)) / Real.sqrt (3 * s : ℝ),
          -(((Nat.card S : ℝ) * Real.sqrt (Fintype.card G : ℝ)) / Real.sqrt (3 * s : ℝ))} := by
  rw [specZ_adjTensor_kCay_eq_smul S hS (le_refl 3), specZ_adjTensor_kCayFourier_three S]
  have hc : (Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((3 : ℝ) - 2) / 2) =
      (Nat.card S : ℝ) * Real.sqrt (Fintype.card G : ℝ) := by
    rw [show (((3 : ℝ) - 2) / 2) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  ext lam
  simp only [Set.mem_image, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
    Finset.mem_Icc, Set.mem_insert_iff, exists_prop]
  constructor
  · rintro ⟨μ, rfl | ⟨s, hs, rfl | rfl⟩, rfl⟩
    · exact Or.inl (mul_zero _)
    · exact Or.inr ⟨s, hs, Or.inl (by rw [show (((3 : ℕ) : ℝ) - 2) / 2 = (((3 : ℝ) - 2) / 2)
        by norm_num, hc, div_eq_mul_inv])⟩
    · exact Or.inr ⟨s, hs, Or.inr (by rw [show (((3 : ℕ) : ℝ) - 2) / 2 = (((3 : ℝ) - 2) / 2)
        by norm_num, hc, div_eq_mul_inv]; ring)⟩
  · rintro (rfl | ⟨s, hs, rfl | rfl⟩)
    · exact ⟨0, Or.inl rfl, mul_zero _⟩
    · refine ⟨(Real.sqrt (3 * s : ℝ))⁻¹, Or.inr ⟨s, hs, Or.inl rfl⟩, ?_⟩
      rw [show (((3 : ℕ) : ℝ) - 2) / 2 = (((3 : ℝ) - 2) / 2) by norm_num, hc, div_eq_mul_inv]
    · refine ⟨-(Real.sqrt (3 * s : ℝ))⁻¹, Or.inr ⟨s, hs, Or.inr rfl⟩, ?_⟩
      rw [show (((3 : ℕ) : ℝ) - 2) / 2 = (((3 : ℝ) - 2) / 2) by norm_num, hc, div_eq_mul_inv]
      ring

/-- **Special case (2b)**: when `k = 3` and `G ⧸ S` is an elementary abelian $2$-group,
the complex E-spectrum and real Z-spectrum coincide:
$\mathrm{Spec}_E(\mathcal{A}_K) = \mathrm{Spec}_Z(\mathcal{A}_K)$ (viewed inside `ℂ`). -/
theorem specE_eq_specZ_adjTensor_kCay_three {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) (hS : AddCommGroup.IsElementaryAbelianTwoGroup (G ⧸ S)) :
    Hypermatrix.specE ((kCay G S 3).adjTensor 3).toComplex =
      ((↑) : ℝ → ℂ) '' Hypermatrix.specZ ((kCay G S 3).adjTensor 3) := by
  rw [specE_adjTensor_kCay_eq_smul S hS (le_refl 3), specZ_adjTensor_kCay_eq_smul S hS (le_refl 3),
    specE_eq_specZ_adjTensor_kCayFourier_three S]
  ext lam
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨μ, hμ, rfl⟩, rfl⟩
    refine ⟨((Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((3 : ℝ) - 2) / 2)) * μ,
      ⟨μ, hμ, rfl⟩, ?_⟩
    push_cast
    rfl
  · rintro ⟨_, ⟨μ, hμ, rfl⟩, rfl⟩
    refine ⟨(μ : ℂ), ⟨μ, hμ, rfl⟩, ?_⟩
    push_cast
    rfl

/-- **Special case (2c)**: explicit complex E-spectrum of `((kCay G S 3).adjTensor 3).toComplex`
when `G ⧸ S` is an elementary abelian $2$-group:
$$\mathrm{Spec}_E(\mathcal{A}_K) = \{0\} \cup \bigcup_{s=1}^{[G:S]}
\left\{\pm \frac{|S|\sqrt{|G|}}{\sqrt{3s}}\right\}.$$ -/
theorem specE_adjTensor_kCay_three {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) (hS : AddCommGroup.IsElementaryAbelianTwoGroup (G ⧸ S)) :
    Hypermatrix.specE ((kCay G S 3).adjTensor 3).toComplex =
      {0} ∪ ⋃ s ∈ Finset.Icc 1 S.index,
        {((((Nat.card S : ℝ) * Real.sqrt (Fintype.card G : ℝ)) /
            Real.sqrt (3 * s : ℝ) : ℝ) : ℂ),
          -((((Nat.card S : ℝ) * Real.sqrt (Fintype.card G : ℝ)) /
            Real.sqrt (3 * s : ℝ) : ℝ) : ℂ)} := by
  rw [specE_eq_specZ_adjTensor_kCay_three S hS, specZ_adjTensor_kCay_three S hS]
  ext lam
  simp only [Set.mem_image, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion,
    Finset.mem_Icc, Set.mem_insert_iff, exists_prop]
  constructor
  · rintro ⟨x, rfl | ⟨s, hs, rfl | rfl⟩, rfl⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨s, hs, Or.inl rfl⟩
    · exact Or.inr ⟨s, hs, Or.inr (by simp)⟩
  · rintro (rfl | ⟨s, hs, rfl | rfl⟩)
    · exact ⟨0, Or.inl rfl, by simp⟩
    · exact ⟨_, Or.inr ⟨s, hs, Or.inl rfl⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨s, hs, Or.inr rfl⟩, by simp⟩

private lemma walshHadamardMatrixReindex_ann {m : ℕ}
    (χ : AddChar (Fin m → ZMod 2) ℂ) (g : Fin m → ZMod 2) :
    (AddChar.walshHadamardMatrixReindex m χ g : ℂ) =
      AddChar.normalizedFourierMatrix (Fin m → ZMod 2) χ g := by
  have hrow := congrArg (fun M : Matrix _ _ ℂ ↦ M χ g)
    (AddChar.walshHadamardMatrixReindex_map_ofReal m)
  simpa [Matrix.map_apply] using hrow

/-- **Special case (3a)**: on `G = (Fin m → ZMod 2)`, substituting the transpose of the
block-diagonal Walsh–Hadamard matrix
`Q := Matrix.blockDiagUniform k (AddChar.walshHadamardMatrixReindex m)` transforms
`(kCay (Fin m → ZMod 2) S k).poly ℝ` into
`|S| * (2^m)^((k - 2) / 2) * (kCayFourier (Fin m → ZMod 2) S k).poly ℝ` (`1 ≤ k`). -/
theorem linearSubst_poly_kCay_walshHadamard {m : ℕ}
    (S : AddSubgroup (Fin m → ZMod 2)) {k : ℕ} (hk : 1 ≤ k) :
    MvPolynomial.rectLinearSubst
        (Matrix.blockDiagUniform k (AddChar.walshHadamardMatrixReindex m))ᵀ
        (poly ℝ (kCay (Fin m → ZMod 2) S k)) =
      MvPolynomial.C ((Nat.card S : ℝ) * ((2 : ℝ) ^ m) ^ (((k : ℝ) - 2) / 2)) *
        poly ℝ (kCayFourier (Fin m → ZMod 2) S k) := by
  have hcard : (Fintype.card (Fin m → ZMod 2) : ℝ) = (2 : ℝ) ^ m := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_num
  simpa [hcard] using
    linearSubst_poly_kCay_of_orthogonal S hk
      (AddChar.walshHadamardMatrixReindex_mul_transpose m)
      fun χ _ g ↦ walshHadamardMatrixReindex_ann χ g

/-- **Special case (3b)**: on `G = (Fin m → ZMod 2)`, the all-mode matrix product of the
adjacency tensor by the block-diagonal Walsh–Hadamard matrix `Q` equals
`|S| * (2^m)^((k - 2) / 2) • (kCayFourier (Fin m → ZMod 2) S k).adjTensor k` (`1 ≤ k`). -/
theorem allModeMatrixProd_adjTensor_kCay_walshHadamard {m : ℕ}
    (S : AddSubgroup (Fin m → ZMod 2)) {k : ℕ} (hk : 1 ≤ k) :
    Hypermatrix.allModeMatrixProd
        (Matrix.blockDiagUniform k (AddChar.walshHadamardMatrixReindex m))
        ((kCay (Fin m → ZMod 2) S k).adjTensor k) =
      ((Nat.card S : ℝ) * ((2 : ℝ) ^ m) ^ (((k : ℝ) - 2) / 2)) •
        (kCayFourier (Fin m → ZMod 2) S k).adjTensor k := by
  have hcard : (Fintype.card (Fin m → ZMod 2) : ℝ) = (2 : ℝ) ^ m := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_num
  simpa [hcard] using
    allModeMatrixProd_adjTensor_kCay_of_orthogonal S hk
      (AddChar.walshHadamardMatrixReindex_mul_transpose m)
      fun χ _ g ↦ walshHadamardMatrixReindex_ann χ g

/-- **Special case (3c)**: for `G = (Fin m → ZMod 2)`, every subgroup `S ≤ G`, and `3 ≤ k`,
$$\mathrm{Spec}_E(\mathcal{A}_K) = \{0\} \cup \bigcup_{s=1}^{[G:S]}
\left\{\lambda \in \mathbb{C} : \lambda^2 = c^2 (k\zeta)^{-(k-2)},\
\zeta \in \Sigma_s(k-2)\right\}$$
where $c = |S| (2^m)^{(k - 2) / 2}$. -/
theorem specE_adjTensor_kCay_pi_zmod_two {m : ℕ}
    (S : AddSubgroup (Fin m → ZMod 2)) {k : ℕ} (hk : 3 ≤ k) :
    Hypermatrix.specE ((kCay (Fin m → ZMod 2) S k).adjTensor k).toComplex =
      {0} ∪ ⋃ s ∈ Finset.Icc 1 S.index,
        {lam : ℂ | ∃ ζ ∈ AddChar.rootOfUnitySums (k - 2) s,
          lam ^ 2 =
            (((Nat.card S : ℝ) * ((2 : ℝ) ^ m) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) ^ 2 *
              ((k : ℂ) * ζ) ^ (-(k - 2 : ℤ))} := by
  have hcard : (Fintype.card (Fin m → ZMod 2) : ℝ) = (2 : ℝ) ^ m := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_num
  simpa [hcard] using
    specE_adjTensor_kCay S (AddCommGroup.isElementaryAbelianTwoGroup_quotient_pi_zmod_two m S) hk

/-- **Special case (3d)**: for `G = (Fin m → ZMod 2)`, every subgroup `S ≤ G`, and `3 ≤ k`,
$$\mathrm{Spec}_Z(\mathcal{A}_K) = \{0\} \cup \bigcup_{s=1}^{[G:S]}
\left\{\pm |S| (2^m)^{\frac{k-2}{2}} (sk)^{-\frac{k-2}{2}}\right\}.$$ -/
theorem specZ_adjTensor_kCay_pi_zmod_two {m : ℕ}
    (S : AddSubgroup (Fin m → ZMod 2)) {k : ℕ} (hk : 3 ≤ k) :
    Hypermatrix.specZ ((kCay (Fin m → ZMod 2) S k).adjTensor k) =
      {0} ∪ ⋃ s ∈ Finset.Icc 1 S.index,
        {(Nat.card S : ℝ) * ((2 : ℝ) ^ m) ^ (((k : ℝ) - 2) / 2) *
            ((s * k : ℕ) : ℝ) ^ (-(((k : ℝ) - 2) / 2)),
          -((Nat.card S : ℝ) * ((2 : ℝ) ^ m) ^ (((k : ℝ) - 2) / 2) *
            ((s * k : ℕ) : ℝ) ^ (-(((k : ℝ) - 2) / 2)))} := by
  have hcard : (Fintype.card (Fin m → ZMod 2) : ℝ) = (2 : ℝ) ^ m := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_num
  simpa [hcard] using
    specZ_adjTensor_kCay S (AddCommGroup.isElementaryAbelianTwoGroup_quotient_pi_zmod_two m S) hk

end SpecialCases

/-! ### Section 3: Worked Example on $\mathbb{Z}_2^3$ ($k = 4$) -/

section ZModTwoCubeExample

private def exFourSubgroup : AddSubgroup (Fin 3 → ZMod 2) :=
  AddSubgroup.zmultiples ![0, 0, 1]

private lemma mem_exFourSubgroup_iff (g : Fin 3 → ZMod 2) :
    g ∈ exFourSubgroup ↔ g = ![0, 0, 0] ∨ g = ![0, 0, 1] := by
  constructor
  · rintro ⟨n, rfl⟩
    have hn : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hn with h0 | h1
    · left
      ext i
      have h2 : (n : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).mpr (by omega)
      fin_cases i <;> simp [h2]
    · right
      ext i
      have h1' : (n : ZMod 2) = 1 := by
        rw [← Int.emod_add_mul_ediv n 2, h1, Int.cast_add, Int.cast_mul]
        simp [show (2 : ZMod 2) = 0 by decide]
      fin_cases i <;> simp [h1']
  · rintro (rfl | rfl)
    · convert exFourSubgroup.zero_mem
      ext i; fin_cases i <;> simp
    · exact AddSubgroup.mem_zmultiples _

/-- Cardinality of `Fin 3 → ZMod 2` is `8`. -/
theorem zmodTwoThree_card : Fintype.card (Fin 3 → ZMod 2) = 8 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  norm_num

/-- Cardinality of `AddSubgroup.zmultiples (![0, 0, 1] : Fin 3 → ZMod 2)` is `2`. -/
theorem zmodTwoThree_subgroup_card :
    Nat.card (AddSubgroup.zmultiples (![0, 0, 1] : Fin 3 → ZMod 2)) = 2 := by
  have hne : (![0, 0, 0] : Fin 3 → ZMod 2) ≠ ![0, 0, 1] := fun h ↦ by
    have h2 := congrFun h 2
    simp at h2
  let e : Fin 2 ≃ AddSubgroup.zmultiples (![0, 0, 1] : Fin 3 → ZMod 2) :=
    { toFun := fun
        | 0 => ⟨![0, 0, 0], (mem_exFourSubgroup_iff _).mpr (Or.inl rfl)⟩
        | 1 => ⟨![0, 0, 1], (mem_exFourSubgroup_iff _).mpr (Or.inr rfl)⟩
      invFun := fun g ↦ if g.1 = ![0, 0, 0] then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [hne.symm]
      right_inv := fun g ↦ by
        rcases (mem_exFourSubgroup_iff g.1).mp g.2 with hg | hg
        · ext i; simp [hg]
        · ext i; simp [hg, hne.symm] }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Index of `AddSubgroup.zmultiples (![0, 0, 1] : Fin 3 → ZMod 2)` in `Fin 3 → ZMod 2` is `4`. -/
theorem zmodTwoThree_subgroup_index :
    (AddSubgroup.zmultiples (![0, 0, 1] : Fin 3 → ZMod 2)).index = 4 := by
  have hmul := AddSubgroup.index_mul_card (AddSubgroup.zmultiples (![0, 0, 1] : Fin 3 → ZMod 2))
  rw [zmodTwoThree_subgroup_card, Nat.card_eq_fintype_card, zmodTwoThree_card] at hmul
  omega

/-- Fourier scaling constant $|S| \cdot q^{(4 - 2) / 2}$ equals `16` for
`G = Fin 3 → ZMod 2`, `S = AddSubgroup.zmultiples ![0, 0, 1]`, and `k = 4`. -/
theorem exFour_fourierScale :
    (Nat.card (AddSubgroup.zmultiples (![0, 0, 1] : Fin 3 → ZMod 2)) : ℝ) *
        ((2 : ℝ) ^ 3) ^ (((4 : ℝ) - 2) / 2) = 16 := by
  rw [zmodTwoThree_subgroup_card]
  norm_num

/-- Walsh–Hadamard polynomial reduction for `G = Fin 3 → ZMod 2`,
`S = AddSubgroup.zmultiples ![0, 0, 1]`, and `k = 4`:
`rectLinearSubst Qᵀ ((kCay G S 4).poly ℝ) = C 16 * (kCayFourier G S 4).poly ℝ`. -/
theorem exFour_walshHadamard_poly :
    MvPolynomial.rectLinearSubst
        (Matrix.blockDiagUniform 4 (AddChar.walshHadamardMatrixReindex 3))ᵀ
        (poly ℝ (kCay (Fin 3 → ZMod 2) (AddSubgroup.zmultiples ![0, 0, 1]) 4)) =
      MvPolynomial.C (16 : ℝ) *
        poly ℝ (kCayFourier (Fin 3 → ZMod 2) (AddSubgroup.zmultiples ![0, 0, 1]) 4) := by
  have h := linearSubst_poly_kCay_walshHadamard
    (AddSubgroup.zmultiples (![0, 0, 1] : Fin 3 → ZMod 2)) (k := 4) (by omega)
  simp only [Nat.cast_ofNat] at h
  rw [exFour_fourierScale] at h
  exact h

private lemma exFour_rootOfUnitySums_two_eq {s : ℕ} (hs1 : 1 ≤ s) (hs4 : s ≤ 4) :
    ∀ ζ ∈ AddChar.rootOfUnitySums 2 s,
      ζ = 1 ∨ ζ = -1 ∨ ζ = 2 ∨ ζ = -2 ∨ ζ = 3 ∨ ζ = -3 ∨ ζ = 4 ∨ ζ = -4 := by
  rintro ζ hζ
  obtain ⟨ω, hω, rfl, hζ_ne⟩ := AddChar.mem_rootOfUnitySums_iff.mp hζ
  let negCount : ℕ := (Finset.univ.filter fun i : Fin s ↦ ω i = -1).card
  have hω_pm : ∀ i : Fin s, ω i = 1 ∨ ω i = -1 := fun i ↦ sq_eq_one_iff.mp (hω i)
  have hsum : ∑ i : Fin s, ω i = ((s : ℂ) - 2 * (negCount : ℂ)) := by
    have hsplit : ∑ i : Fin s, ω i =
        ∑ i : Fin s, (1 + if ω i = -1 then (-2 : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases hω_pm i with h1 | hm1
      · simp [h1]; norm_num
      · simp [hm1]; norm_num
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    change (s : ℂ) + (negCount : ℂ) * (-2) = (s : ℂ) - 2 * (negCount : ℂ)
    ring
  have hle : negCount ≤ s := by
    simpa [negCount] using (Finset.card_filter_le (Finset.univ : Finset (Fin s)) fun i ↦ ω i = -1)
  have hne : ((s : ℤ) - 2 * (negCount : ℤ)) ≠ 0 := by
    intro hz
    apply hζ_ne
    rw [hsum]
    exact_mod_cast hz
  have hbound :
      (s : ℤ) - 2 * (negCount : ℤ) = 1 ∨ (s : ℤ) - 2 * (negCount : ℤ) = -1 ∨
      (s : ℤ) - 2 * (negCount : ℤ) = 2 ∨ (s : ℤ) - 2 * (negCount : ℤ) = -2 ∨
      (s : ℤ) - 2 * (negCount : ℤ) = 3 ∨ (s : ℤ) - 2 * (negCount : ℤ) = -3 ∨
      (s : ℤ) - 2 * (negCount : ℤ) = 4 ∨ (s : ℤ) - 2 * (negCount : ℤ) = -4 := by
    omega
  rw [hsum]
  rcases hbound with h | h | h | h | h | h | h | h <;>
    [left; right; right; right; right; right; right; right]
  · exact_mod_cast h
  · left; exact_mod_cast h
  · right; left; exact_mod_cast h
  · right; right; left; exact_mod_cast h
  · right; right; right; left; exact_mod_cast h
  · right; right; right; right; left; exact_mod_cast h
  · right; right; right; right; right; left; exact_mod_cast h
  · right; right; right; right; right; right; exact_mod_cast h

/-- For `k - 2 = 2` and `1 ≤ s ≤ 4`, the union of nonzero sums of square roots of unity is
`{1, -1, 2, -2, 3, -3, 4, -4}`. -/
theorem exFour_iUnion_rootOfUnitySums :
    (⋃ s ∈ Finset.Icc 1 4, AddChar.rootOfUnitySums 2 s) =
      ({(1 : ℂ), -1, 2, -2, 3, -3, 4, -4} : Set ℂ) := by
  ext ζ
  simp only [Set.mem_iUnion, Finset.mem_Icc, exists_prop, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨s, ⟨hs1, hs4⟩, hζ⟩
    exact exFour_rootOfUnitySums_two_eq hs1 hs4 ζ hζ
  · have mk_const : ∀ (s : ℕ) (c : ℂ) (hc : c = 1 ∨ c = -1) (hne : (s : ℂ) * c ≠ 0),
        ((s : ℂ) * c) ∈ AddChar.rootOfUnitySums 2 s := fun s c hc hne ↦ by
      refine AddChar.mem_rootOfUnitySums_iff.mpr
        ⟨fun _ ↦ c, fun _ ↦ by rcases hc with rfl | rfl <;> norm_num, ?_, hne⟩
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · refine ⟨1, ⟨by omega, by omega⟩, ?_⟩
      simpa using mk_const 1 1 (Or.inl rfl) (by norm_num)
    · refine ⟨1, ⟨by omega, by omega⟩, ?_⟩
      simpa using mk_const 1 (-1) (Or.inr rfl) (by norm_num)
    · refine ⟨2, ⟨by omega, by omega⟩, ?_⟩
      simpa using mk_const 2 1 (Or.inl rfl) (by norm_num)
    · refine ⟨2, ⟨by omega, by omega⟩, ?_⟩
      simpa using mk_const 2 (-1) (Or.inr rfl) (by norm_num)
    · refine ⟨3, ⟨by omega, by omega⟩, ?_⟩
      simpa using mk_const 3 1 (Or.inl rfl) (by norm_num)
    · refine ⟨3, ⟨by omega, by omega⟩, ?_⟩
      simpa using mk_const 3 (-1) (Or.inr rfl) (by norm_num)
    · refine ⟨4, ⟨by omega, by omega⟩, ?_⟩
      simpa using mk_const 4 1 (Or.inl rfl) (by norm_num)
    · refine ⟨4, ⟨by omega, by omega⟩, ?_⟩
      simpa using mk_const 4 (-1) (Or.inr rfl) (by norm_num)

/-- **Explicit complex E-spectrum on $\mathbb{Z}_2^3$ (`k = 4`)**:
$$\mathrm{Spec}_E(\mathcal{A}_K) = \{0, 4, -4, 2, -2, 4/3, -4/3, 1, -1\}.$$ -/
theorem exFour_specE :
    Hypermatrix.specE
        ((kCay (Fin 3 → ZMod 2) (AddSubgroup.zmultiples ![0, 0, 1]) 4).adjTensor 4).toComplex =
      {(0 : ℂ), 4, -4, 2, -2, 4 / 3, -(4 / 3), 1, -1} := by
  have hspec := specE_adjTensor_kCay_pi_zmod_two
    (AddSubgroup.zmultiples (![0, 0, 1] : Fin 3 → ZMod 2)) (k := 4) (by omega)
  simp only [Nat.cast_ofNat] at hspec
  rw [zmodTwoThree_subgroup_index, exFour_fourierScale] at hspec
  have hexp : (-((4 : ℤ) - 2)) = (-2 : ℤ) := rfl
  have hmem_iUnion (ζ : ℂ) :
      (∃ s : ℕ, (1 ≤ s ∧ s ≤ 4) ∧ ζ ∈ AddChar.rootOfUnitySums 2 s) ↔
        ζ ∈ ({(1 : ℂ), -1, 2, -2, 3, -3, 4, -4} : Set ℂ) := by
    have hEq := Set.ext_iff.mp exFour_iUnion_rootOfUnitySums ζ
    simpa only [Set.mem_iUnion, Finset.mem_Icc, exists_prop] using hEq
  have hlam_eq (ζ : ℂ) (hζ : ζ ≠ 0) :
      ((16 : ℝ) : ℂ) ^ 2 * ((4 : ℂ) * ζ) ^ (-((4 : ℤ) - 2)) = (16 : ℂ) / ζ ^ 2 := by
    rw [hexp, Complex.ofReal_ofNat, zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,
      zpow_natCast, mul_pow]
    field_simp [hζ]
    ring
  rw [hspec]
  ext lam
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_Icc,
    Set.mem_ofPred_eq, Set.mem_insert_iff, exists_prop]
  constructor
  · rintro (rfl | ⟨s, ⟨hs1, hs4⟩, ζ, hζ, hsq⟩)
    · exact Or.inl rfl
    · obtain ⟨_, _, _, hζ_ne⟩ := AddChar.mem_rootOfUnitySums_iff.mp hζ
      rw [hlam_eq ζ hζ_ne] at hsq
      have hζ_mem := (hmem_iUnion ζ).mp ⟨s, ⟨hs1, hs4⟩, hζ⟩
      rcases hζ_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · have hsq4 : lam ^ 2 = (4 : ℂ) ^ 2 := by rw [hsq]; norm_num
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq4 with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · have hsq4 : lam ^ 2 = (4 : ℂ) ^ 2 := by rw [hsq]; norm_num
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq4 with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · have hsq2 : lam ^ 2 = (2 : ℂ) ^ 2 := by rw [hsq]; norm_num
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq2 with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · have hsq2 : lam ^ 2 = (2 : ℂ) ^ 2 := by rw [hsq]; norm_num
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq2 with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · have hsq43 : lam ^ 2 = (4 / 3 : ℂ) ^ 2 := by rw [hsq]; norm_num
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq43 with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · have hsq43 : lam ^ 2 = (4 / 3 : ℂ) ^ 2 := by rw [hsq]; norm_num
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq43 with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · have hsq1 : lam ^ 2 = (1 : ℂ) ^ 2 := by rw [hsq]; norm_num
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq1 with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
      · have hsq1 : lam ^ 2 = (1 : ℂ) ^ 2 := by rw [hsq]; norm_num
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq1 with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
  · have mk_of_zeta : ∀ (ζ : ℂ),
        ζ ∈ ({(1 : ℂ), -1, 2, -2, 3, -3, 4, -4} : Set ℂ) → ζ ≠ 0 →
        lam ^ 2 = (16 : ℂ) / ζ ^ 2 →
        ∃ s, (1 ≤ s ∧ s ≤ 4) ∧ ∃ ζ' ∈ AddChar.rootOfUnitySums (4 - 2) s,
          lam ^ 2 = ((16 : ℝ) : ℂ) ^ 2 * ((4 : ℂ) * ζ') ^ (-((4 : ℤ) - 2)) := by
      intro ζ hζ hζ_ne hsq
      obtain ⟨s, ⟨hs1, hs4⟩, hζ'⟩ := (hmem_iUnion ζ).mpr hζ
      exact ⟨s, ⟨hs1, hs4⟩, ζ, hζ', by rw [hlam_eq ζ hζ_ne, hsq]⟩
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr (mk_of_zeta 1 (by simp) (by norm_num) (by norm_num))
    · exact Or.inr (mk_of_zeta 1 (by simp) (by norm_num) (by norm_num))
    · exact Or.inr (mk_of_zeta 2 (by simp) (by norm_num) (by norm_num))
    · exact Or.inr (mk_of_zeta 2 (by simp) (by norm_num) (by norm_num))
    · exact Or.inr (mk_of_zeta 3 (by simp) (by norm_num) (by norm_num))
    · exact Or.inr (mk_of_zeta 3 (by simp) (by norm_num) (by norm_num))
    · exact Or.inr (mk_of_zeta 4 (by simp) (by norm_num) (by norm_num))
    · exact Or.inr (mk_of_zeta 4 (by simp) (by norm_num) (by norm_num))

/-- **Explicit real Z-spectrum on $\mathbb{Z}_2^3$ (`k = 4`)**:
$$\mathrm{Spec}_Z(\mathcal{A}_K) = \{0, 4, -4, 2, -2, 4/3, -4/3, 1, -1\}.$$ -/
theorem exFour_specZ :
    Hypermatrix.specZ ((kCay (Fin 3 → ZMod 2) (AddSubgroup.zmultiples ![0, 0, 1]) 4).adjTensor 4) =
      {(0 : ℝ), 4, -4, 2, -2, 4 / 3, -(4 / 3), 1, -1} := by
  have hspec := specZ_adjTensor_kCay_pi_zmod_two
    (AddSubgroup.zmultiples (![0, 0, 1] : Fin 3 → ZMod 2)) (k := 4) (by omega)
  simp only [Nat.cast_ofNat] at hspec
  rw [zmodTwoThree_subgroup_index, exFour_fourierScale] at hspec
  have hterm : ∀ s : ℕ, 1 ≤ s → s ≤ 4 →
      16 * ((s * 4 : ℕ) : ℝ) ^ (-(((4 : ℝ) - 2) / 2)) = 4 / (s : ℝ) := by
    intro s hs1 hs4
    have hexp : (-(((4 : ℝ) - 2) / 2)) = (-1 : ℝ) := by norm_num
    have hpos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hexp, Real.rpow_neg_one]
    push_cast
    field_simp [hpos.ne']
    norm_num
  rw [hspec]
  ext lam
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Finset.mem_Icc,
    Set.mem_insert_iff, exists_prop]
  constructor
  · rintro (rfl | ⟨s, ⟨hs1, hs4⟩, hlam⟩)
    · exact Or.inl rfl
    · rw [hterm s hs1 hs4] at hlam
      have hs_cases : s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
      rcases hs_cases with rfl | rfl | rfl | rfl <;>
        rcases hlam with rfl | rfl <;> simp <;> norm_num
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · refine Or.inr ⟨1, ⟨by omega, by omega⟩, Or.inl ?_⟩
      rw [hterm 1 (by omega) (by omega)]; norm_num
    · refine Or.inr ⟨1, ⟨by omega, by omega⟩, Or.inr ?_⟩
      rw [hterm 1 (by omega) (by omega)]; norm_num
    · refine Or.inr ⟨2, ⟨by omega, by omega⟩, Or.inl ?_⟩
      rw [hterm 2 (by omega) (by omega)]; norm_num
    · refine Or.inr ⟨2, ⟨by omega, by omega⟩, Or.inr ?_⟩
      rw [hterm 2 (by omega) (by omega)]; norm_num
    · refine Or.inr ⟨3, ⟨by omega, by omega⟩, Or.inl ?_⟩
      rw [hterm 3 (by omega) (by omega)]; norm_num
    · refine Or.inr ⟨3, ⟨by omega, by omega⟩, Or.inr ?_⟩
      rw [hterm 3 (by omega) (by omega)]; norm_num
    · refine Or.inr ⟨4, ⟨by omega, by omega⟩, Or.inl ?_⟩
      rw [hterm 4 (by omega) (by omega)]; norm_num
    · refine Or.inr ⟨4, ⟨by omega, by omega⟩, Or.inr ?_⟩
      rw [hterm 4 (by omega) (by omega)]; norm_num

end ZModTwoCubeExample

end Hypergraph

end Papers.arxiv_2610_28177
