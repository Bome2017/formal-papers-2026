module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin T. Luu, "Weyl orbit particles",
   arXiv:2606.23887, https://arxiv.org/abs/2606.23887, DOI:
   https://doi.org/10.1088/1751-8121/ae02cd. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23887.TypeDLambda2Pairings

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Type-$D_{2n}$ Weyl-Orbit Mass Spectrum and Figure 1 Verification

This module proves the angle-index bijections for `etaAngleIdx` and `nuAngleIdx`, computes the exact
Weyl-orbit value multisets and multiplicities for `typeDLambda1` ($D_{2n}(a_{n-1})_{\mathbf{I}}$)
and `typeDLambda2` ($D_{2n}(a_{n-1})_{\mathbf{II}}$), transports Theorem `\ref{type-D-theorem}` to
every Weyl conjugate $\sigma' = \mu \sigma \mu^{-1}$ on the intrinsic orbit quotient, and verifies
all 26 normalized coordinates of $D_{14}(a_6)_{\mathbf{I}}$ in Figure 1
(`JPA-Toda-mathematics-revised.tex:77-90,421-423,505-576,585-637`).

## Main declarations

* `Papers.arxiv_2606_23887.image_etaAngleIdx_Icc`,
  `Papers.arxiv_2606_23887.image_nuAngleIdx_Icc`: bijectivity of `etaAngleIdx` on $[1, n - 1]$
  and `nuAngleIdx` from $[1, n - 2]$ onto $[2, n - 1]$.
* `Papers.arxiv_2606_23887.typeDOrbitSpectrum`,
  `Papers.arxiv_2606_23887.weylOrbitQuotientSpectrum`: Weyl-orbit value multisets on the $4n - 2$
  representatives and on the intrinsic $\langle \sigma' \rangle$-orbit quotient.
* `Papers.arxiv_2606_23887.typeDOrbitSpectrum_typeDLambda1`,
  `Papers.arxiv_2606_23887.typeDOrbitSpectrum_typeDLambda1_count_sin`: full spectrum
  $\{0, \sin(m\pi / (2n)) \times \mathbf{4}, 1\}$ of $D_{2n}(a_{n-1})_{\mathbf{I}}$.
* `Papers.arxiv_2606_23887.typeDOrbitSpectrum_typeDLambda2`: exact corrected spectrum of
  $D_{2n}(a_{n-1})_{\mathbf{II}}$ (`Errata.lean` disproves constant `1`).
* `Papers.arxiv_2606_23887.typeDSigmaLambdaBasis`,
  `Papers.arxiv_2606_23887.typeDSigmaConjBasis`,
  `Papers.arxiv_2606_23887.typeD_conjugate_spectrum`: conjugate-invariant statement of Theorem
  `\ref{type-D-theorem}` for every $\sigma' = \mu \sigma \mu^{-1}$.
* `Papers.arxiv_2606_23887.fig1PlottedValue`,
  `Papers.arxiv_2606_23887.fig1_normalized_spectrum_match`: verification of all 26 normalized
  $D_{14}(a_6)_{\mathbf{I}}$ coordinates in Figure 1 within $10^{-5}$.

## Source correspondence

* `\label{type-D-theorem}` (`JPA-Toda-mathematics-revised.tex:77-90,421-423,505-576`):
  `typeDOrbitSpectrum_typeDLambda1`, `typeDOrbitSpectrum_typeDLambda2`,
  `typeDSigmaConjBasis`, `typeD_conjugate_spectrum`.
* Figure 1 (`JPA-Toda-mathematics-revised.tex:585-637`):
  `sin_pi_div_14_cubic`, `sin_pi_div_14_tight`, `fig1_normalized_spectrum_match`.

## Formalization Notes

* At `JPA-Toda-mathematics-revised.tex:87,560-576`, $D_{2n}(a_{n-1})_{\mathbf{II}}$ is claimed to
  have constant orbit value $1 \times \mathbf{(4n-2)}$. The actual spectrum on `typeDLambda2`
  carries $0$ with multiplicity $n - 1$, $1$ with multiplicity $2n + [3 \mid n]$, and
  $2\sin(m\pi / (2n))$ ($3m \neq n$) with multiplicity $1$, and `Errata.lean` proves no
  eigenvector in the $e^{i\pi / n}$-eigenspace has constant nonzero orbit value.
-/

@[expose] public section

namespace Papers.arxiv_2606_23887

open Complex RootPairing TauCeti TauCeti.DynkinType

/-! ### 1. Angle-Index Bijections and Sine Monotonicity -/

section AngleBijections

theorem etaAngleIdx_mem_Icc {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n - 1) :
    1 ≤ etaAngleIdx n k ∧ etaAngleIdx n k ≤ n - 1 := by
  rw [etaAngleIdx_def]; split_ifs <;> omega

theorem etaAngleIdx_injOn (n : ℕ) :
    Set.InjOn (etaAngleIdx n) (Finset.Icc 1 (n - 1)) := by
  intro a ha b hb hab
  simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
  rw [etaAngleIdx_def, etaAngleIdx_def] at hab
  split_ifs at hab <;> omega

/-- `etaAngleIdx n` maps `Finset.Icc 1 (n - 1)` bijectively onto itself
(`JPA-Toda-mathematics-revised.tex:514-521`). -/
theorem image_etaAngleIdx_Icc (n : ℕ) :
    (Finset.Icc 1 (n - 1)).image (etaAngleIdx n) = Finset.Icc 1 (n - 1) := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro m hm
    rw [Finset.mem_image] at hm
    obtain ⟨k, hk, rfl⟩ := hm
    rw [Finset.mem_Icc] at hk ⊢
    exact etaAngleIdx_mem_Icc hk.1 hk.2
  · rw [Finset.card_image_of_injOn (etaAngleIdx_injOn n)]

theorem nuAngleIdx_mem_Icc {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2) :
    2 ≤ nuAngleIdx n k ∧ nuAngleIdx n k ≤ n - 1 := by
  rw [nuAngleIdx_def]; split_ifs <;> omega

theorem nuAngleIdx_injOn (n : ℕ) :
    Set.InjOn (nuAngleIdx n) (Finset.Icc 1 (n - 2)) := by
  intro a ha b hb hab
  simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
  rw [nuAngleIdx_def, nuAngleIdx_def] at hab
  split_ifs at hab <;> omega

/-- `nuAngleIdx n` maps `Finset.Icc 1 (n - 2)` bijectively onto `Finset.Icc 2 (n - 1)`
(`JPA-Toda-mathematics-revised.tex:538-550`). -/
theorem image_nuAngleIdx_Icc (n : ℕ) (hn : 2 ≤ n) :
    (Finset.Icc 1 (n - 2)).image (nuAngleIdx n) = Finset.Icc 2 (n - 1) := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro m hm
    rw [Finset.mem_image] at hm
    obtain ⟨k, hk, rfl⟩ := hm
    rw [Finset.mem_Icc] at hk ⊢
    exact nuAngleIdx_mem_Icc hk.1 hk.2
  · rw [Finset.card_image_of_injOn (nuAngleIdx_injOn n), Nat.card_Icc, Nat.card_Icc]
    omega

theorem sin_orbit_mem_Icc {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n) :
    (m : ℝ) * Real.pi / (2 * n) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  refine ⟨by linarith [Real.pi_pos, show (0 : ℝ) ≤ m * Real.pi / (2 * n) by positivity], ?_⟩
  have hpos : (0 : ℝ) < 2 * n := by positivity
  rw [div_le_div_iff₀ hpos two_pos]
  have hmR : (m : ℝ) ≤ n := Nat.cast_le.mpr hm
  nlinarith [Real.pi_pos]

theorem sin_orbit_strictMonoOn (n : ℕ) (hn : 2 ≤ n) :
    StrictMonoOn (fun m : ℕ ↦ Real.sin ((m : ℝ) * Real.pi / (2 * n)))
      (Finset.Icc 1 (n - 1)) := by
  intro a ha b hb hab
  simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
  refine Real.strictMonoOn_sin (sin_orbit_mem_Icc hn (by omega))
    (sin_orbit_mem_Icc hn (by omega)) ?_
  have hpos : (0 : ℝ) < 2 * n := by positivity
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) Real.pi_pos) hpos

theorem sin_orbit_pos {n m : ℕ} (hn : 2 ≤ n) (hm1 : 1 ≤ m) (hm2 : m ≤ n - 1) :
    0 < Real.sin ((m : ℝ) * Real.pi / (2 * n)) := by
  have h0 := Real.strictMonoOn_sin (sin_orbit_mem_Icc hn (by omega : 0 ≤ n))
    (sin_orbit_mem_Icc hn (by omega : m ≤ n))
    (by
      rw [Nat.cast_zero, zero_mul, zero_div]
      have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      positivity)
  simpa using h0

theorem sin_orbit_lt_one {n m : ℕ} (hn : 2 ≤ n) (hm2 : m ≤ n - 1) :
    Real.sin ((m : ℝ) * Real.pi / (2 * n)) < 1 := by
  have hn1 := Real.strictMonoOn_sin (sin_orbit_mem_Icc hn (by omega : m ≤ n))
    (sin_orbit_mem_Icc hn le_rfl)
    (by
      have hpos : (0 : ℝ) < 2 * n := by positivity
      exact div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (by omega : m < n)) Real.pi_pos) hpos)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hpi : (n : ℝ) * Real.pi / (2 * n) = Real.pi / 2 := by field_simp
  rw [hpi, Real.sin_pi_div_two] at hn1
  exact hn1

theorem two_mul_sin_orbit_eq_one_iff {n m : ℕ} (hn : 2 ≤ n) (hm1 : 1 ≤ m) (hm2 : m ≤ n - 1) :
    2 * Real.sin ((m : ℝ) * Real.pi / (2 * n)) = 1 ↔ 3 * m = n := by
  have hpi6 : Real.pi / 6 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  constructor
  · intro h
    have hs : Real.sin ((m : ℝ) * Real.pi / (2 * n)) = Real.sin (Real.pi / 6) := by
      rw [Real.sin_pi_div_six]; linarith
    have heq := Real.injOn_sin (sin_orbit_mem_Icc hn (by omega)) hpi6 hs
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hR : (3 * m : ℝ) = n := by
      have hmul : 6 * ((m : ℝ) * Real.pi) = (m : ℝ) * Real.pi / (2 * n) * (12 * n) := by
        field_simp; norm_num
      have hmul' : (6 * (m : ℝ)) * Real.pi = (2 * n) * Real.pi := by
        calc (6 * (m : ℝ)) * Real.pi = 6 * ((m : ℝ) * Real.pi) := by ring
          _ = (Real.pi / 6) * (12 * n) := by rw [hmul, heq]
          _ = (2 * n) * Real.pi := by ring
      have h6 : 6 * (m : ℝ) = 2 * n := mul_right_cancel₀ Real.pi_ne_zero hmul'
      linarith
    exact_mod_cast hR
  · intro h3
    have harg : (m : ℝ) * Real.pi / (2 * n) = Real.pi / 6 := by
      have hn3 : (n : ℝ) = 3 * m := by exact_mod_cast h3.symm
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hn3]; field_simp; ring
    rw [harg, Real.sin_pi_div_six]; norm_num

end AngleBijections

/-! ### 2. Spectrum Multisets on Explicit Representatives and Orbit Quotients -/

section SpectrumMultisets

/-- Canonical multiset of `sin(m \pi / (2n))` for `1 \le m \le n - 1`. -/
noncomputable def typeDSinMultiset (n : ℕ) : Multiset ℝ :=
  (Finset.Icc 1 (n - 1)).val.map fun m : ℕ ↦ Real.sin ((m : ℝ) * Real.pi / (2 * n))

/-- Canonical multiset of `2 sin(m \pi / (2n))` for `1 \le m \le n - 1`. -/
noncomputable def typeDTwoSinMultiset (n : ℕ) : Multiset ℝ :=
  (Finset.Icc 1 (n - 1)).val.map fun m : ℕ ↦ 2 * Real.sin ((m : ℝ) * Real.pi / (2 * n))

theorem typeDSinMultiset_nodup (n : ℕ) (hn : 2 ≤ n) : (typeDSinMultiset n).Nodup :=
  (Finset.Icc 1 (n - 1)).nodup.map_on (sin_orbit_strictMonoOn n hn).injOn

theorem typeDTwoSinMultiset_nodup (n : ℕ) (hn : 2 ≤ n) : (typeDTwoSinMultiset n).Nodup := by
  refine (Finset.Icc 1 (n - 1)).nodup.map_on ?_
  intro a ha b hb hab
  exact (sin_orbit_strictMonoOn n hn).injOn ha hb (by linarith)

theorem zero_notMem_typeDSinMultiset (n : ℕ) (hn : 2 ≤ n) :
    (0 : ℝ) ∉ typeDSinMultiset n := by
  intro h
  rw [typeDSinMultiset, Multiset.mem_map] at h
  obtain ⟨m, hm, hm0⟩ := h
  rw [Finset.mem_val, Finset.mem_Icc] at hm
  exact (sin_orbit_pos hn hm.1 hm.2).ne' hm0

theorem one_notMem_typeDSinMultiset (n : ℕ) (hn : 2 ≤ n) :
    (1 : ℝ) ∉ typeDSinMultiset n := by
  intro h
  rw [typeDSinMultiset, Multiset.mem_map] at h
  obtain ⟨m, hm, hm1⟩ := h
  rw [Finset.mem_val, Finset.mem_Icc] at hm
  exact (sin_orbit_lt_one hn hm.2).ne hm1

theorem zero_notMem_typeDTwoSinMultiset (n : ℕ) (hn : 2 ≤ n) :
    (0 : ℝ) ∉ typeDTwoSinMultiset n := by
  intro h
  rw [typeDTwoSinMultiset, Multiset.mem_map] at h
  obtain ⟨m, hm, hm0⟩ := h
  rw [Finset.mem_val, Finset.mem_Icc] at hm
  exact (mul_pos zero_lt_two (sin_orbit_pos hn hm.1 hm.2)).ne' hm0

theorem one_mem_typeDTwoSinMultiset_iff (n : ℕ) (hn : 2 ≤ n) :
    (1 : ℝ) ∈ typeDTwoSinMultiset n ↔ 3 ∣ n := by
  rw [typeDTwoSinMultiset, Multiset.mem_map]
  constructor
  · rintro ⟨m, hm, hm1⟩
    rw [Finset.mem_val, Finset.mem_Icc] at hm
    exact ⟨m, ((two_mul_sin_orbit_eq_one_iff hn hm.1 hm.2).mp hm1).symm⟩
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_, (two_mul_sin_orbit_eq_one_iff hn (by omega) (by omega)).mpr rfl⟩
    rw [Finset.mem_val, Finset.mem_Icc]; omega

/-- Multiset of Weyl-orbit values of `lam` across all `4 * n - 2` explicit representatives
`typeDOrbitRep n hn`. -/
noncomputable def typeDOrbitSpectrum (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm)
    (lam : Fin (DynkinType.D (2 * n)).rank → ℂ) : Multiset ℝ :=
  (Finset.univ : Finset (Fin (4 * n - 2))).val.map fun j ↦
    weylOrbitValue B lam (typeDOrbitRep n hn j)

/-- Intrinsic multiset of Weyl-orbit values across all cyclic `⟨σ'⟩`-orbits on roots of a root
system `P`, well-defined whenever `lam` is an eigenvector of `σ'` with unit-norm eigenvalue. -/
noncomputable def weylOrbitQuotientSpectrum {ι M N : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {P : RootPairing ι ℂ M N} (B : P.InvariantForm) [Finite ι]
    (σ' : P.weylGroup) {μ : ℂ} (hμ : ‖μ‖ = 1) {lam : M}
    (hlam : P.weylGroupRootRep σ' lam = μ • lam) : Multiset ℝ := by
  classical
  let G := Subgroup.zpowers σ'
  let _instQ : Fintype (Quotient (MulAction.orbitRel G ι)) := Fintype.ofFinite _
  let val : Quotient (MulAction.orbitRel G ι) → ℝ :=
    Quotient.lift (weylOrbitValue B lam) fun a b h ↦ by
      change MulAction.orbitRel G ι a b at h
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h
      obtain ⟨⟨g, hg⟩, rfl⟩ := h
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      change weylOrbitValue B lam (P.weylGroupToPerm (σ' ^ k) b) = weylOrbitValue B lam b
      exact weylOrbitValue_zpow_weylGroupToPerm B hμ hlam k b
  exact Finset.univ.val.map val

theorem weylOrbitValue_mem_weylOrbitQuotientSpectrum {ι M N : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {P : RootPairing ι ℂ M N} (B : P.InvariantForm) [Finite ι]
    (σ' : P.weylGroup) {μ : ℂ} (hμ : ‖μ‖ = 1) {lam : M}
    (hlam : P.weylGroupRootRep σ' lam = μ • lam) (r : ι) :
    weylOrbitValue B lam r ∈ weylOrbitQuotientSpectrum B σ' hμ hlam := by
  classical
  dsimp only [weylOrbitQuotientSpectrum]
  rw [Multiset.mem_map]
  let G := Subgroup.zpowers σ'
  let _instQ : Fintype (Quotient (MulAction.orbitRel G ι)) := Fintype.ofFinite _
  exact ⟨Quotient.mk'' r, Finset.mem_val.mpr (@Finset.mem_univ _ _instQ _), rfl⟩

theorem typeDOrbitQuotientSpectrum_eq (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) {μ : ℂ} (hμ : ‖μ‖ = 1)
    {lam : Fin (DynkinType.D (2 * n)).rank → ℂ}
    (hlam : (typeDRootSystem n hn).weylGroupRootRep (typeDSigma n hn) lam = μ • lam) :
    weylOrbitQuotientSpectrum B (typeDSigma n hn) hμ hlam =
      typeDOrbitSpectrum n hn B lam := by
  classical
  dsimp only [weylOrbitQuotientSpectrum, typeDOrbitSpectrum]
  let G := Subgroup.zpowers (typeDSigma n hn)
  let _instQ : Fintype (Quotient (MulAction.orbitRel G (Fin (DynkinType.D (2 * n)).numRoots))) :=
    Fintype.ofFinite _
  have hu : (Finset.univ : Finset (Fin (4 * n - 2))).map
      (typeDOrbitRepEquivQuotient n hn).toEmbedding = Finset.univ := by
    ext q
    simp only [Finset.mem_map_equiv, Finset.mem_univ]
  have hveq : (Finset.univ : Finset (Quotient (MulAction.orbitRel G
      (Fin (DynkinType.D (2 * n)).numRoots)))).val =
      (Finset.univ : Finset (Fin (4 * n - 2))).val.map (typeDOrbitRepEquivQuotient n hn) := by
    conv_lhs => rw [← hu, Finset.map_val]
    rfl
  rw [hveq, Multiset.map_map]
  rfl

theorem weylOrbitQuotientSpectrum_conj {ι M N : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {P : RootPairing ι ℂ M N} (B : P.InvariantForm) [Finite ι]
    (u τ : P.weylGroup) {μ : ℂ} (hμ : ‖μ‖ = 1) {lam : M}
    (hlam : P.weylGroupRootRep τ lam = μ • lam)
    (hconj : P.weylGroupRootRep (u * τ * u⁻¹) (u • lam) = μ • (u • lam)) :
    weylOrbitQuotientSpectrum B (u * τ * u⁻¹) hμ hconj =
      weylOrbitQuotientSpectrum B τ hμ hlam := by
  classical
  dsimp only [weylOrbitQuotientSpectrum]
  let G₁ := Subgroup.zpowers τ
  let G₂ := Subgroup.zpowers (u * τ * u⁻¹)
  let _instQ₁ : Fintype (Quotient (MulAction.orbitRel G₁ ι)) := Fintype.ofFinite _
  let _instQ₂ : Fintype (Quotient (MulAction.orbitRel G₂ ι)) := Fintype.ofFinite _
  let qMap : Quotient (MulAction.orbitRel G₁ ι) → Quotient (MulAction.orbitRel G₂ ι) :=
    Quotient.lift (fun r ↦ Quotient.mk'' (P.weylGroupToPerm u r)) fun a b h ↦ by
      change MulAction.orbitRel G₁ ι a b at h
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h
      obtain ⟨⟨g, hg⟩, rfl⟩ := h
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      refine Quotient.sound ?_
      change MulAction.orbitRel G₂ ι _ _
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      refine ⟨⟨(u * τ * u⁻¹) ^ k, Subgroup.zpow_mem_zpowers _ k⟩, ?_⟩
      change P.weylGroupToPerm ((u * τ * u⁻¹) ^ k) (P.weylGroupToPerm u b) =
        P.weylGroupToPerm u (P.weylGroupToPerm (τ ^ k) b)
      rw [conj_zpow, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← map_mul, ← map_mul]
      simp [mul_assoc]
  let qInv : Quotient (MulAction.orbitRel G₂ ι) → Quotient (MulAction.orbitRel G₁ ι) :=
    Quotient.lift (fun r ↦ Quotient.mk'' (P.weylGroupToPerm u⁻¹ r)) fun a b h ↦ by
      change MulAction.orbitRel G₂ ι a b at h
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h
      obtain ⟨⟨g, hg⟩, rfl⟩ := h
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      refine Quotient.sound ?_
      change MulAction.orbitRel G₁ ι _ _
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      refine ⟨⟨τ ^ k, Subgroup.zpow_mem_zpowers τ k⟩, ?_⟩
      change P.weylGroupToPerm (τ ^ k) (P.weylGroupToPerm u⁻¹ b) =
        P.weylGroupToPerm u⁻¹ (P.weylGroupToPerm ((u * τ * u⁻¹) ^ k) b)
      rw [conj_zpow, ← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← map_mul, ← map_mul]
      simp [mul_assoc]
  let e : Quotient (MulAction.orbitRel G₁ ι) ≃ Quotient (MulAction.orbitRel G₂ ι) :=
    { toFun := qMap
      invFun := qInv
      left_inv := fun q ↦ Quotient.inductionOn q fun r ↦ by
        change Quotient.mk'' (P.weylGroupToPerm u⁻¹ (P.weylGroupToPerm u r)) = Quotient.mk'' r
        rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
      right_inv := fun q ↦ Quotient.inductionOn q fun r ↦ by
        change Quotient.mk'' (P.weylGroupToPerm u (P.weylGroupToPerm u⁻¹ r)) = Quotient.mk'' r
        rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply] }
  have hu : (Finset.univ : Finset (Quotient (MulAction.orbitRel G₁ ι))).map e.toEmbedding =
      Finset.univ := by
    ext q; simp only [Finset.mem_map_equiv, Finset.mem_univ]
  have hveq : (Finset.univ : Finset (Quotient (MulAction.orbitRel G₂ ι))).val =
      (Finset.univ : Finset (Quotient (MulAction.orbitRel G₁ ι))).val.map e := by
    conv_lhs => rw [← hu, Finset.map_val]
    rfl
  rw [hveq, Multiset.map_map]
  refine Multiset.map_congr rfl fun q _ ↦ ?_
  induction q using Quotient.inductionOn with
  | h r =>
    change weylOrbitValue B (u • lam) (P.weylGroupToPerm u r) = weylOrbitValue B lam r
    exact weylOrbitValue_conj B u lam r

private lemma univ_val_fin_four_mul_sub_two (n : ℕ) (hn : 2 ≤ n) :
    (Finset.univ : Finset (Fin (4 * n - 2))).val =
      (Finset.univ : Finset (Fin (n - 1))).val.map (fun k ↦ (⟨k.val, by omega⟩ : Fin (4 * n - 2))) +
      ({⟨n - 1, by omega⟩} : Multiset (Fin (4 * n - 2))) +
      (Finset.univ : Finset (Fin (n - 1))).val.map
        (fun k ↦ (⟨2 * n - 2 - k.val, by omega⟩ : Fin (4 * n - 2))) +
      ({⟨2 * n - 1, by omega⟩} : Multiset (Fin (4 * n - 2))) +
      (Finset.univ : Finset (Fin (n - 1))).val.map
        (fun k ↦ (⟨3 * n - 2 - k.val, by omega⟩ : Fin (4 * n - 2))) +
      ({⟨3 * n - 1, by omega⟩} : Multiset (Fin (4 * n - 2))) +
      (Finset.univ : Finset (Fin (n - 2))).val.map
        (fun k ↦ (⟨4 * n - 3 - k.val, by omega⟩ : Fin (4 * n - 2))) := by
  classical
  have hi1 : Function.Injective (fun k : Fin (n - 1) ↦ (⟨k.val, by omega⟩ : Fin (4 * n - 2))) :=
    fun a b h ↦ Fin.ext (by simpa [Fin.ext_iff] using h)
  have hi3 : Function.Injective
      (fun k : Fin (n - 1) ↦ (⟨2 * n - 2 - k.val, by omega⟩ : Fin (4 * n - 2))) :=
    fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  have hi5 : Function.Injective
      (fun k : Fin (n - 1) ↦ (⟨3 * n - 2 - k.val, by omega⟩ : Fin (4 * n - 2))) :=
    fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  have hi7 : Function.Injective
      (fun k : Fin (n - 2) ↦ (⟨4 * n - 3 - k.val, by omega⟩ : Fin (4 * n - 2))) :=
    fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
  refine Multiset.ext.mpr fun j ↦ ?_
  rw [Multiset.count_eq_of_nodup Finset.univ.nodup]
  simp only [Finset.mem_val, Finset.mem_univ, ↓reduceIte, Multiset.count_add,
    Multiset.count_singleton]
  rw [Multiset.count_eq_of_nodup (Finset.univ.nodup.map hi1),
    Multiset.count_eq_of_nodup (Finset.univ.nodup.map hi3),
    Multiset.count_eq_of_nodup (Finset.univ.nodup.map hi5),
    Multiset.count_eq_of_nodup (Finset.univ.nodup.map hi7)]
  have hm1 : j ∈ (Finset.univ : Finset (Fin (n - 1))).val.map
      (fun k ↦ (⟨k.val, by omega⟩ : Fin (4 * n - 2))) ↔ j.val < n - 1 := by
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, Fin.ext_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.isLt, fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩⟩
  have hm3 : j ∈ (Finset.univ : Finset (Fin (n - 1))).val.map
      (fun k ↦ (⟨2 * n - 2 - k.val, by omega⟩ : Fin (4 * n - 2))) ↔
      n ≤ j.val ∧ j.val < 2 * n - 1 := by
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, Fin.ext_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ by have := k.isLt; omega,
      fun hj ↦ ⟨⟨2 * n - 2 - j.val, by omega⟩, by dsimp; omega⟩⟩
  have hm5 : j ∈ (Finset.univ : Finset (Fin (n - 1))).val.map
      (fun k ↦ (⟨3 * n - 2 - k.val, by omega⟩ : Fin (4 * n - 2))) ↔
      2 * n ≤ j.val ∧ j.val < 3 * n - 1 := by
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, Fin.ext_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ by have := k.isLt; omega,
      fun hj ↦ ⟨⟨3 * n - 2 - j.val, by omega⟩, by dsimp; omega⟩⟩
  have hm7 : j ∈ (Finset.univ : Finset (Fin (n - 2))).val.map
      (fun k ↦ (⟨4 * n - 3 - k.val, by omega⟩ : Fin (4 * n - 2))) ↔
      3 * n ≤ j.val := by
    simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, Fin.ext_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ by have := k.isLt; omega,
      fun hj ↦ ⟨⟨4 * n - 3 - j.val, by omega⟩, by dsimp; omega⟩⟩
  simp only [hm1, hm3, hm5, hm7, Fin.ext_iff]
  split_ifs <;> omega

private lemma map_fin_sub_one_eq_Icc (n : ℕ) (f : ℕ → ℝ) :
    (Finset.univ : Finset (Fin (n - 1))).val.map (fun k ↦ f (k.val + 1)) =
      (Finset.Icc 1 (n - 1)).val.map f := by
  have he : Function.Injective (fun k : Fin (n - 1) ↦ k.val + 1) := by
    intro a b h; exact Fin.ext (by dsimp only at h; omega)
  have hs : (Finset.univ : Finset (Fin (n - 1))).map
      ⟨fun k ↦ k.val + 1, he⟩ = Finset.Icc 1 (n - 1) := by
    ext m
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk,
      Finset.mem_Icc]
    exact ⟨fun ⟨k, hk⟩ ↦ by have := k.isLt; omega,
      fun ⟨h1, h2⟩ ↦ ⟨⟨m - 1, by omega⟩, by dsimp only; omega⟩⟩
  rw [← hs, Finset.map_val, Multiset.map_map]
  rfl

private lemma map_eta_eq_Icc (n : ℕ) (f : ℕ → ℝ) :
    (Finset.univ : Finset (Fin (n - 1))).val.map (fun k ↦ f (etaAngleIdx n (k.val + 1))) =
      (Finset.Icc 1 (n - 1)).val.map f := by
  let g : Fin (n - 1) → Fin (n - 1) := fun k ↦
    ⟨etaAngleIdx n (k.val + 1) - 1, by
      have := k.isLt
      have h := (etaAngleIdx_mem_Icc (n := n) (k := k.val + 1) (by omega) (by omega)).2
      omega⟩
  have hg_inj : Function.Injective g := by
    intro a b h
    have ha_lt := a.isLt
    have hb_lt := b.isLt
    have h1 : etaAngleIdx n (a.val + 1) = etaAngleIdx n (b.val + 1) := by
      have ha := (etaAngleIdx_mem_Icc (n := n) (k := a.val + 1) (by omega) (by omega)).1
      have hb := (etaAngleIdx_mem_Icc (n := n) (k := b.val + 1) (by omega) (by omega)).1
      have hv := congrArg Fin.val h
      dsimp [g] at hv
      omega
    have ha_mem : a.val + 1 ∈ (Finset.Icc 1 (n - 1) : Set ℕ) := by simp
    have hb_mem : b.val + 1 ∈ (Finset.Icc 1 (n - 1) : Set ℕ) := by simp
    exact Fin.ext (by have := etaAngleIdx_injOn n ha_mem hb_mem h1; omega)
  have hbij := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩
  let e : Equiv.Perm (Fin (n - 1)) := Equiv.ofBijective g hbij
  have hu : (Finset.univ : Finset (Fin (n - 1))).map e.toEmbedding = Finset.univ := by
    ext x; simp only [Finset.mem_map_equiv, Finset.mem_univ]
  have heq : (Finset.univ : Finset (Fin (n - 1))).val.map (fun k ↦ f ((e k).val + 1)) =
      (Finset.univ : Finset (Fin (n - 1))).val.map (fun k ↦ f (k.val + 1)) := by
    conv_rhs => rw [← hu, Finset.map_val, Multiset.map_map]
    rfl
  rw [← map_fin_sub_one_eq_Icc, ← heq]
  refine Multiset.map_congr rfl fun k _ ↦ ?_
  have hk_lt := k.isLt
  have hk := (etaAngleIdx_mem_Icc (n := n) (k := k.val + 1) (by omega) (by omega)).1
  have hv : (e k).val + 1 = etaAngleIdx n (k.val + 1) := by
    change (g k).val + 1 = etaAngleIdx n (k.val + 1)
    dsimp [g]; omega
  rw [hv]

private lemma map_nu_eq_Icc (n : ℕ) (hn : 2 ≤ n) (f : ℕ → ℝ) :
    f 1 ::ₘ (Finset.univ : Finset (Fin (n - 2))).val.map
        (fun k ↦ f (nuAngleIdx n (k.val + 1))) =
      (Finset.Icc 1 (n - 1)).val.map f := by
  let g : Fin (n - 1) → Fin (n - 1) := fun k ↦
    if hk0 : k.val = 0 then ⟨0, by omega⟩
    else ⟨nuAngleIdx n k.val - 1, by
      have hk_lt := k.isLt
      have h := (nuAngleIdx_mem_Icc (n := n) (k := k.val) (by omega) (by omega)).2
      omega⟩
  have hg_inj : Function.Injective g := by
    intro a b h
    have ha_lt := a.isLt
    have hb_lt := b.isLt
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (by omega)
    · exfalso
      have hbd := (nuAngleIdx_mem_Icc (n := n) (k := b.val) (by omega) (by omega)).1
      have hv := congrArg Fin.val h
      simp only [g, ha0, hb0, ↓reduceDIte] at hv
      omega
    · exfalso
      have hbd := (nuAngleIdx_mem_Icc (n := n) (k := a.val) (by omega) (by omega)).1
      have hv := congrArg Fin.val h
      simp only [g, ha0, hb0, ↓reduceDIte] at hv
      omega
    · have ha1 := (nuAngleIdx_mem_Icc (n := n) (k := a.val) (by omega) (by omega)).1
      have hb1 := (nuAngleIdx_mem_Icc (n := n) (k := b.val) (by omega) (by omega)).1
      have hv := congrArg Fin.val h
      simp only [g, ha0, hb0, ↓reduceDIte] at hv
      have heq : nuAngleIdx n a.val = nuAngleIdx n b.val := by omega
      have ha_mem : a.val ∈ (Finset.Icc 1 (n - 2) : Set ℕ) := by simp; omega
      have hb_mem : b.val ∈ (Finset.Icc 1 (n - 2) : Set ℕ) := by simp; omega
      exact Fin.ext (nuAngleIdx_injOn n ha_mem hb_mem heq)
  have hbij := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩
  let e : Equiv.Perm (Fin (n - 1)) := Equiv.ofBijective g hbij
  have hu : (Finset.univ : Finset (Fin (n - 1))).map e.toEmbedding = Finset.univ := by
    ext x; simp only [Finset.mem_map_equiv, Finset.mem_univ]
  have heq : (Finset.univ : Finset (Fin (n - 1))).val.map (fun k ↦ f ((e k).val + 1)) =
      (Finset.Icc 1 (n - 1)).val.map f := by
    rw [← map_fin_sub_one_eq_Icc]
    conv_rhs => rw [← hu, Finset.map_val, Multiset.map_map]
    rfl
  rw [← heq]
  have hpart : (Finset.univ : Finset (Fin (n - 1))).val =
      ({⟨0, by omega⟩} : Multiset (Fin (n - 1))) +
        (Finset.univ : Finset (Fin (n - 2))).val.map
          (fun k ↦ (⟨k.val + 1, by omega⟩ : Fin (n - 1))) := by
    classical
    have hi : Function.Injective (fun k : Fin (n - 2) ↦ (⟨k.val + 1, by omega⟩ : Fin (n - 1))) :=
      fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    refine Multiset.ext.mpr fun j ↦ ?_
    rw [Multiset.count_eq_of_nodup Finset.univ.nodup, Multiset.count_add,
      Multiset.count_singleton, Multiset.count_eq_of_nodup (Finset.univ.nodup.map hi)]
    have hm : j ∈ (Finset.univ : Finset (Fin (n - 2))).val.map
        (fun k ↦ (⟨k.val + 1, by omega⟩ : Fin (n - 1))) ↔ 1 ≤ j.val := by
      simp only [Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and, Fin.ext_iff]
      have hj_lt := j.isLt
      exact ⟨fun ⟨k, hk⟩ ↦ by have := k.isLt; omega,
        fun hj ↦ ⟨⟨j.val - 1, by omega⟩, by dsimp; omega⟩⟩
    simp only [Finset.mem_val, Finset.mem_univ, ↓reduceIte, hm, Fin.ext_iff]
    split_ifs <;> omega
  rw [hpart, Multiset.map_add, Multiset.map_singleton, Multiset.map_map, Multiset.singleton_add]
  congr 1
  refine Multiset.map_congr rfl fun k _ ↦ ?_
  have hk_lt := k.isLt
  have hne0 : (⟨k.val + 1, by omega⟩ : Fin (n - 1)).val ≠ 0 := by dsimp; omega
  have h1 := (nuAngleIdx_mem_Icc (n := n) (k := k.val + 1) (by omega) (by omega)).1
  change f (nuAngleIdx n (k.val + 1)) = f ((g ⟨k.val + 1, by omega⟩).val + 1)
  simp only [g, hne0, ↓reduceDIte]
  congr 1; omega

/-- **Theorem `\ref{type-D-theorem}` for `typeDLambda1` (`D_{2n}(a_{n-1})_I`)**: the exact
Weyl-orbit value multiset over all `4 * n - 2` orbits is `{0, sin(\pi / (2n)) \times 4, ...,
sin((n - 1)\pi / (2n)) \times 4, 1}` (`JPA-Toda-mathematics-revised.tex:77-86,482-558`). -/
theorem typeDOrbitSpectrum_typeDLambda1 (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) :
    typeDOrbitSpectrum n hn B (typeDLambda1 n hn B) =
      0 ::ₘ 1 ::ₘ 4 • typeDSinMultiset n := by
  let f : Fin (4 * n - 2) → ℝ := fun j ↦
    weylOrbitValue B (typeDLambda1 n hn B) (typeDOrbitRep n hn j)
  let s : ℕ → ℝ := fun m ↦ Real.sin ((m : ℝ) * Real.pi / (2 * n))
  change (Finset.univ : Finset (Fin (4 * n - 2))).val.map f = 0 ::ₘ 1 ::ₘ 4 • typeDSinMultiset n
  rw [univ_val_fin_four_mul_sub_two n hn]
  simp only [Multiset.map_add, Multiset.map_singleton, Multiset.map_map]
  have h1 : (Finset.univ : Finset (Fin (n - 1))).val.map
      (fun k ↦ f ⟨k.val, by omega⟩) = typeDSinMultiset n := by
    rw [typeDSinMultiset, ← map_fin_sub_one_eq_Icc]
    refine Multiset.map_congr rfl fun k _ ↦ ?_
    have hk := k.isLt
    change weylOrbitValue B (typeDLambda1 n hn B) (typeDOrbitRep n hn ⟨k.val, by omega⟩) =
      Real.sin (((k.val + 1 : ℕ) : ℝ) * Real.pi / (2 * n))
    rw [typeDOrbitRep_simple n hn (by dsimp; omega),
      weylOrbitValue_typeDLambda1_simple_lt n hn B hk]
    push_cast; rfl
  have h2 : f ⟨n - 1, by omega⟩ = 1 := by
    change weylOrbitValue B (typeDLambda1 n hn B) (typeDOrbitRep n hn ⟨n - 1, by omega⟩) = 1
    rw [typeDOrbitRep_simple n hn (by dsimp; omega), weylOrbitValue_typeDLambda1_simple_n_sub_one]
  have h3 : (Finset.univ : Finset (Fin (n - 1))).val.map
      (fun k ↦ f ⟨2 * n - 2 - k.val, by omega⟩) = typeDSinMultiset n := by
    rw [typeDSinMultiset, ← map_fin_sub_one_eq_Icc]
    refine Multiset.map_congr rfl fun k _ ↦ ?_
    have hk := k.isLt
    change weylOrbitValue B (typeDLambda1 n hn B)
        (typeDOrbitRep n hn ⟨2 * n - 2 - k.val, by omega⟩) =
      Real.sin (((k.val + 1 : ℕ) : ℝ) * Real.pi / (2 * n))
    rw [typeDOrbitRep_simple n hn (by dsimp; omega),
      weylOrbitValue_typeDLambda1_simple_gt n hn B (by dsimp; omega) (by dsimp; omega)]
    have hidx : 2 * (n : ℝ) - 1 - (2 * n - 2 - k.val : ℕ) = (k.val + 1 : ℕ) := by
      have hle : k.val ≤ 2 * n - 2 := by omega
      have hle2 : 2 ≤ 2 * n := by omega
      rw [Nat.cast_sub hle, Nat.cast_sub hle2, Nat.cast_add, Nat.cast_one]
      push_cast; ring
    rw [hidx]
  have h4 : f ⟨2 * n - 1, by omega⟩ = 0 := by
    change weylOrbitValue B (typeDLambda1 n hn B) (typeDOrbitRep n hn ⟨2 * n - 1, by omega⟩) = 0
    rw [typeDOrbitRep_beta n hn rfl, weylOrbitValue_typeDLambda1_beta]
  have h5 : (Finset.univ : Finset (Fin (n - 1))).val.map
      (fun k ↦ f ⟨3 * n - 2 - k.val, by omega⟩) = typeDSinMultiset n := by
    rw [typeDSinMultiset, ← map_eta_eq_Icc n s]
    refine Multiset.map_congr rfl fun k _ ↦ ?_
    have hk := k.isLt
    change weylOrbitValue B (typeDLambda1 n hn B)
        (typeDOrbitRep n hn ⟨3 * n - 2 - k.val, by omega⟩) =
      Real.sin ((etaAngleIdx n (k.val + 1) : ℝ) * Real.pi / (2 * n))
    rw [typeDOrbitRep_eta n hn (by dsimp; omega) (by dsimp; omega),
      weylOrbitValue_typeDLambda1_eta]
    have hidx : n - ((⟨3 * n - 2 - k.val, by omega⟩ : Fin (4 * n - 2)).val - 2 * n + 1) =
        k.val + 1 := by
      dsimp; omega
    rw [hidx]
  have h67 : f ⟨3 * n - 1, by omega⟩ ::ₘ
      (Finset.univ : Finset (Fin (n - 2))).val.map
        (fun k ↦ f ⟨4 * n - 3 - k.val, by omega⟩) = typeDSinMultiset n := by
    rw [typeDSinMultiset, ← map_nu_eq_Icc n hn s]
    congr 1
    · change weylOrbitValue B (typeDLambda1 n hn B) (typeDOrbitRep n hn ⟨3 * n - 1, by omega⟩) =
        Real.sin ((1 : ℕ) * Real.pi / (2 * n))
      rw [typeDOrbitRep_nu0 n hn rfl, weylOrbitValue_typeDLambda1_nu_zero, Nat.cast_one, one_mul]
    · refine Multiset.map_congr rfl fun k _ ↦ ?_
      have hk := k.isLt
      change weylOrbitValue B (typeDLambda1 n hn B)
          (typeDOrbitRep n hn ⟨4 * n - 3 - k.val, by omega⟩) =
        Real.sin ((nuAngleIdx n (k.val + 1) : ℝ) * Real.pi / (2 * n))
      rw [typeDOrbitRep_nu n hn (by dsimp; omega),
        weylOrbitValue_typeDLambda1_nu _ _ _ _ (by dsimp; omega) (by dsimp; omega)]
      have hidx : n - ((⟨4 * n - 3 - k.val, by omega⟩ : Fin (4 * n - 2)).val - 3 * n + 2) =
          k.val + 1 := by
        dsimp; omega
      rw [hidx]
  have hcomb : ∀ (A₁ : Multiset ℝ) (a₂ : ℝ) (A₃ : Multiset ℝ) (a₄ : ℝ) (A₅ : Multiset ℝ)
      (a₆ : ℝ) (A₇ : Multiset ℝ),
      A₁ + {a₂} + A₃ + {a₄} + A₅ + {a₆} + A₇ =
        a₄ ::ₘ a₂ ::ₘ (A₁ + A₃ + A₅ + (a₆ ::ₘ A₇)) := fun A₁ a₂ A₃ a₄ A₅ a₆ A₇ ↦ by
    rw [← Multiset.singleton_add a₆ A₇, ← Multiset.singleton_add a₂,
      ← Multiset.singleton_add a₄]
    abel
  change (Finset.univ : Finset (Fin (n - 1))).val.map (fun k ↦ f ⟨k.val, by omega⟩) +
      {f ⟨n - 1, by omega⟩} +
      (Finset.univ : Finset (Fin (n - 1))).val.map (fun k ↦ f ⟨2 * n - 2 - k.val, by omega⟩) +
      {f ⟨2 * n - 1, by omega⟩} +
      (Finset.univ : Finset (Fin (n - 1))).val.map (fun k ↦ f ⟨3 * n - 2 - k.val, by omega⟩) +
      {f ⟨3 * n - 1, by omega⟩} +
      (Finset.univ : Finset (Fin (n - 2))).val.map (fun k ↦ f ⟨4 * n - 3 - k.val, by omega⟩) =
      0 ::ₘ 1 ::ₘ 4 • typeDSinMultiset n
  rw [hcomb, h1, h2, h3, h4, h5, h67]
  have h4s : typeDSinMultiset n + typeDSinMultiset n + typeDSinMultiset n + typeDSinMultiset n =
      4 • typeDSinMultiset n := by
    rw [show (4 : ℕ) = 1 + 1 + 1 + 1 by rfl, add_nsmul, add_nsmul, add_nsmul, one_nsmul]
  rw [h4s]

theorem typeDOrbitSpectrum_typeDLambda1_count_zero (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) :
    (typeDOrbitSpectrum n hn B (typeDLambda1 n hn B)).count 0 = 1 := by
  rw [typeDOrbitSpectrum_typeDLambda1]
  simp [Multiset.count_eq_zero_of_notMem (zero_notMem_typeDSinMultiset n hn)]

theorem typeDOrbitSpectrum_typeDLambda1_count_one (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) :
    (typeDOrbitSpectrum n hn B (typeDLambda1 n hn B)).count 1 = 1 := by
  rw [typeDOrbitSpectrum_typeDLambda1]
  simp [Multiset.count_eq_zero_of_notMem (one_notMem_typeDSinMultiset n hn)]

theorem typeDOrbitSpectrum_typeDLambda1_count_sin (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ n - 1) :
    (typeDOrbitSpectrum n hn B (typeDLambda1 n hn B)).count
        (Real.sin ((m : ℝ) * Real.pi / (2 * n))) = 4 := by
  rw [typeDOrbitSpectrum_typeDLambda1]
  have hne0 : Real.sin ((m : ℝ) * Real.pi / (2 * n)) ≠ 0 := (sin_orbit_pos hn hm1 hm2).ne'
  have hne1 : Real.sin ((m : ℝ) * Real.pi / (2 * n)) ≠ 1 := (sin_orbit_lt_one hn hm2).ne
  have hmem : Real.sin ((m : ℝ) * Real.pi / (2 * n)) ∈ typeDSinMultiset n := by
    rw [typeDSinMultiset, Multiset.mem_map]
    exact ⟨m, Finset.mem_val.mpr (Finset.mem_Icc.mpr ⟨hm1, hm2⟩), rfl⟩
  rw [Multiset.count_cons_of_ne hne0, Multiset.count_cons_of_ne hne1, Multiset.count_nsmul,
    Multiset.count_eq_one_of_mem (typeDSinMultiset_nodup n hn) hmem, mul_one]

/-- Exact Weyl-orbit value multiset of `typeDLambda2` (`D_{2n}(a_{n-1})_{II}`) across all
`4 * n - 2` orbits (`Errata.lean` addresses the claim of constant value `1`). -/
theorem typeDOrbitSpectrum_typeDLambda2 (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) :
    typeDOrbitSpectrum n hn B (typeDLambda2 n hn B) =
      Multiset.replicate (n - 1) 0 + Multiset.replicate (2 * n) 1 +
        typeDTwoSinMultiset n := by
  let f : Fin (4 * n - 2) → ℝ := fun j ↦
    weylOrbitValue B (typeDLambda2 n hn B) (typeDOrbitRep n hn j)
  change (Finset.univ : Finset (Fin (4 * n - 2))).val.map f =
    Multiset.replicate (n - 1) 0 + Multiset.replicate (2 * n) 1 + typeDTwoSinMultiset n
  rw [univ_val_fin_four_mul_sub_two n hn]
  simp only [Multiset.map_add, Multiset.map_singleton, Multiset.map_map]
  have h1 : (Finset.univ : Finset (Fin (n - 1))).val.map
      (fun k ↦ f ⟨k.val, by omega⟩) = typeDTwoSinMultiset n := by
    rw [typeDTwoSinMultiset, ← map_fin_sub_one_eq_Icc]
    refine Multiset.map_congr rfl fun k _ ↦ ?_
    have hk := k.isLt
    change weylOrbitValue B (typeDLambda2 n hn B) (typeDOrbitRep n hn ⟨k.val, by omega⟩) =
      2 * Real.sin (((k.val + 1 : ℕ) : ℝ) * Real.pi / (2 * n))
    rw [typeDOrbitRep_simple n hn (by dsimp; omega),
      weylOrbitValue_typeDLambda2_simple_lt n hn B hk]
    push_cast; rfl
  have h2 : f ⟨n - 1, by omega⟩ = 1 := by
    change weylOrbitValue B (typeDLambda2 n hn B) (typeDOrbitRep n hn ⟨n - 1, by omega⟩) = 1
    rw [typeDOrbitRep_simple n hn (by dsimp; omega), weylOrbitValue_typeDLambda2_simple_n_sub_one]
  have h3 : (Finset.univ : Finset (Fin (n - 1))).val.map
      (fun k ↦ f ⟨2 * n - 2 - k.val, by omega⟩) = Multiset.replicate (n - 1) 0 := by
    have hconst : (Finset.univ : Finset (Fin (n - 1))).val.map
        (fun k ↦ f ⟨2 * n - 2 - k.val, by omega⟩) =
        (Finset.univ : Finset (Fin (n - 1))).val.map (fun _ ↦ (0 : ℝ)) := by
      refine Multiset.map_congr rfl fun k _ ↦ ?_
      have hk := k.isLt
      change weylOrbitValue B (typeDLambda2 n hn B)
          (typeDOrbitRep n hn ⟨2 * n - 2 - k.val, by omega⟩) = 0
      rw [typeDOrbitRep_simple n hn (by dsimp; omega),
        weylOrbitValue_typeDLambda2_simple_gt n hn B (by dsimp; omega) (by dsimp; omega)]
    rw [hconst, Multiset.map_const', Finset.card_val, Finset.card_fin]
  have h4 : f ⟨2 * n - 1, by omega⟩ = 1 := by
    change weylOrbitValue B (typeDLambda2 n hn B) (typeDOrbitRep n hn ⟨2 * n - 1, by omega⟩) = 1
    rw [typeDOrbitRep_beta n hn rfl, weylOrbitValue_typeDLambda2_beta]
  have h5 : (Finset.univ : Finset (Fin (n - 1))).val.map
      (fun k ↦ f ⟨3 * n - 2 - k.val, by omega⟩) = Multiset.replicate (n - 1) 1 := by
    have hconst : (Finset.univ : Finset (Fin (n - 1))).val.map
        (fun k ↦ f ⟨3 * n - 2 - k.val, by omega⟩) =
        (Finset.univ : Finset (Fin (n - 1))).val.map (fun _ ↦ (1 : ℝ)) := by
      refine Multiset.map_congr rfl fun k _ ↦ ?_
      have hk := k.isLt
      change weylOrbitValue B (typeDLambda2 n hn B)
          (typeDOrbitRep n hn ⟨3 * n - 2 - k.val, by omega⟩) = 1
      rw [typeDOrbitRep_eta n hn (by dsimp; omega) (by dsimp; omega),
        weylOrbitValue_typeDLambda2_eta]
    rw [hconst, Multiset.map_const', Finset.card_val, Finset.card_fin]
  have h6 : f ⟨3 * n - 1, by omega⟩ = 1 := by
    change weylOrbitValue B (typeDLambda2 n hn B) (typeDOrbitRep n hn ⟨3 * n - 1, by omega⟩) = 1
    rw [typeDOrbitRep_nu0 n hn rfl, weylOrbitValue_typeDLambda2_nu_zero]
  have h7 : (Finset.univ : Finset (Fin (n - 2))).val.map
      (fun k ↦ f ⟨4 * n - 3 - k.val, by omega⟩) = Multiset.replicate (n - 2) 1 := by
    have hconst : (Finset.univ : Finset (Fin (n - 2))).val.map
        (fun k ↦ f ⟨4 * n - 3 - k.val, by omega⟩) =
        (Finset.univ : Finset (Fin (n - 2))).val.map (fun _ ↦ (1 : ℝ)) := by
      refine Multiset.map_congr rfl fun k _ ↦ ?_
      have hk := k.isLt
      change weylOrbitValue B (typeDLambda2 n hn B)
          (typeDOrbitRep n hn ⟨4 * n - 3 - k.val, by omega⟩) = 1
      rw [typeDOrbitRep_nu n hn (by dsimp; omega),
        weylOrbitValue_typeDLambda2_nu _ _ _ _ (by dsimp; omega) (by dsimp; omega)]
    rw [hconst, Multiset.map_const', Finset.card_val, Finset.card_fin]
  change (Finset.univ : Finset (Fin (n - 1))).val.map (fun k ↦ f ⟨k.val, by omega⟩) +
      {f ⟨n - 1, by omega⟩} +
      (Finset.univ : Finset (Fin (n - 1))).val.map (fun k ↦ f ⟨2 * n - 2 - k.val, by omega⟩) +
      {f ⟨2 * n - 1, by omega⟩} +
      (Finset.univ : Finset (Fin (n - 1))).val.map (fun k ↦ f ⟨3 * n - 2 - k.val, by omega⟩) +
      {f ⟨3 * n - 1, by omega⟩} +
      (Finset.univ : Finset (Fin (n - 2))).val.map (fun k ↦ f ⟨4 * n - 3 - k.val, by omega⟩) =
      Multiset.replicate (n - 1) 0 + Multiset.replicate (2 * n) 1 + typeDTwoSinMultiset n
  rw [h1, h2, h3, h4, h5, h6, h7]
  have hrep1 : ({(1 : ℝ)} : Multiset ℝ) + {(1 : ℝ)} + Multiset.replicate (n - 1) 1 + {(1 : ℝ)} +
      Multiset.replicate (n - 2) 1 = Multiset.replicate (2 * n) 1 := by
    rw [← Multiset.replicate_one, ← Multiset.replicate_add, ← Multiset.replicate_add,
      ← Multiset.replicate_add, ← Multiset.replicate_add]
    congr 1; omega
  calc typeDTwoSinMultiset n + {1} + Multiset.replicate (n - 1) 0 + {1} +
        Multiset.replicate (n - 1) 1 + {1} + Multiset.replicate (n - 2) 1
      = Multiset.replicate (n - 1) 0 +
          ({1} + {1} + Multiset.replicate (n - 1) 1 + {1} + Multiset.replicate (n - 2) 1) +
          typeDTwoSinMultiset n := by abel
    _ = Multiset.replicate (n - 1) 0 + Multiset.replicate (2 * n) 1 + typeDTwoSinMultiset n := by
        rw [hrep1]

theorem typeDOrbitSpectrum_typeDLambda2_count_zero (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) :
    (typeDOrbitSpectrum n hn B (typeDLambda2 n hn B)).count 0 = n - 1 := by
  rw [typeDOrbitSpectrum_typeDLambda2]
  simp [Multiset.count_eq_zero_of_notMem (zero_notMem_typeDTwoSinMultiset n hn),
    Multiset.count_replicate]

theorem typeDOrbitSpectrum_typeDLambda2_count_one (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) :
    (typeDOrbitSpectrum n hn B (typeDLambda2 n hn B)).count 1 =
      2 * n + if 3 ∣ n then 1 else 0 := by
  rw [typeDOrbitSpectrum_typeDLambda2]
  simp only [Multiset.count_add, Multiset.count_replicate, zero_ne_one, ↓reduceIte, zero_add]
  congr 1
  split_ifs with h3
  · exact Multiset.count_eq_one_of_mem (typeDTwoSinMultiset_nodup n hn)
      ((one_mem_typeDTwoSinMultiset_iff n hn).mpr h3)
  · exact Multiset.count_eq_zero_of_notMem (mt (one_mem_typeDTwoSinMultiset_iff n hn).mp h3)

theorem typeDOrbitSpectrum_typeDLambda2_count_two_mul_sin (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ n - 1)
    (hm3 : 3 * m ≠ n) :
    (typeDOrbitSpectrum n hn B (typeDLambda2 n hn B)).count
        (2 * Real.sin ((m : ℝ) * Real.pi / (2 * n))) = 1 := by
  rw [typeDOrbitSpectrum_typeDLambda2]
  have hne0 : 2 * Real.sin ((m : ℝ) * Real.pi / (2 * n)) ≠ 0 :=
    (mul_pos zero_lt_two (sin_orbit_pos hn hm1 hm2)).ne'
  have hne1 : 2 * Real.sin ((m : ℝ) * Real.pi / (2 * n)) ≠ 1 := by
    intro h; exact hm3 ((two_mul_sin_orbit_eq_one_iff hn hm1 hm2).mp h)
  have hmem : 2 * Real.sin ((m : ℝ) * Real.pi / (2 * n)) ∈ typeDTwoSinMultiset n := by
    rw [typeDTwoSinMultiset, Multiset.mem_map]
    exact ⟨m, Finset.mem_val.mpr (Finset.mem_Icc.mpr ⟨hm1, hm2⟩), rfl⟩
  simp only [Multiset.count_add, Multiset.count_replicate, hne0.symm, hne1.symm, ↓reduceIte,
    zero_add]
  exact Multiset.count_eq_one_of_mem (typeDTwoSinMultiset_nodup n hn) hmem

end SpectrumMultisets

/-! ### 3. Conjugacy-Invariant Form of Theorem `\ref{type-D-theorem}` -/

section ConjugateSpectrum

/-- The eigenvalue `e^{2\pi i / (2n)} = e^{\pi i / n}` from Theorem `\ref{type-D-theorem}`. -/
theorem exp_two_mul_pi_div_two_mul_eq (n : ℕ) :
    Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) / (2 * n)) =
      Complex.exp (((Real.pi / n : ℝ) : ℂ) * Complex.I) := by
  congr 1; push_cast; ring

/-- Basis `(typeDLambda1 n hn B, typeDLambda2 n hn B)` of the `e^{i\pi / n}`-eigenspace of
`typeDSigma n hn`. -/
noncomputable def typeDSigmaLambdaBasis (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) :
    Module.Basis (Fin 2) ℂ
      (Module.End.eigenspace ((typeDRootSystem n hn).weylGroupRootRep (typeDSigma n hn))
        (Complex.exp (((Real.pi / n : ℝ) : ℂ) * Complex.I))) :=
  let V := Module.End.eigenspace ((typeDRootSystem n hn).weylGroupRootRep (typeDSigma n hn))
    (Complex.exp (((Real.pi / n : ℝ) : ℂ) * Complex.I))
  let c : ℂ := (typeDRootSqLen n hn B)⁻¹ * (Complex.I * (Real.sin (Real.pi / (2 * n)) : ℂ))⁻¹
  have hc0 : c ≠ 0 := by
    refine mul_ne_zero (inv_ne_zero (typeDRootSqLen_ne_zero n hn B)) (inv_ne_zero ?_)
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (sin_pi_div_two_mul_ne_zero hn))
  let l₁ : V := ⟨typeDLambda1 n hn B, typeDLambda1_mem_eigenspace n hn B⟩
  let l₂ : V := ⟨typeDLambda2 n hn B, typeDLambda2_mem_eigenspace n hn B⟩
  let v : Fin 2 → V := ![l₁, l₂]
  have hv0 : v 0 = l₁ := rfl
  have hv1 : v 1 = l₂ := rfl
  have hl₁ : l₁ = c • typeDSigmaEigenspaceBasis n hn 0 := by
    ext j
    change typeDLambda1 n hn B j = c * (typeDSigmaEigenspaceBasis n hn 0).1 j
    simp only [typeDLambda1_def, typeDSigmaEigenspaceBasis_apply, typeDKBasis_zero, Pi.smul_apply,
      smul_eq_mul, c, mul_assoc]
  have hl₂ : l₂ = (2 * c) • typeDSigmaEigenspaceBasis n hn 1 := by
    ext j
    change typeDLambda2 n hn B j = (2 * c) * (typeDSigmaEigenspaceBasis n hn 1).1 j
    have hcarter : (typeDCarterRoots n hn).carterWeylFun (Real.pi / n)
        (fun k ↦ 2 * typeDV2 n (Fin.cast (typeDRank_eq n) k)) =
        (2 : ℂ) • (typeDCarterRoots n hn).carterWeylFun (Real.pi / n)
          (fun k ↦ typeDV2 n (Fin.cast (typeDRank_eq n) k)) := by
      rw [← map_smul]; rfl
    simp only [typeDLambda2_def, typeDSigmaEigenspaceBasis_apply, typeDKBasis_one, hcarter,
      Pi.smul_apply, smul_eq_mul, c]
    ring
  Module.Basis.mk (v := v)
    (Fintype.linearIndependent_iff.mpr fun a ha ↦ by
      have ha' : (a 0 * c) • typeDSigmaEigenspaceBasis n hn 0 +
          (a 1 * (2 * c)) • typeDSigmaEigenspaceBasis n hn 1 = 0 := by
        rw [Fin.sum_univ_two, hv0, hv1, hl₁, hl₂, smul_smul, smul_smul] at ha
        exact ha
      have h01 : ∀ k : Fin 2,
          (if k = 0 then a 0 * c else a 1 * (2 * c)) = 0 := by
        refine Fintype.linearIndependent_iff.mp
          (typeDSigmaEigenspaceBasis n hn).linearIndependent
          (fun k ↦ if k = 0 then a 0 * c else a 1 * (2 * c)) ?_
        rw [Fin.sum_univ_two]
        simpa using ha'
      have ha0 : a 0 = 0 := (mul_eq_zero.mp (h01 0)).resolve_right hc0
      have ha1 : a 1 = 0 := (mul_eq_zero.mp (h01 1)).resolve_right (mul_ne_zero two_ne_zero hc0)
      intro i; fin_cases i <;> [exact ha0; exact ha1])
    (by
      intro x _
      have hsp := (typeDSigmaEigenspaceBasis n hn).sum_repr x
      rw [Fin.sum_univ_two] at hsp
      have hmem0 : typeDSigmaEigenspaceBasis n hn 0 ∈ Submodule.span ℂ (Set.range v) := by
        have h1 : typeDSigmaEigenspaceBasis n hn 0 = c⁻¹ • l₁ := by
          rw [hl₁, smul_smul, inv_mul_cancel₀ hc0, one_smul]
        rw [h1, ← hv0]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      have hmem1 : typeDSigmaEigenspaceBasis n hn 1 ∈ Submodule.span ℂ (Set.range v) := by
        have h2 : typeDSigmaEigenspaceBasis n hn 1 = (2 * c)⁻¹ • l₂ := by
          rw [hl₂, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hc0), one_smul]
        rw [h2, ← hv1]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
      rw [← hsp]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hmem0) (Submodule.smul_mem _ _ hmem1))

theorem typeDSigmaLambdaBasis_zero (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) :
    (typeDSigmaLambdaBasis n hn B 0).1 = typeDLambda1 n hn B := by
  dsimp only [typeDSigmaLambdaBasis]; rw [Module.Basis.coe_mk]; rfl

theorem typeDSigmaLambdaBasis_one (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) :
    (typeDSigmaLambdaBasis n hn B 1).1 = typeDLambda2 n hn B := by
  dsimp only [typeDSigmaLambdaBasis]; rw [Module.Basis.coe_mk]; rfl

/-- Conjugation linear equivalence mapping the `ζ`-eigenspace of `τ` to the `ζ`-eigenspace of
`u * τ * u⁻¹` via `u • ·`. -/
noncomputable def weylConjEigenspaceEquiv {ι M N : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing ι ℂ M N) (u τ : P.weylGroup) (ζ : ℂ) :
    Module.End.eigenspace (P.weylGroupRootRep τ) ζ ≃ₗ[ℂ]
      Module.End.eigenspace (P.weylGroupRootRep (u * τ * u⁻¹)) ζ where
  toFun v := ⟨u • v.1, by
    have hv := Module.End.mem_eigenspace_iff.mp v.2
    rw [Module.End.mem_eigenspace_iff]
    change (u * τ * u⁻¹) • (u • v.1) = ζ • (u • v.1)
    have hv' : τ • v.1 = ζ • v.1 := hv
    calc (u * τ * u⁻¹) • (u • v.1) = u • (τ • (u⁻¹ • (u • v.1))) := by simp only [mul_smul]
      _ = u • (τ • v.1) := by rw [inv_smul_smul]
      _ = u • (ζ • v.1) := by rw [hv']
      _ = ζ • (u • v.1) := smul_comm u ζ v.1⟩
  invFun w := ⟨u⁻¹ • w.1, by
    have hw := Module.End.mem_eigenspace_iff.mp w.2
    rw [Module.End.mem_eigenspace_iff]
    change τ • (u⁻¹ • w.1) = ζ • (u⁻¹ • w.1)
    have hw' : (u * τ * u⁻¹) • w.1 = ζ • w.1 := hw
    have hτ : τ = u⁻¹ * (u * τ * u⁻¹) * u := by group
    calc τ • (u⁻¹ • w.1) = (u⁻¹ * (u * τ * u⁻¹) * u) • (u⁻¹ • w.1) := by rw [← hτ]
      _ = u⁻¹ • ((u * τ * u⁻¹) • (u • (u⁻¹ • w.1))) := by simp only [mul_smul]
      _ = u⁻¹ • ((u * τ * u⁻¹) • w.1) := by rw [smul_inv_smul]
      _ = u⁻¹ • (ζ • w.1) := by rw [hw']
      _ = ζ • (u⁻¹ • w.1) := smul_comm u⁻¹ ζ w.1⟩
  left_inv v := Subtype.ext (inv_smul_smul u v.1)
  right_inv w := Subtype.ext (smul_inv_smul u w.1)
  map_add' a b := Subtype.ext (smul_add u a.1 b.1)
  map_smul' c a := Subtype.ext (smul_comm u c a.1)

@[simp] theorem weylConjEigenspaceEquiv_apply {ι M N : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing ι ℂ M N) (u τ : P.weylGroup) (ζ : ℂ)
    (v : Module.End.eigenspace (P.weylGroupRootRep τ) ζ) :
    (weylConjEigenspaceEquiv P u τ ζ v : M) = u • v.1 :=
  rfl

/-- Explicit 2-element basis `(μ • typeDLambda1, μ • typeDLambda2)` of the `e^{i\pi / n}`-eigenspace
of any conjugate `μ * typeDSigma n hn * μ⁻¹`. -/
noncomputable def typeDSigmaConjBasis (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) (μ : (typeDRootSystem n hn).weylGroup) :
    Module.Basis (Fin 2) ℂ
      (Module.End.eigenspace
        ((typeDRootSystem n hn).weylGroupRootRep (μ * typeDSigma n hn * μ⁻¹))
        (Complex.exp (((Real.pi / n : ℝ) : ℂ) * Complex.I))) :=
  (typeDSigmaLambdaBasis n hn B).map
    (weylConjEigenspaceEquiv (typeDRootSystem n hn) μ (typeDSigma n hn)
      (Complex.exp (((Real.pi / n : ℝ) : ℂ) * Complex.I)))

theorem typeDSigmaConjBasis_zero (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) (μ : (typeDRootSystem n hn).weylGroup) :
    (typeDSigmaConjBasis n hn B μ 0).1 = μ • typeDLambda1 n hn B := by
  rw [typeDSigmaConjBasis, Module.Basis.map_apply, weylConjEigenspaceEquiv_apply,
    typeDSigmaLambdaBasis_zero]

theorem typeDSigmaConjBasis_one (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) (μ : (typeDRootSystem n hn).weylGroup) :
    (typeDSigmaConjBasis n hn B μ 1).1 = μ • typeDLambda2 n hn B := by
  rw [typeDSigmaConjBasis, Module.Basis.map_apply, weylConjEigenspaceEquiv_apply,
    typeDSigmaLambdaBasis_one]

/-- **Conjugacy-invariant Theorem `\ref{type-D-theorem}`**: for every `σ' = μ * typeDSigma n hn *
μ⁻¹` in the conjugacy class `D_{2n}(a_{n-1})`, its `e^{i\pi / n}`-eigenspace is 2-dimensional with
basis `v₁ = typeDSigmaConjBasis n hn B μ 0` and `v₂ = typeDSigmaConjBasis n hn B μ 1`, and the
intrinsic quotient Weyl-orbit spectrum of `v₁` (`D_{2n}(a_{n-1})_I`) is
`{0, sin(\pi/(2n)) \times 4, ..., sin((n-1)\pi/(2n)) \times 4, 1}`, while `v₂`
(`D_{2n}(a_{n-1})_{II}`) realizes `Multiset.replicate (n - 1) 0 + Multiset.replicate (2 * n) 1 +
typeDTwoSinMultiset n` (`JPA-Toda-mathematics-revised.tex:77-90,421-423`). -/
theorem typeD_conjugate_spectrum (n : ℕ) (hn : 2 ≤ n)
    (B : (typeDRootSystem n hn).InvariantForm) (μ : (typeDRootSystem n hn).weylGroup) :
    let ζ : ℂ := Complex.exp (((Real.pi / n : ℝ) : ℂ) * Complex.I)
    let σ' := μ * typeDSigma n hn * μ⁻¹
    Module.finrank ℂ (Module.End.eigenspace ((typeDRootSystem n hn).weylGroupRootRep σ') ζ) = 2 ∧
      weylOrbitQuotientSpectrum B σ' (Complex.norm_exp_ofReal_mul_I (Real.pi / n))
          (Module.End.mem_eigenspace_iff.mp (typeDSigmaConjBasis n hn B μ 0).2) =
        0 ::ₘ 1 ::ₘ 4 • typeDSinMultiset n ∧
      weylOrbitQuotientSpectrum B σ' (Complex.norm_exp_ofReal_mul_I (Real.pi / n))
          (Module.End.mem_eigenspace_iff.mp (typeDSigmaConjBasis n hn B μ 1).2) =
        Multiset.replicate (n - 1) 0 + Multiset.replicate (2 * n) 1 + typeDTwoSinMultiset n := by
  intro ζ σ'
  have hζ : ‖ζ‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  refine ⟨by rw [Module.finrank_eq_card_basis (typeDSigmaConjBasis n hn B μ), Fintype.card_fin],
    ?_, ?_⟩
  · have h0 : (typeDRootSystem n hn).weylGroupRootRep σ' (μ • typeDLambda1 n hn B) =
        ζ • (μ • typeDLambda1 n hn B) := by
      rw [← typeDSigmaConjBasis_zero n hn B μ]
      exact Module.End.mem_eigenspace_iff.mp (typeDSigmaConjBasis n hn B μ 0).2
    have h1 := weylOrbitQuotientSpectrum_conj B μ (typeDSigma n hn) hζ
      (typeDLambda1_smul_eq n hn B) h0
    have heq : weylOrbitQuotientSpectrum B σ' hζ
        (Module.End.mem_eigenspace_iff.mp (typeDSigmaConjBasis n hn B μ 0).2) =
        weylOrbitQuotientSpectrum B (typeDSigma n hn) hζ (typeDLambda1_smul_eq n hn B) := by
      convert h1 using 2
      exact typeDSigmaConjBasis_zero n hn B μ
    rw [heq, typeDOrbitQuotientSpectrum_eq, typeDOrbitSpectrum_typeDLambda1]
  · have h0 : (typeDRootSystem n hn).weylGroupRootRep σ' (μ • typeDLambda2 n hn B) =
        ζ • (μ • typeDLambda2 n hn B) := by
      rw [← typeDSigmaConjBasis_one n hn B μ]
      exact Module.End.mem_eigenspace_iff.mp (typeDSigmaConjBasis n hn B μ 1).2
    have h2 := weylOrbitQuotientSpectrum_conj B μ (typeDSigma n hn) hζ
      (typeDLambda2_smul_eq n hn B) h0
    have heq : weylOrbitQuotientSpectrum B σ' hζ
        (Module.End.mem_eigenspace_iff.mp (typeDSigmaConjBasis n hn B μ 1).2) =
        weylOrbitQuotientSpectrum B (typeDSigma n hn) hζ (typeDLambda2_smul_eq n hn B) := by
      convert h2 using 2
      exact typeDSigmaConjBasis_one n hn B μ
    rw [heq, typeDOrbitQuotientSpectrum_eq, typeDOrbitSpectrum_typeDLambda2]

end ConjugateSpectrum

/-! ### 4. Figure 1 Verification: $D_{14}(a_6)_{\mathbf{I}}$ ($n = 7$, 26 Normalized Orbits) -/

section Figure1Verification

/-- Plotted `D_{14}(a_6)_I` coordinates `(1, m_1), ..., (26, m_{26})` from Figure 1
(`JPA-Toda-mathematics-revised.tex:626-635`). -/
def fig1PlottedValue (i : Fin 26) : ℝ :=
  if i.val = 0 then 0
  else if i.val < 5 then 1
  else if i.val < 9 then 1.94985
  else if i.val < 13 then 2.80194
  else if i.val < 17 then 3.51351
  else if i.val < 21 then 4.04892
  else if i.val < 25 then 4.38129
  else 4.49396

theorem fig1PlottedValue_monotone : Monotone fig1PlottedValue := by
  intro i j hij
  dsimp only [fig1PlottedValue]
  split_ifs <;> norm_num at * <;> omega

theorem sin_pi_div_14_cubic :
    let s := Real.sin (Real.pi / 14)
    8 * s ^ 3 - 4 * s ^ 2 - 4 * s + 1 = 0 := by
  set θ : ℝ := Real.pi / 14
  set s : ℝ := Real.sin θ
  set c : ℝ := Real.cos θ
  have hpi2 : Real.pi / 2 - 3 * θ = 4 * θ := by dsimp [θ]; ring
  have htrig : Real.sin (4 * θ) = Real.cos (3 * θ) := by
    rw [← hpi2, Real.sin_pi_div_two_sub]
  have hc2 : c ^ 2 = 1 - s ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have hcos2 : Real.cos (2 * θ) = 1 - 2 * s ^ 2 := by
    have h := Real.cos_two_mul θ
    change Real.cos (2 * θ) = 2 * c ^ 2 - 1 at h
    linarith
  have hs4 : Real.sin (4 * θ) = 4 * s * c * (1 - 2 * s ^ 2) := by
    rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.sin_two_mul, Real.sin_two_mul, hcos2]
    change 2 * (2 * s * c) * (1 - 2 * s ^ 2) = _
    ring
  have hc3 : Real.cos (3 * θ) = c * (1 - 4 * s ^ 2) := by
    rw [Real.cos_three_mul θ]
    change 4 * c ^ 3 - 3 * c = _
    calc 4 * c ^ 3 - 3 * c = c * (4 * c ^ 2 - 3) := by ring
      _ = c * (4 * (1 - s ^ 2) - 3) := by rw [hc2]
      _ = c * (1 - 4 * s ^ 2) := by ring
  have hθ_lo : -(Real.pi / 2) < θ := by dsimp [θ]; linarith [Real.pi_pos]
  have hθ_hi : θ < Real.pi / 2 := by dsimp [θ]; linarith [Real.pi_pos]
  have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo ⟨hθ_lo, hθ_hi⟩
  have hceq : c * (4 * s * (1 - 2 * s ^ 2)) = c * (1 - 4 * s ^ 2) := by
    calc c * (4 * s * (1 - 2 * s ^ 2)) = Real.sin (4 * θ) := by rw [hs4]; ring
      _ = Real.cos (3 * θ) := htrig
      _ = c * (1 - 4 * s ^ 2) := hc3
  have hcancel := mul_left_cancel₀ hc_pos.ne' hceq
  linarith

theorem sin_pi_div_14_coarse :
    0.2 < Real.sin (Real.pi / 14) ∧ Real.sin (Real.pi / 14) < 0.25 := by
  have hθ_pos : 0 < Real.pi / 14 := by positivity
  have hlt : Real.sin (Real.pi / 14) < 0.25 := by
    calc Real.sin (Real.pi / 14) < Real.pi / 14 := Real.sin_lt hθ_pos
      _ < 3.15 / 14 := by linarith [Real.pi_lt_d2]
      _ < 0.25 := by norm_num
  have hgt : 0.2 < Real.sin (Real.pi / 14) := by
    have hcube := Real.sin_gt_sub_cube hθ_pos
    have hlo : 3.14 / 14 < Real.pi / 14 := by linarith [Real.pi_gt_d2]
    have hhi : Real.pi / 14 < 3.15 / 14 := by linarith [Real.pi_lt_d2]
    have hcub : (Real.pi / 14) ^ 3 < (3.15 / 14) ^ 3 :=
      pow_lt_pow_left₀ hhi hθ_pos.le (by decide)
    linarith [Real.pi_gt_d2, Real.pi_lt_d2]
  exact ⟨hgt, hlt⟩

theorem sin_pi_div_14_tight :
    0.2225209 < Real.sin (Real.pi / 14) ∧ Real.sin (Real.pi / 14) < 0.2225210 := by
  set s : ℝ := Real.sin (Real.pi / 14)
  let P : ℝ → ℝ := fun x ↦ 8 * x ^ 3 - 4 * x ^ 2 - 4 * x + 1
  have hP_anti : ∀ {x y : ℝ}, 0.2 ≤ x → x ≤ y → y ≤ 0.25 → x < y → P y < P x := by
    intro x y hx hxy hy hlt
    have hfactor : P y - P x = (y - x) * (8 * (y ^ 2 + x * y + x ^ 2) - 4 * (y + x) - 4) := by
      dsimp [P]; ring
    have hneg : 8 * (y ^ 2 + x * y + x ^ 2) - 4 * (y + x) - 4 < 0 := by nlinarith
    have hpos : 0 < y - x := sub_pos.mpr hlt
    linarith [mul_neg_of_pos_of_neg hpos hneg]
  have hs_mem := sin_pi_div_14_coarse
  have hs_zero : P s = 0 := sin_pi_div_14_cubic
  have hP_lo : 0 < P 0.2225209 := by dsimp [P]; norm_num
  have hP_hi : P 0.2225210 < 0 := by dsimp [P]; norm_num
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with h | h
    · rw [h] at hs_zero; linarith
    · linarith [hP_anti hs_mem.1.le hle (by norm_num) h]
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with h | h
    · rw [← h] at hs_zero; linarith
    · linarith [hP_anti (by norm_num) hle hs_mem.2.le h]

private lemma fig1_cos_sq :
    Real.cos (Real.pi / 14) ^ 2 = 1 - Real.sin (Real.pi / 14) ^ 2 := by
  linarith [Real.sin_sq_add_cos_sq (Real.pi / 14)]

private lemma fig1_cos_pos : 0 < Real.cos (Real.pi / 14) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma fig1_sin_pos : 0 < Real.sin (Real.pi / 14) :=
  sin_pi_div_14_tight.1.trans' (by norm_num)

private lemma fig1_cos_two_mul :
    Real.cos (2 * (Real.pi / 14)) = 1 - 2 * Real.sin (Real.pi / 14) ^ 2 := by
  have h := Real.cos_two_mul (Real.pi / 14)
  linarith [fig1_cos_sq]

private lemma fig1_hm2 :
    |Real.sin (2 * Real.pi / 14) / Real.sin (Real.pi / 14) - 1.94985| < 1e-5 := by
  have ⟨hs_lo, hs_hi⟩ := sin_pi_div_14_tight
  have hs2 : Real.sin (2 * Real.pi / 14) / Real.sin (Real.pi / 14) =
      2 * Real.cos (Real.pi / 14) := by
    rw [show (2 * Real.pi / 14 : ℝ) = 2 * (Real.pi / 14) by ring, Real.sin_two_mul]
    field_simp [fig1_sin_pos.ne']
  rw [hs2, abs_sub_lt_iff]
  have hsq : (1.94984 : ℝ) ^ 2 < (2 * Real.cos (Real.pi / 14)) ^ 2 ∧
      (2 * Real.cos (Real.pi / 14)) ^ 2 < (1.94986 : ℝ) ^ 2 := by
    rw [show (2 * Real.cos (Real.pi / 14)) ^ 2 = 4 * (1 - Real.sin (Real.pi / 14) ^ 2) by
      rw [mul_pow, fig1_cos_sq]; ring]
    constructor <;> nlinarith only [hs_lo, hs_hi]
  constructor <;> nlinarith only [fig1_cos_pos, hsq]

private lemma fig1_hm3 :
    |Real.sin (3 * Real.pi / 14) / Real.sin (Real.pi / 14) - 2.80194| < 1e-5 := by
  have ⟨hs_lo, hs_hi⟩ := sin_pi_div_14_tight
  have hs3 : Real.sin (3 * Real.pi / 14) / Real.sin (Real.pi / 14) =
      3 - 4 * Real.sin (Real.pi / 14) ^ 2 := by
    rw [show (3 * Real.pi / 14 : ℝ) = 2 * (Real.pi / 14) + Real.pi / 14 by ring, Real.sin_add,
      Real.sin_two_mul, fig1_cos_two_mul]
    have hsin3 :
        (2 * Real.sin (Real.pi / 14) * Real.cos (Real.pi / 14)) * Real.cos (Real.pi / 14) +
          (1 - 2 * Real.sin (Real.pi / 14) ^ 2) * Real.sin (Real.pi / 14) =
          Real.sin (Real.pi / 14) * (3 - 4 * Real.sin (Real.pi / 14) ^ 2) := by
      calc (2 * Real.sin (Real.pi / 14) * Real.cos (Real.pi / 14)) * Real.cos (Real.pi / 14) +
            (1 - 2 * Real.sin (Real.pi / 14) ^ 2) * Real.sin (Real.pi / 14)
          = 2 * Real.sin (Real.pi / 14) * Real.cos (Real.pi / 14) ^ 2 +
              Real.sin (Real.pi / 14) - 2 * Real.sin (Real.pi / 14) ^ 3 := by ring
        _ = 2 * Real.sin (Real.pi / 14) * (1 - Real.sin (Real.pi / 14) ^ 2) +
              Real.sin (Real.pi / 14) - 2 * Real.sin (Real.pi / 14) ^ 3 := by rw [fig1_cos_sq]
        _ = Real.sin (Real.pi / 14) * (3 - 4 * Real.sin (Real.pi / 14) ^ 2) := by ring
    rw [hsin3]
    field_simp [fig1_sin_pos.ne']
  rw [hs3, abs_sub_lt_iff]
  constructor <;> nlinarith only [hs_lo, hs_hi]

private lemma fig1_hm4 :
    |Real.sin (4 * Real.pi / 14) / Real.sin (Real.pi / 14) - 3.51351| < 1e-5 := by
  have ⟨hs_lo, hs_hi⟩ := sin_pi_div_14_tight
  set s : ℝ := Real.sin (Real.pi / 14)
  set c : ℝ := Real.cos (Real.pi / 14)
  have hs4 : Real.sin (4 * Real.pi / 14) / s = 4 * c * (1 - 2 * s ^ 2) := by
    rw [show (4 * Real.pi / 14 : ℝ) = 2 * (2 * (Real.pi / 14)) by ring, Real.sin_two_mul,
      Real.sin_two_mul, fig1_cos_two_mul]
    change 2 * (2 * s * c) * (1 - 2 * s ^ 2) / s = 4 * c * (1 - 2 * s ^ 2)
    field_simp [fig1_sin_pos.ne']; ring
  have hpos4 : 0 < 4 * c * (1 - 2 * s ^ 2) := by
    have h12 : 0 < 1 - 2 * s ^ 2 := by nlinarith only [hs_lo, hs_hi]
    exact mul_pos (mul_pos (by norm_num) fig1_cos_pos) h12
  have hs_sq_lo : (0.2225209 : ℝ) ^ 2 < s ^ 2 := by nlinarith only [hs_lo]
  have hs_sq_hi : s ^ 2 < (0.2225210 : ℝ) ^ 2 := by nlinarith only [hs_lo, hs_hi]
  have h1_lo : 1 - (0.2225210 : ℝ) ^ 2 < 1 - s ^ 2 := by linarith
  have h1_hi : 1 - s ^ 2 < 1 - (0.2225209 : ℝ) ^ 2 := by linarith
  have h2_lo : 1 - 2 * (0.2225210 : ℝ) ^ 2 < 1 - 2 * s ^ 2 := by linarith
  have h2_hi : 1 - 2 * s ^ 2 < 1 - 2 * (0.2225209 : ℝ) ^ 2 := by linarith
  have h2sq_lo : (1 - 2 * (0.2225210 : ℝ) ^ 2) ^ 2 < (1 - 2 * s ^ 2) ^ 2 := by
    nlinarith only [h2_lo]
  have h2sq_hi : (1 - 2 * s ^ 2) ^ 2 < (1 - 2 * (0.2225209 : ℝ) ^ 2) ^ 2 := by
    nlinarith only [h2_lo, h2_hi]
  have hprod_lo : (1 - (0.2225210 : ℝ) ^ 2) * (1 - 2 * (0.2225210 : ℝ) ^ 2) ^ 2 <
      (1 - s ^ 2) * (1 - 2 * s ^ 2) ^ 2 := by
    nlinarith only [h1_lo, h2sq_lo]
  have hprod_hi : (1 - s ^ 2) * (1 - 2 * s ^ 2) ^ 2 <
      (1 - (0.2225209 : ℝ) ^ 2) * (1 - 2 * (0.2225209 : ℝ) ^ 2) ^ 2 := by
    nlinarith only [h1_lo, h1_hi, h2sq_lo, h2sq_hi]
  have hsq4 : (3.51350 : ℝ) ^ 2 < (4 * c * (1 - 2 * s ^ 2)) ^ 2 ∧
      (4 * c * (1 - 2 * s ^ 2)) ^ 2 < (3.51352 : ℝ) ^ 2 := by
    rw [show (4 * c * (1 - 2 * s ^ 2)) ^ 2 = 16 * (1 - s ^ 2) * (1 - 2 * s ^ 2) ^ 2 by
      rw [mul_pow, mul_pow, show c ^ 2 = 1 - s ^ 2 from fig1_cos_sq]; ring]
    constructor
    · linarith [show (3.51350 : ℝ) ^ 2 <
        16 * (1 - (0.2225210 : ℝ) ^ 2) * (1 - 2 * (0.2225210 : ℝ) ^ 2) ^ 2 by norm_num]
    · linarith [show 16 * (1 - (0.2225209 : ℝ) ^ 2) * (1 - 2 * (0.2225209 : ℝ) ^ 2) ^ 2 <
        (3.51352 : ℝ) ^ 2 by norm_num]
  rw [hs4, abs_sub_lt_iff]
  constructor <;> nlinarith only [hpos4, hsq4]

private lemma fig1_hm5 :
    |Real.sin (5 * Real.pi / 14) / Real.sin (Real.pi / 14) - 4.04892| < 1e-5 := by
  have ⟨hs_lo, hs_hi⟩ := sin_pi_div_14_tight
  have hs5 : Real.sin (5 * Real.pi / 14) / Real.sin (Real.pi / 14) =
      (1 - 2 * Real.sin (Real.pi / 14) ^ 2) / Real.sin (Real.pi / 14) := by
    have h5 : 5 * Real.pi / 14 = Real.pi / 2 - 2 * (Real.pi / 14) := by ring
    rw [h5, Real.sin_pi_div_two_sub, fig1_cos_two_mul]
  rw [hs5, abs_sub_lt_iff]
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ fig1_sin_pos]; nlinarith only [hs_lo, hs_hi]
  · rw [sub_lt_comm, lt_div_iff₀ fig1_sin_pos]; nlinarith only [hs_lo, hs_hi]

private lemma fig1_hm6 :
    |Real.sin (6 * Real.pi / 14) / Real.sin (Real.pi / 14) - 4.38129| < 1e-5 := by
  set θ : ℝ := Real.pi / 14
  set s : ℝ := Real.sin θ
  set c : ℝ := Real.cos θ
  have ⟨hs_lo, hs_hi⟩ := sin_pi_div_14_tight
  have hs_pos : 0 < s := by linarith
  have hc_pos : 0 < c := fig1_cos_pos
  have hc2 : c ^ 2 = 1 - s ^ 2 := fig1_cos_sq
  have hs6 : Real.sin (6 * Real.pi / 14) / s = c / s := by
    have h6 : 6 * Real.pi / 14 = Real.pi / 2 - θ := by dsimp [θ]; ring
    rw [h6, Real.sin_pi_div_two_sub]
  have hpos6 : 0 < c / s := div_pos hc_pos hs_pos
  have hsq6 : (4.38128 : ℝ) ^ 2 < (c / s) ^ 2 ∧ (c / s) ^ 2 < (4.38130 : ℝ) ^ 2 := by
    rw [div_pow, hc2]
    constructor
    · rw [lt_div_iff₀ (sq_pos_of_pos hs_pos)]; nlinarith only [hs_lo, hs_hi]
    · rw [div_lt_iff₀ (sq_pos_of_pos hs_pos)]; nlinarith only [hs_lo, hs_hi]
  rw [hs6, abs_sub_lt_iff]
  constructor <;> nlinarith only [hpos6, hsq6]

private lemma fig1_hm7 : |1 / Real.sin (Real.pi / 14) - 4.49396| < 1e-5 := by
  set s : ℝ := Real.sin (Real.pi / 14)
  have ⟨hs_lo, hs_hi⟩ := sin_pi_div_14_tight
  have hs_pos : 0 < s := by linarith
  rw [abs_sub_lt_iff]
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hs_pos]; nlinarith only [hs_lo, hs_hi]
  · rw [sub_lt_comm, lt_div_iff₀ hs_pos]; nlinarith only [hs_lo, hs_hi]

private lemma fig1_hm1 :
    |Real.sin (Real.pi / 14) / Real.sin (Real.pi / 14) - 1| < 1e-5 := by
  have hs_pos : 0 < Real.sin (Real.pi / 14) := sin_pi_div_14_coarse.1.trans' (by norm_num)
  rw [div_self hs_pos.ne', sub_self, abs_zero]
  norm_num

private def fig1RepIdx (i : Fin 26) : Fin 26 :=
  match i.val with
  | 0 => 13
  | 1 => 0   | 2 => 12  | 3 => 14  | 4 => 20
  | 5 => 1   | 6 => 11  | 7 => 16  | 8 => 21
  | 9 => 2   | 10 => 10 | 11 => 18 | 12 => 23
  | 13 => 3  | 14 => 9  | 15 => 19 | 16 => 25
  | 17 => 4  | 18 => 8  | 19 => 17 | 20 => 24
  | 21 => 5  | 22 => 7  | 23 => 15 | 24 => 22
  | _ => 6

private lemma fig1RepIdx_inj : Function.Injective fig1RepIdx := by
  decide

private lemma fig1_sin_close {x y v : ℝ} (hxy : x = y)
    (hy : |y / Real.sin (Real.pi / 14) - v| < 1e-5) :
    |x / Real.sin (Real.pi / 14) - v| < 1e-5 :=
  hxy ▸ hy

/-- All 26 sorted normalized Weyl-orbit values of $D_{14}(a_6)_{\mathbf{I}}$ match the plotted
coordinates `fig1PlottedValue` of Figure 1 (`JPA-Toda-mathematics-revised.tex:626-635`) within
$10^{-5}$. -/
theorem fig1_normalized_spectrum_match (B : (typeDRootSystem 7 (by decide)).InvariantForm) :
    ∃ π : Equiv.Perm (Fin 26), ∀ i : Fin 26,
      |weylOrbitValue B (typeDLambda1 7 (by decide) B) (typeDOrbitRep 7 (by decide) (π i)) /
          Real.sin (Real.pi / 14) -
        fig1PlottedValue i| < 1e-5 := by
  let π : Equiv.Perm (Fin 26) :=
    Equiv.ofBijective fig1RepIdx ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fig1RepIdx_inj, rfl⟩)
  refine ⟨π, fun i ↦ ?_⟩
  have hpi : π i = fig1RepIdx i := rfl
  rw [hpi]
  have h0_norm : |(0 : ℝ) / Real.sin (Real.pi / 14) - 0| < 1e-5 := by norm_num
  fin_cases i
  · -- i = 0 -> rep 13 (β -> 0)
    change |weylOrbitValue B (typeDLambda1 7 (by decide) B)
        (typeDOrbitRep 7 (by decide) 13) / Real.sin (Real.pi / 14) - 0| < 1e-5
    rw [typeDOrbitRep_beta 7 (by decide) rfl, weylOrbitValue_typeDLambda1_beta]; exact h0_norm
  · -- i = 1 -> rep 0 (α_1 -> sin(π/14))
    change |weylOrbitValue B (typeDLambda1 7 (by decide) B)
        (typeDOrbitRep 7 (by decide) 0) / Real.sin (Real.pi / 14) - 1| < 1e-5
    rw [typeDOrbitRep_simple 7 (by decide) (by decide),
      weylOrbitValue_typeDLambda1_simple_lt 7 (by decide) B (by decide)]
    exact fig1_sin_close (congrArg Real.sin (by dsimp; push_cast; ring)) fig1_hm1
  · -- i = 2 -> rep 12 (α_13 -> sin(π/14))
    change |weylOrbitValue B (typeDLambda1 7 (by decide) B)
        (typeDOrbitRep 7 (by decide) 12) / Real.sin (Real.pi / 14) - 1| < 1e-5
    rw [typeDOrbitRep_simple 7 (by decide) (by decide),
      weylOrbitValue_typeDLambda1_simple_gt 7 (by decide) B (by decide) (by decide)]
    exact fig1_sin_close (congrArg Real.sin (by dsimp; ring)) fig1_hm1
  · -- i = 3 -> rep 14 (η_1 -> sin(π/14))
    change |weylOrbitValue B (typeDLambda1 7 (by decide) B)
        (typeDOrbitRep 7 (by decide) 14) / Real.sin (Real.pi / 14) - 1| < 1e-5
    rw [typeDOrbitRep_eta 7 (by decide) (by decide) (by decide), weylOrbitValue_typeDLambda1_eta]
    exact fig1_sin_close (congrArg Real.sin (by simp [etaAngleIdx_def]; ring)) fig1_hm1
  · -- i = 4 -> rep 20 (ν_0 -> sin(π/14))
    change |weylOrbitValue B (typeDLambda1 7 (by decide) B)
        (typeDOrbitRep 7 (by decide) 20) / Real.sin (Real.pi / 14) - 1| < 1e-5
    rw [typeDOrbitRep_nu0 7 (by decide) rfl, weylOrbitValue_typeDLambda1_nu_zero]
    exact fig1_sin_close (congrArg Real.sin (by push_cast; ring)) fig1_hm1
  · -- i = 5 -> rep 1 (α_2 -> sin(2π/14))
    change |weylOrbitValue B (typeDLambda1 7 (by decide) B)
        (typeDOrbitRep 7 (by decide) 1) / Real.sin (Real.pi / 14) - 1.94985| < 1e-5
    rw [typeDOrbitRep_simple 7 (by decide) (by decide),
      weylOrbitValue_typeDLambda1_simple_lt 7 (by decide) B (by decide)]
    exact fig1_sin_close (congrArg Real.sin (by dsimp; push_cast; ring)) fig1_hm2
  · -- i = 6 -> rep 11 (α_12 -> sin(2π/14))
    change |weylOrbitValue B (typeDLambda1 7 (by decide) B)
        (typeDOrbitRep 7 (by decide) 11) / Real.sin (Real.pi / 14) - 1.94985| < 1e-5
    rw [typeDOrbitRep_simple 7 (by decide) (by decide),
      weylOrbitValue_typeDLambda1_simple_gt 7 (by decide) B (by decide) (by decide)]
    exact fig1_sin_close (congrArg Real.sin (by dsimp; ring)) fig1_hm2
  · -- i = 7 -> rep 16 (η_3, k=4 -> etaAngleIdx 7 4 = 2)
    change |weylOrbitValue B (typeDLambda1 7 (by decide) B)
        (typeDOrbitRep 7 (by decide) 16) / Real.sin (Real.pi / 14) - 1.94985| < 1e-5
    rw [typeDOrbitRep_eta 7 (by decide) (by decide) (by decide), weylOrbitValue_typeDLambda1_eta]
    exact fig1_sin_close (congrArg Real.sin (by simp [etaAngleIdx_def]; ring)) fig1_hm2
  · -- i = 8 -> rep 21 (ν_2, k=5 -> nuAngleIdx 7 5 = 2)
    change |weylOrbitValue B (typeDLambda1 7 (by decide) B)
        (typeDOrbitRep 7 (by decide) 21) / Real.sin (Real.pi / 14) - 1.94985| < 1e-5
    rw [typeDOrbitRep_nu 7 (by decide) (by decide),
      weylOrbitValue_typeDLambda1_nu _ _ _ _ (by dsimp; omega) (by dsimp; omega)]
    exact fig1_sin_close (congrArg Real.sin (by simp [nuAngleIdx_def]; ring)) fig1_hm2
  · -- i = 9 -> rep 2 (α_3 -> sin(3π/14))
    change |weylOrbitValue B (typeDLambda1 7 (by decide) B)
        (typeDOrbitRep 7 (by decide) 2) / Real.sin (Real.pi / 14) - 2.80194| < 1e-5
    rw [typeDOrbitRep_simple 7 (by decide) (by decide),
      weylOrbitValue_typeDLambda1_simple_lt 7 (by decide) B (by decide)]
    exact fig1_sin_close (congrArg Real.sin (by dsimp; ring)) fig1_hm3
  · -- i = 10 -> rep 10 (α_11 -> sin(3π/14))
    change |weylOrbitValue B (typeDLambda1 7 (by decide) B)
        (typeDOrbitRep 7 (by decide) 10) / Real.sin (Real.pi / 14) - 2.80194| < 1e-5
    rw [typeDOrbitRep_simple 7 (by decide) (by decide),
      weylOrbitValue_typeDLambda1_simple_gt 7 (by decide) B (by decide) (by decide)]
    exact fig1_sin_close (congrArg Real.sin (by dsimp; ring)) fig1_hm3
  · -- i = 11 -> rep 18 (η_5, k=2 -> etaAngleIdx 7 2 = 3)
    change |weylOrbitValue B (typeDLambda1 7 (by decide) B)
        (typeDOrbitRep 7 (by decide) 18) / Real.sin (Real.pi / 14) - 2.80194| < 1e-5
    rw [typeDOrbitRep_eta 7 (by decide) (by decide) (by decide), weylOrbitValue_typeDLambda1_eta]
    exact fig1_sin_close (congrArg Real.sin (by simp [etaAngleIdx_def]; ring)) fig1_hm3
  · -- i = 12 -> rep 23 (ν_4, k=3 -> nuAngleIdx 7 3 = 3)
    change |weylOrbitValue B (typeDLambda1 7 (by decide) B)
        (typeDOrbitRep 7 (by decide) 23) / Real.sin (Real.pi / 14) - 2.80194| < 1e-5
    rw [typeDOrbitRep_nu 7 (by decide) (by decide),
      weylOrbitValue_typeDLambda1_nu _ _ _ _ (by dsimp; omega) (by dsimp; omega)]
    exact fig1_sin_close (congrArg Real.sin (by simp [nuAngleIdx_def]; ring)) fig1_hm3
  · -- i = 13 -> rep 3 (α_4 -> sin(4π/14))
    change |weylOrbitValue B (typeDLambda1 7 (by decide) B)
        (typeDOrbitRep 7 (by decide) 3) / Real.sin (Real.pi / 14) - 3.51351| < 1e-5
    rw [typeDOrbitRep_simple 7 (by decide) (by decide),
      weylOrbitValue_typeDLambda1_simple_lt 7 (by decide) B (by decide)]
    exact fig1_sin_close (congrArg Real.sin (by dsimp; ring)) fig1_hm4
  · -- i = 14 -> rep 9 (α_10 -> sin(4π/14))
    change |weylOrbitValue B (typeDLambda1 7 (by decide) B)
        (typeDOrbitRep 7 (by decide) 9) / Real.sin (Real.pi / 14) - 3.51351| < 1e-5
    rw [typeDOrbitRep_simple 7 (by decide) (by decide),
      weylOrbitValue_typeDLambda1_simple_gt 7 (by decide) B (by decide) (by decide)]
    exact fig1_sin_close (congrArg Real.sin (by dsimp; ring)) fig1_hm4
  · -- i = 15 -> rep 19 (η_6, k=1 -> etaAngleIdx 7 1 = 4)
    change |weylOrbitValue B (typeDLambda1 7 (by decide) B)
        (typeDOrbitRep 7 (by decide) 19) / Real.sin (Real.pi / 14) - 3.51351| < 1e-5
    rw [typeDOrbitRep_eta 7 (by decide) (by decide) (by decide), weylOrbitValue_typeDLambda1_eta]
    exact fig1_sin_close (congrArg Real.sin (by simp [etaAngleIdx_def]; ring)) fig1_hm4
  · -- i = 16 -> rep 25 (ν_6, k=1 -> nuAngleIdx 7 1 = 4)
    change |weylOrbitValue B (typeDLambda1 7 (by decide) B)
        (typeDOrbitRep 7 (by decide) 25) / Real.sin (Real.pi / 14) - 3.51351| < 1e-5
    rw [typeDOrbitRep_nu 7 (by decide) (by decide),
      weylOrbitValue_typeDLambda1_nu _ _ _ _ (by dsimp; omega) (by dsimp; omega)]
    exact fig1_sin_close (congrArg Real.sin (by simp [nuAngleIdx_def]; ring)) fig1_hm4
  · -- i = 17 -> rep 4 (α_5 -> sin(5π/14))
    change |weylOrbitValue B (typeDLambda1 7 (by decide) B)
        (typeDOrbitRep 7 (by decide) 4) / Real.sin (Real.pi / 14) - 4.04892| < 1e-5
    rw [typeDOrbitRep_simple 7 (by decide) (by decide),
      weylOrbitValue_typeDLambda1_simple_lt 7 (by decide) B (by decide)]
    exact fig1_sin_close (congrArg Real.sin (by dsimp; ring)) fig1_hm5
  · -- i = 18 -> rep 8 (α_9 -> sin(5π/14))
    change |weylOrbitValue B (typeDLambda1 7 (by decide) B)
        (typeDOrbitRep 7 (by decide) 8) / Real.sin (Real.pi / 14) - 4.04892| < 1e-5
    rw [typeDOrbitRep_simple 7 (by decide) (by decide),
      weylOrbitValue_typeDLambda1_simple_gt 7 (by decide) B (by decide) (by decide)]
    exact fig1_sin_close (congrArg Real.sin (by dsimp; ring)) fig1_hm5
  · -- i = 19 -> rep 17 (η_4, k=3 -> etaAngleIdx 7 3 = 5)
    change |weylOrbitValue B (typeDLambda1 7 (by decide) B)
        (typeDOrbitRep 7 (by decide) 17) / Real.sin (Real.pi / 14) - 4.04892| < 1e-5
    rw [typeDOrbitRep_eta 7 (by decide) (by decide) (by decide), weylOrbitValue_typeDLambda1_eta]
    exact fig1_sin_close (congrArg Real.sin (by simp [etaAngleIdx_def]; ring)) fig1_hm5
  · -- i = 20 -> rep 24 (ν_5, k=2 -> nuAngleIdx 7 2 = 5)
    change |weylOrbitValue B (typeDLambda1 7 (by decide) B)
        (typeDOrbitRep 7 (by decide) 24) / Real.sin (Real.pi / 14) - 4.04892| < 1e-5
    rw [typeDOrbitRep_nu 7 (by decide) (by decide),
      weylOrbitValue_typeDLambda1_nu _ _ _ _ (by dsimp; omega) (by dsimp; omega)]
    exact fig1_sin_close (congrArg Real.sin (by simp [nuAngleIdx_def]; ring)) fig1_hm5
  · -- i = 21 -> rep 5 (α_6 -> sin(6π/14))
    change |weylOrbitValue B (typeDLambda1 7 (by decide) B)
        (typeDOrbitRep 7 (by decide) 5) / Real.sin (Real.pi / 14) - 4.38129| < 1e-5
    rw [typeDOrbitRep_simple 7 (by decide) (by decide),
      weylOrbitValue_typeDLambda1_simple_lt 7 (by decide) B (by decide)]
    exact fig1_sin_close (congrArg Real.sin (by dsimp; ring)) fig1_hm6
  · -- i = 22 -> rep 7 (α_8 -> sin(6π/14))
    change |weylOrbitValue B (typeDLambda1 7 (by decide) B)
        (typeDOrbitRep 7 (by decide) 7) / Real.sin (Real.pi / 14) - 4.38129| < 1e-5
    rw [typeDOrbitRep_simple 7 (by decide) (by decide),
      weylOrbitValue_typeDLambda1_simple_gt 7 (by decide) B (by decide) (by decide)]
    exact fig1_sin_close (congrArg Real.sin (by dsimp; ring)) fig1_hm6
  · -- i = 23 -> rep 15 (η_2, k=5 -> etaAngleIdx 7 5 = 6)
    change |weylOrbitValue B (typeDLambda1 7 (by decide) B)
        (typeDOrbitRep 7 (by decide) 15) / Real.sin (Real.pi / 14) - 4.38129| < 1e-5
    rw [typeDOrbitRep_eta 7 (by decide) (by decide) (by decide), weylOrbitValue_typeDLambda1_eta]
    exact fig1_sin_close (congrArg Real.sin (by simp [etaAngleIdx_def]; ring)) fig1_hm6
  · -- i = 24 -> rep 22 (ν_3, k=4 -> nuAngleIdx 7 4 = 6)
    change |weylOrbitValue B (typeDLambda1 7 (by decide) B)
        (typeDOrbitRep 7 (by decide) 22) / Real.sin (Real.pi / 14) - 4.38129| < 1e-5
    rw [typeDOrbitRep_nu 7 (by decide) (by decide),
      weylOrbitValue_typeDLambda1_nu _ _ _ _ (by dsimp; omega) (by dsimp; omega)]
    exact fig1_sin_close (congrArg Real.sin (by simp [nuAngleIdx_def]; ring)) fig1_hm6
  · -- i = 25 -> rep 6 (α_7 -> 1)
    change |weylOrbitValue B (typeDLambda1 7 (by decide) B)
        (typeDOrbitRep 7 (by decide) 6) / Real.sin (Real.pi / 14) - 4.49396| < 1e-5
    rw [typeDOrbitRep_simple 7 (by decide) (by decide),
      show (⟨((6 : Fin 26) : ℕ), by decide⟩ : Fin (2 * 7)) = ⟨7 - 1, by omega⟩ from rfl,
      weylOrbitValue_typeDLambda1_simple_n_sub_one]
    exact fig1_hm7

end Figure1Verification

end Papers.arxiv_2606_23887
