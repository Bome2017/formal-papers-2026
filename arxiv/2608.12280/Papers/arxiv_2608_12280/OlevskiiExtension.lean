module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Liehr, Mitchell A. Taylor, Peiyang
   Yu, "Grothendieck's theorem for Bessel sequences", arXiv:2608.12280,
   https://arxiv.org/abs/2608.12280v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_12280.BesselGram
public import Papers.arxiv_2608_12280.IntervalRescaling

import Papers.arxiv_2608_12280.CountableGram

/-!
# Sharp Solution to Olevskii's Orthonormal Extension Problem (`arXiv:2608.12280v1`)

This module formalizes Olevskii's pointwise-controlled orthonormal extension theorem, the
optimality of the extension bound $\lambda([0, 1] \setminus E)^{-1/2}$, and the Kaczmarz--Steinhaus
/ Schur orthonormal extension characterization in Lukas Liehr, Mitchell A. Taylor, and Peiyang Yu,
*Grothendieck's theorem for Bessel sequences* (`arXiv:2608.12280v1`).

Given a Lebesgue measurable subset $E \subseteq [0, 1]$ whose complement $A = [0, 1] \setminus E$
has positive Lebesgue measure $\nu = \lambda(A) > 0$, and a Bessel sequence
$\{u_j\}_{j \in \mathbb{N}} \subseteq L^2(E)$ with Bessel bound $1$:

1. **Complement $L^\infty(A)$ Gram Defect Realization**:
   The Gram matrix $G_u = (\langle u_j, u_k \rangle_{L^2(E)})_{j, k \in \mathbb{N}}$ satisfies
   $0 \le (G_u)_N \le I_N$ on all leading principal submatrices, so $D = I - G_u$ satisfies
   $0 \le D_N \le I_N$ for all $N \in \mathbb{N}$. Countable unit-ball $L^\infty([0, 1])$
   realization and cumulative-distribution rescaling onto $A$ yield $\{v_j\}_{j \in \mathbb{N}}
   \subseteq L^\infty(A)$ with $\|v_j\|_{L^\infty(A)} \le 1 / \sqrt{\nu}$ and
   $\langle v_j, v_k \rangle_{L^2(A)} = \delta_{jk} - \langle u_j, u_k \rangle_{L^2(E)}$.
2. **Sharp Orthonormal Extension and Constant Optimality**:
   Piecewise indicator gluing of $u_j$ on $E$ and $v_j$ on $A$ yields an orthonormal system
   $\{\phi_j\}_{j \in \mathbb{N}} \subseteq L^2([0, 1])$ satisfying $\phi_j|_E = u_j$ and
   $\|\phi_j\|_{L^\infty([0, 1] \setminus E)} \le \lambda([0, 1] \setminus E)^{-1/2}$, which is the
   least admissible constant for every Lebesgue measurable $E \subseteq [0, 1]$ with
   $\lambda(A) > 0$.
3. **Kaczmarz--Steinhaus / Schur Characterization and Null-Complement Sharpness**:
   Without the $L^\infty$ bound, contractive $L^2$ restriction combines with orthonormal extension
   to characterize orthonormal extendability via the Bessel bound $1$, while $u = 0$ refutes
   orthonormal extendability whenever $\lambda([0, 1] \setminus E) = 0$.
4. **Concrete Dyadic Bessel Witness on $E = [0, 1/2]$**:
   Unnormalized indicators of $[2^{-(j+2)}, 2^{-(j+1)}) \subseteq [0, 1/2]$ form a concrete
   non-zero, non-orthonormal Bessel sequence with bound $1$ in $L^2([0, 1/2])$ admitting an
   orthonormal extension to $L^2([0, 1])$ bounded on $(1/2, 1]$ by the optimal constant $\sqrt{2}$.

## Main declarations (`Papers.arxiv_2608_12280.InnerProductSpace`)

- **Complement $L^\infty([0, 1] \setminus E)$ Gram defect realization**:
  `exists_complement_lpTop_defect_rclike`, `exists_complement_lpTop_defect`.
- **Olevskii's orthonormal extension theorem and constant optimality**:
  `olevskii_orthonormal_extension`, `olevskii_orthonormal_extension_besselSequenceBoundOne`,
  `olevskii_orthonormal_extension_countable`,
  `ofReal_inv_sqrt_volume_le_eLpNorm_of_norm_eq_one_of_restrictLp2_eq_zero`,
  `inv_sqrt_volume_le_of_olevskii_extension_const`, `isLeast_olevskii_extension_const`,
  `isLeast_olevskii_extension_const_memLp`.
- **Kaczmarz--Steinhaus / Schur characterization and null-complement sharpness**:
  `isBesselSeqBoundOne_of_orthonormal_extension_family`,
  `isBesselSeqBoundOne_of_orthonormal_extension`,
  `exists_orthonormal_extension_iff_isBesselSeqBoundOne`,
  `exists_orthonormal_extension_iff_besselSequenceBoundOne`,
  `not_exists_orthonormal_extension_zero_of_volume_diff_eq_zero`,
  `not_exists_orthonormal_extension_zero_self`,
  `forall_isBesselSeqBoundOne_exists_orthonormal_extension_iff`.
- **Concrete dyadic Bessel sequence on $E = [0, 1/2]$**:
  `isBesselSeqBoundOne_of_pairwise_ortho_of_norm_le_one`, `halfIntervalSet`, `halfIntervalSet_def`,
  `measurableSet_halfIntervalSet`, `halfIntervalSet_subset_Icc`, `diff_halfIntervalSet_eq_Ioc`,
  `volume_Icc_diff_halfIntervalSet`, `volume_Icc_diff_halfIntervalSet_pos`,
  `volume_real_Icc_diff_halfIntervalSet`, `inv_sqrt_volume_real_diff_halfIntervalSet`,
  `dyadicHalfCell`, `dyadicHalfCell_def`, `measurableSet_dyadicHalfCell`,
  `dyadicHalfCell_subset_halfIntervalSet`, `volume_restrict_halfIntervalSet_dyadicHalfCell`,
  `volume_restrict_halfIntervalSet_dyadicHalfCell_ne_top`, `pairwise_disjoint_dyadicHalfCell`,
  `dyadicHalfBesselSeq`, `dyadicHalfBesselSeq_def`, `norm_sq_dyadicHalfBesselSeq`,
  `norm_dyadicHalfBesselSeq`, `dyadicHalfBesselSeq_ne_zero`, `norm_dyadicHalfBesselSeq_lt_one`,
  `pairwise_ortho_dyadicHalfBesselSeq`, `isBesselSeqBoundOne_dyadicHalfBesselSeq`,
  `not_orthonormal_dyadicHalfBesselSeq`, `exists_orthonormal_extension_dyadicHalfBesselSeq`,
  `isLeast_olevskii_extension_const_halfIntervalSet`.

## Source correspondence

From `paper.tex` (`arXiv:2608.12280v1`):

- Section 1.5 (`\label{Olevskii extension}`, lines 187–225 & 242) and proof of `\label{thm:main2}`
  (lines 702–733): `exists_complement_lpTop_defect_rclike`, `exists_complement_lpTop_defect`,
  `isBesselSeqBoundOne_of_orthonormal_extension`,
  `exists_orthonormal_extension_iff_isBesselSeqBoundOne`.
- `\label{thm:main2}` (lines 226–240 & 701–778): `olevskii_orthonormal_extension`,
  `olevskii_orthonormal_extension_besselSequenceBoundOne`,
  `olevskii_orthonormal_extension_countable`,
  `ofReal_inv_sqrt_volume_le_eLpNorm_of_norm_eq_one_of_restrictLp2_eq_zero`,
  `inv_sqrt_volume_le_of_olevskii_extension_const`, `isLeast_olevskii_extension_const`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_12280

open _root_.InnerProductSpace _root_.MeasureTheory Set
open scoped ENNReal _root_.InnerProductSpace Papers.arxiv_2608_12280.MeasureTheory

namespace InnerProductSpace

/-! ### 1. Complement $L^\infty([0, 1] \setminus E)$ Gram Defect Realization -/

section ComplementDefect

/-- Over any `RCLike` field `𝕜`, for a subset `E ⊆ ℝ` whose relative complement
`A = [0, 1] \ E` in `[0, 1]` has positive Lebesgue measure and a sequence `u : ℕ → L^2(E; 𝕜)`
satisfying `IsBesselSeqBoundOne 𝕜 u`, there exists a sequence `v : ℕ → L^\infty(A; 𝕜)` uniformly
bounded in `L^\infty(A)` by `1 / √(λ(A))` whose `L^2(A)` inner products realize the Gram defect
`δ_{jk} - ⟪u j, u k⟫_𝕜`. -/
theorem exists_complement_lpTop_defect_rclike
    {𝕜 : Type*} [RCLike 𝕜] {E : Set ℝ} (hA_pos : 0 < volume (Set.Icc (0 : ℝ) 1 \ E))
    {u : ℕ → Lp 𝕜 2 (volume.restrict E)} (hu : IsBesselSeqBoundOne 𝕜 u) :
    ∃ v : ℕ → Lp 𝕜 ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1 \ E)),
      (∀ j : ℕ, ‖v j‖ ≤ 1 / Real.sqrt (volume.real (Set.Icc (0 : ℝ) 1 \ E))) ∧
      (∀ j k : ℕ, ⟪MeasureTheory.lpTopToLp2 (v j), MeasureTheory.lpTopToLp2 (v k)⟫_𝕜 =
        (if j = k then 1 else 0) - ⟪u j, u k⟫_𝕜) ∧
      ∀ j k : ℕ,
        ∫ x in Set.Icc (0 : ℝ) 1 \ E, (v j : ℝ → 𝕜) x * star ((v k : ℝ → 𝕜) x) =
          (if j = k then 1 else 0) - ⟪u k, u j⟫_𝕜 := by
  have hh := isBesselSeqBoundOne_nat_iff_principalSubmatrix.mp hu
  obtain ⟨f, hf_norm, -, hf_eq⟩ := countable_gram_realization_identityMinusKernel_lpTop_rclike hh
  obtain ⟨v, hv_norm, -, hv_int⟩ :=
    MeasureTheory.exists_lpTop_rescale_subset_general Set.sdiff_subset hA_pos f
  refine ⟨v, fun j ↦ ?_, fun j k ↦ ?_, fun j k ↦ ?_⟩
  · rw [hv_norm j]
    exact mul_le_of_le_one_right (div_nonneg zero_le_one (Real.sqrt_nonneg _)) (hf_norm j)
  · rw [MeasureTheory.inner_lpTopToLp2_eq_integral, hv_int k j, ← hf_eq k j, paperGram_apply]
    by_cases hjk : j = k <;> simp [hjk, eq_comm]
  · rw [hv_int j k, ← hf_eq j k, paperGram_apply]

/-- Complement $L^\infty([0, 1] \setminus E)$ Gram defect realization: for any subset `E ⊆ ℝ`
with `0 < volume ([0, 1] \ E)` and any countable Bessel sequence `u : ℕ → L^2(E; ℂ)` with Bessel
bound `1`, there exists `v : ℕ → L^\infty([0, 1] \ E; ℂ)` bounded in `L^\infty` norm by
`1 / √(volume.real ([0, 1] \ E))` satisfying
`⟪lpTopToLp2 (v j), lpTopToLp2 (v k)⟫_ℂ = (if j = k then 1 else 0) - ⟪u j, u k⟫_ℂ` for all
`j, k : ℕ`. -/
theorem exists_complement_lpTop_defect
    {E : Set ℝ} (hA_pos : 0 < volume (Set.Icc (0 : ℝ) 1 \ E))
    {u : ℕ → Lp ℂ 2 (volume.restrict E)} (hu : IsBesselSeqBoundOne ℂ u) :
    ∃ v : ℕ → Lp ℂ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1 \ E)),
      (∀ j : ℕ, ‖v j‖ ≤ 1 / Real.sqrt (volume.real (Set.Icc (0 : ℝ) 1 \ E))) ∧
      ∀ j k : ℕ, ⟪MeasureTheory.lpTopToLp2 (v j), MeasureTheory.lpTopToLp2 (v k)⟫_ℂ =
        (if j = k then 1 else 0) - ⟪u j, u k⟫_ℂ := by
  obtain ⟨v, hv_norm, hv_inner, -⟩ := exists_complement_lpTop_defect_rclike hA_pos hu
  exact ⟨v, hv_norm, hv_inner⟩

end ComplementDefect

/-! ### 2. Olevskii's Orthonormal Extension Theorem and Constant Optimality -/

section OlevskiiExtension

/-- **Sharp solution to Olevskii's orthonormal extension problem**: let `E ⊆ [0, 1]` be Lebesgue
measurable (`NullMeasurableSet E volume`) such that `[0, 1] \ E` has positive Lebesgue measure, and
let `u : ℕ → L^2(E; ℂ)` be a Bessel sequence with Bessel bound `1`. Then there exists an
orthonormal sequence `φ : ℕ → L^2([0, 1]; ℂ)` whose `L^2` restriction to `E` equals `u` and whose
restriction to `[0, 1] \ E` belongs to `L^\infty([0, 1] \ E)` with essential supremum norm bounded
by `1 / √(volume.real ([0, 1] \ E))`. -/
theorem olevskii_orthonormal_extension
    {E : Set ℝ} (hE_meas : NullMeasurableSet E volume) (hE_sub : E ⊆ Set.Icc (0 : ℝ) 1)
    (hA_pos : 0 < volume (Set.Icc (0 : ℝ) 1 \ E))
    {u : ℕ → Lp ℂ 2 (volume.restrict E)} (hu : IsBesselSeqBoundOne ℂ u) :
    ∃ φ : ℕ → Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)),
      Orthonormal ℂ φ ∧
      (∀ j : ℕ, MeasureTheory.restrictLp2 hE_sub (φ j) = u j) ∧
      (∀ j : ℕ, MemLp (φ j) ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1 \ E))) ∧
      ∀ j : ℕ, eLpNorm (φ j) ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1 \ E)) ≤
        ENNReal.ofReal (1 / Real.sqrt (volume.real (Set.Icc (0 : ℝ) 1 \ E))) := by
  obtain ⟨v, hv_norm, hv_inner⟩ := exists_complement_lpTop_defect hA_pos hu
  refine ⟨fun j ↦ MeasureTheory.glueComplementLp2 hE_meas hE_sub (u j) (v j), ?_,
    fun j ↦ MeasureTheory.restrictLp2_glueComplementLp2 hE_meas hE_sub (u j) (v j),
    fun j ↦ MeasureTheory.memLp_top_glueComplementLp2_diff hE_meas hE_sub (u j) (v j),
    fun j ↦ (MeasureTheory.eLpNorm_glueComplementLp2_diff_le hE_meas hE_sub (u j) (v j)).trans
      (ENNReal.ofReal_le_ofReal (hv_norm j))⟩
  rw [orthonormal_iff_ite]; intro j k
  rw [MeasureTheory.inner_glueComplementLp2, hv_inner, add_sub_cancel]

/-- Olevskii's orthonormal extension theorem formulated in terms of `BesselSequenceBoundOne`. -/
theorem olevskii_orthonormal_extension_besselSequenceBoundOne
    {E : Set ℝ} (hE_meas : NullMeasurableSet E volume) (hE_sub : E ⊆ Set.Icc (0 : ℝ) 1)
    (hA_pos : 0 < volume (Set.Icc (0 : ℝ) 1 \ E))
    {u : ℕ → Lp ℂ 2 (volume.restrict E)} (hu : BesselSequenceBoundOne u) :
    ∃ φ : ℕ → Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)),
      Orthonormal ℂ φ ∧
      (∀ j : ℕ, MeasureTheory.restrictLp2 hE_sub (φ j) = u j) ∧
      (∀ j : ℕ, MemLp (φ j) ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1 \ E))) ∧
      ∀ j : ℕ, eLpNorm (φ j) ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1 \ E)) ≤
        ENNReal.ofReal (1 / Real.sqrt (volume.real (Set.Icc (0 : ℝ) 1 \ E))) :=
  olevskii_orthonormal_extension hE_meas hE_sub hA_pos
    (besselSequenceBoundOne_iff_isBesselSeqBoundOne.mp hu)

/-- Olevskii's orthonormal extension theorem for any countable index type `ι` (including finite
families `Fin N` and singletons): any Bessel family `u : ι → L^2(E; ℂ)` with bound `1` extends to
an orthonormal family `φ : ι → L^2([0, 1]; ℂ)` uniformly bounded on `[0, 1] \ E` by
`1 / √(volume.real ([0, 1] \ E))`. -/
theorem olevskii_orthonormal_extension_countable
    {ι : Type*} [Countable ι] {E : Set ℝ} (hE_meas : NullMeasurableSet E volume)
    (hE_sub : E ⊆ Set.Icc (0 : ℝ) 1) (hA_pos : 0 < volume (Set.Icc (0 : ℝ) 1 \ E))
    {u : ι → Lp ℂ 2 (volume.restrict E)} (hu : IsBesselSeqBoundOne ℂ u) :
    ∃ φ : ι → Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)),
      Orthonormal ℂ φ ∧
      (∀ i : ι, MeasureTheory.restrictLp2 hE_sub (φ i) = u i) ∧
      (∀ i : ι, MemLp (φ i) ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1 \ E))) ∧
      ∀ i : ι, eLpNorm (φ i) ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1 \ E)) ≤
        ENNReal.ofReal (1 / Real.sqrt (volume.real (Set.Icc (0 : ℝ) 1 \ E))) := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat ι
  let u' : ℕ → Lp ℂ 2 (volume.restrict E) :=
    fun n ↦ if h : ∃ i : ι, e i = n then u h.choose else 0
  have hu' : IsBesselSeqBoundOne ℂ u' := by
    rw [isBesselSeqBoundOne_iff]; intro F c
    let S : Finset ℕ := F.filter fun n ↦ ∃ i : ι, e i = n
    have hS_sub : S ⊆ F := Finset.filter_subset _ F
    have hsum_vec : ∑ n ∈ F, c n • u' n = ∑ n ∈ S, c n • u' n :=
      (Finset.sum_subset hS_sub fun n hnF hnS ↦ by
        simp [u', show ¬ ∃ i : ι, e i = n by simpa [S, hnF] using hnS]).symm
    let idx : {n // n ∈ S} → ι := fun n ↦ ((Finset.mem_filter.mp n.2).2).choose
    have hidx_spec : ∀ n : {n // n ∈ S}, e (idx n) = n.1 :=
      fun n ↦ ((Finset.mem_filter.mp n.2).2).choose_spec
    have hidx_inj : Function.Injective idx := fun n₁ n₂ h ↦
      Subtype.ext ((hidx_spec n₁).symm.trans (by rw [h, hidx_spec n₂]))
    let emb : {n // n ∈ S} ↪ ι := ⟨idx, hidx_inj⟩
    let d : ι → ℂ := fun i ↦ if h : ∃ n : {n // n ∈ S}, idx n = i then c h.choose.1 else 0
    have hd_eq : ∀ n : {n // n ∈ S}, d (idx n) = c n.1 := fun n ↦ by
      have hex : ∃ n' : {n // n ∈ S}, idx n' = idx n := ⟨n, rfl⟩
      simp only [d, hex, ↓reduceDIte]
      exact congrArg (fun z : {n // n ∈ S} ↦ c z.1) (hidx_inj hex.choose_spec)
    have hu'_eq : ∀ n : {n // n ∈ S}, u' n.1 = u (idx n) := fun n ↦ by
      have hex : ∃ i : ι, e i = n.1 := (Finset.mem_filter.mp n.2).2
      simp only [u', hex, ↓reduceDIte]; rfl
    have hvec2 : ∑ n ∈ S, c n • u' n = ∑ i ∈ Finset.univ.map emb, d i • u i := by
      rw [← Finset.sum_attach S, Finset.sum_map]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [emb]; rw [Function.Embedding.coeFn_mk, hd_eq n, hu'_eq n]
    have hnorm2 : ∑ i ∈ Finset.univ.map emb, ‖d i‖ ^ 2 = ∑ n ∈ S, ‖c n‖ ^ 2 := by
      rw [Finset.sum_map, ← Finset.sum_attach S]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [emb]; rw [Function.Embedding.coeFn_mk, hd_eq n]
    rw [hsum_vec, hvec2]
    exact (isBesselSeqBoundOne_iff.mp hu (Finset.univ.map emb) d).trans
      (hnorm2.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ sq_nonneg _))
  obtain ⟨ψ, hψ_ortho, hψ_E, hψ_mem, hψ_top⟩ :=
    olevskii_orthonormal_extension hE_meas hE_sub hA_pos hu'
  refine ⟨ψ ∘ e, hψ_ortho.comp e he, fun i ↦ ?_, fun i ↦ hψ_mem (e i), fun i ↦ hψ_top (e i)⟩
  have hex : ∃ i' : ι, e i' = e i := ⟨i, rfl⟩
  dsimp only [Function.comp_apply]; rw [hψ_E (e i)]; simp only [u', hex, ↓reduceDIte]
  exact congrArg u (he hex.choose_spec)

/-- Extended-real optimality lower bound on `[0, 1] \ E`: any unit vector `φ ∈ L^2([0, 1]; ℂ)`
whose `L^2` restriction to `E` vanishes satisfies
`ENNReal.ofReal (1 / √(volume.real ([0, 1] \ E))) ≤ eLpNorm φ ⊤ (volume.restrict ([0, 1] \ E))`. -/
theorem ofReal_inv_sqrt_volume_le_eLpNorm_of_norm_eq_one_of_restrictLp2_eq_zero
    {E : Set ℝ} (hE_meas : NullMeasurableSet E volume) (hE_sub : E ⊆ Set.Icc (0 : ℝ) 1)
    (hA_pos : 0 < volume (Set.Icc (0 : ℝ) 1 \ E))
    {φ : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))}
    (hφ_norm : ‖φ‖ = 1) (hφ_E : MeasureTheory.restrictLp2 hE_sub φ = 0) :
    ENNReal.ofReal (1 / Real.sqrt (volume.real (Set.Icc (0 : ℝ) 1 \ E))) ≤
      eLpNorm φ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1 \ E)) := by
  by_cases htop : eLpNorm φ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1 \ E)) = ⊤
  · rw [htop]; exact le_top
  · rw [← ENNReal.ofReal_toReal htop]
    exact ENNReal.ofReal_le_ofReal
      (MeasureTheory.inv_sqrt_volume_le_of_norm_eq_one_of_restrictLp2_eq_zero hE_meas hE_sub
        hA_pos hφ_norm hφ_E (ENNReal.ofReal_toReal htop).symm.le)

/-- Optimality of `1 / √(volume.real ([0, 1] \ E))` for every Lebesgue measurable `E ⊆ [0, 1]`
with `0 < volume ([0, 1] \ E)`: any constant `C : ℝ` uniformly bounding the `L^\infty([0, 1] \ E)`
norms of orthonormal extensions for all Bessel sequences `u : ℕ → L^2(E; ℂ)` with bound `1`
satisfies `1 / √(volume.real ([0, 1] \ E)) ≤ C`. -/
theorem inv_sqrt_volume_le_of_olevskii_extension_const
    {E : Set ℝ} (hE_meas : NullMeasurableSet E volume) (hE_sub : E ⊆ Set.Icc (0 : ℝ) 1)
    (hA_pos : 0 < volume (Set.Icc (0 : ℝ) 1 \ E)) {C : ℝ}
    (hC : ∀ u : ℕ → Lp ℂ 2 (volume.restrict E), IsBesselSeqBoundOne ℂ u →
      ∃ φ : ℕ → Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)),
        Orthonormal ℂ φ ∧
        (∀ j : ℕ, MeasureTheory.restrictLp2 hE_sub (φ j) = u j) ∧
        ∀ j : ℕ, eLpNorm (φ j) ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1 \ E)) ≤
          ENNReal.ofReal C) :
    1 / Real.sqrt (volume.real (Set.Icc (0 : ℝ) 1 \ E)) ≤ C := by
  obtain ⟨φ, hφ_ortho, hφ_E, hφ_top⟩ := hC 0 isBesselSeqBoundOne_zero
  exact MeasureTheory.inv_sqrt_volume_le_of_norm_eq_one_of_restrictLp2_eq_zero
    hE_meas hE_sub hA_pos (hφ_ortho.1 0) (by simpa using hφ_E 0) (hφ_top 0)

/-- For every Lebesgue measurable `E ⊆ [0, 1]` with `0 < volume ([0, 1] \ E)`, the quantity
`1 / √(volume.real ([0, 1] \ E))` is the least real constant `C` for which every Bessel sequence
`u : ℕ → L^2(E; ℂ)` with bound `1` admits an orthonormal extension `φ : ℕ → L^2([0, 1]; ℂ)`
satisfying `eLpNorm (φ j) ⊤ (volume.restrict ([0, 1] \ E)) ≤ ENNReal.ofReal C` for all `j : ℕ`. -/
theorem isLeast_olevskii_extension_const
    {E : Set ℝ} (hE_meas : NullMeasurableSet E volume) (hE_sub : E ⊆ Set.Icc (0 : ℝ) 1)
    (hA_pos : 0 < volume (Set.Icc (0 : ℝ) 1 \ E)) :
    IsLeast
      {C : ℝ | ∀ u : ℕ → Lp ℂ 2 (volume.restrict E), IsBesselSeqBoundOne ℂ u →
        ∃ φ : ℕ → Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)),
          Orthonormal ℂ φ ∧
          (∀ j : ℕ, MeasureTheory.restrictLp2 hE_sub (φ j) = u j) ∧
          ∀ j : ℕ, eLpNorm (φ j) ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1 \ E)) ≤
            ENNReal.ofReal C}
      (1 / Real.sqrt (volume.real (Set.Icc (0 : ℝ) 1 \ E))) := by
  refine ⟨fun u hu ↦ ?_, fun C hC ↦
    inv_sqrt_volume_le_of_olevskii_extension_const hE_meas hE_sub hA_pos hC⟩
  obtain ⟨φ, hφ_ortho, hφ_E, -, hφ_top⟩ := olevskii_orthonormal_extension hE_meas hE_sub hA_pos hu
  exact ⟨φ, hφ_ortho, hφ_E, hφ_top⟩

/-- Sharpness of `1 / √(volume.real ([0, 1] \ E))` when `MemLp (φ j) ⊤` on `[0, 1] \ E` is
explicitly included in the admissible-constant condition. -/
theorem isLeast_olevskii_extension_const_memLp
    {E : Set ℝ} (hE_meas : NullMeasurableSet E volume) (hE_sub : E ⊆ Set.Icc (0 : ℝ) 1)
    (hA_pos : 0 < volume (Set.Icc (0 : ℝ) 1 \ E)) :
    IsLeast
      {C : ℝ | ∀ u : ℕ → Lp ℂ 2 (volume.restrict E), IsBesselSeqBoundOne ℂ u →
        ∃ φ : ℕ → Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)),
          Orthonormal ℂ φ ∧
          (∀ j : ℕ, MeasureTheory.restrictLp2 hE_sub (φ j) = u j) ∧
          (∀ j : ℕ, MemLp (φ j) ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1 \ E))) ∧
          ∀ j : ℕ, eLpNorm (φ j) ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1 \ E)) ≤
            ENNReal.ofReal C}
      (1 / Real.sqrt (volume.real (Set.Icc (0 : ℝ) 1 \ E))) := by
  refine ⟨fun u hu ↦ olevskii_orthonormal_extension hE_meas hE_sub hA_pos hu, fun C hC ↦
    inv_sqrt_volume_le_of_olevskii_extension_const hE_meas hE_sub hA_pos fun u hu ↦ ?_⟩
  obtain ⟨φ, hφ_ortho, hφ_E, -, hφ_top⟩ := hC u hu
  exact ⟨φ, hφ_ortho, hφ_E, hφ_top⟩

end OlevskiiExtension

/-! ### 3. Kaczmarz--Steinhaus / Schur Orthonormal Extension Characterization -/

section SchurOrthonormalExtension

/-- General necessity of the Bessel bound `1` for orthonormal extension across arbitrary subsets
`E ⊆ S ⊆ ℝ` and index types `ι`: if `u : ι → L^2(E; ℂ)` is the `L^2` restriction of an orthonormal
family `φ : ι → L^2(S; ℂ)`, then `IsBesselSeqBoundOne ℂ u`. -/
theorem isBesselSeqBoundOne_of_orthonormal_extension_family
    {ι : Type*} {S E : Set ℝ} (hES : E ⊆ S) {u : ι → Lp ℂ 2 (volume.restrict E)}
    (hext : ∃ φ : ι → Lp ℂ 2 (volume.restrict S),
      Orthonormal ℂ φ ∧ ∀ j : ι, MeasureTheory.restrictLp2 hES (φ j) = u j) :
    IsBesselSeqBoundOne ℂ u := by
  obtain ⟨φ, hφ, hφu⟩ := hext
  have hmap := orthonormal_isBesselSeqBoundOne_of_opNorm_le_one hφ
    (MeasureTheory.restrictLp2 hES) (MeasureTheory.norm_restrictLp2_le_one hES)
  rwa [show (fun j ↦ MeasureTheory.restrictLp2 hES (φ j)) = u from funext hφu] at hmap

/-- Necessity of the Bessel condition for orthonormal extension from any subset `E ⊆ [0, 1]`
(without measurability or positive-measure assumptions on `[0, 1] \ E`): if `u : ℕ → L^2(E; ℂ)`
extends to an orthonormal sequence in `L^2([0, 1]; ℂ)`, then `IsBesselSeqBoundOne ℂ u`. -/
theorem isBesselSeqBoundOne_of_orthonormal_extension
    {E : Set ℝ} (hE_sub : E ⊆ Set.Icc (0 : ℝ) 1) {u : ℕ → Lp ℂ 2 (volume.restrict E)}
    (hext : ∃ φ : ℕ → Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)),
      Orthonormal ℂ φ ∧ ∀ j : ℕ, MeasureTheory.restrictLp2 hE_sub (φ j) = u j) :
    IsBesselSeqBoundOne ℂ u :=
  isBesselSeqBoundOne_of_orthonormal_extension_family hE_sub hext

/-- **Kaczmarz--Steinhaus / Schur orthonormal extension criterion**: for a Lebesgue measurable
subset `E ⊆ [0, 1]` with `0 < volume ([0, 1] \ E)`, a sequence `u : ℕ → L^2(E; ℂ)` extends to an
orthonormal sequence in `L^2([0, 1]; ℂ)` if and only if `u` is a Bessel sequence with Bessel
bound `1`. -/
theorem exists_orthonormal_extension_iff_isBesselSeqBoundOne
    {E : Set ℝ} (hE_meas : NullMeasurableSet E volume) (hE_sub : E ⊆ Set.Icc (0 : ℝ) 1)
    (hA_pos : 0 < volume (Set.Icc (0 : ℝ) 1 \ E)) {u : ℕ → Lp ℂ 2 (volume.restrict E)} :
    (∃ φ : ℕ → Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)),
      Orthonormal ℂ φ ∧ ∀ j : ℕ, MeasureTheory.restrictLp2 hE_sub (φ j) = u j) ↔
      IsBesselSeqBoundOne ℂ u := by
  refine ⟨isBesselSeqBoundOne_of_orthonormal_extension hE_sub, fun hu ↦ ?_⟩
  obtain ⟨φ, hφ_ortho, hφ_E, -, -⟩ := olevskii_orthonormal_extension hE_meas hE_sub hA_pos hu
  exact ⟨φ, hφ_ortho, hφ_E⟩

/-- Kaczmarz--Steinhaus / Schur orthonormal extension criterion stated in terms of
`BesselSequenceBoundOne`. -/
theorem exists_orthonormal_extension_iff_besselSequenceBoundOne
    {E : Set ℝ} (hE_meas : NullMeasurableSet E volume) (hE_sub : E ⊆ Set.Icc (0 : ℝ) 1)
    (hA_pos : 0 < volume (Set.Icc (0 : ℝ) 1 \ E)) {u : ℕ → Lp ℂ 2 (volume.restrict E)} :
    (∃ φ : ℕ → Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)),
      Orthonormal ℂ φ ∧ ∀ j : ℕ, MeasureTheory.restrictLp2 hE_sub (φ j) = u j) ↔
      BesselSequenceBoundOne u :=
  (exists_orthonormal_extension_iff_isBesselSeqBoundOne hE_meas hE_sub hA_pos).trans
    besselSequenceBoundOne_iff_isBesselSeqBoundOne.symm

/-- Null-complement obstruction: whenever `E ⊆ [0, 1]` satisfies `volume ([0, 1] \ E) = 0`, the
zero Bessel sequence `0 : ℕ → L^2(E; ℂ)` admits no orthonormal extension to `L^2([0, 1]; ℂ)`. -/
theorem not_exists_orthonormal_extension_zero_of_volume_diff_eq_zero
    {E : Set ℝ} (hE_sub : E ⊆ Set.Icc (0 : ℝ) 1) (hA_zero : volume (Set.Icc (0 : ℝ) 1 \ E) = 0) :
    ¬ ∃ φ : ℕ → Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)),
      Orthonormal ℂ φ ∧ ∀ j : ℕ, MeasureTheory.restrictLp2 hE_sub (φ j) = 0 := by
  rintro ⟨φ, hφ_ortho, hφ_E⟩
  let g : ℝ → ℂ := φ 0
  have hg_E : g =ᵐ[volume.restrict E] 0 :=
    ((MeasureTheory.restrictLp2_eq_iff hE_sub (φ 0) 0).mp (hφ_E 0)).trans
      (Lp.coeFn_zero ℂ 2 (volume.restrict E))
  have hg_diff : g =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1 \ E)] 0 := by
    rw [Filter.EventuallyEq, ae_iff, Measure.restrict_eq_zero.mpr hA_zero]; rfl
  have hg_Icc : g =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] 0 := by
    rw [← Set.union_sdiff_cancel hE_sub, Filter.EventuallyEq, ae_restrict_union_iff]
    exact ⟨hg_E, hg_diff⟩
  have hφ0 : φ 0 = 0 :=
    Lp.ext (hg_Icc.trans (Lp.coeFn_zero ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))).symm)
  have hnorm : ‖φ 0‖ = 1 := hφ_ortho.1 0
  rw [hφ0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Sharpness of `0 < volume ([0, 1] \ E)` at `E = [0, 1]`: although
`0 : ℕ → L^2([0, 1]; ℂ)` is a Bessel sequence with Bessel bound `1`, no orthonormal sequence
`φ : ℕ → L^2([0, 1]; ℂ)` restricts to `0` along `subset_rfl`. -/
theorem not_exists_orthonormal_extension_zero_self :
    ¬ ∃ φ : ℕ → Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)),
      Orthonormal ℂ φ ∧ ∀ j : ℕ, MeasureTheory.restrictLp2 subset_rfl (φ j) = 0 :=
  not_exists_orthonormal_extension_zero_of_volume_diff_eq_zero subset_rfl (by simp)

/-- Measure-theoretic characterization of orthonormal extendability for Lebesgue measurable
`E ⊆ [0, 1]`: every Bessel sequence with bound `1` in `L^2(E; ℂ)` extends to an orthonormal
sequence in `L^2([0, 1]; ℂ)` if and only if `0 < volume ([0, 1] \ E)`. -/
theorem forall_isBesselSeqBoundOne_exists_orthonormal_extension_iff
    {E : Set ℝ} (hE_meas : NullMeasurableSet E volume) (hE_sub : E ⊆ Set.Icc (0 : ℝ) 1) :
    (∀ u : ℕ → Lp ℂ 2 (volume.restrict E), IsBesselSeqBoundOne ℂ u →
      ∃ φ : ℕ → Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)),
        Orthonormal ℂ φ ∧ ∀ j : ℕ, MeasureTheory.restrictLp2 hE_sub (φ j) = u j) ↔
      0 < volume (Set.Icc (0 : ℝ) 1 \ E) := by
  refine ⟨fun hall ↦ ?_, fun hA_pos u hu ↦
    (exists_orthonormal_extension_iff_isBesselSeqBoundOne hE_meas hE_sub hA_pos).mpr hu⟩
  rw [pos_iff_ne_zero]; intro hzero
  obtain ⟨φ, hφ_ortho, hφ_E⟩ := hall 0 isBesselSeqBoundOne_zero
  exact not_exists_orthonormal_extension_zero_of_volume_diff_eq_zero hE_sub hzero
    ⟨φ, hφ_ortho, fun j ↦ by simpa using hφ_E j⟩

end SchurOrthonormalExtension

/-! ### 4. Concrete Non-Degenerate Intended-Domain Witness on $E = [0, 1/2]$ -/

section HalfIntervalWitness

/-- Any pairwise orthogonal family `x : ι → H` whose vectors lie in the closed unit ball satisfies
`IsBesselSeqBoundOne 𝕜 x`. -/
theorem isBesselSeqBoundOne_of_pairwise_ortho_of_norm_le_one
    {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {x : ι → H} (hortho : Pairwise fun j k ↦ ⟪x j, x k⟫_𝕜 = 0) (hnorm : ∀ j : ι, ‖x j‖ ≤ 1) :
    IsBesselSeqBoundOne 𝕜 x := by
  classical
  rw [isBesselSeqBoundOne_iff]; intro F c
  have hpyth : ‖∑ j ∈ F, c j • x j‖ ^ 2 = ∑ j ∈ F, ‖c j • x j‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), sum_inner]; simp_rw [inner_sum]
    have hdiag : ∀ j ∈ F,
        (∑ k ∈ F, ⟪c j • x j, c k • x k⟫_𝕜) = ⟪c j • x j, c j • x j⟫_𝕜 := fun j hj ↦
      Finset.sum_eq_single j
        (fun k _ hkj ↦ by rw [inner_smul_left, inner_smul_right, hortho hkj.symm, mul_zero,
          mul_zero])
        (fun hjF ↦ (hjF hj).elim)
    rw [Finset.sum_congr rfl hdiag, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ inner_self_eq_norm_sq (𝕜 := 𝕜) (c j • x j)
  rw [hpyth]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [norm_smul, mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg ‖c j‖) (pow_le_one₀ (norm_nonneg (x j)) (hnorm j))

/-- The closed left half `[0, 1/2]` of the unit interval `[0, 1]`. -/
noncomputable def halfIntervalSet : Set ℝ := Set.Icc (0 : ℝ) (1 / 2)
/-- Definitional expansion of `InnerProductSpace.halfIntervalSet`. -/
theorem halfIntervalSet_def : halfIntervalSet = Set.Icc (0 : ℝ) (1 / 2) := rfl
/-- `halfIntervalSet` is Borel measurable. -/
theorem measurableSet_halfIntervalSet : MeasurableSet halfIntervalSet := measurableSet_Icc
/-- `halfIntervalSet` is contained in `[0, 1]`. -/
theorem halfIntervalSet_subset_Icc : halfIntervalSet ⊆ Set.Icc (0 : ℝ) 1 :=
  Set.Icc_subset_Icc_right (by norm_num)
/-- The complement `[0, 1] \ halfIntervalSet` equals `(1/2, 1]`. -/
theorem diff_halfIntervalSet_eq_Ioc :
    Set.Icc (0 : ℝ) 1 \ halfIntervalSet = Set.Ioc (1 / 2 : ℝ) 1 := by
  ext x; simp only [halfIntervalSet_def, Set.mem_sdiff, Set.mem_Icc, Set.mem_Ioc, not_and, not_le]
  exact ⟨fun ⟨⟨hx0, hx1⟩, hnh⟩ ↦ ⟨hnh hx0, hx1⟩,
    fun ⟨hx_gt, hx1⟩ ↦ ⟨⟨by linarith, hx1⟩, fun _ ↦ hx_gt⟩⟩
/-- Lebesgue measure of `[0, 1] \ halfIntervalSet` equals `ENNReal.ofReal (1 / 2)`. -/
theorem volume_Icc_diff_halfIntervalSet :
    volume (Set.Icc (0 : ℝ) 1 \ halfIntervalSet) = ENNReal.ofReal (1 / 2) := by
  rw [diff_halfIntervalSet_eq_Ioc, Real.volume_Ioc]; norm_num
/-- `[0, 1] \ halfIntervalSet` has strictly positive Lebesgue measure. -/
theorem volume_Icc_diff_halfIntervalSet_pos :
    0 < volume (Set.Icc (0 : ℝ) 1 \ halfIntervalSet) := by
  rw [volume_Icc_diff_halfIntervalSet]; positivity
/-- Real-valued Lebesgue measure of `[0, 1] \ halfIntervalSet` equals `1 / 2`. -/
theorem volume_real_Icc_diff_halfIntervalSet :
    volume.real (Set.Icc (0 : ℝ) 1 \ halfIntervalSet) = 1 / 2 := by
  rw [Measure.real, volume_Icc_diff_halfIntervalSet, ENNReal.toReal_ofReal (by norm_num)]
/-- The optimal Olevskii extension bound `1 / √(λ([0, 1] \ [0, 1/2]))` equals `√2`. -/
theorem inv_sqrt_volume_real_diff_halfIntervalSet :
    1 / Real.sqrt (volume.real (Set.Icc (0 : ℝ) 1 \ halfIntervalSet)) = Real.sqrt 2 := by
  rw [volume_real_Icc_diff_halfIntervalSet, Real.sqrt_div zero_le_one, Real.sqrt_one,
    one_div_one_div]

/-- The `j`-th dyadic subinterval `[1 / 2 ^ (j + 2), 1 / 2 ^ (j + 1))` inside `[0, 1/2]`. -/
noncomputable def dyadicHalfCell (j : ℕ) : Set ℝ :=
  Set.Ico ((1 : ℝ) / 2 ^ (j + 2)) ((1 : ℝ) / 2 ^ (j + 1))
/-- Definitional expansion of `InnerProductSpace.dyadicHalfCell`. -/
theorem dyadicHalfCell_def (j : ℕ) :
    dyadicHalfCell j = Set.Ico ((1 : ℝ) / 2 ^ (j + 2)) ((1 : ℝ) / 2 ^ (j + 1)) := rfl
/-- Each dyadic subinterval `dyadicHalfCell j` is Borel measurable. -/
theorem measurableSet_dyadicHalfCell (j : ℕ) : MeasurableSet (dyadicHalfCell j) :=
  measurableSet_Ico
/-- Each dyadic subinterval `dyadicHalfCell j` is contained in `halfIntervalSet = [0, 1/2]`. -/
theorem dyadicHalfCell_subset_halfIntervalSet (j : ℕ) :
    dyadicHalfCell j ⊆ halfIntervalSet := by
  rintro x ⟨hx_lo, hx_hi⟩
  refine ⟨le_trans (by positivity) hx_lo, hx_hi.le.trans ?_⟩
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_succ (Nat.zero_le j))
  exact one_div_le_one_div_of_le (by positivity) hpow
/-- Restricted Lebesgue measure of `dyadicHalfCell j` inside `halfIntervalSet` equals
`ENNReal.ofReal (1 / 2 ^ (j + 2))`. -/
theorem volume_restrict_halfIntervalSet_dyadicHalfCell (j : ℕ) :
    (volume.restrict halfIntervalSet) (dyadicHalfCell j) =
      ENNReal.ofReal ((1 : ℝ) / 2 ^ (j + 2)) := by
  rw [Measure.restrict_apply (measurableSet_dyadicHalfCell j),
    Set.inter_eq_left.mpr (dyadicHalfCell_subset_halfIntervalSet j), dyadicHalfCell_def,
    Real.volume_Ico]
  congr 1
  have hpow : ((2 : ℝ) ^ (j + 2)) = (2 : ℝ) ^ (j + 1) * 2 := by rw [pow_succ]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
  field_simp [hpow]; ring
/-- `dyadicHalfCell j` has finite measure with respect to `volume.restrict halfIntervalSet`. -/
theorem volume_restrict_halfIntervalSet_dyadicHalfCell_ne_top (j : ℕ) :
    (volume.restrict halfIntervalSet) (dyadicHalfCell j) ≠ ⊤ := by
  rw [volume_restrict_halfIntervalSet_dyadicHalfCell]; exact ENNReal.ofReal_ne_top
/-- Distinct dyadic subintervals `dyadicHalfCell j` and `dyadicHalfCell k` are disjoint. -/
theorem pairwise_disjoint_dyadicHalfCell :
    Pairwise fun j k ↦ Disjoint (dyadicHalfCell j) (dyadicHalfCell k) := by
  have hlt : ∀ {j k : ℕ}, j < k → Disjoint (dyadicHalfCell j) (dyadicHalfCell k) := by
    intro j k hjk; rw [Set.disjoint_left]
    rintro x ⟨hxj_lo, _⟩ ⟨_, hxk_hi⟩
    have hpow : (2 : ℝ) ^ (j + 2) ≤ (2 : ℝ) ^ (k + 1) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
    exact (hxk_hi.trans_le (one_div_le_one_div_of_le (by positivity) hpow)).not_ge hxj_lo
  intro j k hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hlt h
  · exact (hlt h).symm

/-- Concrete non-zero, non-orthonormal Bessel sequence in `L^2([0, 1/2]; ℂ)` given by the
unnormalized indicator functions of `dyadicHalfCell j = [1 / 2 ^ (j + 2), 1 / 2 ^ (j + 1))`. -/
noncomputable def dyadicHalfBesselSeq (j : ℕ) : Lp ℂ 2 (volume.restrict halfIntervalSet) :=
  indicatorConstLp 2 (measurableSet_dyadicHalfCell j)
    (volume_restrict_halfIntervalSet_dyadicHalfCell_ne_top j) (1 : ℂ)
/-- Definitional expansion of `InnerProductSpace.dyadicHalfBesselSeq`. -/
theorem dyadicHalfBesselSeq_def (j : ℕ) :
    dyadicHalfBesselSeq j =
      indicatorConstLp 2 (measurableSet_dyadicHalfCell j)
        (volume_restrict_halfIntervalSet_dyadicHalfCell_ne_top j) (1 : ℂ) := rfl
/-- Squared `L^2([0, 1/2])` norm of `dyadicHalfBesselSeq j` equals `1 / 2 ^ (j + 2)`. -/
theorem norm_sq_dyadicHalfBesselSeq (j : ℕ) :
    ‖dyadicHalfBesselSeq j‖ ^ 2 = (1 : ℝ) / 2 ^ (j + 2) := by
  have hinner := L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜 := ℂ)
    (measurableSet_dyadicHalfCell j) (measurableSet_dyadicHalfCell j)
    (volume_restrict_halfIntervalSet_dyadicHalfCell_ne_top j)
    (volume_restrict_halfIntervalSet_dyadicHalfCell_ne_top j)
  rw [← dyadicHalfBesselSeq_def, Set.inter_self, Measure.real,
    volume_restrict_halfIntervalSet_dyadicHalfCell,
    ENNReal.toReal_ofReal (by positivity)] at hinner
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hinner, RCLike.ofReal_re]
/-- `L^2([0, 1/2])` norm of `dyadicHalfBesselSeq j` equals `√(1 / 2 ^ (j + 2))`. -/
theorem norm_dyadicHalfBesselSeq (j : ℕ) :
    ‖dyadicHalfBesselSeq j‖ = Real.sqrt ((1 : ℝ) / 2 ^ (j + 2)) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_dyadicHalfBesselSeq]
/-- Every term of `dyadicHalfBesselSeq` is non-zero in `L^2([0, 1/2]; ℂ)`. -/
theorem dyadicHalfBesselSeq_ne_zero (j : ℕ) : dyadicHalfBesselSeq j ≠ 0 := by
  intro hzero
  have hsq := norm_sq_dyadicHalfBesselSeq j
  rw [hzero, norm_zero, zero_pow two_ne_zero] at hsq
  have hpos : (0 : ℝ) < (1 : ℝ) / 2 ^ (j + 2) := by positivity
  linarith
/-- Every term of `dyadicHalfBesselSeq` has norm strictly less than `1`. -/
theorem norm_dyadicHalfBesselSeq_lt_one (j : ℕ) : ‖dyadicHalfBesselSeq j‖ < 1 := by
  rw [norm_dyadicHalfBesselSeq]
  have hlt : (1 : ℝ) / 2 ^ (j + 2) < 1 := by
    refine (div_lt_one (by positivity)).mpr ?_
    have hpow : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (j + 2) :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_left 2 j)
    linarith
  exact (Real.sqrt_lt_sqrt (by positivity) hlt).trans_eq Real.sqrt_one
/-- Distinct terms of `dyadicHalfBesselSeq` are orthogonal in `L^2([0, 1/2]; ℂ)`. -/
theorem pairwise_ortho_dyadicHalfBesselSeq :
    Pairwise fun j k ↦ ⟪dyadicHalfBesselSeq j, dyadicHalfBesselSeq k⟫_ℂ = 0 := by
  intro j k hjk
  have hinner := L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜 := ℂ)
    (measurableSet_dyadicHalfCell j) (measurableSet_dyadicHalfCell k)
    (volume_restrict_halfIntervalSet_dyadicHalfCell_ne_top j)
    (volume_restrict_halfIntervalSet_dyadicHalfCell_ne_top k)
  rw [← dyadicHalfBesselSeq_def, ← dyadicHalfBesselSeq_def,
    (pairwise_disjoint_dyadicHalfCell hjk).inter_eq, measureReal_empty] at hinner
  simpa using hinner
/-- `dyadicHalfBesselSeq` is a Bessel sequence with Bessel bound `1` in `L^2([0, 1/2]; ℂ)`. -/
theorem isBesselSeqBoundOne_dyadicHalfBesselSeq :
    IsBesselSeqBoundOne ℂ dyadicHalfBesselSeq :=
  isBesselSeqBoundOne_of_pairwise_ortho_of_norm_le_one pairwise_ortho_dyadicHalfBesselSeq
    fun j ↦ (norm_dyadicHalfBesselSeq_lt_one j).le
/-- `dyadicHalfBesselSeq` is not an orthonormal system in `L^2([0, 1/2]; ℂ)`. -/
theorem not_orthonormal_dyadicHalfBesselSeq : ¬ Orthonormal ℂ dyadicHalfBesselSeq :=
  fun hortho ↦ (norm_dyadicHalfBesselSeq_lt_one 0).ne (hortho.1 0)

/-- Concrete instantiation of `olevskii_orthonormal_extension` on `dyadicHalfBesselSeq`: the
non-zero, non-orthonormal dyadic Bessel sequence on `[0, 1/2]` extends to an orthonormal sequence
in `L^2([0, 1]; ℂ)` whose restriction to `[0, 1] \ [0, 1/2] = (1/2, 1]` is uniformly bounded in
`L^\infty` norm by the optimal constant `√2`. -/
theorem exists_orthonormal_extension_dyadicHalfBesselSeq :
    ∃ φ : ℕ → Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)),
      Orthonormal ℂ φ ∧
      (∀ j : ℕ, MeasureTheory.restrictLp2 halfIntervalSet_subset_Icc (φ j) =
        dyadicHalfBesselSeq j) ∧
      (∀ j : ℕ, MemLp (φ j) ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1 \ halfIntervalSet))) ∧
      ∀ j : ℕ, eLpNorm (φ j) ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1 \ halfIntervalSet)) ≤
        ENNReal.ofReal (Real.sqrt 2) := by
  simpa only [inv_sqrt_volume_real_diff_halfIntervalSet] using
    olevskii_orthonormal_extension measurableSet_halfIntervalSet.nullMeasurableSet
      halfIntervalSet_subset_Icc volume_Icc_diff_halfIntervalSet_pos
      isBesselSeqBoundOne_dyadicHalfBesselSeq

/-- On `halfIntervalSet = [0, 1/2]`, `√2` is the least real constant uniformly bounding the
`L^\infty((1/2, 1])` norms of orthonormal extensions across all Bessel sequences with bound `1`. -/
theorem isLeast_olevskii_extension_const_halfIntervalSet :
    IsLeast
      {C : ℝ | ∀ u : ℕ → Lp ℂ 2 (volume.restrict halfIntervalSet), IsBesselSeqBoundOne ℂ u →
        ∃ φ : ℕ → Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)),
          Orthonormal ℂ φ ∧
          (∀ j : ℕ, MeasureTheory.restrictLp2 halfIntervalSet_subset_Icc (φ j) = u j) ∧
          ∀ j : ℕ, eLpNorm (φ j) ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1 \ halfIntervalSet)) ≤
            ENNReal.ofReal C}
      (Real.sqrt 2) := by
  simpa only [inv_sqrt_volume_real_diff_halfIntervalSet] using
    isLeast_olevskii_extension_const measurableSet_halfIntervalSet.nullMeasurableSet
      halfIntervalSet_subset_Icc volume_Icc_diff_halfIntervalSet_pos

end HalfIntervalWitness

end InnerProductSpace

end Papers.arxiv_2608_12280
