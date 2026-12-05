module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ng Ze-An (Ze-An Ng), "A universal support theorem for 1-Wasserstein optimal transport",
arXiv:2606.15249 (2026-06-16), https://arxiv.org/abs/2606.15249. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.MeasureTheory.OptimalTransport.KantorovichPotential
public import Papers.arxiv_2606_15249.StretchRays
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Main Support and Stretch-Set Rectifiability Theorems (`arXiv:2606.15249`)

This module completes Section 3 of Ng Ze-An's *A universal support theorem for 1-Wasserstein optimal
transport* (`arXiv:2606.15249`), proving:

1. **Diagonal and stretch-chart Lipschitz regularity**:
   - `MeasureTheory.isGlobalLipschitzCover_diagonal`: the diagonal `diagonal E ⊆ E × E` is covered
     by a single global `1`-Lipschitz chart from `EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))`.
   - `MeasureTheory.lipschitzOnWith_stretchChart`: on `gammaDirSet f ν q m ×ˢ [-k, k]²`,
     `stretchChart f m` is `(2 + k * m)`-Lipschitz whenever `0 < lipschitzSeminorm f` and `0 < m`.
   - `MeasureTheory.isGlobalLipschitzCover_stretchChart_image`: each chart image
     `stretchChart f m '' (gammaDirSet f ν q m ×ˢ [-k, k]²)` admits a global countable Lipschitz
     `(Module.finrank ℝ E + 1)`-cover when `‖ν‖ = 1`.
2. **Rectifiability of the stretch set**:
   - `MeasureTheory.stretchSet_isGlobalLipschitzCover`: for any Lipschitz map `f : E → ℝ` on a
     finite-dimensional real inner product space with `0 < Metric.lipschitzSeminorm f`,
     `stretchSet f` admits a global countable Lipschitz `(Module.finrank ℝ E + 1)`-cover.
   - `MeasureTheory.stretch_set_theorem`: on `EuclideanSpace ℝ (Fin n)`, for any Lipschitz map `f`
     with `0 < Metric.lipschitzSeminorm f`, `stretchSet f` is closed, satisfies
     `MeasureTheory.IsGlobalLipschitzCover (n + 1)`, `MeasureTheory.IsCountableLipschitzImage
     (n + 1)`, and `TauCeti.CountablyRectifiable (n + 1)`, and has Hausdorff dimension at most
     `n + 1` (with `MeasureTheory.stretch_set_theorem_of_le_one` removing `0 < lipschitzSeminorm f`
     when `n ≤ 1`).
3. **Universal support theorem for 1-Wasserstein optimal transport**:
   - `MeasureTheory.support_subset_stretchSet_of_isOneWassersteinKantorovichPotential`: every
     `1`-Wasserstein Kantorovich potential `f` satisfies `π (stretchSet f) = 1` and
     `π.support ⊆ stretchSet f` for every optimal coupling `π`.
   - `MeasureTheory.support_theorem_of_lipschitzSeminorm_pos` and
     `MeasureTheory.support_theorem_of_ne`: for `0 < Metric.lipschitzSeminorm f` (automatic when
     `μ ≠ ν`), the support of `π` lies in the closed `(n + 1)`-rectifiable set `stretchSet f` and
     has Hausdorff dimension at most `n + 1`.
   - `MeasureTheory.support_theorem` and `MeasureTheory.support_theorem_wassersteinSpace`: for
     every `n : ℕ`, any finite-first-moment probability measures `μ, ν` on
     `EuclideanSpace ℝ (Fin n)`, and every optimal `1`-Wasserstein coupling `π`, there exists a
     `1`-Wasserstein Kantorovich potential `f` whose stretch set contains `π.support`, is closed
     and `(n + 1)`-rectifiable, and hence `dimH π.support ≤ n + 1`.

## Main declarations

- `MeasureTheory.isGlobalLipschitzCover_diagonal`
- `MeasureTheory.lipschitzOnWith_stretchChart`
- `MeasureTheory.isGlobalLipschitzCover_stretchChart_image`
- `MeasureTheory.stretchSet_isGlobalLipschitzCover`
- `MeasureTheory.stretchSet_isGlobalLipschitzCover_of_finrank_le_one`
- `MeasureTheory.stretch_set_theorem`
- `MeasureTheory.stretch_set_theorem_of_le_one`
- `MeasureTheory.support_subset_stretchSet_of_isOneWassersteinKantorovichPotential`
- `MeasureTheory.support_theorem_of_lipschitzSeminorm_pos`
- `MeasureTheory.support_theorem_of_ne`
- `MeasureTheory.support_theorem`
- `MeasureTheory.support_theorem_wassersteinSpace`
- `MeasureTheory.dimH_support_le_of_isOptimalCoupling`

## Source correspondence

- `main.tex`:
  - Section 3, diagonal chart `\psi_\Delta` (`lines 151–153`):
    `MeasureTheory.isGlobalLipschitzCover_diagonal`.
  - Section 3, chart Lipschitz bound (`lines 160–166`):
    `MeasureTheory.lipschitzOnWith_stretchChart`,
    `MeasureTheory.isGlobalLipschitzCover_stretchChart_image`.
  - Section 3, Theorem `\label{stretch set theorem}` (`lines 94–96`, proof `lines 117–168`):
    `MeasureTheory.stretchSet_isGlobalLipschitzCover`, `MeasureTheory.stretch_set_theorem`,
    `MeasureTheory.stretch_set_theorem_of_le_one`.
  - Section 3, Theorem `\label{support theorem}` (`lines 89–90`, proof `lines 98–100`):
    `MeasureTheory.support_theorem_of_lipschitzSeminorm_pos`,
    `MeasureTheory.support_theorem_of_ne`, `MeasureTheory.support_theorem`,
    `MeasureTheory.support_theorem_wassersteinSpace`,
    `MeasureTheory.dimH_support_le_of_isOptimalCoupling`.

-/

@[expose] public section

open MeasureTheory Set Metric Module Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2606_15249

/-! ### Diagonal Chart and Chart Lipschitz Regularity -/

section ChartRegularity

private lemma lipschitzWith_one_init_toLp (d : ℕ) :
    LipschitzWith 1 (fun w : EuclideanSpace ℝ (Fin (d + 1)) ↦
      (WithLp.toLp 2 (Fin.init w.ofLp) : EuclideanSpace ℝ (Fin d))) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hsq : ‖(WithLp.toLp 2 (Fin.init (w₁ - w₂).ofLp) : EuclideanSpace ℝ (Fin d))‖ ^ 2 ≤
      ‖w₁ - w₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp only [Fin.init_def, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg (w₁ (Fin.last d) - w₂ (Fin.last d))]
  have heq : (WithLp.toLp 2 (Fin.init w₁.ofLp) : EuclideanSpace ℝ (Fin d)) -
      WithLp.toLp 2 (Fin.init w₂.ofLp) =
      WithLp.toLp 2 (Fin.init (w₁ - w₂).ofLp) := by
    ext i
    simp [Fin.init_def]
  rw [heq]
  nlinarith [norm_nonneg (WithLp.toLp 2 (Fin.init (w₁ - w₂).ofLp) : EuclideanSpace ℝ (Fin d)),
    norm_nonneg (w₁ - w₂)]

/-- On any finite-dimensional real inner product space `E`, the diagonal `Set.diagonal E ⊆ E × E`
admits a global countable Lipschitz `(Module.finrank ℝ E + 1)`-cover via the single global chart
`ψ_Δ(x, 0) = (x, x)`. -/
theorem isGlobalLipschitzCover_diagonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsGlobalLipschitzCover (Module.finrank ℝ E + 1) (diagonal E) := by
  let d : ℕ := Module.finrank ℝ E
  let b : OrthonormalBasis (Fin d) ℝ E := stdOrthonormalBasis ℝ E
  let πInit : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin d) :=
    fun w ↦ WithLp.toLp 2 (Fin.init w.ofLp)
  let diagMap : EuclideanSpace ℝ (Fin (d + 1)) → E × E :=
    fun w ↦ (b.repr.symm (πInit w), b.repr.symm (πInit w))
  have hdiag_lip : LipschitzWith 1 diagMap := by
    have hcomp : LipschitzWith 1 (fun w ↦ b.repr.symm (πInit w)) := by
      simpa only [one_mul, Function.comp_def] using
        b.repr.symm.isometry.lipschitzWith.comp (lipschitzWith_one_init_toLp d)
    simpa only [max_self] using hcomp.prodMk hcomp
  refine (IsGlobalLipschitzCover.of_lipschitzWith hdiag_lip).mono ?_
  rintro ⟨x, y⟩ hxy
  obtain rfl : x = y := mem_diagonal_iff.mp hxy
  let u : EuclideanSpace ℝ (Fin d) := b.repr x
  let w : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (Fin.snoc u.ofLp (0 : ℝ))
  have hpi : πInit w = u := by
    ext i
    simp [πInit, w, Fin.init_def]
  refine ⟨w, ?_⟩
  simp only [diagMap, hpi, u]
  exact Prod.ext (b.repr.symm_apply_apply x) (b.repr.symm_apply_apply x)

private lemma dist_add_smul_stretchDir_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} (hf : IsLipschitz f) (hL : 0 < lipschitzSeminorm f)
    {ν : E} {q : ℝ} {m : ℕ} (hm : 0 < m) (k : ℕ) {x₁ x₂ : E}
    (hx₁ : x₁ ∈ gammaDirSet f ν q m) (hx₂ : x₂ ∈ gammaDirSet f ν q m)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc (-k : ℝ) k) :
    dist (x₁ + s₁ • stretchDir f m x₁) (x₂ + s₂ • stretchDir f m x₂) ≤
      (2 + (k : ℝ) * (m : ℝ)) * max (dist x₁ x₂) (dist s₁ s₂) := by
  let e := stretchDir f m
  have he₂_norm : ‖e x₂‖ = 1 := norm_stretchDir (mem_gammaDirSet_iff.mp hx₂).2
  have he_lip : dist (e x₁) (e x₂) ≤ (m : ℝ) * dist x₁ x₂ := by
    have h :=
      (lipschitzOnWith_stretchDir_of_lipschitzSeminorm_pos hf hL hm).dist_le_mul x₁ hx₁ x₂ hx₂
    simpa only [NNReal.coe_natCast] using h
  have hs₁_abs : |s₁| ≤ (k : ℝ) := abs_le.mpr ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
  have hdiff : (x₁ + s₁ • e x₁) - (x₂ + s₂ • e x₂) =
      (x₁ - x₂) + s₁ • (e x₁ - e x₂) + (s₁ - s₂) • e x₂ := by
    module
  let M : ℝ := max (dist x₁ x₂) (dist s₁ s₂)
  have hxM : dist x₁ x₂ ≤ M := le_max_left _ _
  have hsM : |s₁ - s₂| ≤ M := by
    change |s₁ - s₂| ≤ max (dist x₁ x₂) (dist s₁ s₂)
    rw [← Real.dist_eq]
    exact le_max_right _ _
  calc dist (x₁ + s₁ • e x₁) (x₂ + s₂ • e x₂)
      = ‖(x₁ - x₂) + s₁ • (e x₁ - e x₂) + (s₁ - s₂) • e x₂‖ := by rw [dist_eq_norm, hdiff]
    _ ≤ ‖(x₁ - x₂) + s₁ • (e x₁ - e x₂)‖ + ‖(s₁ - s₂) • e x₂‖ := norm_add_le _ _
    _ ≤ (‖x₁ - x₂‖ + ‖s₁ • (e x₁ - e x₂)‖) + ‖(s₁ - s₂) • e x₂‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ = dist x₁ x₂ + |s₁| * dist (e x₁) (e x₂) + |s₁ - s₂| * ‖e x₂‖ := by
        simp only [dist_eq_norm, norm_smul, Real.norm_eq_abs]
    _ ≤ M + (k : ℝ) * ((m : ℝ) * M) + M * 1 := by
        have hkm : |s₁| * dist (e x₁) (e x₂) ≤ (k : ℝ) * ((m : ℝ) * M) :=
          mul_le_mul hs₁_abs (he_lip.trans (mul_le_mul_of_nonneg_left hxM (Nat.cast_nonneg m)))
            dist_nonneg (Nat.cast_nonneg k)
        have hsm : |s₁ - s₂| * ‖e x₂‖ ≤ M * 1 := by
          rw [he₂_norm, mul_one, mul_one]
          exact hsM
        linarith [hxM, hkm, hsm]
    _ = (2 + (k : ℝ) * (m : ℝ)) * M := by ring

/-- When `f : E → ℝ` is Lipschitz with `0 < Metric.lipschitzSeminorm f` and `0 < m`, each stretch
chart `MeasureTheory.stretchChart f m` is Lipschitz with constant `2 + k * m` on the cylinder
`gammaDirSet f ν q m ×ˢ (Icc (-k : ℝ) k ×ˢ Icc (-k : ℝ) k)`. -/
theorem lipschitzOnWith_stretchChart {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} (hf : IsLipschitz f) (hL : 0 < lipschitzSeminorm f)
    (ν : E) (q : ℝ) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    LipschitzOnWith (2 + (k : ℝ≥0) * m) (stretchChart f m)
      (gammaDirSet f ν q m ×ˢ (Icc (-k : ℝ) k ×ˢ Icc (-k : ℝ) k)) := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
  rcases p₁ with ⟨x₁, s₁, t₁⟩
  rcases p₂ with ⟨x₂, s₂, t₂⟩
  rcases hp₁ with ⟨hx₁, hs₁, ht₁⟩
  rcases hp₂ with ⟨hx₂, hs₂, ht₂⟩
  have hd1 : max (dist x₁ x₂) (dist s₁ s₂) ≤ dist (x₁, s₁, t₁) (x₂, s₂, t₂) :=
    max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
  have hd2 : max (dist x₁ x₂) (dist t₁ t₂) ≤ dist (x₁, s₁, t₁) (x₂, s₂, t₂) :=
    max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))
  have hfst : dist (x₁ + s₁ • stretchDir f m x₁) (x₂ + s₂ • stretchDir f m x₂) ≤
      (2 + (k : ℝ) * (m : ℝ)) * dist (x₁, s₁, t₁) (x₂, s₂, t₂) :=
    (dist_add_smul_stretchDir_le hf hL hm k hx₁ hx₂ hs₁).trans
      (mul_le_mul_of_nonneg_left hd1 (by positivity))
  have hsnd : dist (x₁ + t₁ • stretchDir f m x₁) (x₂ + t₂ • stretchDir f m x₂) ≤
      (2 + (k : ℝ) * (m : ℝ)) * dist (x₁, s₁, t₁) (x₂, s₂, t₂) :=
    (dist_add_smul_stretchDir_le hf hL hm k hx₁ hx₂ ht₁).trans
      (mul_le_mul_of_nonneg_left hd2 (by positivity))
  simpa only [stretchChart_apply, Prod.dist_eq, NNReal.coe_add, NNReal.coe_ofNat, NNReal.coe_mul,
    NNReal.coe_natCast] using max_le hfst hsnd

private lemma lipschitzWith_one_castAdd_toLp (d : ℕ) :
    LipschitzWith 1 (fun w : EuclideanSpace ℝ (Fin (d + 2)) ↦
      (WithLp.toLp 2 (fun j : Fin d ↦ w (Fin.castAdd 2 j)) : EuclideanSpace ℝ (Fin d))) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  let diff : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun j : Fin d ↦ (w₁ - w₂) (Fin.castAdd 2 j))
  have heq : (WithLp.toLp 2 (fun j : Fin d ↦ w₁ (Fin.castAdd 2 j)) : EuclideanSpace ℝ (Fin d)) -
      WithLp.toLp 2 (fun j : Fin d ↦ w₂ (Fin.castAdd 2 j)) = diff := by
    ext j
    simp [diff]
  have hsq : ‖diff‖ ^ 2 ≤ ‖w₁ - w₂‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc]
    have hsum : (∑ j : Fin d, ‖diff j‖ ^ 2) =
        ∑ j : Fin d, ‖(w₁ - w₂) (j.castSucc.castSucc)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rfl
    rw [hsum]
    linarith [sq_nonneg ‖(w₁ - w₂) (Fin.last d).castSucc‖, sq_nonneg ‖(w₁ - w₂) (Fin.last (d + 1))‖]
  rw [heq]
  nlinarith [norm_nonneg diff, norm_nonneg (w₁ - w₂)]

private lemma lipschitzWith_one_apply_fin {n : ℕ} (i : Fin n) :
    LipschitzWith 1 (fun w : EuclideanSpace ℝ (Fin n) ↦ w i) := by
  refine LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm, PiLp.sub_apply] using
    PiLp.norm_apply_le (w₁ - w₂) i

/-- Each stretch-chart image `stretchChart f m '' (gammaDirSet f ν q m ×ˢ [-k, k]²)` admits a
global countable Lipschitz `(Module.finrank ℝ E + 1)`-cover when `‖ν‖ = 1`, `0 < lipschitzSeminorm
f`, and `0 < m`. -/
theorem isGlobalLipschitzCover_stretchChart_image {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} (hf : IsLipschitz f)
    (hL : 0 < lipschitzSeminorm f) {ν : E} (hν : ‖ν‖ = 1) (q : ℝ) {m : ℕ} (hm : 0 < m)
    (k : ℕ) :
    IsGlobalLipschitzCover (Module.finrank ℝ E + 1)
      (stretchChart f m '' (gammaDirSet f ν q m ×ˢ (Icc (-k : ℝ) k ×ˢ Icc (-k : ℝ) k))) := by
  have hν_ne : ν ≠ 0 := ne_zero_of_norm_ne_zero (by simp [hν])
  have : Nontrivial E := ⟨⟨ν, 0, hν_ne⟩⟩
  have hfin_pos : 0 < Module.finrank ℝ E := Module.finrank_pos
  let d : ℕ := Module.finrank ℝ E - 1
  have hd_eq : Module.finrank ℝ E = d + 1 := by omega
  have hd2 : d + 2 = Module.finrank ℝ E + 1 := by omega
  have : Fact (Module.finrank ℝ E = d + 1) := ⟨hd_eq⟩
  let bOrt : OrthonormalBasis (Fin d) ℝ (ℝ ∙ ν)ᗮ :=
    OrthonormalBasis.fromOrthogonalSpanSingleton d hν_ne
  let φ : EuclideanSpace ℝ (Fin d) → E := fun u ↦ q • ν + (bOrt.repr.symm u : E)
  have hφ_lip : LipschitzWith 1 φ := by
    refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hsub : φ u₁ - φ u₂ = ((bOrt.repr.symm (u₁ - u₂) : (ℝ ∙ ν)ᗮ) : E) := by
      simp only [φ, map_sub, Submodule.coe_sub]
      abel
    rw [hsub]
    simpa only [Submodule.norm_coe, bOrt.repr.symm.norm_map] using le_rfl
  let Φ : EuclideanSpace ℝ (Fin (d + 2)) → E × ℝ × ℝ :=
    fun w ↦ (φ (WithLp.toLp 2 (fun j : Fin d ↦ w (Fin.castAdd 2 j))),
      w (Fin.natAdd d 0), w (Fin.natAdd d 1))
  have hΦ_lip : LipschitzWith 1 Φ := by
    have h1 : LipschitzWith 1 (fun w : EuclideanSpace ℝ (Fin (d + 2)) ↦
        φ (WithLp.toLp 2 (fun j : Fin d ↦ w (Fin.castAdd 2 j)))) := by
      simpa only [mul_one, Function.comp_def] using hφ_lip.comp (lipschitzWith_one_castAdd_toLp d)
    have h2 : LipschitzWith 1 (fun w : EuclideanSpace ℝ (Fin (d + 2)) ↦ w (Fin.natAdd d 0)) :=
      lipschitzWith_one_apply_fin (Fin.natAdd d 0)
    have h3 : LipschitzWith 1 (fun w : EuclideanSpace ℝ (Fin (d + 2)) ↦ w (Fin.natAdd d 1)) :=
      lipschitzWith_one_apply_fin (Fin.natAdd d 1)
    simpa only [max_self] using h1.prodMk (h2.prodMk h3)
  let S : Set (E × ℝ × ℝ) := gammaDirSet f ν q m ×ˢ (Icc (-k : ℝ) k ×ˢ Icc (-k : ℝ) k)
  let A : Set (EuclideanSpace ℝ (Fin (d + 2))) := Φ ⁻¹' S
  have hΦ_img : Φ '' A = S := by
    refine Subset.antisymm (image_preimage_subset Φ S) fun ⟨x, s, t⟩ hxs ↦ ?_
    have hx_hyp : x ∈ shiftedHyperplane ν q := (mem_gammaDirSet_iff.mp hxs.1).1.2
    rw [shiftedHyperplane_eq_vadd_orthogonal hν q, Set.mem_vadd_set_iff_neg_vadd_mem,
      vadd_eq_add, neg_add_eq_sub, SetLike.mem_coe] at hx_hyp
    let v : (ℝ ∙ ν)ᗮ := ⟨x - q • ν, hx_hyp⟩
    let u : EuclideanSpace ℝ (Fin d) := bOrt.repr v
    let tail : Fin 2 → ℝ := fun r ↦ if r = 0 then s else t
    let w : EuclideanSpace ℝ (Fin (d + 2)) := WithLp.toLp 2 (Fin.append u.ofLp tail)
    have hφu : φ (WithLp.toLp 2 (fun j : Fin d ↦ w (Fin.castAdd 2 j))) = x := by
      have hu : (WithLp.toLp 2 (fun j : Fin d ↦ w (Fin.castAdd 2 j)) :
          EuclideanSpace ℝ (Fin d)) = u := by
        ext j
        simp [w, Fin.append_left]
      rw [hu]
      simp only [φ, u, LinearIsometryEquiv.symm_apply_apply, v]
      abel
    have hw0 : w (Fin.natAdd d 0) = s := by simp [w, Fin.append_right, tail]
    have hw1 : w (Fin.natAdd d 1) = t := by simp [w, Fin.append_right, tail]
    have hΦw : Φ w = (x, s, t) := by
      simp only [Φ, hφu, hw0, hw1]
    exact ⟨w, by simpa [A, hΦw] using hxs, hΦw⟩
  have hchart_lip : LipschitzOnWith (2 + (k : ℝ≥0) * m) (stretchChart f m ∘ Φ) A := by
    simpa only [mul_one] using
      (lipschitzOnWith_stretchChart hf hL ν q hm k).comp hΦ_lip.lipschitzOnWith
        (fun _ hw ↦ hw)
  have himg_eq : stretchChart f m '' S = (stretchChart f m ∘ Φ) '' A := by
    rw [← hΦ_img, image_image]
    rfl
  have hcnt : IsCountableLipschitzImage (d + 2) (stretchChart f m '' S) := by
    rw [himg_eq]
    exact IsCountableLipschitzImage.of_lipschitzOnWith hchart_lip
  rw [← hd2]
  exact isGlobalLipschitzCover_iff_isCountableLipschitzImage.mpr hcnt

end ChartRegularity

/-! ### Theorem 2: Closedness and Rectifiability of the Stretch Set -/

section StretchSetTheorem

/-- **Rectifiability of the stretch set (general finite-dimensional inner product space).**
For any real-valued Lipschitz function `f : E → ℝ` on a finite-dimensional real inner product space
with `0 < Metric.lipschitzSeminorm f`, `MeasureTheory.stretchSet f` admits a global countable
Lipschitz `(Module.finrank ℝ E + 1)`-cover. -/
theorem stretchSet_isGlobalLipschitzCover {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} (hf : IsLipschitz f)
    (hL : 0 < lipschitzSeminorm f) :
    IsGlobalLipschitzCover (Module.finrank ℝ E + 1) (stretchSet f) := by
  by_cases hfin : Module.finrank ℝ E = 0
  · have : Subsingleton E := Module.finrank_zero_iff.mp hfin
    refine isGlobalLipschitzCover_diagonal.mono fun ⟨x, y⟩ _ ↦ ?_
    exact mem_diagonal_iff.mpr (Subsingleton.elim x y)
  · have hpos : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hfin
    have : Nontrivial E := Module.finrank_pos_iff.mp hpos
    obtain ⟨ν, hν, hdense⟩ := exists_countable_dense_unit_normals (E := E)
    let piece : ℕ × ℚ × ℕ × ℕ → Set (E × E) := fun p ↦
      if 0 < p.2.2.1 ∧ 0 < p.2.2.2 then
        stretchChart f p.2.2.1 ''
          (gammaDirSet f (ν p.1) (p.2.1 : ℝ) p.2.2.1 ×ˢ
            (Icc (-p.2.2.2 : ℝ) p.2.2.2 ×ˢ Icc (-p.2.2.2 : ℝ) p.2.2.2))
      else ∅
    have hcov_piece : ∀ p, IsGlobalLipschitzCover (Module.finrank ℝ E + 1) (piece p) := by
      rintro ⟨i, q, m, k⟩
      by_cases hmk : 0 < m ∧ 0 < k
      · simp only [piece, hmk, and_self, ↓reduceIte]
        exact isGlobalLipschitzCover_stretchChart_image hf hL (hν i) (q : ℝ) hmk.1 k
      · simp only [piece, hmk, ↓reduceIte]
        exact IsGlobalLipschitzCover.empty
    have hsub : stretchSet f ⊆ diagonal E ∪ ⋃ p : ℕ × ℚ × ℕ × ℕ, piece p := by
      rw [stretchSet_eq_diagonal_union_iUnion_stretchRay hf]
      refine union_subset subset_union_left (iUnion₂_subset fun r hr ↦ ?_)
      obtain ⟨i, q, m, k, hm, hk, hsub_r⟩ :=
        segment_prod_subset_iUnion_stretchChart hf hL hν hdense hr
      refine hsub_r.trans ((subset_iUnion piece (i, q, m, k)).trans' ?_ |>.trans
        subset_union_right)
      simp [piece, hm, hk]
    exact (isGlobalLipschitzCover_diagonal.union (IsGlobalLipschitzCover.iUnion hcov_piece)).mono
      hsub

/-- Unconditional low-dimensional case (`Module.finrank ℝ E ≤ 1`): every subset of `E × E`
(in particular `MeasureTheory.stretchSet f`, even when `f` is constant) admits a global countable
Lipschitz `(Module.finrank ℝ E + 1)`-cover. -/
theorem stretchSet_isGlobalLipschitzCover_of_finrank_le_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hfin : Module.finrank ℝ E ≤ 1) (f : E → ℝ) :
    IsGlobalLipschitzCover (Module.finrank ℝ E + 1) (stretchSet f) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hfin with h0 | h1
  · have : Subsingleton E := Module.finrank_zero_iff.mp h0
    refine isGlobalLipschitzCover_diagonal.mono fun ⟨x, y⟩ _ ↦ ?_
    exact mem_diagonal_iff.mpr (Subsingleton.elim x y)
  · have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1))) =
        Module.finrank ℝ (E × E) := by
      rw [finrank_euclideanSpace_fin, Module.finrank_prod, h1]
    let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1)) ≃L[ℝ] E × E :=
      ContinuousLinearEquiv.ofFinrankEq hdim
    have he_img : e '' (univ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E + 1)))) = univ :=
      e.surjective.range_eq ▸ image_univ
    have hcov_univ : IsGlobalLipschitzCover (Module.finrank ℝ E + 1) (univ : Set (E × E)) :=
      he_img ▸ (IsGlobalLipschitzCover.euclidean _).image e.lipschitzWith
    exact hcov_univ.mono (subset_univ _)

/-- **Rectifiability of the stretch set.** For any Lipschitz function
`f : EuclideanSpace ℝ (Fin n) → ℝ` with `0 < Metric.lipschitzSeminorm f`, the stretch set
`MeasureTheory.stretchSet f` is closed, satisfies global and strict countable `(n + 1)`-
rectifiability (`MeasureTheory.IsGlobalLipschitzCover (n + 1)`,
`MeasureTheory.IsCountableLipschitzImage (n + 1)`, and `TauCeti.CountablyRectifiable (n + 1)`),
and has Hausdorff dimension at most `n + 1`. -/
theorem stretch_set_theorem {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsLipschitz f)
    (hL : 0 < lipschitzSeminorm f) :
    IsClosed (stretchSet f) ∧
      IsGlobalLipschitzCover (n + 1) (stretchSet f) ∧
      IsCountableLipschitzImage (n + 1) (stretchSet f) ∧
      TauCeti.CountablyRectifiable (n + 1) (stretchSet f) ∧
      dimH (stretchSet f) ≤ (n : ℝ≥0∞) + 1 := by
  have hcov : IsGlobalLipschitzCover (n + 1) (stretchSet f) := by
    simpa only [finrank_euclideanSpace_fin] using stretchSet_isGlobalLipschitzCover hf hL
  refine ⟨isClosed_stretchSet hf, hcov, hcov.isCountableLipschitzImage, hcov.countablyRectifiable,
    ?_⟩
  simpa only [Nat.cast_add, Nat.cast_one] using hcov.dimH_le

/-- Low-dimensional unconditional version of `MeasureTheory.stretch_set_theorem` for `n ≤ 1`,
valid even when `f` is constant (`Metric.lipschitzSeminorm f = 0`). -/
theorem stretch_set_theorem_of_le_one {n : ℕ} (hn : n ≤ 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsLipschitz f) :
    IsClosed (stretchSet f) ∧
      IsGlobalLipschitzCover (n + 1) (stretchSet f) ∧
      IsCountableLipschitzImage (n + 1) (stretchSet f) ∧
      TauCeti.CountablyRectifiable (n + 1) (stretchSet f) ∧
      dimH (stretchSet f) ≤ (n : ℝ≥0∞) + 1 := by
  have hcov : IsGlobalLipschitzCover (n + 1) (stretchSet f) := by
    simpa only [finrank_euclideanSpace_fin] using
      stretchSet_isGlobalLipschitzCover_of_finrank_le_one
        (by simpa only [finrank_euclideanSpace_fin] using hn) f
  refine ⟨isClosed_stretchSet hf, hcov, hcov.isCountableLipschitzImage, hcov.countablyRectifiable,
    ?_⟩
  simpa only [Nat.cast_add, Nat.cast_one] using hcov.dimH_le

end StretchSetTheorem

/-! ### Theorem 1: Universal Support Theorem for 1-Wasserstein Optimal Transport -/

section SupportTheorem

/-- For any optimal `1`-Wasserstein coupling `π` between finite-first-moment probability measures
`μ` and `ν` on a Polish metric space `X`, and any `1`-Wasserstein Kantorovich potential `f : X → ℝ`,
`MeasureTheory.stretchSet f` has full `π`-measure `1` and contains `π.support`. -/
theorem support_subset_stretchSet_of_isOneWassersteinKantorovichPotential {X : Type*}
    [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν)
    {π : Measure (X × X)}
    (hπ : TauCeti.IsOptimalCoupling (fun z : X × X ↦ edist z.1 z.2) π μ ν)
    {f : X → ℝ} (hf : IsOneWassersteinKantorovichPotential μ ν f) :
    π (stretchSet f) = 1 ∧ π.support ⊆ stretchSet f := by
  have : IsProbabilityMeasure π := hπ.toIsCoupling.isProbabilityMeasure
  have hclosed : IsClosed (stretchSet f) := isClosed_stretchSet hf.1.isLipschitz
  have hae : ∀ᵐ z ∂π, z ∈ stretchSet f := by
    by_cases hne : μ = ν
    · have hlint : ∫⁻ z : X × X, edist z.1 z.2 ∂π = 0 := by
        rw [hπ.lintegral_eq, ← TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist, hne,
          TauCeti.wassersteinEDist_self]
      have hae0 : ∀ᵐ z ∂π, edist z.1 z.2 = 0 :=
        (lintegral_eq_zero_iff measurable_edist).1 hlint
      filter_upwards [hae0] with z hz
      exact diagonal_subset_stretchSet f (mem_diagonal_iff.mpr (edist_eq_zero.mp hz))
    · filter_upwards [hf.ae_abs_sub_eq_lipschitzSeminorm_mul_dist hμ hν hne hπ] with z hz
      exact mem_stretchSet_iff.mpr hz
  have hcompl : π (stretchSet f)ᶜ = 0 := ae_iff.mp hae
  have hmeas_one : π (stretchSet f) = 1 := by
    have hadd := measure_add_measure_compl hclosed.measurableSet (μ := π)
    rw [hcompl, add_zero, measure_univ] at hadd
    exact hadd
  exact ⟨hmeas_one, Measure.support_subset_of_isClosed hclosed hae⟩

/-- **Support theorem for any Kantorovich potential with positive Lipschitz seminorm.**
Given an optimal `1`-Wasserstein coupling `π` between `μ, ν ∈ P₁(ℝⁿ)` and any associated
`1`-Wasserstein Kantorovich potential `f` with `0 < Metric.lipschitzSeminorm f`, `π.support` is
contained in the closed `(n + 1)`-rectifiable set `MeasureTheory.stretchSet f`, and hence
`dimH π.support ≤ n + 1`. -/
theorem support_theorem_of_lipschitzSeminorm_pos {n : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν)
    {π : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hπ : TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2) π μ ν)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsOneWassersteinKantorovichPotential μ ν f)
    (hL : 0 < lipschitzSeminorm f) :
    π (stretchSet f) = 1 ∧
      π.support ⊆ stretchSet f ∧
      IsClosed (stretchSet f) ∧
      IsGlobalLipschitzCover (n + 1) (stretchSet f) ∧
      IsCountableLipschitzImage (n + 1) (stretchSet f) ∧
      TauCeti.CountablyRectifiable (n + 1) (stretchSet f) ∧
      dimH π.support ≤ (n : ℝ≥0∞) + 1 := by
  obtain ⟨hmeas, hsupp⟩ :=
    support_subset_stretchSet_of_isOneWassersteinKantorovichPotential hμ hν hπ hf
  obtain ⟨hclosed, hcov, himg, hrect, hdim⟩ := stretch_set_theorem hf.1.isLipschitz hL
  exact ⟨hmeas, hsupp, hclosed, hcov, himg, hrect, (dimH_mono hsupp).trans hdim⟩

/-- **Support theorem for distinct marginals (arbitrary Kantorovich potential).**
Whenever `μ ≠ ν`, *every* associated `1`-Wasserstein Kantorovich potential `f` automatically
satisfies `Metric.lipschitzSeminorm f = 1 > 0`, so `π.support ⊆ stretchSet f` holds for any such
potential, `stretchSet f` is closed and `(n + 1)`-rectifiable, and `dimH π.support ≤ n + 1`. -/
theorem support_theorem_of_ne {n : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν) (hne : μ ≠ ν)
    {π : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hπ : TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2) π μ ν)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsOneWassersteinKantorovichPotential μ ν f) :
    π (stretchSet f) = 1 ∧
      π.support ⊆ stretchSet f ∧
      IsClosed (stretchSet f) ∧
      IsGlobalLipschitzCover (n + 1) (stretchSet f) ∧
      IsCountableLipschitzImage (n + 1) (stretchSet f) ∧
      TauCeti.CountablyRectifiable (n + 1) (stretchSet f) ∧
      dimH π.support ≤ (n : ℝ≥0∞) + 1 :=
  support_theorem_of_lipschitzSeminorm_pos hμ hν hπ hf
    (by rw [hf.lipschitzSeminorm_eq_one_of_ne hμ hν hne]; exact zero_lt_one)

/-- **Universal support theorem for 1-Wasserstein optimal transport.**
For every `n : ℕ`, every pair of finite-first-moment probability measures `μ, ν` on
`EuclideanSpace ℝ (Fin n)`, and every optimal `1`-Wasserstein coupling `π` of `μ` and `ν`, there
exists a `1`-Wasserstein Kantorovich potential `f` whose stretch set `MeasureTheory.stretchSet f`
has full `π`-measure `1`, contains `π.support`, is closed, and is `(n + 1)`-rectifiable (in the
global Lipschitz, strict countable Lipschitz image, and `TauCeti.CountablyRectifiable` senses).
In particular, `dimH π.support ≤ n + 1`. -/
theorem support_theorem {n : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν)
    {π : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hπ : TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2) π μ ν) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      IsOneWassersteinKantorovichPotential μ ν f ∧
      π (stretchSet f) = 1 ∧
      π.support ⊆ stretchSet f ∧
      IsClosed (stretchSet f) ∧
      IsGlobalLipschitzCover (n + 1) (stretchSet f) ∧
      IsCountableLipschitzImage (n + 1) (stretchSet f) ∧
      TauCeti.CountablyRectifiable (n + 1) (stretchSet f) ∧
      dimH π.support ≤ (n : ℝ≥0∞) + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨f, hf, _⟩ := exists_isOneWassersteinKantorovichPotential hμ hν
    obtain ⟨hmeas, hsupp⟩ :=
      support_subset_stretchSet_of_isOneWassersteinKantorovichPotential hμ hν hπ hf
    obtain ⟨hclosed, hcov, himg, hrect, hdim⟩ :=
      stretch_set_theorem_of_le_one (n := 0) zero_le_one hf.1.isLipschitz
    exact ⟨f, hf, hmeas, hsupp, hclosed, hcov, himg, hrect, (dimH_mono hsupp).trans hdim⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨f, hf, hf_norm, _⟩ :=
      exists_isOneWassersteinKantorovichPotential_lipschitzSeminorm_eq_one
        (E := EuclideanSpace ℝ (Fin (m + 1))) hμ hν
    have hL : 0 < lipschitzSeminorm f := by rw [hf_norm]; exact zero_lt_one
    exact ⟨f, hf, support_theorem_of_lipschitzSeminorm_pos hμ hν hπ hf hL⟩

/-- Bundled `TauCeti.WassersteinSpace 1` formulation of `MeasureTheory.support_theorem`. -/
theorem support_theorem_wassersteinSpace {n : ℕ}
    (μ ν : TauCeti.WassersteinSpace 1 (EuclideanSpace ℝ (Fin n)))
    {π : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hπ : TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2) π
      ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) : Measure (EuclideanSpace ℝ (Fin n)))
      ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) : Measure (EuclideanSpace ℝ (Fin n)))) :
    ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      IsOneWassersteinKantorovichPotential
        ((μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) : Measure (EuclideanSpace ℝ (Fin n)))
        ((ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin n))) : Measure (EuclideanSpace ℝ (Fin n)))
        f ∧
      π (stretchSet f) = 1 ∧
      π.support ⊆ stretchSet f ∧
      IsClosed (stretchSet f) ∧
      IsGlobalLipschitzCover (n + 1) (stretchSet f) ∧
      IsCountableLipschitzImage (n + 1) (stretchSet f) ∧
      TauCeti.CountablyRectifiable (n + 1) (stretchSet f) ∧
      dimH π.support ≤ (n : ℝ≥0∞) + 1 :=
  support_theorem μ.hasFiniteMoment ν.hasFiniteMoment hπ

/-- Hausdorff dimension upper bound `dimH π.support ≤ n + 1` for every optimal `1`-Wasserstein
coupling `π` between finite-first-moment probability measures on `EuclideanSpace ℝ (Fin n)`. -/
theorem dimH_support_le_of_isOptimalCoupling {n : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 1 μ) (hν : TauCeti.HasFiniteMoment 1 ν)
    {π : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))}
    (hπ : TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2) π μ ν) :
    dimH π.support ≤ (n : ℝ≥0∞) + 1 :=
  let ⟨_, _, _, _, _, _, _, _, hdim⟩ := support_theorem hμ hν hπ
  hdim

end SupportTheorem

end Papers.arxiv_2606_15249
