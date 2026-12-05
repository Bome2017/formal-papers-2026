module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Neumayer, Tino Ullrich, "A sharp
   bound for sampling widths in the uniform norm: kernel $D$-optimal designs and oversampling",
   arXiv:2609.15556, https://arxiv.org/abs/2609.15556. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.SubsetWidth

import PaperLib.Analysis.Approximation.MuntzSzasz

/-!
# Subset Selection Bounds in Hilbert Spaces via Kernel $D$-Optimal Designs

This module formalizes the Hilbert-space subset selection inequality comparing subset $m$-widths
`Metric.subsetWidth` ($\tau_m(A)$) and Kolmogorov $n$-widths `Metric.kolmogorovWidth` ($d_n(A)$)
via approximate $D$-optimal designs (maximizing $m \times m$ Gram determinants over $A$), together
with its constant-oversampling and double-oversampling corollaries.

## Main declarations

* `KernelDesign.subsetWidth_le_kolmogorovWidth`: for every nonempty bounded subset `A` of a real
  or complex inner product space and integers `1 ≤ n ≤ m`,
  `Metric.subsetWidth 𝕜 A m ≤ ((m + 1 : ℕ) : ℝ) / ((m - n + 1 : ℕ) : ℝ) *`
  `Metric.kolmogorovWidth 𝕜 A n`.
* `KernelDesign.div_add_one_le_div_sub_one_of_ceil_le`: arithmetic bound
  `((m + 1 : ℕ) : ℝ) / ((m - n + 1 : ℕ) : ℝ) ≤ b / (b - 1)` for `1 < b` and `⌈b * n⌉₊ ≤ m`.
* `KernelDesign.subsetWidth_ceil_le`: constant-oversampling bound
  `Metric.subsetWidth 𝕜 A ⌈b * n⌉₊ ≤ (b / (b - 1)) * Metric.kolmogorovWidth 𝕜 A n` for `1 < b` and
  `1 ≤ n`.
* `KernelDesign.subsetWidth_two_mul_le`: double-oversampling bound
  `Metric.subsetWidth 𝕜 A (2 * n) ≤ 2 * Metric.kolmogorovWidth 𝕜 A n` for `1 ≤ n`.

## Source correspondence

* `main.tex` (Section 2):
  - `\label{thm:hilbert}`: `KernelDesign.subsetWidth_le_kolmogorovWidth`
  - `\label{cor:rb}`: `KernelDesign.div_add_one_le_div_sub_one_of_ceil_le`,
    `KernelDesign.subsetWidth_ceil_le`, `KernelDesign.subsetWidth_two_mul_le`

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

namespace KernelDesign

section Helpers

private lemma exists_eta_eps_of_mul_lt {C d r : ℝ} (hC : 0 < C) (hd : 0 ≤ d) (hr : C * d < r) :
    ∃ η ε : ℝ, d < η ∧ 0 < η ∧ 0 < ε ∧ ε < 1 ∧ C * (η / Real.sqrt (1 - ε)) < r := by
  have hrpos : 0 < r := lt_of_le_of_lt (mul_nonneg hC.le hd) hr
  let η : ℝ := (d + r / C) / 2
  have hd_lt_rC : d < r / C := (lt_div_iff₀ hC).mpr (by linarith)
  have hd_lt_η : d < η := by dsimp [η]; linarith
  have hη_pos : 0 < η := lt_of_le_of_lt hd hd_lt_η
  have hCη_lt : C * η < r := by
    have hη_lt : η < r / C := by dsimp [η]; linarith
    exact (lt_div_iff₀' hC).mp hη_lt
  let u : ℝ := C * η / r
  have hu_pos : 0 < u := div_pos (mul_pos hC hη_pos) hrpos
  have hu_lt_one : u < 1 := (div_lt_one hrpos).mpr hCη_lt
  have hu_sq_lt_one : u ^ 2 < 1 := by nlinarith
  let ε : ℝ := (1 - u ^ 2) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hε_lt_one : ε < 1 := by
    have : 0 ≤ u ^ 2 := sq_nonneg u
    dsimp [ε]; linarith
  have h1mε : 1 - ε = (1 + u ^ 2) / 2 := by dsimp [ε]; ring
  have hu_sq_lt_1mε : u ^ 2 < 1 - ε := by rw [h1mε]; linarith
  have hsqrt_pos : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr (by linarith)
  have hu_lt_sqrt : u < Real.sqrt (1 - ε) := by
    rw [← Real.sqrt_sq hu_pos.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg u) hu_sq_lt_1mε
  have hbound : C * (η / Real.sqrt (1 - ε)) < r := by
    rw [← mul_div_assoc, div_lt_iff₀ hsqrt_pos]
    calc
      C * η = u * r := by dsimp [u]; field_simp
      _ < Real.sqrt (1 - ε) * r := mul_lt_mul_of_pos_right hu_lt_sqrt hrpos
      _ = r * Real.sqrt (1 - ε) := mul_comm _ _
  exact ⟨η, ε, hd_lt_η, hη_pos, hε_pos, hε_lt_one, hbound⟩

private lemma exists_subspace_of_kolmogorovWidth_lt {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {A : Set H}
    (hAbdd : Bornology.IsBounded A) {n : ℕ} {η : ℝ}
    (hη : Metric.kolmogorovWidth 𝕜 A n < η) :
    ∃ V : Submodule 𝕜 H, FiniteDimensional 𝕜 V ∧ Module.finrank 𝕜 V ≤ n ∧
      ∀ x ∈ A, Metric.infDist x (V : Set H) ≤ η := by
  have hnot : ¬ η ≤ Metric.kolmogorovWidth 𝕜 A n := not_le.mpr hη
  rw [Metric.le_kolmogorovWidth_iff hAbdd] at hnot
  push Not at hnot
  obtain ⟨V, hVrank, hVerr⟩ := hnot
  have hfin : FiniteDimensional 𝕜 V :=
    Module.rank_lt_aleph0_iff.mp
      (hVrank.trans_lt (Cardinal.natCast_lt_aleph0 : (n : Cardinal) < Cardinal.aleph0))
  have hVfin : Module.finrank 𝕜 V ≤ n :=
    Nat.cast_le.mp (by rw [Module.finrank_eq_rank]; exact hVrank)
  refine ⟨V, hfin, hVfin, fun x hx ↦ ?_⟩
  exact (Metric.infDist_le_worstApproxError
    (Metric.bddAbove_image_infDist_of_isBounded hAbdd V) hx).trans hVerr.le

private lemma sq_card_le_sum_mul_sum_inv {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 < f i) :
    (s.card : ℝ) ^ 2 ≤ (∑ i ∈ s, f i) * ∑ i ∈ s, (f i)⁻¹ := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ Real.sqrt (f i))
    (fun i ↦ (Real.sqrt (f i))⁻¹)
  have h1 : ∑ i ∈ s, Real.sqrt (f i) * (Real.sqrt (f i))⁻¹ = (s.card : ℝ) := by
    calc
      ∑ i ∈ s, Real.sqrt (f i) * (Real.sqrt (f i))⁻¹
          = ∑ _i ∈ s, (1 : ℝ) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hf i hi)).ne'
      _ = (s.card : ℝ) := by simp
  have h2 : ∑ i ∈ s, (Real.sqrt (f i)) ^ 2 = ∑ i ∈ s, f i :=
    Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hf i hi).le
  have h3 : ∑ i ∈ s, ((Real.sqrt (f i))⁻¹) ^ 2 = ∑ i ∈ s, (f i)⁻¹ := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inv_pow, Real.sq_sqrt (hf i hi).le]
  simpa only [h1, h2, h3] using hcs

private lemma card_filter_le_fin {m n : ℕ} (hmn : n ≤ m) :
    (Finset.univ.filter (fun i : Fin (m + 1) ↦ n ≤ (i : ℕ))).card = m - n + 1 := by
  let s : Finset (Fin (m + 1)) := Finset.univ.filter (fun i : Fin (m + 1) ↦ n ≤ (i : ℕ))
  have himg : s.image Fin.val = Finset.Ico n (m + 1) := by
    ext k
    simp only [s, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, i.isLt⟩
    · rintro ⟨hkn, hkm⟩
      exact ⟨⟨k, hkm⟩, hkn, rfl⟩
  have hcard : s.card = (s.image Fin.val).card :=
    (Finset.card_image_of_injective s Fin.val_injective).symm
  rw [hcard, himg, Nat.card_Ico]
  omega

private lemma trace_inv_gram_mul_infDist_sq_le {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {A : Set H} {m : ℕ}
    {S_det : Set ℝ} (hS_eq : S_det = { r : ℝ | ∃ v : Fin m → H, (∀ i, v i ∈ A) ∧
      RCLike.re (Matrix.gram 𝕜 v).det = r })
    (hS_bdd : BddAbove S_det) {Δ ε : ℝ} (hΔ_eq : Δ = sSup S_det) (hΔ_pos : 0 < Δ)
    (hε_lt : ε < 1) {a : Fin m → H} (haA : ∀ i, a i ∈ A)
    (ha_det : (1 - ε) * Δ ≤ RCLike.re (Matrix.gram 𝕜 a).det)
    {a₀ : H} (ha₀A : a₀ ∈ A) (ha₀_not : a₀ ∉ Submodule.span 𝕜 (Set.range a)) :
    LinearIndependent 𝕜 (Fin.snoc a a₀) ∧
      RCLike.re (Matrix.gram 𝕜 (Fin.snoc a a₀))⁻¹.trace *
        Metric.infDist a₀ (Submodule.span 𝕜 (Set.range a) : Set H) ^ 2 ≤
          ((m + 1 : ℕ) : ℝ) / (1 - ε) := by
  have h1mε_pos : 0 < 1 - ε := sub_pos.mpr hε_lt
  have hdet_a_pos : 0 < RCLike.re (Matrix.gram 𝕜 a).det :=
    lt_of_lt_of_le (mul_pos h1mε_pos hΔ_pos) ha_det
  let a' : Fin (m + 1) → H := Fin.snoc a a₀
  let dist0 : ℝ := Metric.infDist a₀ (Submodule.span 𝕜 (Set.range a) : Set H)
  have hdist0_pos : 0 < dist0 := by
    let W : Submodule 𝕜 H := Submodule.span 𝕜 (Set.range a)
    have hdiff_ne : a₀ - (W.starProjection a₀ : H) ≠ 0 := by
      intro hzero
      apply ha₀_not
      rw [sub_eq_zero.mp hzero]
      exact W.starProjection_apply_mem a₀
    rw [show dist0 = ‖a₀ - (W.starProjection a₀ : H)‖ from
      Matrix.infDist_span_range_eq_norm_sub_starProjection a a₀]
    exact norm_pos_iff.mpr hdiff_ne
  have hsnoc_det : RCLike.re (Matrix.gram 𝕜 a').det =
      RCLike.re (Matrix.gram 𝕜 a).det * dist0 ^ 2 :=
    Matrix.re_det_gram_snoc a a₀
  have hsnoc_pos : 0 < RCLike.re (Matrix.gram 𝕜 a').det := by
    rw [hsnoc_det]
    exact mul_pos hdet_a_pos (pow_pos hdist0_pos 2)
  have hsnoc_ne : (Matrix.gram 𝕜 a').det ≠ 0 := fun h ↦ by simp [h] at hsnoc_pos
  have ha'_ind : LinearIndependent 𝕜 a' := Matrix.linearIndependent_of_det_gram_ne_zero hsnoc_ne
  have ha'_mem : ∀ j : Fin (m + 1), a' j ∈ A :=
    Fin.lastCases (by simpa [a'] using ha₀A) (fun j ↦ by simpa [a'] using haA j)
  have hΔ_sub (j : Fin (m + 1)) : RCLike.re (Matrix.gram 𝕜 (a' ∘ j.succAbove)).det ≤ Δ := by
    rw [hΔ_eq]
    refine le_csSup hS_bdd ?_
    rw [hS_eq]
    exact ⟨a' ∘ j.succAbove, fun i ↦ ha'_mem (j.succAbove i), rfl⟩
  have hmul_le := Matrix.re_trace_inv_gram_mul_re_det_le ha'_ind hΔ_sub
  rw [hsnoc_det, ← mul_assoc, mul_right_comm] at hmul_le
  have hΔ_le : Δ ≤ RCLike.re (Matrix.gram 𝕜 a).det / (1 - ε) :=
    (le_div_iff₀' h1mε_pos).mpr ha_det
  have hrhs : ((m + 1 : ℕ) : ℝ) * Δ ≤
      (((m + 1 : ℕ) : ℝ) / (1 - ε)) * RCLike.re (Matrix.gram 𝕜 a).det := by
    calc
      ((m + 1 : ℕ) : ℝ) * Δ
          ≤ ((m + 1 : ℕ) : ℝ) * (RCLike.re (Matrix.gram 𝕜 a).det / (1 - ε)) :=
            mul_le_mul_of_nonneg_left hΔ_le (by positivity)
      _ = (((m + 1 : ℕ) : ℝ) / (1 - ε)) * RCLike.re (Matrix.gram 𝕜 a).det := by ring
  have hmul_det := hmul_le.trans hrhs
  exact ⟨ha'_ind, le_of_mul_le_mul_right hmul_det hdet_a_pos⟩

private lemma trace_inv_gram_snoc_ge {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {A : Set H} {m n : ℕ}
    (hmn : n ≤ m) {v : Fin (m + 1) → H} (hv_ind : LinearIndependent 𝕜 v)
    (hvA : ∀ j, v j ∈ A) (V : Submodule 𝕜 H) [FiniteDimensional 𝕜 V]
    (hVfin : Module.finrank 𝕜 V ≤ n) {η : ℝ} (hη_pos : 0 < η)
    (hinf : ∀ x ∈ A, Metric.infDist x (V : Set H) ≤ η) :
    ((m - n + 1 : ℕ) : ℝ) ^ 2 ≤
      (((m + 1 : ℕ) : ℝ) * η ^ 2) * RCLike.re (Matrix.gram 𝕜 v)⁻¹.trace := by
  let E := EuclideanSpace 𝕜 (Fin (m + 1))
  let b : OrthonormalBasis (Fin (m + 1)) 𝕜 E := EuclideanSpace.basisFun (Fin (m + 1)) 𝕜
  have hdim : Module.finrank 𝕜 E = m + 1 := finrank_euclideanSpace_fin
  let T : E →L[𝕜] H := (b.toBasis.constr 𝕜 v).toContinuousLinearMap
  have hTv : ∀ j, T (b j) = v j := fun j ↦ by
    change b.toBasis.constr 𝕜 v (b.toBasis j) = v j
    exact b.toBasis.constr_basis 𝕜 v j
  have hspec := Matrix.re_trace_inv_gram_eq_sum_inv_eigenvalues hdim b T hv_ind hTv
  have htail := LinearMap.IsSymmetric.sum_eigenvalues_tail_le_sum_infDist_sq hdim b T V hVfin
  dsimp only at hspec htail
  rcases hspec with ⟨heig_pos, htrace⟩
  let T₀ := T.toLinearMap.rangeRestrict
  let hA : (T₀.adjoint ∘ₗ T₀).IsSymmetric := LinearMap.isSymmetric_adjoint_comp_self T₀
  let lam : Fin (m + 1) → ℝ := hA.eigenvalues hdim
  let s : Finset (Fin (m + 1)) := Finset.univ.filter (fun i : Fin (m + 1) ↦ n ≤ (i : ℕ))
  have htail_ub : ∑ i ∈ s, lam i ≤ ((m + 1 : ℕ) : ℝ) * η ^ 2 := by
    refine htail.trans ?_
    calc
      ∑ j : Fin (m + 1), Metric.infDist (T (b j)) (V : Set H) ^ 2
          ≤ ∑ _j : Fin (m + 1), η ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [hTv j]
            exact pow_le_pow_left₀ Metric.infDist_nonneg (hinf (v j) (hvA j)) 2
      _ = ((m + 1 : ℕ) : ℝ) * η ^ 2 := by simp
  have hcs := sq_card_le_sum_mul_sum_inv s lam fun i _ ↦ heig_pos i
  rw [card_filter_le_fin hmn] at hcs
  have hinv_sub : ∑ i ∈ s, (lam i)⁻¹ ≤ RCLike.re (Matrix.gram 𝕜 v)⁻¹.trace := by
    rw [htrace]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun i _ _ ↦ inv_nonneg.mpr (heig_pos i).le
  have hsum_inv_nonneg : 0 ≤ ∑ i ∈ s, (lam i)⁻¹ :=
    Finset.sum_nonneg fun i _ ↦ inv_nonneg.mpr (heig_pos i).le
  have hmul_ub : (∑ i ∈ s, lam i) * (∑ i ∈ s, (lam i)⁻¹) ≤
      (((m + 1 : ℕ) : ℝ) * η ^ 2) * RCLike.re (Matrix.gram 𝕜 v)⁻¹.trace :=
    mul_le_mul htail_ub hinv_sub hsum_inv_nonneg (by positivity)
  exact hcs.trans hmul_ub

end Helpers

/-! ### Main Theorems -/

/-- **Hilbert subset selection bound**: for every nonempty bounded subset `A` of a real or complex
inner product space `H` and all integers `1 ≤ n ≤ m`,
`Metric.subsetWidth 𝕜 A m ≤ ((m + 1 : ℕ) : ℝ) / ((m - n + 1 : ℕ) : ℝ) *`
`Metric.kolmogorovWidth 𝕜 A n`. -/
theorem subsetWidth_le_kolmogorovWidth {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {A : Set H}
    (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A) {m n : ℕ}
    (hn : 1 ≤ n) (hmn : n ≤ m) :
    Metric.subsetWidth 𝕜 A m ≤
      ((m + 1 : ℕ) : ℝ) / ((m - n + 1 : ℕ) : ℝ) * Metric.kolmogorovWidth 𝕜 A n := by
  classical
  let C : ℝ := ((m + 1 : ℕ) : ℝ) / ((m - n + 1 : ℕ) : ℝ)
  have hC_pos : 0 < C := by positivity
  let S_det : Set ℝ := { r : ℝ | ∃ v : Fin m → H, (∀ i, v i ∈ A) ∧
    RCLike.re (Matrix.gram 𝕜 v).det = r }
  have hS_ne : S_det.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hAne
    exact ⟨RCLike.re (Matrix.gram 𝕜 (fun _ : Fin m ↦ x₀)).det, fun _ ↦ x₀, fun _ ↦ hx₀, rfl⟩
  have hS_bdd : BddAbove S_det := by
    obtain ⟨R, hR⟩ := hAbdd.subset_closedBall (0 : H)
    refine ⟨(max R 0 ^ 2) ^ m, ?_⟩
    rintro _ ⟨v, hvA, rfl⟩
    have hv_sq : ∀ i : Fin m, ‖v i‖ ^ 2 ≤ max R 0 ^ 2 := fun i ↦ by
      have hvi : ‖v i‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR (hvA i)
      exact pow_le_pow_left₀ (norm_nonneg _) (hvi.trans (le_max_left R 0)) 2
    simpa [Fintype.card_fin] using Matrix.re_det_gram_le_pow hv_sq
  let Δ : ℝ := sSup S_det
  have hΔ_nonneg : 0 ≤ Δ := Real.sSup_nonneg <| by
    rintro _ ⟨v, -, rfl⟩
    exact Matrix.re_det_gram_nonneg v
  rcases hΔ_nonneg.eq_or_lt with hΔ_zero | hΔ_pos
  · have hdet_zero : ∀ v : Fin m → H, (∀ i, v i ∈ A) →
        RCLike.re (Matrix.gram 𝕜 v).det = 0 := fun v hvA ↦
      le_antisymm
        ((le_csSup hS_bdd ⟨v, hvA, rfl⟩).trans_eq hΔ_zero.symm)
        (Matrix.re_det_gram_nonneg v)
    obtain ⟨S, hSA, hScard, hspan⟩ :=
      Submodule.exists_finset_card_lt_subset_span_of_det_gram_eq_zero (by omega) hdet_zero
    rw [Metric.subsetWidth_eq_zero_of_subset_span hSA hScard.le hspan]
    exact mul_nonneg hC_pos.le (Metric.kolmogorovWidth_nonneg 𝕜 A n)
  · refine le_of_forall_gt fun r hr ↦ ?_
    obtain ⟨η, ε, hd_lt_η, hη_pos, hε_pos, hε_lt_one, hr_bound⟩ :=
      exists_eta_eps_of_mul_lt hC_pos (Metric.kolmogorovWidth_nonneg 𝕜 A n) hr
    obtain ⟨V, hVfin_dim, hVfin, hinf⟩ :=
      exists_subspace_of_kolmogorovWidth_lt hAbdd hd_lt_η
    have hlt_Δ : (1 - ε) * Δ < sSup S_det := by
      change (1 - ε) * Δ < Δ
      nlinarith
    obtain ⟨_, ⟨a, haA, rfl⟩, ha_det⟩ := exists_lt_of_lt_csSup hS_ne hlt_Δ
    let S : Finset H := Finset.univ.image a
    have hSA : (S : Set H) ⊆ A := by
      simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.range_subset_iff]
      exact haA
    have hScard : S.card ≤ m := Finset.card_image_le.trans (Finset.card_fin m).le
    have hSrange : (S : Set H) = Set.range a := by simp [S]
    have htol_nonneg : 0 ≤ C * (η / Real.sqrt (1 - ε)) := by
      have : 0 < 1 - ε := sub_pos.mpr hε_lt_one
      positivity
    have hdist_all : ∀ a₀ ∈ A,
        Metric.infDist a₀ (Submodule.span 𝕜 (S : Set H) : Set H) ≤
          C * (η / Real.sqrt (1 - ε)) := by
      intro a₀ ha₀A
      rw [hSrange]
      by_cases ha₀_mem : a₀ ∈ Submodule.span 𝕜 (Set.range a)
      · exact (Metric.infDist_zero_of_mem ha₀_mem).trans_le htol_nonneg
      · obtain ⟨ha'_ind, htrace_mul⟩ := trace_inv_gram_mul_infDist_sq_le rfl hS_bdd rfl
          hΔ_pos hε_lt_one haA ha_det.le ha₀A ha₀_mem
        let a' : Fin (m + 1) → H := Fin.snoc a a₀
        have ha'_mem : ∀ j : Fin (m + 1), a' j ∈ A :=
          Fin.lastCases (by simpa [a'] using ha₀A) (fun j ↦ by simpa [a'] using haA j)
        have htrace_ge := trace_inv_gram_snoc_ge hmn ha'_ind ha'_mem V hVfin hη_pos hinf
        let dist0 : ℝ := Metric.infDist a₀ (Submodule.span 𝕜 (Set.range a) : Set H)
        let k : ℝ := ((m - n + 1 : ℕ) : ℝ)
        have hk_pos : 0 < k := by positivity
        have h1mε_pos : 0 < 1 - ε := sub_pos.mpr hε_lt_one
        have hsq_le : (k * dist0) ^ 2 ≤
            (((m + 1 : ℕ) : ℝ) * (η / Real.sqrt (1 - ε))) ^ 2 := by
          calc
            (k * dist0) ^ 2
                = k ^ 2 * dist0 ^ 2 := by ring
            _ ≤ ((((m + 1 : ℕ) : ℝ) * η ^ 2) *
                  RCLike.re (Matrix.gram 𝕜 a')⁻¹.trace) * dist0 ^ 2 :=
                mul_le_mul_of_nonneg_right htrace_ge (sq_nonneg dist0)
            _ = (((m + 1 : ℕ) : ℝ) * η ^ 2) *
                  (RCLike.re (Matrix.gram 𝕜 a')⁻¹.trace * dist0 ^ 2) := by ring
            _ ≤ (((m + 1 : ℕ) : ℝ) * η ^ 2) * (((m + 1 : ℕ) : ℝ) / (1 - ε)) :=
                mul_le_mul_of_nonneg_left htrace_mul (by positivity)
            _ = (((m + 1 : ℕ) : ℝ) * (η / Real.sqrt (1 - ε))) ^ 2 := by
                rw [mul_pow, div_pow, Real.sq_sqrt h1mε_pos.le]
                ring
        have hlin_le : k * dist0 ≤ ((m + 1 : ℕ) : ℝ) * (η / Real.sqrt (1 - ε)) :=
          le_of_sq_le_sq hsq_le (by positivity)
        calc
          dist0 ≤ (((m + 1 : ℕ) : ℝ) * (η / Real.sqrt (1 - ε))) / k :=
                (le_div_iff₀' hk_pos).mpr hlin_le
          _ = C * (η / Real.sqrt (1 - ε)) := by dsimp [C, k]; ring
    exact (Metric.subsetWidth_le_of_forall_infDist_le hSA hScard htol_nonneg hdist_all).trans_lt
      hr_bound

/-- Arithmetic oversampling bound: for `1 < b` and `⌈b * n⌉₊ ≤ m`,
`((m + 1 : ℕ) : ℝ) / ((m - n + 1 : ℕ) : ℝ) ≤ b / (b - 1)`. -/
theorem div_add_one_le_div_sub_one_of_ceil_le {b : ℝ} (hb : 1 < b) {m n : ℕ}
    (hm : Nat.ceil (b * n) ≤ m) :
    ((m + 1 : ℕ) : ℝ) / ((m - n + 1 : ℕ) : ℝ) ≤ b / (b - 1) := by
  have hbn_le_m : b * (n : ℝ) ≤ (m : ℝ) := Nat.ceil_le.mp hm
  have hnm : n ≤ m := by
    by_cases hn0 : n = 0
    · subst hn0; exact Nat.zero_le m
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      have hn_lt_m : (n : ℝ) < (m : ℝ) := (lt_mul_of_one_lt_left hn_pos hb).trans_le hbn_le_m
      exact Nat.le_of_lt (Nat.cast_lt.mp hn_lt_m)
  have hden_pos : 0 < ((m - n + 1 : ℕ) : ℝ) := by positivity
  have hb1_pos : 0 < b - 1 := sub_pos.mpr hb
  rw [div_le_div_iff₀ hden_pos hb1_pos]
  have hcast : ((m - n + 1 : ℕ) : ℝ) = (m : ℝ) - (n : ℝ) + 1 := by
    rw [Nat.cast_add, Nat.cast_sub hnm, Nat.cast_one]
  rw [hcast, Nat.cast_add, Nat.cast_one]
  nlinarith

/-- **Constant-oversampling Hilbert subset selection bound**: for every nonempty bounded subset `A`
of a real or complex inner product space, `1 < b`, and `1 ≤ n`,
`Metric.subsetWidth 𝕜 A ⌈b * n⌉₊ ≤ (b / (b - 1)) * Metric.kolmogorovWidth 𝕜 A n`. -/
theorem subsetWidth_ceil_le {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {A : Set H}
    (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A) {b : ℝ} (hb : 1 < b)
    {n : ℕ} (hn : 1 ≤ n) :
    Metric.subsetWidth 𝕜 A (Nat.ceil (b * n)) ≤
      (b / (b - 1)) * Metric.kolmogorovWidth 𝕜 A n := by
  let m : ℕ := Nat.ceil (b * n)
  have hmn : n ≤ m := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hlt : (n : ℝ) < (m : ℝ) :=
      (lt_mul_of_one_lt_left hn_pos hb).trans_le (Nat.le_ceil _)
    exact (Nat.cast_lt.mp hlt).le
  have hthm := subsetWidth_le_kolmogorovWidth (𝕜 := 𝕜) hAne hAbdd hn hmn
  have hcoef := div_add_one_le_div_sub_one_of_ceil_le hb (le_rfl : m ≤ m)
  exact hthm.trans (mul_le_mul_of_nonneg_right hcoef (Metric.kolmogorovWidth_nonneg 𝕜 A n))

/-- **Double-oversampling Hilbert subset selection bound**: for every nonempty bounded subset `A` of
a real or complex inner product space and `1 ≤ n`,
`Metric.subsetWidth 𝕜 A (2 * n) ≤ 2 * Metric.kolmogorovWidth 𝕜 A n`. -/
theorem subsetWidth_two_mul_le {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {A : Set H}
    (hAne : A.Nonempty) (hAbdd : Bornology.IsBounded A) {n : ℕ} (hn : 1 ≤ n) :
    Metric.subsetWidth 𝕜 A (2 * n) ≤ 2 * Metric.kolmogorovWidth 𝕜 A n := by
  have hceil : Nat.ceil ((2 : ℝ) * (n : ℕ)) = 2 * n := by
    norm_cast
    exact Nat.ceil_natCast (2 * n)
  have h := subsetWidth_ceil_le (𝕜 := 𝕜) hAne hAbdd (b := 2) (by norm_num) hn
  rw [hceil] at h
  norm_num at h
  exact h

end KernelDesign

end
