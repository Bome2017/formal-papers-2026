module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wangjun Yuan, "Limiting moments of sample
covariance matrices from large fold tensor vectors", arXiv:2610.33687 (v1),
https://arxiv.org/abs/2610.33687. Original paper copyright (c) 2026 Wangjun Yuan, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/
public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2610_33687.Defs

import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.Integration
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Norm-Moment Polynomials, Degree Recurrence, and Asymptotic Expansions

Combinatorial, polynomial, probabilistic, and asymptotic properties of the norm-moment polynomial
$H_n(d)$ (`normMomentSum`, `normMomentPoly`) associated with an
admissible base entry $\xi$.

## Main declarations
- `normMomentSum_eq_sum_piAntidiag`: multinomial expansion of
  `normMomentSum mSeq n d` over `Finset.piAntidiag` when `mSeq 0 = 1`.
- `normMomentSum_eq_integral_sum_norm_sq_pow`,
  `integral_sum_norm_sq_pow_eq_normMomentSum`: equality of $H_n(d)$ with the
  $2d$-th Euclidean norm moment $\mathbb{E}[(\sum_{b < n} \|\xi_b\|^2)^d]$ on the canonical product
  space and for arbitrary i.i.d. copies.
- `monic_normMomentPoly`, `degree_normMomentPoly`: monicity and
  exact degree $d$ of `normMomentPoly mSeq d` when `mSeq 2 = 1`.
- `normMomentSum_rec`, `normMomentSum_one`,
  `normMomentSum_two`: exponential-generating-function degree recurrence for
  $H_n(d)$ and closed forms for $d = 1, 2$.
- `pow_le_normMomentSum`, `normMomentSum_pos`,
  `one_le_normMomentSum_div_pow`, `one_le_absMoment_four`,
  `prod_normMomentSum_le_of_sum_eq`: Jensen and Lyapunov moment inequalities for
  $H_n(d)$.
- `absMoment_four_eq_one_iff_ae_norm_eq_one`,
  `normMomentSum_eq_pow_of_ae_norm_eq_one`: unit-modulus characterization
  $m_4 = 1 \iff \|\xi\| = 1$ almost surely and exact identity $H_n(d) = n^d$.
- `exists_abs_normMomentSum_div_pow_sub_le`,
  `isBigO_normMomentSum_div_pow_sub`,
  `exists_abs_log_normMomentSum_div_pow_sub_le`,
  `isBigO_log_normMomentSum_div_pow_sub`,
  `exists_abs_log_normMomentSum_ratio_sub_le`,
  `isBigO_log_normMomentSum_ratio_sub`: quantitative $O(n^{-2})$ expansions for
  $H_n(d) / n^d$, $\log(H_n(d) / n^d)$, and $\log(H_n(p) / (n H_n(p - 1)))$.

## Source correspondence
- `Limiting_moments_20261024_arXiv.tex` (`arXiv:2610.33687v1`):
  - Section 1: `\label{eq-H-explicit}`,
    `\label{eq-H-degree-recursion}`.
  - Section 3: `\label{lem-norm-moment-polynomial}`.
  - Section 4: `\label{eq-norm-product-bound}`, `\label{eq-crossing-relative-scale}`.
  - Section 6: `\label{sec:example-unit-modulus}`, `\label{eq-example-higher-order-log}`.

## Formalization notes
None.
-/

public section

open Asymptotics Filter Finset MeasureTheory PowerSeries ProbabilityTheory Topology

namespace Papers.arxiv_2610_33687

section KernelPartition

private def kerFinpartition {d n : ℕ} (f : Fin d → Fin n) :
    Finpartition (Finset.univ : Finset (Fin d)) :=
  @Finpartition.ofSetoid (Fin d) _ _ (Setoid.ker f) (fun x y ↦ decEq (f x) (f y))

private lemma mem_part_kerFinpartition {d n : ℕ} (f : Fin d → Fin n) (a b : Fin d) :
    b ∈ (kerFinpartition f).part a ↔ f a = f b :=
  @Finpartition.mem_part_ofSetoid_iff_rel (Fin d) _ a _ (Setoid.ker f)
    (fun x y ↦ decEq (f x) (f y)) b

private lemma kerFinpartition_of_emb {d n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin d))) (φ : ↥π.parts ↪ Fin n) :
    kerFinpartition (fun j ↦ φ ⟨π.part j, π.part_mem.mpr (Finset.mem_univ j)⟩) = π := by
  let f : Fin d → Fin n := fun j ↦ φ ⟨π.part j, π.part_mem.mpr (Finset.mem_univ j)⟩
  let P := kerFinpartition f
  have hpart : ∀ j : Fin d, P.part j = π.part j := fun j ↦ by
    ext k
    rw [mem_part_kerFinpartition, show (f j = f k) ↔ π.part j = π.part k by
      simp [f, φ.injective.eq_iff, Subtype.ext_iff],
      π.mem_part_iff_part_eq_part (Finset.mem_univ k) (Finset.mem_univ j), eq_comm]
  ext B
  exact ⟨fun hB ↦ let ⟨j, _, hj⟩ := P.part_surjOn hB; hj ▸ hpart j ▸ π.part_mem.mpr (mem_univ j),
    fun hB ↦ let ⟨j, _, hj⟩ := π.part_surjOn hB; hj ▸ (hpart j).symm ▸ P.part_mem.mpr (mem_univ j)⟩

private noncomputable def kerFiberEquiv {d n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin d))) :
    (↥π.parts ↪ Fin n) ≃ {f : Fin d → Fin n // kerFinpartition f = π} where
  toFun φ := ⟨fun j ↦ φ ⟨π.part j, π.part_mem.mpr (Finset.mem_univ j)⟩,
    kerFinpartition_of_emb π φ⟩
  invFun f :=
    { toFun := fun B ↦ f.1 (π.nonempty_of_mem_parts B.2).choose
      inj' := fun B₁ B₂ h ↦ by
        have hx₁ := (π.nonempty_of_mem_parts B₁.2).choose_spec
        have hx₂ := (π.nonempty_of_mem_parts B₂.2).choose_spec
        have hmem := (mem_part_kerFinpartition f.1 _ _).mpr h
        rw [f.2, π.part_eq_of_mem B₁.2 hx₁] at hmem
        exact Subtype.ext (π.eq_of_mem_parts B₁.2 B₂.2 hmem hx₂) }
  left_inv φ := DFunLike.ext _ _ fun B ↦
    congrArg φ (Subtype.ext (π.part_eq_of_mem B.2 (π.nonempty_of_mem_parts B.2).choose_spec))
  right_inv f := Subtype.ext (funext fun j ↦ by
    let B : ↥π.parts := ⟨π.part j, π.part_mem.mpr (Finset.mem_univ j)⟩
    have hj : j ∈ (kerFinpartition f.1).part (π.nonempty_of_mem_parts B.2).choose := by
      rw [f.2, π.part_eq_of_mem B.2 (π.nonempty_of_mem_parts B.2).choose_spec]
      exact π.mem_part (Finset.mem_univ j)
    exact (mem_part_kerFinpartition f.1 _ j).mp hj)

private lemma prod_seqDeg_of_emb {mSeq : ℕ → ℝ} (hm0 : mSeq 0 = 1) {d n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin d))) (φ : ↥π.parts ↪ Fin n) :
    (∏ b : Fin n, mSeq (2 * seqDeg b (fun j ↦ φ ⟨π.part j, π.part_mem.mpr (Finset.mem_univ j)⟩))) =
      ∏ B ∈ π.parts, mSeq (2 * #B) := by
  let f : Fin d → Fin n := fun j ↦ φ ⟨π.part j, π.part_mem.mpr (Finset.mem_univ j)⟩
  have hsub : (∏ b : Fin n, mSeq (2 * seqDeg b f)) =
      ∏ b ∈ Finset.univ.image φ, mSeq (2 * seqDeg b f) := by
    refine (Finset.prod_subset (Finset.subset_univ _) fun b _ hb ↦ ?_).symm
    have hdeg : seqDeg b f = 0 := by
      rw [seqDeg_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun j _ hfj ↦ hb (Finset.mem_image.mpr
        ⟨⟨π.part j, π.part_mem.mpr (Finset.mem_univ j)⟩, Finset.mem_univ _, hfj⟩)
    rw [hdeg, mul_zero, hm0]
  rw [hsub, Finset.prod_image fun B₁ _ B₂ _ h ↦ φ.injective h,
    ← Finset.prod_coe_sort π.parts fun B ↦ mSeq (2 * #B)]
  refine Finset.prod_congr rfl fun B _ ↦ ?_
  have hcard : seqDeg (φ B) f = #B.1 := by
    rw [seqDeg_def]; congr 1; ext j
    simp [f, φ.injective.eq_iff, Subtype.ext_iff, π.part_eq_iff_mem B.2]
  rw [hcard]

private lemma normMomentSum_eq_sum_fun {mSeq : ℕ → ℝ} (hm0 : mSeq 0 = 1) (n d : ℕ) :
    normMomentSum mSeq n d = ∑ f : Fin d → Fin n, ∏ b : Fin n, mSeq (2 * seqDeg b f) := by
  rw [normMomentSum_def, ← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin d → Fin n)))
    (t := (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin d)))))
    (g := kerFinpartition) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  let S := Finset.univ.filter fun f : Fin d → Fin n ↦ kerFinpartition f = π
  have hS : (∑ f ∈ S, ∏ b : Fin n, mSeq (2 * seqDeg b f)) =
      ∑ f : {f : Fin d → Fin n // kerFinpartition f = π},
        ∏ b : Fin n, mSeq (2 * seqDeg b f.1) :=
    (Finset.sum_coe_sort S (fun f ↦ ∏ b : Fin n, mSeq (2 * seqDeg b f))).symm.trans
      (Fintype.sum_equiv (Equiv.subtypeEquivRight fun f ↦ by simp [S]) _ _ fun _ ↦ rfl)
  rw [hS, ← (kerFiberEquiv π).sum_comp]
  have hcongr : (∑ φ : ↥π.parts ↪ Fin n,
      ∏ b : Fin n, mSeq (2 * seqDeg b ((kerFiberEquiv π φ).1))) =
      ∑ _φ : ↥π.parts ↪ Fin n, ∏ B ∈ π.parts, mSeq (2 * #B) :=
    Finset.sum_congr rfl fun φ _ ↦ prod_seqDeg_of_emb hm0 π φ
  rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_coe,
    Fintype.card_fin, nsmul_eq_mul]

private lemma card_filter_seqDeg_eq_multinomial (n d : ℕ) (ℓ : Fin n → ℕ)
    (hℓ : ℓ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) d) :
    #{f : Fin d → Fin n | (fun b ↦ seqDeg b f) = ℓ} =
      Nat.multinomial (Finset.univ : Finset (Fin n)) ℓ := by
  let P : MvPolynomial (Fin n) ℕ := (∑ b : Fin n, MvPolynomial.X b) ^ d
  let m : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm ℓ
  have hm_sum : m.sum (fun _ k ↦ k) = d := by
    simpa [m, Finsupp.sum_fintype] using (Finset.mem_piAntidiag.mp hℓ).1
  have hmult : P.coeff m = Nat.multinomial (Finset.univ : Finset (Fin n)) ℓ := by
    rw [MvPolynomial.coeff_sum_X_pow_of_fintype, ite_eq_left hm_sum,
      Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
    rfl
  have hexp : P = ∑ f : Fin d → Fin n,
      ∏ b ∈ (Finset.univ : Finset (Fin n)),
        (MvPolynomial.X b : MvPolynomial (Fin n) ℕ) ^ seqDeg b f := by
    dsimp only [P]; rw [Fintype.sum_pow]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [← Finset.prod_fiberwise (s := (Finset.univ : Finset (Fin d))) f
      (fun j ↦ (MvPolynomial.X (f j) : MvPolynomial (Fin n) ℕ))]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    have hcon : (∏ j ∈ Finset.univ.filter (fun j ↦ f j = b),
        (MvPolynomial.X (f j) : MvPolynomial (Fin n) ℕ)) =
        ∏ _j ∈ Finset.univ.filter (fun j ↦ f j = b), MvPolynomial.X b :=
      Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
    rw [hcon, Finset.prod_const, ← seqDeg_def]
  have hfun : P.coeff m = #{f : Fin d → Fin n | (fun b ↦ seqDeg b f) = ℓ} := by
    rw [hexp, MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_prod_X_pow]
    have hiff : ∀ f : Fin d → Fin n,
        (m = Finsupp.indicator (Finset.univ : Finset (Fin n)) (fun b _ ↦ seqDeg b f)) ↔
          (fun b ↦ seqDeg b f) = ℓ := fun f ↦ by
      rw [Finsupp.ext_iff, funext_iff]; refine forall_congr' fun b ↦ ?_
      rw [Finsupp.indicator_of_mem (Finset.mem_univ b), eq_comm]; rfl
    simp_rw [hiff, Finset.sum_boole, Nat.cast_id]
  exact hfun.symm.trans hmult

/-- Multinomial expansion of `normMomentSum mSeq n d` over `Finset.piAntidiag` when `mSeq 0 = 1`. -/
theorem normMomentSum_eq_sum_piAntidiag {mSeq : ℕ → ℝ} (hm0 : mSeq 0 = 1) (n d : ℕ) :
    normMomentSum mSeq n d = ∑ ℓ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) d,
      (Nat.multinomial (Finset.univ : Finset (Fin n)) ℓ : ℝ) * ∏ b : Fin n, mSeq (2 * ℓ b) := by
  rw [normMomentSum_eq_sum_fun hm0 n d, ← Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Fin d → Fin n)))
    (t := Finset.piAntidiag (Finset.univ : Finset (Fin n)) d)
    (g := fun f b ↦ seqDeg b f)
    (fun f _ ↦ Finset.mem_piAntidiag.mpr ⟨sum_seqDeg_eq f, fun b _ ↦ Finset.mem_univ b⟩)]
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  have hcon : (∑ f ∈ Finset.univ.filter (fun f : Fin d → Fin n ↦ (fun b ↦ seqDeg b f) = ℓ),
      ∏ b : Fin n, mSeq (2 * seqDeg b f)) =
      ∑ _f ∈ Finset.univ.filter (fun f : Fin d → Fin n ↦ (fun b ↦ seqDeg b f) = ℓ),
        ∏ b : Fin n, mSeq (2 * ℓ b) :=
    Finset.sum_congr rfl fun f hf ↦ Finset.prod_congr rfl fun b _ ↦ by
      rw [congr_fun (Finset.mem_filter.mp hf).2 b]
  rw [hcon, Finset.sum_const, card_filter_seqDeg_eq_multinomial n d ℓ hℓ, nsmul_eq_mul]

end KernelPartition

section IntegralAndPolynomial

private lemma prod_norm_sq_eq_prod_seqDeg {Ω : Type*} (ξ : Ω → ℂ) {n d : ℕ}
    (f : Fin d → Fin n) (ω : Fin n → Ω) :
    (∏ j : Fin d, ‖ξ (ω (f j))‖ ^ 2) = ∏ b : Fin n, ‖ξ (ω b)‖ ^ (2 * seqDeg b f) := by
  rw [← Finset.prod_fiberwise (s := (Finset.univ : Finset (Fin d))) f
    (fun j ↦ ‖ξ (ω (f j))‖ ^ 2)]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  have hcon : (∏ j ∈ Finset.univ.filter (fun j : Fin d ↦ f j = b), ‖ξ (ω (f j))‖ ^ 2) =
      ∏ _j ∈ Finset.univ.filter (fun j : Fin d ↦ f j = b), ‖ξ (ω b)‖ ^ 2 :=
    Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
  rw [hcon, Finset.prod_const, ← pow_mul, ← seqDeg_def]

private lemma integrable_sum_norm_sq_pow_pi {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P) (n d : ℕ) :
    Integrable (fun ω : Fin n → Ω ↦ (∑ b : Fin n, ‖ξ (ω b)‖ ^ 2) ^ d)
      (Measure.pi fun _ : Fin n ↦ P) := by
  have hexp : (fun ω : Fin n → Ω ↦ (∑ b : Fin n, ‖ξ (ω b)‖ ^ 2) ^ d) =
      fun ω ↦ ∑ f : Fin d → Fin n, ∏ b : Fin n, ‖ξ (ω b)‖ ^ (2 * seqDeg b f) := by
    ext ω; rw [Fintype.sum_pow]
    exact Finset.sum_congr rfl fun f _ ↦ prod_norm_sq_eq_prod_seqDeg ξ f ω
  rw [hexp]
  exact integrable_finsetSum _ fun f _ ↦
    Integrable.fintype_prod_dep (E := fun _ ↦ Ω) (μ := fun _ ↦ P)
      (f := fun b x ↦ ‖ξ x‖ ^ (2 * seqDeg b f)) fun b ↦ hξ.integrable_norm_pow (2 * seqDeg b f)

/-- For an admissible base entry $\xi$, `normMomentSum (absMoment ξ P) n d` equals the $d$-th
moment of the squared Euclidean norm $\sum_{b < n} \|\xi(\omega_b)\|^2$ under the $n$-fold product
measure. -/
theorem normMomentSum_eq_integral_sum_norm_sq_pow {Ω : Type*} [MeasurableSpace Ω]
    {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P] (hξ : IsAdmissibleBaseEntry ξ P)
    (n d : ℕ) :
    normMomentSum (absMoment ξ P) n d =
      ∫ ω : Fin n → Ω, (∑ b : Fin n, ‖ξ (ω b)‖ ^ 2) ^ d ∂Measure.pi (fun _ ↦ P) := by
  have hexp : ∀ ω : Fin n → Ω, (∑ b : Fin n, ‖ξ (ω b)‖ ^ 2) ^ d =
      ∑ f : Fin d → Fin n, ∏ b : Fin n, ‖ξ (ω b)‖ ^ (2 * seqDeg b f) := fun ω ↦ by
    rw [Fintype.sum_pow]; exact Finset.sum_congr rfl fun f _ ↦ prod_norm_sq_eq_prod_seqDeg ξ f ω
  simp_rw [hexp]
  rw [integral_finsetSum _ fun f _ ↦
    Integrable.fintype_prod_dep (E := fun _ ↦ Ω) (μ := fun _ ↦ P)
      (f := fun b x ↦ ‖ξ x‖ ^ (2 * seqDeg b f)) fun b ↦ hξ.integrable_norm_pow (2 * seqDeg b f),
    normMomentSum_eq_sum_fun (absMoment_zero ξ P) n d]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [MeasureTheory.integral_fintype_prod_eq_prod (E := fun _ : Fin n ↦ Ω)
    (μ := fun _ ↦ P) (fun b x ↦ ‖ξ x‖ ^ (2 * seqDeg b f))]
  exact Finset.prod_congr rfl fun b _ ↦ absMoment_def ξ P (2 * seqDeg b f)

/-- For any family $v_0, \dots, v_{n-1}$ of independent copies of an admissible base entry $\xi$,
the expectation $\mathbb{E}[(\sum_{b < n} \|v_b\|^2)^d]$ equals
`normMomentSum (absMoment ξ P) n d`. -/
theorem integral_sum_norm_sq_pow_eq_normMomentSum {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hξ : IsAdmissibleBaseEntry ξ P) {n : ℕ} {v : Fin n → Ω' → ℂ} {P' : Measure Ω'}
    (hindep : iIndepFun v P')
    (hident : ∀ b : Fin n, IdentDistrib (v b) ξ P' P) (d : ℕ) :
    ∫ ω', (∑ b : Fin n, ‖v b ω'‖ ^ 2) ^ d ∂P' = normMomentSum (absMoment ξ P) n d := by
  let Q := Measure.pi fun _ : Fin n ↦ P
  let v₀ : Fin n → (Fin n → Ω) → ℂ := fun b ω ↦ ξ (ω b)
  have hv₀_indep : iIndepFun v₀ Q := iIndepFun_pi fun _ ↦ hξ.aestronglyMeasurable.aemeasurable
  have hv₀_ident : ∀ b : Fin n, IdentDistrib (v b) (v₀ b) P' Q := fun b ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ P) b
    have hm : AEMeasurable ξ (Q.map (Function.eval b)) := by
      rw [hmp.map_eq]; exact hξ.aestronglyMeasurable.aemeasurable
    refine (hident b).trans ⟨hξ.aestronglyMeasurable.aemeasurable,
      hξ.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving,
      ?_⟩
    rw [show v₀ b = ξ ∘ Function.eval b from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hm hmp.measurable.aemeasurable, hmp.map_eq]
  have hid_pi : IdentDistrib (fun ω' b ↦ v b ω') (fun ω b ↦ v₀ b ω) P' Q :=
    IdentDistrib.pi hv₀_ident hindep hv₀_indep
  let G : (Fin n → ℂ) → ℝ := fun w ↦ (∑ b : Fin n, ‖w b‖ ^ 2) ^ d
  have hG_cont : Continuous G := Continuous.pow
    (continuous_finsetSum _ fun b _ ↦ (continuous_norm.comp (continuous_apply b)).pow 2) d
  have heq := (hid_pi.comp hG_cont.measurable).integral_eq
  dsimp only [Function.comp_def, G, v₀] at heq
  rw [heq, ← normMomentSum_eq_integral_sum_norm_sq_pow hξ n d]

private lemma monic_prod_range_X_sub_C (r : ℕ) :
    (∏ j ∈ Finset.range r, (Polynomial.X - Polynomial.C (j : ℝ))).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (j : ℝ)

private lemma degree_prod_range_X_sub_C :
    ∀ r : ℕ, (∏ j ∈ Finset.range r, (Polynomial.X - Polynomial.C (j : ℝ))).degree =
      (r : WithBot ℕ)
  | 0 => by simp
  | r + 1 => by
      rw [Finset.prod_range_succ, Polynomial.degree_mul, degree_prod_range_X_sub_C r,
        Polynomial.degree_X_sub_C]
      exact_mod_cast rfl

private lemma card_parts_lt_of_ne_bot {d : ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin d))} (hπ : π ≠ ⊥) :
    #π.parts < d := by
  have hle : #π.parts ≤ d := by
    simpa only [Finset.card_univ, Fintype.card_fin] using π.card_parts_le_card
  refine lt_of_le_of_ne hle fun heq ↦ hπ ?_
  have hsum : ∑ B ∈ π.parts, #B = ∑ _B ∈ π.parts, 1 := by
    rw [π.sum_card_parts, Finset.card_univ, Fintype.card_fin, Finset.sum_const, smul_eq_mul,
      mul_one, heq]
  have hone : ∀ B ∈ π.parts, #B = 1 := fun B hB ↦
    ((Finset.sum_eq_sum_iff_of_le fun C hC ↦
      Finset.one_le_card.mpr (π.nonempty_of_mem_parts hC)).mp hsum.symm B hB).symm
  refine le_bot_iff.mp fun B hB ↦ ?_
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (hone B hB)
  exact ⟨{a}, Finpartition.mem_bot_iff.mpr ⟨a, Finset.mem_univ a, rfl⟩, le_rfl⟩

private lemma normMomentPoly_eq_bot_add_erase (mSeq : ℕ → ℝ) (d : ℕ) :
    normMomentPoly mSeq d =
      Polynomial.C (∏ B ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin d))).parts,
          mSeq (2 * #B)) *
        (∏ j ∈ Finset.range d, (Polynomial.X - Polynomial.C (j : ℝ))) +
      ∑ π ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin d)))).erase ⊥,
        Polynomial.C (∏ B ∈ π.parts, mSeq (2 * #B)) *
          ∏ j ∈ Finset.range #π.parts, (Polynomial.X - Polynomial.C (j : ℝ)) := by
  rw [normMomentPoly_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⊥)]
  congr 3
  rw [Finpartition.card_bot, Finset.card_univ, Fintype.card_fin]

private lemma degree_normMomentPoly_erase_lt (mSeq : ℕ → ℝ) (d : ℕ) :
    (∑ π ∈ (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin d)))).erase ⊥,
      Polynomial.C (∏ B ∈ π.parts, mSeq (2 * #B)) *
        ∏ j ∈ Finset.range #π.parts, (Polynomial.X - Polynomial.C (j : ℝ))).degree <
      (d : WithBot ℕ) := by
  refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr
    fun π hπ ↦ ?_)
  have hlt : (#π.parts : WithBot ℕ) < (d : WithBot ℕ) :=
    WithBot.coe_lt_coe.mpr (card_parts_lt_of_ne_bot (Finset.mem_erase.mp hπ).1)
  refine (Polynomial.degree_mul_le _ _).trans_lt ?_
  rw [degree_prod_range_X_sub_C]
  exact (add_le_add Polynomial.degree_C_le le_rfl).trans_lt (by rwa [zero_add])

/-- When `mSeq 2 = 1`, the norm-moment polynomial `normMomentPoly mSeq d` is monic for every
$d \in \mathbb{N}$. -/
theorem monic_normMomentPoly {mSeq : ℕ → ℝ} (hm2 : mSeq 2 = 1) (d : ℕ) :
    (normMomentPoly mSeq d).Monic := by
  rw [normMomentPoly_eq_bot_add_erase]
  have hbot_prod : (∏ B ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin d))).parts,
      mSeq (2 * #B)) = 1 := Finset.prod_eq_one fun B hB ↦ by
    obtain ⟨a, -, rfl⟩ := Finpartition.mem_bot_iff.mp hB; simpa using hm2
  rw [hbot_prod, map_one, one_mul]
  exact (monic_prod_range_X_sub_C d).add_of_left
    ((degree_prod_range_X_sub_C d).symm ▸ degree_normMomentPoly_erase_lt mSeq d)

/-- When `mSeq 2 = 1`, `normMomentPoly mSeq d` has exact degree $d$. -/
theorem degree_normMomentPoly {mSeq : ℕ → ℝ} (hm2 : mSeq 2 = 1) (d : ℕ) :
    (normMomentPoly mSeq d).degree = (d : WithBot ℕ) := by
  rw [normMomentPoly_eq_bot_add_erase]
  have hbot_prod : (∏ B ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin d))).parts,
      mSeq (2 * #B)) = 1 := Finset.prod_eq_one fun B hB ↦ by
    obtain ⟨a, -, rfl⟩ := Finpartition.mem_bot_iff.mp hB; simpa using hm2
  rw [hbot_prod, map_one, one_mul]
  have hlt : _ < (∏ j ∈ Finset.range d, (Polynomial.X - Polynomial.C (j : ℝ))).degree :=
    (degree_prod_range_X_sub_C d).symm ▸ degree_normMomentPoly_erase_lt mSeq d
  rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, degree_prod_range_X_sub_C]

end IntegralAndPolynomial

section DegreeRecurrence

private noncomputable def momentEGF (mSeq : ℕ → ℝ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun ℓ ↦ mSeq (2 * ℓ) / (ℓ.factorial : ℝ)

private lemma coeff_pow_momentEGF {mSeq : ℕ → ℝ} (hm0 : mSeq 0 = 1) (n d : ℕ) :
    PowerSeries.coeff d (momentEGF mSeq ^ n) = normMomentSum mSeq n d / (d.factorial : ℝ) := by
  have hpow : momentEGF mSeq ^ n = ∏ _b ∈ (Finset.univ : Finset (Fin n)), momentEGF mSeq := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow, PowerSeries.coeff_prod, normMomentSum_eq_sum_piAntidiag hm0 n d, Finset.sum_div]
  let e : (Fin n →₀ ℕ) ≃ (Fin n → ℕ) := Finsupp.equivFunOnFinite
  have hsub : Finset.image e
      (Finset.finsuppAntidiag (Finset.univ : Finset (Fin n)) d) =
      Finset.piAntidiag (Finset.univ : Finset (Fin n)) d := by
    ext ℓ
    simp only [Finset.mem_image, Finset.mem_finsuppAntidiag, Finset.mem_piAntidiag,
      Finset.mem_univ, imp_true_iff, and_true]
    exact ⟨fun ⟨l, ⟨hl_sum, _⟩, hle⟩ ↦ hle ▸ by simpa [e, Finsupp.sum_fintype] using hl_sum,
      fun hsum ↦ ⟨e.symm ℓ, ⟨by simpa [e, Finsupp.sum_fintype] using hsum,
        fun _ _ ↦ Finset.mem_univ _⟩, e.apply_symm_apply ℓ⟩⟩
  rw [← hsub, Finset.sum_image fun l₁ _ l₂ _ h ↦ e.injective h]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hl_sum : ∑ b : Fin n, e l b = d :=
    (Finset.mem_piAntidiag.mp (hsub ▸ Finset.mem_image_of_mem e hl)).1
  simp only [momentEGF, PowerSeries.coeff_mk, Finset.prod_div_distrib]
  have hspec : (∏ b : Fin n, ((e l b).factorial : ℝ)) *
      (Nat.multinomial (Finset.univ : Finset (Fin n)) (e l) : ℝ) = (d.factorial : ℝ) := by
    have hnat := Nat.multinomial_spec (Finset.univ : Finset (Fin n)) (e l)
    rw [hl_sum] at hnat; exact_mod_cast hnat
  have hprod_ne : (∏ b : Fin n, ((e l b).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd_ne : (d.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  have he_apply : ∀ b : Fin n, e l b = l b := fun _ ↦ rfl
  simp_rw [he_apply] at hspec hprod_ne ⊢
  rw [div_eq_div_iff hprod_ne hd_ne]
  calc
    (∏ b : Fin n, mSeq (2 * l b)) * (d.factorial : ℝ)
      = (∏ b : Fin n, mSeq (2 * l b)) *
          ((∏ b : Fin n, ((l b).factorial : ℝ)) *
            (Nat.multinomial (Finset.univ : Finset (Fin n)) (e l) : ℝ)) := by rw [hspec]
    _ = ((Nat.multinomial (Finset.univ : Finset (Fin n)) (e l) : ℝ) *
          ∏ b : Fin n, mSeq (2 * l b)) * ∏ b : Fin n, ((l b).factorial : ℝ) := by ring

private lemma normMomentSum_rec_of_zero_eq_one {mSeq : ℕ → ℝ} (hm0 : mSeq 0 = 1) (n : ℕ)
    {d : ℕ} (hd : 1 ≤ d) :
    normMomentSum mSeq n d = ∑ ℓ ∈ Finset.Icc 1 d,
      ((n : ℝ) * ((d - 1).choose (ℓ - 1) : ℝ) - ((d - 1).choose ℓ : ℝ)) *
        mSeq (2 * ℓ) * normMomentSum mSeq n (d - ℓ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hd
  let A := momentEGF mSeq
  have hderiv : A * PowerSeries.derivative (A ^ n) =
      (n : ℝ⟦X⟧) * (PowerSeries.derivative A * A ^ n) := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr (Nat.one_le_iff_ne_zero.mpr hn0)
      rw [PowerSeries.derivative_pow]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [pow_succ' A m]; ring
  have hcoeff := congrArg (fun S : ℝ⟦X⟧ ↦ (k.factorial : ℝ) * PowerSeries.coeff k S) hderiv
  have hlhs : (k.factorial : ℝ) * PowerSeries.coeff k (A * PowerSeries.derivative (A ^ n)) =
      normMomentSum mSeq n (k + 1) + ∑ ℓ ∈ Finset.Icc 1 (k + 1),
        (k.choose ℓ : ℝ) * mSeq (2 * ℓ) * normMomentSum mSeq n (k + 1 - ℓ) := by
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i A * PowerSeries.coeff j (PowerSeries.derivative (A ^ n))) k,
      Finset.mul_sum]
    have hterms : ∀ ℓ ∈ Finset.range (k + 1),
        (k.factorial : ℝ) * (PowerSeries.coeff ℓ A *
          PowerSeries.coeff (k - ℓ) (PowerSeries.derivative (A ^ n))) =
        (k.choose ℓ : ℝ) * mSeq (2 * ℓ) * normMomentSum mSeq n (k + 1 - ℓ) := by
      intro ℓ hℓ_mem
      have hℓ : ℓ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ_mem)
      have hsub_succ : k - ℓ + 1 = k + 1 - ℓ := (Nat.succ_sub hℓ).symm
      rw [PowerSeries.coeff_derivative, hsub_succ, coeff_pow_momentEGF hm0 n (k + 1 - ℓ)]
      simp only [A, momentEGF, PowerSeries.coeff_mk]
      have hfac : ((k + 1 - ℓ).factorial : ℝ) =
          ((k + 1 - ℓ : ℕ) : ℝ) * ((k - ℓ).factorial : ℝ) := by
        rw [← hsub_succ, Nat.factorial_succ, Nat.cast_mul]
      have hchoose : (k.factorial : ℝ) =
          (k.choose ℓ : ℝ) * (ℓ.factorial : ℝ) * ((k - ℓ).factorial : ℝ) := by
        exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hℓ).symm
      have h1 : (ℓ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
      have h2 : ((k - ℓ).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h3 : ((k + 1 - ℓ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : k + 1 - ℓ ≠ 0)
      rw [hfac, hchoose]; field_simp [h1, h2, h3]; rw [← hsub_succ]; push_cast; ring
    rw [Finset.sum_congr rfl hterms]
    have hsplit : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
      ext ℓ; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, mul_zero, hm0, Nat.sub_zero]
    congr 1
    have hextra : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hextra, Finset.sum_insert (by simp)]
    have hzero : (k.choose (k + 1) : ℝ) = 0 := by
      exact_mod_cast Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)
    rw [hzero, zero_mul, zero_mul, zero_add]
  have hrhs : (k.factorial : ℝ) *
      PowerSeries.coeff k ((n : ℝ⟦X⟧) * (PowerSeries.derivative A * A ^ n)) =
      ∑ ℓ ∈ Finset.Icc 1 (k + 1),
        (n : ℝ) * (k.choose (ℓ - 1) : ℝ) * mSeq (2 * ℓ) * normMomentSum mSeq n (k + 1 - ℓ) := by
    rw [PowerSeries.coeff_natCast_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i (PowerSeries.derivative A) *
          PowerSeries.coeff j (A ^ n)) k,
      ← mul_assoc, mul_comm (k.factorial : ℝ) (n : ℝ), mul_assoc, Finset.mul_sum, Finset.mul_sum]
    have hbij : Finset.Icc 1 (k + 1) = (Finset.range (k + 1)).map (addLeftEmbedding 1) := by
      ext ℓ; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
      exact ⟨fun h ↦ ⟨ℓ - 1, by omega, by omega⟩, fun ⟨j, hj, hjℓ⟩ ↦ by omega⟩
    rw [hbij, Finset.sum_map]
    refine Finset.sum_congr rfl fun j hj_mem ↦ ?_
    have hj : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
    simp only [addLeftEmbedding_apply, Nat.add_sub_cancel_left]
    rw [show k + 1 - (1 + j) = k - j by omega, PowerSeries.coeff_derivative,
      coeff_pow_momentEGF hm0 n (k - j)]
    simp only [A, momentEGF, PowerSeries.coeff_mk, add_comm 1 j]
    have hfac : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hchoose : (k.factorial : ℝ) =
        (k.choose j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hj).symm
    have h1 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have h2 : ((k - j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h3 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hfac, hchoose]; field_simp [h1, h2, h3]; push_cast; ring
  rw [hlhs, hrhs] at hcoeff
  simp only [Nat.add_sub_cancel]
  rw [eq_sub_of_add_eq hcoeff, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by ring

/-- Degree recurrence for $H_n(d)$: for every $d \ge 1$,
$H_n(d) = \sum_{\ell = 1}^d [n \binom{d-1}{\ell-1} - \binom{d-1}{\ell}] m_{2\ell} H_n(d - \ell)$. -/
theorem normMomentSum_rec (mSeq : ℕ → ℝ) (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    normMomentSum mSeq n d = ∑ ℓ ∈ Finset.Icc 1 d,
      ((n : ℝ) * ((d - 1).choose (ℓ - 1) : ℝ) - ((d - 1).choose ℓ : ℝ)) *
        mSeq (2 * ℓ) * normMomentSum mSeq n (d - ℓ) := by
  let mSeq₀ : ℕ → ℝ := fun k ↦ if k = 0 then 1 else mSeq k
  have heq : ∀ j : ℕ, normMomentSum mSeq₀ n j = normMomentSum mSeq n j := fun j ↦ by
    rw [normMomentSum_def, normMomentSum_def]
    refine Finset.sum_congr rfl fun π _ ↦ congrArg _ (Finset.prod_congr rfl fun B hB ↦ ?_)
    have hne : 2 * #B ≠ 0 :=
      mul_ne_zero two_ne_zero (Finset.card_ne_zero.mpr (π.nonempty_of_mem_parts hB))
    simp [mSeq₀, hne]
  have hrec := normMomentSum_rec_of_zero_eq_one (mSeq := mSeq₀) (by simp [mSeq₀]) n hd
  rw [heq d] at hrec
  refine hrec.trans (Finset.sum_congr rfl fun ℓ hℓ ↦ ?_)
  have hne : 2 * ℓ ≠ 0 := by have := (Finset.mem_Icc.mp hℓ).1; omega
  simp only [mSeq₀, hne, ↓reduceIte, heq (d - ℓ)]

/-- Evaluation of $H_n(1) = n$ when `mSeq 2 = 1`. -/
theorem normMomentSum_one {mSeq : ℕ → ℝ} (hm2 : mSeq 2 = 1) (n : ℕ) :
    normMomentSum mSeq n 1 = (n : ℝ) := by
  rw [normMomentSum_rec mSeq n le_rfl, show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton]
  simp [hm2]

/-- Evaluation of $H_n(2) = n^2 + (m_4 - 1) n$ when `mSeq 2 = 1`. -/
theorem normMomentSum_two {mSeq : ℕ → ℝ} (hm2 : mSeq 2 = 1) (n : ℕ) :
    normMomentSum mSeq n 2 = (n : ℝ) ^ 2 + (mSeq 4 - 1) * (n : ℝ) := by
  rw [normMomentSum_rec mSeq n (by omega : 1 ≤ 2), show Finset.Icc 1 2 = {1, 2} from rfl,
    Finset.sum_pair (by decide), normMomentSum_one hm2 n, normMomentSum_zero]
  norm_num [hm2]; ring

end DegreeRecurrence

section InequalitiesAndUnitModulus

variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Jensen lower bound $n^d \le H_n(d)$ for an admissible base entry $\xi$. -/
theorem pow_le_normMomentSum (hξ : IsAdmissibleBaseEntry ξ P) (n d : ℕ) :
    (n : ℝ) ^ d ≤ normMomentSum (absMoment ξ P) n d := by
  let μ := Measure.pi fun _ : Fin n ↦ P
  let Z : (Fin n → Ω) → ℝ := fun ω ↦ ∑ b : Fin n, ‖ξ (ω b)‖ ^ 2
  have hZ_int : Integrable Z μ := by simpa only [pow_one] using integrable_sum_norm_sq_pow_pi hξ n 1
  have hZ_exp : ∫ ω, Z ω ∂μ = (n : ℝ) := by
    have h1 := normMomentSum_eq_integral_sum_norm_sq_pow hξ n 1
    simp only [pow_one] at h1
    exact h1.symm.trans (normMomentSum_one hξ.second_moment_eq_one n)
  have hjensen := (convexOn_pow d).map_integral_le (continuous_pow d).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun ω ↦ Set.mem_Ici.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    hZ_int (integrable_sum_norm_sq_pow_pi hξ n d)
  rwa [hZ_exp, ← normMomentSum_eq_integral_sum_norm_sq_pow hξ n d] at hjensen

/-- Nonnegativity $0 \le H_n(d)$ for an admissible base entry $\xi$. -/
theorem normMomentSum_nonneg (hξ : IsAdmissibleBaseEntry ξ P) (n d : ℕ) :
    0 ≤ normMomentSum (absMoment ξ P) n d :=
  (pow_nonneg (Nat.cast_nonneg n) d).trans (pow_le_normMomentSum hξ n d)

/-- Strict positivity $0 < H_n(d)$ for $n \ge 1$ and an admissible base entry $\xi$. -/
theorem normMomentSum_pos (hξ : IsAdmissibleBaseEntry ξ P) {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    0 < normMomentSum (absMoment ξ P) n d :=
  (pow_pos (by exact_mod_cast hn : (0 : ℝ) < n) d).trans_le (pow_le_normMomentSum hξ n d)

/-- Normalized lower bound $1 \le H_n(d) / n^d$ for $n \ge 1$ and an admissible base entry $\xi$. -/
theorem one_le_normMomentSum_div_pow (hξ : IsAdmissibleBaseEntry ξ P) {n : ℕ} (hn : 1 ≤ n)
    (d : ℕ) : 1 ≤ normMomentSum (absMoment ξ P) n d / (n : ℝ) ^ d :=
  (one_le_div (pow_pos (by exact_mod_cast hn : (0 : ℝ) < n) d)).mpr (pow_le_normMomentSum hξ n d)

/-- Lower bound $1 \le m_4$ on the fourth absolute moment of an admissible base entry $\xi$. -/
theorem one_le_absMoment_four (hξ : IsAdmissibleBaseEntry ξ P) : 1 ≤ absMoment ξ P 4 := by
  have h := pow_le_normMomentSum hξ 1 2
  rw [normMomentSum_two hξ.second_moment_eq_one 1] at h
  norm_num at h; linarith

private lemma normMomentSum_pow_le_pow (hξ : IsAdmissibleBaseEntry ξ P) (n : ℕ) {d p : ℕ}
    (hdp : d ≤ p) :
    normMomentSum (absMoment ξ P) n d ^ p ≤ normMomentSum (absMoment ξ P) n p ^ d := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · have hd_pos : (0 : ℝ) < d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd0
    let q : ℝ := (p : ℝ) / (d : ℝ)
    have hq1 : 1 ≤ q := (one_le_div hd_pos).mpr (by exact_mod_cast hdp)
    let μ := Measure.pi fun _ : Fin n ↦ P
    let Z : (Fin n → Ω) → ℝ := fun ω ↦ ∑ b : Fin n, ‖ξ (ω b)‖ ^ 2
    have hZ_nn : ∀ ω, 0 ≤ Z ω := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hcomp_eq : ((fun x : ℝ ↦ x ^ q) ∘ fun ω ↦ Z ω ^ d) = fun ω ↦ Z ω ^ p := by
      ext ω; dsimp only [Function.comp_def, q]
      rw [← Real.rpow_natCast (Z ω) d, ← Real.rpow_mul (hZ_nn ω),
        mul_div_cancel₀ _ hd_pos.ne', Real.rpow_natCast]
    have hjensen := (convexOn_rpow hq1).map_integral_le
      (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr (zero_le_one.trans hq1))
      isClosed_Ici (Filter.Eventually.of_forall fun ω ↦ Set.mem_Ici.mpr (pow_nonneg (hZ_nn ω) d))
      (integrable_sum_norm_sq_pow_pi hξ n d) (hcomp_eq ▸ integrable_sum_norm_sq_pow_pi hξ n p)
    have hint_eq : (∫ x, (Z x ^ d) ^ q ∂μ) = ∫ x, Z x ^ p ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall (congr_fun hcomp_eq))
    rw [hint_eq, ← normMomentSum_eq_integral_sum_norm_sq_pow hξ n d,
      ← normMomentSum_eq_integral_sum_norm_sq_pow hξ n p] at hjensen
    have hpow := pow_le_pow_left₀
      (Real.rpow_nonneg (normMomentSum_nonneg hξ n d) q) hjensen d
    rwa [← Real.rpow_natCast (_ ^ q) d, ← Real.rpow_mul (normMomentSum_nonneg hξ n d),
      div_mul_cancel₀ _ hd_pos.ne', Real.rpow_natCast] at hpow

/-- Product bound $\prod_a H_n(\mathrm{deg}_a) \le H_n(p)$ whenever $\sum_a \mathrm{deg}_a = p$ and
$p \ge 1$. -/
theorem prod_normMomentSum_le_of_sum_eq {ι : Type*} [Fintype ι] (hξ : IsAdmissibleBaseEntry ξ P)
    {p : ℕ} (hp : 1 ≤ p) (deg : ι → ℕ) (hsum : ∑ a : ι, deg a = p) (n : ℕ) :
    ∏ a : ι, normMomentSum (absMoment ξ P) n (deg a) ≤ normMomentSum (absMoment ξ P) n p := by
  rw [← pow_le_pow_iff_left₀
    (Finset.prod_nonneg fun a _ ↦ normMomentSum_nonneg hξ n (deg a))
    (normMomentSum_nonneg hξ n p) (by omega : p ≠ 0), ← Finset.prod_pow]
  calc
    ∏ a : ι, normMomentSum (absMoment ξ P) n (deg a) ^ p
      ≤ ∏ a : ι, normMomentSum (absMoment ξ P) n p ^ deg a :=
        Finset.prod_le_prod₀ (fun a _ ↦ pow_nonneg (normMomentSum_nonneg hξ n (deg a)) p)
          fun a _ ↦ normMomentSum_pow_le_pow hξ n
            (hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a))
    _ = normMomentSum (absMoment ξ P) n p ^ ∑ a : ι, deg a := Finset.prod_pow_eq_pow_sum _ _ _
    _ = normMomentSum (absMoment ξ P) n p ^ p := by rw [hsum]

/-- For an admissible base entry $\xi$, the fourth absolute moment equals $1$ if and only if
$\|\xi\| = 1$ almost everywhere. -/
theorem absMoment_four_eq_one_iff_ae_norm_eq_one (hξ : IsAdmissibleBaseEntry ξ P) :
    absMoment ξ P 4 = 1 ↔ ∀ᵐ ω ∂P, ‖ξ ω‖ = 1 := by
  let g : Ω → ℝ := fun ω ↦ (‖ξ ω‖ ^ 2 - 1) ^ 2
  let f₁ : Ω → ℝ := fun ω ↦ ‖ξ ω‖ ^ 4 - 2 * ‖ξ ω‖ ^ 2
  have hf₁_int : Integrable f₁ P :=
    (hξ.integrable_norm_pow 4).sub ((hξ.integrable_norm_pow 2).const_mul 2)
  have hg_eq : g = fun ω ↦ f₁ ω + (1 : ℝ) := by ext ω; dsimp only [g, f₁]; ring
  have hg_int : Integrable g P := hg_eq ▸ hf₁_int.add (integrable_const (1 : ℝ))
  have hint : ∫ ω, g ω ∂P = absMoment ξ P 4 - 1 := by
    rw [hg_eq, integral_add hf₁_int (integrable_const (1 : ℝ))]
    dsimp only [f₁]
    rw [integral_sub (hξ.integrable_norm_pow 4) ((hξ.integrable_norm_pow 2).const_mul 2),
      integral_const_mul, integral_const, probReal_univ, one_smul,
      ← absMoment_def ξ P 4, ← absMoment_def ξ P 2, hξ.second_moment_eq_one]
    ring
  have hzero_iff : ∫ ω, g ω ∂P = 0 ↔ g =ᵐ[P] 0 :=
    integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hg_int
  have hpt : ∀ ω : Ω, g ω = 0 ↔ ‖ξ ω‖ = 1 := fun ω ↦ by
    dsimp only [g]; rw [sq_eq_zero_iff, sub_eq_zero, sq_eq_one_iff]
    exact ⟨fun h ↦ h.resolve_right (by linarith [norm_nonneg (ξ ω)]), fun h ↦ Or.inl h⟩
  calc
    absMoment ξ P 4 = 1 ↔ absMoment ξ P 4 - 1 = 0 := sub_eq_zero.symm
    _ ↔ ∫ ω, g ω ∂P = 0 := by rw [hint]
    _ ↔ g =ᵐ[P] 0 := hzero_iff
    _ ↔ ∀ᵐ ω ∂P, ‖ξ ω‖ = 1 := eventually_congr (Filter.Eventually.of_forall hpt)

/-- When $\|\xi\| = 1$ almost everywhere under a probability measure $P$,
`normMomentSum (absMoment ξ P) n d = n ^ d` for all $n, d \in \mathbb{N}$. -/
theorem normMomentSum_eq_pow_of_ae_norm_eq_one (hae : ∀ᵐ ω ∂P, ‖ξ ω‖ = 1) (n d : ℕ) :
    normMomentSum (absMoment ξ P) n d = (n : ℝ) ^ d := by
  have hm : ∀ k : ℕ, absMoment ξ P k = 1 := fun k ↦ by
    rw [absMoment_def]
    calc
      (∫ ω, ‖ξ ω‖ ^ k ∂P) = ∫ _ω, (1 : ℝ) ∂P :=
        integral_congr_ae (hae.mono fun ω hω ↦ by dsimp only; rw [hω, one_pow])
      _ = 1 := by rw [integral_const, probReal_univ, one_smul]
  rw [normMomentSum_eq_sum_fun (hm 0) n d]; simp [hm]

end InequalitiesAndUnitModulus

section PolynomialTailBounds

private lemma exists_abs_normMomentSum_le_pow (mSeq : ℕ → ℝ) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 1 ≤ n → |normMomentSum mSeq n k| ≤ B * (n : ℝ) ^ k := by
  refine ⟨∑ π : Finpartition (Finset.univ : Finset (Fin k)), ∏ B ∈ π.parts, |mSeq (2 * #B)|,
    Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ abs_nonneg _, fun n hn ↦ ?_⟩
  rw [normMomentSum_def, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), Finset.abs_prod, mul_comm _ ((n : ℝ) ^ k)]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
  calc
    (Nat.descFactorial n #π.parts : ℝ) ≤ ((n ^ #π.parts : ℕ) : ℝ) := by
      exact_mod_cast Nat.descFactorial_le_pow n #π.parts
    _ = (n : ℝ) ^ #π.parts := Nat.cast_pow n #π.parts
    _ ≤ (n : ℝ) ^ k := pow_le_pow_right₀ (by exact_mod_cast hn)
      (by simpa only [Finset.card_univ, Fintype.card_fin] using π.card_parts_le_card)

private lemma exists_abs_eval_le_pow_of_degree_lt {P : Polynomial ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hdeg : P.degree < (k : WithBot ℕ)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → |P.eval (n : ℝ)| ≤ K * (n : ℝ) ^ (k - 1) := by
  refine ⟨∑ i ∈ Finset.range k, |P.coeff i|,
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun n hn ↦ ?_⟩
  have heval : P.eval (n : ℝ) = ∑ i ∈ Finset.range k, P.coeff i * (n : ℝ) ^ i := by
    refine P.eval_eq_sum_range' ?_ (n : ℝ)
    rcases eq_or_ne P 0 with rfl | hP0
    · simp [Nat.pos_of_ne_zero (by omega : k ≠ 0)]
    · have hdeg' : (P.natDegree : WithBot ℕ) < (k : WithBot ℕ) := by
        rwa [Polynomial.degree_eq_natDegree hP0] at hdeg
      exact WithBot.coe_lt_coe.mp hdeg'
  rw [heval, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hpow_abs : |(n : ℝ) ^ i| = (n : ℝ) ^ i := abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n) i)
  rw [abs_mul, hpow_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hn)
    (by have := Finset.mem_range.mp hi; omega)) (abs_nonneg _)

private lemma exists_abs_normMomentSum_sub_pow_le {mSeq : ℕ → ℝ} (hm2 : mSeq 2 = 1)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 1 ≤ n →
      |normMomentSum mSeq n k - (n : ℝ) ^ k| ≤ K * (n : ℝ) ^ (k - 1) := by
  let P := normMomentPoly mSeq k - Polynomial.X ^ k
  have hdeg : P.degree < (k : WithBot ℕ) := by
    have hmP := monic_normMomentPoly hm2 k
    have hdP := degree_normMomentPoly hm2 k
    have hmX : (Polynomial.X ^ k : Polynomial ℝ).Monic := Polynomial.monic_X_pow k
    have hlt := Polynomial.degree_sub_lt_left (hdP.trans (Polynomial.degree_X_pow k).symm)
      hmP.ne_zero (by rw [hmP.leadingCoeff, hmX.leadingCoeff])
    rwa [hdP] at hlt
  obtain ⟨K, hK0, hK⟩ := exists_abs_eval_le_pow_of_degree_lt hk hdeg
  refine ⟨K, hK0, fun n hn ↦ ?_⟩
  have hev : P.eval (n : ℝ) = normMomentSum mSeq n k - (n : ℝ) ^ k := by
    simp [P, eval_normMomentPoly]
  rw [← hev]; exact hK n hn

private lemma exists_abs_normMomentSum_sub_quad_le {mSeq : ℕ → ℝ} (hm2 : mSeq 2 = 1) :
    ∀ {d : ℕ}, 2 ≤ d → ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |normMomentSum mSeq n d - ((n : ℝ) ^ d + (d.choose 2 : ℝ) * (mSeq 4 - 1) * (n : ℝ) ^ (d - 1))|
        ≤ C * (n : ℝ) ^ (d - 2) := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base =>
    refine ⟨0, le_rfl, fun n _ ↦ ?_⟩
    rw [normMomentSum_two hm2 n]; norm_num
  | succ d hd ih =>
    obtain ⟨C₁, hC₁0, hC₁⟩ := ih
    obtain ⟨K, hK0, hK⟩ := exists_abs_normMomentSum_sub_pow_le hm2 (k := d - 1) (by omega)
    let tailBound : ℕ → ℝ := fun ℓ ↦
      ((d.choose (ℓ - 1) : ℝ) + (d.choose ℓ : ℝ)) * |mSeq (2 * ℓ)| *
        (exists_abs_normMomentSum_le_pow mSeq (d + 1 - ℓ)).choose
    let C : ℝ :=
      (1 + (d : ℝ)) * C₁ + ((d : ℝ) + (d.choose 2 : ℝ)) * |mSeq 4| * K +
      ((d : ℝ) * (d.choose 2 : ℝ) * |mSeq 4 - 1| + (d.choose 2 : ℝ) * |mSeq 4|) +
      ∑ ℓ ∈ Finset.Icc 3 (d + 1), tailBound ℓ
    refine ⟨C, by
      dsimp only [C, tailBound]
      refine add_nonneg (add_nonneg (add_nonneg (by positivity) (by positivity))
        (by positivity)) (Finset.sum_nonneg fun ℓ _ ↦ ?_)
      exact mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _))
        (exists_abs_normMomentSum_le_pow mSeq (d + 1 - ℓ)).choose_spec.1, fun n hn ↦ ?_⟩
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hrec := normMomentSum_rec mSeq n (d := d + 1) (by omega)
    have hsplit1 : Finset.Icc 1 (d + 1) = insert 1 (insert 2 (Finset.Icc 3 (d + 1))) := by
      ext ℓ; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit1, Finset.sum_insert (by simp), Finset.sum_insert (by simp)] at hrec
    simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.cast_one, mul_one, hm2] at hrec
    rw [show d + 1 - 2 = d - 1 by omega, show (2 - 1 : ℕ) = 1 from rfl,
      Nat.choose_one_right] at hrec
    let E₁ : ℝ := normMomentSum mSeq n d -
      ((n : ℝ) ^ d + (d.choose 2 : ℝ) * (mSeq 4 - 1) * (n : ℝ) ^ (d - 1))
    let E₂ : ℝ := normMomentSum mSeq n (d - 1) - (n : ℝ) ^ (d - 1)
    let R₃ : ℝ := ∑ ℓ ∈ Finset.Icc 3 (d + 1),
      ((n : ℝ) * (d.choose (ℓ - 1) : ℝ) - (d.choose ℓ : ℝ)) *
        mSeq (2 * ℓ) * normMomentSum mSeq n (d + 1 - ℓ)
    have hchoose_succ : ((d + 1).choose 2 : ℝ) = (d : ℝ) + (d.choose 2 : ℝ) := by
      have hc := Nat.choose_succ_succ d 1; rw [Nat.choose_one_right] at hc; exact_mod_cast hc
    have hpow_d : (n : ℝ) ^ d = (n : ℝ) * (n : ℝ) ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    have halg : normMomentSum mSeq n (d + 1) -
        ((n : ℝ) ^ (d + 1) + ((d + 1).choose 2 : ℝ) * (mSeq 4 - 1) * (n : ℝ) ^ d) =
        ((n : ℝ) - (d : ℝ)) * E₁ +
        ((n : ℝ) * (d : ℝ) - (d.choose 2 : ℝ)) * mSeq 4 * E₂ -
        ((d : ℝ) * (d.choose 2 : ℝ) * (mSeq 4 - 1) + (d.choose 2 : ℝ) * mSeq 4) *
          (n : ℝ) ^ (d - 1) + R₃ := by
      rw [hrec, hchoose_succ]; dsimp only [E₁, E₂, R₃]; rw [pow_succ' (n : ℝ) d, hpow_d]; ring
    have hpow_d2 : (n : ℝ) * (n : ℝ) ^ (d - 2) = (n : ℝ) ^ (d - 1) := by
      rw [← pow_succ', show d - 2 + 1 = d - 1 by omega]
    have hb1 : |((n : ℝ) - (d : ℝ)) * E₁| ≤ (1 + (d : ℝ)) * C₁ * (n : ℝ) ^ (d - 1) := by
      have hnd : |(n : ℝ) - (d : ℝ)| ≤ (1 + (d : ℝ)) * (n : ℝ) :=
        (abs_sub _ _).trans (by
          rw [abs_of_nonneg (Nat.cast_nonneg n), abs_of_nonneg (Nat.cast_nonneg d)]; nlinarith)
      rw [abs_mul, ← hpow_d2, ← mul_assoc]
      exact (mul_le_mul hnd (hC₁ n hn) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hb2 : |((n : ℝ) * (d : ℝ) - (d.choose 2 : ℝ)) * mSeq 4 * E₂| ≤
        ((d : ℝ) + (d.choose 2 : ℝ)) * |mSeq 4| * K * (n : ℝ) ^ (d - 1) := by
      have hnd2 : |(n : ℝ) * (d : ℝ) - (d.choose 2 : ℝ)| ≤
          ((d : ℝ) + (d.choose 2 : ℝ)) * (n : ℝ) := (abs_sub _ _).trans (by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (Nat.cast_nonneg _)]
        have : (0 : ℝ) ≤ (d.choose 2 : ℝ) := Nat.cast_nonneg _; nlinarith)
      have hE₂ : |E₂| ≤ K * (n : ℝ) ^ (d - 2) := by
        simpa only [show d - 1 - 1 = d - 2 by omega] using hK n hn
      rw [abs_mul, abs_mul, ← hpow_d2]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hnd2 (abs_nonneg _)) hE₂
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hb3 : |((d : ℝ) * (d.choose 2 : ℝ) * (mSeq 4 - 1) + (d.choose 2 : ℝ) * mSeq 4) *
        (n : ℝ) ^ (d - 1)| ≤
        ((d : ℝ) * (d.choose 2 : ℝ) * |mSeq 4 - 1| + (d.choose 2 : ℝ) * |mSeq 4|) *
          (n : ℝ) ^ (d - 1) := by
      have hpow_abs : |(n : ℝ) ^ (d - 1)| = (n : ℝ) ^ (d - 1) :=
        abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n) _)
      rw [abs_mul, hpow_abs]
      refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (by positivity)
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d),
        abs_of_nonneg (Nat.cast_nonneg (d.choose 2))]
    have hb4 : |R₃| ≤ (∑ ℓ ∈ Finset.Icc 3 (d + 1), tailBound ℓ) * (n : ℝ) ^ (d - 1) := by
      dsimp only [R₃]; rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ hℓ ↦ ?_)
      have hℓ_bds := Finset.mem_Icc.mp hℓ
      have hcoef : |(n : ℝ) * (d.choose (ℓ - 1) : ℝ) - (d.choose ℓ : ℝ)| ≤
          ((d.choose (ℓ - 1) : ℝ) + (d.choose ℓ : ℝ)) * (n : ℝ) := (abs_sub _ _).trans (by
        rw [abs_of_nonneg (by positivity), abs_of_nonneg (Nat.cast_nonneg _)]
        have : (0 : ℝ) ≤ (d.choose ℓ : ℝ) := Nat.cast_nonneg _; nlinarith)
      let hBℓ := (exists_abs_normMomentSum_le_pow mSeq (d + 1 - ℓ)).choose_spec
      have hH := (hBℓ.2 n hn).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hn1 (by omega : d + 1 - ℓ ≤ d - 2)) hBℓ.1)
      rw [abs_mul, abs_mul, ← hpow_d2]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)) hH
        (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [tailBound]; ring)
    simp only [Nat.add_sub_cancel]
    rw [halg, show d + 1 - 2 = d - 1 by omega]
    refine ((abs_add_le _ R₃).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)).trans ?_
    dsimp only [C]; linarith

private lemma isBigO_inv_sq_of_exists_abs_le {f : ℕ → ℝ}
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → |f n| ≤ C / (n : ℝ) ^ 2) :
    f =O[Filter.atTop] fun n : ℕ ↦ 1 / (n : ℝ) ^ 2 := by
  obtain ⟨C, _, hC⟩ := h
  refine Asymptotics.IsBigO.of_bound C ((Filter.eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  simpa [div_eq_mul_inv] using hC n hn

private lemma abs_log_one_add_sub_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.log (1 + x) - x| ≤ x ^ 2 / 2 := by
  have hupper : Real.log (1 + x) ≤ x :=
    (Real.log_le_iff_le_exp (by linarith)).mpr (by linarith [Real.add_one_le_exp x])
  have hlower : x - x ^ 2 / 2 ≤ Real.log (1 + x) :=
    ((le_div_iff₀ (by linarith)).mpr (by nlinarith [pow_nonneg hx 3])).trans
      (Real.le_log_one_add_of_nonneg hx)
  exact abs_le.mpr ⟨by linarith, by nlinarith⟩

end PolynomialTailBounds

section NormMomentAsymptotics

variable {Ω : Type*} [MeasurableSpace Ω] {ξ : Ω → ℂ} {P : Measure Ω}

/-- Quantitative $O(n^{-2})$ expansion of $H_n(d) / n^d$ around $1 + \binom{d}{2} (m_4 - 1) / n$
for $d \ge 1$ and an admissible base entry $\xi$. -/
theorem exists_abs_normMomentSum_div_pow_sub_le (hξ : IsAdmissibleBaseEntry ξ P)
    {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |normMomentSum (absMoment ξ P) n d / (n : ℝ) ^ d -
        (1 + (d.choose 2 : ℝ) * (absMoment ξ P 4 - 1) / (n : ℝ))| ≤ C / (n : ℝ) ^ 2 := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · refine ⟨0, le_rfl, fun n hn ↦ ?_⟩
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [normMomentSum_one hξ.second_moment_eq_one n]; simp [hn0]
  · obtain ⟨C, hC0, hC⟩ := exists_abs_normMomentSum_sub_quad_le hξ.second_moment_eq_one
      (d := d) (by omega)
    refine ⟨C, hC0, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ d := pow_pos hn_pos d
    have hpow1 : (n : ℝ) ^ d = (n : ℝ) * (n : ℝ) ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
    have hpow2 : (n : ℝ) ^ d = (n : ℝ) ^ 2 * (n : ℝ) ^ (d - 2) := by
      rw [← pow_add, show 2 + (d - 2) = d by omega]
    have hrew : normMomentSum (absMoment ξ P) n d / (n : ℝ) ^ d -
        (1 + (d.choose 2 : ℝ) * (absMoment ξ P 4 - 1) / (n : ℝ)) =
        (normMomentSum (absMoment ξ P) n d -
          ((n : ℝ) ^ d + (d.choose 2 : ℝ) * (absMoment ξ P 4 - 1) * (n : ℝ) ^ (d - 1))) /
          (n : ℝ) ^ d := by
      rw [sub_div, add_div, div_self hpow_pos.ne']; congr 2; rw [hpow1]; field_simp [hn0]
    rw [hrew, abs_div, abs_of_pos hpow_pos, div_le_iff₀ hpow_pos]
    calc
      |normMomentSum (absMoment ξ P) n d -
          ((n : ℝ) ^ d + (d.choose 2 : ℝ) * (absMoment ξ P 4 - 1) * (n : ℝ) ^ (d - 1))|
        ≤ C * (n : ℝ) ^ (d - 2) := hC n hn
      _ = C / (n : ℝ) ^ 2 * (n : ℝ) ^ d := by rw [hpow2]; field_simp [hn0]

/-- Big-$O$ expansion $H_n(d) / n^d - (1 + \binom{d}{2} (m_4 - 1) / n) = O(n^{-2})$ as
$n \to \infty$ for $d \ge 1$. -/
theorem isBigO_normMomentSum_div_pow_sub (hξ : IsAdmissibleBaseEntry ξ P) {d : ℕ} (hd : 1 ≤ d) :
    (fun n : ℕ ↦ normMomentSum (absMoment ξ P) n d / (n : ℝ) ^ d -
        (1 + (d.choose 2 : ℝ) * (absMoment ξ P 4 - 1) / (n : ℝ))) =O[Filter.atTop]
      fun n : ℕ ↦ 1 / (n : ℝ) ^ 2 :=
  isBigO_inv_sq_of_exists_abs_le (exists_abs_normMomentSum_div_pow_sub_le hξ hd)

variable [IsProbabilityMeasure P]

/-- Quantitative $O(n^{-2})$ logarithmic expansion
$|\log(H_n(d) / n^d) - \binom{d}{2} (m_4 - 1) / n| \le C / n^2$ for $d \ge 1$ and $n \ge 1$. -/
theorem exists_abs_log_normMomentSum_div_pow_sub_le (hξ : IsAdmissibleBaseEntry ξ P)
    {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |Real.log (normMomentSum (absMoment ξ P) n d / (n : ℝ) ^ d) -
        (d.choose 2 : ℝ) * (absMoment ξ P 4 - 1) / (n : ℝ)| ≤ C / (n : ℝ) ^ 2 := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_abs_normMomentSum_div_pow_sub_le hξ hd
  let a : ℝ := (d.choose 2 : ℝ) * (absMoment ξ P 4 - 1)
  refine ⟨(|a| + C₁) ^ 2 / 2 + C₁, by positivity, fun n hn ↦ ?_⟩
  let x : ℝ := normMomentSum (absMoment ξ P) n d / (n : ℝ) ^ d - 1
  have hx0 : 0 ≤ x := sub_nonneg.mpr (one_le_normMomentSum_div_pow hξ hn d)
  have h1x : 1 + x = normMomentSum (absMoment ξ P) n d / (n : ℝ) ^ d := add_sub_cancel 1 _
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have herr : |x - a / (n : ℝ)| ≤ C₁ / (n : ℝ) ^ 2 := by
    have h := hC₁ n hn
    have heq : normMomentSum (absMoment ξ P) n d / (n : ℝ) ^ d - (1 + a / (n : ℝ)) =
        x - a / (n : ℝ) := by dsimp only [x]; ring
    rwa [heq] at h
  have hx_le : x ≤ (|a| + C₁) / (n : ℝ) := by
    have h1 : x ≤ a / (n : ℝ) + C₁ / (n : ℝ) ^ 2 := by linarith [(le_abs_self _).trans herr]
    have h2 : a / (n : ℝ) ≤ |a| / (n : ℝ) :=
      div_le_div_of_nonneg_right (le_abs_self a) hn_pos.le
    have h3 : C₁ / (n : ℝ) ^ 2 ≤ C₁ / (n : ℝ) :=
      div_le_div_of_nonneg_left hC₁0 hn_pos (by nlinarith)
    linarith [add_div |a| C₁ (n : ℝ)]
  have hx_sq : x ^ 2 / 2 ≤ ((|a| + C₁) ^ 2 / 2) / (n : ℝ) ^ 2 := by
    have hsq : x ^ 2 ≤ ((|a| + C₁) / (n : ℝ)) ^ 2 := pow_le_pow_left₀ hx0 hx_le 2
    rw [div_pow] at hsq
    calc
      x ^ 2 / 2 ≤ ((|a| + C₁) ^ 2 / (n : ℝ) ^ 2) / 2 := by linarith
      _ = ((|a| + C₁) ^ 2 / 2) / (n : ℝ) ^ 2 := by ring
  rw [← h1x]
  calc
    |Real.log (1 + x) - a / (n : ℝ)|
      = |(Real.log (1 + x) - x) + (x - a / (n : ℝ))| := by ring_nf
    _ ≤ |Real.log (1 + x) - x| + |x - a / (n : ℝ)| := abs_add_le _ _
    _ ≤ x ^ 2 / 2 + C₁ / (n : ℝ) ^ 2 := add_le_add (abs_log_one_add_sub_le hx0) herr
    _ ≤ ((|a| + C₁) ^ 2 / 2) / (n : ℝ) ^ 2 + C₁ / (n : ℝ) ^ 2 := add_le_add_left hx_sq _
    _ = ((|a| + C₁) ^ 2 / 2 + C₁) / (n : ℝ) ^ 2 := (add_div _ _ _).symm

/-- Big-$O$ logarithmic expansion $\log(H_n(d) / n^d) - \binom{d}{2} (m_4 - 1) / n = O(n^{-2})$
as $n \to \infty$ for $d \ge 1$. -/
theorem isBigO_log_normMomentSum_div_pow_sub (hξ : IsAdmissibleBaseEntry ξ P) {d : ℕ}
    (hd : 1 ≤ d) :
    (fun n : ℕ ↦ Real.log (normMomentSum (absMoment ξ P) n d / (n : ℝ) ^ d) -
        (d.choose 2 : ℝ) * (absMoment ξ P 4 - 1) / (n : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ 1 / (n : ℝ) ^ 2 :=
  isBigO_inv_sq_of_exists_abs_le (exists_abs_log_normMomentSum_div_pow_sub_le hξ hd)

/-- Quantitative $O(n^{-2})$ logarithmic ratio expansion
$|\log(H_n(p) / (n H_n(p - 1))) - (p - 1)(m_4 - 1) / n| \le C / n^2$ for $p \ge 2$ and $n \ge 1$. -/
theorem exists_abs_log_normMomentSum_ratio_sub_le (hξ : IsAdmissibleBaseEntry ξ P)
    {p : ℕ} (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      |Real.log (normMomentSum (absMoment ξ P) n p /
          ((n : ℝ) * normMomentSum (absMoment ξ P) n (p - 1))) -
        ((p - 1 : ℕ) : ℝ) * (absMoment ξ P 4 - 1) / (n : ℝ)| ≤ C / (n : ℝ) ^ 2 := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_abs_log_normMomentSum_div_pow_sub_le hξ (d := p) (by omega)
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_abs_log_normMomentSum_div_pow_sub_le hξ (d := p - 1) (by omega)
  refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hu_pos : 0 < normMomentSum (absMoment ξ P) n p / (n : ℝ) ^ p :=
    zero_lt_one.trans_le (one_le_normMomentSum_div_pow hξ hn p)
  have hv_pos : 0 < normMomentSum (absMoment ξ P) n (p - 1) / (n : ℝ) ^ (p - 1) :=
    zero_lt_one.trans_le (one_le_normMomentSum_div_pow hξ hn (p - 1))
  have hHp_ne : normMomentSum (absMoment ξ P) n (p - 1) ≠ 0 :=
    (normMomentSum_pos hξ hn (p - 1)).ne'
  have hpow : (n : ℝ) ^ p = (n : ℝ) * (n : ℝ) ^ (p - 1) := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
  have hrat : normMomentSum (absMoment ξ P) n p /
      ((n : ℝ) * normMomentSum (absMoment ξ P) n (p - 1)) =
      (normMomentSum (absMoment ξ P) n p / (n : ℝ) ^ p) /
        (normMomentSum (absMoment ξ P) n (p - 1) / (n : ℝ) ^ (p - 1)) := by
    rw [hpow]; field_simp [hn0, hHp_ne]
  have hchoose_diff : (p.choose 2 : ℝ) - ((p - 1).choose 2 : ℝ) = ((p - 1 : ℕ) : ℝ) := by
    have hc : p.choose 2 = (p - 1) + (p - 1).choose 2 := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega]
      rw [Nat.choose_succ_succ (p - 1) 1, Nat.choose_one_right]
    have hcr : (p.choose 2 : ℝ) = ((p - 1 : ℕ) : ℝ) + ((p - 1).choose 2 : ℝ) := by
      exact_mod_cast hc
    linarith
  rw [hrat, Real.log_div hu_pos.ne' hv_pos.ne', ← hchoose_diff]
  have hdiff : Real.log (normMomentSum (absMoment ξ P) n p / (n : ℝ) ^ p) -
      Real.log (normMomentSum (absMoment ξ P) n (p - 1) / (n : ℝ) ^ (p - 1)) -
      ((p.choose 2 : ℝ) - ((p - 1).choose 2 : ℝ)) * (absMoment ξ P 4 - 1) / (n : ℝ) =
      (Real.log (normMomentSum (absMoment ξ P) n p / (n : ℝ) ^ p) -
        (p.choose 2 : ℝ) * (absMoment ξ P 4 - 1) / (n : ℝ)) -
      (Real.log (normMomentSum (absMoment ξ P) n (p - 1) / (n : ℝ) ^ (p - 1)) -
        ((p - 1).choose 2 : ℝ) * (absMoment ξ P 4 - 1) / (n : ℝ)) := by ring
  rw [hdiff]
  exact ((abs_sub _ _).trans (add_le_add (hC₁ n hn) (hC₂ n hn))).trans_eq (add_div _ _ _).symm

/-- Big-$O$ logarithmic ratio expansion
$\log(H_n(p) / (n H_n(p - 1))) - (p - 1)(m_4 - 1) / n = O(n^{-2})$ as $n \to \infty$ for
$p \ge 2$. -/
theorem isBigO_log_normMomentSum_ratio_sub (hξ : IsAdmissibleBaseEntry ξ P) {p : ℕ}
    (hp : 2 ≤ p) :
    (fun n : ℕ ↦ Real.log (normMomentSum (absMoment ξ P) n p /
          ((n : ℝ) * normMomentSum (absMoment ξ P) n (p - 1))) -
        ((p - 1 : ℕ) : ℝ) * (absMoment ξ P 4 - 1) / (n : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ 1 / (n : ℝ) ^ 2 :=
  isBigO_inv_sq_of_exists_abs_le (exists_abs_log_normMomentSum_ratio_sub_le hξ hp)

end NormMomentAsymptotics

end Papers.arxiv_2610_33687
