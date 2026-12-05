module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duong Thi Thuy Van, Kieu Phuong Chi,
   "Oka-Weil approximation theorem for polynomials with exponents in compact convex sets in
   $\mathbb R^n$", arXiv:2610.21181, https://arxiv.org/abs/2610.21181. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Reinhardt
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Convex.Cone.Basic
public import Papers.arxiv_2610_21181.Defs
public import Papers.arxiv_2610_21181.GoodLocus
public import Papers.arxiv_2610_21181.MonomialCharts
public import Papers.arxiv_2610_21181.ReinhardtAndExamples
public import TauCeti.Analysis.Complex.PolynomialHull.Basic

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Choose
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.ContinuousMap.Compact
import Papers.arxiv_2610_21181.FiniteStages

/-!
# Sparse Oka--Stolzenberg Criteria, Rational Approximation, and the Circle Example

This module formalizes Section 6 of Duong Thi Thuy Van and Kieu
Phuong Chi, *Oka-Weil approximation theorem for polynomials with exponents in compact convex sets in
$\mathbb{R}^n$* (`arXiv:2610.21181`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_21181.notMem_algHull_implies_escaping_polyFamily`,
  `Papers.arxiv_2610_21181.sparse_oka_stolzenberg`: sparse Oka--Stolzenberg criterion.
* `Papers.arxiv_2610_21181.algHull_eq_iInter_preimage_polynomialHull`,
  `Papers.arxiv_2610_21181.isContinuousPolyFamily_pullback_monomialMap`,
  `Papers.arxiv_2610_21181.isEscapingHypersurfaceFamily_pullback_monomialMap`,
  `Papers.arxiv_2610_21181.unbounded_fibre_pullback_escaping_witness`,
  `Papers.arxiv_2610_21181.reinhardt_explicit_escaping_family`: exhaustion, pullback escape
  correction, and Reinhardt escaping families.
* `Papers.arxiv_2610_21181.rational_oka_weil_of_fg_compact_rationalHull`,
  `Papers.arxiv_2610_21181.rational_oka_weil_of_fg_compact_algHull`,
  `Papers.arxiv_2610_21181.algRationalHull_eq_rationalHull_of_torus`,
  `Papers.arxiv_2610_21181.rational_oka_weil_of_torus`,
  `Papers.arxiv_2610_21181.rational_oka_weil_cases`: sparse rational Oka--Weil theorems.
* `Papers.arxiv_2610_21181.circleInTriangleSet`,
  `Papers.arxiv_2610_21181.image_circleInTriangleSet_eq`,
  `Papers.arxiv_2610_21181.algHull_circleInTriangleSet_eq`,
  `Papers.arxiv_2610_21181.algRationalHull_circleInTriangleSet_eq`,
  `Papers.arxiv_2610_21181.inv_secondCoord_eq_quotient_on_circleInTriangleSet`,
  `Papers.arxiv_2610_21181.not_polyApprox_inv_secondCoord_on_circleInTriangleSet`,
  `Papers.arxiv_2610_21181.two_zero_mem_zeroSet_prod_disjoint`,
  `Papers.arxiv_2610_21181.not_exists_escaping_polyFamily_circleInTriangleSet_at_two_zero`,
  `Papers.arxiv_2610_21181.algRationalHull_triangleSet_unitTorus_eq`: circle and unit-torus
  examples.

## Source correspondence

* Section 6: `notMem_algHull_implies_escaping_polyFamily`,
  `sparse_oka_stolzenberg`.
* Section 6: `algHull_eq_iInter_preimage_polynomialHull`,
  `reinhardt_explicit_escaping_family`.
* Section 6: `rational_oka_weil_of_fg_compact_rationalHull`,
  `rational_oka_weil_of_fg_compact_algHull`, `algRationalHull_eq_rationalHull_of_torus`,
  `rational_oka_weil_of_torus`, `rational_oka_weil_cases`.
* Section 6: `circleInTriangleSet`, `isCompact_circleInTriangleSet`,
  `image_circleInTriangleSet_eq`, `algHull_circleInTriangleSet_eq`,
  `algRationalHull_circleInTriangleSet_eq`, `inv_secondCoord_eq_quotient_on_circleInTriangleSet`,
  `not_polyApprox_inv_secondCoord_on_circleInTriangleSet`,
  `two_zero_mem_zeroSet_prod_disjoint`,
  `not_exists_escaping_polyFamily_circleInTriangleSet_at_two_zero`,
  `algRationalHull_triangleSet_unitTorus_eq`.

## Formalization Notes

* Case-1 discrepancy in Remark 6.2(1) (`\label{rem:OSlocal}`,
  `Chi-Van_Oka-Weiltheorem.tex:1592-1594`, `arXiv:2610.21181`): the paper states that preimages of
  escaping hypersurfaces in `ℂ^{N_j}` need not escape in `ℂⁿ` because `π_j` may have unbounded
  fibres. In fact, because `π_j` is
  continuous, `π_j(B)` is compact for every compact `B ⊂ ℂⁿ`, so pullback families `q_t ∘ π_j`
  always escape (`isEscapingHypersurfaceFamily_pullback_monomialMap`), even when `π_j` has an
  unbounded fibre (`unbounded_fibre_pullback_escaping_witness`).
-/

@[expose] public section

open Complex Filter Finset Metric MvPolynomial Set Topology
open scoped Pointwise

namespace Papers.arxiv_2610_21181

/-! ### Helper Lemmas for Differentiability, Constants, and Monomial Exhaustions -/

section Helpers

variable {n : ℕ}

private lemma differentiable_eval_mvPolynomial (p : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ (fun z : Fin n → ℂ ↦ eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C]
    exact differentiable_const c
  | add p q ihp ihq =>
    simp only [map_add]
    exact ihp.add ihq
  | mul_X p i ih =>
    simp only [map_mul, eval_X]
    exact ih.mul (differentiable_pi.1 differentiable_id i)

private lemma const_mem_polyConeDegree {S : Set (Fin n → ℝ)} (h0 : (0 : Fin n → ℝ) ∈ S)
    (m : ℕ) (c : ℂ) :
    C c ∈ polyConeDegree S m := by
  rw [mem_polyConeDegree_iff]
  intro α hα
  have hα0 : α = 0 := by
    rw [support_C] at hα
    split_ifs at hα
    · simp at hα
    · exact Finset.mem_singleton.mp hα
  subst hα0
  refine ⟨0, h0, ?_⟩
  simp

private lemma mem_rationalHull_iff {K : Set (Fin n → ℂ)} {z : Fin n → ℂ} :
    z ∈ rationalHull K ↔ ∀ P : MvPolynomial (Fin n) ℂ, eval z P ∈ (fun w ↦ eval w P) '' K := by
  change z ∈ algRationalHull ⊤ K ↔ _
  simp [mem_algRationalHull_iff]

private lemma notMem_rationalHull_iff {K : Set (Fin n → ℂ)} {z : Fin n → ℂ} :
    z ∉ rationalHull K ↔ ∃ P : MvPolynomial (Fin n) ℂ, eval z P = 0 ∧ ∀ w ∈ K, eval w P ≠ 0 := by
  change z ∉ algRationalHull ⊤ K ↔ _
  simpa using notMem_algRationalHull_iff (B := (⊤ : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)))

private lemma exists_poly_eval_eq_one_norm_lt_one {Γ : ConvexCone ℝ (Fin n → ℝ)}
    (hΓ : IsExponentCone Γ) {K : Set (Fin n → ℂ)} {z : Fin n → ℂ}
    (hz : z ∉ algHull (polyCone Γ hΓ.zero_mem) K) :
    ∃ p₀ ∈ polyCone Γ hΓ.zero_mem, eval z p₀ = 1 ∧ ∀ w ∈ K, ‖eval w p₀‖ < 1 := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
  · exact ⟨1, Subalgebra.one_mem _, by simp, fun _ hw ↦ hw.elim⟩
  · rw [mem_algHull_iff] at hz
    push Not at hz
    obtain ⟨q, hq, c, hcK, hcz⟩ := hz
    have hc0 : 0 ≤ c := (norm_nonneg _).trans (hcK w₀ hw₀)
    have hqz_pos : 0 < ‖eval z q‖ := hc0.trans_lt hcz
    have hqz_ne : eval z q ≠ 0 := norm_pos_iff.mp hqz_pos
    refine ⟨C ((eval z q)⁻¹) * q,
      Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) hq, ?_, fun w hw ↦ ?_⟩
    · simp [inv_mul_cancel₀ hqz_ne]
    · rw [map_mul, eval_C, norm_mul, norm_inv]
      calc ‖eval z q‖⁻¹ * ‖eval w q‖
          ≤ ‖eval z q‖⁻¹ * c := mul_le_mul_of_nonneg_left (hcK w hw) (inv_nonneg.mpr hqz_pos.le)
        _ < ‖eval z q‖⁻¹ * ‖eval z q‖ := mul_lt_mul_of_pos_left hcz (inv_pos.mpr hqz_pos)
        _ = 1 := inv_mul_cancel₀ hqz_pos.ne'

end Helpers

/-! ### Theorem 6.1: Sparse Oka--Stolzenberg Criterion -/

section OkaStolzenberg

variable {n : ℕ}

/-- **Theorem 6.1 (`\label{thm:OS}`, direction `(i) ⇒ (ii)`)**: If `z ∉ K̂^Γ` (generalizing by
dropping compactness of `K`), there exists `p₀ ∈ 𝒫^Γ` such that `p_t = p₀ - (1 + t)` (`t ≥ 0`)
is a continuous family in `𝒫^Γ` (lying in a single degree space `𝒫^S_m` when `Γ = Γ_S`),
vanishing at `(0, z)`, nonvanishing on `[0, ∞) × K`, and with escaping zero hypersurfaces
`{p_t = 0}`. -/
theorem notMem_algHull_implies_escaping_polyFamily
    {Γ : ConvexCone ℝ (Fin n → ℝ)} (hΓ : IsExponentCone Γ)
    {K : Set (Fin n → ℂ)} {z : Fin n → ℂ}
    (hz : z ∉ algHull (polyCone Γ hΓ.zero_mem) K) :
    ∃ p₀ ∈ polyCone Γ hΓ.zero_mem,
      let p : ℝ → MvPolynomial (Fin n) ℂ := fun t ↦ p₀ - C ((1 + t : ℝ) : ℂ)
      (∀ t ≥ 0, p t ∈ polyCone Γ hΓ.zero_mem) ∧
      (∀ {S : Set (Fin n → ℝ)}, Γ = coneOfSet S → Convex ℝ S → (0 : Fin n → ℝ) ∈ S →
        ∃ m : ℕ, ∀ t ≥ 0, p t ∈ polyConeDegree S m) ∧
      IsContinuousPolyFamily p ∧
      eval z (p 0) = 0 ∧
      (∀ t ≥ 0, ∀ w ∈ K, eval w (p t) ≠ 0) ∧
      IsEscapingHypersurfaceFamily p := by
  obtain ⟨p₀, hp₀, hp₀z, hp₀K⟩ := exists_poly_eval_eq_one_norm_lt_one hΓ hz
  refine ⟨p₀, hp₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    exact Subalgebra.sub_mem _ hp₀ (Subalgebra.algebraMap_mem _ _)
  · intro S hΓS hS hS0
    have hp₀_set : p₀ ∈ polySet S := by
      rw [polySet_eq_polyCone hS hS0]
      subst hΓS
      exact hp₀
    obtain ⟨m, hm⟩ := mem_iUnion.mp hp₀_set
    refine ⟨m, fun t _ ↦ ?_⟩
    exact (polyConeDegree S m).sub_mem hm (const_mem_polyConeDegree hS0 m _)
  · have hcont : Continuous fun x : ℝ × (Fin n → ℂ) ↦
        eval x.2 (p₀ - C ((1 + x.1 : ℝ) : ℂ)) := by
      simp only [map_sub, eval_C]
      exact ((continuous_eval p₀).comp continuous_snd).sub
        (Complex.continuous_ofReal.comp (continuous_const.add continuous_fst))
    exact hcont.continuousOn
  · simp [hp₀z]
  · intro t ht w hw hzero
    simp only [map_sub, eval_C, sub_eq_zero] at hzero
    have hnorm : ‖eval w p₀‖ = 1 + t := by
      rw [hzero, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith [hp₀K w hw]
  · intro B hB
    rcases B.eq_empty_or_nonempty with rfl | hBne
    · exact Filter.Eventually.of_forall fun _ _ hw ↦ hw.elim
    · obtain ⟨y, _, hy_max⟩ := hB.exists_isMaxOn hBne (continuous_eval p₀).norm.continuousOn
      set M : ℝ := ‖eval y p₀‖
      refine eventually_atTop.mpr ⟨max 0 M, fun t ht w hw hzero ↦ ?_⟩
      simp only [map_sub, eval_C, sub_eq_zero] at hzero
      have hnorm : ‖eval w p₀‖ = 1 + t := by
        rw [hzero, Complex.norm_real, Real.norm_of_nonneg (by linarith [le_of_max_le_left ht])]
      have hle : ‖eval w p₀‖ ≤ M := hy_max hw
      linarith [le_of_max_le_right ht]

/-- **Theorem 6.1 (`\label{thm:OS}`, Sparse Oka--Stolzenberg Criterion)**: Let `Γ ⊆ ℝ₊ⁿ` be an
exponent cone and `K ⊂ ℂⁿ` a compact set such that `K̂^{ℬ₀}` is compact for some finitely
generated monomial algebra `ℬ₀ ⊆ 𝒫^Γ`. Then `z ∉ K̂^Γ` iff there is a continuous family
`(p_t)_{t ≥ 0}` in `𝒫^Γ` with `p_0(z) = 0`, `p_t ≠ 0` on `K` for all `t ≥ 0`, and escaping
hypersurfaces `{p_t = 0}`. -/
theorem sparse_oka_stolzenberg
    {Γ : ConvexCone ℝ (Fin n → ℝ)} (hΓ : IsExponentCone Γ)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hB₀ : ∃ B₀ : Subalgebra ℂ (MvPolynomial (Fin n) ℂ),
      IsFGMonomialAlgebra B₀ ∧ B₀ ≤ polyCone Γ hΓ.zero_mem ∧ IsCompact (algHull B₀ K))
    (z : Fin n → ℂ) :
    z ∉ algHull (polyCone Γ hΓ.zero_mem) K ↔
      ∃ p : ℝ → MvPolynomial (Fin n) ℂ,
        (∀ t ≥ 0, p t ∈ polyCone Γ hΓ.zero_mem) ∧
        IsContinuousPolyFamily p ∧
        eval z (p 0) = 0 ∧
        (∀ t ≥ 0, ∀ w ∈ K, eval w (p t) ≠ 0) ∧
        IsEscapingHypersurfaceFamily p := by
  obtain ⟨hH_cpt, hOW⟩ := isCompact_algHull_and_okaWeil_of_exists_fg_compact_algHull hΓ hK hB₀
  refine ⟨fun hz ↦ ?_, ?_⟩
  · obtain ⟨p₀, _, hp_mem, _, hp_cont, hp0, hpK, hpesc⟩ :=
      notMem_algHull_implies_escaping_polyFamily hΓ hz
    exact ⟨fun t ↦ p₀ - C ((1 + t : ℝ) : ℂ), hp_mem, hp_cont, hp0, hpK, hpesc⟩
  · rintro ⟨p, hp_mem, hp_cont, hp0, hpK, hpesc⟩ hzH
    set H : Set (Fin n → ℂ) := algHull (polyCone Γ hΓ.zero_mem) K
    have hKne : K.Nonempty := by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · have h1 := (mem_algHull_iff.mp hzH) 1 (Subalgebra.one_mem _) 0 (fun _ hw ↦ hw.elim)
        simp at h1
        linarith
      · exact hne
    obtain ⟨w₀, hw₀⟩ := hKne
    let T : Set ℝ := {t : ℝ | 0 ≤ t ∧ ∃ y ∈ H, eval y (p t) = 0}
    have hT_ne : T.Nonempty := ⟨0, le_rfl, z, hzH, hp0⟩
    have hT_bdd : BddAbove T := by
      obtain ⟨t₁, ht₁⟩ := eventually_atTop.mp (hpesc H hH_cpt)
      refine ⟨max 0 t₁, fun t ht ↦ ?_⟩
      by_contra hgt
      push Not at hgt
      obtain ⟨_, y, hyH, hyp⟩ := ht
      exact ht₁ t ((le_max_right 0 t₁).trans hgt.le) y hyH hyp
    have hT_closed : IsClosed T := by
      rw [← isSeqClosed_iff_isClosed]
      intro u t₀ hu ht_lim
      refine ⟨isClosed_Ici.mem_of_tendsto ht_lim (Filter.Eventually.of_forall fun l ↦ (hu l).1), ?_⟩
      choose y hyH hyp using fun l ↦ (hu l).2
      obtain ⟨y₀, hy₀H, φ, hφ_mono, hy_lim⟩ := hH_cpt.tendsto_subseq hyH
      have ht₀ : t₀ ∈ Ici (0 : ℝ) :=
        isClosed_Ici.mem_of_tendsto ht_lim (Filter.Eventually.of_forall fun l ↦ (hu l).1)
      have heval_zero : eval y₀ (p t₀) = 0 := by
        rw [← norm_eq_zero]
        refine le_antisymm ?_ (norm_nonneg _)
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        rw [zero_add]
        have hcont_m := (Metric.continuousWithinAt_iff.mp (hp_cont (t₀, y₀) ⟨ht₀, Set.mem_univ _⟩))
          ε hε
        obtain ⟨δ, hδ, hδ_ball⟩ := hcont_m
        obtain ⟨N₁, hN₁⟩ :=
          Metric.tendsto_atTop.mp (ht_lim.comp hφ_mono.tendsto_atTop) δ hδ
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hy_lim δ hδ
        let l : ℕ := max N₁ N₂
        have hlu : dist (u (φ l)) t₀ < δ := hN₁ l (le_max_left _ _)
        have hly : dist (y (φ l)) y₀ < δ := hN₂ l (le_max_right _ _)
        have hmem : (u (φ l), y (φ l)) ∈ Ici (0 : ℝ) ×ˢ Set.univ := ⟨(hu (φ l)).1, Set.mem_univ _⟩
        have hdist : dist (u (φ l), y (φ l)) (t₀, y₀) < δ := max_lt hlu hly
        have hlt := hδ_ball hmem hdist
        rw [hyp (φ l), dist_zero_left] at hlt
        exact hlt.le
      exact ⟨y₀, hy₀H, heval_zero⟩
    set t_star : ℝ := sSup T
    have ht_star_mem : t_star ∈ T := hT_closed.csSup_mem hT_ne hT_bdd
    obtain ⟨ht_star_nonneg, y, hyH, hyp_star⟩ := ht_star_mem
    have hnot_mem_T : ∀ t > t_star, t ∉ T := fun t ht hmem ↦ ht.not_ge (le_csSup hT_bdd hmem)
    let S_box : Set (ℝ × (Fin n → ℂ)) := Icc t_star (t_star + 1) ×ˢ K
    have hS_cpt : IsCompact S_box := isCompact_Icc.prod hK
    have hS_ne : S_box.Nonempty := ⟨(t_star, w₀), ⟨le_rfl, by linarith⟩, hw₀⟩
    have hS_sub : S_box ⊆ Ici (0 : ℝ) ×ˢ Set.univ :=
      fun x hx ↦ ⟨ht_star_nonneg.trans hx.1.1, trivial⟩
    obtain ⟨x_min, hx_min, hx_min_le⟩ :=
      hS_cpt.exists_isMinOn hS_ne (hp_cont.norm.mono hS_sub)
    set δ : ℝ := ‖eval x_min.2 (p x_min.1)‖
    have hδ_pos : 0 < δ :=
      norm_pos_iff.mpr (hpK x_min.1 (ht_star_nonneg.trans hx_min.1.1) x_min.2 hx_min.2)
    have hlow : ∀ t ∈ Ioc t_star (t_star + 1), (2 + δ⁻¹)⁻¹ ≤ ‖eval y (p t)‖ := by
      intro t ht
      have ht_pos : 0 ≤ t := ht_star_nonneg.trans ht.1.le
      have hy_ne : eval y (p t) ≠ 0 :=
        fun h0 ↦ hnot_mem_T t ht.1 ⟨ht_pos, y, hyH, h0⟩
      let Ω_t : Set (Fin n → ℂ) := {w | eval w (p t) ≠ 0}
      have hΩ_open : IsOpen Ω_t := isOpen_ne_fun (continuous_eval (p t)) continuous_const
      have hHΩ : H ⊆ Ω_t := fun w hwH hw0 ↦ hnot_mem_T t ht.1 ⟨ht_pos, w, hwH, hw0⟩
      have hf_diff : DifferentiableOn ℂ (fun w : Fin n → ℂ ↦ (eval w (p t))⁻¹) Ω_t :=
        fun w hw ↦ ((differentiable_eval_mvPolynomial (p t) w).inv hw).differentiableWithinAt
      obtain ⟨a, ha_mem, ha_app⟩ := hOW Ω_t _ hΩ_open hHΩ hf_diff 1 zero_lt_one
      have ha_K : ∀ w ∈ K, ‖eval w a‖ ≤ 1 + δ⁻¹ := by
        intro w hw
        have hwH : w ∈ H := subset_algHull _ K hw
        have hδ_le : δ ≤ ‖eval w (p t)‖ :=
          hx_min_le (⟨⟨ht.1.le, ht.2⟩, hw⟩ : (t, w) ∈ S_box)
        have hinv_le : ‖(eval w (p t))⁻¹‖ ≤ δ⁻¹ := by
          rw [norm_inv]
          exact inv_anti₀ hδ_pos hδ_le
        calc ‖eval w a‖
            = ‖(eval w a - (eval w (p t))⁻¹) + (eval w (p t))⁻¹‖ := by ring_nf
          _ ≤ ‖eval w a - (eval w (p t))⁻¹‖ + ‖(eval w (p t))⁻¹‖ := norm_add_le _ _
          _ ≤ 1 + δ⁻¹ := add_le_add (ha_app w hwH).le hinv_le
      have hay_le : ‖eval y a‖ ≤ 1 + δ⁻¹ :=
        (mem_algHull_iff.mp hyH) a ha_mem (1 + δ⁻¹) ha_K
      have hinv_y : ‖eval y (p t)‖⁻¹ ≤ 2 + δ⁻¹ := by
        calc ‖eval y (p t)‖⁻¹
            = ‖(eval y (p t))⁻¹‖ := (norm_inv _).symm
          _ = ‖((eval y (p t))⁻¹ - eval y a) + eval y a‖ := by ring_nf
          _ ≤ ‖(eval y (p t))⁻¹ - eval y a‖ + ‖eval y a‖ := norm_add_le _ _
          _ = ‖eval y a - (eval y (p t))⁻¹‖ + ‖eval y a‖ := by rw [norm_sub_rev]
          _ ≤ 1 + (1 + δ⁻¹) := add_le_add (ha_app y hyH).le hay_le
          _ = 2 + δ⁻¹ := by ring
      have hden_pos : 0 < 2 + δ⁻¹ := by positivity
      have hy_norm_pos : 0 < ‖eval y (p t)‖ := norm_pos_iff.mpr hy_ne
      rw [inv_le_comm₀ hden_pos hy_norm_pos]
      exact hinv_y
    let u : ℕ → ℝ := fun k ↦ t_star + 1 / ((k : ℝ) + 1)
    have hu_mem : ∀ k : ℕ, u k ∈ Ioc t_star (t_star + 1) := by
      intro k
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      refine ⟨lt_add_of_pos_right t_star (by positivity), ?_⟩
      dsimp [u]
      have hle1 : 1 / ((k : ℝ) + 1) ≤ 1 := (div_le_one (by linarith)).mpr hk1
      linarith
    have hu_lim : Tendsto u atTop (𝓝 t_star) := by
      have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [u] using tendsto_const_nhds.add hdiv
    have hpos_inv : (0 : ℝ) < (2 + δ⁻¹)⁻¹ := by positivity
    obtain ⟨η, hη, hη_ball⟩ :=
      Metric.continuousWithinAt_iff.mp (hp_cont (t_star, y) ⟨ht_star_nonneg, Set.mem_univ _⟩)
        ((2 + δ⁻¹)⁻¹) hpos_inv
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hu_lim η hη
    have hmem : (u k, y) ∈ Ici (0 : ℝ) ×ˢ Set.univ :=
      ⟨ht_star_nonneg.trans (hu_mem k).1.le, Set.mem_univ _⟩
    have hdist : dist (u k, y) (t_star, y) < η :=
      max_lt (hk k le_rfl) (by simpa using hη)
    have hlt := hη_ball hmem hdist
    rw [hyp_star, dist_zero_right] at hlt
    exact (hlow (u k) (hu_mem k)).not_gt hlt

end OkaStolzenberg

/-! ### Remark 6.2: Exhaustion by Monomial Charts and Reinhardt Escaping Families -/

section RemarkOSLocal

variable {n : ℕ}

/-- **Remark 6.2(1)**: If `ℬ₀ ⊆ ℬ₁ ⊆ ⋯` is an increasing sequence of
finitely generated monomial algebras `ℬ_j = ℂ[z^{g_{j,1}}, …, z^{g_{j,N_j}}]` whose supremum is
`𝒫^Γ`, then `K̂^Γ = ⋂_j π_j⁻¹(\widehat{π_j(K)})`. -/
theorem algHull_eq_iInter_preimage_polynomialHull
    {Γ : ConvexCone ℝ (Fin n → ℝ)} (hΓ : IsExponentCone Γ)
    {B : ℕ → Subalgebra ℂ (MvPolynomial (Fin n) ℂ)}
    (hB_mono : Monotone B)
    (hB_sup : ⨆ j, B j = polyCone Γ hΓ.zero_mem)
    {N : ℕ → ℕ} {g : ∀ j : ℕ, Fin (N j) → (Fin n →₀ ℕ)}
    (hB_gen : ∀ j, B j = Algebra.adjoin ℂ (Set.range fun i : Fin (N j) ↦ monomial (g j i) (1 : ℂ)))
    (K : Set (Fin n → ℂ)) :
    algHull (polyCone Γ hΓ.zero_mem) K =
      ⋂ j, monomialMap (g j) ⁻¹' TauCeti.polynomialHull (monomialMap (g j) '' K) := by
  have hstep : ∀ j,
      algHull (B j) K = monomialMap (g j) ⁻¹' TauCeti.polynomialHull (monomialMap (g j) '' K) :=
    fun j ↦ algHull_eq_preimage_polynomialHull (hB_gen j) K
  simp_rw [← hstep]
  apply le_antisymm
  · refine subset_iInter fun j ↦ ?_
    rw [← hB_sup]
    exact algHull_anti (le_iSup B j) K
  · intro z hz b hb c hc
    rw [← hB_sup, ← SetLike.mem_coe, Subalgebra.coe_iSup_of_directed hB_mono.directed_le,
      mem_iUnion] at hb
    obtain ⟨j, hbj⟩ := hb
    exact (mem_algHull_iff.mp (mem_iInter.mp hz j)) b hbj c hc

/-- **Case-1 erratum fix**: Pullbacks of a continuous polynomial family
along any monomial map `monomialMap g : ℂⁿ → ℂᴺ` remain continuous. -/
theorem isContinuousPolyFamily_pullback_monomialMap {N : ℕ} (g : Fin N → (Fin n →₀ ℕ))
    {q : ℝ → MvPolynomial (Fin N) ℂ} (hq : IsContinuousPolyFamily q) :
    IsContinuousPolyFamily
      (fun t ↦ MvPolynomial.aeval (fun i ↦ monomial (g i) (1 : ℂ)) (q t)) := by
  let φ : ℝ × (Fin n → ℂ) → ℝ × (Fin N → ℂ) := fun x ↦ (x.1, monomialMap g x.2)
  have hφ : ContinuousOn φ (Ici (0 : ℝ) ×ˢ Set.univ) :=
    (continuous_fst.prodMk ((continuous_monomialMap g).comp continuous_snd)).continuousOn
  have hq' : ContinuousOn (fun y : ℝ × (Fin N → ℂ) ↦ eval y.2 (q y.1))
      (Ici (0 : ℝ) ×ˢ Set.univ) := hq
  have hcomp := hq'.comp hφ fun x hx ↦ ⟨hx.1, trivial⟩
  exact hcomp.congr fun x _ ↦ eval_aeval_monomial_eq_eval_monomialMap g (q x.1) x.2

/-- **Case-1 erratum fix**: Because `monomialMap g : ℂⁿ → ℂᴺ` is
continuous, `monomialMap g '' B` is compact for every compact `B ⊂ ℂⁿ`. Thus pullbacks of escaping
hypersurface families along `monomialMap g` always escape in `ℂⁿ`, correcting Remark 6.2(1)
(`Chi-Van_Oka-Weiltheorem.tex:1592-1594`). -/
theorem isEscapingHypersurfaceFamily_pullback_monomialMap {N : ℕ} (g : Fin N → (Fin n →₀ ℕ))
    {q : ℝ → MvPolynomial (Fin N) ℂ} (hq : IsEscapingHypersurfaceFamily q) :
    IsEscapingHypersurfaceFamily
      (fun t ↦ MvPolynomial.aeval (fun i ↦ monomial (g i) (1 : ℂ)) (q t)) := by
  intro B hB
  refine (hq (monomialMap g '' B) (hB.image (continuous_monomialMap g))).mono fun t ht w hw ↦ ?_
  rw [eval_aeval_monomial_eq_eval_monomialMap]
  exact ht (monomialMap g w) ⟨w, hw, rfl⟩

/-- **Case-1 erratum witness**: For `π(z₁, z₂) = z₁` (`ℂ² → ℂ`) and
`q_t(w) = w - (1 + t)`, the zero fibre `π⁻¹({0}) = {0} × ℂ` is unbounded while the pullback
family `p_t = q_t ∘ π` still escapes every compact subset of `ℂ²`. -/
theorem unbounded_fibre_pullback_escaping_witness :
    let g : Fin 1 → (Fin 2 →₀ ℕ) := ![Finsupp.single 0 1]
    let q : ℝ → MvPolynomial (Fin 1) ℂ := fun t ↦ X 0 - C ((1 + t : ℝ) : ℂ)
    let p : ℝ → MvPolynomial (Fin 2) ℂ :=
      fun t ↦ MvPolynomial.aeval (fun i ↦ monomial (g i) (1 : ℂ)) (q t)
    ¬ Bornology.IsBounded {z : Fin 2 → ℂ | monomialMap g z = 0} ∧
    IsContinuousPolyFamily q ∧
    IsEscapingHypersurfaceFamily q ∧
    IsContinuousPolyFamily p ∧
    IsEscapingHypersurfaceFamily p := by
  let g : Fin 1 → (Fin 2 →₀ ℕ) := ![Finsupp.single 0 1]
  let q : ℝ → MvPolynomial (Fin 1) ℂ := fun t ↦ X 0 - C ((1 + t : ℝ) : ℂ)
  let p : ℝ → MvPolynomial (Fin 2) ℂ :=
    fun t ↦ MvPolynomial.aeval (fun i ↦ monomial (g i) (1 : ℂ)) (q t)
  have hcont_q : IsContinuousPolyFamily q := by
    have hcont : Continuous fun x : ℝ × (Fin 1 → ℂ) ↦ eval x.2 (q x.1) := by
      simp only [q, map_sub, eval_X, eval_C]
      exact (continuous_apply 0 |>.comp continuous_snd).sub
        (Complex.continuous_ofReal.comp (continuous_const.add continuous_fst))
    exact hcont.continuousOn
  have hesc_q : IsEscapingHypersurfaceFamily q := by
    intro B hB
    rcases B.eq_empty_or_nonempty with rfl | hBne
    · exact Filter.Eventually.of_forall fun _ _ hy ↦ hy.elim
    · obtain ⟨y₀, _, hy₀_max⟩ :=
        hB.exists_isMaxOn hBne ((continuous_apply (0 : Fin 1)).norm.continuousOn)
      set M : ℝ := ‖y₀ 0‖
      refine eventually_atTop.mpr ⟨max 0 M, fun t ht y hy hzero ↦ ?_⟩
      simp only [q, map_sub, eval_X, eval_C, sub_eq_zero] at hzero
      have hnorm : ‖y 0‖ = 1 + t := by
        rw [hzero, Complex.norm_real, Real.norm_of_nonneg (by linarith [le_of_max_le_left ht])]
      have hle : ‖y 0‖ ≤ M := hy₀_max hy
      linarith [le_of_max_le_right ht]
  refine ⟨fun hbdd ↦ ?_, hcont_q, hesc_q,
    isContinuousPolyFamily_pullback_monomialMap g hcont_q,
    isEscapingHypersurfaceFamily_pullback_monomialMap g hesc_q⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Fin 2 → ℂ)).mp hbdd
  let k : ℕ := Nat.ceil (max R 0) + 1
  let z : Fin 2 → ℂ := ![0, (k : ℂ)]
  have hz_mem : z ∈ {w : Fin 2 → ℂ | monomialMap g w = 0} := by
    ext i
    fin_cases i
    simp [g, z, monomialMap_apply, eval_monomial]
  have hz_ball := hR hz_mem
  rw [Metric.mem_closedBall, dist_zero_right] at hz_ball
  have hk_le : (k : ℝ) ≤ R := by
    have h1 := (norm_le_pi_norm z 1).trans hz_ball
    simpa [z] using h1
  have hk_gt : R < (k : ℝ) := by
    have hceil : max R 0 ≤ (Nat.ceil (max R 0) : ℝ) := Nat.le_ceil _
    have hk_cast : (k : ℝ) = (Nat.ceil (max R 0) : ℝ) + 1 := by push_cast [k]; ring
    linarith [le_max_left R 0]
  linarith

/-- **Remark 6.2(2)**: For a compact Reinhardt set `K ⊂ (ℂ*)ⁿ` and
`z ∈ (ℂ*)ⁿ \ K̂^Γ`, there is an exponent `α ∈ M_Γ` such that the binomials
`p_t(w) = w^α - (1 + t) z^α` (`t ≥ 0`) form an explicit escaping hypersurface family in `𝒫^Γ`
starting at `z` and missing `K`. -/
theorem reinhardt_explicit_escaping_family
    {Γ : ConvexCone ℝ (Fin n → ℝ)} (hΓ : IsExponentCone Γ)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K) (hKrein : Complex.IsReinhardt K)
    (hKtorus : ∀ z ∈ K, ∀ j, z j ≠ 0)
    {z : Fin n → ℂ} (hztorus : ∀ j, z j ≠ 0)
    (hz : z ∉ algHull (polyCone Γ hΓ.zero_mem) K) :
    ∃ α ∈ coneMonoid Γ hΓ.zero_mem,
      let p : ℝ → MvPolynomial (Fin n) ℂ :=
        fun t ↦ monomial α 1 - C (((1 + t : ℝ) : ℂ) * eval z (monomial α 1))
      (∀ t ≥ 0, p t ∈ polyCone Γ hΓ.zero_mem) ∧
      IsContinuousPolyFamily p ∧
      eval z (p 0) = 0 ∧
      (∀ t ≥ 0, ∀ w ∈ K, eval w (p t) ≠ 0) ∧
      IsEscapingHypersurfaceFamily p := by
  have hnot2 : ¬ ∀ α ∈ coneMonoid Γ hΓ.zero_mem, ∀ c : ℝ,
      (∀ w ∈ K, ‖eval w (monomial α 1)‖ ≤ c) → ‖eval z (monomial α 1)‖ ≤ c := by
    intro h2
    exact hz (((reinhardt_algHull_tfae hΓ.zero_mem hK hKrein hKtorus hztorus).out 1 2).mpr h2)
  push Not at hnot2
  obtain ⟨α, hα, c, hcK, hcz⟩ := hnot2
  have hmonz_ne : eval z (monomial α 1) ≠ 0 := by
    rw [eval_monomial, one_mul]
    exact Finsupp.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero (α j) (hztorus j)
  have hmonz_pos : 0 < ‖eval z (monomial α 1)‖ := norm_pos_iff.mpr hmonz_ne
  refine ⟨α, hα, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _
    exact Subalgebra.sub_mem _ (monomial_mem_polyCone hα 1) (Subalgebra.algebraMap_mem _ _)
  · have hcont : Continuous fun x : ℝ × (Fin n → ℂ) ↦
        eval x.2 (monomial α 1 - C (((1 + x.1 : ℝ) : ℂ) * eval z (monomial α 1))) := by
      simp only [map_sub, eval_C]
      exact ((continuous_eval (monomial α (1 : ℂ))).comp continuous_snd).sub
        ((Complex.continuous_ofReal.comp (continuous_const.add continuous_fst)).mul
          continuous_const)
    exact hcont.continuousOn
  · simp
  · intro t ht w hw hzero
    simp only [map_sub, eval_C, sub_eq_zero] at hzero
    have hnorm : ‖eval w (monomial α 1)‖ = (1 + t) * ‖eval z (monomial α 1)‖ := by
      rw [hzero, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hle : ‖eval w (monomial α 1)‖ ≤ c := hcK w hw
    have hmul : 1 * ‖eval z (monomial α 1)‖ ≤ (1 + t) * ‖eval z (monomial α 1)‖ :=
      mul_le_mul_of_nonneg_right (by linarith) hmonz_pos.le
    linarith
  · intro B hB
    rcases B.eq_empty_or_nonempty with rfl | hBne
    · exact Filter.Eventually.of_forall fun _ _ hw ↦ hw.elim
    · obtain ⟨y, _, hy_max⟩ :=
        hB.exists_isMaxOn hBne (continuous_eval (monomial α (1 : ℂ))).norm.continuousOn
      set M : ℝ := ‖eval y (monomial α 1)‖
      refine eventually_atTop.mpr ⟨max 0 (M / ‖eval z (monomial α 1)‖), fun t ht w hw hzero ↦ ?_⟩
      simp only [map_sub, eval_C, sub_eq_zero] at hzero
      have hnorm : ‖eval w (monomial α 1)‖ = (1 + t) * ‖eval z (monomial α 1)‖ := by
        rw [hzero, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [le_of_max_le_left ht])]
      have hle : ‖eval w (monomial α 1)‖ ≤ M := hy_max hw
      have hdiv : M / ‖eval z (monomial α 1)‖ ≤ t := le_of_max_le_right ht
      have hmul : M ≤ t * ‖eval z (monomial α 1)‖ := (div_le_iff₀ hmonz_pos).mp hdiv
      nlinarith

end RemarkOSLocal

/-! ### Theorem 6.3: Sparse Rational Oka--Weil Theorem -/

section RationalOkaWeil

variable {n : ℕ}

private lemma exists_monomial_exhaustion_above
    {Γ : ConvexCone ℝ (Fin n → ℝ)} (hΓ : IsExponentCone Γ)
    {B₀ : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)}
    (hB₀_le : B₀ ≤ polyCone Γ hΓ.zero_mem)
    (hB₀_fg : IsFGMonomialAlgebra B₀)
    {F : Finset (Fin n →₀ ℕ)}
    (hF_good : ∀ β ∈ F, β ∈ goodExponentsCone Γ hΓ.zero_mem) :
    ∃ B : ℕ → Subalgebra ℂ (MvPolynomial (Fin n) ℂ),
      Monotone B ∧
      (∀ j, B₀ ≤ B j) ∧
      (∀ j, B j ≤ polyCone Γ hΓ.zero_mem) ∧
      (∀ j, IsFGMonomialAlgebra (B j)) ∧
      (∀ j, ∀ β ∈ F, β ∈ goodExponents (B j)) ∧
      (⨆ j, B j = polyCone Γ hΓ.zero_mem) := by
  classical
  obtain ⟨N₀, g₀, hg₀⟩ := hB₀_fg
  have hcone_ne : Nonempty (coneMonoid Γ hΓ.zero_mem) := ⟨⟨0, (coneMonoid Γ hΓ.zero_mem).zero_mem⟩⟩
  have : Countable (Fin n →₀ ℕ) :=
    Countable.of_equiv (Fin n → ℕ) Finsupp.equivFunOnFinite.symm
  have : Countable (coneMonoid Γ hΓ.zero_mem) := Subtype.countable
  obtain ⟨α_seq, hα_surj⟩ := exists_surjective_nat (coneMonoid Γ hΓ.zero_mem)
  let F_list : List (Fin n →₀ ℕ) :=
    F.toList ++ (F.toList.flatMap fun β ↦ (List.finRange n).map fun i ↦ β + Finsupp.single i 1)
  have hF_list_mem : ∀ γ ∈ F_list, γ ∈ coneMonoid Γ hΓ.zero_mem := by
    intro γ hγ
    rw [List.mem_append] at hγ
    rcases hγ with hβ | hflat
    · exact (mem_goodExponentsCone_iff.mp (hF_good γ (Finset.mem_toList.mp hβ))).1
    · rw [List.mem_flatMap] at hflat
      rcases hflat with ⟨β, hβ, hi⟩
      rw [List.mem_map] at hi
      obtain ⟨i, _, rfl⟩ := hi
      exact (mem_goodExponentsCone_iff.mp (hF_good β (Finset.mem_toList.mp hβ))).2 i
  let g_good : Fin F_list.length → (Fin n →₀ ℕ) := fun k ↦ F_list[k]
  let g_stage : ∀ j : ℕ, Fin (N₀ + F_list.length + j) → (Fin n →₀ ℕ) := fun j ↦
    Fin.addCases (Fin.addCases g₀ g_good) (fun k : Fin j ↦ (α_seq k.1).1)
  let B : ℕ → Subalgebra ℂ (MvPolynomial (Fin n) ℂ) := fun j ↦
    Algebra.adjoin ℂ (Set.range fun idx : Fin (N₀ + F_list.length + j) ↦
      monomial (g_stage j idx) (1 : ℂ))
  have hB_mono : Monotone B := by
    intro j₁ j₂ hj
    refine Algebra.adjoin_le ?_
    rintro _ ⟨idx, rfl⟩
    dsimp only
    induction idx using Fin.addCases with
    | left idx1 =>
      have heq : g_stage j₁ (Fin.castAdd j₁ idx1) = g_stage j₂ (Fin.castAdd j₂ idx1) := by
        simp [g_stage]
      rw [heq]
      exact Algebra.subset_adjoin ⟨Fin.castAdd j₂ idx1, rfl⟩
    | right k =>
      have hk : k.1 < j₂ := lt_of_lt_of_le k.2 hj
      have heq : g_stage j₁ (Fin.natAdd (N₀ + F_list.length) k) =
          g_stage j₂ (Fin.natAdd (N₀ + F_list.length) ⟨k.1, hk⟩) := by
        simp only [g_stage, Fin.addCases_right]
      rw [heq]
      exact Algebra.subset_adjoin ⟨Fin.natAdd (N₀ + F_list.length) ⟨k.1, hk⟩, rfl⟩
  have hB₀_le_B : ∀ j, B₀ ≤ B j := by
    intro j
    rw [hg₀]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    dsimp only
    have heq : g_stage j (Fin.castAdd j (Fin.castAdd F_list.length i)) = g₀ i := by
      simp [g_stage]
    rw [← heq]
    exact Algebra.subset_adjoin ⟨Fin.castAdd j (Fin.castAdd F_list.length i), rfl⟩
  have hB_le_cone : ∀ j, B j ≤ polyCone Γ hΓ.zero_mem := by
    intro j
    refine Algebra.adjoin_le ?_
    rintro _ ⟨idx, rfl⟩
    dsimp only
    induction idx using Fin.addCases with
    | left idx1 =>
      induction idx1 using Fin.addCases with
      | left i =>
        have hi : monomial (g₀ i) (1 : ℂ) ∈ B₀ := by
          rw [hg₀]; exact Algebra.subset_adjoin ⟨i, rfl⟩
        simpa [g_stage] using hB₀_le hi
      | right k =>
        simp only [g_stage, Fin.addCases_left, Fin.addCases_right]
        exact monomial_mem_polyCone (hF_list_mem _ (List.getElem_mem k.2)) 1
    | right k =>
      simp only [g_stage, Fin.addCases_right]
      exact monomial_mem_polyCone (α_seq k.1).2 1
  have hB_good : ∀ j, ∀ β ∈ F, β ∈ goodExponents (B j) := by
    intro j β hβ
    have hmem_list : ∀ γ ∈ F_list, monomial γ (1 : ℂ) ∈ B j := by
      intro γ hγ
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hγ
      have heq : g_stage j (Fin.castAdd j (Fin.natAdd N₀ ⟨k, hk⟩)) = F_list[k] := by
        simp only [g_stage, g_good, Fin.addCases_left, Fin.addCases_right]
        rfl
      rw [← heq]
      exact Algebra.subset_adjoin ⟨Fin.castAdd j (Fin.natAdd N₀ ⟨k, hk⟩), rfl⟩
    rw [mem_goodExponents_iff]
    refine ⟨hmem_list β (List.mem_append_left _ (Finset.mem_toList.mpr hβ)), fun i ↦ ?_⟩
    refine hmem_list _ (List.mem_append_right _ (List.mem_flatMap.mpr ?_))
    exact ⟨β, Finset.mem_toList.mpr hβ, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩⟩
  have hB_sup : ⨆ j, B j = polyCone Γ hΓ.zero_mem := by
    refine le_antisymm (iSup_le hB_le_cone) ?_
    refine Algebra.adjoin_le ?_
    rintro _ ⟨α, hα, rfl⟩
    obtain ⟨m, hm⟩ := hα_surj ⟨α, hα⟩
    have hm_val : (α_seq m).1 = α := congr_arg Subtype.val hm
    have heq : g_stage (m + 1) (Fin.natAdd (N₀ + F_list.length) ⟨m, Nat.lt_succ_self m⟩) = α := by
      simp only [g_stage, Fin.addCases_right]
      exact hm_val
    have hmem_m1 : monomial α (1 : ℂ) ∈ B (m + 1) := by
      rw [← heq]
      exact Algebra.subset_adjoin ⟨Fin.natAdd (N₀ + F_list.length) ⟨m, Nat.lt_succ_self m⟩, rfl⟩
    exact le_iSup B (m + 1) hmem_m1
  exact ⟨B, hB_mono, hB₀_le_B, hB_le_cone, fun j ↦ ⟨_, g_stage j, rfl⟩, hB_good, hB_sup⟩

/-- **Theorem 6.3(b)**: If `K ⊂ ℂⁿ` is compact with `ℛ_Γ(K) = K` and
`ℛ_{ℬ₀}(K)` is compact for some finitely generated monomial algebra `ℬ₀ ⊆ 𝒫^Γ`, then every
function holomorphic in a neighbourhood of `K` can be uniformly approximated on `K` by quotients
`p / q` with `p, q ∈ 𝒫^Γ` and `q` nonvanishing on `K`. -/
theorem rational_oka_weil_of_fg_compact_rationalHull
    {Γ : ConvexCone ℝ (Fin n → ℝ)} (hΓ : IsExponentCone Γ)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hrat : algRationalHull (polyCone Γ hΓ.zero_mem) K = K)
    {B₀ : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)}
    (hB₀_le : B₀ ≤ polyCone Γ hΓ.zero_mem)
    (hB₀_fg : IsFGMonomialAlgebra B₀)
    (hR₀_cpt : IsCompact (algRationalHull B₀ K)) :
    HasRationalOkaWeilProperty Γ hΓ.zero_mem K := by
  intro Ω f hΩ hKΩ hf ε hε
  have hK_good : K ⊆ goodLocusCone Γ hΓ.zero_mem :=
    subset_goodLocus_of_isRationallyConvex hΓ hK hrat
  obtain ⟨F, hF_good, hF_cov⟩ := exists_finset_goodExponents_cover hK hK_good
  obtain ⟨B, hB_mono, hB₀_le_B, hB_le_cone, hB_fg, hB_good, hB_sup⟩ :=
    exists_monomial_exhaustion_above hΓ hB₀_le hB₀_fg hF_good
  let V : Set (Fin n → ℂ) := ⋃ β ∈ F, {z | eval z (monomial β (1 : ℂ)) ≠ 0}
  have hV_open : IsOpen V :=
    isOpen_biUnion fun β _ ↦ isOpen_ne_fun (continuous_eval _) continuous_const
  have hV_good : ∀ j, V ⊆ goodLocus (B j) := by
    intro j z hz
    rcases mem_iUnion₂.mp hz with ⟨β, hβF, hβz⟩
    exact mem_goodLocus_iff.mpr ⟨β, hB_good j β hβF, hβz⟩
  let Ω' : Set (Fin n → ℂ) := Ω ∩ V
  have hΩ'_open : IsOpen Ω' := hΩ.inter hV_open
  have hKΩ' : K ⊆ Ω' := subset_inter hKΩ hF_cov
  let K_stage : ℕ → Set (Fin n → ℂ) := fun j ↦ algRationalHull (B j) K
  have hK_stage_cpt : ∀ j, IsCompact (K_stage j) := fun j ↦
    hR₀_cpt.of_isClosed_subset (isClosed_algRationalHull (B j) hK)
      (algRationalHull_anti (hB₀_le_B j) K)
  have hK_stage_anti : Antitone K_stage := fun j₁ j₂ hj ↦ algRationalHull_anti (hB_mono hj) K
  have hK_inter : (⋂ j, K_stage j) = K := by
    rw [← hrat]
    apply le_antisymm
    · intro z hz b hb
      rw [← hB_sup, ← SetLike.mem_coe, Subalgebra.coe_iSup_of_directed hB_mono.directed_le,
        mem_iUnion] at hb
      obtain ⟨j, hbj⟩ := hb
      exact (mem_algRationalHull_iff.mp (mem_iInter.mp hz j)) b hbj
    · refine subset_iInter fun j ↦ ?_
      rw [← hB_sup]
      exact algRationalHull_anti (le_iSup B j) K
  have hcov0 : K_stage 0 ⊆ Ω' ∪ ⋃ j : ℕ, (K_stage j)ᶜ := by
    intro z _
    by_cases hzΩ' : z ∈ Ω'
    · exact Or.inl hzΩ'
    · refine Or.inr ?_
      have hz_not_K : z ∉ K := fun hzK ↦ hzΩ' (hKΩ' hzK)
      rw [← hK_inter, mem_iInter, not_forall] at hz_not_K
      obtain ⟨j, hzj⟩ := hz_not_K
      exact mem_iUnion.mpr ⟨j, hzj⟩
  obtain ⟨t, ht⟩ := (hK_stage_cpt 0).elim_finite_subcover
    (fun o : Option ℕ ↦ match o with | none => Ω' | some j => (K_stage j)ᶜ)
    (fun o ↦ match o with | none => hΩ'_open | some j => (hK_stage_cpt j).isClosed.isOpen_compl)
    (by
      intro z hz
      rcases hcov0 hz with hzΩ' | hzc
      · exact mem_iUnion.mpr ⟨none, hzΩ'⟩
      · rcases mem_iUnion.mp hzc with ⟨j, hzj⟩
        exact mem_iUnion.mpr ⟨some j, hzj⟩)
  let J : ℕ := (t.biUnion fun o ↦ match o with | none => ∅ | some j => {j}).sup id
  have hKJ_sub_Ω' : K_stage J ⊆ Ω' := by
    intro z hzJ
    have hz0 : z ∈ K_stage 0 := hK_stage_anti (Nat.zero_le J) hzJ
    rcases mem_iUnion₂.mp (ht hz0) with ⟨o, hot, hzo⟩
    cases o with
    | none => exact hzo
    | some j =>
      have hjJ : j ≤ J := Finset.le_sup (f := id)
        (Finset.mem_biUnion.mpr ⟨some j, hot, Finset.mem_singleton_self j⟩)
      exact False.elim (hzo (hK_stage_anti hjJ hzJ))
  have hKJ_good : K_stage J ⊆ goodLocus (B J) :=
    (hKJ_sub_Ω'.trans inter_subset_right).trans (hV_good J)
  have hKJ_rat : algRationalHull (B J) (K_stage J) = K_stage J :=
    algRationalHull_algRationalHull (B J) K
  obtain ⟨b, hb, c, hc, hc_ne, hbc_app⟩ :=
    ((chart_theorem_rat (hB_fg J) (hK_stage_cpt J) hKJ_good hKJ_rat).2.2
      Ω' f hΩ'_open hKJ_sub_Ω' (hf.mono inter_subset_left)).1 ε hε
  refine ⟨b, hB_le_cone J hb, c, hB_le_cone J hc,
    fun w hw ↦ hc_ne w (subset_algRationalHull (B J) K hw),
    fun z hz ↦ hbc_app z (subset_algRationalHull (B J) K hz)⟩

/-- **Corollary to Theorem 6.3(b)**: If `K ⊂ ℂⁿ` is compact with
`ℛ_Γ(K) = K` and `K̂^{ℬ₀}` is compact for some finitely generated monomial algebra `ℬ₀ ⊆ 𝒫^Γ`,
then the rational Oka--Weil property holds on `K`. -/
theorem rational_oka_weil_of_fg_compact_algHull
    {Γ : ConvexCone ℝ (Fin n → ℝ)} (hΓ : IsExponentCone Γ)
    {K : Set (Fin n → ℂ)} (hK : IsCompact K)
    (hrat : algRationalHull (polyCone Γ hΓ.zero_mem) K = K)
    {B₀ : Subalgebra ℂ (MvPolynomial (Fin n) ℂ)}
    (hB₀_le : B₀ ≤ polyCone Γ hΓ.zero_mem)
    (hB₀_fg : IsFGMonomialAlgebra B₀)
    (hH₀_cpt : IsCompact (algHull B₀ K)) :
    HasRationalOkaWeilProperty Γ hΓ.zero_mem K :=
  rational_oka_weil_of_fg_compact_rationalHull hΓ hK hrat hB₀_le hB₀_fg
    (hH₀_cpt.of_isClosed_subset (isClosed_algRationalHull B₀ hK)
      (algRationalHull_subset_algHull B₀ K))

private lemma exists_interior_lattice_exponent
    {Γ : ConvexCone ℝ (Fin n → ℝ)} (hΓ : IsExponentCone Γ)
    (hne : (interior (Γ : Set (Fin n → ℝ))).Nonempty) :
    ∃ β ∈ coneMonoid Γ hΓ.zero_mem,
      (∀ i : Fin n, 0 < β i) ∧
      ∀ p : MvPolynomial (Fin n) ℂ, ∃ k : ℕ,
        monomial (k • β) (1 : ℂ) * p ∈ polyCone Γ hΓ.zero_mem := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  have hx₀_ge : ∀ i : Fin n, r / 2 ≤ x₀ i := by
    intro i
    have hmem_ball : x₀ - Pi.single i (r / 2) ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      have hnorm : ‖(Pi.single i (r / 2) : Fin n → ℝ)‖ ≤ r / 2 :=
        (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ by
          by_cases hji : j = i <;> simp [hji, abs_of_pos hr, (half_pos hr).le]
      linarith
    have hmem_pos : x₀ - Pi.single i (r / 2) ∈ positiveOrthant n :=
      hΓ.subset_positiveOrthant (interior_subset (hball hmem_ball))
    have hi := hmem_pos i
    simp only [Pi.sub_apply, Pi.single_eq_same] at hi
    linarith
  have hrat_ex : ∀ i : Fin n, ∃ q : ℚ, x₀ i - r / 2 < (q : ℝ) ∧ (q : ℝ) < x₀ i := fun i ↦
    exists_rat_btwn (sub_lt_self _ (half_pos hr))
  choose q hq_low hq_high using hrat_ex
  have hq_pos : ∀ i : Fin n, 0 < q i := fun i ↦
    Rat.cast_pos (K := ℝ).mp (by linarith [hx₀_ge i, hq_low i])
  have hq_ball : (fun i : Fin n ↦ (q i : ℝ)) ∈ Metric.ball x₀ r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [hq_low i, hq_high i]
  let D : ℕ := ∏ i : Fin n, (q i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (q i).den_pos
  let β : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm fun i ↦ (q i).num.toNat * (D / (q i).den)
  have hβ_vec : toRealVec β = (D : ℝ) • (fun i : Fin n ↦ (q i : ℝ)) := by
    ext i
    simp only [toRealVec_apply, β, Finsupp.equivFunOnFinite_symm_apply_apply,
      Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
    have hdiv : ((q i).den : ℝ) * ((D / (q i).den : ℕ) : ℝ) = (D : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel'
        (Finset.dvd_prod_of_mem (fun j ↦ (q j).den) (Finset.mem_univ i))
    have hnum : (((q i).num.toNat : ℕ) : ℝ) = ((q i).num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hq_pos i).le)
    have hden_ne : ((q i).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (q i).den_pos.ne'
    rw [hnum, Rat.cast_def, ← hdiv]
    field_simp [hden_ne]
  have hβ_pos : ∀ i : Fin n, 0 < β i := by
    intro i
    dsimp [β]
    refine Nat.mul_pos ?_ (Nat.div_pos (Nat.le_of_dvd hD_pos
      (Finset.dvd_prod_of_mem (fun j ↦ (q j).den) (Finset.mem_univ i))) (q i).den_pos)
    exact Int.lt_toNat.mpr (Rat.num_pos.mpr (hq_pos i))
  have hβ_mem : β ∈ coneMonoid Γ hΓ.zero_mem := by
    rw [mem_coneMonoid_iff, hβ_vec]
    exact Γ.smul_mem (Nat.cast_pos.mpr hD_pos) (interior_subset (hball hq_ball))
  have hβ_int : toRealVec β ∈ interior (Γ : Set (Fin n → ℝ)) := by
    rw [hβ_vec]
    have hsub_smul : (D : ℝ) • interior (Γ : Set (Fin n → ℝ)) ⊆ (Γ : Set (Fin n → ℝ)) := by
      rintro _ ⟨y, hy, rfl⟩
      exact Γ.smul_mem (Nat.cast_pos.mpr hD_pos) (interior_subset hy)
    have hopen_smul : IsOpen ((D : ℝ) • interior (Γ : Set (Fin n → ℝ))) :=
      (Homeomorph.smulOfNeZero (D : ℝ) (Nat.cast_ne_zero.mpr hD_pos.ne')).isOpenMap _
        isOpen_interior
    exact interior_maximal hsub_smul hopen_smul ⟨_, hball hq_ball, rfl⟩
  obtain ⟨r', hr', hball'⟩ := Metric.isOpen_iff.mp isOpen_interior (toRealVec β) hβ_int
  refine ⟨β, hβ_mem, hβ_pos, fun p ↦ ?_⟩
  let K_sup : ℕ := 1 + p.support.sup fun α ↦ Nat.ceil (‖toRealVec α‖ / r') + 1
  refine ⟨K_sup, ?_⟩
  rw [mem_polyCone_iff]
  intro γ hγ
  have hsupp_sub : (monomial (K_sup • β) (1 : ℂ) * p).support ⊆
      p.support.image (fun α ↦ K_sup • β + α) := by
    intro δ hδ
    obtain ⟨α₁, hα₁, α₂, hα₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hδ)
    have hα₁_eq : α₁ = K_sup • β := by
      rw [support_monomial] at hα₁
      split_ifs at hα₁
      · simp at hα₁
      · exact Finset.mem_singleton.mp hα₁
    subst hα₁_eq
    exact Finset.mem_image.mpr ⟨α₂, hα₂, rfl⟩
  obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp (hsupp_sub hγ)
  have hK_pos : (0 : ℝ) < (K_sup : ℝ) := by positivity
  have hlt_K : ‖toRealVec α‖ / r' < (K_sup : ℝ) := by
    have hle : ‖toRealVec α‖ / r' ≤ (Nat.ceil (‖toRealVec α‖ / r') : ℝ) := Nat.le_ceil _
    have hsup : Nat.ceil (‖toRealVec α‖ / r') + 1 ≤
        p.support.sup fun δ ↦ Nat.ceil (‖toRealVec δ‖ / r') + 1 :=
      Finset.le_sup (f := fun δ ↦ Nat.ceil (‖toRealVec δ‖ / r') + 1) hα
    have hsup_real : (Nat.ceil (‖toRealVec α‖ / r') : ℝ) + 1 ≤ (K_sup : ℝ) := by
      dsimp [K_sup]
      exact_mod_cast Nat.le_add_left _ 1 |>.trans' (by omega)
    linarith
  have hshift_ball : toRealVec β + (K_sup : ℝ)⁻¹ • toRealVec α ∈ Metric.ball (toRealVec β) r' := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    calc (K_sup : ℝ)⁻¹ * ‖toRealVec α‖
        = ‖toRealVec α‖ / (K_sup : ℝ) := by ring
      _ < r' := (div_lt_iff₀ hK_pos).mpr ((div_lt_iff₀ hr').mp hlt_K |>.trans_eq (mul_comm _ _))
  have heq_vec : toRealVec (K_sup • β + α) =
      (K_sup : ℝ) • (toRealVec β + (K_sup : ℝ)⁻¹ • toRealVec α) := by
    rw [toRealVec_add, toRealVec_nsmul, smul_add, smul_smul, mul_inv_cancel₀ hK_pos.ne', one_smul]
  rw [heq_vec]
  exact Γ.smul_mem hK_pos (interior_subset (hball' hshift_ball))

/-- **Theorem 6.3 (`\label{thm:rational}`, final assertion)**: If `Γ ⊆ ℝ₊ⁿ` is an exponent cone
with nonempty interior, then `ℛ_Γ(L) = ℛ(L)` for every subset `L ⊂ (ℂ*)ⁿ` (generalizing the
compactness hypothesis on `L`). -/
theorem algRationalHull_eq_rationalHull_of_torus
    {Γ : ConvexCone ℝ (Fin n → ℝ)} (hΓ : IsExponentCone Γ)
    (hne : (interior (Γ : Set (Fin n → ℝ))).Nonempty)
    {L : Set (Fin n → ℂ)}
    (hLtorus : ∀ z ∈ L, ∀ i : Fin n, z i ≠ 0) :
    algRationalHull (polyCone Γ hΓ.zero_mem) L = rationalHull L := by
  refine le_antisymm (fun w hw ↦ ?_) (rationalHull_subset_algRationalHull _ L)
  obtain ⟨β, hβ_mem, hβ_pos, hβ_shift⟩ := exists_interior_lattice_exponent hΓ hne
  have hw_torus : ∀ i : Fin n, w i ≠ 0 := by
    intro i hwi
    have hmonw : eval w (monomial β (1 : ℂ)) = 0 := by
      rw [eval_monomial, one_mul]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr (hβ_pos i).ne')
        (by simp [hwi, (hβ_pos i).ne'])
    obtain ⟨z, hzL, hzw⟩ :=
      (mem_algRationalHull_iff.mp hw) (monomial β (1 : ℂ)) (monomial_mem_polyCone hβ_mem 1)
    rw [hmonw] at hzw
    dsimp only at hzw
    rw [eval_monomial, one_mul] at hzw
    exact Finsupp.prod_ne_zero_iff.mpr (fun j _ ↦ pow_ne_zero (β j) (hLtorus z hzL j)) hzw
  by_contra hw_rat
  obtain ⟨p, hp_w, hp_L⟩ := notMem_rationalHull_iff.mp hw_rat
  obtain ⟨k, hk⟩ := hβ_shift p
  let p' : MvPolynomial (Fin n) ℂ := monomial (k • β) (1 : ℂ) * p
  have hp'_w : eval w p' = 0 := by
    simp [p', hp_w]
  have hp'_L : ∀ z ∈ L, eval z p' ≠ 0 := by
    intro z hzL
    simp only [p', map_mul, eval_monomial, one_mul, ne_eq, mul_eq_zero, not_or]
    exact ⟨Finsupp.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hLtorus z hzL j), hp_L z hzL⟩
  exact notMem_algRationalHull_iff.mpr ⟨p', hk, hp'_w, hp'_L⟩ hw

/-- **Theorem 6.3(c)**: If `K ⊂ (ℂ*)ⁿ` is a nonempty compact set with
`ℛ_Γ(K) = K`, then the rational Oka--Weil property holds on `K`. -/
theorem rational_oka_weil_of_torus
    {Γ : ConvexCone ℝ (Fin n → ℝ)} (hΓ : IsExponentCone Γ)
    {K : Set (Fin n → ℂ)} (hne : K.Nonempty) (hK : IsCompact K)
    (hrat : algRationalHull (polyCone Γ hΓ.zero_mem) K = K)
    (hKtorus : ∀ z ∈ K, ∀ i : Fin n, z i ≠ 0) :
    HasRationalOkaWeilProperty Γ hΓ.zero_mem K := by
  have hK_good : K ⊆ goodLocusCone Γ hΓ.zero_mem :=
    subset_goodLocus_of_isRationallyConvex hΓ hK hrat
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨β₀, hβ₀, _⟩ := mem_goodLocusCone_iff.mp (hK_good hz₀)
  have hint_ne : (interior (Γ : Set (Fin n → ℝ))).Nonempty :=
    nonempty_interior_of_nonempty_goodExponentsCone ⟨β₀, hβ₀⟩
  have hK_rat : IsRationallyConvex K := by
    change rationalHull K = K
    rw [← algRationalHull_eq_rationalHull_of_torus hΓ hint_ne hKtorus, hrat]
  obtain ⟨β, hβ_mem, _, hβ_shift⟩ := exists_interior_lattice_exponent hΓ hint_ne
  intro Ω f hΩ hKΩ hf ε hε
  obtain ⟨P, Q, hQ_ne, hPQ⟩ := oka_weil_rational hK hK_rat hΩ hKΩ hf hε
  obtain ⟨k₁, hk₁⟩ := hβ_shift P
  obtain ⟨k₂, hk₂⟩ := hβ_shift Q
  let k : ℕ := max k₁ k₂
  have hP_mem : monomial (k • β) (1 : ℂ) * P ∈ polyCone Γ hΓ.zero_mem := by
    have hsplit : monomial (k • β) (1 : ℂ) * P =
        monomial ((k - k₁) • β) (1 : ℂ) * (monomial (k₁ • β) (1 : ℂ) * P) := by
      rw [← mul_assoc, monomial_mul_monomial, mul_one, ← add_smul,
        Nat.sub_add_cancel (le_max_left k₁ k₂)]
    rw [hsplit]
    exact Subalgebra.mul_mem _
      (monomial_mem_polyCone ((coneMonoid Γ hΓ.zero_mem).nsmul_mem hβ_mem _) 1) hk₁
  have hQ_mem : monomial (k • β) (1 : ℂ) * Q ∈ polyCone Γ hΓ.zero_mem := by
    have hsplit : monomial (k • β) (1 : ℂ) * Q =
        monomial ((k - k₂) • β) (1 : ℂ) * (monomial (k₂ • β) (1 : ℂ) * Q) := by
      rw [← mul_assoc, monomial_mul_monomial, mul_one, ← add_smul,
        Nat.sub_add_cancel (le_max_right k₁ k₂)]
    rw [hsplit]
    exact Subalgebra.mul_mem _
      (monomial_mem_polyCone ((coneMonoid Γ hΓ.zero_mem).nsmul_mem hβ_mem _) 1) hk₂
  have hm_ne : ∀ z ∈ K, eval z (monomial (k • β) (1 : ℂ)) ≠ 0 := by
    intro z hz
    rw [eval_monomial, one_mul]
    exact Finsupp.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hKtorus z hz j)
  refine ⟨monomial (k • β) (1 : ℂ) * P, hP_mem, monomial (k • β) (1 : ℂ) * Q, hQ_mem,
    fun w hw ↦ by simp [hm_ne w hw, hQ_ne w hw], fun z hz ↦ ?_⟩
  simp only [map_mul]
  rw [mul_div_mul_left _ _ (hm_ne z hz)]
  exact hPQ z hz

/-- **Theorem 6.3 (`\label{thm:rational}`, Sparse Rational Oka--Weil Theorem)**: Let `Γ ⊆ ℝ₊ⁿ`
be a convex exponent cone and `K ⊂ ℂⁿ` a nonempty compact set with `ℛ_Γ(K) = K`. If (a) `Γ` is
rational polyhedral, or (b) `ℛ_{ℬ₀}(K)` is compact for some finitely generated monomial algebra
`ℬ₀ ⊆ 𝒫^Γ`, or (c) `K ⊂ (ℂ*)ⁿ`, then every function holomorphic in a neighbourhood of `K` is a
uniform limit on `K` of quotients `p / q` with `p, q ∈ 𝒫^Γ` and `q` nonvanishing on `K`. -/
theorem rational_oka_weil_cases
    {Γ : ConvexCone ℝ (Fin n → ℝ)} (hΓ : IsExponentCone Γ)
    {K : Set (Fin n → ℂ)} (hne : K.Nonempty) (hK : IsCompact K)
    (hrat : algRationalHull (polyCone Γ hΓ.zero_mem) K = K)
    (hcase : IsRationalPolyhedralCone Γ ∨
      (∃ B₀ ≤ polyCone Γ hΓ.zero_mem,
        IsFGMonomialAlgebra B₀ ∧ IsCompact (algRationalHull B₀ K)) ∨
      (∀ z ∈ K, ∀ i : Fin n, z i ≠ 0)) :
    HasRationalOkaWeilProperty Γ hΓ.zero_mem K := by
  rcases hcase with hpoly | ⟨B₀, hB₀_le, hB₀_fg, hR₀_cpt⟩ | htorus
  · exact rational_polyhedral_oka_weil_rat hΓ hpoly hK hrat
  · exact rational_oka_weil_of_fg_compact_rationalHull hΓ hK hrat hB₀_le hB₀_fg hR₀_cpt
  · exact rational_oka_weil_of_torus hΓ hne hK hrat htorus

end RationalOkaWeil

/-! ### Example 6.4: The Circle in the Triangle Cone -/

section CircleExample

/-- The circle `K = {(2, z₂) ∈ ℂ² : |z₂| = 1}` in `ℂ²`. -/
def circleInTriangleSet : Set (Fin 2 → ℂ) :=
  {z | z 0 = 2 ∧ ‖z 1‖ = 1}

@[simp]
theorem mem_circleInTriangleSet_iff {z : Fin 2 → ℂ} :
    z ∈ circleInTriangleSet ↔ z 0 = 2 ∧ ‖z 1‖ = 1 :=
  Iff.rfl

/-- `circleInTriangleSet = {(2, z₂) : |z₂| = 1}` is compact in `ℂ²`. -/
theorem isCompact_circleInTriangleSet : IsCompact circleInTriangleSet := by
  have hclosed : IsClosed circleInTriangleSet :=
    (isClosed_eq (continuous_apply 0) continuous_const).inter
      (isClosed_eq (continuous_apply 1).norm continuous_const)
  have hbdd : Bornology.IsBounded circleInTriangleSet := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℂ)) (r := 2)).subset fun z hz ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i
    · simp [hz.1]
    · simp [hz.2]
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- **Example 6.4 (`\label{ex:circle}`, monomial image)**: Under `π(z) = (z₁, z₁ z₂)`,
`K = {(2, z₂) : |z₂| = 1}` maps onto the circle `{w ∈ ℂ² : w₁ = 2, |w₂| = 2}` in the line
`{w₁ = 2}`. -/
theorem image_circleInTriangleSet_eq :
    monomialMap ![Finsupp.single (0 : Fin 2) 1,
        Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1] '' circleInTriangleSet =
      {w : Fin 2 → ℂ | w 0 = 2 ∧ ‖w 1‖ = 2} := by
  ext w
  simp only [Set.mem_image, mem_circleInTriangleSet_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨z, ⟨hz0, hz1⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · simp [monomialMap_apply, eval_monomial, hz0]
    · simp [monomialMap_apply, eval_monomial, hz0, hz1]
  · rintro ⟨hw0, hw1⟩
    refine ⟨![(2 : ℂ), w 1 / 2], ⟨rfl, ?_⟩, ?_⟩
    · change ‖w 1 / 2‖ = 1
      rw [norm_div, Complex.norm_ofNat, hw1]
      norm_num
    · ext i
      fin_cases i
      · simp [monomialMap_apply, eval_monomial, hw0]
      · simp [monomialMap_apply, eval_monomial]
        ring

private lemma exists_poly_eval_eq_pair_triangle {b : MvPolynomial (Fin 2) ℂ}
    (hb : b ∈ polyCone (coneOfSet triangleSet) zero_mem_coneOfSet_triangleSet) :
    ∃ P : MvPolynomial (Fin 2) ℂ, ∀ w : Fin 2 → ℂ, eval w b = eval ![w 0, w 0 * w 1] P := by
  rw [polyCone_coneOfSet_triangleSet_eq] at hb
  induction hb using Algebra.adjoin_induction with
  | mem p hp =>
    rcases hp with rfl | rfl
    · exact ⟨X 0, fun w ↦ by simp⟩
    · exact ⟨X 1, fun w ↦ by simp⟩
  | algebraMap r => exact ⟨C r, fun w ↦ by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨Px, hPx⟩ := ihx
    obtain ⟨Py, hPy⟩ := ihy
    exact ⟨Px + Py, fun w ↦ by simp [hPx w, hPy w]⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨Px, hPx⟩ := ihx
    obtain ⟨Py, hPy⟩ := ihy
    exact ⟨Px * Py, fun w ↦ by simp [hPx w, hPy w]⟩

/-- **Example 6.4**: For `S = conv{0, e₁, e₁ + e₂}` and
`K = {(2, z₂) : |z₂| = 1}`, the sparse polynomial hull is `\widehat{K}^S = {(2, z₂) : |z₂| ≤ 1}`. -/
theorem algHull_circleInTriangleSet_eq :
    algHull (polyCone (coneOfSet triangleSet) zero_mem_coneOfSet_triangleSet) circleInTriangleSet =
      {z : Fin 2 → ℂ | z 0 = 2 ∧ ‖z 1‖ ≤ 1} := by
  ext z
  rw [mem_algHull_iff, mem_ofPred_eq]
  constructor
  · intro hz
    have hX0 : X (0 : Fin 2) - C (2 : ℂ) ∈
        polyCone (coneOfSet triangleSet) zero_mem_coneOfSet_triangleSet := by
      refine Subalgebra.sub_mem _ ?_ (Subalgebra.algebraMap_mem _ _)
      rw [polyCone_coneOfSet_triangleSet_eq]
      exact Algebra.subset_adjoin (by simp)
    have hX01 : X (0 : Fin 2) * X (1 : Fin 2) ∈
        polyCone (coneOfSet triangleSet) zero_mem_coneOfSet_triangleSet := by
      rw [polyCone_coneOfSet_triangleSet_eq]
      exact Algebra.subset_adjoin (by simp)
    have hz0_norm : ‖z 0 - 2‖ ≤ 0 := by
      simpa using hz (X 0 - C 2) hX0 0 fun w hw ↦ by simp [hw.1]
    have hz0 : z 0 = 2 := sub_eq_zero.mp (norm_le_zero_iff.mp hz0_norm)
    have hz01 : ‖z 0 * z 1‖ ≤ 2 := by
      simpa using hz (X 0 * X 1) hX01 2 fun w hw ↦ by simp [hw.1, hw.2]
    rw [hz0, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at hz01
    exact ⟨hz0, by linarith⟩
  · rintro ⟨hz0, hz1⟩ b hb c hc
    obtain ⟨P, hP⟩ := exists_poly_eval_eq_pair_triangle hb
    let g_holo : ℂ → ℂ := fun u ↦ eval ![(2 : ℂ), 2 * u] P
    have hdiff : Differentiable ℂ g_holo := by
      refine (differentiable_eval_mvPolynomial P).comp (differentiable_pi.mpr fun i ↦ ?_)
      fin_cases i
      · exact differentiable_const _
      · exact (differentiable_const _).mul differentiable_id
    have hfront : ∀ ζ ∈ frontier (Metric.ball (0 : ℂ) 1), ‖g_holo ζ‖ ≤ c := by
      intro ζ hζ
      rw [frontier_ball (0 : ℂ) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hζ
      have hw : ![(2 : ℂ), ζ] ∈ circleInTriangleSet := ⟨rfl, by simpa using hζ⟩
      have heq : g_holo ζ = eval ![(2 : ℂ), ζ] b := by
        rw [hP ![(2 : ℂ), ζ]]
        rfl
      rw [heq]
      exact hc ![(2 : ℂ), ζ] hw
    have hz1_cl : z 1 ∈ closure (Metric.ball (0 : ℂ) 1) := by
      rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right]
      exact hz1
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
      (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)) hdiff.diffContOnCl hfront hz1_cl
    have hgz1 : g_holo (z 1) = eval z b := by
      have hz_vec : ![z 0, z 1] = z := by
        ext i
        fin_cases i <;> rfl
      rw [hP z, ← hz_vec]
      simp [g_holo, hz0]
    rwa [hgz1] at hmax

/-- **Example 6.4**: The circle `K = {(2, z₂) : |z₂| = 1}` is
`S`-rationally convex: `\mathcal{R}_S(K) = K`. -/
theorem algRationalHull_circleInTriangleSet_eq :
    algRationalHull (polyCone (coneOfSet triangleSet) zero_mem_coneOfSet_triangleSet)
      circleInTriangleSet = circleInTriangleSet := by
  refine le_antisymm (fun z hz ↦ ?_) (subset_algRationalHull _ circleInTriangleSet)
  rw [mem_algRationalHull_iff] at hz
  have hX0 : X (0 : Fin 2) ∈
      polyCone (coneOfSet triangleSet) zero_mem_coneOfSet_triangleSet := by
    rw [polyCone_coneOfSet_triangleSet_eq]
    exact Algebra.subset_adjoin (by simp)
  have hX01 : X (0 : Fin 2) * X (1 : Fin 2) ∈
      polyCone (coneOfSet triangleSet) zero_mem_coneOfSet_triangleSet := by
    rw [polyCone_coneOfSet_triangleSet_eq]
    exact Algebra.subset_adjoin (by simp)
  obtain ⟨w₀, hw₀, hw₀z⟩ := hz (X 0) hX0
  simp only [eval_X] at hw₀z
  have hz0 : z 0 = 2 := hw₀z.symm.trans hw₀.1
  obtain ⟨w₁, hw₁, hw₁z⟩ := hz (X 0 * X 1) hX01
  simp only [map_mul, eval_X, hz0, hw₁.1] at hw₁z
  have hnorm : ‖(2 : ℂ) * w₁ 1‖ = ‖(2 : ℂ) * z 1‖ := congr_arg norm hw₁z
  simp only [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, hw₁.2, mul_one] at hnorm
  exact ⟨hz0, by linarith⟩

/-- **Example 6.4**: On `K = {(2, z₂) : |z₂| = 1}`, the holomorphic function
`1 / z₂` equals the admissible `𝒫^S`-quotient `z₁ / (z₁ z₂)`. -/
theorem inv_secondCoord_eq_quotient_on_circleInTriangleSet :
    (∀ w ∈ circleInTriangleSet, eval w (X (0 : Fin 2) * X (1 : Fin 2)) ≠ 0) ∧
    ∀ z ∈ circleInTriangleSet,
      (z 1)⁻¹ = eval z (X (0 : Fin 2)) / eval z (X (0 : Fin 2) * X (1 : Fin 2)) := by
  refine ⟨fun w hw ↦ ?_, fun z hz ↦ ?_⟩
  · simp only [map_mul, eval_X, hw.1, ne_eq, mul_eq_zero, OfNat.ofNat_ne_zero, false_or]
    exact norm_ne_zero_iff.mp (by linarith [hw.2])
  · simp only [map_mul, eval_X, hz.1]
    rw [eq_div_iff (mul_ne_zero two_ne_zero (norm_ne_zero_iff.mp (by linarith [hz.2])))]
    have hz1_ne : z 1 ≠ 0 := norm_ne_zero_iff.mp (by linarith [hz.2])
    calc (z 1)⁻¹ * ((2 : ℂ) * z 1) = (2 : ℂ) * ((z 1)⁻¹ * z 1) := by ring
      _ = 2 := by rw [inv_mul_cancel₀ hz1_ne, mul_one]

/-- **Example 6.4**: The function `1 / z₂` cannot be uniformly approximated
on `K = {(2, z₂) : |z₂| = 1}` by elements of `𝒫^S` (by the maximum modulus principle on the disc
`\widehat{K}^S`). -/
theorem not_polyApprox_inv_secondCoord_on_circleInTriangleSet :
    ¬ ∀ ε : ℝ, 0 < ε →
      ∃ p ∈ polyCone (coneOfSet triangleSet) zero_mem_coneOfSet_triangleSet,
        ∀ z ∈ circleInTriangleSet, ‖eval z p - (z 1)⁻¹‖ < ε := by
  intro happ
  obtain ⟨p, _, hp⟩ := happ (1 / 2) (by norm_num)
  let g : ℂ → ℂ := fun u ↦ u * eval ![(2 : ℂ), u] p - 1
  have hdiff : Differentiable ℂ g := by
    have heval_diff : Differentiable ℂ fun u : ℂ ↦ eval ![(2 : ℂ), u] p := by
      refine (differentiable_eval_mvPolynomial p).comp (differentiable_pi.mpr fun i ↦ ?_)
      fin_cases i
      · exact differentiable_const _
      · exact differentiable_id
    exact (differentiable_id.mul heval_diff).sub (differentiable_const 1)
  have hfront : ∀ ζ ∈ frontier (Metric.ball (0 : ℂ) 1), ‖g ζ‖ ≤ 1 / 2 := by
    intro ζ hζ
    rw [frontier_ball (0 : ℂ) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hζ
    have hζ_ne : ζ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hw : ![(2 : ℂ), ζ] ∈ circleInTriangleSet := ⟨rfl, by simpa using hζ⟩
    have hlt : ‖eval ![(2 : ℂ), ζ] p - ζ⁻¹‖ < 1 / 2 := by
      simpa using hp ![(2 : ℂ), ζ] hw
    have hg_eq : g ζ = ζ * (eval ![(2 : ℂ), ζ] p - ζ⁻¹) := by
      dsimp [g]
      rw [mul_sub, mul_inv_cancel₀ hζ_ne]
    rw [hg_eq, norm_mul, hζ, one_mul]
    exact hlt.le
  have h0_cl : (0 : ℂ) ∈ closure (Metric.ball (0 : ℂ) 1) :=
    subset_closure (Metric.mem_ball_self zero_lt_one)
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
    (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)) hdiff.diffContOnCl hfront h0_cl
  simp [g] at hmax
  linarith

/-- **Example 6.4 (`\label{ex:circle}`, hypersurface at `(2, 0)`)**: The point `(2, 0)` lies on
`{z₁ z₂ = 0}`, which belongs to `𝒫^S` and is disjoint from `K = {(2, z₂) : |z₂| = 1}`. -/
theorem two_zero_mem_zeroSet_prod_disjoint :
    X (0 : Fin 2) * X (1 : Fin 2) ∈
      polyCone (coneOfSet triangleSet) zero_mem_coneOfSet_triangleSet ∧
    eval ![(2 : ℂ), 0] (X (0 : Fin 2) * X (1 : Fin 2)) = 0 ∧
    Disjoint {z : Fin 2 → ℂ | eval z (X (0 : Fin 2) * X (1 : Fin 2)) = 0} circleInTriangleSet := by
  refine ⟨?_, by simp, Set.disjoint_left.mpr fun z hz0 hzK ↦ ?_⟩
  · rw [polyCone_coneOfSet_triangleSet_eq]
    exact Algebra.subset_adjoin (by simp)
  · simp only [mem_ofPred_eq, map_mul, eval_X, hzK.1, mul_eq_zero,
      OfNat.ofNat_ne_zero, false_or] at hz0
    have hnorm := hzK.2
    simp [hz0] at hnorm

/-- **Example 6.4 (`\label{ex:circle}`, no escaping family from `(2, 0)`)**: By Theorem 6.1, no
continuous escaping family in `𝒫^S` starts at `(2, 0)` while avoiding
`K = {(2, z₂) : |z₂| = 1}`. -/
theorem not_exists_escaping_polyFamily_circleInTriangleSet_at_two_zero :
    ¬ ∃ p : ℝ → MvPolynomial (Fin 2) ℂ,
      (∀ t ≥ 0, p t ∈ polyCone (coneOfSet triangleSet) zero_mem_coneOfSet_triangleSet) ∧
      IsContinuousPolyFamily p ∧
      eval ![(2 : ℂ), 0] (p 0) = 0 ∧
      (∀ t ≥ 0, ∀ w ∈ circleInTriangleSet, eval w (p t) ≠ 0) ∧
      IsEscapingHypersurfaceFamily p := by
  let B := polyCone (coneOfSet triangleSet) zero_mem_coneOfSet_triangleSet
  let g : Fin 2 → (Fin 2 →₀ ℕ) :=
    ![Finsupp.single 0 1, Finsupp.single 0 1 + Finsupp.single 1 1]
  have hB_fg : IsFGMonomialAlgebra B := by
    refine ⟨2, g, ?_⟩
    dsimp only [B]
    rw [polyCone_coneOfSet_triangleSet_eq]
    congr 1
    ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two, g]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl (by simp [X])
      · exact Or.inr (by simp [X, monomial_mul_monomial])
    · rintro (rfl | rfl)
      · exact Or.inl (by simp [X])
      · exact Or.inr (by simp [X, monomial_mul_monomial])
  have hH_cpt : IsCompact (algHull B circleInTriangleSet) := by
    rw [algHull_circleInTriangleSet_eq]
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_eq (continuous_apply 0) continuous_const).inter
        (isClosed_le (continuous_apply 1).norm continuous_const)) ?_
    refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℂ)) (r := 2)).subset fun z hz ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    fin_cases i
    · simp [hz.1]
    · exact hz.2.trans (by norm_num)
  have h20_mem : ![(2 : ℂ), 0] ∈ algHull B circleInTriangleSet := by
    rw [algHull_circleInTriangleSet_eq]
    exact ⟨rfl, by simp⟩
  intro hex
  have hnot := (sparse_oka_stolzenberg isExponentCone_coneOfSet_triangleSet
    isCompact_circleInTriangleSet ⟨B, hB_fg, le_rfl, hH_cpt⟩ ![(2 : ℂ), 0]).mpr hex
  exact hnot h20_mem

/-- **Example 6.4 (`\label{ex:circle}`, unit torus)**: For the triangle cone `Γ_S`,
`\mathcal{R}_S(\mathbb{T}^2) = \mathcal{R}(\mathbb{T}^2) = \mathbb{T}^2`. -/
theorem algRationalHull_triangleSet_unitTorus_eq :
    algRationalHull (polyCone (coneOfSet triangleSet) zero_mem_coneOfSet_triangleSet) unitTorus2 =
      rationalHull unitTorus2 ∧
    rationalHull unitTorus2 = unitTorus2 := by
  have hint_ne :
      (interior ((coneOfSet triangleSet : ConvexCone ℝ (Fin 2 → ℝ)) :
        Set (Fin 2 → ℝ))).Nonempty := by
    refine nonempty_interior_of_nonempty_goodExponentsCone
      (h0 := zero_mem_coneOfSet_triangleSet) ⟨Finsupp.single 0 1, ?_⟩
    rw [mem_goodExponentsCone_triangleSet_iff]
    simp
  have hT2_torus : ∀ z ∈ unitTorus2, ∀ i : Fin 2, z i ≠ 0 :=
    fun z hz i ↦ norm_ne_zero_iff.mp (by linarith [hz i])
  refine ⟨algRationalHull_eq_rationalHull_of_torus isExponentCone_coneOfSet_triangleSet
    hint_ne hT2_torus, ?_⟩
  refine le_antisymm (fun z hz ↦ ?_) (subset_algRationalHull ⊤ unitTorus2)
  intro j
  obtain ⟨w, hw, hwz⟩ := (mem_rationalHull_iff.mp hz) (X j)
  simp only [eval_X] at hwz
  rw [← hwz]
  exact hw j

end CircleExample

end Papers.arxiv_2610_21181
