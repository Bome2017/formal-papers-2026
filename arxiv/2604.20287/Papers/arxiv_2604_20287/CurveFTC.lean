module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucia Scardia, Edoardo Giovanni Tolotti,
   "Read--Shockley formula for a general Bravais lattice in two dimensions", arXiv:2604.20287,
   https://arxiv.org/abs/2604.20287. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Papers.arxiv_2604_20287.Interpolation

import Mathlib.Analysis.BoundedVariation

/-!
# One-Dimensional Piecewise-Lipschitz Fundamental Theorem of Calculus Along Curves

This module provides vector interval-integral evaluation lemmas and a one-dimensional
piecewise-Lipschitz Fundamental Theorem of Calculus along planar Lipschitz curves for piecewise
affine potentials `u` with constant gradients `\beta` on finite closed covers, used in the
verification of `(H1)` and `(H2)` in Scardia and Tolotti (`arXiv:2604.20287`, Section 2.3).

## Main declarations

* `mkVec_eq_smul_add`, `intervalIntegrable_mkVec`, `intervalIntegral_mkVec`: componentwise
  interval integral helpers for `EuclideanSpace ℝ (Fin 2)`.
* `lipschitzOnWith_Icc_of_finite_closed_cover`: pasting `K`-Lipschitz bounds across finite closed
  covers of `[a, b]`.
* `countable_not_accPt`, `deriv_eq_of_eqOn_accPt`: countability of isolated points in `ℝ` and
  derivative comparison at accumulation points.
* `intervalIntegrable_matMulVec_deriv_of_finite_closed_cover`,
  `intervalIntegral_matMulVec_deriv_eq_sub_of_finite_closed_cover`: Lipschitz curve FTC for
  piecewise affine potentials on finite closed covers.

## Source correspondence

* `main.tex`, Section 1.1 (Eq. (1)) and Section 2.3.
-/

@[expose] public section

namespace Papers.arxiv_2604_20287

open Filter MeasureTheory Set
open scoped Matrix Topology NNReal

/-! ### Vector interval integral helpers -/

/-- Decomposition of `mkVec a b` in the standard basis `{e₁, e₂}`. -/
theorem mkVec_eq_smul_add (a b : ℝ) : mkVec a b = a • e₁ + b • e₂ := by
  ext <;> simp

/-- Componentwise interval integrability into `EuclideanSpace ℝ (Fin 2)`. -/
theorem intervalIntegrable_mkVec {f₀ f₁ : ℝ → ℝ} {a b : ℝ}
    (hf₀ : IntervalIntegrable f₀ volume a b) (hf₁ : IntervalIntegrable f₁ volume a b) :
    IntervalIntegrable (fun s ↦ mkVec (f₀ s) (f₁ s)) volume a b := by
  have heq : (fun s ↦ mkVec (f₀ s) (f₁ s)) = fun s ↦ f₀ s • e₁ + f₁ s • e₂ :=
    funext fun s ↦ mkVec_eq_smul_add (f₀ s) (f₁ s)
  rw [heq]
  exact (hf₀.smul_continuousOn continuousOn_const).add (hf₁.smul_continuousOn continuousOn_const)

/-- Componentwise interval integral formula for `mkVec`. -/
theorem intervalIntegral_mkVec {f₀ f₁ : ℝ → ℝ} {a b : ℝ}
    (hf₀ : IntervalIntegrable f₀ volume a b) (hf₁ : IntervalIntegrable f₁ volume a b) :
    (∫ s in a..b, mkVec (f₀ s) (f₁ s)) =
      mkVec (∫ s in a..b, f₀ s) (∫ s in a..b, f₁ s) := by
  have heq : (fun s ↦ mkVec (f₀ s) (f₁ s)) = fun s ↦ f₀ s • e₁ + f₁ s • e₂ :=
    funext fun s ↦ mkVec_eq_smul_add (f₀ s) (f₁ s)
  rw [heq, intervalIntegral.integral_add (hf₀.smul_continuousOn continuousOn_const)
      (hf₁.smul_continuousOn continuousOn_const),
    intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const, mkVec_eq_smul_add]

/-! ### 1D piecewise-Lipschitz FTC engine -/

private lemma dist_le_of_finite_closed_cover_aux {ι E : Type*} [PseudoMetricSpace E]
    {P : ι → Set ℝ} {h : ℝ → E} {K : NNReal} :
    ∀ (n : ℕ) (s : Finset ι), s.card ≤ n →
      ∀ {x y : ℝ}, x ≤ y → Icc x y ⊆ ⋃ j ∈ s, P j →
        (∀ j ∈ s, IsClosed (P j)) →
        (∀ j ∈ s, ∀ u ∈ P j, ∀ v ∈ P j, u ∈ Icc x y → v ∈ Icc x y →
          dist (h u) (h v) ≤ (K : ℝ) * dist u v) →
        dist (h x) (h y) ≤ (K : ℝ) * dist x y := by
  classical
  intro n
  induction n with
  | zero =>
    intro s hs x y hxy hcov _ _
    have hse : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    have hx := hcov ⟨le_rfl, hxy⟩
    simp [hse] at hx
  | succ m ih =>
    intro s hs x y hxy hcov hcl hlip
    have hx_mem := hcov ⟨le_rfl, hxy⟩
    simp only [mem_iUnion, exists_prop] at hx_mem
    rcases hx_mem with ⟨j₀, hj₀, hxj₀⟩
    let S₀ : Set ℝ := P j₀ ∩ Icc x y
    have hS₀_nonempty : S₀.Nonempty := ⟨x, hxj₀, le_rfl, hxy⟩
    have hS₀_bdd : BddAbove S₀ := ⟨y, fun _ ht ↦ ht.2.2⟩
    have hS₀_closed : IsClosed S₀ := (hcl j₀ hj₀).inter isClosed_Icc
    let c := sSup S₀
    have hc_mem : c ∈ S₀ := by
      rw [← hS₀_closed.closure_eq]
      exact csSup_mem_closure hS₀_nonempty hS₀_bdd
    have hdist_xc : dist (h x) (h c) ≤ (K : ℝ) * dist x c :=
      hlip j₀ hj₀ x hxj₀ c hc_mem.1 ⟨le_rfl, hxy⟩ hc_mem.2
    rcases eq_or_lt_of_le hc_mem.2.2 with hcy_eq | hcy_lt
    · simpa [hcy_eq] using hdist_xc
    · let s' := s.erase j₀
      have hs'_card : s'.card ≤ m := by
        have hlt : s'.card < s.card := Finset.card_erase_lt_of_mem hj₀
        omega
      have hIoc_sub : Ioc c y ⊆ ⋃ j ∈ s', P j := by
        intro t ⟨hct, hty⟩
        have ht_xy : t ∈ Icc x y := ⟨le_trans hc_mem.2.1 (le_of_lt hct), hty⟩
        have ht_cov := hcov ht_xy
        simp only [mem_iUnion, exists_prop] at ht_cov ⊢
        rcases ht_cov with ⟨j, hj, htj⟩
        have hj_ne : j ≠ j₀ := by
          rintro rfl
          have ht_le_c : t ≤ c := le_csSup hS₀_bdd ⟨htj, ht_xy⟩
          linarith
        exact ⟨j, Finset.mem_erase.mpr ⟨hj_ne, hj⟩, htj⟩
      have hU_closed : IsClosed (⋃ j ∈ s', P j) :=
        (Finset.finite_toSet s').isClosed_biUnion fun j hj ↦
          hcl j (Finset.mem_of_mem_erase hj)
      have hIcc_sub : Icc c y ⊆ ⋃ j ∈ s', P j := by
        rw [← closure_Ioc (ne_of_lt hcy_lt)]
        exact closure_minimal hIoc_sub hU_closed
      have hdist_cy : dist (h c) (h y) ≤ (K : ℝ) * dist c y :=
        ih s' hs'_card hc_mem.2.2 hIcc_sub
          (fun j hj ↦ hcl j (Finset.mem_of_mem_erase hj))
          (fun j hj u hu v hv huI hvI ↦ hlip j (Finset.mem_of_mem_erase hj) u hu v hv
            ⟨le_trans hc_mem.2.1 huI.1, huI.2⟩ ⟨le_trans hc_mem.2.1 hvI.1, hvI.2⟩)
      have hd_xc : dist x c = c - x := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hc_mem.2.1])]; ring
      have hd_cy : dist c y = y - c := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hc_mem.2.2])]; ring
      have hd_xy : dist x y = y - x := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith)]; ring
      calc
        dist (h x) (h y) ≤ dist (h x) (h c) + dist (h c) (h y) := dist_triangle _ _ _
        _ ≤ (K : ℝ) * dist x c + (K : ℝ) * dist c y := add_le_add hdist_xc hdist_cy
        _ = (K : ℝ) * dist x y := by rw [hd_xc, hd_cy, hd_xy]; ring

/-- If a closed interval `[a, b]` is covered by finitely many closed sets on each of which `h` is
`K`-Lipschitz, then `h` is `K`-Lipschitz on `[a, b]`. -/
theorem lipschitzOnWith_Icc_of_finite_closed_cover {ι E : Type*} [PseudoMetricSpace E]
    {a b : ℝ} {s : Finset ι} {P : ι → Set ℝ} {h : ℝ → E} {K : NNReal}
    (hcover : Icc a b ⊆ ⋃ j ∈ s, P j)
    (hclosed : ∀ j ∈ s, IsClosed (P j))
    (hlip : ∀ j ∈ s, ∀ x ∈ P j, ∀ y ∈ P j, x ∈ Icc a b → y ∈ Icc a b →
      dist (h x) (h y) ≤ (K : ℝ) * dist x y) :
    LipschitzOnWith K h (Icc a b) := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · exact dist_le_of_finite_closed_cover_aux s.card s le_rfl hxy
      (Subset.trans (Icc_subset_Icc hx.1 hy.2) hcover) hclosed
      (fun j hj u hu v hv huI hvI ↦ hlip j hj u hu v hv
        (Icc_subset_Icc hx.1 hy.2 huI) (Icc_subset_Icc hx.1 hy.2 hvI))
  · rw [dist_comm (h x), dist_comm x]
    exact dist_le_of_finite_closed_cover_aux s.card s le_rfl hyx
      (Subset.trans (Icc_subset_Icc hy.1 hx.2) hcover) hclosed
      (fun j hj u hu v hv huI hvI ↦ hlip j hj u hu v hv
        (Icc_subset_Icc hy.1 hx.2 huI) (Icc_subset_Icc hy.1 hx.2 hvI))

/-- The set of isolated points of any subset `E ⊆ ℝ` is countable. -/
theorem countable_not_accPt (E : Set ℝ) :
    {t ∈ E | ¬ AccPt t (𝓟 E)}.Countable := by
  classical
  let S := {t ∈ E | ¬ AccPt t (𝓟 E)}
  have hex : ∀ t : S, ∃ pq : ℚ × ℚ, (pq.1 : ℝ) < t.1 ∧ (t.1 : ℝ) < pq.2 ∧
      Ioo (pq.1 : ℝ) (pq.2 : ℝ) ∩ E ⊆ {t.1} := by
    intro ⟨t, htE, hnot⟩
    rw [accPt_principal_iff_nhdsWithin, Filter.not_neBot] at hnot
    have hempty : ∅ ∈ 𝓝[E \ {t}] t := Filter.empty_mem_iff_bot.mpr hnot
    rw [mem_nhdsWithin] at hempty
    rcases hempty with ⟨U, hUopen, htU, hUdisj⟩
    rcases Metric.isOpen_iff.mp hUopen t htU with ⟨ε, hε, hball⟩
    rcases exists_rat_btwn (show t - ε < t by linarith) with ⟨p, hpa, hpb⟩
    rcases exists_rat_btwn (show t < t + ε by linarith) with ⟨q, hqa, hqb⟩
    refine ⟨(p, q), hpb, hqa, ?_⟩
    intro u ⟨⟨hpu, huq⟩, huE⟩
    by_contra hne
    have hdist : dist u t < ε := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    exact hUdisj ⟨hball hdist, huE, hne⟩
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro t₁ t₂ hfeq
    have h₁ := hf t₁
    have h₂ := hf t₂
    rw [hfeq] at h₁
    exact Subtype.ext (h₂.2.2 ⟨⟨h₁.1, h₁.2.1⟩, t₁.2.1⟩)
  exact Set.countable_coe_iff.mp (Function.Injective.countable hinj)

/-- Two differentiable real functions agreeing on a set `E` have equal derivatives at every
accumulation point `t ∈ E` of `E`. -/
theorem deriv_eq_of_eqOn_accPt {f g : ℝ → ℝ} {E : Set ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t)
    (heq : Set.EqOn f g E) (ht : t ∈ E) (hacc : AccPt t (𝓟 E)) :
    deriv f t = deriv g t := by
  have : (𝓝[E \ {t}] t).NeBot := accPt_principal_iff_nhdsWithin.mp hacc
  have hle : 𝓝[E \ {t}] t ≤ 𝓝[≠] t := nhdsWithin_mono t (fun _ hx ↦ hx.2)
  have htf : Tendsto (slope f t) (𝓝[E \ {t}] t) (𝓝 (deriv f t)) :=
    (hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt).mono_left hle
  have htg : Tendsto (slope g t) (𝓝[E \ {t}] t) (𝓝 (deriv g t)) :=
    (hasDerivAt_iff_tendsto_slope.mp hg.hasDerivAt).mono_left hle
  have htg' : Tendsto (slope f t) (𝓝[E \ {t}] t) (𝓝 (deriv g t)) := by
    refine htg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [slope_def_field, heq hs.1, heq ht]
  exact tendsto_nhds_unique htf htg'

private lemma hasDerivAt_euclidean_coord {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hγ : DifferentiableAt ℝ γ t) (r : Fin 2) :
    HasDerivAt (fun s ↦ γ s r) (deriv γ t r) t := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj r
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 := (L.continuous.tendsto (deriv γ t)).comp (hasDerivAt_iff_tendsto_slope.mp hγ.hasDerivAt)
  refine h1.congr fun s ↦ ?_
  simp [L, slope_def_field, slope_def_module, div_eq_inv_mul]

private lemma intervalIntegrable_and_integral_matMulVec_deriv_aux
    {ι : Type*} {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {Kγ : NNReal}
    (hγ : LipschitzWith Kγ γ) {a b : ℝ} (hab : a ≤ b)
    {s : Finset ι} {P : ι → Set (EuclideanSpace ℝ (Fin 2))}
    {A : ι → Matrix (Fin 2) (Fin 2) ℝ} {c : ι → EuclideanSpace ℝ (Fin 2)}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {β : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hclosed : ∀ j ∈ s, IsClosed (P j))
    (haff : ∀ j ∈ s, ∀ t ∈ Icc a b, γ t ∈ P j → u (γ t) = matMulVec (A j) (γ t) + c j)
    (hcover : ∀ t ∈ Icc a b, ∃ j ∈ s, γ t ∈ P j ∧ β (γ t) = A j) :
    IntervalIntegrable
        (fun t ↦ mkVec
          (β (γ t) 0 0 * deriv γ t 0 + β (γ t) 0 1 * deriv γ t 1)
          (β (γ t) 1 0 * deriv γ t 0 + β (γ t) 1 1 * deriv γ t 1))
        volume a b ∧
      (∫ t in a..b,
        mkVec
          (β (γ t) 0 0 * deriv γ t 0 + β (γ t) 0 1 * deriv γ t 1)
          (β (γ t) 1 0 * deriv γ t 0 + β (γ t) 1 1 * deriv γ t 1)) =
        u (γ b) - u (γ a) := by
  classical
  let E : ι → Set ℝ := fun j ↦ γ ⁻¹' P j ∩ Icc a b
  have hE_closed : ∀ j ∈ s, IsClosed (E j) := fun j hj ↦
    ((hclosed j hj).preimage hγ.continuous).inter isClosed_Icc
  have hE_cover : Icc a b ⊆ ⋃ j ∈ s, E j := fun t ht ↦ by
    rcases hcover t ht with ⟨j, hj, hγP, _⟩
    exact mem_biUnion hj ⟨hγP, ht⟩
  have hbad_ae : ∀ᵐ t ∂volume, ∀ j ∈ s, t ∈ E j → AccPt t (𝓟 (E j)) := by
    rw [ae_iff]
    refine measure_mono_null (t := ⋃ j ∈ s, {t ∈ E j | ¬ AccPt t (𝓟 (E j))}) ?_ ?_
    · intro t ht
      push Not at ht
      rcases ht with ⟨j, hj, htE, hnot⟩
      exact mem_biUnion hj ⟨htE, hnot⟩
    · exact (measure_biUnion_null_iff (Finset.countable_toSet s)).mpr fun j _ ↦
        (countable_not_accPt (E j)).measure_zero volume
  have hcoord : ∀ r : Fin 2,
      IntervalIntegrable (fun t ↦ β (γ t) r 0 * deriv γ t 0 + β (γ t) r 1 * deriv γ t 1)
        volume a b ∧
      (∫ t in a..b, (β (γ t) r 0 * deriv γ t 0 + β (γ t) r 1 * deriv γ t 1)) =
        u (γ b) r - u (γ a) r := by
    intro r
    let g : ℝ → ℝ := fun t ↦ u (γ t) r
    let M : NNReal := s.sup fun j ↦ ‖A j r 0‖₊ + ‖A j r 1‖₊
    have hg_lip : LipschitzOnWith (M * Kγ) g (Icc a b) := by
      refine lipschitzOnWith_Icc_of_finite_closed_cover hE_cover hE_closed ?_
      intro j hj x hx y hy hxI hyI
      have hgr_eq : ∀ z, (matMulVec (A j) z + c j) r = A j r 0 * z 0 + A j r 1 * z 1 + c j r :=
        fun z ↦ by fin_cases r <;> simp
      have hgx : g x = A j r 0 * γ x 0 + A j r 1 * γ x 1 + c j r := by
        dsimp only [g]; rw [haff j hj x hxI hx.1, hgr_eq]
      have hgy : g y = A j r 0 * γ y 0 + A j r 1 * γ y 1 + c j r := by
        dsimp only [g]; rw [haff j hj y hyI hy.1, hgr_eq]
      have h0 : |γ x 0 - γ y 0| ≤ dist (γ x) (γ y) := by
        simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (γ x - γ y) (0 : Fin 2)
      have h1 : |γ x 1 - γ y 1| ≤ dist (γ x) (γ y) := by
        simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (γ x - γ y) (1 : Fin 2)
      have hM : (‖A j r 0‖₊ + ‖A j r 1‖₊ : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (Finset.le_sup (f := fun k ↦ ‖A k r 0‖₊ + ‖A k r 1‖₊) hj)
      calc
        dist (g x) (g y) = |A j r 0 * (γ x 0 - γ y 0) + A j r 1 * (γ x 1 - γ y 1)| := by
          rw [Real.dist_eq, hgx, hgy]; ring_nf
        _ ≤ |A j r 0| * |γ x 0 - γ y 0| + |A j r 1| * |γ x 1 - γ y 1| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ |A j r 0| * dist (γ x) (γ y) + |A j r 1| * dist (γ x) (γ y) := by gcongr
        _ = (‖A j r 0‖₊ + ‖A j r 1‖₊ : ℝ) * dist (γ x) (γ y) := by
          simp only [coe_nnNorm, Real.norm_eq_abs]; ring
        _ ≤ (M : ℝ) * ((Kγ : ℝ) * dist x y) :=
          mul_le_mul hM (hγ.dist_le_mul x y) dist_nonneg (NNReal.coe_nonneg M)
        _ = ((M * Kγ : NNReal) : ℝ) * dist x y := by push_cast; ring
    have hg_ac : AbsolutelyContinuousOnInterval g a b :=
      (uIcc_of_le hab ▸ hg_lip).absolutelyContinuousOnInterval
    have hae_eq : ∀ᵐ t ∂volume, t ∈ uIoc a b →
        deriv g t = β (γ t) r 0 * deriv γ t 0 + β (γ t) r 1 * deriv γ t 1 := by
      filter_upwards [hγ.ae_differentiableAt_real, hg_ac.ae_differentiableAt, hbad_ae] with
        t hγt hgt hacc htI
      have ht_Icc : t ∈ Icc a b := Ioc_subset_Icc_self (uIoc_of_le hab ▸ htI)
      have ht_uIcc : t ∈ uIcc a b := by rwa [uIcc_of_le hab]
      rcases hcover t ht_Icc with ⟨j, hj, hγP, hβA⟩
      let f : ℝ → ℝ := fun s ↦ A j r 0 * γ s 0 + A j r 1 * γ s 1 + c j r
      have heq_on : EqOn g f (E j) := fun s hs ↦ by
        dsimp only [g, f]; rw [haff j hj s hs.2 hs.1]; fin_cases r <;> simp
      have hfd : HasDerivAt f (A j r 0 * deriv γ t 0 + A j r 1 * deriv γ t 1) t := by
        have hsum := ((hasDerivAt_euclidean_coord hγt 0).const_mul (A j r 0)).add
          ((hasDerivAt_euclidean_coord hγt 1).const_mul (A j r 1))
        simpa [f] using hsum.add_const (c j r)
      rw [deriv_eq_of_eqOn_accPt (hgt ht_uIcc) hfd.differentiableAt heq_on ⟨hγP, ht_Icc⟩
        (hacc j hj ⟨hγP, ht_Icc⟩), hfd.deriv, hβA]
    refine ⟨hg_ac.intervalIntegrable_deriv.congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr hae_eq), ?_⟩
    rw [← intervalIntegral.integral_congr_ae hae_eq, hg_ac.integral_deriv_eq_sub]
  have h0 := hcoord 0
  have h1 := hcoord 1
  refine ⟨intervalIntegrable_mkVec h0.1 h1.1, ?_⟩
  rw [intervalIntegral_mkVec h0.1 h1.1, h0.2, h1.2]
  ext <;> simp

/-- Interval integrability of the tangent pullback `\beta(\gamma(t)) \dot\gamma(t)` along a
Lipschitz curve covered by finitely many closed affine regions. -/
theorem intervalIntegrable_matMulVec_deriv_of_finite_closed_cover
    {ι : Type*} {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {Kγ : NNReal}
    (hγ : LipschitzWith Kγ γ) {a b : ℝ} (hab : a ≤ b)
    {s : Finset ι} {P : ι → Set (EuclideanSpace ℝ (Fin 2))}
    {A : ι → Matrix (Fin 2) (Fin 2) ℝ} {c : ι → EuclideanSpace ℝ (Fin 2)}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {β : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hclosed : ∀ j ∈ s, IsClosed (P j))
    (haff : ∀ j ∈ s, ∀ t ∈ Icc a b, γ t ∈ P j → u (γ t) = matMulVec (A j) (γ t) + c j)
    (hcover : ∀ t ∈ Icc a b, ∃ j ∈ s, γ t ∈ P j ∧ β (γ t) = A j) :
    IntervalIntegrable
      (fun t ↦ mkVec
        (β (γ t) 0 0 * deriv γ t 0 + β (γ t) 0 1 * deriv γ t 1)
        (β (γ t) 1 0 * deriv γ t 0 + β (γ t) 1 1 * deriv γ t 1))
      volume a b :=
  (intervalIntegrable_and_integral_matMulVec_deriv_aux hγ hab hclosed haff hcover).1

/-- Fundamental Theorem of Calculus along a planar Lipschitz curve for a piecewise affine
potential `u` with gradient `\beta` on a finite closed cover. -/
theorem intervalIntegral_matMulVec_deriv_eq_sub_of_finite_closed_cover
    {ι : Type*} {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {Kγ : NNReal}
    (hγ : LipschitzWith Kγ γ) {a b : ℝ} (hab : a ≤ b)
    {s : Finset ι} {P : ι → Set (EuclideanSpace ℝ (Fin 2))}
    {A : ι → Matrix (Fin 2) (Fin 2) ℝ} {c : ι → EuclideanSpace ℝ (Fin 2)}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {β : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ}
    (hclosed : ∀ j ∈ s, IsClosed (P j))
    (haff : ∀ j ∈ s, ∀ t ∈ Icc a b, γ t ∈ P j → u (γ t) = matMulVec (A j) (γ t) + c j)
    (hcover : ∀ t ∈ Icc a b, ∃ j ∈ s, γ t ∈ P j ∧ β (γ t) = A j) :
    (∫ t in a..b,
      mkVec
        (β (γ t) 0 0 * deriv γ t 0 + β (γ t) 0 1 * deriv γ t 1)
        (β (γ t) 1 0 * deriv γ t 0 + β (γ t) 1 1 * deriv γ t 1)) =
      u (γ b) - u (γ a) :=
  (intervalIntegrable_and_integral_matMulVec_deriv_aux hγ hab hclosed haff hcover).2

end Papers.arxiv_2604_20287
