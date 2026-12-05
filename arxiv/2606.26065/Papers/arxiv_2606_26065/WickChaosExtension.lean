module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqian Zhao, "Localized Centered
   Second-Chaos Operator", arXiv:2606.26065, https://arxiv.org/abs/2606.26065v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_26065/README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2606_26065.FourFlatteningExtension

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Process.Basic
import Papers.arxiv_2606_26065.WickDecoupling

/-!
# Compact-Operator Extension of Theorem `thm:four-abstract` (Same-Family Wick Case)

Extends the four-flattening second-chaos inequality (`\label{thm:four-abstract}`,
`\eqref{eq:abstract-bound}`) to the completely Wick-centered same-family second-chaos operator
(`I_2(\mathrm{Sym}\,\mathbf{H})`, `\eqref{eq:wick-block}`) on separable real Hilbert spaces
with Schatten flattenings `F₁, F₂, F₃, F₄ ∈ 𝔖_r` (`2 ≤ r`), by combining Banach-valued Gaussian
order-two decoupling (`Papers.arxiv_2606_26065.WickDecoupling`) on `(Ω × Ω, P.prod P)` with
the decoupled extension engine (`Papers.arxiv_2606_26065.FourFlatteningExtension`).

## Main declarations

* `Papers.arxiv_2606_26065.decoupledWPlus`, `Papers.arxiv_2606_26065.decoupledWMinus`,
  `Papers.arxiv_2606_26065.isIsonormalProcess_decoupledWPlus`,
  `Papers.arxiv_2606_26065.isIsonormalProcess_decoupledWMinus`,
  `Papers.arxiv_2606_26065.indepFun_decoupledWPlus_decoupledWMinus`: orthogonal product-space
  decoupling of an isonormal Gaussian process into two independent isonormal copies.
* `Papers.arxiv_2606_26065.eLpNorm_opNorm_finiteCompressionWickChaos_le`,
  `Papers.arxiv_2606_26065.norm_sub_finiteCompressionWickChaos_le`: uniform `L^p` bound (`16 r`)
  and common-subspace difference bound for same-family Wick finite-rank compressions.
* `Papers.arxiv_2606_26065.wickChaosLp`,
  `Papers.arxiv_2606_26065.wickChaosOperator`,
  `Papers.arxiv_2606_26065.memLp_wickChaosOperator`,
  `Papers.arxiv_2606_26065.tendsto_wickChaosOperator_of_compression`,
  `Papers.arxiv_2606_26065.eLpNorm_opNorm_wickChaos_le`,
  `Papers.arxiv_2606_26065.eLpNorm_opNorm_wickChaos_sub_le`:
  same-family Wick second-chaos compact-operator extension (`\label{thm:four-abstract}`,
  `\eqref{eq:abstract-bound}`).

## Source correspondence

Formalizes the same-family Wick extension in Theorem `\label{thm:four-abstract}`
(`\eqref{eq:abstract-bound}`) and Lemma `\label{lem:wick-decoupling}` (`\eqref{eq:wick-decoupling}`)
of Section 1.3 (`\eqref{eq:wick-block}`) and Section 2.1 in
`zgq123456.tex` (`arXiv:2606.26065`).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace Topology
open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.OperatorIdealFamily
open TopologicalSpace (SeparableSpace)

namespace Papers.arxiv_2606_26065

local notation "γ[" ι "]" => Measure.pi (fun _ : ι ↦ (gaussianReal 0 1 : Measure ℝ))

/-- Local normed additive commutative group instance on compact operators. -/
local instance instNormedCompactOpWick {𝒞₀ ℰ₀ : Type*} [NormedAddCommGroup 𝒞₀]
    [InnerProductSpace ℝ 𝒞₀] [NormedAddCommGroup ℰ₀] [InnerProductSpace ℝ ℰ₀] :
    NormedAddCommGroup ↥(compactOperator (RingHom.id ℝ) 𝒞₀ ℰ₀) :=
  @Submodule.normedAddCommGroup ℝ (𝒞₀ →L[ℝ] ℰ₀) _ _ _ (compactOperator (RingHom.id ℝ) 𝒞₀ ℰ₀)

/-! ### 1. Product-Space Decoupling of an Isonormal Process -/

section ProductDecoupling

/-- Plus copy `(W h p.1 + W h p.2) / √2` on `(Ω × Ω, P.prod P)`. -/
def decoupledWPlus {ℋ Ω : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    (W : ℋ →ₗ[ℝ] (Ω → ℝ)) : ℋ →ₗ[ℝ] (Ω × Ω → ℝ) where
  toFun h p := (W h p.1 + W h p.2) / √2
  map_add' h₁ h₂ := funext fun p ↦ by simp [map_add]; ring
  map_smul' c h := funext fun p ↦ by simp [map_smul]; ring

/-- Minus copy `(W h p.1 - W h p.2) / √2` on `(Ω × Ω, P.prod P)`. -/
def decoupledWMinus {ℋ Ω : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    (W : ℋ →ₗ[ℝ] (Ω → ℝ)) : ℋ →ₗ[ℝ] (Ω × Ω → ℝ) where
  toFun h p := (W h p.1 - W h p.2) / √2
  map_add' h₁ h₂ := funext fun p ↦ by simp [map_add]; ring
  map_smul' c h := funext fun p ↦ by simp [map_smul]; ring

@[simp, grind =]
lemma decoupledWPlus_apply {ℋ Ω : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    (W : ℋ →ₗ[ℝ] (Ω → ℝ)) (h : ℋ) (p : Ω × Ω) :
    decoupledWPlus W h p = (W h p.1 + W h p.2) / √2 := by
  unfold decoupledWPlus; rfl

@[simp, grind =]
lemma decoupledWMinus_apply {ℋ Ω : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ]
    (W : ℋ →ₗ[ℝ] (Ω → ℝ)) (h : ℋ) (p : Ω × Ω) :
    decoupledWMinus W h p = (W h p.1 - W h p.2) / √2 := by
  unfold decoupledWMinus; rfl

private lemma indepFun_fst_snd_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] :
    (Prod.fst : Ω × Ω → Ω) ⟂ᵢ[P.prod P] (Prod.snd : Ω × Ω → Ω) :=
  (indepFun_iff_hasLaw_prodMk_prod (measurePreserving_fst (μ := P) (ν := P)).hasLaw
    (measurePreserving_snd (μ := P) (ν := P)).hasLaw).2
    ⟨aemeasurable_id, Measure.map_id⟩

private lemma nnnorm_sq_eq_one_of_norm_eq_one {ℋ : Type*} [NormedAddCommGroup ℋ]
    {x : ℋ} (hx : ‖x‖ = 1) : ‖x‖₊ ^ 2 = 1 := by
  apply NNReal.coe_injective; simp [hx]

private lemma iIndepFun_prod_orthonormal {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P) {m : ℕ} {e : Fin m → ℋ}
    (he : Orthonormal ℝ e) :
    let _ := hW.isProbabilityMeasure
    iIndepFun (Sum.elim (fun i (p : Ω × Ω) ↦ W (e i) p.1)
      (fun i (p : Ω × Ω) ↦ W (e i) p.2)) (P.prod P) := by
  let _ := hW.isProbabilityMeasure
  let G : Fin m → Ω × Ω → ℝ := fun i p ↦ W (e i) p.1
  let G' : Fin m → Ω × Ω → ℝ := fun i p ↦ W (e i) p.2
  have hlaw_e := isIsonormalProcess_hasLaw_pi_of_orthonormal hW he
  have hL1 : HasLaw (fun p : Ω × Ω ↦ fun i ↦ G i p) γ[Fin m] (P.prod P) :=
    hlaw_e.fun_comp (measurePreserving_fst (μ := P) (ν := P)).hasLaw
  have hL2 : HasLaw (fun p : Ω × Ω ↦ fun i ↦ G' i p) γ[Fin m] (P.prod P) :=
    hlaw_e.fun_comp (measurePreserving_snd (μ := P) (ν := P)).hasLaw
  have hind : (fun p : Ω × Ω ↦ fun i ↦ G i p) ⟂ᵢ[P.prod P]
      (fun p : Ω × Ω ↦ fun i ↦ G' i p) :=
    indepFun_fst_snd_prod.comp (Measurable.of_eval fun i ↦ hW.measurable (e i))
      (Measurable.of_eval fun i ↦ hW.measurable (e i))
  have hprod_law : HasLaw (fun p : Ω × Ω ↦ (fun i ↦ G i p, fun i ↦ G' i p))
      (γ[Fin m].prod γ[Fin m]) (P.prod P) :=
    (indepFun_iff_hasLaw_prodMk_prod hL1 hL2).1 hind
  have hsum_law : HasLaw (fun p : Ω × Ω ↦ fun k ↦ Sum.elim G G' k p) γ[Fin m ⊕ Fin m]
      (P.prod P) :=
    ((MeasureTheory.measurePreserving_sumPiEquivProdPi
      (fun _ : Fin m ⊕ Fin m ↦ (gaussianReal 0 1 : Measure ℝ))).symm.hasLaw.fun_comp
      hprod_law).congr (Filter.Eventually.of_forall fun p ↦ by
        ext k; cases k <;> rfl)
  have hm : ∀ k : Fin m ⊕ Fin m, AEMeasurable (Sum.elim G G' k) (P.prod P) := by
    rintro (i | i)
    · exact ((hW.measurable (e i)).comp measurable_fst).aemeasurable
    · exact ((hW.measurable (e i)).comp measurable_snd).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map hm, hsum_law.map_eq]
  refine congrArg Measure.pi (funext fun k ↦ ?_)
  rcases k with i | i
  · have hl := (hW.hasLaw (e i)).fun_comp (measurePreserving_fst (μ := P) (ν := P)).hasLaw
    rw [nnnorm_sq_eq_one_of_norm_eq_one (he.1 i)] at hl
    exact hl.map_eq.symm
  · have hl := (hW.hasLaw (e i)).fun_comp (measurePreserving_snd (μ := P) (ν := P)).hasLaw
    rw [nnnorm_sq_eq_one_of_norm_eq_one (he.1 i)] at hl
    exact hl.map_eq.symm

private lemma hasLaw_decoupled_pair_of_orthonormal {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P) {m : ℕ} {e : Fin m → ℋ}
    (he : Orthonormal ℝ e) :
    let _ := hW.isProbabilityMeasure
    HasLaw (fun p : Ω × Ω ↦
      (fun i : Fin m ↦ decoupledWPlus W (e i) p, fun i : Fin m ↦ decoupledWMinus W (e i) p))
      (γ[Fin m].prod γ[Fin m]) (P.prod P) := by
  let _ := hW.isProbabilityMeasure
  let G : Fin m → Ω × Ω → ℝ := fun i p ↦ W (e i) p.1
  let G' : Fin m → Ω × Ω → ℝ := fun i p ↦ W (e i) p.2
  have hG : ∀ i, HasLaw (G i) (gaussianReal 0 1) (P.prod P) := fun i ↦ by
    have hl := (hW.hasLaw (e i)).fun_comp (measurePreserving_fst (μ := P) (ν := P)).hasLaw
    rwa [nnnorm_sq_eq_one_of_norm_eq_one (he.1 i)] at hl
  have hG' : ∀ i, HasLaw (G' i) (gaussianReal 0 1) (P.prod P) := fun i ↦ by
    have hl := (hW.hasLaw (e i)).fun_comp (measurePreserving_snd (μ := P) (ν := P)).hasLaw
    rwa [nnnorm_sq_eq_one_of_norm_eq_one (he.1 i)] at hl
  simpa only [decoupledWPlus_apply, decoupledWMinus_apply] using
    hasLaw_decoupled_gaussians (iIndepFun_prod_orthonormal hW he) hG hG'

private lemma hasLaw_smul_pi_single_gaussianReal (c : ℝ) :
    HasLaw (fun z : Fin 1 → ℝ ↦ c * z 0) (gaussianReal 0 (‖c‖₊ ^ 2)) γ[Fin 1] := by
  simpa using hasLaw_linear_pi_gaussianReal (ι := Fin 1) (fun _ ↦ c)

private lemma orthonormal_singleton_invNorm {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℝ ℋ] {h : ℋ} (hh : h ≠ 0) :
    Orthonormal ℝ (fun _ : Fin 1 ↦ ‖h‖⁻¹ • h) := by
  have hn : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr hh
  refine orthonormal_iff_ite.mpr fun i j ↦ ?_
  fin_cases i; fin_cases j
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  simp only [↓reduceIte]
  field_simp

/-- `decoupledWPlus W` is an isonormal Gaussian process on `(Ω × Ω, P.prod P)`. -/
theorem isIsonormalProcess_decoupledWPlus {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P) :
    IsIsonormalProcess (decoupledWPlus W) (P.prod P) := by
  let _ := hW.isProbabilityMeasure
  refine isIsonormalProcess_iff.mpr ⟨inferInstance, fun h ↦ ⟨?_, ?_⟩⟩
  · rw [show decoupledWPlus W h = fun p ↦ (W h p.1 + W h p.2) / √2 from
      funext (decoupledWPlus_apply W h)]
    exact (((hW.measurable h).comp measurable_fst).add
      ((hW.measurable h).comp measurable_snd)).div_const √2
  · by_cases hh : h = 0
    · subst hh
      have hz : decoupledWPlus W 0 = fun _ ↦ 0 := funext fun p ↦ by simp
      rw [hz, nnNorm_zero, sq, mul_zero, gaussianReal_zero_var]
      exact ⟨aemeasurable_const, by rw [Measure.map_const, measure_univ, one_smul]⟩
    · have hn : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr hh
      let e : Fin 1 → ℋ := fun _ ↦ ‖h‖⁻¹ • h
      have he : Orthonormal ℝ e := orthonormal_singleton_invNorm hh
      have hfst : HasLaw (fun p : Ω × Ω ↦ fun i : Fin 1 ↦ decoupledWPlus W (e i) p)
          γ[Fin 1] (P.prod P) :=
        (measurePreserving_fst (μ := γ[Fin 1]) (ν := γ[Fin 1])).hasLaw.fun_comp
          (hasLaw_decoupled_pair_of_orthonormal hW he)
      have hscale := (hasLaw_smul_pi_single_gaussianReal ‖h‖).fun_comp hfst
      have hnn : ‖‖h‖‖₊ ^ 2 = ‖h‖₊ ^ 2 := by apply NNReal.coe_injective; simp
      rw [hnn] at hscale
      refine hscale.congr (Filter.Eventually.of_forall fun p ↦ ?_)
      simp only [e, decoupledWPlus_apply, map_smul, Pi.smul_apply, smul_eq_mul]
      field_simp

/-- `decoupledWMinus W` is an isonormal Gaussian process on `(Ω × Ω, P.prod P)`. -/
theorem isIsonormalProcess_decoupledWMinus {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P) :
    IsIsonormalProcess (decoupledWMinus W) (P.prod P) := by
  let _ := hW.isProbabilityMeasure
  refine isIsonormalProcess_iff.mpr ⟨inferInstance, fun h ↦ ⟨?_, ?_⟩⟩
  · rw [show decoupledWMinus W h = fun p ↦ (W h p.1 - W h p.2) / √2 from
      funext (decoupledWMinus_apply W h)]
    exact (((hW.measurable h).comp measurable_fst).sub
      ((hW.measurable h).comp measurable_snd)).div_const √2
  · by_cases hh : h = 0
    · subst hh
      have hz : decoupledWMinus W 0 = fun _ ↦ 0 := funext fun p ↦ by simp
      rw [hz, nnNorm_zero, sq, mul_zero, gaussianReal_zero_var]
      exact ⟨aemeasurable_const, by rw [Measure.map_const, measure_univ, one_smul]⟩
    · have hn : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr hh
      let e : Fin 1 → ℋ := fun _ ↦ ‖h‖⁻¹ • h
      have he : Orthonormal ℝ e := orthonormal_singleton_invNorm hh
      have hsnd : HasLaw (fun p : Ω × Ω ↦ fun i : Fin 1 ↦ decoupledWMinus W (e i) p)
          γ[Fin 1] (P.prod P) :=
        (measurePreserving_snd (μ := γ[Fin 1]) (ν := γ[Fin 1])).hasLaw.fun_comp
          (hasLaw_decoupled_pair_of_orthonormal hW he)
      have hscale := (hasLaw_smul_pi_single_gaussianReal ‖h‖).fun_comp hsnd
      have hnn : ‖‖h‖‖₊ ^ 2 = ‖h‖₊ ^ 2 := by apply NNReal.coe_injective; simp
      rw [hnn] at hscale
      refine hscale.congr (Filter.Eventually.of_forall fun p ↦ ?_)
      simp only [e, decoupledWMinus_apply, map_smul, Pi.smul_apply, smul_eq_mul]
      field_simp

/-- `decoupledWPlus W` and `decoupledWMinus W` are independent stochastic processes on
`(Ω × Ω, P.prod P)`. -/
theorem indepFun_decoupledWPlus_decoupledWMinus {ℋ Ω : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℋ →ₗ[ℝ] (Ω → ℝ)} (hW : IsIsonormalProcess W P) :
    IndepFun (fun p (h : ℋ) ↦ decoupledWPlus W h p)
      (fun p (h : ℋ) ↦ decoupledWMinus W h p) (P.prod P) := by
  classical
  let _ := hW.isProbabilityMeasure
  have hWp := isIsonormalProcess_decoupledWPlus hW
  have hWm := isIsonormalProcess_decoupledWMinus hW
  refine IndepFun.process_indepFun_process (fun h ↦ hWp.measurable h) (fun h ↦ hWm.measurable h)
    fun I J ↦ ?_
  let S := Submodule.span ℝ ((I : Set ℋ) ∪ (J : Set ℋ))
  have _ : FiniteDimensional ℝ S :=
    FiniteDimensional.span_of_finite ℝ (I.finite_toSet.union J.finite_toSet)
  let e : Fin (Module.finrank ℝ S) → ℋ := fun k ↦ (stdOrthonormalBasis ℝ S k : ℋ)
  have he : Orthonormal ℝ e := orthonormal_stdOrthonormalBasis_coe S
  have he_sp : Submodule.span ℝ (Set.range e) = S := span_stdOrthonormalBasis_coe S
  have _ : FiniteDimensional ℝ (Submodule.span ℝ (Set.range e)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range e)
  have hpair := hasLaw_decoupled_pair_of_orthonormal hW he
  have hind_e : (fun p : Ω × Ω ↦ fun k ↦ decoupledWPlus W (e k) p) ⟂ᵢ[P.prod P]
      (fun p : Ω × Ω ↦ fun k ↦ decoupledWMinus W (e k) p) := by
    have hL1 : HasLaw (fun p : Ω × Ω ↦ fun k ↦ decoupledWPlus W (e k) p)
        γ[Fin (Module.finrank ℝ S)] (P.prod P) :=
      (measurePreserving_fst (μ := γ[Fin (Module.finrank ℝ S)])
        (ν := γ[Fin (Module.finrank ℝ S)])).hasLaw.fun_comp hpair
    have hL2 : HasLaw (fun p : Ω × Ω ↦ fun k ↦ decoupledWMinus W (e k) p)
        γ[Fin (Module.finrank ℝ S)] (P.prod P) :=
      (measurePreserving_snd (μ := γ[Fin (Module.finrank ℝ S)])
        (ν := γ[Fin (Module.finrank ℝ S)])).hasLaw.fun_comp hpair
    exact (indepFun_iff_hasLaw_prodMk_prod hL1 hL2).2 hpair
  let φI : (Fin (Module.finrank ℝ S) → ℝ) → (I → ℝ) := fun z i ↦
    ∑ k : Fin (Module.finrank ℝ S), ⟪(i : ℋ), e k⟫ * z k
  let φJ : (Fin (Module.finrank ℝ S) → ℝ) → (J → ℝ) := fun z j ↦
    ∑ k : Fin (Module.finrank ℝ S), ⟪(j : ℋ), e k⟫ * z k
  have hφI : Measurable φI :=
    Measurable.of_eval fun i ↦ Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul (measurable_pi_apply k)
  have hφJ : Measurable φJ :=
    Measurable.of_eval fun j ↦ Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul (measurable_pi_apply k)
  have hrepI : (fun p (i : I) ↦ decoupledWPlus W i.1 p) =
      φI ∘ fun p k ↦ decoupledWPlus W (e k) p := by
    ext p i
    have hi_mem : (i : ℋ) ∈ Submodule.span ℝ (Set.range e) :=
      he_sp.symm ▸ Submodule.subset_span (Or.inl i.2)
    have hi_eq : (i : ℋ) = ∑ k : Fin (Module.finrank ℝ S), ⟪(i : ℋ), e k⟫ • e k := by
      conv_lhs => rw [← (Submodule.span ℝ (Set.range e)).starProjection_eq_self_iff.mpr hi_mem,
        starProjection_span_orthonormal_apply he]
    conv_lhs => rw [hi_eq, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
  have hrepJ : (fun p (j : J) ↦ decoupledWMinus W j.1 p) =
      φJ ∘ fun p k ↦ decoupledWMinus W (e k) p := by
    ext p j
    have hj_mem : (j : ℋ) ∈ Submodule.span ℝ (Set.range e) :=
      he_sp.symm ▸ Submodule.subset_span (Or.inr j.2)
    have hj_eq : (j : ℋ) = ∑ k : Fin (Module.finrank ℝ S), ⟪(j : ℋ), e k⟫ • e k := by
      conv_lhs => rw [← (Submodule.span ℝ (Set.range e)).starProjection_eq_self_iff.mpr hj_mem,
        starProjection_span_orthonormal_apply he]
    conv_lhs => rw [hj_eq, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
  rw [hrepI, hrepJ]
  exact hind_e.comp hφI hφJ

end ProductDecoupling

/-! ### 2. Finite-Rank Wick Bounds and Common-Subspace Differences -/

section FiniteWickBounds

variable {ℋ 𝒞 ℰ Ω : Type*}
  [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
  [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞] [CompleteSpace 𝒞]
  [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ] [CompleteSpace ℰ]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : ℋ →ₗ[ℝ] (Ω → ℝ)}

omit [CompleteSpace ℋ] [CompleteSpace 𝒞] [CompleteSpace ℰ] [IsProbabilityMeasure P] in
/-- `L^q` (`0 < q`) membership of `finiteCompressionWickChaos`. -/
lemma memLp_finiteCompressionWickChaos (hW : IsIsonormalProcess W P)
    (H : FourLinearForm ℋ ℋ 𝒞 ℰ) {m₁ m₃ m₄ : ℕ}
    (e : Fin m₁ → ℋ) (c : Fin m₃ → 𝒞) (d : Fin m₄ → ℰ) {q : ℝ} (hq : 0 < q) :
    MemLp (fun ω ↦ finiteCompressionWickChaos W H e c d ω) (ENNReal.ofReal q) P := by
  let K i j : ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ) :=
    ⟨finiteCompressionOp (symmetrizeLeft H) c d (e i) (e j),
      isCompactOperator_finiteCompressionOp (symmetrizeLeft H) c d (e i) (e j)⟩
  rw [show (fun ω ↦ finiteCompressionWickChaos W H e c d ω) = fun ω ↦
      ∑ i : Fin m₁, ∑ j : Fin m₁, (W (e i) ω * W (e j) ω - ⟪e i, e j⟫) • K i j from
    funext fun ω ↦ Subtype.ext <| by
      simp only [coe_finiteCompressionWickChaos, finiteRankWickChaos_eq_sum,
        finiteCompressionOp_symmetrizeLeft, Submodule.coe_sum, Submodule.coe_smul, K]]
  exact memLp_doubleSum_isonormal hW hW e e (fun i j ↦ ⟪e i, e j⟫) K hq

/-- Uniform `L^p` operator-norm bound for a same-family Wick finite-rank compression (`16 r`). -/
theorem eLpNorm_opNorm_finiteCompressionWickChaos_le (hW : IsIsonormalProcess W P)
    {H : FourLinearForm ℋ ℋ 𝒞 ℰ} (F : FourFlatteningSystem H) {m₁ m₃ m₄ : ℕ}
    {e : Fin m₁ → ℋ} {c : Fin m₃ → 𝒞} {d : Fin m₄ → ℰ}
    (he : Orthonormal ℝ e) (hc : Orthonormal ℝ c) (hd : Orthonormal ℝ d)
    {p r : ℝ} (hp : 2 ≤ p) (hpr : p ≤ r) (hr1 : 1 ≤ r := by linarith)
    (hF : IsSchatten r hr1 F.f1 ∧ IsSchatten r hr1 F.f2 ∧
      IsSchatten r hr1 F.f3 ∧ IsSchatten r hr1 F.f4) :
    (eLpNorm (fun ω ↦ ‖(finiteCompressionWickChaos W H e c d ω : 𝒞 →L[ℝ] ℰ)‖)
      (ENNReal.ofReal p) P).toReal ≤ 16 * r * (((schatten ℝ r hr1).gauge F.f1).toReal +
      ((schatten ℝ r hr1).gauge F.f2).toReal + ((schatten ℝ r hr1).gauge F.f3).toReal +
      ((schatten ℝ r hr1).gauge F.f4).toReal) := by
  let _ : CompleteSpace ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ) := completeSpace_compactOperator
  let x i j : ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ) :=
    ⟨finiteCompressionOp (symmetrizeLeft H) c d (e i) (e j),
      isCompactOperator_finiteCompressionOp (symmetrizeLeft H) c d (e i) (e j)⟩
  let G : Fin m₁ → Ω × Ω → ℝ := fun i p ↦ W (e i) p.1
  let G' : Fin m₁ → Ω × Ω → ℝ := fun i p ↦ W (e i) p.2
  have hG_meas : ∀ i, Measurable (G i) := fun i ↦ (hW.measurable (e i)).comp measurable_fst
  have hG'_meas : ∀ i, Measurable (G' i) := fun i ↦ (hW.measurable (e i)).comp measurable_snd
  have hG_law : ∀ i, HasLaw (G i) (gaussianReal 0 1) (P.prod P) := fun i ↦ by
    have hl := (hW.hasLaw (e i)).fun_comp (measurePreserving_fst (μ := P) (ν := P)).hasLaw
    rwa [nnnorm_sq_eq_one_of_norm_eq_one (he.1 i)] at hl
  have hG'_law : ∀ i, HasLaw (G' i) (gaussianReal 0 1) (P.prod P) := fun i ↦ by
    have hl := (hW.hasLaw (e i)).fun_comp (measurePreserving_snd (μ := P) (ν := P)).hasLaw
    rwa [nnnorm_sq_eq_one_of_norm_eq_one (he.1 i)] at hl
  have hwick_fst :
      eLpNorm (fun ω ↦ ‖(finiteCompressionWickChaos W H e c d ω : 𝒞 →L[ℝ] ℰ)‖)
          (ENNReal.ofReal p) P =
        eLpNorm (fun q : Ω × Ω ↦ ∑ i : Fin m₁, ∑ j : Fin m₁,
          (G i q * G j q - if i = j then 1 else 0) • x i j) (ENNReal.ofReal p) (P.prod P) := by
    have hmem : MemLp (fun ω ↦ finiteCompressionWickChaos W H e c d ω) (ENNReal.ofReal p) P :=
      memLp_finiteCompressionWickChaos hW H e c d (by linarith)
    rw [show (fun ω ↦ ‖(finiteCompressionWickChaos W H e c d ω : 𝒞 →L[ℝ] ℰ)‖) =
        fun ω ↦ ‖finiteCompressionWickChaos W H e c d ω‖ from rfl,
      eLpNorm_norm _ hmem.aestronglyMeasurable,
      ← eLpNorm_comp_measurePreserving hmem.aestronglyMeasurable
        (measurePreserving_fst (μ := P) (ν := P))]
    congr 1; funext q
    apply Subtype.ext
    simp only [Function.comp_apply, coe_finiteCompressionWickChaos, finiteRankWickChaos_eq_sum,
      finiteCompressionOp_symmetrizeLeft, orthonormal_iff_ite.mp he, Submodule.coe_sum,
      Submodule.coe_smul, x, G]
  have hdec_rhs :
      eLpNorm (fun q : Ω × Ω ↦ ∑ i : Fin m₁, ∑ j : Fin m₁,
          (((G i q + G' i q) / √2) * ((G j q - G' j q) / √2)) • x i j)
          (ENNReal.ofReal p) (P.prod P) =
        eLpNorm (fun q : Ω × Ω ↦ ‖(finiteCompressionDecoupledChaos (decoupledWPlus W)
          (decoupledWMinus W) (symmetrizeLeft H) e e c d q : 𝒞 →L[ℝ] ℰ)‖)
          (ENNReal.ofReal p) (P.prod P) := by
    have hWp := isIsonormalProcess_decoupledWPlus hW
    have hWm := isIsonormalProcess_decoupledWMinus hW
    have hmem : MemLp (fun q : Ω × Ω ↦ finiteCompressionDecoupledChaos (decoupledWPlus W)
        (decoupledWMinus W) (symmetrizeLeft H) e e c d q) (ENNReal.ofReal p) (P.prod P) :=
      memLp_finiteCompressionDecoupledChaos hWp hWm (symmetrizeLeft H) e e c d (by linarith)
    rw [show (fun q : Ω × Ω ↦ ‖(finiteCompressionDecoupledChaos (decoupledWPlus W)
        (decoupledWMinus W) (symmetrizeLeft H) e e c d q : 𝒞 →L[ℝ] ℰ)‖) =
        fun q ↦ ‖finiteCompressionDecoupledChaos (decoupledWPlus W) (decoupledWMinus W)
          (symmetrizeLeft H) e e c d q‖ from rfl,
      eLpNorm_norm _ hmem.aestronglyMeasurable]
    congr 1; funext q
    apply Subtype.ext
    simp only [coe_finiteCompressionDecoupledChaos, finiteRankDecoupledChaos_eq_sum,
      decoupledWPlus_apply, decoupledWMinus_apply, Submodule.coe_sum, Submodule.coe_smul,
      x, G, G']
  have hdec_le := eLpNorm_wickSquare_le_decoupled (P := P.prod P) x G G' hG_meas hG'_meas
    (iIndepFun_prod_orthonormal hW he) hG_law hG'_law (by linarith : 1 ≤ p)
  have hWp := isIsonormalProcess_decoupledWPlus hW
  have hWm := isIsonormalProcess_decoupledWMinus hW
  have hdec_op := eLpNorm_opNorm_finiteCompressionDecoupledChaos_le hWp hWm
    (indepFun_decoupledWPlus_decoupledWMinus hW) (symmetrizeLeftFlattening F)
    he he hc hd hp hpr hr1 (isSchatten_symmetrizeLeftFlattening hF)
  have hsym_sum := schatten_symmetrizeLeftFlattening_sum_le hr1 F hF
  have hmem_dec : MemLp (fun q : Ω × Ω ↦ ‖(finiteCompressionDecoupledChaos (decoupledWPlus W)
      (decoupledWMinus W) (symmetrizeLeft H) e e c d q : 𝒞 →L[ℝ] ℰ)‖)
      (ENNReal.ofReal p) (P.prod P) :=
    (memLp_finiteCompressionDecoupledChaos hWp hWm (symmetrizeLeft H) e e c d (by linarith)).norm
  rw [hwick_fst]
  have hle_prod := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num)
    (hdec_rhs ▸ hmem_dec.eLpNorm_ne_top)) hdec_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, hdec_rhs] at hle_prod
  calc (eLpNorm _ (ENNReal.ofReal p) (P.prod P)).toReal
      ≤ 2 * (eLpNorm _ (ENNReal.ofReal p) (P.prod P)).toReal := hle_prod
    _ ≤ 2 * (8 * r *
          (((schatten ℝ r hr1).gauge (symmetrizeLeftFlattening F).f1).toReal +
            ((schatten ℝ r hr1).gauge (symmetrizeLeftFlattening F).f2).toReal +
            ((schatten ℝ r hr1).gauge (symmetrizeLeftFlattening F).f3).toReal +
            ((schatten ℝ r hr1).gauge (symmetrizeLeftFlattening F).f4).toReal)) := by gcongr
    _ ≤ 2 * (8 * r *
          (((schatten ℝ r hr1).gauge F.f1).toReal + ((schatten ℝ r hr1).gauge F.f2).toReal +
            ((schatten ℝ r hr1).gauge F.f3).toReal + ((schatten ℝ r hr1).gauge F.f4).toReal)) := by
        gcongr
    _ = _ := by ring

/-- Common-subspace `L^p` operator-norm difference bound for Wick finite-rank compressions. -/
theorem norm_sub_finiteCompressionWickChaos_le (hW : IsIsonormalProcess W P)
    {H₁ H₂ : FourLinearForm ℋ ℋ 𝒞 ℰ} (F₁ : FourFlatteningSystem H₁)
    (F₂ : FourFlatteningSystem H₂) {m₁ m₃ m₄ m₁' m₃' m₄' : ℕ}
    {e : Fin m₁ → ℋ} {c : Fin m₃ → 𝒞} {d : Fin m₄ → ℰ}
    {e' : Fin m₁' → ℋ} {c' : Fin m₃' → 𝒞} {d' : Fin m₄' → ℰ}
    (he : Orthonormal ℝ e) (hc : Orthonormal ℝ c) (hd : Orthonormal ℝ d)
    (he' : Orthonormal ℝ e') (hc' : Orthonormal ℝ c') (hd' : Orthonormal ℝ d')
    {p r : ℝ} (hp : 2 ≤ p) (hpr : p ≤ r) (hr1 : 1 ≤ r := by linarith)
    (hF1 : IsSchatten r hr1 F₁.f1 ∧ IsSchatten r hr1 F₁.f2 ∧
      IsSchatten r hr1 F₁.f3 ∧ IsSchatten r hr1 F₁.f4)
    (hF2 : IsSchatten r hr1 F₂.f1 ∧ IsSchatten r hr1 F₂.f2 ∧
      IsSchatten r hr1 F₂.f3 ∧ IsSchatten r hr1 F₂.f4) :
    let KH := Submodule.span ℝ (Set.range e); let KC := Submodule.span ℝ (Set.range c)
    let KE := Submodule.span ℝ (Set.range d); let KH' := Submodule.span ℝ (Set.range e')
    let KC' := Submodule.span ℝ (Set.range c'); let KE' := Submodule.span ℝ (Set.range d')
    have : FiniteDimensional ℝ KH := FiniteDimensional.span_of_finite ℝ (Set.finite_range e)
    have : FiniteDimensional ℝ KC := FiniteDimensional.span_of_finite ℝ (Set.finite_range c)
    have : FiniteDimensional ℝ KE := FiniteDimensional.span_of_finite ℝ (Set.finite_range d)
    have : FiniteDimensional ℝ KH' := FiniteDimensional.span_of_finite ℝ (Set.finite_range e')
    have : FiniteDimensional ℝ KC' := FiniteDimensional.span_of_finite ℝ (Set.finite_range c')
    have : FiniteDimensional ℝ KE' := FiniteDimensional.span_of_finite ℝ (Set.finite_range d')
    (eLpNorm (fun ω ↦ ‖(finiteCompressionWickChaos W H₁ e c d ω : 𝒞 →L[ℝ] ℰ) -
        (finiteCompressionWickChaos W H₂ e' c' d' ω : 𝒞 →L[ℝ] ℰ)‖)
      (ENNReal.ofReal p) P).toReal ≤ 16 * r *
      gaugeSubSum hr1 (compressionFourFlattening F₁ KH KH KC KE)
        (compressionFourFlattening F₂ KH' KH' KC' KE') := by
  intro KH KC KE KH' KC' KE' _ _ _ _ _ _
  let JH := KH ⊔ KH'; let JC := KC ⊔ KC'; let JE := KE ⊔ KE'
  have _ := KH.finiteDimensional_sup KH'; have _ := KC.finiteDimensional_sup KC'
  have _ := KE.finiteDimensional_sup KE'
  let u := (stdOrthonormalBasis ℝ JH · : _ → ℋ)
  let w := (stdOrthonormalBasis ℝ JC · : _ → 𝒞)
  let z := (stdOrthonormalBasis ℝ JE · : _ → ℰ)
  have hu := orthonormal_stdOrthonormalBasis_coe JH; have hH := span_stdOrthonormalBasis_coe JH
  have hw := orthonormal_stdOrthonormalBasis_coe JC; have hC := span_stdOrthonormalBasis_coe JC
  have hz := orthonormal_stdOrthonormalBasis_coe JE; have hE := span_stdOrthonormalBasis_coe JE
  let Fsub := subFourFlattening (compressionFourFlattening F₁ KH KH KC KE)
    (compressionFourFlattening F₂ KH' KH' KC' KE')
  have hFd := isSchatten_subFourFlattening (isSchatten_compressionFourFlattening KH KH KC KE hF1)
    (isSchatten_compressionFourFlattening KH' KH' KC' KE' hF2)
  rw [show (fun ω ↦ ‖(finiteCompressionWickChaos W H₁ e c d ω : 𝒞 →L[ℝ] ℰ) -
      (finiteCompressionWickChaos W H₂ e' c' d' ω : 𝒞 →L[ℝ] ℰ)‖) = fun ω ↦
      ‖(finiteCompressionWickChaos W _ u w z ω : 𝒞 →L[ℝ] ℰ)‖ from funext fun ω ↦ by
    rw [finiteCompressionWickChaos_eq_super W H₁ he hc hd hu hw hz
        (hH.symm ▸ le_sup_left) (hC.symm ▸ le_sup_left) (hE.symm ▸ le_sup_left),
      finiteCompressionWickChaos_eq_super W H₂ he' hc' hd' hu hw hz
        (hH.symm ▸ le_sup_right) (hC.symm ▸ le_sup_right) (hE.symm ▸ le_sup_right),
      ← Submodule.coe_sub, ← finiteCompressionWickChaos_sub]]
  have hbound := eLpNorm_opNorm_finiteCompressionWickChaos_le hW Fsub hu hw hz hp hpr hr1 hFd
  simpa only [Fsub, subFourFlattening_f1, subFourFlattening_f2, subFourFlattening_f3,
    subFourFlattening_f4, ← gaugeSubSum_def hr1] using hbound

end FiniteWickBounds

/-! ### 3. Same-Family Wick Second-Chaos Extension (`thm:four-abstract`) -/

section WickExtension

variable {ℋ 𝒞 ℰ Ω : Type*}
  [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
  [NormedAddCommGroup 𝒞] [InnerProductSpace ℝ 𝒞] [CompleteSpace 𝒞]
  [NormedAddCommGroup ℰ] [InnerProductSpace ℝ ℰ] [CompleteSpace ℰ]
  [SeparableSpace ℋ] [SeparableSpace 𝒞] [SeparableSpace ℰ]
  [MeasurableSpace Ω] {P : Measure Ω} {W : ℋ →ₗ[ℝ] (Ω → ℝ)}

private lemma memLp_two_ofReal_wick {B : Type*} [NormedAddCommGroup B]
    {f : Ω → B} (h : MemLp f (ENNReal.ofReal 2) P) : MemLp f 2 P := by
  simpa only [ENNReal.ofReal_ofNat] using h

private lemma starProjection_canonSpan_eq (U : Type*) [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] [SeparableSpace U] (m : ℕ)
    [(Submodule.span ℝ (Set.range (canonBasis U m))).HasOrthogonalProjection] :
    (canonSpan U m).starProjection =
      (Submodule.span ℝ (Set.range (canonBasis U m))).starProjection := by
  have hsub : ∀ {K₁ K₂ : Submodule ℝ U} [K₁.HasOrthogonalProjection]
      [K₂.HasOrthogonalProjection], K₁ = K₂ → K₁.starProjection = K₂.starProjection := by
    intro K₁ K₂ _ _ heq; subst heq; rfl
  exact hsub (canonSpan_def U m)

private def canonWickSeq (W : ℋ →ₗ[ℝ] (Ω → ℝ)) (H : FourLinearForm ℋ ℋ 𝒞 ℰ)
    (m : ℕ) (ω : Ω) : ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ) :=
  finiteCompressionWickChaos W H
    (canonBasis ℋ m) (canonBasis 𝒞 m) (canonBasis ℰ m) ω

private lemma memLp_canonWickSeq_sys (hW : IsIsonormalProcess W P)
    {H : FourLinearForm ℋ ℋ 𝒞 ℰ} (_ : FourFlatteningSystem H) (m : ℕ) :
    MemLp (fun ω ↦ finiteCompressionWickChaos W H
      (canonBasis ℋ m) (canonBasis 𝒞 m) (canonBasis ℰ m) ω) 2 P :=
  let _ := hW.isProbabilityMeasure
  memLp_two_ofReal_wick (memLp_finiteCompressionWickChaos hW H
    (canonBasis ℋ m) (canonBasis 𝒞 m) (canonBasis ℰ m) zero_lt_two)

private lemma cauchySeq_canonWickSeq_L2 (hW : IsIsonormalProcess W P)
    {H : FourLinearForm ℋ ℋ 𝒞 ℰ} (F : FourFlatteningSystem H)
    (hSch : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F) :
    CauchySeq fun m ↦ (memLp_canonWickSeq_sys hW F m).toLp (canonWickSeq W H m) :=
  let _ := hW.isProbabilityMeasure
  cauchySeq_canon_L2 F
    (fun {q} hq m ↦ memLp_finiteCompressionWickChaos hW H _ _ _ hq) 16 hSch
    fun hr1 hF hr mn ↦ by
      have _ := FiniteDimensional.span_of_finite ℝ (Set.finite_range (canonBasis ℋ mn.1))
      have _ := FiniteDimensional.span_of_finite ℝ (Set.finite_range (canonBasis 𝒞 mn.1))
      have _ := FiniteDimensional.span_of_finite ℝ (Set.finite_range (canonBasis ℰ mn.1))
      have _ := FiniteDimensional.span_of_finite ℝ (Set.finite_range (canonBasis ℋ mn.2))
      have _ := FiniteDimensional.span_of_finite ℝ (Set.finite_range (canonBasis 𝒞 mn.2))
      have _ := FiniteDimensional.span_of_finite ℝ (Set.finite_range (canonBasis ℰ mn.2))
      have h0 := norm_sub_finiteCompressionWickChaos_le hW F F
        (orthonormal_canonBasis ℋ mn.1) (orthonormal_canonBasis 𝒞 mn.1)
        (orthonormal_canonBasis ℰ mn.1) (orthonormal_canonBasis ℋ mn.2)
        (orthonormal_canonBasis 𝒞 mn.2) (orthonormal_canonBasis ℰ mn.2) le_rfl hr hr1 hF hF
      simp only [gaugeSubSum_def, compressionFourFlattening_f1, compressionFourFlattening_f2,
        compressionFourFlattening_f3, compressionFourFlattening_f4,
        starProjection_canonSpan_eq] at h0 ⊢
      exact h0

/-- `L²(Ω; 𝒦(𝒞, ℰ))` class representing the same-family Wick second-chaos extension. -/
def wickChaosLp (hW : IsIsonormalProcess W P) {H : FourLinearForm ℋ ℋ 𝒞 ℰ}
    (F : FourFlatteningSystem H) (hSch : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F) :
    Lp ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ) 2 P :=
  limitLpCompact _ (cauchySeq_canonWickSeq_L2 hW F hSch)

/-- Canonical finite-rank Wick compressions converge in `L²(Ω; 𝒦(𝒞, ℰ))` to `wickChaosLp`. -/
lemma tendsto_canonWick_toLp (hW : IsIsonormalProcess W P) {H : FourLinearForm ℋ ℋ 𝒞 ℰ}
    (F : FourFlatteningSystem H) (hSch : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F)
    (hmem : ∀ m, MemLp (fun ω ↦ finiteCompressionWickChaos W H
      (canonBasis ℋ m) (canonBasis 𝒞 m) (canonBasis ℰ m) ω) 2 P) :
    Tendsto (fun m ↦ (hmem m).toLp _) atTop (𝓝 (wickChaosLp hW F hSch)) := by
  unfold wickChaosLp
  exact tendsto_limitLpCompact _ (cauchySeq_canonWickSeq_L2 hW F hSch)

/-- Compact-operator-valued same-family Wick second-chaos extension `Z^{sym}_H : Ω → 𝒦(𝒞, ℰ)`
constructed by `L²(Ω; 𝒦(𝒞, ℰ))` completion. -/
def wickChaosOperator (hW : IsIsonormalProcess W P) {H : FourLinearForm ℋ ℋ 𝒞 ℰ}
    (F : FourFlatteningSystem H) (hSch : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F)
    (ω : Ω) : ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ) :=
  wickChaosLp hW F hSch ω

lemma wickChaosOperator_def (hW : IsIsonormalProcess W P) {H : FourLinearForm ℋ ℋ 𝒞 ℰ}
    (F : FourFlatteningSystem H) (hSch : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F) :
    wickChaosOperator hW F hSch = ⇑(wickChaosLp hW F hSch) := by
  unfold wickChaosOperator; rfl

@[simp, grind =]
lemma wickChaosOperator_apply (hW : IsIsonormalProcess W P) {H : FourLinearForm ℋ ℋ 𝒞 ℰ}
    (F : FourFlatteningSystem H) (hSch : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F)
    (ω : Ω) :
    wickChaosOperator hW F hSch ω = wickChaosLp hW F hSch ω :=
  congrFun (wickChaosOperator_def hW F hSch) ω

section WickTheorems

variable (hW : IsIsonormalProcess W P)

/-- Strong `P`-a.e. measurability of `wickChaosOperator`. -/
theorem aestronglyMeasurable_wickChaosOperator {H : FourLinearForm ℋ ℋ 𝒞 ℰ}
    (F : FourFlatteningSystem H) (hSch : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F) :
    AEStronglyMeasurable (wickChaosOperator hW F hSch) P := by
  rw [wickChaosOperator_def]; exact Lp.aestronglyMeasurable _

private lemma memLp_and_tendsto_canonWick {H : FourLinearForm ℋ ℋ 𝒞 ℰ}
    (F : FourFlatteningSystem H) (hSch : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F)
    {p r : ℝ} (hp : 2 ≤ p) (hpr : p ≤ r) (hr1 : 1 ≤ r) (hF : IsSchatten r hr1 F.f1 ∧
      IsSchatten r hr1 F.f2 ∧ IsSchatten r hr1 F.f3 ∧ IsSchatten r hr1 F.f4) :
    MemLp (wickChaosOperator hW F hSch) (ENNReal.ofReal p) P ∧ Tendsto (fun m ↦
      eLpNorm (canonWickSeq W H m - wickChaosOperator hW F hSch)
        (ENNReal.ofReal p) P) atTop (𝓝 0) := by
  let _ := hW.isProbabilityMeasure
  rw [wickChaosOperator_def]
  exact memLp_and_tendsto_canon F (fun _ _ ↦ memLp_finiteCompressionWickChaos hW H
      _ _ _ ‹_›) 16 (tendsto_limitLpCompact _ _) hp hpr hr1 hF fun mn ↦ by
    have _ := FiniteDimensional.span_of_finite ℝ (Set.finite_range (canonBasis ℋ mn.1))
    have _ := FiniteDimensional.span_of_finite ℝ (Set.finite_range (canonBasis 𝒞 mn.1))
    have _ := FiniteDimensional.span_of_finite ℝ (Set.finite_range (canonBasis ℰ mn.1))
    have _ := FiniteDimensional.span_of_finite ℝ (Set.finite_range (canonBasis ℋ mn.2))
    have _ := FiniteDimensional.span_of_finite ℝ (Set.finite_range (canonBasis 𝒞 mn.2))
    have _ := FiniteDimensional.span_of_finite ℝ (Set.finite_range (canonBasis ℰ mn.2))
    have h0 := norm_sub_finiteCompressionWickChaos_le hW F F
      (orthonormal_canonBasis ℋ mn.1) (orthonormal_canonBasis 𝒞 mn.1)
      (orthonormal_canonBasis ℰ mn.1) (orthonormal_canonBasis ℋ mn.2)
      (orthonormal_canonBasis 𝒞 mn.2) (orthonormal_canonBasis ℰ mn.2) hp hpr hr1 hF hF
    simp only [gaugeSubSum_def, compressionFourFlattening_f1, compressionFourFlattening_f2,
      compressionFourFlattening_f3, compressionFourFlattening_f4,
      starProjection_canonSpan_eq] at h0 ⊢
    exact h0

/-- `L^p(Ω; 𝒦(𝒞, ℰ))` membership of `wickChaosOperator` for `2 ≤ p ≤ r`. -/
theorem memLp_wickChaosOperator {H : FourLinearForm ℋ ℋ 𝒞 ℰ} (F : FourFlatteningSystem H)
    (hSch : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F) {p r : ℝ} (hp : 2 ≤ p) (hpr : p ≤ r)
    (hr1 : 1 ≤ r := by linarith) (hf1 : IsSchatten r hr1 F.f1) (hf2 : IsSchatten r hr1 F.f2)
    (hf3 : IsSchatten r hr1 F.f3) (hf4 : IsSchatten r hr1 F.f4) :
    MemLp (wickChaosOperator hW F hSch) (ENNReal.ofReal p) P :=
  (memLp_and_tendsto_canonWick hW F hSch hp hpr hr1 ⟨hf1, hf2, hf3, hf4⟩).1

private lemma tendsto_proj_of_sum_wick {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {mU : ℕ → ℕ} {u : ∀ m, Fin (mU m) → U} (hu : ∀ m, Orthonormal ℝ (u m))
    [∀ m, (Submodule.span ℝ (Set.range (u m))).HasOrthogonalProjection]
    (hKU : ∀ x : U, Tendsto (fun m ↦ ∑ i : Fin (mU m), ⟪x, u m i⟫ • u m i) atTop (𝓝 x))
    (x : U) : Tendsto (fun m ↦ (Submodule.span ℝ (Set.range (u m))).starProjection x)
      atTop (𝓝 x) := by
  simpa only [starProjection_span_orthonormal_apply (hu _)] using hKU x

/-- Any strongly-convergent sequence of finite-rank orthonormal compressions converges in
`L^p(Ω; 𝒦(𝒞, ℰ))` (`2 ≤ p ≤ r`) to `wickChaosOperator`. -/
theorem tendsto_wickChaosOperator_of_compression
    {H : FourLinearForm ℋ ℋ 𝒞 ℰ} (F : FourFlatteningSystem H)
    (hSch : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F) {p r : ℝ} (hp : 2 ≤ p) (hpr : p ≤ r)
    (hr1 : 1 ≤ r := by linarith) (hf1 : IsSchatten r hr1 F.f1) (hf2 : IsSchatten r hr1 F.f2)
    (hf3 : IsSchatten r hr1 F.f3) (hf4 : IsSchatten r hr1 F.f4) {mH mC mE : ℕ → ℕ}
    (e : ∀ m, Fin (mH m) → ℋ) (c : ∀ m, Fin (mC m) → 𝒞) (d : ∀ m, Fin (mE m) → ℰ)
    (he : ∀ m, Orthonormal ℝ (e m)) (hc : ∀ m, Orthonormal ℝ (c m))
    (hd : ∀ m, Orthonormal ℝ (d m))
    (hKH : ∀ x : ℋ, Tendsto (fun m ↦ ∑ i : Fin (mH m), ⟪x, e m i⟫ • e m i) atTop (𝓝 x))
    (hKC : ∀ z : 𝒞, Tendsto (fun m ↦ ∑ k : Fin (mC m), ⟪z, c m k⟫ • c m k) atTop (𝓝 z))
    (hKE : ∀ w : ℰ, Tendsto (fun m ↦ ∑ l : Fin (mE m), ⟪w, d m l⟫ • d m l) atTop (𝓝 w)) :
    Tendsto (fun m ↦ (eLpNorm (fun ω ↦
      ‖(finiteCompressionWickChaos W H (e m) (c m) (d m) ω : 𝒞 →L[ℝ] ℰ) -
        (wickChaosOperator hW F hSch ω : 𝒞 →L[ℝ] ℰ)‖)
      (ENNReal.ofReal p) P).toReal) atTop (𝓝 0) := by
  let _ := hW.isProbabilityMeasure
  have ⟨hL, hc0⟩ :=
    memLp_and_tendsto_canonWick hW F hSch hp hpr hr1 ⟨hf1, hf2, hf3, hf4⟩
  have _ : ∀ m, FiniteDimensional ℝ (Submodule.span ℝ (Set.range (e m))) :=
    fun m ↦ FiniteDimensional.span_of_finite ℝ (Set.finite_range (e m))
  have _ : ∀ m, FiniteDimensional ℝ (Submodule.span ℝ (Set.range (c m))) :=
    fun m ↦ FiniteDimensional.span_of_finite ℝ (Set.finite_range (c m))
  have _ : ∀ m, FiniteDimensional ℝ (Submodule.span ℝ (Set.range (d m))) :=
    fun m ↦ FiniteDimensional.span_of_finite ℝ (Set.finite_range (d m))
  exact tendsto_of_compression_common F hr1 ⟨hf1, hf2, hf3, hf4⟩ _ _ _ _
    (tendsto_proj_of_sum_wick he hKH) (tendsto_proj_of_sum_wick he hKH)
    (tendsto_proj_of_sum_wick hc hKC) (tendsto_proj_of_sum_wick hd hKE) hp hpr
    (fun m ↦ memLp_finiteCompressionWickChaos hW H _ _ _ (by linarith))
    (fun m ↦ memLp_finiteCompressionWickChaos hW H _ _ _ (by linarith)) hL hc0 16
    fun m ↦ by
      have _ := FiniteDimensional.span_of_finite ℝ (Set.finite_range (canonBasis ℋ m))
      have _ := FiniteDimensional.span_of_finite ℝ (Set.finite_range (canonBasis 𝒞 m))
      have _ := FiniteDimensional.span_of_finite ℝ (Set.finite_range (canonBasis ℰ m))
      have h0 := norm_sub_finiteCompressionWickChaos_le hW F F (he m) (hc m) (hd m)
        (orthonormal_canonBasis ℋ m) (orthonormal_canonBasis 𝒞 m) (orthonormal_canonBasis ℰ m)
        hp hpr hr1 ⟨hf1, hf2, hf3, hf4⟩ ⟨hf1, hf2, hf3, hf4⟩
      simp only [gaugeSubSum_def, compressionFourFlattening_f1, compressionFourFlattening_f2,
        compressionFourFlattening_f3, compressionFourFlattening_f4,
        starProjection_canonSpan_eq] at h0 ⊢
      exact h0

/-- **Theorem `thm:four-abstract`, `\eqref{eq:abstract-bound}` (same-family Wick case):** for
`2 ≤ p ≤ r` and `F₁, F₂, F₃, F₄ ∈ 𝔖_r`,
`‖ ‖Z^{sym}_H‖_{𝒞 → ℰ} ‖_{L^p(Ω)} ≤ 16 * r * ∑_{j=1}^4 ‖F_j‖_{𝔖_r}`. -/
theorem eLpNorm_opNorm_wickChaos_le {H : FourLinearForm ℋ ℋ 𝒞 ℰ}
    (F : FourFlatteningSystem H) (hSch : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F)
    {p r : ℝ} (hp : 2 ≤ p) (hpr : p ≤ r) (hr1 : 1 ≤ r := by linarith)
    (hf1 : IsSchatten r hr1 F.f1) (hf2 : IsSchatten r hr1 F.f2)
    (hf3 : IsSchatten r hr1 F.f3) (hf4 : IsSchatten r hr1 F.f4) :
    (eLpNorm (fun ω ↦ ‖((wickChaosOperator hW F hSch ω :
      ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ)) : 𝒞 →L[ℝ] ℰ)‖) (ENNReal.ofReal p) P).toReal ≤
      16 * r * (((schatten ℝ r hr1).gauge F.f1).toReal + ((schatten ℝ r hr1).gauge F.f2).toReal +
        ((schatten ℝ r hr1).gauge F.f3).toReal + ((schatten ℝ r hr1).gauge F.f4).toReal) :=
  let _ := hW.isProbabilityMeasure
  let ⟨hmemL, ht⟩ :=
    memLp_and_tendsto_canonWick hW F hSch hp hpr hr1 ⟨hf1, hf2, hf3, hf4⟩
  eLpNorm_opNorm_le_of_tendsto hp
    (fun _ ↦ memLp_finiteCompressionWickChaos hW H _ _ _ (by linarith)) hmemL ht
    fun m ↦ eLpNorm_opNorm_finiteCompressionWickChaos_le hW F
      (orthonormal_canonBasis ℋ m) (orthonormal_canonBasis 𝒞 m) (orthonormal_canonBasis ℰ m)
      hp hpr hr1 ⟨hf1, hf2, hf3, hf4⟩

/-- Additivity of `wickChaosOperator` almost everywhere. -/
theorem wickChaosOperator_add_ae {H₁ H₂ : FourLinearForm ℋ ℋ 𝒞 ℰ}
    (F₁ : FourFlatteningSystem H₁) (F₂ : FourFlatteningSystem H₂)
    (hSch₁ : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F₁)
    (hSch₂ : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F₂)
    (hSchAdd : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r (addFourFlattening F₁ F₂) :=
      hasFourFlatteningSchatten_add_exists hSch₁ hSch₂) :
    wickChaosOperator hW (addFourFlattening F₁ F₂) hSchAdd =ᵐ[P]
      fun ω ↦ wickChaosOperator hW F₁ hSch₁ ω + wickChaosOperator hW F₂ hSch₂ ω := by
  simp only [wickChaosOperator_def]
  exact limitLp_bin_ae (op := (· + ·)) Lp.coeFn_add continuous_add
    (memLp_canonWickSeq_sys hW F₁) (memLp_canonWickSeq_sys hW F₂)
    (memLp_canonWickSeq_sys hW (addFourFlattening F₁ F₂))
    (tendsto_canonWick_toLp hW F₁ hSch₁ (memLp_canonWickSeq_sys hW F₁))
    (tendsto_canonWick_toLp hW F₂ hSch₂ (memLp_canonWickSeq_sys hW F₂))
    (tendsto_canonWick_toLp hW (addFourFlattening F₁ F₂) hSchAdd
      (memLp_canonWickSeq_sys hW (addFourFlattening F₁ F₂)))
    fun m ω ↦ finiteCompressionWickChaos_add W H₁ H₂
      (canonBasis ℋ m) (canonBasis 𝒞 m) (canonBasis ℰ m) ω

/-- Subtraction linearity of `wickChaosOperator` almost everywhere. -/
theorem wickChaosOperator_sub_ae {H₁ H₂ : FourLinearForm ℋ ℋ 𝒞 ℰ}
    (F₁ : FourFlatteningSystem H₁) (F₂ : FourFlatteningSystem H₂)
    (hSch₁ : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F₁)
    (hSch₂ : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F₂)
    (hSchSub : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r (subFourFlattening F₁ F₂) :=
      hasFourFlatteningSchatten_sub_exists hSch₁ hSch₂) :
    wickChaosOperator hW (subFourFlattening F₁ F₂) hSchSub =ᵐ[P]
      fun ω ↦ wickChaosOperator hW F₁ hSch₁ ω - wickChaosOperator hW F₂ hSch₂ ω := by
  simp only [wickChaosOperator_def]
  exact limitLp_bin_ae (op := (· - ·)) Lp.coeFn_sub continuous_sub
    (memLp_canonWickSeq_sys hW F₁) (memLp_canonWickSeq_sys hW F₂)
    (memLp_canonWickSeq_sys hW (subFourFlattening F₁ F₂))
    (tendsto_canonWick_toLp hW F₁ hSch₁ (memLp_canonWickSeq_sys hW F₁))
    (tendsto_canonWick_toLp hW F₂ hSch₂ (memLp_canonWickSeq_sys hW F₂))
    (tendsto_canonWick_toLp hW (subFourFlattening F₁ F₂) hSchSub
      (memLp_canonWickSeq_sys hW (subFourFlattening F₁ F₂)))
    fun m ω ↦ finiteCompressionWickChaos_sub W H₁ H₂
      (canonBasis ℋ m) (canonBasis 𝒞 m) (canonBasis ℰ m) ω

/-- Scalar homogeneity of `wickChaosOperator` almost everywhere. -/
theorem wickChaosOperator_smul_ae (c : ℝ) {H : FourLinearForm ℋ ℋ 𝒞 ℰ}
    (F : FourFlatteningSystem H) (hSch : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F)
    (hSchSmul : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r (smulFourFlattening c F) :=
      hasFourFlatteningSchatten_smul_exists c hSch) :
    wickChaosOperator hW (smulFourFlattening c F) hSchSmul =ᵐ[P]
      fun ω ↦ c • wickChaosOperator hW F hSch ω := by
  simp only [wickChaosOperator_def]
  exact limitLp_smul_ae c
    (memLp_canonWickSeq_sys hW F)
    (memLp_canonWickSeq_sys hW (smulFourFlattening c F))
    (tendsto_canonWick_toLp hW F hSch (memLp_canonWickSeq_sys hW F))
    (tendsto_canonWick_toLp hW (smulFourFlattening c F) hSchSmul
      (memLp_canonWickSeq_sys hW (smulFourFlattening c F)))
    fun m ω ↦ finiteCompressionWickChaos_smul W c H
      (canonBasis ℋ m) (canonBasis 𝒞 m) (canonBasis ℰ m) ω

/-- Continuous extension bound (`thm:four-abstract`) on same-family Wick differences. -/
theorem eLpNorm_opNorm_wickChaos_sub_le {H₁ H₂ : FourLinearForm ℋ ℋ 𝒞 ℰ}
    (F₁ : FourFlatteningSystem H₁) (F₂ : FourFlatteningSystem H₂)
    (hSch₁ : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F₁)
    (hSch₂ : ∃ r : ℝ, 2 ≤ r ∧ HasFourFlatteningSchatten r F₂) {p r : ℝ} (hp : 2 ≤ p)
    (hpr : p ≤ r) (hr1 : 1 ≤ r := by linarith) (hf1 : IsSchatten r hr1 (F₁.f1 - F₂.f1))
    (hf2 : IsSchatten r hr1 (F₁.f2 - F₂.f2)) (hf3 : IsSchatten r hr1 (F₁.f3 - F₂.f3))
    (hf4 : IsSchatten r hr1 (F₁.f4 - F₂.f4)) :
    (eLpNorm (fun ω ↦ ‖((wickChaosOperator hW F₁ hSch₁ ω :
        ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ)) : 𝒞 →L[ℝ] ℰ) -
      ((wickChaosOperator hW F₂ hSch₂ ω :
        ↥(compactOperator (RingHom.id ℝ) 𝒞 ℰ)) : 𝒞 →L[ℝ] ℰ)‖) (ENNReal.ofReal p) P).toReal ≤
      16 * r * (((schatten ℝ r hr1).gauge (F₁.f1 - F₂.f1)).toReal +
        ((schatten ℝ r hr1).gauge (F₁.f2 - F₂.f2)).toReal +
        ((schatten ℝ r hr1).gauge (F₁.f3 - F₂.f3)).toReal +
        ((schatten ℝ r hr1).gauge (F₁.f4 - F₂.f4)).toReal) :=
  eLpNorm_opNorm_sub_ae_le
      (wickChaosOperator_sub_ae hW F₁ F₂ hSch₁ hSch₂ _) <| by
    simpa only [subFourFlattening_f1, subFourFlattening_f2, subFourFlattening_f3,
      subFourFlattening_f4] using eLpNorm_opNorm_wickChaos_le hW
      (subFourFlattening F₁ F₂) (hasFourFlatteningSchatten_sub_exists hSch₁ hSch₂) hp hpr hr1
      ((subFourFlattening_f1 F₁ F₂).symm ▸ hf1) ((subFourFlattening_f2 F₁ F₂).symm ▸ hf2)
      ((subFourFlattening_f3 F₁ F₂).symm ▸ hf3) ((subFourFlattening_f4 F₁ F₂).symm ▸ hf4)

end WickTheorems

end WickExtension

end Papers.arxiv_2606_26065
