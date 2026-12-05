module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Bampouras, "Failure of
   Nehari's Theorem for Multiplicative Hankel Forms in Schatten Classes II", arXiv:2610.06728v1,
   https://arxiv.org/abs/2610.06728v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2610_06728.Defs

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.Analysis.InnerProductSpace.Schmidt

/-!
# Bohr Correspondence, Product Tori Haar Measures, Isometric Lifts, and Brevig–Perfekt Duality

This module establishes the foundational ingredients from Section 1 and the opening of Section 2
of Konstantinos Bampouras, *Failure of Nehari's Theorem for Multiplicative Hankel Forms in Schatten
Classes II* (`arXiv:2610.06728`):

1. **Bohr correspondence** (`bohrExponent_mul`, `inner_hankel_bohrIso_eq_multHankelForm`):
   multiplicativity of the prime-exponent bijection and identification of multiplicative Hankel
   forms on $\ell^2(\mathbb{N}_+)$ with Hankel forms on $H^2(\mathbb{T}^\infty)$.
2. **Product tori Haar measures** (`measurePreserving_sumElim_torusHaar`,
   `measurePreserving_piCongrLeft_torusHaar`, `measurePreserving_comp_emb_torusHaar`,
   `torusHaar_fin_eq_pi`): Fubini product decomposition, reindexing, coordinate projection, and
   identification of `torusHaar (Fin n)` with the product measure.
3. **Isometric Hardy and Hankel lifts** (`liftLp`, `liftHardy`, `liftHankelOp`): embedding
   $H^2(\mathbb{T}^{\iota_1})$ into $H^2(\mathbb{T}^{\iota_2})$ along an injection
   $\iota_1 \hookrightarrow \iota_2$, preserving the Hankel property and Schatten $p$-gauges.
4. **Brevig–Perfekt duality inequality** (`brevigPerfekt_duality_of_finite`,
   `brevigPerfekt_duality`): under the contradiction hypothesis that every $S^p$-Hankel operator on
   $H^2(\mathbb{T}^\infty)$ admits a bounded symbol, an open-mapping argument combined with
   tensor-power amplification yields the constant-free $H^1$–$S^p$ duality inequality on finite
   tori.

## Main declarations

- `Papers.«arxiv-2610.06728».bohrExponent_mul`,
  `Papers.«arxiv-2610.06728».inner_hankel_bohrIso_eq_multHankelForm`.
- `Papers.«arxiv-2610.06728».measurePreserving_sumElim_torusHaar`,
  `Papers.«arxiv-2610.06728».measurePreserving_piCongrLeft_torusHaar`,
  `Papers.«arxiv-2610.06728».measurePreserving_comp_emb_torusHaar`,
  `Papers.«arxiv-2610.06728».torusHaar_fin_eq_pi`.
- `Papers.«arxiv-2610.06728».liftLp`, `Papers.«arxiv-2610.06728».liftHardy`,
  `Papers.«arxiv-2610.06728».liftHankelOp`,
  `Papers.«arxiv-2610.06728».isHankelOperator_liftHankelOp`,
  `Papers.«arxiv-2610.06728».gauge_schatten_liftHankelOp`.
- `Papers.«arxiv-2610.06728».tensorLp2`, `Papers.«arxiv-2610.06728».tensorHardy`,
  `Papers.«arxiv-2610.06728».brevigPerfekt_duality_of_finite`,
  `Papers.«arxiv-2610.06728».brevigPerfekt_duality`.

## Source correspondence

- `TorusSchatten.tex` (`arXiv:2610.06728`, Section 1,
  lines 89–128; Section 2, lines 158–160).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_06728

open Filter MeasureTheory Set Submodule Topology
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace NNReal

/-! ### 1. Bohr Correspondence -/

/-- The Bohr prime-factorization bijection sends multiplication on $\mathbb{N}_+$ to addition
on $\mathbb{N}_0^{(\mathbb{N})}$. -/
theorem bohrExponent_mul (n m : ℕ+) :
    bohrExponent (n * m) = bohrExponent n + bohrExponent m := by
  ext k
  simp only [bohrExponent_apply, Finsupp.add_apply]
  have hm : (n * m).1 = n.1 * m.1 := rfl
  rw [hm, Nat.factorization_mul n.2.ne' m.2.ne', Finsupp.coe_add, Pi.add_apply]

private lemma finitelySupportedToLp_eq_sum (a : ℕ+ →₀ ℂ) :
    finitelySupportedToLp a = ∑ n ∈ a.support, lp.single 2 n (a n) := by
  classical
  ext k
  rw [finitelySupportedToLp_apply, lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.coeFn_single, Pi.single_apply]
  rw [Finset.sum_ite_eq]
  by_cases hk : k ∈ a.support
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    exact Finsupp.notMem_support_iff.mp hk

/-- Under the Bohr isomorphism, the Hankel form of an operator $T$ with symbol $\varrho$
coincides on finitely supported sequences with the multiplicative Hankel form of $\varrho$. -/
theorem inner_hankel_bohrIso_eq_multHankelForm (ϱ : ℕ+ → ℂ) (ϕ : Lp ℂ 2 (torusHaar ℕ))
    (hϕ : ∀ n : ℕ+, lpFourierCoeff ϕ (natFinsuppToInt ℕ (bohrExponent n)) = ϱ n)
    (T : HardySpace ℕ →L[ℂ] HardySpace ℕ) (hT : IsHankelOperator T ϕ) (a b : ℕ+ →₀ ℂ) :
    ⟪bohrIso (finitelySupportedToLp b), T (bohrIso (finitelySupportedToLp a))⟫_ℂ =
      multHankelForm ϱ a b := by
  rw [finitelySupportedToLp_eq_sum a, finitelySupportedToLp_eq_sum b, multHankelForm_def]
  simp_rw [map_sum, bohrIso_single, map_smul]
  rw [sum_inner (𝕜 := ℂ)]
  have h1 : (∑ m ∈ b.support, ⟪b m • hardyBasis ℕ (bohrExponent m),
        ∑ n ∈ a.support, a n • T (hardyBasis ℕ (bohrExponent n))⟫_ℂ) =
      ∑ m ∈ b.support, ∑ n ∈ a.support,
        a n * star (b m) *
          ⟪hardyBasis ℕ (bohrExponent m), T (hardyBasis ℕ (bohrExponent n))⟫_ℂ := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inner_sum (𝕜 := ℂ)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Submodule.coe_inner, SetLike.val_smul, SetLike.val_smul,
      inner_smul_left, inner_smul_right, ← Submodule.coe_inner, ← RCLike.star_def]
    ring
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [(isHankelOperator_iff T ϕ).mp hT (bohrExponent m) (bohrExponent n),
    add_comm (bohrExponent m) (bohrExponent n), ← bohrExponent_mul n m, hϕ (n * m)]
  ring

/-! ### 2. Haar Measure Fubini and Projection Equivalences -/

private lemma isHaarMeasure_prod_torusHaar (ι₁ ι₂ : Type*) [Countable ι₁] [Countable ι₂] :
    ((torusHaar ι₁).prod (torusHaar ι₂)).IsHaarMeasure := by
  have hmul : ((torusHaar ι₁).prod (torusHaar ι₂)).IsMulLeftInvariant :=
    ⟨fun p ↦ ((measurePreserving_mul_left (torusHaar ι₁) p.1).prod
      (measurePreserving_mul_left (torusHaar ι₂) p.2)).map_eq⟩
  have hopen : ((torusHaar ι₁).prod (torusHaar ι₂)).IsOpenPosMeasure := by
    refine ⟨fun W hW ⟨⟨x, y⟩, hxy⟩ ↦ ?_⟩
    obtain ⟨U, V, hUo, hVo, hxU, hyV, hUV⟩ := isOpen_prod_iff.mp hW x y hxy
    have hpos : 0 < (torusHaar ι₁) U * (torusHaar ι₂) V :=
      ENNReal.mul_pos (hUo.measure_pos _ ⟨x, hxU⟩).ne' (hVo.measure_pos _ ⟨y, hyV⟩).ne'
    rw [← Measure.prod_prod] at hpos
    exact (hpos.trans_le (measure_mono hUV)).ne'
  exact ⟨⟩

/-- Splitting a sum-indexed torus $\mathbb{T}^{\iota_1 \oplus \iota_2}$ into
$\mathbb{T}^{\iota_1} \times \mathbb{T}^{\iota_2}$ via `Sum.elim` is measure-preserving. -/
theorem measurePreserving_sumElim_torusHaar {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂] :
    MeasurePreserving (fun p : (ι₁ → Circle) × (ι₂ → Circle) ↦ Sum.elim p.1 p.2)
      ((torusHaar ι₁).prod (torusHaar ι₂)) (torusHaar (ι₁ ⊕ ι₂)) := by
  have := isHaarMeasure_prod_torusHaar ι₁ ι₂
  let φ : (ι₁ → Circle) × (ι₂ → Circle) →* (ι₁ ⊕ ι₂ → Circle) :=
    { toFun := fun p ↦ Sum.elim p.1 p.2
      map_one' := by ext x; cases x <;> rfl
      map_mul' := fun _ _ ↦ by ext x; cases x <;> rfl }
  refine φ.measurePreserving ?_ ?_ (by simp)
  · exact continuous_pi fun x ↦ match x with
      | Sum.inl i => (continuous_apply i).comp continuous_fst
      | Sum.inr j => (continuous_apply j).comp continuous_snd
  · exact fun z ↦ ⟨(z ∘ Sum.inl, z ∘ Sum.inr), by ext x; cases x <;> rfl⟩

private lemma measurePreserving_splitSum_torusHaar {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂] :
    MeasurePreserving (fun z : ι₁ ⊕ ι₂ → Circle ↦ (z ∘ Sum.inl, z ∘ Sum.inr))
      (torusHaar (ι₁ ⊕ ι₂)) ((torusHaar ι₁).prod (torusHaar ι₂)) := by
  have := isHaarMeasure_prod_torusHaar ι₁ ι₂
  let φ : (ι₁ ⊕ ι₂ → Circle) →* (ι₁ → Circle) × (ι₂ → Circle) :=
    { toFun := fun z ↦ (z ∘ Sum.inl, z ∘ Sum.inr)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  refine φ.measurePreserving
    ((continuous_pi fun _ ↦ continuous_apply _).prodMk (continuous_pi fun _ ↦ continuous_apply _))
    (fun p ↦ ⟨Sum.elim p.1 p.2, by ext i <;> rfl⟩) (by simp)

/-- Reindexing a product torus along an equivalence preserves normalized Haar measure. -/
theorem measurePreserving_piCongrLeft_torusHaar {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂]
    (e : ι₁ ≃ ι₂) :
    MeasurePreserving (fun z : ι₂ → Circle ↦ z ∘ e) (torusHaar ι₂) (torusHaar ι₁) := by
  let φ : (ι₂ → Circle) →* (ι₁ → Circle) :=
    { toFun := fun z ↦ z ∘ e, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  refine φ.measurePreserving (continuous_pi fun i ↦ continuous_apply (e i)) ?_ (by simp)
  exact fun w ↦ ⟨w ∘ e.symm, by dsimp only [φ]; ext i; simp⟩

/-- Projecting a product torus onto an embedded index subset preserves normalized Haar measure. -/
theorem measurePreserving_comp_emb_torusHaar {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂]
    (e : ι₁ ↪ ι₂) :
    MeasurePreserving (fun z : ι₂ → Circle ↦ z ∘ e) (torusHaar ι₂) (torusHaar ι₁) := by
  classical
  let φ : (ι₂ → Circle) →* (ι₁ → Circle) :=
    { toFun := fun z ↦ z ∘ e, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  refine φ.measurePreserving (continuous_pi fun i ↦ continuous_apply (e i)) ?_ (by simp)
  exact fun w ↦
    ⟨Function.extend e w (fun _ ↦ 1),
      funext fun i ↦ by
        change Function.extend e w (fun _ ↦ 1) (e i) = w i
        exact e.injective.extend_apply w _ i⟩

/-- Normalized Haar measure on the finite torus $\mathbb{T}^n$ agrees with the $n$-fold
product measure of normalized Haar measure on $\mathbb{T}$. -/
theorem torusHaar_fin_eq_pi (n : ℕ) :
    torusHaar (Fin n) = Measure.pi (fun _ : Fin n ↦ TauCeti.haarProb Circle) := by
  have : (Measure.pi (fun _ : Fin n ↦ TauCeti.haarProb Circle)).IsHaarMeasure := ⟨⟩
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure (torusHaar (Fin n)) _

private lemma integral_comp_mp {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β}
    {φ : α → β} (hφ : MeasurePreserving φ μ ν) {g : β → E} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (φ x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hφ.map_eq, integral_map hφ.measurable.aemeasurable (by rwa [hφ.map_eq])]

/-! ### 3. Finite-to-Infinite Hardy and Hankel Isometric Lift -/

/-- Isometric embedding of $L^p(\mathbb{T}^{\iota_1})$ into $L^p(\mathbb{T}^{\iota_2})$
induced by an index embedding $e : \iota_1 \hookrightarrow \iota_2$. -/
def liftLp {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂] (e : ι₁ ↪ ι₂) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : Lp ℂ p (torusHaar ι₁) →ₗᵢ[ℂ] Lp ℂ p (torusHaar ι₂) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun z : ι₂ → Circle ↦ z ∘ e)
    (measurePreserving_comp_emb_torusHaar e)

theorem liftLp_def {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂] (e : ι₁ ↪ ι₂) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] :
    liftLp e p =
      Lp.compMeasurePreservingₗᵢ ℂ (fun z : ι₂ → Circle ↦ z ∘ e)
        (measurePreserving_comp_emb_torusHaar e) := by
  rw [liftLp]

@[simp]
theorem liftLp_apply {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂] (e : ι₁ ↪ ι₂) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (f : Lp ℂ p (torusHaar ι₁)) :
    liftLp e p f =
      Lp.compMeasurePreserving (fun z : ι₂ → Circle ↦ z ∘ e)
        (measurePreserving_comp_emb_torusHaar e) f := by
  rw [liftLp_def, Lp.compMeasurePreservingₗᵢ_apply]

private lemma torusChar_mapDomain {ι₁ ι₂ : Type*} (e : ι₁ → ι₂) (β : ι₁ →₀ ℤ)
    (z : ι₂ → Circle) :
    torusChar (β.mapDomain e) z = torusChar β (z ∘ e) := by
  rw [torusChar_apply, torusChar_apply,
    Finsupp.prod_mapDomain_index (fun _ ↦ zpow_zero _) (fun _ a b ↦ zpow_add _ a b)]
  rfl

private lemma natFinsuppToInt_mapDomain {ι₁ ι₂ : Type*} (e : ι₁ ↪ ι₂) (α : ι₁ →₀ ℕ) :
    natFinsuppToInt ι₂ (α.mapDomain e) = (natFinsuppToInt ι₁ α).mapDomain e := by
  classical
  ext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    simp only [natFinsuppToInt_apply]
    rw [Finsupp.mapDomain_apply_of_injective e.injective α i,
      Finsupp.mapDomain_apply_of_injective e.injective _ i, natFinsuppToInt_apply]
  · simp [natFinsuppToInt_apply, Finsupp.mapDomain_of_notMem_range _ _ hj]

private lemma finsupp_eq_mapDomain_comapDomain {ι₁ ι₂ M : Type*} [AddCommMonoid M]
    (e : ι₁ ↪ ι₂) (γ : ι₂ →₀ M) (h : ∀ k, k ∉ Set.range e → γ k = 0) :
    (γ.comapDomain e e.injective.injOn).mapDomain e = γ := by
  ext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := hj
    rw [Finsupp.mapDomain_apply_of_injective e.injective, Finsupp.comapDomain_apply]
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hj, h j hj]

/-- Pushing a frequency $\beta \in \mathbb{Z}^{(\iota_1)}$ forward along $e$ preserves the
corresponding Fourier coefficient under `liftLp`. -/
theorem lpFourierCoeff_liftLp_mapDomain {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂]
    (e : ι₁ ↪ ι₂) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Lp ℂ p (torusHaar ι₁)) (β : ι₁ →₀ ℤ) :
    lpFourierCoeff (liftLp e p f) (β.mapDomain e) = lpFourierCoeff f β := by
  rw [lpFourierCoeff_def, lpFourierCoeff_def, torusFourierCoeff_def, torusFourierCoeff_def]
  have hcomp : (liftLp e p f : (ι₂ → Circle) → ℂ) =ᵐ[torusHaar ι₂]
      fun z ↦ (f : (ι₁ → Circle) → ℂ) (z ∘ e) := by
    rw [liftLp_apply]
    exact Lp.coeFn_compMeasurePreserving f (measurePreserving_comp_emb_torusHaar e)
  have hmeas : AEStronglyMeasurable
      (fun w : ι₁ → Circle ↦ star (torusChar β w : ℂ) * (f : (ι₁ → Circle) → ℂ) w)
      (torusHaar ι₁) :=
    (continuous_star.comp (continuous_subtype_val.comp
      (map_continuous (torusChar β)))).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)
  calc ∫ z : ι₂ → Circle,
        star (torusChar (β.mapDomain e) z : ℂ) * (liftLp e p f : (ι₂ → Circle) → ℂ) z
        ∂torusHaar ι₂
      = ∫ z : ι₂ → Circle,
          star (torusChar β (z ∘ e) : ℂ) * (f : (ι₁ → Circle) → ℂ) (z ∘ e) ∂torusHaar ι₂ := by
        refine integral_congr_ae (hcomp.mono fun z hz ↦ ?_)
        dsimp only
        rw [torusChar_mapDomain, hz]
    _ = ∫ w : ι₁ → Circle, star (torusChar β w : ℂ) * (f : (ι₁ → Circle) → ℂ) w
          ∂torusHaar ι₁ :=
        integral_comp_mp (measurePreserving_comp_emb_torusHaar e) hmeas

/-- Any Fourier coefficient of `liftLp e p f` at a multi-index with a nonzero coordinate outside
`Set.range e` vanishes. -/
theorem lpFourierCoeff_liftLp_eq_zero {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂]
    (e : ι₁ ↪ ι₂) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : Lp ℂ p (torusHaar ι₁)) (γ : ι₂ →₀ ℤ)
    (hγ : ∃ k : ι₂, k ∉ Set.range e ∧ γ k ≠ 0) :
    lpFourierCoeff (liftLp e p f) γ = 0 := by
  classical
  obtain ⟨k, hk_not, hk_ne⟩ := hγ
  let c : Circle := Circle.exp (Real.pi / (γ k : ℝ))
  have hc_pow : c ^ γ k = Circle.exp Real.pi := by
    have hcast : (γ k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk_ne
    dsimp only [c]
    rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ hcast]
  have hc_ne : star ((c ^ γ k : Circle) : ℂ) ≠ 1 := by
    rw [hc_pow]
    intro heq
    apply Circle.exp_pi_ne_one
    apply Subtype.ext
    simpa [Circle.coe_one] using congrArg star heq
  let g : ι₂ → Circle := Function.update 1 k c
  have hge : ∀ z : ι₂ → Circle, (g * z) ∘ e = z ∘ e := fun z ↦ funext fun i ↦ by
    have hne : e i ≠ k := fun he ↦ hk_not ⟨i, he⟩
    simp [g, Function.update_of_ne hne]
  have hchar_g : torusChar γ g = c ^ γ k := by
    rw [torusChar_apply, Finsupp.prod, Finset.prod_eq_single k]
    · simp [g]
    · intro j _ hjk
      simp [g, Function.update_of_ne hjk]
    · intro hk_supp
      exfalso
      exact hk_supp (Finsupp.mem_support_iff.mpr hk_ne)
  have hcomp : (liftLp e p f : (ι₂ → Circle) → ℂ) =ᵐ[torusHaar ι₂]
      fun z ↦ (f : (ι₁ → Circle) → ℂ) (z ∘ e) := by
    rw [liftLp_apply]
    exact Lp.coeFn_compMeasurePreserving f (measurePreserving_comp_emb_torusHaar e)
  have hcomp_g := (measurePreserving_mul_left (torusHaar ι₂) g).quasiMeasurePreserving.ae_eq_comp
    hcomp
  let F : (ι₂ → Circle) → ℂ :=
    fun z ↦ star (torusChar γ z : ℂ) * (liftLp e p f : (ι₂ → Circle) → ℂ) z
  have hshift : ∫ z : ι₂ → Circle, F (g * z) ∂torusHaar ι₂ =
      star ((c ^ γ k : Circle) : ℂ) * lpFourierCoeff (liftLp e p f) γ := by
    rw [lpFourierCoeff_def, torusFourierCoeff_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hcomp, hcomp_g] with z hz hgz
    dsimp only [Function.comp_apply, F] at hgz ⊢
    rw [hz, hgz, hge z, map_mul, Circle.coe_mul, hchar_g, star_mul']
    ring
  have heq : star ((c ^ γ k : Circle) : ℂ) * lpFourierCoeff (liftLp e p f) γ =
      lpFourierCoeff (liftLp e p f) γ := by
    rw [← hshift, integral_mul_left_eq_self F g]
    dsimp only [F]
    rw [lpFourierCoeff_def, torusFourierCoeff_def]
  have hmul : (star ((c ^ γ k : Circle) : ℂ) - 1) * lpFourierCoeff (liftLp e p f) γ = 0 := by
    linear_combination heq
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hc_ne)

private lemma mem_hardyLpSubmodule_liftLp {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂]
    (e : ι₁ ↪ ι₂) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : HardyLpSpace ι₁ p) :
    liftLp e p f.val ∈ hardyLpSubmodule ι₂ p := by
  classical
  rw [mem_hardyLpSubmodule_iff]
  intro γ hγ
  by_cases h_out : ∃ k : ι₂, k ∉ Set.range e ∧ γ k ≠ 0
  · exact lpFourierCoeff_liftLp_eq_zero e p f.val γ h_out
  · push Not at h_out
    let β : ι₁ →₀ ℤ := γ.comapDomain e e.injective.injOn
    have hγ_eq : β.mapDomain e = γ := finsupp_eq_mapDomain_comapDomain e γ h_out
    have hβ_not : β ∉ Set.range (natFinsuppToInt ι₁) := by
      rw [mem_range_natFinsuppToInt_iff] at hγ ⊢
      push Not at hγ ⊢
      obtain ⟨j, hj⟩ := hγ
      have hj_in : j ∈ Set.range e := by
        by_contra hnot
        have := h_out j hnot
        omega
      obtain ⟨i, rfl⟩ := hj_in
      exact ⟨i, by simpa [β, Finsupp.comapDomain_apply] using hj⟩
    rw [← hγ_eq, lpFourierCoeff_liftLp_mapDomain]
    exact (mem_hardyLpSubmodule_iff f.val).mp f.property β hβ_not

/-- Isometric embedding of $H^2(\mathbb{T}^{\iota_1})$ into $H^2(\mathbb{T}^{\iota_2})$
induced by an index embedding $e : \iota_1 \hookrightarrow \iota_2$. -/
def liftHardy {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂] (e : ι₁ ↪ ι₂) :
    HardySpace ι₁ →ₗᵢ[ℂ] HardySpace ι₂ where
  toFun f := ⟨liftLp e 2 f.val, mem_hardyLpSubmodule_liftLp e 2 f⟩
  map_add' f g := Subtype.ext ((liftLp e 2).map_add f.val g.val)
  map_smul' c f := Subtype.ext ((liftLp e 2).map_smul c f.val)
  norm_map' f := (liftLp e 2).norm_map f.val

theorem liftHardy_def {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂] (e : ι₁ ↪ ι₂)
    (f : HardySpace ι₁) :
    (liftHardy e f : Lp ℂ 2 (torusHaar ι₂)) = liftLp e 2 f.val := by
  rw [liftHardy]
  rfl

/-- Lifting a monomial basis vector $z^\alpha$ along $e$ yields $z^{e_*\alpha}$. -/
@[simp]
theorem liftHardy_hardyBasis {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂] (e : ι₁ ↪ ι₂)
    (α : ι₁ →₀ ℕ) :
    liftHardy e (hardyBasis ι₁ α) = hardyBasis ι₂ (α.mapDomain e) := by
  classical
  apply (hardyBasis ι₂).repr.injective
  ext β
  rw [hardyBasis_repr, liftHardy_def, (hardyBasis ι₂).repr_self, lp.coeFn_single,
    Pi.single_apply]
  by_cases h_out : ∃ k : ι₂, k ∉ Set.range e ∧ β k ≠ 0
  · obtain ⟨k, hk_not, hk_ne⟩ := h_out
    rw [lpFourierCoeff_liftLp_eq_zero e 2 _ _
      ⟨k, hk_not, by simp [natFinsuppToInt_apply, hk_ne]⟩]
    have hne : α.mapDomain e ≠ β := fun heq ↦ hk_ne <| by
      have hk0 : (α.mapDomain e) k = 0 := Finsupp.mapDomain_of_notMem_range _ _ hk_not
      rw [← heq, hk0]
    exact (ite_eq_right_iff.mpr fun h ↦ (hne h.symm).elim).symm
  · push Not at h_out
    let β₀ : ι₁ →₀ ℕ := β.comapDomain e e.injective.injOn
    have hβ_eq : β₀.mapDomain e = β := finsupp_eq_mapDomain_comapDomain e β h_out
    rw [← hβ_eq, natFinsuppToInt_mapDomain, lpFourierCoeff_liftLp_mapDomain,
      ← hardyBasis_repr, (hardyBasis ι₁).repr_self, lp.coeFn_single, Pi.single_apply]
    have hiff : α = β₀ ↔ α.mapDomain e = β₀.mapDomain e :=
      ⟨fun h ↦ h ▸ rfl, fun h ↦ by
        ext i
        have hi := DFunLike.congr_fun h (e i)
        rwa [Finsupp.mapDomain_apply_of_injective e.injective,
          Finsupp.mapDomain_apply_of_injective e.injective] at hi⟩
    simp only [hiff, eq_comm]

private lemma liftHardy_adjoint_liftHardy {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂]
    (e : ι₁ ↪ ι₂) (f : HardySpace ι₁) :
    (liftHardy e).toContinuousLinearMap.adjoint (liftHardy e f) = f := by
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (liftHardy e).inner_map_map g f

private lemma liftHardy_adjoint_hardyBasis_of_mem {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂]
    (e : ι₁ ↪ ι₂) (α : ι₁ →₀ ℕ) :
    (liftHardy e).toContinuousLinearMap.adjoint (hardyBasis ι₂ (α.mapDomain e)) =
      hardyBasis ι₁ α := by
  rw [← liftHardy_hardyBasis e α, liftHardy_adjoint_liftHardy]

private lemma liftHardy_adjoint_hardyBasis_of_notin {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂]
    (e : ι₁ ↪ ι₂) (β : ι₂ →₀ ℕ) (hβ : ∃ k : ι₂, k ∉ Set.range e ∧ β k ≠ 0) :
    (liftHardy e).toContinuousLinearMap.adjoint (hardyBasis ι₂ β) = 0 := by
  apply ext_inner_left ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
  have h1 : ⟪hardyBasis ι₂ β, liftHardy e g⟫_ℂ =
      lpFourierCoeff (liftLp e 2 g.val) (natFinsuppToInt ι₂ β) := by
    rw [← HilbertBasis.repr_apply_apply (b := hardyBasis ι₂), hardyBasis_repr, liftHardy_def]
  change ⟪(liftHardy e g : Lp ℂ 2 (torusHaar ι₂)),
    (hardyBasis ι₂ β : Lp ℂ 2 (torusHaar ι₂))⟫_ℂ = 0
  rw [← inner_conj_symm]
  have h1' : ⟪(hardyBasis ι₂ β : Lp ℂ 2 (torusHaar ι₂)),
      (liftHardy e g : Lp ℂ 2 (torusHaar ι₂))⟫_ℂ =
      lpFourierCoeff (liftLp e 2 g.val) (natFinsuppToInt ι₂ β) := h1
  obtain ⟨k, hk_not, hk_ne⟩ := hβ
  rw [h1', lpFourierCoeff_liftLp_eq_zero e 2 g.val (natFinsuppToInt ι₂ β)
    ⟨k, hk_not, by simp [natFinsuppToInt_apply, hk_ne]⟩, map_zero]

/-- Compression of a Hankel operator $T$ on $H^2(\mathbb{T}^{\iota_1})$ to
$H^2(\mathbb{T}^{\iota_2})$ along an index embedding $e : \iota_1 \hookrightarrow \iota_2$. -/
def liftHankelOp {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂] (e : ι₁ ↪ ι₂)
    (T : HardySpace ι₁ →L[ℂ] HardySpace ι₁) : HardySpace ι₂ →L[ℂ] HardySpace ι₂ :=
  (liftHardy e).toContinuousLinearMap ∘L T ∘L (liftHardy e).toContinuousLinearMap.adjoint

theorem liftHankelOp_def {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂] (e : ι₁ ↪ ι₂)
    (T : HardySpace ι₁ →L[ℂ] HardySpace ι₁) :
    liftHankelOp e T =
      (liftHardy e).toContinuousLinearMap ∘L T ∘L (liftHardy e).toContinuousLinearMap.adjoint := by
  rw [liftHankelOp]

/-- Lifting a Hankel operator with symbol $\phi$ yields a Hankel operator with lifted symbol
`liftLp e 2 ϕ`. -/
theorem isHankelOperator_liftHankelOp {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂] (e : ι₁ ↪ ι₂)
    {T : HardySpace ι₁ →L[ℂ] HardySpace ι₁} {ϕ : Lp ℂ 2 (torusHaar ι₁)}
    (hT : IsHankelOperator T ϕ) :
    IsHankelOperator (liftHankelOp e T) (liftLp e 2 ϕ) := by
  classical
  rw [isHankelOperator_iff] at hT ⊢
  intro α β
  rw [liftHankelOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_left]
  by_cases hα : ∃ k : ι₂, k ∉ Set.range e ∧ α k ≠ 0
  · obtain ⟨k, hk_not, hk_ne⟩ := hα
    rw [liftHardy_adjoint_hardyBasis_of_notin e α ⟨k, hk_not, hk_ne⟩, inner_zero_left]
    have hsum : (natFinsuppToInt ι₂ (α + β)) k ≠ 0 := by
      simp [natFinsuppToInt_apply]; omega
    exact (lpFourierCoeff_liftLp_eq_zero e 2 ϕ _ ⟨k, hk_not, hsum⟩).symm
  · by_cases hβ : ∃ k : ι₂, k ∉ Set.range e ∧ β k ≠ 0
    · obtain ⟨k, hk_not, hk_ne⟩ := hβ
      rw [liftHardy_adjoint_hardyBasis_of_notin e β ⟨k, hk_not, hk_ne⟩, map_zero,
        inner_zero_right]
      have hsum : (natFinsuppToInt ι₂ (α + β)) k ≠ 0 := by
        simp [natFinsuppToInt_apply]; omega
      exact (lpFourierCoeff_liftLp_eq_zero e 2 ϕ _ ⟨k, hk_not, hsum⟩).symm
    · push Not at hα hβ
      let α₀ : ι₁ →₀ ℕ := α.comapDomain e e.injective.injOn
      let β₀ : ι₁ →₀ ℕ := β.comapDomain e e.injective.injOn
      have hα_eq : α₀.mapDomain e = α := finsupp_eq_mapDomain_comapDomain e α hα
      have hβ_eq : β₀.mapDomain e = β := finsupp_eq_mapDomain_comapDomain e β hβ
      rw [← hα_eq, ← hβ_eq, liftHardy_adjoint_hardyBasis_of_mem,
        liftHardy_adjoint_hardyBasis_of_mem, hT α₀ β₀, ← Finsupp.mapDomain_add,
        natFinsuppToInt_mapDomain, lpFourierCoeff_liftLp_mapDomain]

section
universe u

/-- Lifting a Hankel operator along an index embedding preserves its Schatten $p$-gauge. -/
theorem gauge_schatten_liftHankelOp {ι₁ ι₂ : Type u} [Countable ι₁] [Countable ι₂] (e : ι₁ ↪ ι₂)
    {p : ℝ} (hp : 1 ≤ p) (T : HardySpace ι₁ →L[ℂ] HardySpace ι₁) :
    (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge (liftHankelOp e T) =
      (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge T := by
  let Φ := TauCeti.OperatorIdealFamily.schatten.{0, u, u} ℂ p hp
  let V : HardySpace ι₁ →L[ℂ] HardySpace ι₂ := (liftHardy e).toContinuousLinearMap
  have hV : ‖V‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr (liftHardy e).norm_toContinuousLinearMap_le
  have hVa : ‖V.adjoint‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ContinuousLinearMap.adjoint.norm_map]
    exact ENNReal.ofReal_le_one.mpr (liftHardy e).norm_toContinuousLinearMap_le
  have hle₁ : Φ.gauge (liftHankelOp e T) ≤ Φ.gauge T := by
    have hstep := Φ.gauge_comp_le V T V.adjoint
    rw [← liftHankelOp_def] at hstep
    calc Φ.gauge (liftHankelOp e T)
        ≤ ‖V‖ₑ * Φ.gauge T * ‖V.adjoint‖ₑ := hstep
      _ ≤ 1 * Φ.gauge T * 1 := by gcongr
      _ = Φ.gauge T := by simp
  have hT_eq : T = V.adjoint ∘L (liftHankelOp e T) ∘L V := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [liftHankelOp_def]
    simp only [ContinuousLinearMap.comp_apply]
    dsimp only [V]
    simp only [LinearIsometry.coe_toContinuousLinearMap]
    rw [liftHardy_adjoint_liftHardy, liftHardy_adjoint_liftHardy]
  let W : HardySpace ι₂ →L[ℂ] HardySpace ι₁ := V.adjoint
  let A : HardySpace ι₂ →L[ℂ] HardySpace ι₂ := liftHankelOp e T
  have hle₂ : Φ.gauge T ≤ Φ.gauge (liftHankelOp e T) := by
    have hstep := Φ.gauge_comp_le W A V
    have hT_eq' : T = W ∘L A ∘L V := hT_eq
    rw [← hT_eq'] at hstep
    calc Φ.gauge T
        ≤ ‖W‖ₑ * Φ.gauge A * ‖V‖ₑ := hstep
      _ ≤ 1 * Φ.gauge A * 1 := by gcongr
      _ = Φ.gauge (liftHankelOp e T) := by simp [A]
  exact le_antisymm hle₁ hle₂

end

/-! ### 4. Brevig–Perfekt Duality Inequality -/

private lemma gauge_lt_top_of_isSchatten {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {p : ℝ} {hp : 1 ≤ p} {T : H →L[ℂ] H}
    (hT : TauCeti.IsSchatten p hp T) :
    (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge T < ∞ := by
  simpa only [TauCeti.OperatorIdealFamily.operatorGauge_apply] using
    TauCeti.OperatorGauge.mem_finiteSubmodule.mp hT

private def hankelCondCLM (p : ℝ) (hp : 1 ≤ p) (α β : ℕ →₀ ℕ) :
    TauCeti.SchattenEnd ℂ (HardySpace ℕ) p hp →L[ℂ] ℂ :=
  (innerSL ℂ (hardyBasis ℕ α)).comp
      ((ContinuousLinearMap.apply ℂ (HardySpace ℕ) (hardyBasis ℕ β)).comp
        (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _)) -
    (innerSL ℂ (hardyBasis ℕ (α + β))).comp
      ((ContinuousLinearMap.apply ℂ (HardySpace ℕ) (hardyBasis ℕ 0)).comp
        (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _))

private lemma hankelCondCLM_apply (p : ℝ) (hp : 1 ≤ p) (α β : ℕ →₀ ℕ)
    (T : TauCeti.SchattenEnd ℂ (HardySpace ℕ) p hp) :
    hankelCondCLM p hp α β T =
      ⟪hardyBasis ℕ α, T.toContinuousLinearMap (hardyBasis ℕ β)⟫_ℂ -
        ⟪hardyBasis ℕ (α + β), T.toContinuousLinearMap (hardyBasis ℕ 0)⟫_ℂ := by
  rw [hankelCondCLM]
  simp [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply]

private def hankelSchattenSubmodule (p : ℝ) (hp : 1 ≤ p) :
    Submodule ℂ (TauCeti.SchattenEnd ℂ (HardySpace ℕ) p hp) where
  carrier := {T | ∀ α β : ℕ →₀ ℕ, hankelCondCLM p hp α β T = 0}
  zero_mem' α β := by simp [hankelCondCLM_apply]
  add_mem' {S T} hS hT α β := by simp [map_add, hS α β, hT α β]
  smul_mem' c {T} hT α β := by simp [map_smul, hT α β]

private lemma isClosed_hankelSchattenSubmodule (p : ℝ) (hp : 1 ≤ p) :
    IsClosed (hankelSchattenSubmodule p hp : Set (TauCeti.SchattenEnd ℂ (HardySpace ℕ) p hp)) := by
  have heq : (hankelSchattenSubmodule p hp : Set (TauCeti.SchattenEnd ℂ (HardySpace ℕ) p hp)) =
      ⋂ q : (ℕ →₀ ℕ) × (ℕ →₀ ℕ), (hankelCondCLM p hp q.1 q.2) ⁻¹' {0} := by
    ext T
    simp [hankelSchattenSubmodule]
  rw [heq]
  exact isClosed_iInter fun q ↦ isClosed_singleton.preimage (hankelCondCLM p hp q.1 q.2).continuous

private lemma mem_hankelSchattenSubmodule_iff (p : ℝ) (hp : 1 ≤ p)
    (T : TauCeti.SchattenEnd ℂ (HardySpace ℕ) p hp) :
    T ∈ hankelSchattenSubmodule p hp ↔
      ∃ ϕ : Lp ℂ 2 (torusHaar ℕ), IsHankelOperator T.toContinuousLinearMap ϕ := by
  refine ⟨fun hT ↦ ⟨(T.toContinuousLinearMap (hardyBasis ℕ 0)).val, ?_⟩, fun ⟨ϕ, hϕ⟩ α β ↦ ?_⟩
  · rw [isHankelOperator_iff]
    intro α β
    have h0 := hT α β
    rw [hankelCondCLM_apply, sub_eq_zero] at h0
    rw [h0, ← HilbertBasis.repr_apply_apply, hardyBasis_repr]
  · rw [hankelCondCLM_apply, sub_eq_zero]
    rw [isHankelOperator_iff] at hϕ
    rw [hϕ α β, hϕ (α + β) 0, add_zero]

private lemma exists_symbol_bound_of_nehari {p : ℝ} (hp : 1 ≤ p)
    (hNehari : ∀ T : HardySpace ℕ →L[ℂ] HardySpace ℕ, ∀ ϕ : Lp ℂ 2 (torusHaar ℕ),
      IsHankelOperator T ϕ → TauCeti.IsSchatten p hp T → AdmitsBoundedSymbol T) :
    ∃ C > 0, ∀ T : HardySpace ℕ →L[ℂ] HardySpace ℕ, ∀ ϕ : Lp ℂ 2 (torusHaar ℕ),
      IsHankelOperator T ϕ → TauCeti.IsSchatten p hp T →
      ∃ ψ : Lp ℂ ∞ (torusHaar ℕ),
        hankelOfLInf ℕ ψ = T ∧
          ‖ψ‖ ≤ C * ((TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge T).toReal := by
  let H := ↥(hankelSchattenSubmodule p hp)
  have : CompleteSpace H := (isClosed_hankelSchattenSubmodule p hp).completeSpace_coe
  let incl : TauCeti.SchattenEnd ℂ (HardySpace ℕ) p hp →L[ℂ] (HardySpace ℕ →L[ℂ] HardySpace ℕ) :=
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL
      ((TauCeti.OperatorIdealFamily.schatten.{0, 0, 0} ℂ p hp).operatorGauge
        (HardySpace ℕ) (HardySpace ℕ))
  let L₁ : Lp ℂ ∞ (torusHaar ℕ) × H →L[ℂ] (HardySpace ℕ →L[ℂ] HardySpace ℕ) :=
    (hankelOfLInf ℕ).comp (ContinuousLinearMap.fst ℂ (Lp ℂ ∞ (torusHaar ℕ)) H)
  let L₂ : Lp ℂ ∞ (torusHaar ℕ) × H →L[ℂ] (HardySpace ℕ →L[ℂ] HardySpace ℕ) :=
    (incl.comp (hankelSchattenSubmodule p hp).subtypeL).comp
      (ContinuousLinearMap.snd ℂ (Lp ℂ ∞ (torusHaar ℕ)) H)
  let G : Submodule ℂ (Lp ℂ ∞ (torusHaar ℕ) × H) :=
    LinearMap.eqLocus L₁.toLinearMap L₂.toLinearMap
  have hG_closed : IsClosed (G : Set (Lp ℂ ∞ (torusHaar ℕ) × H)) :=
    isClosed_eq L₁.continuous L₂.continuous
  have : CompleteSpace ↥G := hG_closed.completeSpace_coe
  let sndMap : ↥G →L[ℂ] H := (ContinuousLinearMap.snd ℂ (Lp ℂ ∞ (torusHaar ℕ)) H).comp G.subtypeL
  have hsurj : Function.Surjective sndMap := by
    intro T
    obtain ⟨ϕ, hϕ⟩ := (mem_hankelSchattenSubmodule_iff p hp T.1).mp T.2
    obtain ⟨ψ, hψ⟩ := (admitsBoundedSymbol_iff _).mp
      (hNehari T.1.toContinuousLinearMap ϕ hϕ T.1.mem_finiteSubmodule)
    have hmem : (ψ, T) ∈ G := by
      change hankelOfLInf ℕ ψ = incl T.1
      rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply, hψ]
    exact ⟨⟨(ψ, T), hmem⟩, rfl⟩
  obtain ⟨C, hC0, hC⟩ := sndMap.exists_preimage_norm_le hsurj
  refine ⟨C, hC0, fun T ϕ hT hTs ↦ ?_⟩
  let Tc : TauCeti.SchattenEnd ℂ (HardySpace ℕ) p hp := ⟨T, hTs⟩
  let Th : H := ⟨Tc, (mem_hankelSchattenSubmodule_iff p hp Tc).mpr ⟨ϕ, hT⟩⟩
  obtain ⟨⟨⟨ψ, T'⟩, hmem⟩, hsnd, hnorm⟩ := hC Th
  have hT' : T' = Th := hsnd
  subst hT'
  have hψ_eq : hankelOfLInf ℕ ψ = T := by
    have h0 : hankelOfLInf ℕ ψ = incl Tc := hmem
    rwa [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply] at h0
  refine ⟨ψ, hψ_eq, ?_⟩
  have hψ_norm : ‖ψ‖ ≤ ‖(⟨(ψ, Th), hmem⟩ : ↥G)‖ := le_max_left _ _
  have hTh_norm : ‖Th‖ = ((TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge T).toReal := by
    change ‖Tc‖ = _
    rw [TauCeti.SchattenSpace.norm_def]
  exact hψ_norm.trans (hnorm.trans (by rw [hTh_norm]))

private lemma ae_norm_le_norm_of_lpTop {ι : Type*} [Countable ι] (ψ : Lp ℂ ∞ (torusHaar ι)) :
    ∀ᵐ z ∂torusHaar ι, ‖(ψ : (ι → Circle) → ℂ) z‖ ≤ ‖ψ‖ := by
  filter_upwards
    [ae_le_eLpNormEssSup (f := (ψ : (ι → Circle) → ℂ)) (μ := torusHaar ι)] with z hz
  have hle :
      ‖(ψ : (ι → Circle) → ℂ) z‖ₑ ≤ eLpNorm (ψ : (ι → Circle) → ℂ) ∞ (torusHaar ι) :=
    hz.trans eLpNormEssSup_le_eLpNorm_top
  simpa [Lp.norm_def, ← ofReal_norm] using ENNReal.toReal_mono (Lp.eLpNorm_ne_top ψ) hle

private lemma clm_eq_on_hilbertBasis {H E : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {s : Type*} (b : HilbertBasis s ℂ H) (L₁ L₂ : H →L[ℂ] E) (h : ∀ i, L₁ (b i) = L₂ (b i))
    (z : H) : L₁ z = L₂ z := by
  have hsum := b.hasSum_repr z
  refine tendsto_nhds_unique (L₁.continuous.continuousAt.tendsto.comp hsum)
    ((L₂.continuous.continuousAt.tendsto.comp hsum).congr fun S ↦ ?_)
  simp only [Function.comp_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h i]

private lemma integrable_inner_lpTop_lpTwo {ι : Type*} [Countable ι]
    (ψ : Lp ℂ ∞ (torusHaar ι)) (g : Lp ℂ 2 (torusHaar ι)) :
    Integrable
      (fun z : ι → Circle ↦ ⟪(ψ : (ι → Circle) → ℂ) z, (g : (ι → Circle) → ℂ) z⟫_ℂ)
      (torusHaar ι) := by
  refine Integrable.mono' (((Lp.memLp g).integrable one_le_two).norm.const_mul ‖ψ‖)
    ((Lp.aestronglyMeasurable ψ).inner (Lp.aestronglyMeasurable g)) ?_
  filter_upwards [ae_norm_le_norm_of_lpTop ψ] with z hz
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))

private lemma norm_integral_inner_lpTop_le {ι : Type*} [Countable ι]
    (ψ : Lp ℂ ∞ (torusHaar ι)) (g : Lp ℂ 2 (torusHaar ι)) :
    ‖∫ z : ι → Circle, ⟪(ψ : (ι → Circle) → ℂ) z, (g : (ι → Circle) → ℂ) z⟫_ℂ ∂torusHaar ι‖ ≤
      ‖ψ‖ * ∫ z : ι → Circle, ‖(g : (ι → Circle) → ℂ) z‖ ∂torusHaar ι := by
  have hint : Integrable
      (fun z : ι → Circle ↦ ‖ψ‖ * ‖(g : (ι → Circle) → ℂ) z‖) (torusHaar ι) :=
    ((Lp.memLp g).integrable one_le_two).norm.const_mul ‖ψ‖
  calc ‖∫ z : ι → Circle, ⟪(ψ : (ι → Circle) → ℂ) z, (g : (ι → Circle) → ℂ) z⟫_ℂ ∂torusHaar ι‖
      ≤ ∫ z : ι → Circle,
          ‖⟪(ψ : (ι → Circle) → ℂ) z, (g : (ι → Circle) → ℂ) z⟫_ℂ‖ ∂torusHaar ι :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z : ι → Circle, ‖ψ‖ * ‖(g : (ι → Circle) → ℂ) z‖ ∂torusHaar ι := by
        refine integral_mono_ae (integrable_inner_lpTop_lpTwo ψ g).norm hint ?_
        filter_upwards [ae_norm_le_norm_of_lpTop ψ] with z hz
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
    _ = ‖ψ‖ * ∫ z : ι → Circle, ‖(g : (ι → Circle) → ℂ) z‖ ∂torusHaar ι :=
        integral_const_mul _ _

private lemma inner_eq_integral_of_hankelOfLInf {ι : Type*} [Countable ι]
    {T : HardySpace ι →L[ℂ] HardySpace ι} {ϕ : Lp ℂ 2 (torusHaar ι)}
    {ψ : Lp ℂ ∞ (torusHaar ι)} (hT : IsHankelOperator T ϕ) (hψ : hankelOfLInf ι ψ = T)
    (f : HardySpace ι) :
    ⟪ϕ, f.val⟫_ℂ = ∫ z : ι → Circle,
      ⟪(ψ : (ι → Circle) → ℂ) z, (f.val : (ι → Circle) → ℂ) z⟫_ℂ ∂torusHaar ι := by
  let Lψ : Lp ℂ 2 (torusHaar ι) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun g ↦
          ∫ z : ι → Circle, ⟪(ψ : (ι → Circle) → ℂ) z, (g : (ι → Circle) → ℂ) z⟫_ℂ ∂torusHaar ι
        map_add' := fun g₁ g₂ ↦ by
          have heq : (fun z ↦ ⟪(ψ : (ι → Circle) → ℂ) z,
                ((g₁ + g₂ : Lp ℂ 2 _) : (ι → Circle) → ℂ) z⟫_ℂ) =ᵐ[torusHaar ι]
              fun z ↦ ⟪(ψ : (ι → Circle) → ℂ) z, (g₁ : (ι → Circle) → ℂ) z⟫_ℂ +
                ⟪(ψ : (ι → Circle) → ℂ) z, (g₂ : (ι → Circle) → ℂ) z⟫_ℂ := by
            filter_upwards [Lp.coeFn_add g₁ g₂] with z hz
            rw [hz, Pi.add_apply, inner_add_right]
          rw [integral_congr_ae heq, integral_add
            (integrable_inner_lpTop_lpTwo ψ g₁) (integrable_inner_lpTop_lpTwo ψ g₂)]
        map_smul' := fun c g ↦ by
          have heq : (fun z ↦ ⟪(ψ : (ι → Circle) → ℂ) z,
                ((c • g : Lp ℂ 2 _) : (ι → Circle) → ℂ) z⟫_ℂ) =ᵐ[torusHaar ι]
              fun z ↦ c * ⟪(ψ : (ι → Circle) → ℂ) z, (g : (ι → Circle) → ℂ) z⟫_ℂ := by
            filter_upwards [Lp.coeFn_smul c g] with z hz
            rw [hz, Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, RCLike.inner_apply]; ring
          rw [integral_congr_ae heq, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
      ‖ψ‖ fun g ↦ (norm_integral_inner_lpTop_le ψ g).trans <| mul_le_mul_of_nonneg_left
        (by calc ∫ z : ι → Circle, ‖(g : (ι → Circle) → ℂ) z‖ ∂torusHaar ι
                = (eLpNorm (g : (ι → Circle) → ℂ) 1 (torusHaar ι)).toReal := by
                  rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable g),
                    eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable g)]
              _ ≤ (eLpNorm (g : (ι → Circle) → ℂ) 2 (torusHaar ι)).toReal :=
                  ENNReal.toReal_mono (Lp.eLpNorm_ne_top g)
                    (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
              _ = ‖g‖ := (Lp.norm_def g).symm)
        (norm_nonneg _)
  let L₁ : HardySpace ι →L[ℂ] ℂ := (innerSL ℂ ϕ).comp (hardySubmodule ι).subtypeL
  let L₂ : HardySpace ι →L[ℂ] ℂ := Lψ.comp (hardySubmodule ι).subtypeL
  refine clm_eq_on_hilbertBasis (hardyBasis ι) L₁ L₂ (fun α ↦ ?_) f
  change ⟪ϕ, (hardyBasis ι α : Lp ℂ 2 (torusHaar ι))⟫_ℂ =
    ∫ z : ι → Circle, ⟪(ψ : (ι → Circle) → ℂ) z,
      ((hardyBasis ι α : Lp ℂ 2 (torusHaar ι)) : (ι → Circle) → ℂ) z⟫_ℂ ∂torusHaar ι
  have hcoeff : lpFourierCoeff ϕ (natFinsuppToInt ι α) =
      lpFourierCoeff ψ (natFinsuppToInt ι α) := by
    have h1 := (isHankelOperator_iff T ϕ).mp hT α 0
    have h2 := inner_hankelOfLInf_hardyBasis ψ α 0
    rw [hψ, add_zero] at h2; rw [add_zero] at h1
    exact h1.symm.trans h2
  have hL : ⟪ϕ, (hardyBasis ι α : Lp ℂ 2 (torusHaar ι))⟫_ℂ =
      star (lpFourierCoeff ϕ (natFinsuppToInt ι α)) := by
    rw [← inner_conj_symm, coe_hardyBasis, ← PontryaginDual.coe_hilbertBasis,
      ← HilbertBasis.repr_apply_apply, PontryaginDual.hilbertBasis_repr_apply,
      lpFourierCoeff_def, torusFourierCoeff_def, PontryaginDual.fourierCoeff_def]
    rfl
  have hR : ∫ z : ι → Circle, ⟪(ψ : (ι → Circle) → ℂ) z,
        ((hardyBasis ι α : Lp ℂ 2 (torusHaar ι)) : (ι → Circle) → ℂ) z⟫_ℂ ∂torusHaar ι =
      star (lpFourierCoeff ψ (natFinsuppToInt ι α)) := by
    rw [lpFourierCoeff_def, torusFourierCoeff_def, RCLike.star_def, ← integral_conj]
    have hcoe : ((hardyBasis ι α : Lp ℂ 2 (torusHaar ι)) : (ι → Circle) → ℂ) =ᵐ[torusHaar ι]
        fun z ↦ (torusChar (natFinsuppToInt ι α) z : ℂ) := by
      rw [coe_hardyBasis]; exact PontryaginDual.coeFn_toLp _
    refine integral_congr_ae (hcoe.mono fun z hz ↦ ?_)
    dsimp only; rw [hz, RCLike.inner_apply, map_mul (starRingEnd ℂ), RCLike.conj_conj]
  rw [hL, hR, hcoeff]

private lemma stepA_duality_bound {p : ℝ} (hp : 1 ≤ p)
    (hNehari : ∀ T : HardySpace ℕ →L[ℂ] HardySpace ℕ, ∀ ϕ : Lp ℂ 2 (torusHaar ℕ),
      IsHankelOperator T ϕ → TauCeti.IsSchatten p hp T → AdmitsBoundedSymbol T) :
    ∃ C > 0, ∀ (ι : Type) [Countable ι] [Finite ι]
      (f : HardySpace ι) (ϕ : Lp ℂ 2 (torusHaar ι)) (T : HardySpace ι →L[ℂ] HardySpace ι),
      IsHankelOperator T ϕ → TauCeti.IsSchatten p hp T →
      ‖⟪ϕ, f.val⟫_ℂ‖ ≤
        C * ((TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge T).toReal *
          ∫ z : ι → Circle, ‖(f.val : (ι → Circle) → ℂ) z‖ ∂torusHaar ι := by
  obtain ⟨C, hC0, hC⟩ := exists_symbol_bound_of_nehari hp hNehari
  refine ⟨C, hC0, fun ι _ _ f ϕ T hT hTs ↦ ?_⟩
  obtain ⟨m, ⟨e₀⟩⟩ := Finite.exists_equiv_fin ι
  let e : ι ↪ ℕ := e₀.toEmbedding.trans ⟨Fin.val, Fin.val_injective⟩
  have hT' : IsHankelOperator (liftHankelOp e T) (liftLp e 2 ϕ) :=
    isHankelOperator_liftHankelOp e hT
  have hgauge : (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge (liftHankelOp e T) =
      (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge T :=
    gauge_schatten_liftHankelOp e hp T
  have hTs' : TauCeti.IsSchatten p hp (liftHankelOp e T) :=
    TauCeti.OperatorGauge.mem_finiteSubmodule.mpr
      (by rw [TauCeti.OperatorIdealFamily.operatorGauge_apply, hgauge]
          exact gauge_lt_top_of_isSchatten hTs)
  obtain ⟨ψ, hψ_eq, hψ_norm⟩ := hC (liftHankelOp e T) (liftLp e 2 ϕ) hT' hTs'
  rw [hgauge] at hψ_norm
  have hinner : ⟪ϕ, f.val⟫_ℂ = ⟪liftLp e 2 ϕ, (liftHardy e f).val⟫_ℂ := by
    rw [liftHardy_def]; exact ((liftLp e 2).inner_map_map ϕ f.val).symm
  have hint_lift :
      ∫ z : ℕ → Circle, ‖((liftHardy e f).val : (ℕ → Circle) → ℂ) z‖ ∂torusHaar ℕ =
        ∫ w : ι → Circle, ‖(f.val : (ι → Circle) → ℂ) w‖ ∂torusHaar ι := by
    have hcoe : ((liftHardy e f).val : (ℕ → Circle) → ℂ) =ᵐ[torusHaar ℕ]
        fun z ↦ (f.val : (ι → Circle) → ℂ) (z ∘ e) := by
      rw [liftHardy_def, liftLp_apply]
      exact Lp.coeFn_compMeasurePreserving f.val (measurePreserving_comp_emb_torusHaar e)
    rw [integral_congr_ae (hcoe.mono fun _ hz ↦ congrArg norm hz)]
    exact integral_comp_mp (measurePreserving_comp_emb_torusHaar e)
      (Lp.aestronglyMeasurable f.val).norm
  rw [hinner, inner_eq_integral_of_hankelOfLInf hT' hψ_eq (liftHardy e f)]
  calc ‖∫ z : ℕ → Circle,
        ⟪(ψ : (ℕ → Circle) → ℂ) z, ((liftHardy e f).val : (ℕ → Circle) → ℂ) z⟫_ℂ ∂torusHaar ℕ‖
      ≤ ‖ψ‖ * ∫ z : ℕ → Circle, ‖((liftHardy e f).val : (ℕ → Circle) → ℂ) z‖ ∂torusHaar ℕ :=
        norm_integral_inner_lpTop_le ψ (liftHardy e f).val
    _ = ‖ψ‖ * ∫ w : ι → Circle, ‖(f.val : (ι → Circle) → ℂ) w‖ ∂torusHaar ι := by rw [hint_lift]
    _ ≤ (C * ((TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge T).toReal) *
          ∫ w : ι → Circle, ‖(f.val : (ι → Circle) → ℂ) w‖ ∂torusHaar ι := by gcongr

private lemma memLp_tensor_aux {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂]
    (f₁ : Lp ℂ 2 (torusHaar ι₁)) (f₂ : Lp ℂ 2 (torusHaar ι₂)) :
    MemLp (fun z : ι₁ ⊕ ι₂ → Circle ↦
      (f₁ : (ι₁ → Circle) → ℂ) (z ∘ Sum.inl) * (f₂ : (ι₂ → Circle) → ℂ) (z ∘ Sum.inr))
      2 (torusHaar (ι₁ ⊕ ι₂)) := by
  let g : (ι₁ → Circle) × (ι₂ → Circle) → ℂ :=
    fun p ↦ (f₁ : (ι₁ → Circle) → ℂ) p.1 * (f₂ : (ι₂ → Circle) → ℂ) p.2
  have hg_meas : AEStronglyMeasurable g ((torusHaar ι₁).prod (torusHaar ι₂)) :=
    ((Lp.aestronglyMeasurable f₁).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul
      ((Lp.aestronglyMeasurable f₂).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  have hf₁_sq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f₁)).mp (Lp.memLp f₁)
  have hf₂_sq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f₂)).mp (Lp.memLp f₂)
  have hg_sq : Integrable (fun p : (ι₁ → Circle) × (ι₂ → Circle) ↦ ‖g p‖ ^ 2)
      ((torusHaar ι₁).prod (torusHaar ι₂)) := by
    have hmul : (fun p : (ι₁ → Circle) × (ι₂ → Circle) ↦ ‖g p‖ ^ 2) =
        fun p ↦ ‖(f₁ : (ι₁ → Circle) → ℂ) p.1‖ ^ 2 * ‖(f₂ : (ι₂ → Circle) → ℂ) p.2‖ ^ 2 := by
      ext p; simp [g, mul_pow]
    rw [hmul]
    exact hf₁_sq.mul_prod hf₂_sq
  exact ((memLp_two_iff_integrable_sq_norm hg_meas).mpr hg_sq).comp_measurePreserving
    measurePreserving_splitSum_torusHaar

/-- Tensor product of $L^2(\mathbb{T}^{\iota_1})$ and $L^2(\mathbb{T}^{\iota_2})$ inside
$L^2(\mathbb{T}^{\iota_1 \oplus \iota_2})$. -/
def tensorLp2 {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂]
    (f₁ : Lp ℂ 2 (torusHaar ι₁)) (f₂ : Lp ℂ 2 (torusHaar ι₂)) :
    Lp ℂ 2 (torusHaar (ι₁ ⊕ ι₂)) :=
  (memLp_tensor_aux f₁ f₂).toLp _

theorem coeFn_tensorLp2 {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂]
    (f₁ : Lp ℂ 2 (torusHaar ι₁)) (f₂ : Lp ℂ 2 (torusHaar ι₂)) :
    (tensorLp2 f₁ f₂ : (ι₁ ⊕ ι₂ → Circle) → ℂ) =ᵐ[torusHaar (ι₁ ⊕ ι₂)]
      fun z ↦ (f₁ : (ι₁ → Circle) → ℂ) (z ∘ Sum.inl) *
        (f₂ : (ι₂ → Circle) → ℂ) (z ∘ Sum.inr) := by
  rw [tensorLp2]
  exact MemLp.coeFn_toLp (memLp_tensor_aux f₁ f₂)

theorem inner_tensorLp2 {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂]
    (f₁ g₁ : Lp ℂ 2 (torusHaar ι₁)) (f₂ g₂ : Lp ℂ 2 (torusHaar ι₂)) :
    ⟪tensorLp2 f₁ f₂, tensorLp2 g₁ g₂⟫_ℂ = ⟪f₁, g₁⟫_ℂ * ⟪f₂, g₂⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def]
  have heq : (fun z : ι₁ ⊕ ι₂ → Circle ↦
        ⟪(tensorLp2 f₁ f₂ : (ι₁ ⊕ ι₂ → Circle) → ℂ) z,
          (tensorLp2 g₁ g₂ : (ι₁ ⊕ ι₂ → Circle) → ℂ) z⟫_ℂ) =ᵐ[torusHaar (ι₁ ⊕ ι₂)]
      fun z ↦ ⟪(f₁ : (ι₁ → Circle) → ℂ) (z ∘ Sum.inl),
          (g₁ : (ι₁ → Circle) → ℂ) (z ∘ Sum.inl)⟫_ℂ *
        ⟪(f₂ : (ι₂ → Circle) → ℂ) (z ∘ Sum.inr),
          (g₂ : (ι₂ → Circle) → ℂ) (z ∘ Sum.inr)⟫_ℂ := by
    filter_upwards [coeFn_tensorLp2 f₁ f₂, coeFn_tensorLp2 g₁ g₂] with z hfz hgz
    rw [hfz, hgz, RCLike.inner_apply, RCLike.inner_apply, RCLike.inner_apply,
      map_mul (starRingEnd ℂ)]
    ring
  rw [integral_congr_ae heq]
  have hmeas : AEStronglyMeasurable
      (fun p : (ι₁ → Circle) × (ι₂ → Circle) ↦
        ⟪(f₁ : (ι₁ → Circle) → ℂ) p.1, (g₁ : (ι₁ → Circle) → ℂ) p.1⟫_ℂ *
          ⟪(f₂ : (ι₂ → Circle) → ℂ) p.2, (g₂ : (ι₂ → Circle) → ℂ) p.2⟫_ℂ)
      ((torusHaar ι₁).prod (torusHaar ι₂)) :=
    ((Lp.aestronglyMeasurable f₁).inner (Lp.aestronglyMeasurable g₁)
      |>.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      ((Lp.aestronglyMeasurable f₂).inner (Lp.aestronglyMeasurable g₂)
        |>.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  rw [integral_comp_mp measurePreserving_splitSum_torusHaar hmeas,
    integral_prod_mul (fun x ↦ ⟪(f₁ : (ι₁ → Circle) → ℂ) x, (g₁ : (ι₁ → Circle) → ℂ) x⟫_ℂ)
      (fun y ↦ ⟪(f₂ : (ι₂ → Circle) → ℂ) y, (g₂ : (ι₂ → Circle) → ℂ) y⟫_ℂ)]

theorem norm_tensorLp2 {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂]
    (f₁ : Lp ℂ 2 (torusHaar ι₁)) (f₂ : Lp ℂ 2 (torusHaar ι₂)) :
    ‖tensorLp2 f₁ f₂‖ = ‖f₁‖ * ‖f₂‖ := by
  have hsq : ‖tensorLp2 f₁ f₂‖ ^ 2 = (‖f₁‖ * ‖f₂‖) ^ 2 := by
    have h0 := inner_tensorLp2 f₁ f₁ f₂ f₂
    simp only [inner_self_eq_norm_sq_to_K] at h0
    have h1 : (‖tensorLp2 f₁ f₂‖ ^ 2 : ℂ) = ((‖f₁‖ * ‖f₂‖) ^ 2 : ℂ) := by
      simpa [Complex.ofReal_pow, mul_pow] using h0
    exact_mod_cast h1
  nlinarith [norm_nonneg (tensorLp2 f₁ f₂), mul_nonneg (norm_nonneg f₁) (norm_nonneg f₂)]

theorem integral_norm_tensorLp2 {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂]
    (f₁ : Lp ℂ 2 (torusHaar ι₁)) (f₂ : Lp ℂ 2 (torusHaar ι₂)) :
    ∫ z : ι₁ ⊕ ι₂ → Circle, ‖(tensorLp2 f₁ f₂ : (ι₁ ⊕ ι₂ → Circle) → ℂ) z‖ ∂torusHaar (ι₁ ⊕ ι₂) =
      (∫ x : ι₁ → Circle, ‖(f₁ : (ι₁ → Circle) → ℂ) x‖ ∂torusHaar ι₁) *
        (∫ y : ι₂ → Circle, ‖(f₂ : (ι₂ → Circle) → ℂ) y‖ ∂torusHaar ι₂) := by
  have heq : (fun z : ι₁ ⊕ ι₂ → Circle ↦
        ‖(tensorLp2 f₁ f₂ : (ι₁ ⊕ ι₂ → Circle) → ℂ) z‖) =ᵐ[torusHaar (ι₁ ⊕ ι₂)]
      fun z ↦ ‖(f₁ : (ι₁ → Circle) → ℂ) (z ∘ Sum.inl)‖ *
        ‖(f₂ : (ι₂ → Circle) → ℂ) (z ∘ Sum.inr)‖ := by
    filter_upwards [coeFn_tensorLp2 f₁ f₂] with z hz
    rw [hz, norm_mul]
  rw [integral_congr_ae heq]
  have hmeas : AEStronglyMeasurable
      (fun p : (ι₁ → Circle) × (ι₂ → Circle) ↦
        ‖(f₁ : (ι₁ → Circle) → ℂ) p.1‖ * ‖(f₂ : (ι₂ → Circle) → ℂ) p.2‖)
      ((torusHaar ι₁).prod (torusHaar ι₂)) :=
    ((Lp.aestronglyMeasurable f₁).norm.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst).mul
      ((Lp.aestronglyMeasurable f₂).norm.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  rw [integral_comp_mp measurePreserving_splitSum_torusHaar hmeas,
    integral_prod_mul (fun x ↦ ‖(f₁ : (ι₁ → Circle) → ℂ) x‖)
      (fun y ↦ ‖(f₂ : (ι₂ → Circle) → ℂ) y‖)]

private lemma finsupp_sum_split {ι₁ ι₂ M : Type*} [AddCommMonoid M] (γ : ι₁ ⊕ ι₂ →₀ M) :
    (γ.comapDomain Sum.inl Sum.inl_injective.injOn).mapDomain Sum.inl +
      (γ.comapDomain Sum.inr Sum.inr_injective.injOn).mapDomain Sum.inr = γ := by
  classical
  ext x
  cases x with
  | inl i =>
    have hnot : (Sum.inl i : ι₁ ⊕ ι₂) ∉ Set.range (Sum.inr : ι₂ → ι₁ ⊕ ι₂) := by
      rintro ⟨j, h⟩; cases h
    simp only [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ hnot, add_zero]
    rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective, Finsupp.comapDomain_apply]
  | inr j =>
    have hnot : (Sum.inr j : ι₁ ⊕ ι₂) ∉ Set.range (Sum.inl : ι₁ → ι₁ ⊕ ι₂) := by
      rintro ⟨i, h⟩; cases h
    simp only [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ hnot, zero_add]
    rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.comapDomain_apply]

theorem lpFourierCoeff_tensorLp2 {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂]
    (f₁ : Lp ℂ 2 (torusHaar ι₁)) (f₂ : Lp ℂ 2 (torusHaar ι₂)) (γ : ι₁ ⊕ ι₂ →₀ ℤ) :
    lpFourierCoeff (tensorLp2 f₁ f₂) γ =
      lpFourierCoeff f₁ (γ.comapDomain Sum.inl Sum.inl_injective.injOn) *
        lpFourierCoeff f₂ (γ.comapDomain Sum.inr Sum.inr_injective.injOn) := by
  let γ₁ : ι₁ →₀ ℤ := γ.comapDomain Sum.inl Sum.inl_injective.injOn
  let γ₂ : ι₂ →₀ ℤ := γ.comapDomain Sum.inr Sum.inr_injective.injOn
  have hchar (z : ι₁ ⊕ ι₂ → Circle) :
      (torusChar γ z : ℂ) =
        (torusChar γ₁ (z ∘ Sum.inl) : ℂ) * (torusChar γ₂ (z ∘ Sum.inr) : ℂ) := by
    conv_lhs => rw [← finsupp_sum_split γ, torusChar_add, PontryaginDual.mul_apply, Circle.coe_mul]
    rw [torusChar_mapDomain Sum.inl γ₁ z, torusChar_mapDomain Sum.inr γ₂ z]
  rw [lpFourierCoeff_def, lpFourierCoeff_def, lpFourierCoeff_def,
    torusFourierCoeff_def, torusFourierCoeff_def, torusFourierCoeff_def]
  have heq : (fun z : ι₁ ⊕ ι₂ → Circle ↦
        star (torusChar γ z : ℂ) *
          (tensorLp2 f₁ f₂ : (ι₁ ⊕ ι₂ → Circle) → ℂ) z) =ᵐ[torusHaar (ι₁ ⊕ ι₂)]
      fun z ↦ (star (torusChar γ₁ (z ∘ Sum.inl) : ℂ) *
          (f₁ : (ι₁ → Circle) → ℂ) (z ∘ Sum.inl)) *
        (star (torusChar γ₂ (z ∘ Sum.inr) : ℂ) * (f₂ : (ι₂ → Circle) → ℂ) (z ∘ Sum.inr)) := by
    filter_upwards [coeFn_tensorLp2 f₁ f₂] with z hz
    rw [hz, hchar z, star_mul']
    ring
  rw [integral_congr_ae heq]
  have hmeas : AEStronglyMeasurable
      (fun p : (ι₁ → Circle) × (ι₂ → Circle) ↦
        (star (torusChar γ₁ p.1 : ℂ) * (f₁ : (ι₁ → Circle) → ℂ) p.1) *
          (star (torusChar γ₂ p.2 : ℂ) * (f₂ : (ι₂ → Circle) → ℂ) p.2))
      ((torusHaar ι₁).prod (torusHaar ι₂)) :=
    ((Continuous.aestronglyMeasurable
        (continuous_star.comp (continuous_subtype_val.comp (map_continuous (torusChar γ₁))))
        |>.mul (Lp.aestronglyMeasurable f₁)).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst).mul
      ((Continuous.aestronglyMeasurable
        (continuous_star.comp (continuous_subtype_val.comp (map_continuous (torusChar γ₂))))
        |>.mul (Lp.aestronglyMeasurable f₂)).comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)
  rw [integral_comp_mp measurePreserving_splitSum_torusHaar hmeas,
    integral_prod_mul (fun x ↦ star (torusChar γ₁ x : ℂ) * (f₁ : (ι₁ → Circle) → ℂ) x)
      (fun y ↦ star (torusChar γ₂ y : ℂ) * (f₂ : (ι₂ → Circle) → ℂ) y)]

private lemma mem_hardySubmodule_tensorLp2 {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂]
    (f₁ : HardySpace ι₁) (f₂ : HardySpace ι₂) :
    tensorLp2 f₁.val f₂.val ∈ hardySubmodule (ι₁ ⊕ ι₂) := by
  rw [mem_hardyLpSubmodule_iff]
  intro γ hγ
  rw [lpFourierCoeff_tensorLp2]
  rw [mem_range_natFinsuppToInt_iff] at hγ
  push Not at hγ
  obtain ⟨x, hx⟩ := hγ
  cases x with
  | inl i =>
    have hnot : γ.comapDomain Sum.inl Sum.inl_injective.injOn ∉ Set.range (natFinsuppToInt ι₁) := by
      rw [mem_range_natFinsuppToInt_iff]; push Not
      exact ⟨i, by simpa [Finsupp.comapDomain_apply] using hx⟩
    rw [(mem_hardyLpSubmodule_iff f₁.val).mp f₁.property _ hnot, zero_mul]
  | inr j =>
    have hnot : γ.comapDomain Sum.inr Sum.inr_injective.injOn ∉ Set.range (natFinsuppToInt ι₂) := by
      rw [mem_range_natFinsuppToInt_iff]; push Not
      exact ⟨j, by simpa [Finsupp.comapDomain_apply] using hx⟩
    rw [(mem_hardyLpSubmodule_iff f₂.val).mp f₂.property _ hnot, mul_zero]

/-- Tensor product of $H^2(\mathbb{T}^{\iota_1})$ and $H^2(\mathbb{T}^{\iota_2})$ inside
$H^2(\mathbb{T}^{\iota_1 \oplus \iota_2})$. -/
def tensorHardy {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂]
    (f₁ : HardySpace ι₁) (f₂ : HardySpace ι₂) : HardySpace (ι₁ ⊕ ι₂) :=
  ⟨tensorLp2 f₁.val f₂.val, mem_hardySubmodule_tensorLp2 f₁ f₂⟩

theorem tensorHardy_val {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂]
    (f₁ : HardySpace ι₁) (f₂ : HardySpace ι₂) :
    (tensorHardy f₁ f₂).val = tensorLp2 f₁.val f₂.val := by
  rw [tensorHardy]

private lemma tensorLp2_add_left {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂]
    (f₁ g₁ : Lp ℂ 2 (torusHaar ι₁)) (f₂ : Lp ℂ 2 (torusHaar ι₂)) :
    tensorLp2 (f₁ + g₁) f₂ = tensorLp2 f₁ f₂ + tensorLp2 g₁ f₂ := by
  apply Lp.ext
  have h5 := (measurePreserving_splitSum_torusHaar (ι₁ := ι₁)
    (ι₂ := ι₂)).quasiMeasurePreserving.ae_eq_comp
    (Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_add f₁ g₁))
  filter_upwards [coeFn_tensorLp2 (f₁ + g₁) f₂,
    Lp.coeFn_add (tensorLp2 f₁ f₂) (tensorLp2 g₁ f₂),
    coeFn_tensorLp2 f₁ f₂, coeFn_tensorLp2 g₁ f₂, h5] with z h1 h2 h3 h4 h5z
  rw [h1, h2, Pi.add_apply, h3, h4]
  dsimp only [Function.comp_apply] at h5z
  rw [h5z, Pi.add_apply, add_mul]

private lemma tensorLp2_add_right {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂]
    (f₁ : Lp ℂ 2 (torusHaar ι₁)) (f₂ g₂ : Lp ℂ 2 (torusHaar ι₂)) :
    tensorLp2 f₁ (f₂ + g₂) = tensorLp2 f₁ f₂ + tensorLp2 f₁ g₂ := by
  apply Lp.ext
  have h5 := (measurePreserving_splitSum_torusHaar (ι₁ := ι₁)
    (ι₂ := ι₂)).quasiMeasurePreserving.ae_eq_comp
    (Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_add f₂ g₂))
  filter_upwards [coeFn_tensorLp2 f₁ (f₂ + g₂),
    Lp.coeFn_add (tensorLp2 f₁ f₂) (tensorLp2 f₁ g₂),
    coeFn_tensorLp2 f₁ f₂, coeFn_tensorLp2 f₁ g₂, h5] with z h1 h2 h3 h4 h5z
  rw [h1, h2, Pi.add_apply, h3, h4]
  dsimp only [Function.comp_apply] at h5z
  rw [h5z, Pi.add_apply, mul_add]

private lemma tensorLp2_smul_left {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂]
    (c : ℂ) (f₁ : Lp ℂ 2 (torusHaar ι₁)) (f₂ : Lp ℂ 2 (torusHaar ι₂)) :
    tensorLp2 (c • f₁) f₂ = c • tensorLp2 f₁ f₂ := by
  apply Lp.ext
  have h4 := (measurePreserving_splitSum_torusHaar (ι₁ := ι₁)
    (ι₂ := ι₂)).quasiMeasurePreserving.ae_eq_comp
    (Measure.quasiMeasurePreserving_fst.ae_eq_comp (Lp.coeFn_smul c f₁))
  filter_upwards [coeFn_tensorLp2 (c • f₁) f₂,
    Lp.coeFn_smul c (tensorLp2 f₁ f₂), coeFn_tensorLp2 f₁ f₂, h4] with z h1 h2 h3 h4z
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
  dsimp only [Function.comp_apply] at h4z
  rw [h4z, Pi.smul_apply, smul_eq_mul, mul_assoc]

private lemma tensorLp2_smul_right {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂]
    (c : ℂ) (f₁ : Lp ℂ 2 (torusHaar ι₁)) (f₂ : Lp ℂ 2 (torusHaar ι₂)) :
    tensorLp2 f₁ (c • f₂) = c • tensorLp2 f₁ f₂ := by
  apply Lp.ext
  have h4 := (measurePreserving_splitSum_torusHaar (ι₁ := ι₁)
    (ι₂ := ι₂)).quasiMeasurePreserving.ae_eq_comp
    (Measure.quasiMeasurePreserving_snd.ae_eq_comp (Lp.coeFn_smul c f₂))
  filter_upwards [coeFn_tensorLp2 f₁ (c • f₂),
    Lp.coeFn_smul c (tensorLp2 f₁ f₂), coeFn_tensorLp2 f₁ f₂, h4] with z h1 h2 h3 h4z
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
  dsimp only [Function.comp_apply] at h4z
  rw [h4z, Pi.smul_apply, smul_eq_mul, mul_left_comm]

private def tensorHardyLeftCLM {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂]
    (f₂ : HardySpace ι₂) : HardySpace ι₁ →L[ℂ] HardySpace (ι₁ ⊕ ι₂) :=
  LinearMap.mkContinuous
    { toFun := fun f₁ ↦ tensorHardy f₁ f₂
      map_add' := fun f₁ g₁ ↦ Subtype.ext (by
        simp only [Submodule.coe_add, tensorHardy_val]
        exact tensorLp2_add_left f₁.val g₁.val f₂.val)
      map_smul' := fun c f₁ ↦ Subtype.ext (by
        simp only [RingHom.id_apply, SetLike.val_smul, tensorHardy_val]
        exact tensorLp2_smul_left c f₁.val f₂.val) }
    ‖f₂‖ fun f₁ ↦ by
      change ‖(tensorHardy f₁ f₂).val‖ ≤ ‖f₂‖ * ‖f₁‖
      rw [tensorHardy_val, norm_tensorLp2, mul_comm]; rfl

@[simp]
private lemma tensorHardyLeftCLM_apply {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂]
    (f₂ : HardySpace ι₂) (f₁ : HardySpace ι₁) :
    tensorHardyLeftCLM f₂ f₁ = tensorHardy f₁ f₂ := rfl

private def tensorHardyRightCLM {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂]
    (f₁ : HardySpace ι₁) : HardySpace ι₂ →L[ℂ] HardySpace (ι₁ ⊕ ι₂) :=
  LinearMap.mkContinuous
    { toFun := fun f₂ ↦ tensorHardy f₁ f₂
      map_add' := fun f₂ g₂ ↦ Subtype.ext (by
        simp only [Submodule.coe_add, tensorHardy_val]
        exact tensorLp2_add_right f₁.val f₂.val g₂.val)
      map_smul' := fun c f₂ ↦ Subtype.ext (by
        simp only [RingHom.id_apply, SetLike.val_smul, tensorHardy_val]
        exact tensorLp2_smul_right c f₁.val f₂.val) }
    ‖f₁‖ fun f₂ ↦ by
      change ‖(tensorHardy f₁ f₂).val‖ ≤ ‖f₁‖ * ‖f₂‖
      rw [tensorHardy_val, norm_tensorLp2]; rfl

@[simp]
private lemma tensorHardyRightCLM_apply {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂]
    (f₁ : HardySpace ι₁) (f₂ : HardySpace ι₂) :
    tensorHardyRightCLM f₁ f₂ = tensorHardy f₁ f₂ := rfl

@[simp]
private lemma tensorHardy_hardyBasis {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂]
    (α₁ : ι₁ →₀ ℕ) (α₂ : ι₂ →₀ ℕ) :
    tensorHardy (hardyBasis ι₁ α₁) (hardyBasis ι₂ α₂) =
      hardyBasis (ι₁ ⊕ ι₂) (α₁.mapDomain Sum.inl + α₂.mapDomain Sum.inr) := by
  classical
  apply (hardyBasis (ι₁ ⊕ ι₂)).repr.injective
  ext γ
  rw [hardyBasis_repr, tensorHardy_val, lpFourierCoeff_tensorLp2, (hardyBasis (ι₁ ⊕ ι₂)).repr_self]
  have h1 : (natFinsuppToInt (ι₁ ⊕ ι₂) γ).comapDomain Sum.inl Sum.inl_injective.injOn =
      natFinsuppToInt ι₁ (γ.comapDomain Sum.inl Sum.inl_injective.injOn) := by
    ext i; simp [natFinsuppToInt_apply, Finsupp.comapDomain_apply]
  have h2 : (natFinsuppToInt (ι₁ ⊕ ι₂) γ).comapDomain Sum.inr Sum.inr_injective.injOn =
      natFinsuppToInt ι₂ (γ.comapDomain Sum.inr Sum.inr_injective.injOn) := by
    ext j; simp [natFinsuppToInt_apply, Finsupp.comapDomain_apply]
  rw [h1, h2, ← hardyBasis_repr ι₁, ← hardyBasis_repr ι₂, (hardyBasis ι₁).repr_self,
    (hardyBasis ι₂).repr_self, lp.coeFn_single, lp.coeFn_single, lp.coeFn_single,
    Pi.single_apply, Pi.single_apply, Pi.single_apply]
  have hiff : α₁.mapDomain Sum.inl + α₂.mapDomain Sum.inr = γ ↔
      α₁ = γ.comapDomain Sum.inl Sum.inl_injective.injOn ∧
        α₂ = γ.comapDomain Sum.inr Sum.inr_injective.injOn := by
    refine ⟨fun heq ↦ ⟨?_, ?_⟩, fun ⟨hα₁, hα₂⟩ ↦ by rw [hα₁, hα₂, finsupp_sum_split γ]⟩
    · ext i
      have hi := Finsupp.ext_iff.mp heq (Sum.inl i)
      have hnot : (Sum.inl i : ι₁ ⊕ ι₂) ∉ Set.range (Sum.inr : ι₂ → ι₁ ⊕ ι₂) := by
        rintro ⟨j, h⟩; cases h
      rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
        Finsupp.mapDomain_of_notMem_range _ _ hnot, add_zero] at hi
      simpa [Finsupp.comapDomain_apply] using hi
    · ext j
      have hj := Finsupp.ext_iff.mp heq (Sum.inr j)
      have hnot : (Sum.inr j : ι₁ ⊕ ι₂) ∉ Set.range (Sum.inl : ι₁ → ι₁ ⊕ ι₂) := by
        rintro ⟨i, h⟩; cases h
      rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ hnot, zero_add,
        Finsupp.mapDomain_apply_of_injective Sum.inr_injective] at hj
      simpa [Finsupp.comapDomain_apply] using hj
  by_cases h1' : γ.comapDomain Sum.inl Sum.inl_injective.injOn = α₁
  · by_cases h2' : γ.comapDomain Sum.inr Sum.inr_injective.injOn = α₂
    · have h : γ = α₁.mapDomain Sum.inl + α₂.mapDomain Sum.inr :=
        (hiff.mpr ⟨h1'.symm, h2'.symm⟩).symm
      rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h1').elim),
        ite_eq_left_iff.mpr (fun hn ↦ (hn h2').elim),
        ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim), mul_one]
    · have h : γ ≠ α₁.mapDomain Sum.inl + α₂.mapDomain Sum.inr :=
        fun heq ↦ h2' (hiff.mp heq.symm).2.symm
      rw [ite_eq_right_iff.mpr (fun hp ↦ (h2' hp).elim),
        ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim), mul_zero]
  · have h : γ ≠ α₁.mapDomain Sum.inl + α₂.mapDomain Sum.inr :=
      fun heq ↦ h1' (hiff.mp heq.symm).1.symm
    rw [ite_eq_right_iff.mpr (fun hp ↦ (h1' hp).elim),
      ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim), zero_mul]

private lemma orthonormal_tensor {ι₁ ι₂ s₁ s₂ : Type*} [Countable ι₁] [Countable ι₂]
    (b₁ : HilbertBasis s₁ ℂ (HardySpace ι₁)) (b₂ : HilbertBasis s₂ ℂ (HardySpace ι₂)) :
    Orthonormal ℂ (fun p : s₁ × s₂ ↦ tensorHardy (b₁ p.1) (b₂ p.2)) := by
  classical
  rw [orthonormal_iff_ite]
  intro p q
  change ⟪tensorLp2 (b₁ p.1).val (b₂ p.2).val, tensorLp2 (b₁ q.1).val (b₂ q.2).val⟫_ℂ =
    if p = q then 1 else 0
  rw [inner_tensorLp2]
  change ⟪b₁ p.1, b₁ q.1⟫_ℂ * ⟪b₂ p.2, b₂ q.2⟫_ℂ = if p = q then 1 else 0
  rw [orthonormal_iff_ite.mp b₁.orthonormal p.1 q.1,
    orthonormal_iff_ite.mp b₂.orthonormal p.2 q.2]
  by_cases hpq : p = q
  · subst hpq; simp
  · have hne : ¬ (p.1 = q.1 ∧ p.2 = q.2) := fun ⟨h1, h2⟩ ↦ hpq (Prod.ext h1 h2)
    by_cases h1 : p.1 = q.1
    · simp [hpq, h1, show p.2 ≠ q.2 from fun h2 ↦ hne ⟨h1, h2⟩]
    · simp [hpq, h1]

private lemma inner_clm_eq_zero_of_hilbertBasis {H E : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {s : Type*} (b : HilbertBasis s ℂ H) (L : H →L[ℂ] E) (x : E)
    (h : ∀ i, ⟪L (b i), x⟫_ℂ = 0) (z : H) : ⟪L z, x⟫_ℂ = 0 := by
  have hc := ((innerSL ℂ (E := E)).flip x).continuous.continuousAt.tendsto.comp
    (L.continuous.continuousAt.tendsto.comp (b.hasSum_repr z))
  have hc0 : Tendsto (fun _ : Finset s ↦ (0 : ℂ))
      (SummationFilter.unconditional s).filter (𝓝 ⟪L z, x⟫_ℂ) :=
    hc.congr fun S ↦ by
      dsimp only [Function.comp_apply]
      rw [map_sum, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [map_smul, ContinuousLinearMap.map_smulₛₗ, ContinuousLinearMap.flip_apply,
          innerSL_apply_apply, h i, smul_zero]
  exact tendsto_nhds_unique hc0 tendsto_const_nhds

private lemma orthogonal_span_tensor_eq_bot {ι₁ ι₂ s₁ s₂ : Type*} [Countable ι₁] [Countable ι₂]
    (b₁ : HilbertBasis s₁ ℂ (HardySpace ι₁)) (b₂ : HilbertBasis s₂ ℂ (HardySpace ι₂)) :
    (Submodule.span ℂ (Set.range fun p : s₁ × s₂ ↦ tensorHardy (b₁ p.1) (b₂ p.2)))ᗮ =
      (⊥ : Submodule ℂ (HardySpace (ι₁ ⊕ ι₂))) := by
  refine le_antisymm (fun x hx ↦ ?_) bot_le
  rw [Submodule.mem_bot]
  apply (hardyBasis (ι₁ ⊕ ι₂)).repr.injective
  ext γ
  rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply,
    ← finsupp_sum_split γ, ← tensorHardy_hardyBasis]
  let α₁ := γ.comapDomain Sum.inl Sum.inl_injective.injOn
  let α₂ := γ.comapDomain Sum.inr Sum.inr_injective.injOn
  have h_inner_b₁ (i₁ : s₁) : ⟪tensorHardy (b₁ i₁) (hardyBasis ι₂ α₂), x⟫_ℂ = 0 :=
    inner_clm_eq_zero_of_hilbertBasis b₂ (tensorHardyRightCLM (b₁ i₁)) x (fun i₂ ↦
      (Submodule.mem_orthogonal _ _).mp hx _ (Submodule.subset_span ⟨(i₁, i₂), rfl⟩)) _
  exact inner_clm_eq_zero_of_hilbertBasis b₁ (tensorHardyLeftCLM (hardyBasis ι₂ α₂)) x
    h_inner_b₁ (hardyBasis ι₁ α₁)

private def tensorHilbertBasis {ι₁ ι₂ s₁ s₂ : Type*} [Countable ι₁] [Countable ι₂]
    (b₁ : HilbertBasis s₁ ℂ (HardySpace ι₁)) (b₂ : HilbertBasis s₂ ℂ (HardySpace ι₂)) :
    HilbertBasis (s₁ × s₂) ℂ (HardySpace (ι₁ ⊕ ι₂)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_tensor b₁ b₂) (orthogonal_span_tensor_eq_bot b₁ b₂)

private lemma summable_tensorY_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} (b : HilbertBasis ι ℂ H) (w : ι → H) {M : ℝ} (hw_le : ∀ q, ‖w q‖ ≤ M) (x : H) :
    Summable fun q : ι ↦ ‖(⟨b.repr x q • w q,
      Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩ : ↥(ℂ ∙ w q))‖ ^ 2 := by
  have hs : Summable fun q : ι ↦ ‖b.repr x q‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp (b.repr x))
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun q ↦ ?_) (hs.mul_left (M ^ 2))
  have hq : ‖(⟨b.repr x q • w q, Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩ :
      ↥(ℂ ∙ w q))‖ = ‖b.repr x q‖ * ‖w q‖ := norm_smul _ _
  rw [hq, mul_pow, mul_comm (M ^ 2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hw_le q) 2) (sq_nonneg _)

private def makeTensorY {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*}
    (b : HilbertBasis ι ℂ H) (w : ι → H) {M : ℝ} (hw_le : ∀ q, ‖w q‖ ≤ M) (x : H) :
    lp (fun q : ι ↦ ↥(ℂ ∙ w q)) 2 :=
  ⟨fun q ↦ ⟨b.repr x q • w q, Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩, by
    change Memℓp (fun q ↦ (⟨b.repr x q • w q, _⟩ : ↥(ℂ ∙ w q))) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using summable_tensorY_sq b w hw_le x⟩

private lemma norm_makeTensorY_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} (b : HilbertBasis ι ℂ H) (w : ι → H) {M : ℝ} (hM : 0 ≤ M)
    (hw_le : ∀ q, ‖w q‖ ≤ M) (x : H) :
    ‖makeTensorY b w hw_le x‖ ≤ M * ‖x‖ := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg x)) two_ne_zero]
  have lhs_eq := lp.norm_rpow_eq_tsum h2 (makeTensorY b w hw_le x)
  have rhs_eq := lp.norm_rpow_eq_tsum h2 (b.repr x)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at lhs_eq rhs_eq
  have hs1 : Summable fun q : ι ↦ ‖makeTensorY b w hw_le x q‖ ^ 2 :=
    summable_tensorY_sq b w hw_le x
  have hs2 : Summable fun q : ι ↦ ‖b.repr x q‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_gen_iff h2).mp (lp.memℓp (b.repr x))
  rw [lhs_eq, mul_pow, ← b.repr.norm_map x, rhs_eq, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun q ↦ ?_) hs1 (hs2.mul_left (M ^ 2))
  have hq : ‖makeTensorY b w hw_le x q‖ = ‖b.repr x q‖ * ‖w q‖ := norm_smul _ _
  rw [hq, mul_pow, mul_comm (M ^ 2)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hw_le q) 2) (sq_nonneg _)

private def makeTensorYL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*}
    (b : HilbertBasis ι ℂ H) (w : ι → H) {M : ℝ} (hM : 0 ≤ M)
    (hw_le : ∀ q, ‖w q‖ ≤ M) : H →L[ℂ] lp (fun q : ι ↦ ↥(ℂ ∙ w q)) 2 :=
  LinearMap.mkContinuous
    { toFun := makeTensorY b w hw_le
      map_add' := fun x₁ x₂ ↦ by
        apply lp.ext; refine funext fun q ↦ Subtype.ext ?_
        change b.repr (x₁ + x₂) q • w q = b.repr x₁ q • w q + b.repr x₂ q • w q
        rw [map_add, lp.coeFn_add, Pi.add_apply, add_smul]
      map_smul' := fun c x ↦ by
        apply lp.ext; refine funext fun q ↦ Subtype.ext ?_
        change b.repr (c • x) q • w q = c • (b.repr x q • w q)
        rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul] }
    M (norm_makeTensorY_le b w hM hw_le)

private lemma tendsto_norm_prod_cofinite {s₁ s₂ : Type*} {a : s₁ → ℝ} {b : s₂ → ℝ}
    {M₁ M₂ : ℝ} (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ j, 0 ≤ b j)
    (haM : ∀ i, a i ≤ M₁) (hbM : ∀ j, b j ≤ M₂)
    (ha : Tendsto a cofinite (𝓝 0)) (hb : Tendsto b cofinite (𝓝 0)) :
    Tendsto (fun q : s₁ × s₂ ↦ a q.1 * b q.2) cofinite (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε; rw [eventually_cofinite]
  by_cases h0 : M₁ ≤ 0 ∨ M₂ ≤ 0
  · have hempty : {q : s₁ × s₂ | ¬ dist (a q.1 * b q.2) 0 < ε} = ∅ := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not, Real.dist_eq,
        sub_zero, abs_of_nonneg (mul_nonneg (ha0 q.1) (hb0 q.2))]
      rcases h0 with h | h
      · simpa [le_antisymm ((haM q.1).trans h) (ha0 q.1)] using hε
      · simpa [le_antisymm ((hbM q.2).trans h) (hb0 q.2)] using hε
    rw [hempty]; exact Set.finite_empty
  · push Not at h0
    have hf1 : {i₁ : s₁ | ε / M₂ ≤ a i₁}.Finite := by
      have := Metric.tendsto_nhds.mp ha (ε / M₂) (div_pos hε h0.2)
      rw [eventually_cofinite] at this
      exact this.subset fun i₁ hi₁ ↦ by simpa [Real.dist_eq, abs_of_nonneg (ha0 i₁)] using hi₁
    have hf2 : {i₂ : s₂ | ε / M₁ ≤ b i₂}.Finite := by
      have := Metric.tendsto_nhds.mp hb (ε / M₁) (div_pos hε h0.1)
      rw [eventually_cofinite] at this
      exact this.subset fun i₂ hi₂ ↦ by simpa [Real.dist_eq, abs_of_nonneg (hb0 i₂)] using hi₂
    refine (hf1.prod hf2).subset fun q hq ↦ ?_
    simp only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (ha0 q.1) (hb0 q.2)), not_lt] at hq
    exact ⟨(div_le_iff₀ h0.2).mpr (hq.trans (mul_le_mul_of_nonneg_left (hbM q.2) (ha0 q.1))),
      (div_le_iff₀ h0.1).mpr
        (hq.trans ((mul_le_mul_of_nonneg_right (haM q.1) (hb0 q.2)).trans_eq (mul_comm _ _)))⟩

private lemma exists_tensorHankel {ι₁ ι₂ : Type*} [Countable ι₁] [Countable ι₂]
    (T₁ : HardySpace ι₁ →L[ℂ] HardySpace ι₁) (T₂ : HardySpace ι₂ →L[ℂ] HardySpace ι₂)
    (hT₁ : IsCompactOperator T₁) (hT₂ : IsCompactOperator T₂) (p : ℝ) (hp : 1 ≤ p) :
    ∃ T₁₂ : HardySpace (ι₁ ⊕ ι₂) →L[ℂ] HardySpace (ι₁ ⊕ ι₂),
      (∀ u : HardySpace ι₁, ∀ v : HardySpace ι₂,
        T₁₂ (tensorHardy u v) = tensorHardy (T₁ u) (T₂ v)) ∧
      (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge T₁₂ =
        (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge T₁ *
          (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge T₂ := by
  classical
  obtain ⟨s₁, b₁, -, hb₁⟩ := hT₁.exists_hilbertBasis_pairwise_inner_eq_zero
  obtain ⟨s₂, b₂, -, hb₂⟩ := hT₂.exists_hilbertBasis_pairwise_inner_eq_zero
  let b₁₂ := tensorHilbertBasis b₁ b₂
  let w : s₁ × s₂ → HardySpace (ι₁ ⊕ ι₂) := fun q ↦ tensorHardy (T₁ (b₁ q.1)) (T₂ (b₂ q.2))
  have hw_orth : Pairwise fun q₁ q₂ ↦ ⟪w q₁, w q₂⟫_ℂ = 0 := fun q₁ q₂ hne ↦ by
    change ⟪tensorLp2 (T₁ (b₁ q₁.1)).val (T₂ (b₂ q₁.2)).val,
      tensorLp2 (T₁ (b₁ q₂.1)).val (T₂ (b₂ q₂.2)).val⟫_ℂ = 0
    rw [inner_tensorLp2]
    change ⟪T₁ (b₁ q₁.1), T₁ (b₁ q₂.1)⟫_ℂ * ⟪T₂ (b₂ q₁.2), T₂ (b₂ q₂.2)⟫_ℂ = 0
    by_cases h1 : q₁.1 = q₂.1
    · rw [hb₂ (fun h2 ↦ hne (Prod.ext h1 h2)), mul_zero]
    · rw [hb₁ h1, zero_mul]
  have hfam : OrthogonalFamily ℂ (fun q : s₁ × s₂ ↦ ↥(ℂ ∙ w q))
      (fun q ↦ (ℂ ∙ w q).subtypeₗᵢ) := by
    intro q₁ q₂ hne v₁ v₂
    obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp v₁.2
    obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp v₂.2
    change ⟪(v₁ : HardySpace (ι₁ ⊕ ι₂)), (v₂ : HardySpace (ι₁ ⊕ ι₂))⟫_ℂ = 0
    rw [← hc₁, ← hc₂, inner_smul_left, inner_smul_right, hw_orth hne, mul_zero, mul_zero]
  have hw_norm (q : s₁ × s₂) : ‖w q‖ = ‖T₁ (b₁ q.1)‖ * ‖T₂ (b₂ q.2)‖ := by
    change ‖tensorLp2 (T₁ (b₁ q.1)).val (T₂ (b₂ q.2)).val‖ = _
    rw [norm_tensorLp2]; rfl
  have hM : 0 ≤ ‖T₁‖ * ‖T₂‖ := mul_nonneg (norm_nonneg T₁) (norm_nonneg T₂)
  have hw_le (q : s₁ × s₂) : ‖w q‖ ≤ ‖T₁‖ * ‖T₂‖ := by
    rw [hw_norm]
    exact mul_le_mul ((T₁.le_opNorm _).trans (by rw [b₁.orthonormal.1 q.1, mul_one]))
      ((T₂.le_opNorm _).trans (by rw [b₂.orthonormal.1 q.2, mul_one]))
      (norm_nonneg (T₂ (b₂ q.2))) (norm_nonneg T₁)
  let T₁₂ : HardySpace (ι₁ ⊕ ι₂) →L[ℂ] HardySpace (ι₁ ⊕ ι₂) :=
    hfam.linearIsometry.toContinuousLinearMap.comp (makeTensorYL b₁₂ w hM hw_le)
  have hT₁₂_basis (q : s₁ × s₂) : T₁₂ (b₁₂ q) = w q := by
    have hsingle : makeTensorYL b₁₂ w hM hw_le (b₁₂ q) =
        lp.single (E := fun q ↦ ↥(ℂ ∙ w q)) 2 q ⟨w q, Submodule.subset_span rfl⟩ := by
      apply lp.ext; refine funext fun q' ↦ Subtype.ext ?_
      change b₁₂.repr (b₁₂ q) q' • w q' =
        ((lp.single (E := fun q ↦ ↥(ℂ ∙ w q)) 2 q ⟨w q, Submodule.subset_span rfl⟩ q' :
          ↥(ℂ ∙ w q')) : HardySpace (ι₁ ⊕ ι₂))
      rw [b₁₂.repr_self, lp.coeFn_single, lp.coeFn_single]
      by_cases h : q' = q
      · subst h; rw [Pi.single_eq_same, Pi.single_eq_same, one_smul]
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, zero_smul, ZeroMemClass.coe_zero]
    change hfam.linearIsometry (makeTensorYL b₁₂ w hM hw_le (b₁₂ q)) = w q
    rw [hsingle, hfam.linearIsometry_apply_single]; rfl
  refine ⟨T₁₂, fun u v ↦ ?_, ?_⟩
  · have hb12_q (i₁ : s₁) (i₂ : s₂) : tensorHardy (b₁ i₁) (b₂ i₂) = b₁₂ (i₁, i₂) :=
      (congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot
        (orthonormal_tensor b₁ b₂) (orthogonal_span_tensor_eq_bot b₁ b₂)) (i₁, i₂)).symm
    have h_b₁_v (i₁ : s₁) : T₁₂ (tensorHardy (b₁ i₁) v) = tensorHardy (T₁ (b₁ i₁)) (T₂ v) :=
      clm_eq_on_hilbertBasis b₂ (T₁₂.comp (tensorHardyRightCLM (b₁ i₁)))
        ((tensorHardyRightCLM (T₁ (b₁ i₁))).comp T₂) (fun i₂ ↦ by
          dsimp only [ContinuousLinearMap.comp_apply, tensorHardyRightCLM_apply]
          rw [hb12_q, hT₁₂_basis]) v
    exact clm_eq_on_hilbertBasis b₁ (T₁₂.comp (tensorHardyLeftCLM v))
      ((tensorHardyLeftCLM (T₂ v)).comp T₁) h_b₁_v u
  · have hp0 : 0 < p := zero_lt_one.trans_le hp
    have hnull1 := b₁.orthonormal.tendsto_norm_apply_cofinite hT₁
    have hnull2 := b₂.orthonormal.tendsto_norm_apply_cofinite hT₂
    have h1 : ∀ i₁, ‖T₁ (b₁ i₁)‖ ≤ ‖T₁‖ := fun i₁ ↦
      (T₁.le_opNorm (b₁ i₁)).trans_eq (by rw [b₁.orthonormal.1 i₁, mul_one])
    have h2 : ∀ i₂, ‖T₂ (b₂ i₂)‖ ≤ ‖T₂‖ := fun i₂ ↦
      (T₂.le_opNorm (b₂ i₂)).trans_eq (by rw [b₂.orthonormal.1 i₂, mul_one])
    have hnull12 : Tendsto (fun q : s₁ × s₂ ↦ ‖T₁₂ (b₁₂ q)‖) cofinite (𝓝 0) := by
      have h12_eq :
          (fun q : s₁ × s₂ ↦ ‖T₁₂ (b₁₂ q)‖) = fun q ↦ ‖T₁ (b₁ q.1)‖ * ‖T₂ (b₂ q.2)‖ :=
        funext fun q ↦ by rw [hT₁₂_basis, hw_norm]
      rw [h12_eq]
      exact tendsto_norm_prod_cofinite (M₁ := ‖T₁‖) (M₂ := ‖T₂‖)
        (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) h1 h2 hnull1 hnull2
    have hpair12 : Pairwise fun q₁ q₂ ↦ ⟪T₁₂ (b₁₂ q₁), T₁₂ (b₁₂ q₂)⟫_ℂ = 0 := fun q₁ q₂ h ↦ by
      dsimp only; rw [hT₁₂_basis, hT₁₂_basis]; exact hw_orth h
    rw [TauCeti.gauge_schatten_eq_tsum_of_pairwise_inner_eq_zero p hp b₁₂ hpair12 hnull12,
      TauCeti.gauge_schatten_eq_tsum_of_pairwise_inner_eq_zero p hp b₁ hb₁ hnull1,
      TauCeti.gauge_schatten_eq_tsum_of_pairwise_inner_eq_zero p hp b₂ hb₂ hnull2]
    have htsum : (∑' q : s₁ × s₂, ‖T₁₂ (b₁₂ q)‖ₑ ^ p) =
        (∑' i₁ : s₁, ‖T₁ (b₁ i₁)‖ₑ ^ p) * (∑' i₂ : s₂, ‖T₂ (b₂ i₂)‖ₑ ^ p) := by
      simp_rw [hT₁₂_basis, ← ofReal_norm, hw_norm, ENNReal.ofReal_mul (norm_nonneg _),
        ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      rw [tsum_prod']
      dsimp only
      rw [tsum_congr fun _ ↦ ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    rw [htsum, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le)]

private lemma exists_iter_tensor_power {p : ℝ} (hp : 1 ≤ p)
    {ι : Type} [Countable ι] [Finite ι] (f : HardySpace ι) (ϕ : Lp ℂ 2 (torusHaar ι))
    (T : HardySpace ι →L[ℂ] HardySpace ι) (hT : IsHankelOperator T ϕ)
    (hTs : TauCeti.IsSchatten p hp T) :
    ∀ k : ℕ, ∃ (κ : Type) (_ : Countable κ) (_ : Finite κ)
      (fk : HardySpace κ) (ϕk : Lp ℂ 2 (torusHaar κ))
      (Sk : HardySpace κ →L[ℂ] HardySpace κ),
      IsHankelOperator Sk ϕk ∧ TauCeti.IsSchatten p hp Sk ∧
        (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge Sk =
          (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge T ^ (k + 1) ∧
        ⟪ϕk, fk.val⟫_ℂ = ⟪ϕ, f.val⟫_ℂ ^ (k + 1) ∧
        (∫ z : κ → Circle, ‖(fk.val : (κ → Circle) → ℂ) z‖ ∂torusHaar κ) =
          (∫ w : ι → Circle, ‖(f.val : (ι → Circle) → ℂ) w‖ ∂torusHaar ι) ^ (k + 1)
  | 0 => ⟨ι, ‹_›, ‹_›, f, ϕ, T, hT, hTs, (pow_one _).symm, (pow_one _).symm, (pow_one _).symm⟩
  | k + 1 => by
    obtain ⟨κ, hκc, hκf, fk, ϕk, Sk, hSk, hSks, hgauge_k, hinner_k, hint_k⟩ :=
      exists_iter_tensor_power hp f ϕ T hT hTs k
    have hTc : IsCompactOperator T :=
      TauCeti.isCompactOperator_of_gauge_schatten_lt_top hp (gauge_lt_top_of_isSchatten hTs)
    have hSkc : IsCompactOperator Sk :=
      TauCeti.isCompactOperator_of_gauge_schatten_lt_top hp (gauge_lt_top_of_isSchatten hSks)
    obtain ⟨S, hS_tensor, hgauge⟩ := exists_tensorHankel Sk T hSkc hTc p hp
    have hS_hankel : IsHankelOperator S (tensorLp2 ϕk ϕ) := by
      rw [isHankelOperator_iff]
      intro α β
      let α₁ := α.comapDomain Sum.inl Sum.inl_injective.injOn
      let α₂ := α.comapDomain Sum.inr Sum.inr_injective.injOn
      let β₁ := β.comapDomain Sum.inl Sum.inl_injective.injOn
      let β₂ := β.comapDomain Sum.inr Sum.inr_injective.injOn
      have hα : α = α₁.mapDomain Sum.inl + α₂.mapDomain Sum.inr := (finsupp_sum_split α).symm
      have hβ : β = β₁.mapDomain Sum.inl + β₂.mapDomain Sum.inr := (finsupp_sum_split β).symm
      rw [hα, hβ, ← tensorHardy_hardyBasis, ← tensorHardy_hardyBasis, hS_tensor]
      change ⟪tensorLp2 (hardyBasis κ α₁).val (hardyBasis ι α₂).val,
          tensorLp2 (Sk (hardyBasis κ β₁)).val (T (hardyBasis ι β₂)).val⟫_ℂ = _
      rw [inner_tensorLp2]
      change ⟪hardyBasis κ α₁, Sk (hardyBasis κ β₁)⟫_ℂ *
          ⟪hardyBasis ι α₂, T (hardyBasis ι β₂)⟫_ℂ = _
      rw [(isHankelOperator_iff Sk ϕk).mp hSk α₁ β₁, (isHankelOperator_iff T ϕ).mp hT α₂ β₂,
        lpFourierCoeff_tensorLp2]
      have hc1 : (natFinsuppToInt (κ ⊕ ι) (α + β)).comapDomain Sum.inl Sum.inl_injective.injOn =
          natFinsuppToInt κ (α₁ + β₁) := by
        ext i; simp [α₁, β₁, natFinsuppToInt_apply, Finsupp.comapDomain_apply]
      have hc2 : (natFinsuppToInt (κ ⊕ ι) (α + β)).comapDomain Sum.inr Sum.inr_injective.injOn =
          natFinsuppToInt ι (α₂ + β₂) := by
        ext j; simp [α₂, β₂, natFinsuppToInt_apply, Finsupp.comapDomain_apply]
      rw [← hα, ← hβ, hc1, hc2]
    have hS_gauge : (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge S =
        (TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge T ^ (k + 1 + 1) := by
      rw [hgauge, hgauge_k, ← pow_succ]
    have hS_mem : TauCeti.IsSchatten p hp S :=
      TauCeti.OperatorGauge.mem_finiteSubmodule.mpr
        (by rw [TauCeti.OperatorIdealFamily.operatorGauge_apply, hS_gauge]
            exact ENNReal.pow_lt_top (gauge_lt_top_of_isSchatten hTs))
    refine ⟨κ ⊕ ι, inferInstance, inferInstance, tensorHardy fk f, tensorLp2 ϕk ϕ, S,
      hS_hankel, hS_mem, hS_gauge, ?_, ?_⟩
    · rw [tensorHardy_val, inner_tensorLp2, hinner_k, ← pow_succ]
    · rw [tensorHardy_val, integral_norm_tensorLp2, hint_k, ← pow_succ]

/-- **Brevig–Perfekt duality inequality** on any finite torus $\mathbb{T}^\iota$, derived from
assuming that every Schatten $p$-class Hankel operator on $H^2(\mathbb{T}^\infty)$ admits a
bounded symbol. -/
theorem brevigPerfekt_duality_of_finite {p : ℝ} (hp : 1 ≤ p)
    (hNehari : ∀ T : HardySpace ℕ →L[ℂ] HardySpace ℕ, ∀ ϕ : Lp ℂ 2 (torusHaar ℕ),
      IsHankelOperator T ϕ → TauCeti.IsSchatten p hp T → AdmitsBoundedSymbol T)
    {ι : Type} [Countable ι] [Finite ι] (f : HardySpace ι) (ϕ : Lp ℂ 2 (torusHaar ι))
    (T : HardySpace ι →L[ℂ] HardySpace ι) (hT : IsHankelOperator T ϕ)
    (hTs : TauCeti.IsSchatten p hp T) :
    ‖⟪ϕ, f.val⟫_ℂ‖ ≤
      ((TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge T).toReal *
        ∫ z : ι → Circle, ‖(f.val : (ι → Circle) → ℂ) z‖ ∂torusHaar ι := by
  obtain ⟨C, hC0, hstep⟩ := stepA_duality_bound hp hNehari
  let a : ℝ := ‖⟪ϕ, f.val⟫_ℂ‖
  let b : ℝ := ((TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge T).toReal *
    ∫ z : ι → Circle, ‖(f.val : (ι → Circle) → ℂ) z‖ ∂torusHaar ι
  have hb0 : 0 ≤ b := mul_nonneg ENNReal.toReal_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
  have hpow : ∀ k : ℕ, a ^ (k + 1) ≤ C * b ^ (k + 1) := fun k ↦ by
    obtain ⟨κ, hκc, hκf, fk, ϕk, Sk, hSk, hSks, hgauge_k, hinner_k, hint_k⟩ :=
      exists_iter_tensor_power hp f ϕ T hT hTs k
    have hbound := hstep κ fk ϕk Sk hSk hSks
    rw [hinner_k, norm_pow, hint_k, hgauge_k, ENNReal.toReal_pow] at hbound
    simpa [a, b, mul_pow, mul_assoc] using hbound
  by_contra hlt
  push Not at hlt
  rcases eq_or_lt_of_le hb0 with hb_eq | hb_pos
  · have h1 := hpow 0
    rw [pow_one, pow_one, ← hb_eq, mul_zero] at h1
    linarith
  · have hr : 1 < a / b := (one_lt_div hb_pos).mpr hlt
    have hbdd : ∀ k : ℕ, (a / b) ^ (k + 1) ≤ C := fun k ↦ by
      rw [div_pow, div_le_iff₀ (pow_pos hb_pos _)]
      exact hpow k
    obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hr).eventually_gt_atTop C).exists
    exact (hbdd k).not_gt (lt_of_lt_of_le hk (pow_le_pow_right₀ hr.le (Nat.le_succ k)))

/-- **Brevig–Perfekt duality inequality** `\eqref{eq2}` on $\mathbb{T}^n$, derived from assuming
that every Schatten $p$-class Hankel operator on $H^2(\mathbb{T}^\infty)$ admits a bounded
symbol. -/
theorem brevigPerfekt_duality {p : ℝ} (hp : 1 ≤ p)
    (hNehari : ∀ T : HardySpace ℕ →L[ℂ] HardySpace ℕ, ∀ ϕ : Lp ℂ 2 (torusHaar ℕ),
      IsHankelOperator T ϕ → TauCeti.IsSchatten p hp T → AdmitsBoundedSymbol T)
    (n : ℕ) (f ϕ : HardySpace (Fin n)) (T : HardySpace (Fin n) →L[ℂ] HardySpace (Fin n))
    (hT : IsHankelOperator T ϕ.val) (hTs : TauCeti.IsSchatten p hp T) :
    ‖⟪ϕ.val, f.val⟫_ℂ‖ ≤
      ((TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge T).toReal *
        ∫ z : Fin n → Circle, ‖(f.val : (Fin n → Circle) → ℂ) z‖ ∂torusHaar (Fin n) :=
  brevigPerfekt_duality_of_finite hp hNehari f ϕ.val T hT hTs

end Papers.arxiv_2610_06728
