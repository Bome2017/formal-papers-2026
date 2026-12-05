module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Lakshmi Lavanya, "Differentiation and
   Shift Property Characterisations of the Group Fourier Transform on the Heisenberg Group",
   arXiv:2610.40508, https://arxiv.org/abs/2610.40508. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.MeasureTheory.Function.Lp.Multiplication

import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Preliminaries on the Heisenberg Group and Schrödinger Representations

Formalizes Subsection 2.1 of Section 2 (`\label{sec:prelims}`) of R. Lakshmi Lavanya,
*Differentiation and Shift Property Characterisations of the Group Fourier Transform on the
Heisenberg Group* (`arXiv:2610.40508`).

## Main declarations

- `HeisenbergHn`, `HeisenbergHn.toProd`, `HeisenbergHn.toEuclid`, `haarMeasure`: the
  $(2n + 1)$-dimensional Heisenberg group $\mathbb{H}^n = \mathbb{C}^n \times \mathbb{R}$ and
  its bi-invariant Haar measure.
- `L2Rn`, `L1Hn`, `SchwartzRn`, `SchwartzHn`, `l2Pairing`, `schwartzToL2`, `schwartzToL1`:
  function spaces, the $L^2(\mathbb{R}^n)$ inner product (linear in the first argument,
  conjugate-linear in the second), and continuous Schwartz embeddings.
- `schrodingerRep`, `groupFourierTransformHn`, `groupFourierTransformHnCLM`: Schrödinger
  representations $\pi_\lambda$, unitarity, adjoints, strong continuity, and the group Fourier
  transform $\pi_\lambda(f)$.

## Source correspondence

- `Diiferentiation_and_Shift_Characterisations.tex`, Section 2 (lines 143--175).

-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2610_40508

/-! ### Heisenberg Group and Bi-Invariant Haar Measure -/

section HeisenbergGroup

/-- The $(2n + 1)$-dimensional Heisenberg group $\mathbb{H}^n = \mathbb{C}^n \times \mathbb{R}$
with $(z, t)(w, s) = (z + w, t + s + \tfrac{1}{2}\mathrm{Im}(z \cdot \overline{w}))$. -/
@[ext]
structure HeisenbergHn (n : ℕ) where
  /-- Horizontal $\mathbb{C}^n$ component $z$. -/
  horiz : EuclideanSpace ℂ (Fin n)
  /-- Central $\mathbb{R}$ component $t$. -/
  vert : ℝ

namespace HeisenbergHn

variable {n : ℕ}

instance instOne : One (HeisenbergHn n) := ⟨⟨0, 0⟩⟩
instance instMul : Mul (HeisenbergHn n) :=
  ⟨fun g h ↦ ⟨g.horiz + h.horiz, g.vert + h.vert + (1 / 2 : ℝ) * (inner ℂ h.horiz g.horiz).im⟩⟩
instance instInv : Inv (HeisenbergHn n) := ⟨fun g ↦ ⟨-g.horiz, -g.vert⟩⟩

@[simp, grind =] theorem one_horiz : (1 : HeisenbergHn n).horiz = 0 := rfl
@[simp, grind =] theorem one_vert : (1 : HeisenbergHn n).vert = 0 := rfl
@[simp, grind =] theorem mul_horiz (g h : HeisenbergHn n) :
    (g * h).horiz = g.horiz + h.horiz := rfl
@[simp, grind =] theorem mul_vert (g h : HeisenbergHn n) :
    (g * h).vert = g.vert + h.vert + (1 / 2 : ℝ) * (inner ℂ h.horiz g.horiz).im := rfl
@[simp, grind =] theorem inv_horiz (g : HeisenbergHn n) : g⁻¹.horiz = -g.horiz := rfl
@[simp, grind =] theorem inv_vert (g : HeisenbergHn n) : g⁻¹.vert = -g.vert := rfl

theorem inner_im_eq_sum (z w : EuclideanSpace ℂ (Fin n)) :
    (inner ℂ w z).im = ∑ j : Fin n, ((z j).im * (w j).re - (z j).re * (w j).im) := by
  rw [PiLp.inner_apply, Complex.im_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply]; ring

instance instGroup : Group (HeisenbergHn n) where
  mul_assoc g h k := by
    ext; · simp [add_assoc]
    · simp only [mul_vert, mul_horiz, inner_add_left, inner_add_right, Complex.add_im]; ring
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  inv_mul_cancel g := by
    ext; · simp
    · simp only [mul_vert, inv_vert, one_vert, inv_horiz, inner_neg_right, Complex.neg_im,
        show (inner ℂ g.horiz g.horiz).im = 0 from inner_self_im (𝕜 := ℂ) g.horiz]; ring

instance instNontrivial : Nontrivial (HeisenbergHn n) :=
  ⟨1, ⟨0, 1⟩, fun h ↦ by have hv := congrArg HeisenbergHn.vert h; norm_num at hv⟩

/-- One-parameter subgroup $r \mapsto (r e_j, 0)$. -/
def horizRe (j : Fin n) (r : ℝ) : HeisenbergHn n := ⟨r • EuclideanSpace.single j (1 : ℂ), 0⟩
/-- One-parameter subgroup $r \mapsto (i r e_j, 0)$. -/
def horizIm (j : Fin n) (r : ℝ) : HeisenbergHn n := ⟨r • EuclideanSpace.single j Complex.I, 0⟩
/-- One-parameter central subgroup $r \mapsto (0, r)$. -/
def vertCurve (r : ℝ) : HeisenbergHn n := ⟨0, r⟩

@[simp, grind =] theorem horizRe_horiz (j : Fin n) (r : ℝ) :
    (horizRe (n := n) j r).horiz = r • EuclideanSpace.single j (1 : ℂ) := rfl
@[simp, grind =] theorem horizRe_vert (j : Fin n) (r : ℝ) : (horizRe (n := n) j r).vert = 0 := rfl
@[simp, grind =] theorem horizIm_horiz (j : Fin n) (r : ℝ) :
    (horizIm (n := n) j r).horiz = r • EuclideanSpace.single j Complex.I := rfl
@[simp, grind =] theorem horizIm_vert (j : Fin n) (r : ℝ) : (horizIm (n := n) j r).vert = 0 := rfl
@[simp, grind =] theorem vertCurve_horiz (r : ℝ) : (vertCurve (n := n) r).horiz = 0 := rfl
@[simp, grind =] theorem vertCurve_vert (r : ℝ) : (vertCurve (n := n) r).vert = r := rfl

@[simp, grind =] theorem horizRe_zero (j : Fin n) : horizRe (n := n) j 0 = 1 := by
  ext <;> simp
@[simp, grind =] theorem horizIm_zero (j : Fin n) : horizIm (n := n) j 0 = 1 := by
  ext <;> simp
@[simp, grind =] theorem vertCurve_zero : vertCurve (n := n) 0 = 1 := rfl

private lemma inner_smul_single_im (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) (r : ℝ) (c : ℂ) :
    (inner ℂ (r • EuclideanSpace.single j c) z).im =
      r * ((z j).im * c.re - (z j).re * c.im) := by
  rw [inner_im_eq_sum, Finset.sum_eq_single j (fun _ _ h ↦ by simp [h])
    fun h ↦ absurd (Finset.mem_univ j) h]
  simp [Complex.real_smul]; ring

theorem mul_horizRe (g : HeisenbergHn n) (j : Fin n) (r : ℝ) :
    g * horizRe j r = ⟨g.horiz + r • EuclideanSpace.single j (1 : ℂ),
      g.vert + (1 / 2 : ℝ) * r * (g.horiz j).im⟩ := by
  ext; · rfl
  · simp [horizRe, inner_smul_single_im]; ring

theorem mul_horizIm (g : HeisenbergHn n) (j : Fin n) (r : ℝ) :
    g * horizIm j r = ⟨g.horiz + r • EuclideanSpace.single j Complex.I,
      g.vert - (1 / 2 : ℝ) * r * (g.horiz j).re⟩ := by
  ext; · rfl
  · simp [horizIm, inner_smul_single_im]; ring

theorem mul_vertCurve (g : HeisenbergHn n) (r : ℝ) : g * vertCurve r = ⟨g.horiz, g.vert + r⟩ := by
  ext <;> simp [vertCurve]
theorem vertCurve_mul (g : HeisenbergHn n) (r : ℝ) : vertCurve r * g = g * vertCurve r := by
  ext <;> simp [vertCurve, add_comm]

instance instTopologicalSpace : TopologicalSpace (HeisenbergHn n) :=
  TopologicalSpace.induced (fun g : HeisenbergHn n ↦ (g.horiz, g.vert)) inferInstance

/-- Coordinate homeomorphism $\mathbb{H}^n \simeq_t \mathbb{C}^n \times \mathbb{R}$. -/
def toProd (n : ℕ) : HeisenbergHn n ≃ₜ EuclideanSpace ℂ (Fin n) × ℝ where
  toFun g := (g.horiz, g.vert)
  invFun zt := ⟨zt.1, zt.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[simp, grind =] theorem toProd_apply (g : HeisenbergHn n) : toProd n g = (g.horiz, g.vert) := rfl
@[simp, grind =] theorem toProd_symm_apply (zt : EuclideanSpace ℂ (Fin n) × ℝ) :
    (toProd n).symm zt = ⟨zt.1, zt.2⟩ := rfl
theorem continuous_horiz : Continuous (HeisenbergHn.horiz (n := n)) :=
  continuous_fst.comp (toProd n).continuous
theorem continuous_vert : Continuous (HeisenbergHn.vert (n := n)) :=
  continuous_snd.comp (toProd n).continuous

instance instT2Space : T2Space (HeisenbergHn n) := (toProd n).isEmbedding.t2Space
instance instSecondCountableTopology : SecondCountableTopology (HeisenbergHn n) :=
  (toProd n).isEmbedding.secondCountableTopology
instance instLocallyCompactSpace : LocallyCompactSpace (HeisenbergHn n) :=
  (toProd n).isOpenEmbedding.locallyCompactSpace

instance instIsTopologicalGroup : IsTopologicalGroup (HeisenbergHn n) where
  continuous_mul := (toProd n).symm.continuous.comp
    (((continuous_horiz.comp continuous_fst).add (continuous_horiz.comp continuous_snd)).prodMk
      (((continuous_vert.comp continuous_fst).add (continuous_vert.comp continuous_snd)).add
        (continuous_const.mul (Complex.continuous_im.comp
          ((continuous_horiz.comp continuous_snd).inner (continuous_horiz.comp continuous_fst))))))
  continuous_inv :=
    (toProd n).symm.continuous.comp (continuous_horiz.neg.prodMk continuous_vert.neg)

instance instMeasurableSpace : MeasurableSpace (HeisenbergHn n) := borel (HeisenbergHn n)
instance instBorelSpace : BorelSpace (HeisenbergHn n) := ⟨rfl⟩

/-- Index equivalence $(n \oplus n) \oplus 1 \simeq \mathrm{Fin}\,(2n+1)$. -/
def coordIdxEquiv (n : ℕ) : (Fin n ⊕ Fin n) ⊕ Unit ≃ Fin (2 * n + 1) :=
  ((Equiv.sumCongr (Equiv.refl (Fin n)) (Equiv.refl (Fin n))).trans
    (finSumFinEquiv (m := n) (n := n))).sumCongr
      ⟨fun _ ↦ 0, fun _ ↦ (), fun _ ↦ rfl, fun _ ↦ Subsingleton.elim _ _⟩
    |>.trans (finSumFinEquiv (m := n + n) (n := 1)) |>.trans (finCongr (by omega))

/-- Real-coordinate map from $\mathbb{C}^n \times \mathbb{R}$ to $\mathbb{R}^{2n+1}$. -/
def prodToEuclidFun (n : ℕ) (zt : WithLp 2 (EuclideanSpace ℂ (Fin n) × ℝ)) :
    EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  WithLp.toLp 2 fun i ↦ match (coordIdxEquiv n).symm i with
    | Sum.inl (Sum.inl j) => ((WithLp.ofLp zt).1 j).re
    | Sum.inl (Sum.inr j) => ((WithLp.ofLp zt).1 j).im
    | Sum.inr () => (WithLp.ofLp zt).2

/-- Inverse map from $\mathbb{R}^{2n+1}$ to $\mathbb{C}^n \times \mathbb{R}$. -/
def euclidToProdFun (n : ℕ) (v : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    WithLp 2 (EuclideanSpace ℂ (Fin n) × ℝ) :=
  WithLp.toLp 2 (WithLp.toLp 2 fun j : Fin n ↦
    ⟨v (coordIdxEquiv n (Sum.inl (Sum.inl j))), v (coordIdxEquiv n (Sum.inl (Sum.inr j)))⟩,
    v (coordIdxEquiv n (Sum.inr ())))

/-- Linear isometry $\mathbb{C}^n \times_2 \mathbb{R} \simeq_{\mathrm{li}} \mathbb{R}^{2n+1}$. -/
def prodToEuclidL2 (n : ℕ) :
    WithLp 2 (EuclideanSpace ℂ (Fin n) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)) where
  toFun := prodToEuclidFun n
  invFun := euclidToProdFun n
  map_add' x y := by
    ext i; dsimp [prodToEuclidFun]; rcases (coordIdxEquiv n).symm i with (j | j) | ⟨⟩ <;> simp
  map_smul' c x := by
    ext i; dsimp [prodToEuclidFun]; rcases (coordIdxEquiv n).symm i with (j | j) | ⟨⟩ <;> simp
  left_inv x := by
    apply WithLp.ofLp_injective; ext j
    · apply Complex.ext <;> simp [prodToEuclidFun, euclidToProdFun]
    · simp [prodToEuclidFun, euclidToProdFun]
  right_inv v := by
    ext i; dsimp only [prodToEuclidFun, euclidToProdFun, WithLp.ofLp_toLp]
    generalize h : (coordIdxEquiv n).symm i = idx
    have hi := (Equiv.symm_apply_eq _).mp h; subst hi
    rcases idx with (j | j) | ⟨⟩ <;> simp
  norm_map' x := by
    refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
    rw [EuclideanSpace.norm_sq_eq, WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [← (coordIdxEquiv n).sum_comp]; simp only [Fintype.sum_sum_type, Fintype.sum_unique]
    change ∑ a₁, (prodToEuclidFun n x (coordIdxEquiv n (Sum.inl (Sum.inl a₁)))) ^ 2 +
        ∑ a₂, (prodToEuclidFun n x (coordIdxEquiv n (Sum.inl (Sum.inr a₂)))) ^ 2 +
        (prodToEuclidFun n x (coordIdxEquiv n (Sum.inr ()))) ^ 2 =
      ∑ j, ‖(WithLp.ofLp x).1 j‖ ^ 2 + (WithLp.ofLp x).2 ^ 2
    simp only [prodToEuclidFun, WithLp.ofLp_toLp, Equiv.symm_apply_apply]
    have hsum : ∑ j : Fin n, ‖(WithLp.ofLp x).1 j‖ ^ 2 =
        ∑ j : Fin n, ((WithLp.ofLp x).1 j).re ^ 2 +
          ∑ j : Fin n, ((WithLp.ofLp x).1 j).im ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hsum]

/-- Real-Euclidean homeomorphism $\mathbb{H}^n \simeq_t \mathbb{R}^{2n + 1}$. -/
def toEuclid (n : ℕ) : HeisenbergHn n ≃ₜ EuclideanSpace ℝ (Fin (2 * n + 1)) :=
  (toProd n).trans
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℂ (Fin n)) ℝ).symm.toHomeomorph.trans
      (prodToEuclidL2 n).toHomeomorph)

end HeisenbergHn

/-- Bi-invariant Haar measure on $\mathbb{H}^n$. -/
def haarMeasure (n : ℕ) : Measure (HeisenbergHn n) :=
  Measure.map (HeisenbergHn.toProd n).symm volume

section HaarProperties

variable {n : ℕ}

theorem haarMeasure_def (n : ℕ) :
    haarMeasure n = Measure.map (HeisenbergHn.toProd n).symm volume := rfl
theorem measurePreserving_toProd_symm (n : ℕ) :
    MeasurePreserving (HeisenbergHn.toProd n).symm volume (haarMeasure n) :=
  (HeisenbergHn.toProd n).symm.measurable.measurePreserving volume
theorem measurePreserving_toProd (n : ℕ) :
    MeasurePreserving (HeisenbergHn.toProd n) (haarMeasure n) volume :=
  ⟨(HeisenbergHn.toProd n).continuous.measurable, by
    rw [haarMeasure_def, Measure.map_map (HeisenbergHn.toProd n).continuous.measurable
      (HeisenbergHn.toProd n).symm.continuous.measurable,
      show ⇑(HeisenbergHn.toProd n) ∘ ⇑(HeisenbergHn.toProd n).symm = id from
        funext (HeisenbergHn.toProd n).apply_symm_apply, Measure.map_id]⟩
theorem measurePreserving_toEuclid (n : ℕ) :
    MeasurePreserving (HeisenbergHn.toEuclid n) (haarMeasure n) volume :=
  (HeisenbergHn.prodToEuclidL2 n).measurePreserving.comp
    ((WithLp.volume_preserving_toLp (EuclideanSpace ℂ (Fin n)) ℝ).comp
      (measurePreserving_toProd n))
theorem measurePreserving_toEuclid_symm (n : ℕ) :
    MeasurePreserving (HeisenbergHn.toEuclid n).symm volume (haarMeasure n) :=
  ⟨(HeisenbergHn.toEuclid n).symm.continuous.measurable, by
    rw [← (measurePreserving_toEuclid n).map_eq,
      Measure.map_map (HeisenbergHn.toEuclid n).symm.continuous.measurable
        (HeisenbergHn.toEuclid n).continuous.measurable,
      show ⇑(HeisenbergHn.toEuclid n).symm ∘ ⇑(HeisenbergHn.toEuclid n) = id from
        funext (HeisenbergHn.toEuclid n).symm_apply_apply, Measure.map_id]⟩

instance instSigmaFiniteHaarMeasure : SigmaFinite (haarMeasure n) :=
  (HeisenbergHn.toProd n).symm.measurableEmbedding.sigmaFinite_map
instance instIsFiniteMeasureOnCompactsHaarMeasure : IsFiniteMeasureOnCompacts (haarMeasure n) :=
  ⟨fun K hK ↦ by
    rw [haarMeasure_def, Measure.map_apply (HeisenbergHn.toProd n).symm.continuous.measurable
      hK.measurableSet]
    exact (((HeisenbergHn.toProd n).symm.isClosedEmbedding.isProperMap.isCompact_preimage
      hK).measure_lt_top)⟩
instance instIsLocallyFiniteMeasureHaarMeasure : IsLocallyFiniteMeasure (haarMeasure n) :=
  inferInstance
instance instIsOpenPosMeasureHaarMeasure : (haarMeasure n).IsOpenPosMeasure :=
  (HeisenbergHn.toProd n).symm.continuous.isOpenPosMeasure_map
    (HeisenbergHn.toProd n).symm.surjective

private theorem map_shear_prod (F : HeisenbergHn n → HeisenbergHn n) (hF : Measurable F)
    (z₀ : EuclideanSpace ℂ (Fin n)) (φ : EuclideanSpace ℂ (Fin n) → ℝ) (hφ : Measurable φ)
    (hcomm : ∀ z t, F ⟨z, t⟩ = ⟨z₀ + z, t + φ z⟩) :
    Measure.map F (haarMeasure n) = haarMeasure n := by
  let T : EuclideanSpace ℂ (Fin n) × ℝ → EuclideanSpace ℂ (Fin n) × ℝ :=
    fun zt ↦ (z₀ + zt.1, zt.2 + φ zt.1)
  have hT_meas : Measurable T :=
    (measurable_const.add measurable_fst).prodMk (measurable_snd.add (hφ.comp measurable_fst))
  have hT_vol : Measure.map T volume = volume := Measure.ext fun s hs ↦ by
    rw [Measure.map_apply hT_meas hs, Measure.volume_eq_prod, Measure.prod_apply (hT_meas hs),
      Measure.prod_apply hs]
    simp_rw [show ∀ x : EuclideanSpace ℂ (Fin n),
      volume (Prod.mk x ⁻¹' (T ⁻¹' s)) = volume (Prod.mk (z₀ + x) ⁻¹' s) from fun x ↦
        measure_preimage_add_right volume (φ x) (Prod.mk (z₀ + x) ⁻¹' s)]
    exact lintegral_add_left_eq_self (fun x ↦ volume (Prod.mk x ⁻¹' s)) z₀
  have hcomp : F ∘ (HeisenbergHn.toProd n).symm = (HeisenbergHn.toProd n).symm ∘ T :=
    funext fun ⟨z, t⟩ ↦ hcomm z t
  rw [haarMeasure_def, Measure.map_map hF (HeisenbergHn.toProd n).symm.continuous.measurable,
    hcomp, ← Measure.map_map (HeisenbergHn.toProd n).symm.continuous.measurable hT_meas, hT_vol]

/-- Left multiplication preserves `haarMeasure n`. -/
theorem measurePreserving_mul_left (n : ℕ) (g : HeisenbergHn n) :
    MeasurePreserving (fun h : HeisenbergHn n ↦ g * h) (haarMeasure n) (haarMeasure n) :=
  ⟨(continuous_const_mul g).measurable, map_shear_prod (fun h ↦ g * h)
    (continuous_const_mul g).measurable g.horiz
    (fun z ↦ g.vert + (1 / 2 : ℝ) * (inner ℂ z g.horiz).im) (by fun_prop)
    fun z t ↦ by ext <;> simp [HeisenbergHn.mul_horiz, HeisenbergHn.mul_vert]; ring⟩

/-- Right multiplication preserves `haarMeasure n`. -/
theorem measurePreserving_mul_right (n : ℕ) (g : HeisenbergHn n) :
    MeasurePreserving (fun h : HeisenbergHn n ↦ h * g) (haarMeasure n) (haarMeasure n) :=
  ⟨(continuous_mul_const g).measurable, map_shear_prod (fun h ↦ h * g)
    (continuous_mul_const g).measurable g.horiz
    (fun z ↦ g.vert + (1 / 2 : ℝ) * (inner ℂ g.horiz z).im) (by fun_prop)
    fun z t ↦ by
      ext
      · simp [HeisenbergHn.mul_horiz, add_comm]
      · simp [HeisenbergHn.mul_vert]; ring⟩

/-- Inversion preserves `haarMeasure n`. -/
theorem measurePreserving_inv (n : ℕ) :
    MeasurePreserving (fun h : HeisenbergHn n ↦ h⁻¹) (haarMeasure n) (haarMeasure n) := by
  refine ⟨continuous_inv.measurable, ?_⟩
  have hneg : MeasurePreserving (fun zt : EuclideanSpace ℂ (Fin n) × ℝ ↦ (-zt.1, -zt.2))
      volume volume := by
    rw [Measure.volume_eq_prod]
    exact (Measure.measurePreserving_neg volume).prod (Measure.measurePreserving_neg volume)
  have hcomp : (fun h : HeisenbergHn n ↦ h⁻¹) ∘ (HeisenbergHn.toProd n).symm =
      (HeisenbergHn.toProd n).symm ∘ fun zt ↦ (-zt.1, -zt.2) := funext fun ⟨_, _⟩ ↦ rfl
  rw [haarMeasure_def, Measure.map_map continuous_inv.measurable
      (HeisenbergHn.toProd n).symm.continuous.measurable,
    hcomp, ← Measure.map_map (HeisenbergHn.toProd n).symm.continuous.measurable
      hneg.measurable, hneg.map_eq]

instance instIsMulLeftInvariantHaarMeasure : (haarMeasure n).IsMulLeftInvariant :=
  ⟨fun g ↦ (measurePreserving_mul_left n g).map_eq⟩
instance instIsMulRightInvariantHaarMeasure : (haarMeasure n).IsMulRightInvariant :=
  ⟨fun g ↦ (measurePreserving_mul_right n g).map_eq⟩

end HaarProperties

end HeisenbergGroup

/-! ### Function Spaces, Inner Product, and Schwartz Embeddings -/

section Spaces

/-- The Hilbert space $L^2(\mathbb{R}^n; \mathbb{C})$. -/
abbrev L2Rn (n : ℕ) := Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))
/-- The Banach space $L^1(\mathbb{H}^n; \mathbb{C})$. -/
abbrev L1Hn (n : ℕ) := Lp ℂ 1 (haarMeasure n)
/-- The Schwartz space $\mathcal{S}(\mathbb{R}^n; \mathbb{C})$. -/
abbrev SchwartzRn (n : ℕ) := 𝓢(EuclideanSpace ℝ (Fin n), ℂ)
/-- The Schwartz space $\mathcal{S}(\mathbb{H}^n; \mathbb{C})$. -/
abbrev SchwartzHn (n : ℕ) := 𝓢(EuclideanSpace ℂ (Fin n) × ℝ, ℂ)

variable {n : ℕ}

/-- $L^2(\mathbb{R}^n)$ inner product, linear in the first argument and conjugate-linear in the
second. -/
def l2Pairing (φ ψ : L2Rn n) : ℂ := ⟪ψ, φ⟫_ℂ
theorem l2Pairing_def (φ ψ : L2Rn n) : l2Pairing φ ψ = ⟪ψ, φ⟫_ℂ := rfl
@[simp] theorem l2Pairing_add_left (φ₁ φ₂ ψ : L2Rn n) :
    l2Pairing (φ₁ + φ₂) ψ = l2Pairing φ₁ ψ + l2Pairing φ₂ ψ := inner_add_right ψ φ₁ φ₂
@[simp] theorem l2Pairing_add_right (φ ψ₁ ψ₂ : L2Rn n) :
    l2Pairing φ (ψ₁ + ψ₂) = l2Pairing φ ψ₁ + l2Pairing φ ψ₂ := inner_add_left ψ₁ ψ₂ φ
@[simp] theorem l2Pairing_sub_left (φ₁ φ₂ ψ : L2Rn n) :
    l2Pairing (φ₁ - φ₂) ψ = l2Pairing φ₁ ψ - l2Pairing φ₂ ψ := inner_sub_right ψ φ₁ φ₂
@[simp] theorem l2Pairing_sub_right (φ ψ₁ ψ₂ : L2Rn n) :
    l2Pairing φ (ψ₁ - ψ₂) = l2Pairing φ ψ₁ - l2Pairing φ ψ₂ := inner_sub_left ψ₁ ψ₂ φ
@[simp] theorem l2Pairing_smul_left (c : ℂ) (φ ψ : L2Rn n) :
    l2Pairing (c • φ) ψ = c * l2Pairing φ ψ := inner_smul_right ψ φ c
@[simp] theorem l2Pairing_smul_right (c : ℂ) (φ ψ : L2Rn n) :
    l2Pairing φ (c • ψ) = starRingEnd ℂ c * l2Pairing φ ψ := inner_smul_left ψ φ c
theorem l2Pairing_conj_symm (φ ψ : L2Rn n) : starRingEnd ℂ (l2Pairing φ ψ) = l2Pairing ψ φ :=
  inner_conj_symm φ ψ

theorem l2Pairing_eq_integral (φ ψ : L2Rn n) :
    l2Pairing φ ψ = ∫ ξ, φ ξ * starRingEnd ℂ (ψ ξ) := by
  rw [l2Pairing_def, L2.inner_def]
  exact integral_congr_ae (.of_forall fun ξ ↦ by dsimp only; rw [RCLike.inner_apply, mul_comm])

/-- Continuous embedding $\mathcal{S}(\mathbb{R}^n) \hookrightarrow L^2(\mathbb{R}^n)$. -/
def schwartzToL2 (n : ℕ) : SchwartzRn n →L[ℂ] L2Rn n := SchwartzMap.toLpCLM ℂ ℂ 2 volume
@[simp] theorem schwartzToL2_apply (φ : SchwartzRn n) :
    schwartzToL2 n φ = φ.toLp 2 volume := rfl
theorem coeFn_schwartzToL2 (φ : SchwartzRn n) :
    (⇑(schwartzToL2 n φ) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] φ := φ.coeFn_toLp 2 volume
theorem denseRange_schwartzToL2 (n : ℕ) : DenseRange (schwartzToL2 n) :=
  SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top

theorem l2Pairing_schwartzToL2 (φ ψ : SchwartzRn n) :
    l2Pairing (schwartzToL2 n φ) (schwartzToL2 n ψ) = ∫ ξ, φ ξ * starRingEnd ℂ (ψ ξ) := by
  rw [l2Pairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_schwartzToL2 φ, coeFn_schwartzToL2 ψ] with ξ hφ hψ; rw [hφ, hψ]

/-- Continuous embedding $\mathcal{S}(\mathbb{H}^n) \hookrightarrow L^1(\mathbb{H}^n)$. -/
def schwartzToL1 (n : ℕ) : SchwartzHn n →L[ℂ] L1Hn n :=
  have : (volume : Measure (EuclideanSpace ℂ (Fin n) × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  (Lp.compMeasurePreservingₗᵢ ℂ (HeisenbergHn.toProd n)
    (measurePreserving_toProd n)).toContinuousLinearMap.comp (SchwartzMap.toLpCLM ℂ ℂ 1 volume)

theorem coeFn_schwartzToL1 (f : SchwartzHn n) :
    (⇑(schwartzToL1 n f) : HeisenbergHn n → ℂ) =ᵐ[haarMeasure n]
      fun g ↦ f (HeisenbergHn.toProd n g) := by
  have : (volume : Measure (EuclideanSpace ℂ (Fin n) × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  rw [schwartzToL1, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    Lp.compMeasurePreservingₗᵢ_apply_coe]
  exact (Lp.coeFn_compMeasurePreserving _ (measurePreserving_toProd n)).trans
    ((measurePreserving_toProd n).quasiMeasurePreserving.ae_eq_comp (f.coeFn_toLp 1 volume))

theorem integral_schwartzToL1 (f : SchwartzHn n) :
    ∫ g, (schwartzToL1 n f : HeisenbergHn n → ℂ) g ∂(haarMeasure n) = ∫ zt, f zt := by
  rw [integral_congr_ae (coeFn_schwartzToL1 f)]
  exact (measurePreserving_toProd n).integral_comp'
    (f := (HeisenbergHn.toProd n).toMeasurableEquiv) f

theorem denseRange_schwartzToL1 (n : ℕ) : DenseRange (schwartzToL1 n) := by
  have : (volume : Measure (EuclideanSpace ℂ (Fin n) × ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hsurj : Function.Surjective (Lp.compMeasurePreservingₗᵢ ℂ (HeisenbergHn.toProd n)
      (measurePreserving_toProd n) : Lp ℂ 1 volume →ₗᵢ[ℂ] L1Hn n) := fun u ↦ by
    refine ⟨Lp.compMeasurePreserving (HeisenbergHn.toProd n).symm
      (measurePreserving_toProd_symm n) u, Lp.ext ?_⟩
    rw [Lp.compMeasurePreservingₗᵢ_apply_coe]
    filter_upwards [Lp.coeFn_compMeasurePreserving
        (Lp.compMeasurePreserving (HeisenbergHn.toProd n).symm
          (measurePreserving_toProd_symm n) u) (measurePreserving_toProd n),
      (measurePreserving_toProd n).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving u (measurePreserving_toProd_symm n))] with g h1 h2
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply] at h1 h2; exact h1.trans h2
  exact hsurj.denseRange.comp (SchwartzMap.denseRange_toLpCLM (E := EuclideanSpace ℂ (Fin n) × ℝ)
    (F := ℂ) (p := 1) ENNReal.one_ne_top)
    (Lp.compMeasurePreservingₗᵢ ℂ (HeisenbergHn.toProd n) (measurePreserving_toProd n)).continuous

end Spaces

/-! ### Schrödinger Representations and Group Fourier Transform -/

section Schrodinger

variable {n : ℕ}

/-- Real part projection $\mathbb{C}^n \to_{\mathbb{R}} \mathbb{R}^n$. -/
def horizReVec (n : ℕ) : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun z := WithLp.toLp 2 fun j ↦ (z j).re
  map_add' _ _ := by ext j; simp
  map_smul' _ _ := by ext j; simp
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ Complex.continuous_re.comp (PiLp.continuous_apply 2 _ j))

/-- Imaginary part projection $\mathbb{C}^n \to_{\mathbb{R}} \mathbb{R}^n$. -/
def horizImVec (n : ℕ) : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun z := WithLp.toLp 2 fun j ↦ (z j).im
  map_add' _ _ := by ext j; simp
  map_smul' _ _ := by ext j; simp
  cont := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ Complex.continuous_im.comp (PiLp.continuous_apply 2 _ j))

@[simp] theorem horizReVec_apply (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    horizReVec n z j = (z j).re := rfl
@[simp] theorem horizImVec_apply (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    horizImVec n z j = (z j).im := rfl

theorem inner_horizReVec_horizImVec_sub (z w : EuclideanSpace ℂ (Fin n)) :
    (inner ℂ w z).im =
      ⟪horizImVec n z, horizReVec n w⟫_ℝ - ⟪horizReVec n z, horizImVec n w⟫_ℝ := by
  rw [HeisenbergHn.inner_im_eq_sum, PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply]; ring

/-- Phase factor $e^{i\lambda t} e^{i\lambda(x \cdot \xi + \frac{1}{2} x \cdot y)}$. -/
def schrodingerPhase (n : ℕ) (lam : ℝ) (g : HeisenbergHn n)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  Complex.exp (Complex.I * lam * (g.vert + ⟪horizReVec n g.horiz, ξ⟫_ℝ +
    (1 / 2 : ℝ) * ⟪horizReVec n g.horiz, horizImVec n g.horiz⟫_ℝ))

/-- Pointwise Schrödinger action on $\mathbb{R}^n \to \mathbb{C}$. -/
def schrodingerFun (n : ℕ) (lam : ℝ) (g : HeisenbergHn n)
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  schrodingerPhase n lam g ξ * φ (ξ + horizImVec n g.horiz)

theorem schrodingerPhase_def (n : ℕ) (lam : ℝ) (g : HeisenbergHn n)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    schrodingerPhase n lam g ξ =
      Complex.exp (Complex.I * lam * (g.vert + ⟪horizReVec n g.horiz, ξ⟫_ℝ +
        (1 / 2 : ℝ) * ⟪horizReVec n g.horiz, horizImVec n g.horiz⟫_ℝ)) := rfl

theorem schrodingerFun_def (n : ℕ) (lam : ℝ) (g : HeisenbergHn n)
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    schrodingerFun n lam g φ ξ =
      schrodingerPhase n lam g ξ * φ (ξ + horizImVec n g.horiz) := rfl

lemma norm_schrodingerPhase (lam : ℝ) (g : HeisenbergHn n)
    (ξ : EuclideanSpace ℝ (Fin n)) : ‖schrodingerPhase n lam g ξ‖ = 1 := by
  rw [schrodingerPhase, show Complex.I * (lam : ℂ) * ((g.vert : ℂ) +
      (⟪horizReVec n g.horiz, ξ⟫_ℝ : ℂ) + ((1 / 2 : ℝ) : ℂ) *
      (⟪horizReVec n g.horiz, horizImVec n g.horiz⟫_ℝ : ℂ)) =
      ((lam * (g.vert + ⟪horizReVec n g.horiz, ξ⟫_ℝ +
        (1 / 2 : ℝ) * ⟪horizReVec n g.horiz, horizImVec n g.horiz⟫_ℝ) : ℝ) : ℂ) *
        Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma continuous_schrodingerPhase (lam : ℝ) (g : HeisenbergHn n) :
    Continuous (schrodingerPhase n lam g) := by unfold schrodingerPhase; fun_prop

/-- $L^\infty(\mathbb{R}^n)$ symbol of `schrodingerPhase`. -/
def schrodingerSymbol (n : ℕ) (lam : ℝ) (g : HeisenbergHn n) :
    Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (memLp_top_of_bound (E := ℂ) (continuous_schrodingerPhase lam g).aestronglyMeasurable 1
    (.of_forall fun ξ ↦ (norm_schrodingerPhase lam g ξ).le)).toLp _

lemma coeFn_schrodingerSymbol (lam : ℝ) (g : HeisenbergHn n) :
    (⇑(schrodingerSymbol n lam g) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      schrodingerPhase n lam g := MemLp.coeFn_toLp _

/-- Schrödinger operator $\pi_\lambda(g)$ as a bounded linear operator on $L^2(\mathbb{R}^n)$. -/
def schrodingerRepOp (n : ℕ) (lam : ℝ) (g : HeisenbergHn n) : L2Rn n →L[ℂ] L2Rn n :=
  (MeasureTheory.Lp.multiplicationOperator (schrodingerSymbol n lam g)).comp
    (MeasureTheory.Lp.compMeasurePreservingₗᵢ ℂ (· + horizImVec n g.horiz)
      (measurePreserving_add_right volume (horizImVec n g.horiz))).toContinuousLinearMap

private lemma coeFn_schrodingerRepOp (lam : ℝ) (g : HeisenbergHn n) (φ : L2Rn n) :
    (⇑(schrodingerRepOp n lam g φ) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      schrodingerFun n lam g φ := by
  have htrans : (⇑(Lp.compMeasurePreservingₗᵢ ℂ (· + horizImVec n g.horiz)
      (measurePreserving_add_right volume (horizImVec n g.horiz)) φ) : _ → ℂ) =ᵐ[volume]
      fun ξ ↦ φ (ξ + horizImVec n g.horiz) := by
    rw [Lp.compMeasurePreservingₗᵢ_apply_coe]
    exact Lp.coeFn_compMeasurePreserving φ (measurePreserving_add_right volume _)
  filter_upwards [Lp.multiplicationOperator_ae (E := ℂ) (schrodingerSymbol n lam g)
      (Lp.compMeasurePreservingₗᵢ ℂ (· + horizImVec n g.horiz)
        (measurePreserving_add_right volume (horizImVec n g.horiz)) φ),
    coeFn_schrodingerSymbol lam g, htrans] with ξ hmul hsym htr
  change Lp.multiplicationOperator (schrodingerSymbol n lam g)
    (Lp.compMeasurePreservingₗᵢ ℂ (· + horizImVec n g.horiz)
      (measurePreserving_add_right volume (horizImVec n g.horiz)) φ) ξ = _
  rw [hmul, smul_eq_mul, hsym, htr]; rfl

lemma schrodingerPhase_mul (lam : ℝ) (g h : HeisenbergHn n)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    schrodingerPhase n lam (g * h) ξ =
      schrodingerPhase n lam g ξ * schrodingerPhase n lam h (ξ + horizImVec n g.horiz) := by
  simp only [schrodingerPhase, ← Complex.exp_add]; congr 1
  have him := inner_horizReVec_horizImVec_sub g.horiz h.horiz
  simp only [HeisenbergHn.mul_horiz, HeisenbergHn.mul_vert, map_add, inner_add_left,
    inner_add_right, real_inner_comm (horizImVec n g.horiz) (horizReVec n h.horiz), him]
  push_cast; ring

/-- The Schrödinger representation
$\pi_\lambda : \mathbb{H}^n \to \mathcal{U}(L^2(\mathbb{R}^n))$. -/
def schrodingerRep (n : ℕ) (lam : ℝ) : HeisenbergHn n →* (L2Rn n →L[ℂ] L2Rn n) where
  toFun := schrodingerRepOp n lam
  map_one' := by
    ext1 φ; apply Lp.ext; filter_upwards [coeFn_schrodingerRepOp lam 1 φ] with ξ hξ
    rw [hξ]; simp [schrodingerFun, schrodingerPhase]
  map_mul' g h := by
    ext1 φ; apply Lp.ext
    have hqmp := (measurePreserving_add_right volume (horizImVec n g.horiz)).quasiMeasurePreserving
    filter_upwards [coeFn_schrodingerRepOp lam (g * h) φ,
      coeFn_schrodingerRepOp lam g (schrodingerRepOp n lam h φ),
      hqmp.ae_eq_comp (coeFn_schrodingerRepOp lam h φ)] with ξ hgh hg hh
    simp only [mul_apply_eq_comp, Function.comp_apply, schrodingerFun] at hgh hg hh ⊢
    rw [hgh, hg, hh, HeisenbergHn.mul_horiz, map_add, ← add_assoc, schrodingerPhase_mul, mul_assoc]

theorem schrodingerRep_def (n : ℕ) (lam : ℝ) (g : HeisenbergHn n) :
    schrodingerRep n lam g = schrodingerRepOp n lam g := rfl
theorem coeFn_schrodingerRep (lam : ℝ) (g : HeisenbergHn n) (φ : L2Rn n) :
    (⇑(schrodingerRep n lam g φ) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      schrodingerFun n lam g φ := coeFn_schrodingerRepOp lam g φ

theorem coeFn_schrodingerRep_schwartzToL2 (lam : ℝ) (g : HeisenbergHn n) (φ : SchwartzRn n) :
    (⇑(schrodingerRep n lam g (schwartzToL2 n φ)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      schrodingerFun n lam g φ := by
  have hqmp := (measurePreserving_add_right volume (horizImVec n g.horiz)).quasiMeasurePreserving
  filter_upwards [coeFn_schrodingerRep lam g (schwartzToL2 n φ),
    hqmp.ae_eq_comp (coeFn_schwartzToL2 φ)] with ξ h1 h2
  rw [h1]; exact congrArg (schrodingerPhase n lam g ξ * ·) h2

theorem norm_schrodingerRep_apply (lam : ℝ) (g : HeisenbergHn n) (φ : L2Rn n) :
    ‖schrodingerRep n lam g φ‖ = ‖φ‖ := by
  rw [schrodingerRep_def, schrodingerRepOp, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap,
    Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one
      ((coeFn_schrodingerSymbol lam g).mono fun ξ hξ ↦ by rw [hξ, norm_schrodingerPhase]),
    LinearIsometry.norm_map]
theorem norm_schrodingerRep_le (lam : ℝ) (g : HeisenbergHn n) : ‖schrodingerRep n lam g‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ ↦ by
    rw [norm_schrodingerRep_apply, one_mul]

theorem l2Pairing_schrodingerRep (lam : ℝ) (g : HeisenbergHn n) (φ ψ : L2Rn n) :
    l2Pairing (schrodingerRep n lam g φ) ψ = l2Pairing φ (schrodingerRep n lam g⁻¹ ψ) := by
  rw [l2Pairing_eq_integral, l2Pairing_eq_integral]
  have h1 : ∫ ξ, (schrodingerRep n lam g φ : _ → ℂ) ξ * starRingEnd ℂ (ψ ξ) =
      ∫ ξ, schrodingerPhase n lam g ξ * φ (ξ + horizImVec n g.horiz) *
        starRingEnd ℂ (ψ ξ) := integral_congr_ae <| by
    filter_upwards [coeFn_schrodingerRep lam g φ] with ξ hξ; rw [hξ, schrodingerFun]
  have h2 : ∫ ξ, φ ξ * starRingEnd ℂ ((schrodingerRep n lam g⁻¹ ψ : _ → ℂ) ξ) =
      ∫ ξ, φ ξ * starRingEnd ℂ (schrodingerPhase n lam g⁻¹ ξ *
        ψ (ξ - horizImVec n g.horiz)) := integral_congr_ae <| by
    filter_upwards [coeFn_schrodingerRep lam g⁻¹ ψ] with ξ hξ
    rw [hξ, schrodingerFun, HeisenbergHn.inv_horiz, map_neg, sub_eq_add_neg]
  rw [h1, h2, ← integral_add_right_eq_self (μ := volume)
    (fun ξ ↦ φ ξ * starRingEnd ℂ (schrodingerPhase n lam g⁻¹ ξ * ψ (ξ - horizImVec n g.horiz)))
    (horizImVec n g.horiz)]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  have hphase : starRingEnd ℂ (schrodingerPhase n lam g⁻¹ (ξ + horizImVec n g.horiz)) =
      schrodingerPhase n lam g ξ := by
    rw [schrodingerPhase, schrodingerPhase, ← Complex.exp_conj]; congr 1
    simp only [HeisenbergHn.inv_vert, HeisenbergHn.inv_horiz, map_neg, inner_neg_left,
      inner_neg_right, neg_neg, inner_add_right, Complex.ofReal_neg, Complex.ofReal_add,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, map_mul, map_add, map_neg,
      map_div₀, map_one, map_ofNat, Complex.conj_I, Complex.conj_ofReal]; ring
  dsimp only; rw [map_mul, hphase, add_sub_cancel_right]; ring

@[simp] theorem adjoint_schrodingerRep (lam : ℝ) (g : HeisenbergHn n) :
    ContinuousLinearMap.adjoint (schrodingerRep n lam g) = schrodingerRep n lam g⁻¹ :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun ψ φ ↦
    (l2Pairing_schrodingerRep lam g φ ψ).symm).symm

lemma l2_norm_sq_eq_integral (u : L2Rn n) :
    ‖u‖ ^ 2 = ∫ ξ : EuclideanSpace ℝ (Fin n), ‖(u : _ → ℂ) ξ‖ ^ 2 := by
  have hint := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have h2 : eLpNorm (u : _ → ℂ) 2 volume = ENNReal.ofReal ‖u‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.memLp u).eLpNorm_lt_top.ne]
  have hpow : (eLpNorm (u : _ → ℂ) 2 volume) ^ (2 : ℝ) = ∫⁻ ξ, ‖(u : _ → ℂ) ξ‖ₑ ^ (2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Lp.aestronglyMeasurable u)]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
  have hofReal : ENNReal.ofReal (‖u‖ ^ 2) = ENNReal.ofReal (∫ ξ, ‖(u : _ → ℂ) ξ‖ ^ 2) :=
    calc ENNReal.ofReal (‖u‖ ^ 2)
        = (eLpNorm (u : _ → ℂ) 2 volume) ^ (2 : ℝ) := by
            rw [h2, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]
      _ = ∫⁻ ξ, ‖(u : _ → ℂ) ξ‖ₑ ^ (2 : ℝ) := hpow
      _ = ∫⁻ ξ, ENNReal.ofReal (‖(u : _ → ℂ) ξ‖ ^ 2) := lintegral_congr fun ξ ↦ by
            rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_natCast]; rfl
      _ = ENNReal.ofReal (∫ ξ, ‖(u : _ → ℂ) ξ‖ ^ 2) :=
            (ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)).symm
  exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)).mp hofReal

lemma l2_tendsto_zero_of_dominated (u : ℕ → L2Rn n) (g : ℕ → EuclideanSpace ℝ (Fin n) → ℂ)
    (B : EuclideanSpace ℝ (Fin n) → ℝ)
    (hae : ∀ k, (⇑(u k) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] g k)
    (hmeas : ∀ k, AEStronglyMeasurable (fun ξ ↦ ‖g k ξ‖ ^ 2) volume) (hB : Integrable B volume)
    (hbd : ∀ k, ∀ᵐ ξ ∂volume, ‖g k ξ‖ ^ 2 ≤ B ξ)
    (hpt : ∀ᵐ ξ ∂volume, Tendsto (fun k ↦ ‖g k ξ‖ ^ 2) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun k ↦ ‖u k - 0‖ ^ 2) atTop (𝓝 0) := by
    have heq : ∀ k, ‖u k - 0‖ ^ 2 = ∫ ξ, ‖g k ξ‖ ^ 2 := fun k ↦ by
      rw [sub_zero, l2_norm_sq_eq_integral (u k)]
      exact integral_congr_ae ((hae k).mono fun ξ hξ ↦ by dsimp only; rw [hξ])
    have ht := tendsto_integral_of_dominated_convergence B hmeas hB
      (fun k ↦ (hbd k).mono fun ξ h ↦ by simpa [Real.norm_of_nonneg (sq_nonneg _)] using h) hpt
    rw [integral_zero] at ht; exact ht.congr (fun k ↦ (heq k).symm)
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

/-- Strong continuity of $\pi_\lambda$. -/
theorem continuous_schrodingerRep (lam : ℝ) (φ : L2Rn n) :
    Continuous (fun g : HeisenbergHn n ↦ schrodingerRep n lam g φ) := by
  let F : HeisenbergHn n → C(EuclideanSpace ℝ (Fin n), EuclideanSpace ℝ (Fin n)) :=
    fun g ↦ ⟨(· + horizImVec n g.horiz), by fun_prop⟩
  let T : HeisenbergHn n → L2Rn n := fun g ↦ Lp.compMeasurePreserving
    (F g) (measurePreserving_add_right volume (horizImVec n g.horiz)) φ
  have hT_eq : ∀ g, Lp.compMeasurePreservingₗᵢ ℂ (· + horizImVec n g.horiz)
      (measurePreserving_add_right volume _) φ = T g := fun _ ↦ rfl
  have hT : Continuous T := (continuous_const (y := φ)).compMeasurePreservingLp
    (ContinuousMap.continuous_of_continuous_uncurry F <| continuous_snd.add
      ((horizImVec n).continuous.comp (HeisenbergHn.continuous_horiz.comp continuous_fst)))
    (fun g ↦ measurePreserving_add_right volume (horizImVec n g.horiz)) ENNReal.ofNat_ne_top
  have hM : ∀ ψ : L2Rn n, Continuous (fun g : HeisenbergHn n ↦
      Lp.multiplicationOperator (schrodingerSymbol n lam g) ψ) := fun ψ ↦
    SeqContinuous.continuous fun u g hu ↦ tendsto_sub_nhds_zero_iff.mp <|
      l2_tendsto_zero_of_dominated
        (fun k ↦ Lp.multiplicationOperator (schrodingerSymbol n lam (u k)) ψ -
          Lp.multiplicationOperator (schrodingerSymbol n lam g) ψ)
        (fun k ξ ↦ (schrodingerPhase n lam (u k) ξ - schrodingerPhase n lam g ξ) * ψ ξ)
        (fun ξ ↦ 4 * ‖(ψ : _ → ℂ) ξ‖ ^ 2)
        (fun k ↦ by
          filter_upwards [Lp.coeFn_sub
              (Lp.multiplicationOperator (schrodingerSymbol n lam (u k)) ψ)
              (Lp.multiplicationOperator (schrodingerSymbol n lam g) ψ),
            Lp.multiplicationOperator_ae (E := ℂ) (schrodingerSymbol n lam (u k)) ψ,
            Lp.multiplicationOperator_ae (E := ℂ) (schrodingerSymbol n lam g) ψ,
            coeFn_schrodingerSymbol lam (u k), coeFn_schrodingerSymbol lam g] with
            ξ hsub h1 h2 hs1 hs2
          simp only [Pi.sub_apply] at hsub
          rw [hsub, h1, h2, hs1, hs2, smul_eq_mul, smul_eq_mul, sub_mul])
        (fun k ↦ by
          simp_rw [norm_mul, mul_pow]
          exact (((continuous_schrodingerPhase lam (u k)).sub
            (continuous_schrodingerPhase lam g)).norm.pow 2).aestronglyMeasurable.mul
            ((Lp.aestronglyMeasurable ψ).norm.pow 2))
        (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ψ)).mp
          (Lp.memLp ψ)).const_mul 4)
        (fun k ↦ .of_forall fun ξ ↦ by
          have hbd : ‖schrodingerPhase n lam (u k) ξ - schrodingerPhase n lam g ξ‖ ≤ 2 :=
            (norm_sub_le _ _).trans (by rw [norm_schrodingerPhase, norm_schrodingerPhase]; norm_num)
          rw [norm_mul, mul_pow]
          have hsq : ‖schrodingerPhase n lam (u k) ξ - schrodingerPhase n lam g ξ‖ ^ 2 ≤ 4 := by
            calc _ ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbd 2
              _ = 4 := by norm_num
          exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _))
        (.of_forall fun ξ ↦ by
          have hcg : Continuous fun a : HeisenbergHn n ↦ schrodingerPhase n lam a ξ :=
            Complex.continuous_exp.comp (continuous_const.mul
              (((Complex.continuous_ofReal.comp HeisenbergHn.continuous_vert).add
                (Complex.continuous_ofReal.comp (((horizReVec n).continuous.comp
                  HeisenbergHn.continuous_horiz).inner continuous_const))).add
                (continuous_const.mul (Complex.continuous_ofReal.comp
                  (((horizReVec n).continuous.comp HeisenbergHn.continuous_horiz).inner
                    ((horizImVec n).continuous.comp HeisenbergHn.continuous_horiz))))))
          simp_rw [norm_mul, mul_pow]
          simpa using ((((hcg.tendsto g).comp hu).sub
            (tendsto_const_nhds (x := schrodingerPhase n lam g ξ))).norm.pow 2).mul_const
              (‖(ψ : _ → ℂ) ξ‖ ^ 2))
  refine SeqContinuous.continuous fun u g hu ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h1 := tendsto_iff_norm_sub_tendsto_zero.mp (hT.tendsto g |>.comp hu)
  have h2 := tendsto_iff_norm_sub_tendsto_zero.mp ((hM (T g)).tendsto g |>.comp hu)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using h1.add h2)
    (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  calc ‖schrodingerRep n lam (u k) φ - schrodingerRep n lam g φ‖
      ≤ ‖Lp.multiplicationOperator (schrodingerSymbol n lam (u k)) (T (u k)) -
            Lp.multiplicationOperator (schrodingerSymbol n lam (u k)) (T g)‖ +
          ‖Lp.multiplicationOperator (schrodingerSymbol n lam (u k)) (T g) -
            Lp.multiplicationOperator (schrodingerSymbol n lam g) (T g)‖ := by
        simp only [schrodingerRep_def, schrodingerRepOp, ContinuousLinearMap.comp_apply,
          LinearIsometry.coe_toContinuousLinearMap, hT_eq]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖T (u k) - T g‖ + _ := by
        rw [← map_sub, Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one
          ((coeFn_schrodingerSymbol lam (u k)).mono fun ξ hξ ↦ by rw [hξ, norm_schrodingerPhase])]

theorem schrodingerRep_vertCurve (lam r : ℝ) (φ : L2Rn n) :
    schrodingerRep n lam (HeisenbergHn.vertCurve r) φ = Complex.exp (Complex.I * lam * r) • φ := by
  apply Lp.ext
  filter_upwards [coeFn_schrodingerRep lam (HeisenbergHn.vertCurve r) φ,
    Lp.coeFn_smul (Complex.exp (Complex.I * lam * r)) φ] with ξ h1 h2
  rw [h1, h2, schrodingerFun, schrodingerPhase, Pi.smul_apply, smul_eq_mul]
  simp [HeisenbergHn.vertCurve]

theorem integrable_smul_schrodingerRep (lam : ℝ) (f : L1Hn n) (φ : L2Rn n) :
    Integrable (fun g : HeisenbergHn n ↦ (f : HeisenbergHn n → ℂ) g • schrodingerRep n lam g φ)
      (haarMeasure n) := by
  refine ((L1.integrable_coeFn f).norm.mul_const ‖φ‖).mono'
    ((Lp.aestronglyMeasurable f).smul (continuous_schrodingerRep lam φ).aestronglyMeasurable) ?_
  filter_upwards with g; rw [norm_smul, norm_schrodingerRep_apply]

/-- The group Fourier transform on $\mathbb{H}^n$:
$\pi_\lambda(f) = \int_{\mathbb{H}^n} f(z, t)\,\pi_\lambda(z, t)\,dz\,dt$. -/
def groupFourierTransformHn (n : ℕ) (lam : ℝ) (f : L1Hn n) : L2Rn n →L[ℂ] L2Rn n :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ g : HeisenbergHn n,
        (f : HeisenbergHn n → ℂ) g • schrodingerRep n lam g v ∂(haarMeasure n)
      map_add' := fun u v ↦ by
        simp only [map_add, smul_add]
        exact integral_add (integrable_smul_schrodingerRep lam f u)
          (integrable_smul_schrodingerRep lam f v)
      map_smul' := fun c v ↦ by
        simp only [RingHom.id_apply, map_smul, smul_comm _ c]; exact integral_smul c _ }
    ‖f‖
    fun v ↦ (norm_integral_le_integral_norm _).trans_eq <| by
      have hcongr : (fun g : HeisenbergHn n ↦
          ‖(f : HeisenbergHn n → ℂ) g • schrodingerRep n lam g v‖) =
          fun g ↦ ‖(f : HeisenbergHn n → ℂ) g‖ * ‖v‖ := funext fun g ↦ by
        rw [norm_smul, norm_schrodingerRep_apply]
      rw [hcongr, integral_mul_const, L1.norm_eq_integral_norm]

theorem groupFourierTransformHn_apply (lam : ℝ) (f : L1Hn n) (v : L2Rn n) :
    groupFourierTransformHn n lam f v =
      ∫ g : HeisenbergHn n, (f : HeisenbergHn n → ℂ) g • schrodingerRep n lam g v
        ∂(haarMeasure n) := rfl
theorem norm_groupFourierTransformHn_apply_le (lam : ℝ) (f : L1Hn n) (v : L2Rn n) :
    ‖groupFourierTransformHn n lam f v‖ ≤ ‖f‖ * ‖v‖ :=
  (ContinuousLinearMap.le_opNorm _ v).trans (mul_le_mul_of_nonneg_right
    (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _) (norm_nonneg v))
theorem norm_groupFourierTransformHn_le (lam : ℝ) (f : L1Hn n) :
    ‖groupFourierTransformHn n lam f‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
    (norm_groupFourierTransformHn_apply_le lam f)

theorem groupFourierTransformHn_add (lam : ℝ) (f₁ f₂ : L1Hn n) :
    groupFourierTransformHn n lam (f₁ + f₂) =
      groupFourierTransformHn n lam f₁ + groupFourierTransformHn n lam f₂ := by
  ext1 v; simp only [groupFourierTransformHn_apply, add_apply]
  have hae : (fun g ↦ ((f₁ + f₂ : L1Hn n) : HeisenbergHn n → ℂ) g •
      schrodingerRep n lam g v) =ᵐ[haarMeasure n]
      fun g ↦ (f₁ : HeisenbergHn n → ℂ) g • schrodingerRep n lam g v +
        (f₂ : HeisenbergHn n → ℂ) g • schrodingerRep n lam g v := by
    filter_upwards [Lp.coeFn_add f₁ f₂] with g hg; rw [hg, Pi.add_apply, add_smul]
  rw [integral_congr_ae hae]
  exact integral_add (integrable_smul_schrodingerRep lam f₁ v)
    (integrable_smul_schrodingerRep lam f₂ v)

theorem groupFourierTransformHn_smul (lam : ℝ) (c : ℂ) (f : L1Hn n) :
    groupFourierTransformHn n lam (c • f) = c • groupFourierTransformHn n lam f := by
  ext1 v; simp only [groupFourierTransformHn_apply, smul_apply]
  have hae : (fun g ↦ ((c • f : L1Hn n) : HeisenbergHn n → ℂ) g •
      schrodingerRep n lam g v) =ᵐ[haarMeasure n]
      fun g ↦ c • ((f : HeisenbergHn n → ℂ) g • schrodingerRep n lam g v) := by
    filter_upwards [Lp.coeFn_smul c f] with g hg; rw [hg, Pi.smul_apply, smul_eq_mul, smul_smul]
  rw [integral_congr_ae hae]; exact integral_smul c _

/-- Group Fourier transform as a continuous linear map
$L^1(\mathbb{H}^n) \to \mathcal{B}(L^2(\mathbb{R}^n))$. -/
def groupFourierTransformHnCLM (n : ℕ) (lam : ℝ) : L1Hn n →L[ℂ] (L2Rn n →L[ℂ] L2Rn n) :=
  LinearMap.mkContinuous
    { toFun := groupFourierTransformHn n lam
      map_add' := groupFourierTransformHn_add lam
      map_smul' := groupFourierTransformHn_smul lam }
    1 fun f ↦ by simpa using norm_groupFourierTransformHn_le lam f

theorem l2Pairing_groupFourierTransformHn (lam : ℝ) (f : L1Hn n) (φ ψ : L2Rn n) :
    l2Pairing (groupFourierTransformHn n lam f φ) ψ =
      ∫ g : HeisenbergHn n, (f : HeisenbergHn n → ℂ) g *
        l2Pairing (schrodingerRep n lam g φ) ψ ∂(haarMeasure n) := by
  rw [groupFourierTransformHn_apply, l2Pairing_def]; change (innerSL ℂ ψ) _ = _
  rw [← ContinuousLinearMap.integral_comp_comm _ (integrable_smul_schrodingerRep lam f φ)]
  exact integral_congr_ae (.of_forall fun g ↦ by simp [l2Pairing_def])

theorem groupFourierTransformHn_schwartzToL1 (lam : ℝ) (f : SchwartzHn n) (φ : L2Rn n) :
    groupFourierTransformHn n lam (schwartzToL1 n f) φ =
      ∫ zt : EuclideanSpace ℂ (Fin n) × ℝ,
        f zt • schrodingerRep n lam ((HeisenbergHn.toProd n).symm zt) φ := by
  rw [groupFourierTransformHn_apply, integral_congr_ae (by
    filter_upwards [coeFn_schwartzToL1 f] with g hg; rw [hg])]
  exact (measurePreserving_toProd n).integral_comp'
    (f := (HeisenbergHn.toProd n).toMeasurableEquiv)
    (fun zt ↦ f zt • schrodingerRep n lam ((HeisenbergHn.toProd n).symm zt) φ)

end Schrodinger

end Papers.arxiv_2610_40508
