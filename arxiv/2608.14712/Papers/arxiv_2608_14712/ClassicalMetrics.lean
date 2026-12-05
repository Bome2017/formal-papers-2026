module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marios Papamichalis, Regina Ruane, "Which
   Question Is Your Attention Metric Answering? Attention Rows as Compositional Data",
   arXiv:2608.14712 (v1), https://arxiv.org/abs/2608.14712. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import Papers.arxiv_2608_14712.SimplexCarriers

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Basic.Real.Basic

/-!
# Classical Attention Metrics and Information-Theoretic Bridges

Cosine similarity and dissimilarity, Euclidean distance, Shannon entropy, and Jensen–Shannon
divergence on `OpenSimplex D` and `ClosedSimplex D`, bridged to
`PaperLib.InformationTheory.Entropy.Shannon` and
`PaperLib.InformationTheory.KullbackLeibler.JointConvexity`.

## Main declarations

* `cosineSim`, `cosineDist`: Euclidean inner-product cosine similarity and dissimilarity $1 - c$.
* `euclidDist`: Euclidean $L^2$ norm distance on `EuclideanSpace ℝ (Fin D)`.
* `shannonEntropy`: Shannon entropy $H(p) = -\sum_i p_i \log p_i$ bridged to
  `InformationTheory.pmfShannonEntropyReal`.
* `jsDiv`: Jensen–Shannon divergence bridged to `InformationTheory.jensenShannonDiv`, with
  entropy-gap and open-simplex KL formulas.

## Source correspondence

Formalizes the classical baseline attention metrics and entropy identities of `sec:background`,
`sec:incoherence`, `app:incoherence`, and `app:consequences` in `arXiv:2608.14712v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_14712

open scoped InnerProductSpace NNReal

/-! ### Cosine similarity, cosine dissimilarity, and Euclidean distance -/

/-- Cosine similarity $c(x, y) = \langle x, y \rangle / (\|x\|_2 \|y\|_2)$. -/
noncomputable def cosineSim {D : ℕ} (x y : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖)

/-- Definition of `cosineSim`. -/
theorem cosineSim_def {D : ℕ} (x y : EuclideanSpace ℝ (Fin D)) :
    cosineSim x y = ⟪x, y⟫_ℝ / (‖x‖ * ‖y‖) := by
  rw [cosineSim]

/-- Cosine dissimilarity $d_{\cos}(x, y) = 1 - c(x, y)$. -/
noncomputable def cosineDist {D : ℕ} (x y : EuclideanSpace ℝ (Fin D)) : ℝ :=
  1 - cosineSim x y

/-- Definition of `cosineDist`. -/
theorem cosineDist_def {D : ℕ} (x y : EuclideanSpace ℝ (Fin D)) :
    cosineDist x y = 1 - cosineSim x y := by
  rw [cosineDist]

/-- Symmetry of `cosineSim`. -/
theorem cosineSim_symm {D : ℕ} (x y : EuclideanSpace ℝ (Fin D)) :
    cosineSim x y = cosineSim y x := by
  rw [cosineSim_def, cosineSim_def, real_inner_comm, mul_comm ‖x‖ ‖y‖]

/-- Symmetry of `cosineDist`. -/
theorem cosineDist_symm {D : ℕ} (x y : EuclideanSpace ℝ (Fin D)) :
    cosineDist x y = cosineDist y x := by
  rw [cosineDist_def, cosineDist_def, cosineSim_symm]

/-- Self cosine similarity is `1` for nonzero vectors. -/
@[simp]
theorem cosineSim_self {D : ℕ} {x : EuclideanSpace ℝ (Fin D)} (hx : x ≠ 0) :
    cosineSim x x = 1 := by
  rw [cosineSim_def, real_inner_self_eq_norm_sq, sq]
  exact div_self (mul_ne_zero (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hx))

/-- Self cosine dissimilarity is `0` for nonzero vectors. -/
@[simp]
theorem cosineDist_self {D : ℕ} {x : EuclideanSpace ℝ (Fin D)} (hx : x ≠ 0) :
    cosineDist x x = 0 := by
  rw [cosineDist_def, cosineSim_self hx, sub_self]

/-- Nonnegativity of cosine dissimilarity for nonzero vectors. -/
theorem cosineDist_nonneg {D : ℕ} {x y : EuclideanSpace ℝ (Fin D)} (hx : x ≠ 0) (hy : y ≠ 0) :
    0 ≤ cosineDist x y := by
  rw [cosineDist_def, cosineSim_def, sub_nonneg,
    div_le_one (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy))]
  exact real_inner_le_norm x y

/-- Zero cosine dissimilarity for closed simplex points holds iff they are equal. -/
theorem cosineDist_eq_zero_iff_closedSimplex {D : ℕ} (p q : ClosedSimplex D) :
    cosineDist p.1 q.1 = 0 ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; exact cosineDist_self q.val_ne_zero⟩
  have hden : 0 < ‖p.1‖ * ‖q.1‖ := mul_pos p.norm_pos q.norm_pos
  have hcs : ⟪p.1, q.1⟫_ℝ = ‖p.1‖ * ‖q.1‖ := by
    rw [cosineDist_def, sub_eq_zero, cosineSim_def, eq_comm, div_eq_one_iff_eq hden.ne'] at h
    exact h
  have hsmul : (‖q.1‖ / ‖p.1‖) • p.1 = q.1 :=
    (inner_eq_norm_mul_iff_div (𝕜 := ℝ) p.val_ne_zero).mp hcs
  have hsum : ‖q.1‖ / ‖p.1‖ = 1 := by
    have hsum_eq : ∑ i, ((‖q.1‖ / ‖p.1‖) • p.1) i = ∑ i, q.1 i := by rw [hsmul]
    simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, p.sum_eq_one, q.sum_eq_one,
      mul_one] at hsum_eq
    exact hsum_eq
  rw [hsum, one_smul] at hsmul
  exact Subtype.ext hsmul

/-- Continuity of cosine similarity at pairs of nonzero vectors. -/
theorem continuousAt_cosineSim {D : ℕ} {x y : EuclideanSpace ℝ (Fin D)} (hx : x ≠ 0) (hy : y ≠ 0) :
    ContinuousAt (fun z : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) ↦
      cosineSim z.1 z.2) (x, y) := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) ↦ cosineSim z.1 z.2) =
      fun z ↦ ⟪z.1, z.2⟫_ℝ / (‖z.1‖ * ‖z.2‖) := by
    ext z; exact cosineSim_def z.1 z.2
  rw [hfun]
  have hden : ‖x‖ * ‖y‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy)
  exact ContinuousAt.div continuous_inner.continuousAt
    (continuous_fst.norm.mul continuous_snd.norm).continuousAt hden

/-- Continuity of `cosineSim` on `(ClosedSimplex D) × (ClosedSimplex D)`. -/
@[fun_prop]
theorem continuous_cosineSim_closed {D : ℕ} :
    Continuous (fun pq : ClosedSimplex D × ClosedSimplex D ↦ cosineSim pq.1.1 pq.2.1) := by
  rw [continuous_iff_continuousAt]
  intro pq
  have hprod : Continuous (fun z : ClosedSimplex D × ClosedSimplex D ↦ (z.1.1, z.2.1)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  exact (continuousAt_cosineSim pq.1.val_ne_zero pq.2.val_ne_zero).comp_of_eq
    (hprod.continuousAt (x := pq)) rfl

/-- Euclidean distance $\|x - y\|_2$ on `EuclideanSpace ℝ (Fin D)`. -/
noncomputable def euclidDist {D : ℕ} (x y : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ‖x - y‖

/-- Definition of `euclidDist`. -/
theorem euclidDist_def {D : ℕ} (x y : EuclideanSpace ℝ (Fin D)) :
    euclidDist x y = ‖x - y‖ := by
  rw [euclidDist]

/-- Symmetry of `euclidDist`. -/
theorem euclidDist_symm {D : ℕ} (x y : EuclideanSpace ℝ (Fin D)) :
    euclidDist x y = euclidDist y x := by
  rw [euclidDist_def, euclidDist_def, norm_sub_rev]

/-- Squared Euclidean distance equals coordinatewise sum of squares. -/
theorem euclidDist_sq {D : ℕ} (x y : EuclideanSpace ℝ (Fin D)) :
    euclidDist x y ^ 2 = ∑ i : Fin D, (x i - y i) ^ 2 := by
  rw [euclidDist_def, EuclideanSpace.real_norm_sq_eq]
  simp only [PiLp.sub_apply]

/-- Continuity of `euclidDist`. -/
@[fun_prop]
theorem continuous_euclidDist {D : ℕ} :
    Continuous (fun xy : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) ↦
      euclidDist xy.1 xy.2) := by
  have hfun : (fun xy : EuclideanSpace ℝ (Fin D) × EuclideanSpace ℝ (Fin D) ↦
      euclidDist xy.1 xy.2) = fun xy ↦ ‖xy.1 - xy.2‖ := by
    ext xy; exact euclidDist_def xy.1 xy.2
  rw [hfun]
  exact (continuous_fst.sub continuous_snd).norm

/-! ### Shannon entropy and Jensen-Shannon divergence -/

/-- Shannon entropy $H(p) = -\sum_i p_i \log p_i$ (with $0 \log 0 = 0$) on `ClosedSimplex D`. -/
noncomputable def shannonEntropy {D : ℕ} (p : ClosedSimplex D) : ℝ :=
  ∑ i : Fin D, Real.negMulLog (p.1 i)

/-- Definition of `shannonEntropy`. -/
theorem shannonEntropy_def {D : ℕ} (p : ClosedSimplex D) :
    shannonEntropy p = ∑ i : Fin D, Real.negMulLog (p.1 i) := by
  rw [shannonEntropy]

/-- Bridge to `PaperLib.InformationTheory.Entropy.Shannon.pmfShannonEntropyReal`. -/
theorem shannonEntropy_eq_pmfShannonEntropyReal {D : ℕ} (p : ClosedSimplex D) :
    shannonEntropy p = InformationTheory.pmfShannonEntropyReal p.toPMF := by
  rw [shannonEntropy_def, InformationTheory.pmfShannonEntropyReal_def]
  simp [ClosedSimplex.toReal_toPMF_apply]

/-- Nonnegativity of `shannonEntropy`. -/
theorem shannonEntropy_nonneg {D : ℕ} (p : ClosedSimplex D) : 0 ≤ shannonEntropy p := by
  rw [shannonEntropy_eq_pmfShannonEntropyReal]
  exact InformationTheory.pmfShannonEntropyReal_nonneg p.toPMF

/-- Continuity of `shannonEntropy` on `ClosedSimplex D`. -/
@[fun_prop]
theorem continuous_shannonEntropy {D : ℕ} : Continuous (shannonEntropy (D := D)) := by
  have hfun : shannonEntropy (D := D) = fun p ↦ ∑ i : Fin D, Real.negMulLog (p.1 i) := by
    ext p; exact shannonEntropy_def p
  rw [hfun]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  exact Real.continuous_negMulLog.comp
    ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val)

/-- `ClosedSimplex.toPMF` commutes with taking the equal-weight mixture. -/
theorem ClosedSimplex.toPMF_midpoint {D : ℕ} (p q : ClosedSimplex D) :
    (ClosedSimplex.midpoint p q).toPMF =
      p.toPMF.mix (show (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 by ext; norm_num) q.toPMF := by
  ext i
  have hmix : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by ext; norm_num
  rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (ClosedSimplex.midpoint p q).toPMF i),
    ← ENNReal.ofReal_toReal (PMF.apply_ne_top (p.toPMF.mix hmix q.toPMF) i)]
  congr 1
  rw [ClosedSimplex.toReal_toPMF_apply, ClosedSimplex.midpoint_apply, PMF.mix_apply,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ i))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (PMF.apply_ne_top _ i)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ClosedSimplex.toReal_toPMF_apply, ClosedSimplex.toReal_toPMF_apply]
  simp only [NNReal.coe_inv, NNReal.coe_ofNat]
  ring

/-- Jensen–Shannon divergence (natural log) on `ClosedSimplex D`, defined directly via
`InformationTheory.jensenShannonDiv`. -/
noncomputable def jsDiv {D : ℕ} (p q : ClosedSimplex D) : ℝ :=
  (InformationTheory.jensenShannonDiv p.toPMF.toMeasure q.toPMF.toMeasure).toReal

/-- Unfolding of `jsDiv` in terms of `InformationTheory.jensenShannonDiv`. -/
theorem jsDiv_def {D : ℕ} (p q : ClosedSimplex D) :
    jsDiv p q =
      (InformationTheory.jensenShannonDiv p.toPMF.toMeasure q.toPMF.toMeasure).toReal := by
  rw [jsDiv]

/-- Exact entropy-gap formula for `jsDiv`: $\mathrm{JS}(p,q) = H((p+q)/2) - \frac{1}{2}H(p) -
\frac{1}{2}H(q)$. -/
theorem jsDiv_eq_entropy {D : ℕ} (p q : ClosedSimplex D) :
    jsDiv p q =
      shannonEntropy (ClosedSimplex.midpoint p q) -
        ((2⁻¹ : ℝ) * shannonEntropy p + (2⁻¹ : ℝ) * shannonEntropy q) := by
  rw [jsDiv_def, shannonEntropy_eq_pmfShannonEntropyReal, shannonEntropy_eq_pmfShannonEntropyReal,
    shannonEntropy_eq_pmfShannonEntropyReal, ClosedSimplex.toPMF_midpoint]
  exact (InformationTheory.pmfShannonEntropyReal_midpoint_sub_eq_jensenShannonDiv
    p.toPMF q.toPMF).symm

/-- Nonnegativity of `jsDiv`. -/
theorem jsDiv_nonneg {D : ℕ} (p q : ClosedSimplex D) : 0 ≤ jsDiv p q := by
  rw [jsDiv_def]
  exact ENNReal.toReal_nonneg

/-- Symmetry of `jsDiv`. -/
theorem jsDiv_comm {D : ℕ} (p q : ClosedSimplex D) : jsDiv p q = jsDiv q p := by
  rw [jsDiv_def, jsDiv_def, InformationTheory.jensenShannonDiv_comm]

/-- Self Jensen-Shannon divergence is `0`. -/
@[simp]
theorem jsDiv_self {D : ℕ} (p : ClosedSimplex D) : jsDiv p p = 0 := by
  rw [jsDiv_eq_entropy]
  have hp : ClosedSimplex.midpoint p p = p := by
    ext i
    rw [ClosedSimplex.midpoint_apply]
    ring
  rw [hp]
  ring

/-- `jsDiv p q = 0 ↔ p = q` on `ClosedSimplex D`. -/
@[simp]
theorem jsDiv_eq_zero_iff {D : ℕ} (p q : ClosedSimplex D) : jsDiv p q = 0 ↔ p = q := by
  have hne : InformationTheory.jensenShannonDiv p.toPMF.toMeasure q.toPMF.toMeasure ≠ ⊤ :=
    InformationTheory.jensenShannonDiv_ne_top
  rw [jsDiv_def, ENNReal.toReal_eq_zero_iff, or_iff_left hne,
    InformationTheory.jensenShannonDiv_eq_zero_iff]
  constructor
  · intro h
    exact ClosedSimplex.toPMF_injective (PMF.toMeasure_injective h)
  · intro h; rw [h]

/-- Continuity of `jsDiv` on `ClosedSimplex D × ClosedSimplex D`. -/
@[fun_prop]
theorem continuous_jsDiv {D : ℕ} :
    Continuous (fun pq : ClosedSimplex D × ClosedSimplex D ↦ jsDiv pq.1 pq.2) := by
  have hfun : (fun pq : ClosedSimplex D × ClosedSimplex D ↦ jsDiv pq.1 pq.2) =
      fun pq : ClosedSimplex D × ClosedSimplex D ↦
        shannonEntropy (ClosedSimplex.midpoint pq.1 pq.2) -
          ((2⁻¹ : ℝ) * shannonEntropy pq.1 + (2⁻¹ : ℝ) * shannonEntropy pq.2) := by
    ext ⟨p, q⟩; exact jsDiv_eq_entropy p q
  rw [hfun]
  have hmid : Continuous (fun pq : ClosedSimplex D × ClosedSimplex D ↦
      ClosedSimplex.midpoint pq.1 pq.2) := by
    rw [continuous_induced_rng]
    change Continuous (fun pq : ClosedSimplex D × ClosedSimplex D ↦
      (ClosedSimplex.midpoint pq.1 pq.2).1)
    have hmid_val : (fun pq : ClosedSimplex D × ClosedSimplex D ↦
        (ClosedSimplex.midpoint pq.1 pq.2).1) =
        fun pq : ClosedSimplex D × ClosedSimplex D ↦ (2⁻¹ : ℝ) • (pq.1.1 + pq.2.1) := by
      ext pq i
      rw [ClosedSimplex.midpoint_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      ring
    rw [hmid_val]
    have h1 : Continuous (fun pq : ClosedSimplex D × ClosedSimplex D ↦ pq.1.1) :=
      continuous_subtype_val.comp continuous_fst
    have h2 : Continuous (fun pq : ClosedSimplex D × ClosedSimplex D ↦ pq.2.1) :=
      continuous_subtype_val.comp continuous_snd
    exact (h1.add h2).const_smul (2⁻¹ : ℝ)
  exact (continuous_shannonEntropy.comp hmid).sub
    ((continuous_const.mul (continuous_shannonEntropy.comp continuous_fst)).add
      (continuous_const.mul (continuous_shannonEntropy.comp continuous_snd)))

/-- Closed-form KL sum formula for `jsDiv` on `OpenSimplex D`. -/
theorem jsDiv_eq_half_sum_kl_open {D : ℕ} (p q : OpenSimplex D) :
    jsDiv p.toClosedSimplex q.toClosedSimplex =
      (2⁻¹ : ℝ) * ∑ i : Fin D,
        (p.1 i * Real.log (2 * p.1 i / (p.1 i + q.1 i)) +
          q.1 i * Real.log (2 * q.1 i / (p.1 i + q.1 i))) := by
  rw [jsDiv_eq_entropy, shannonEntropy_def, shannonEntropy_def, shannonEntropy_def]
  simp only [OpenSimplex.coe_toClosedSimplex, ClosedSimplex.midpoint_apply, Real.negMulLog]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hp : 0 < p.1 i := p.pos i
  have hq : 0 < q.1 i := q.pos i
  have hpq : 0 < p.1 i + q.1 i := add_pos hp hq
  have hp2 : 0 < 2 * p.1 i := by linarith
  have hq2 : 0 < 2 * q.1 i := by linarith
  rw [Real.log_div hpq.ne' two_ne_zero, Real.log_div hp2.ne' hpq.ne',
    Real.log_div hq2.ne' hpq.ne', Real.log_mul two_ne_zero hp.ne',
    Real.log_mul two_ne_zero hq.ne']
  ring

end Papers.arxiv_2608_14712

end
