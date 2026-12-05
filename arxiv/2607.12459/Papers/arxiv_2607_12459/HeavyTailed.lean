module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Luca Avena, Diego Garlaschelli, Rajat Subhra Hazra, Frank den Hollander, "Renormalisation of
   Inhomogeneous Random Graphs", arXiv:2607.12459 (v1, 2026-07-14),
   https://arxiv.org/abs/2607.12459. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Probability.Distributions.Pareto
public import Papers.arxiv_2607_12459.HeavyTailedBounds

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Heavy-Tailed Scaling Theorem (`thm2`) and Approximation Lemmas (`lem:approx1`, `lem:approx2`)

Formalizes Theorem `thm2` (Section 1.4 L414–430) and Lemmas `lem:approx1` (Section 3.4 L1039–1053)
and `lem:approx2` (Section 3.4 L1324–1339) of `arXiv:2607.12459v1` (`RIHRG-final-14072026.tex`)
under standard Lean axioms, with `HasPolyLowerTail μ κ` (`κ > 0`) and `thm2_pareto_witness`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2607_12459
open TauCeti.Probability (uniformMeasure)

/-! ### Coupled graph laws, deterministic bounds, measurability, and reductions -/

/-- Connection probabilities of the `ℓ`-times renormalised diluted graph `G^{(ℓ)}[X(u)]`. -/
abbrev coupledRenormProb (m L ℓ : ℕ) (hℓ : ℓ ≤ L) (hm : 2 ≤ m) (μ : Measure ℝ) (γ : ℝ)
    (gNeq : ℝ → ℝ → ℝ) (hsym : ∀ x y, gNeq x y = gNeq y x) (gEq : ℝ → ℝ) (u : ℕ → ℝ) :
    Sym2 (Fin (m ^ (L - ℓ))) → unitInterval :=
  renormConnProb (blockAgg m L ℓ hℓ hm) (fun x y ↦ ((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / γ)) * gNeq x y)
    (fun x y ↦ by simp only [hsym x y]) (fun x ↦ ((m ^ ℓ : ℕ) : ℝ) ^ (-(1 / γ)) * gEq x)
    (fun i : Fin (m ^ L) ↦ coupledMicroWeights μ u i.val)

/-- Connection probabilities of the block-power invariant graph `Ĝ^{(ℓ)}[X̂(u)]`. -/
abbrev coupledBlockProb (m L ℓ : ℕ) (μ : Measure ℝ) (β γ B C : ℝ) (u : ℕ → ℝ) :
    Sym2 (Fin (m ^ (L - ℓ))) → unitInterval :=
  connProbOfIntensity (invEdgeIntensity B) (invEdgeIntensity_symm B) (invLoopIntensity C)
    (fun I : Fin (m ^ (L - ℓ)) ↦ coupledBlockWeight μ β γ m ℓ u I.val)

/-- Connection probabilities of the stable-law attractor graph `G_{ℓ,γ,δ,η}[Y(u)]`. -/
abbrev coupledStableProb (m L ℓ : ℕ) (μ : Measure ℝ) (A β γ δ η : ℝ) (u : ℕ → ℝ) :
    Sym2 (Fin (m ^ (L - ℓ))) → unitInterval :=
  connProbOfIntensity (invEdgeIntensity δ) (invEdgeIntensity_symm δ) (invLoopIntensity η)
    (fun I : Fin (m ^ (L - ℓ)) ↦ coupledStableWeight μ A β γ m ℓ u I.val)

section CouplingHelpers

private lemma sym2_out_ne {V : Type*} {e : Sym2 V} (he : ¬ e.IsDiag) : e.out.1 ≠ e.out.2 :=
  fun h ↦ he (by rw [← Sym2.mk_fst_out_snd_out e, h]; exact Sym2.diag_isDiag _)

private lemma quantile_nonneg_of_Iio_zero_all {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν0 : ν (Set.Iio 0) = 0) (t : ℝ) : 0 ≤ ν.quantile t := by
  rcases le_or_gt t 0 with ht0 | ht0; · rw [Measure.quantile_of_nonpos _ ht0]
  rcases lt_trichotomy t 1 with ht1 | rfl | ht1
  · exact ordConnected_Ici.quantile_mem (by rw [ae_iff]; simpa [Set.Iio] using hν0) ht0 ht1
  · rw [Measure.quantile_def]; exact Real.sInf_nonneg fun x hx ↦ not_lt.mp fun hlt ↦ by
      linarith [cdf_eq_real ν x ▸ hx.out, measureReal_mono_null (μ := ν)
        (Set.Iic_subset_Iio.mpr hlt) (by simp [Measure.real, hν0])]
  · rw [Measure.quantile_of_one_lt _ ht1]

private lemma std_quantile_nonneg {A γ : ℝ} (hA : 0 < A) (hγ0 : 0 < γ) (hγ1 : γ < 1) (v : ℝ) :
    0 ≤ (scaledPosStableMeasure A γ).quantile v :=
  let _ := isProbabilityMeasure_scaledPosStableMeasure (A := A) hγ0 hγ1
  quantile_nonneg_of_Iio_zero_all (scaledPosStableMeasure_Iio_zero hA hγ0 hγ1) v

private lemma coupledMicroWeights_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ0 : μ (Set.Iio 0) = 0) (u : ℕ → ℝ) (i : ℕ) : 0 ≤ coupledMicroWeights μ u i :=
  coupledMicroWeights_apply μ u i ▸ quantile_nonneg_of_Iio_zero_all hμ0 (u i)

private lemma stable_params {α β A B : ℝ} (hA : 0 < A) (hα : 0 < α) (hαβ : α < β) (hB : 0 < B) :
    let γ := α / β; let δ := B * (A * Real.Gamma (1 - γ)) ^ (2 / γ)
    0 < β ∧ 0 < γ ∧ γ < 1 ∧ 0 < δ ∧ δ = B * stableAttractorScale A γ ^ 2 := by
  have hβ := hα.trans hαβ; have hγ1 := (div_lt_one hβ).mpr hαβ
  have hG : 0 < Real.Gamma (1 - α / β) := Real.Gamma_pos_of_pos (by linarith)
  refine ⟨hβ, div_pos hα hβ, hγ1, mul_pos hB (Real.rpow_pos_of_pos (mul_pos hA hG) _),
    congrArg (B * ·) (by rw [stableAttractorScale_def, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (mul_pos hA hG).le]; congr 1; push_cast; ring)⟩

private lemma tendsto_rpow_neg_pow {m : ℕ} (hm : 2 ≤ m) {p : ℝ} (hp : p < 0) :
    Tendsto (fun ℓ : ℕ ↦ ((m ^ ℓ : ℕ) : ℝ) ^ p) atTop (𝓝 0) :=
  ((tendsto_rpow_neg_atTop (neg_pos.mpr hp)).comp (tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun ℓ ↦ Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hm ℓ))
      tendsto_id))).congr fun _ ↦ by simp [neg_neg]

private lemma abs_renormEdge_sub_le (m L ℓ : ℕ) (hℓ : ℓ ≤ L) (hm : 2 ≤ m) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ0 : μ (Set.Iio 0) = 0) {β γ B KNeq : ℝ} {gNeq : ℝ → ℝ → ℝ}
    (h_edge : ∀ x y, 0 ≤ x → 0 ≤ y → |gNeq x y - B * (x * y) ^ β| ≤ KNeq) (u : ℕ → ℝ)
    (I J : Fin (m ^ (L - ℓ))) : |renormEdgeIntensity (blockAgg m L ℓ hℓ hm) (fun x y ↦
      ((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / γ)) * gNeq x y) (fun i : Fin (m ^ L) ↦
      coupledMicroWeights μ u i.val) I J - B * coupledBlockWeight μ β γ m ℓ u I.val *
      coupledBlockWeight μ β γ m ℓ u J.val| ≤ KNeq * ((m ^ ℓ : ℕ) : ℝ) ^ (2 * (1 - 1 / γ)) := by
  let s : ℝ := ((m ^ ℓ : ℕ) : ℝ); have hs : 0 < s := Nat.cast_pos.mpr (pow_pos (by omega) ℓ)
  have hnn : ∀ i : Fin (m ^ L), 0 ≤ coupledMicroWeights μ u i.val :=
    fun i ↦ coupledMicroWeights_nonneg hμ0 u i.val
  have hBX : B * coupledBlockWeight μ β γ m ℓ u I.val * coupledBlockWeight μ β γ m ℓ u J.val =
      s ^ (-(2 / γ)) * ∑ i with blockAgg m L ℓ hℓ hm i = I, ∑ j with blockAgg m L ℓ hℓ hm j = J,
        B * (coupledMicroWeights μ u i.val * coupledMicroWeights μ u j.val) ^ β := by
    rw [← coupledBlockWeight_eq_rescaled_blockWeightSum m L ℓ hℓ hm μ β γ u I,
      ← coupledBlockWeight_eq_rescaled_blockWeightSum m L ℓ hℓ hm μ β γ u J, blockWeightSum_def,
      blockWeightSum_def, show ∀ r a b : ℝ, B * (r * a) * (r * b) = r * r * (B * (a * b)) from
      fun _ _ _ ↦ by ring, ← Real.rpow_add hs, show -(1 / γ) + -(1 / γ) = -(2 / γ) by ring,
      Finset.sum_mul, Finset.mul_sum]; exact congrArg (_ * ·) (Finset.sum_congr rfl fun i _ ↦ by
      simp_rw [Finset.mul_sum, Real.mul_rpow (hnn i) (hnn _)])
  rw [renormEdgeIntensity_def]; simp_rw [← Finset.mul_sum]; rw [hBX, ← mul_sub, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hs.le _)]; simp_rw [← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ h_edge _ _
      (hnn i) (hnn j)))) (Real.rpow_nonneg hs.le _)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul, card_blockAgg_fiber,
    card_blockAgg_fiber, show s ^ (-(2 / γ)) * (s * (s * KNeq)) = KNeq * (s ^ (-(2 / γ)) *
    s ^ (2 : ℝ)) by rw [Real.rpow_two, sq]; ring, ← Real.rpow_add hs]; congr 2; ring

private lemma abs_renormLoop_sub_le (m L ℓ : ℕ) (hℓ : ℓ ≤ L) (hm : 2 ≤ m) {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ0 : μ (Set.Iio 0) = 0) {β γ C KEq : ℝ} {gEq : ℝ → ℝ}
    (h_loop : ∀ x, 0 ≤ x → |gEq x - C * x ^ β| ≤ KEq) (u : ℕ → ℝ) (I : Fin (m ^ (L - ℓ))) :
    |renormLoopIntensity (blockAgg m L ℓ hℓ hm) (fun x ↦ ((m ^ ℓ : ℕ) : ℝ) ^ (-(1 / γ)) * gEq x)
      (fun i : Fin (m ^ L) ↦ coupledMicroWeights μ u i.val) I - C * coupledBlockWeight μ β γ m ℓ u
      I.val| ≤ KEq * ((m ^ ℓ : ℕ) : ℝ) ^ (1 - 1 / γ) := by
  let s : ℝ := ((m ^ ℓ : ℕ) : ℝ); have hs : 0 < s := Nat.cast_pos.mpr (pow_pos (by omega) ℓ)
  rw [← coupledBlockWeight_eq_rescaled_blockWeightSum m L ℓ hℓ hm μ β γ u I, blockWeightSum_def,
    renormLoopIntensity_def, mul_left_comm, Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hs.le _), ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
    fun i _ ↦ h_loop _ (coupledMicroWeights_nonneg hμ0 u i.val)))
    (Real.rpow_nonneg hs.le _)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, card_blockAgg_fiber, show s ^ (-(1 / γ)) * (s * KEq) =
    KEq * (s ^ (-(1 / γ)) * s ^ (1 : ℝ)) by rw [Real.rpow_one]; ring, ← Real.rpow_add hs]
  congr 2; ring

private def renormIntensity {V W : Type*} [Fintype V] [DecidableEq W] (π : V → W)
    (gNeq : ℝ → ℝ → ℝ) (hsym : ∀ a b, gNeq a b = gNeq b a) (gEq : ℝ → ℝ) (x : V → ℝ) :
    Sym2 W → ℝ :=
  Sym2.lift ⟨fun I J ↦ if I = J then (renormEdgeIntensity π gNeq x I I +
    renormLoopIntensity π gEq x I) / 2 else renormEdgeIntensity π gNeq x I J, fun I J ↦ by
      by_cases hIJ : I = J; · subst hIJ; simp
      simp only [hIJ, ↓reduceIte, show J ≠ I from fun h ↦ hIJ h.symm, renormEdgeIntensity_def]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        hsym _ _⟩

private lemma renormIntensity_mk_ne {V W : Type*} [Fintype V] [DecidableEq W] (π : V → W)
    (gNeq : ℝ → ℝ → ℝ) (hsym : ∀ a b, gNeq a b = gNeq b a) (gEq : ℝ → ℝ) (x : V → ℝ) {I J : W}
    (hIJ : I ≠ J) : renormIntensity π gNeq hsym gEq x s(I, J) =
      renormEdgeIntensity π gNeq x I J := ite_eq_right_iff.mpr fun h ↦ absurd h hIJ

private lemma renormIntensity_diag {V W : Type*} [Fintype V] [DecidableEq W] (π : V → W)
    (gNeq : ℝ → ℝ → ℝ) (hsym : ∀ a b, gNeq a b = gNeq b a) (gEq : ℝ → ℝ) (x : V → ℝ) (I : W) :
    renormIntensity π gNeq hsym gEq x s(I, I) =
      (renormEdgeIntensity π gNeq x I I + renormLoopIntensity π gEq x I) / 2 := by
  simp only [renormIntensity, Sym2.lift_mk, ↓reduceIte]

private lemma renormConnProb_eq_expConnProb {V W : Type*} [Fintype V] [DecidableEq W] (π : V → W)
    (gNeq : ℝ → ℝ → ℝ) (hsym : ∀ a b, gNeq a b = gNeq b a) (gEq : ℝ → ℝ) (x : V → ℝ)
    (e' : Sym2 W) : renormConnProb π gNeq hsym gEq x e' =
      expConnProb (renormIntensity π gNeq hsym gEq x e') := e'.ind fun I J ↦ by
  by_cases hIJ : I = J
  · subst hIJ; rw [renormConnProb_diag, renormIntensity_diag]
  · rw [renormConnProb_mk_of_ne _ _ _ _ _ hIJ, renormIntensity_mk_ne _ _ _ _ _ hIJ]

private lemma invPair_nonneg_of_ne {N : ℕ} {a c : ℝ} (ha : 0 ≤ a) {w : Fin N → ℝ}
    (hw : ∀ I, 0 ≤ w I) {e : Sym2 (Fin N)} (he : ¬ e.IsDiag) : 0 ≤ pairIntensity
    (invEdgeIntensity a) (invEdgeIntensity_symm a) (invLoopIntensity c) w e :=
  e.ind (fun _ _ h ↦ (pairIntensity_mk_of_ne _ _ _ _ (Sym2.mk_isDiag_iff.not.mp h)).symm ▸
    invEdgeIntensity_def a _ _ ▸ mul_nonneg (mul_nonneg ha (hw _)) (hw _)) he

private lemma invPair_pos_of_ne {N : ℕ} {b c : ℝ} (hb : 0 < b) {w : Fin N → ℝ} (hw : ∀ I, 0 < w I)
    {e : Sym2 (Fin N)} (he : ¬ e.IsDiag) : 0 < pairIntensity (invEdgeIntensity b)
    (invEdgeIntensity_symm b) (invLoopIntensity c) w e :=
  e.ind (fun _ _ h ↦ (pairIntensity_mk_of_ne _ _ _ _ (Sym2.mk_isDiag_iff.not.mp h)).symm ▸
    invEdgeIntensity_def b _ _ ▸ mul_pos (mul_pos hb (hw _)) (hw _)) he

private lemma invPair_diag_pos {N : ℕ} {b c : ℝ} (hb : 0 < b) (hc : 0 ≤ c) {w : Fin N → ℝ}
    (hw : ∀ I, 0 < w I) (I : Fin N) : 0 < pairIntensity (invEdgeIntensity b)
    (invEdgeIntensity_symm b) (invLoopIntensity c) w s(I, I) := by
  rw [pairIntensity_diag, invEdgeIntensity_def, invLoopIntensity_def]; have := hw I; positivity

private lemma measurable_invPair {N : ℕ} {a c : ℝ} {w : (ℕ → ℝ) → Fin N → ℝ}
    (hw_m : ∀ I, Measurable (fun u ↦ w u I)) (e : Sym2 (Fin N)) : Measurable (fun u ↦
      pairIntensity (invEdgeIntensity a) (invEdgeIntensity_symm a) (invLoopIntensity c)
        (w u) e) := e.ind fun I J ↦ by
  by_cases hIJ : I = J
  · subst hIJ; simp only [pairIntensity_diag, invEdgeIntensity_def, invLoopIntensity_def]; fun_prop
  · simp only [pairIntensity_mk_of_ne _ _ _ _ hIJ, invEdgeIntensity_def]; fun_prop

private lemma renormIntensity_nonneg_of_ne {V W : Type*} [Fintype V] [DecidableEq W] {π : V → W}
    {gNeq : ℝ → ℝ → ℝ} {hsym : ∀ a b, gNeq a b = gNeq b a} {gEq : ℝ → ℝ} {x : V → ℝ}
    (hgNeq : ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ gNeq x y) (hx : ∀ i, 0 ≤ x i) {e : Sym2 W}
    (he : ¬ e.IsDiag) : 0 ≤ renormIntensity π gNeq hsym gEq x e := by
  induction e using Sym2.ind with | _ I J =>
  rw [renormIntensity_mk_ne _ _ _ _ _ (Sym2.mk_isDiag_iff.not.mp he)]
  exact renormEdgeIntensity_nonneg π hgNeq hx I J

private lemma renormIntensity_diag_nonneg {V W : Type*} [Fintype V] [DecidableEq W] {π : V → W}
    {gNeq : ℝ → ℝ → ℝ} {hsym : ∀ a b, gNeq a b = gNeq b a} {gEq : ℝ → ℝ} {x : V → ℝ}
    (hgNeq : ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ gNeq x y) (hgEq : ∀ x, 0 ≤ x → 0 ≤ gEq x)
    (hx : ∀ i, 0 ≤ x i) (I : W) : 0 ≤ renormIntensity π gNeq hsym gEq x s(I, I) :=
  renormIntensity_diag π gNeq hsym gEq x I ▸ div_nonneg (add_nonneg
    (renormEdgeIntensity_nonneg π hgNeq hx I I) (renormLoopIntensity_nonneg π hgEq hx I))
    zero_le_two

private lemma ae_all_quantile_and_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] (hac : μ ≪ volume)
    (hμ0 : μ (Set.Iio 0) = 0) {A β γ : ℝ} (hA : 0 < A) (hβ : 0 < β) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {m : ℕ} (hm : 0 < m) (ℓ N : ℕ) : ∀ᵐ u ∂unifSeqMeasure, (∀ I : Fin N, coupledBlockWeight μ β γ
    m ℓ u I.val = (rescaledBlockPowerLaw μ β γ m ℓ).quantile (coupledBlockUnif μ β γ m ℓ u I.val))
    ∧ (∀ I : Fin N, 0 < coupledStableWeight μ A β γ m ℓ u I.val) :=
  (ae_all_iff.mpr fun I : Fin N ↦ ae_coupledBlockWeight_eq_quantile β γ m ℓ I.val).and
    (ae_all_iff.mpr fun I : Fin N ↦ ae_pos_coupledStableWeight hac hμ0 hA hβ hγ0 hγ1 hm ℓ I.val)

private lemma pairIntensity_edge_eq {N : ℕ} {A β γ B δ η : ℝ} (hA : 0 < A) (hγ1 : γ < 1)
    (hδ : δ = B * stableAttractorScale A γ ^ 2) (μ : Measure ℝ) (m ℓ : ℕ) (u : ℕ → ℝ)
    {I J : Fin N} (hIJ : I ≠ J) : pairIntensity (invEdgeIntensity δ) (invEdgeIntensity_symm δ)
      (invLoopIntensity η) (fun K ↦ coupledStableWeight μ A β γ m ℓ u K.val) s(I, J) = B *
      (scaledPosStableMeasure A γ).quantile (coupledBlockUnif μ β γ m ℓ u I.val) *
      (scaledPosStableMeasure A γ).quantile (coupledBlockUnif μ β γ m ℓ u J.val) := by
  rw [pairIntensity_mk_of_ne _ _ _ _ hIJ, invEdgeIntensity_def, hδ, coupledStableWeight_apply,
    coupledStableWeight_apply, show ∀ s a b : ℝ, B * s ^ 2 * (s⁻¹ * a) * (s⁻¹ * b) =
      s * s⁻¹ * (s * s⁻¹) * (B * a * b) from fun _ _ _ ↦ by ring,
    mul_inv_cancel₀ (stableAttractorScale_pos hA hγ1).ne', one_mul, one_mul]

private lemma pairIntensity_diag_eq {N : ℕ} {A β γ B C δ η : ℝ} (hA : 0 < A) (hγ1 : γ < 1)
    (hδ : δ = B * stableAttractorScale A γ ^ 2) (hη : η = C * stableAttractorScale A γ)
    (μ : Measure ℝ) (m ℓ : ℕ) (u : ℕ → ℝ) (I : Fin N) : pairIntensity (invEdgeIntensity δ)
      (invEdgeIntensity_symm δ) (invLoopIntensity η) (fun J ↦ coupledStableWeight μ A β γ m ℓ u
      J.val) s(I, I) = (B * (scaledPosStableMeasure A γ).quantile (coupledBlockUnif μ β γ m ℓ u
      I.val) ^ 2 + C * (scaledPosStableMeasure A γ).quantile (coupledBlockUnif μ β γ m ℓ u
      I.val)) / 2 := by
  rw [pairIntensity_diag, invEdgeIntensity_def, invLoopIntensity_def, hδ, hη,
    coupledStableWeight_apply, show ∀ s a : ℝ, (B * s ^ 2 * (s⁻¹ * a) * (s⁻¹ * a) +
      C * s * (s⁻¹ * a)) / 2 = (B * (s * s⁻¹) ^ 2 * a ^ 2 + C * (s * s⁻¹) * a) / 2 from
      fun _ _ ↦ by ring, mul_inv_cancel₀ (stableAttractorScale_pos hA hγ1).ne', one_pow, mul_one,
    mul_one]

private lemma measurable_renormEdge {m L ℓ : ℕ} (hℓ : ℓ ≤ L) (hm : 2 ≤ m) (μ : Measure ℝ)
    (γ : ℝ) {gNeq : ℝ → ℝ → ℝ} (hgNeq_m : Measurable (Function.uncurry gNeq))
    (I J : Fin (m ^ (L - ℓ))) : Measurable (fun u ↦ renormEdgeIntensity (blockAgg m L ℓ hℓ hm)
      (fun x y ↦ ((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / γ)) * gNeq x y)
      (fun i : Fin (m ^ L) ↦ coupledMicroWeights μ u i.val) I J) := by
  simp_rw [renormEdgeIntensity_def]; exact Finset.measurable_sum _ fun (i : Fin (m ^ L)) _ ↦
    Finset.measurable_sum _ fun (j : Fin (m ^ L)) _ ↦ (hgNeq_m.const_mul _).comp
      ((measurable_coupledMicroWeights μ i.val).prodMk (measurable_coupledMicroWeights μ j.val))

section AesmHelpers
variable {m L ℓ : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ] (hac : μ ≪ volume)
  (hμ0 : μ (Set.Iio 0) = 0) {A β γ δ : ℝ} (hA : 0 < A) (hβ : 0 < β) (hγ0 : 0 < γ) (hγ1 : γ < 1)
include hac hμ0 hA hβ hγ0 hγ1

private lemma aesm_stable_kl (hm : 0 < m) {η : ℝ} {ι : Type*} (S : Finset ι)
    (idx : ι → Sym2 (Fin (m ^ (L - ℓ)))) (c : ℝ) (kl : (Sym2 (Fin (m ^ (L - ℓ))) → unitInterval) →
      (Sym2 (Fin (m ^ (L - ℓ))) → unitInterval) → ℝ) (hkl : ∀ p q, (∀ s ∈ S, (q (idx s) : ℝ) ∈
      Ioo 0 1) → kl p q = c * ∑ s ∈ S, (binaryKL (p (idx s)) (q (idx s))).toReal)
    (hposS : ∀ w : Fin (m ^ (L - ℓ)) → ℝ, (∀ I, 0 < w I) → ∀ s ∈ S, 0 < pairIntensity
      (invEdgeIntensity δ) (invEdgeIntensity_symm δ) (invLoopIntensity η) w (idx s))
    (g : (ℕ → ℝ) → Sym2 (Fin (m ^ (L - ℓ))) → ℝ) (hg_m : ∀ s ∈ S, Measurable (fun u ↦ g u (idx s)))
    (hg_nn : ∀ᵐ u ∂unifSeqMeasure, ∀ s ∈ S, 0 ≤ g u (idx s)) : AEStronglyMeasurable (fun u ↦ kl
      (fun e ↦ expConnProb (g u e)) (coupledStableProb m L ℓ μ A β γ δ η u)) unifSeqMeasure := by
  simp only [coupledStableProb]; simp_rw [funext (connProbOfIntensity_def _ _ _ _)]
  let F (a b : ℝ) : ℝ := if 0 < b then (1 - Real.exp (-max a 0)) * Real.log
    ((1 - Real.exp (-max a 0)) / (1 - Real.exp (-b))) + Real.exp (-max a 0) * (b - max a 0) else 0
  have hFm : Measurable (fun q : ℝ × ℝ ↦ F q.1 q.2) := Measurable.ite
    (measurableSet_lt measurable_const measurable_snd) (by fun_prop) measurable_const
  have hpos := (ae_all_quantile_and_pos hac hμ0 hA hβ hγ0 hγ1 hm ℓ (m ^ (L - ℓ))).mono fun u h ↦
    hposS (fun I ↦ coupledStableWeight μ A β γ m ℓ u I.val) h.2
  refine ((measurable_const (a := c)).mul (Finset.measurable_sum S fun s hs ↦ hFm.comp
    ((hg_m s hs).prodMk (measurable_invPair (a := δ) (c := η) (fun I ↦
      measurable_coupledStableWeight μ A β γ m ℓ I.val) (idx s))))).aestronglyMeasurable.congr ?_
  filter_upwards [hg_nn, hpos] with u hnn hpu
  rw [hkl _ _ fun s hs ↦ coe_expConnProb_mem_Ioo_of_pos (hpu s hs)]
  refine congrArg (c * ·) (Finset.sum_congr rfl fun s hs ↦ ?_); dsimp only [F, Function.comp_apply]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hpu s hs) h), max_eq_left (hnn s hs),
    toReal_binaryKL_expConnProb (hnn s hs) (hpu s hs)]

private lemma aesm_renorm_edge_kl (hℓ : ℓ ≤ L) (hm : 2 ≤ m) (hδ : 0 < δ) (η : ℝ)
    {gNeq : ℝ → ℝ → ℝ} (hsym : ∀ x y, gNeq x y = gNeq y x) (hgNeq_nn : ∀ x y, 0 ≤ x → 0 ≤ y →
    0 ≤ gNeq x y) (hgNeq_m : Measurable (Function.uncurry gNeq)) (gEq : ℝ → ℝ) :
    AEStronglyMeasurable (fun u ↦ specificEdgeKL (Fin (m ^ (L - ℓ))) (coupledRenormProb m L ℓ
      hℓ hm μ γ gNeq hsym gEq u) (coupledStableProb m L ℓ μ A β γ δ η u)) unifSeqMeasure := by
  dsimp only [coupledRenormProb]; simp_rw [funext (renormConnProb_eq_expConnProb _ _ _ _ _)]
  exact aesm_stable_kl hac hμ0 hA hβ hγ0 hγ1 (by omega) (nonDiagPairs _) (fun e ↦ e) _ _
    (fun _ _ hq ↦ specificEdgeKL_eq_sum _ _ _ fun e he ↦ hq e (mem_nonDiagPairs_iff.mpr he))
    (fun _ hw _ he ↦ invPair_pos_of_ne hδ hw (mem_nonDiagPairs_iff.mp he)) _ (fun e he ↦
      e.ind (fun I J h ↦ by simp_rw [renormIntensity_mk_ne _ _ _ _ _
        (Sym2.mk_isDiag_iff.not.mp h)]; exact measurable_renormEdge hℓ hm μ γ hgNeq_m I J)
        (mem_nonDiagPairs_iff.mp he)) (Filter.Eventually.of_forall fun u _ he ↦
      renormIntensity_nonneg_of_ne (fun _ _ hx hy ↦ mul_nonneg (Real.rpow_nonneg
        (Nat.cast_nonneg _) _) (hgNeq_nn _ _ hx hy)) (fun i : Fin (m ^ L) ↦
        coupledMicroWeights_nonneg hμ0 u i.val) (mem_nonDiagPairs_iff.mp he))

private lemma aesm_renorm_loop_kl (hℓ : ℓ ≤ L) (hm : 2 ≤ m) (hδ : 0 < δ) {η : ℝ} (hη : 0 ≤ η)
    {gNeq : ℝ → ℝ → ℝ} (hsym : ∀ x y, gNeq x y = gNeq y x) (hgNeq_nn : ∀ x y, 0 ≤ x → 0 ≤ y →
    0 ≤ gNeq x y) (hgNeq_m : Measurable (Function.uncurry gNeq)) {gEq : ℝ → ℝ}
    (hgEq_nn : ∀ x, 0 ≤ x → 0 ≤ gEq x) (hgEq_m : Measurable gEq) : AEStronglyMeasurable (fun u ↦
      specificLoopKL _ (coupledRenormProb m L ℓ hℓ hm μ γ gNeq hsym gEq u)
        (coupledStableProb m L ℓ μ A β γ δ η u)) unifSeqMeasure := by
  dsimp only [coupledRenormProb]; simp_rw [funext (renormConnProb_eq_expConnProb _ _ _ _ _)]
  exact aesm_stable_kl hac hμ0 hA hβ hγ0 hγ1 (by omega) Finset.univ (fun I ↦ s(I, I)) _ _
    (fun _ _ hq ↦ specificLoopKL_eq_sum _ _ _ fun I ↦ hq I (Finset.mem_univ I)) (fun _ hw I _ ↦
    invPair_diag_pos hδ hη hw I) _ (fun I _ ↦ by
      simp_rw [renormIntensity_diag, renormLoopIntensity_def]
      exact ((measurable_renormEdge hℓ hm μ γ hgNeq_m I I).add (Finset.measurable_sum _ fun
        (i : Fin (m ^ L)) _ ↦ (hgEq_m.const_mul _).comp
          (measurable_coupledMicroWeights μ i.val))).div_const 2)
    (Filter.Eventually.of_forall fun u I _ ↦ renormIntensity_diag_nonneg (fun _ _ hx hy ↦ mul_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hgNeq_nn _ _ hx hy)) (fun _ hx ↦ mul_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hgEq_nn _ hx)) (fun i : Fin (m ^ L) ↦
      coupledMicroWeights_nonneg hμ0 u i.val) I)

private lemma aesm_block_edge_kl (hm : 0 < m) {B : ℝ} (hB : 0 < B) (hδ : 0 < δ) (C η : ℝ) :
    AEStronglyMeasurable (fun u ↦ specificEdgeKL _ (coupledBlockProb m L ℓ μ β γ B C u)
      (coupledStableProb m L ℓ μ A β γ δ η u)) unifSeqMeasure := by
  dsimp only [coupledBlockProb]
  simp_rw [funext (connProbOfIntensity_def (invEdgeIntensity B) _ _ _)]
  exact aesm_stable_kl hac hμ0 hA hβ hγ0 hγ1 hm (nonDiagPairs _) (fun e ↦ e) _ _ (fun _ _ hq ↦
    specificEdgeKL_eq_sum _ _ _ fun e he ↦ hq e (mem_nonDiagPairs_iff.mpr he)) (fun _ hw _ he ↦
    invPair_pos_of_ne hδ hw (mem_nonDiagPairs_iff.mp he)) _ (fun e _ ↦ measurable_invPair (fun I ↦
    measurable_coupledBlockWeight μ β γ m ℓ I.val) e) (Filter.Eventually.of_forall fun u _ he ↦
    invPair_nonneg_of_ne (c := C) hB.le (coupledBlockWeight_nonneg hμ0 β γ m ℓ u ·)
      (mem_nonDiagPairs_iff.mp he))

private lemma aesm_block_loop_kl (hm : 0 < m) {B C η : ℝ} (hB : 0 < B) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hη : 0 ≤ η) : AEStronglyMeasurable (fun u ↦ specificLoopKL _
      (coupledBlockProb m L ℓ μ β γ B C u) (coupledStableProb m L ℓ μ A β γ δ η u))
      unifSeqMeasure := by
  dsimp only [coupledBlockProb]
  simp_rw [funext (connProbOfIntensity_def (invEdgeIntensity B) _ _ _)]
  exact aesm_stable_kl hac hμ0 hA hβ hγ0 hγ1 hm Finset.univ (fun I ↦ s(I, I)) _ _ (fun _ _ hq ↦
    specificLoopKL_eq_sum _ _ _ fun I ↦ hq I (Finset.mem_univ I)) (fun _ hw I _ ↦
    invPair_diag_pos hδ hη hw I) _ (fun I _ ↦ measurable_invPair (fun J ↦
    measurable_coupledBlockWeight μ β γ m ℓ J.val) s(I, I)) (Filter.Eventually.of_forall fun u I _ ↦
    pairIntensity_nonneg (invEdgeIntensity B) _ (invLoopIntensity C) (fun _ _ hx hy ↦
    invEdgeIntensity_nonneg hB.le hx hy) (fun _ hx ↦ invLoopIntensity_nonneg hC hx)
    (coupledBlockWeight_nonneg hμ0 β γ m ℓ u ·.val) s(I, I))
end AesmHelpers

private lemma uniform_iSup_of_bound {F : ∀ ℓ L : ℕ, ℓ ≤ L → ℝ} {err : ℕ → ℝ}
    (hnn : ∀ ℓ L (hℓ : ℓ ≤ L), 0 ≤ F ℓ L hℓ) (hbd : ∀ᶠ ℓ in atTop, ∀ L (hℓ : ℓ ≤ L),
      F ℓ L hℓ ≤ err ℓ) (herr : Tendsto err atTop (𝓝 0)) :
    (∀ᶠ ℓ in atTop, BddAbove (Set.range fun s : {L : ℕ // ℓ ≤ L} ↦ F ℓ s.1 s.2)) ∧
      Tendsto (fun ℓ ↦ ⨆ s : {L : ℕ // ℓ ≤ L}, F ℓ s.1 s.2) atTop (𝓝 0) :=
  have hb := hbd.mono fun ℓ h ↦ ⟨err ℓ, by rintro _ ⟨s, rfl⟩; exact h s.1 s.2⟩
  ⟨hb, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr (hb.mono fun ℓ h ↦
    le_ciSup_of_le h ⟨ℓ, le_rfl⟩ (hnn ℓ ℓ le_rfl))
    (hbd.mono fun ℓ h ↦ ciSup_le fun s ↦ h s.1 s.2)⟩

private lemma uniform_avg_tendsto {α : Type*} [MeasurableSpace α] {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hac : μ ≪ volume) (hμ0 : μ (Set.Iio 0) = 0) {β γ : ℝ} (hβ : 0 < β)
    {m : ℕ} (hm : 0 < m) {ι : ℕ → Type*} (S : ∀ N, Finset (ι N)) (ν : Measure α)
    (proj : ∀ N, ι N → (Fin N → ℝ) → α) (hmp : ∀ N, ∀ s ∈ S N, MeasurePreserving (proj N s)
      (Measure.pi fun _ : Fin N ↦ uniformMeasure 0 1) ν) {f : ∀ L ℓ : ℕ, ℓ ≤ L → (ℕ → ℝ) → ℝ}
    {φ : ℕ → α → ℝ} (hφ : (∀ᶠ ℓ in atTop, Integrable (φ ℓ) ν) ∧ Tendsto (fun ℓ ↦ ∫ y, φ ℓ y ∂ν)
      atTop (𝓝 0)) (hφ_nn : ∀ ℓ y, 0 ≤ φ ℓ y) (hf_nn : ∀ L ℓ (hℓ : ℓ ≤ L) u, 0 ≤ f L ℓ hℓ u)
    (hf_m : ∀ L ℓ (hℓ : ℓ ≤ L), AEStronglyMeasurable (f L ℓ hℓ) unifSeqMeasure)
    (hf_bd : ∀ L ℓ (hℓ : ℓ ≤ L), ∀ᵐ u ∂unifSeqMeasure, f L ℓ hℓ u ≤ ((S (m ^ (L - ℓ))).card :
      ℝ)⁻¹ * ∑ s ∈ S (m ^ (L - ℓ)), φ ℓ (proj (m ^ (L - ℓ)) s fun K ↦
      coupledBlockUnif μ β γ m ℓ u K.val)) :
    (∀ᶠ ℓ in atTop, ∀ L (hℓ : ℓ ≤ L), Integrable (f L ℓ hℓ) unifSeqMeasure) ∧
    (∀ᶠ ℓ in atTop, BddAbove (Set.range fun s : {L : ℕ // ℓ ≤ L} ↦
      ∫ u, f s.1 ℓ s.2 u ∂unifSeqMeasure)) ∧
    Tendsto (fun ℓ ↦ ⨆ s : {L : ℕ // ℓ ≤ L}, ∫ u, f s.1 ℓ s.2 u ∂unifSeqMeasure) atTop (𝓝 0) := by
  have hstep : ∀ᶠ ℓ in atTop, ∀ L (hℓ : ℓ ≤ L), Integrable (f L ℓ hℓ) unifSeqMeasure ∧
      ∫ u, f L ℓ hℓ u ∂unifSeqMeasure ≤ ∫ y, φ ℓ y ∂ν := hφ.1.mono fun ℓ hφi L hℓ ↦ by
    let N := m ^ (L - ℓ)
    have hpi : MeasurePreserving (fun u (K : Fin N) ↦ coupledBlockUnif μ β γ m ℓ u K.val)
        unifSeqMeasure (Measure.pi fun _ : Fin N ↦ uniformMeasure 0 1) :=
      ⟨measurable_pi_iff.mpr fun K ↦ measurable_coupledBlockUnif μ β γ m ℓ K.val,
        map_coupledBlockUnif hac hμ0 hβ γ hm ℓ N⟩
    have ht : ∀ s ∈ S N, Integrable (fun u ↦ φ ℓ (proj N s fun K ↦ coupledBlockUnif μ β γ m ℓ u
        K.val)) unifSeqMeasure ∧ (∫ u, φ ℓ (proj N s fun K ↦ coupledBlockUnif μ β γ m ℓ u K.val)
        ∂unifSeqMeasure) = ∫ y, φ ℓ y ∂ν := fun s hs ↦ by
      have hp := (hmp N s hs).comp hpi
      exact ⟨hp.integrable_comp_of_integrable hφi, by rw [← hp.map_eq, integral_map
        hp.measurable.aemeasurable (hp.map_eq ▸ hφi.aestronglyMeasurable)]; rfl⟩
    have hm_int := (integrable_finsetSum _ fun s hs ↦ (ht s hs).1).const_mul ((S N).card : ℝ)⁻¹
    have hf_i := hm_int.mono' (hf_m L ℓ hℓ) ((hf_bd L ℓ hℓ).mono fun u hle ↦ by
      rw [Real.norm_of_nonneg (hf_nn L ℓ hℓ u)]; exact hle)
    refine ⟨hf_i, (integral_mono_ae hf_i hm_int (hf_bd L ℓ hℓ)).trans ?_⟩
    rw [integral_const_mul, integral_finsetSum _ fun s hs ↦ (ht s hs).1, Finset.sum_congr rfl
      fun s hs ↦ (ht s hs).2, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_of_le_one_left (integral_nonneg (hφ_nn ℓ)) inv_mul_le_one
  exact ⟨hstep.mono fun ℓ h L hℓ ↦ (h L hℓ).1, uniform_iSup_of_bound (fun _ _ _ ↦
    integral_nonneg (hf_nn _ _ _)) (hstep.mono fun ℓ h L hℓ ↦ (h L hℓ).2) hφ.2⟩

private lemma integrable_and_integral_le_of_abs_sub {f g : (ℕ → ℝ) → ℝ} (hf_nn : ∀ u, 0 ≤ f u)
    (hf_m : AEStronglyMeasurable f unifSeqMeasure) (hdiff : Integrable (fun u ↦ |f u - g u|)
    unifSeqMeasure) (hg : Integrable g unifSeqMeasure) : Integrable f unifSeqMeasure ∧
      (∫ u, f u ∂unifSeqMeasure) ≤ (∫ u, |f u - g u| ∂unifSeqMeasure) +
      ∫ u, g u ∂unifSeqMeasure :=
  have hle : ∀ u, f u ≤ |f u - g u| + g u := fun u ↦ by linarith [le_abs_self (f u - g u)]
  have hf := (hdiff.add hg).mono' hf_m (Filter.Eventually.of_forall fun u ↦ by
    rw [Real.norm_of_nonneg (hf_nn u)]; exact hle u)
  ⟨hf, (integral_mono hf (hdiff.add hg) hle).trans_eq (integral_add hdiff hg)⟩

end CouplingHelpers

/-! ### Approximation lemmas (`lem:approx1` and `lem:approx2`) -/

section ApproximationLemmas

/-- **Lemma `lem:approx1` (off-diagonal edges, Section 3.4 L1039–1053)**: under `(■)` and
`HasPolyLowerTail μ κ`, the `L¹` difference between the edge specific relative entropies of the
renormalised diluted model and the block-power model converges to `0` uniformly in `L ≥ ℓ`. -/
theorem lem_approx1_edge (m : ℕ) (hm : 2 ≤ m) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) (hμ0 : μ (Set.Iio 0) = 0) {A α β B κ KNeq : ℝ} (hA : 0 < A) (hα : 0 < α)
    (hαβ : α < β) (hB : 0 < B) (hκ : 0 < κ) (hKNeq : 0 ≤ KNeq) (htail : HasPowerLawTail μ A α)
    (hlow : HasPolyLowerTail μ κ) (gNeq : ℝ → ℝ → ℝ) (hsym : ∀ x y, gNeq x y = gNeq y x)
    (hgNeq_nn : ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ gNeq x y)
    (hgNeq_meas : Measurable (Function.uncurry gNeq)) (gEq : ℝ → ℝ)
    (h_edge_bd : ∀ x y, 0 ≤ x → 0 ≤ y → |gNeq x y - B * (x * y) ^ β| ≤ KNeq) (C : ℝ) :
    let γ : ℝ := α / β; let δ : ℝ := B * (A * Real.Gamma (1 - γ)) ^ (2 / γ)
    let η : ℝ := C * (A * Real.Gamma (1 - γ)) ^ (1 / γ)
    let diff (L ℓ : ℕ) (hℓ : ℓ ≤ L) (u : ℕ → ℝ) : ℝ :=
      |specificEdgeKL (Fin (m ^ (L - ℓ))) (coupledRenormProb m L ℓ hℓ hm μ γ gNeq hsym gEq u)
          (coupledStableProb m L ℓ μ A β γ δ η u) -
        specificEdgeKL (Fin (m ^ (L - ℓ))) (coupledBlockProb m L ℓ μ β γ B C u)
          (coupledStableProb m L ℓ μ A β γ δ η u)|
    (∀ᶠ ℓ : ℕ in atTop, ∀ L (hℓ : ℓ ≤ L), Integrable (diff L ℓ hℓ) unifSeqMeasure) ∧
    (∀ᶠ ℓ : ℕ in atTop, BddAbove (Set.range fun s : {L : ℕ // ℓ ≤ L} ↦
      ∫ u, diff s.1 ℓ s.2 u ∂unifSeqMeasure)) ∧
    Tendsto (fun ℓ : ℕ ↦ ⨆ s : {L : ℕ // ℓ ≤ L}, ∫ u, diff s.1 ℓ s.2 u ∂unifSeqMeasure)
      atTop (𝓝 0) := by
  intro γ δ η diff
  rcases stable_params hA hα hαβ hB with ⟨hβ, hγ0, hγ1, hδ_pos, hδ_eq⟩; have hm0 : 0 < m := by omega
  let ρ : ℕ → ℝ := fun ℓ ↦ KNeq * ((m ^ ℓ : ℕ) : ℝ) ^ (2 * (1 - 1 / γ))
  have hρ_nn : ∀ ℓ, 0 ≤ ρ ℓ := fun ℓ ↦ mul_nonneg hKNeq (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine uniform_avg_tendsto (γ := γ) hac hμ0 hβ hm0 (fun N ↦ nonDiagPairs (Fin N))
    ((uniformMeasure 0 1).prod (uniformMeasure 0 1)) (fun _ e w ↦ (w e.out.1, w e.out.2))
    (fun _ _ he ↦ TauCeti.measurePreserving_eval_pair _ (sym2_out_ne (mem_nonDiagPairs_iff.mp
      he))) (tendsto_integral_entrbd2Pointwise_edge hμ0 hA hα hαβ hB hκ htail hlow hm hρ_nn (by
      simpa only [mul_zero] using (tendsto_rpow_neg_pow hm
        (mul_neg_of_pos_of_neg two_pos (sub_neg.mpr (one_lt_one_div hγ0 hγ1)))).const_mul KNeq))
    (fun ℓ p ↦ entrbd2Pointwise_nonneg (hρ_nn ℓ) (mul_nonneg (mul_nonneg hB.le
      (std_quantile_nonneg hA hγ0 hγ1 p.1)) (std_quantile_nonneg hA hγ0 hγ1 p.2)))
    (fun _ _ _ _ ↦ abs_nonneg _) (fun L ℓ hℓ ↦ continuous_abs.comp_aestronglyMeasurable
      ((aesm_renorm_edge_kl hac hμ0 hA hβ hγ0 hγ1 hℓ hm hδ_pos η hsym hgNeq_nn hgNeq_meas gEq).sub
        (aesm_block_edge_kl hac hμ0 hA hβ hγ0 hγ1 hm0 hB hδ_pos C η))) (fun L ℓ hℓ ↦ ?_)
  filter_upwards [ae_all_quantile_and_pos hac hμ0 hA hβ hγ0 hγ1 hm0 ℓ (m ^ (L - ℓ))] with u
    ⟨hq, hpos⟩
  simp only [diff, coupledRenormProb, coupledBlockProb, coupledStableProb]
  simp_rw [funext (renormConnProb_eq_expConnProb _ _ _ _ _),
    funext (connProbOfIntensity_def _ _ _ _)]
  refine (abs_specificEdgeKL_sub_le_edgeEntrbd2 _ (fun _ he ↦ renormIntensity_nonneg_of_ne
    (fun _ _ hx hy ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hgNeq_nn _ _ hx hy))
    (fun i : Fin (m ^ L) ↦ coupledMicroWeights_nonneg hμ0 u i.val) he) (fun _ he ↦
    invPair_nonneg_of_ne hB.le (coupledBlockWeight_nonneg hμ0 β γ m ℓ u ·) he)
    (fun _ he ↦ invPair_pos_of_ne hδ_pos hpos he)).trans ?_
  rw [edgeEntrbd2_def, ← card_nonDiagPairs]; refine mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun e he ↦ ?_) (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hne := mem_nonDiagPairs_iff.mp he; have hIJ := sym2_out_ne hne
  refine (entrbd2Kernel_le_entrbd2Pointwise (invPair_pos_of_ne hδ_pos hpos hne).le
    (hρ_nn ℓ) ?_).trans_eq ?_
  · rw [← Sym2.mk_fst_out_snd_out e, renormIntensity_mk_ne _ _ _ _ _ hIJ,
      pairIntensity_mk_of_ne _ _ _ _ hIJ, invEdgeIntensity_def]
    exact abs_renormEdge_sub_le m L ℓ hℓ hm hμ0 h_edge_bd u e.out.1 e.out.2
  · conv_lhs => rw [← Sym2.mk_fst_out_snd_out e]
    rw [pairIntensity_edge_eq hA hγ1 hδ_eq μ m ℓ u hIJ, pairIntensity_mk_of_ne _ _ _ _ hIJ,
      invEdgeIntensity_def, hq e.out.1, hq e.out.2]

/-- **Lemma `lem:approx1` (diagonal self-loops, Section 3.4 L1039–1053)**: under `(■)`
(`C, KNeq, KEq ≥ 0`), the `L¹` difference between the self-loop specific relative entropies of
the renormalised diluted model and the block-power model converges to `0` uniformly in `L ≥ ℓ`. -/
theorem lem_approx1_loop (m : ℕ) (hm : 2 ≤ m) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) (hμ0 : μ (Set.Iio 0) = 0) {A α β B C KNeq KEq : ℝ} (hA : 0 < A)
    (hα : 0 < α) (hαβ : α < β) (hB : 0 < B) (hC : 0 ≤ C) (hKNeq : 0 ≤ KNeq) (hKEq : 0 ≤ KEq)
    (htail : HasPowerLawTail μ A α) (gNeq : ℝ → ℝ → ℝ) (hsym : ∀ x y, gNeq x y = gNeq y x)
    (hgNeq_nn : ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ gNeq x y)
    (hgNeq_meas : Measurable (Function.uncurry gNeq)) (gEq : ℝ → ℝ)
    (hgEq_nn : ∀ x, 0 ≤ x → 0 ≤ gEq x) (hgEq_meas : Measurable gEq)
    (h_edge_bd : ∀ x y, 0 ≤ x → 0 ≤ y → |gNeq x y - B * (x * y) ^ β| ≤ KNeq)
    (h_loop_bd : ∀ x, 0 ≤ x → |gEq x - C * x ^ β| ≤ KEq) :
    let γ : ℝ := α / β; let δ : ℝ := B * (A * Real.Gamma (1 - γ)) ^ (2 / γ)
    let η : ℝ := C * (A * Real.Gamma (1 - γ)) ^ (1 / γ)
    let diff (L ℓ : ℕ) (hℓ : ℓ ≤ L) (u : ℕ → ℝ) : ℝ :=
      |specificLoopKL (Fin (m ^ (L - ℓ))) (coupledRenormProb m L ℓ hℓ hm μ γ gNeq hsym gEq u)
          (coupledStableProb m L ℓ μ A β γ δ η u) -
        specificLoopKL (Fin (m ^ (L - ℓ))) (coupledBlockProb m L ℓ μ β γ B C u)
          (coupledStableProb m L ℓ μ A β γ δ η u)|
    (∀ᶠ ℓ : ℕ in atTop, ∀ L (hℓ : ℓ ≤ L), Integrable (diff L ℓ hℓ) unifSeqMeasure) ∧
    (∀ᶠ ℓ : ℕ in atTop, BddAbove (Set.range fun s : {L : ℕ // ℓ ≤ L} ↦
      ∫ u, diff s.1 ℓ s.2 u ∂unifSeqMeasure)) ∧
    Tendsto (fun ℓ : ℕ ↦ ⨆ s : {L : ℕ // ℓ ≤ L}, ∫ u, diff s.1 ℓ s.2 u ∂unifSeqMeasure)
      atTop (𝓝 0) := by
  intro γ δ η diff
  rcases stable_params hA hα hαβ hB with ⟨hβ, hγ0, hγ1, hδ_pos, hδ_eq⟩; have hm0 : 0 < m := by omega
  have hη_eq : η = C * stableAttractorScale A γ := by
    dsimp only [η]; rw [stableAttractorScale_def]
  have hη_nn : 0 ≤ η := hη_eq ▸ mul_nonneg hC (stableAttractorScale_pos hA hγ1).le
  let ρ : ℕ → ℝ := fun ℓ ↦ (KNeq * ((m ^ ℓ : ℕ) : ℝ) ^ (2 * (1 - 1 / γ)) +
    KEq * ((m ^ ℓ : ℕ) : ℝ) ^ (1 - 1 / γ)) / 2
  have hρ_nn : ∀ ℓ, 0 ≤ ρ ℓ := fun ℓ ↦ by positivity
  have hlt1 : 1 - 1 / γ < 0 := sub_neg.mpr (one_lt_one_div hγ0 hγ1)
  refine uniform_avg_tendsto (γ := γ) hac hμ0 hβ hm0 (fun N ↦ (Finset.univ : Finset (Fin N)))
    (uniformMeasure 0 1) (fun _ I w ↦ w I) (fun _ I _ ↦ measurePreserving_eval _ I)
    (tendsto_integral_entrbd2Pointwise_loop hμ0 hA hα hαβ hB hC htail hm hρ_nn (by
      simpa only [mul_zero, add_zero, zero_div] using (((tendsto_rpow_neg_pow hm
        (mul_neg_of_pos_of_neg two_pos hlt1)).const_mul KNeq).add ((tendsto_rpow_neg_pow hm
        hlt1).const_mul KEq)).div_const 2)) (fun ℓ v ↦ entrbd2Pointwise_nonneg (hρ_nn ℓ) (by
      have := std_quantile_nonneg hA hγ0 hγ1 v; positivity)) (fun _ _ _ _ ↦ abs_nonneg _)
    (fun L ℓ hℓ ↦ continuous_abs.comp_aestronglyMeasurable ((aesm_renorm_loop_kl hac hμ0 hA hβ hγ0
      hγ1 hℓ hm hδ_pos hη_nn hsym hgNeq_nn hgNeq_meas hgEq_nn hgEq_meas).sub
      (aesm_block_loop_kl hac hμ0 hA hβ hγ0 hγ1 hm0 hB hC hδ_pos hη_nn))) (fun L ℓ hℓ ↦ ?_)
  filter_upwards [ae_all_quantile_and_pos hac hμ0 hA hβ hγ0 hγ1 hm0 ℓ (m ^ (L - ℓ))] with u
    ⟨hq, hpos⟩
  simp only [diff, coupledRenormProb, coupledBlockProb, coupledStableProb]
  simp_rw [funext (renormConnProb_eq_expConnProb _ _ _ _ _),
    funext (connProbOfIntensity_def _ _ _ _)]
  refine (abs_specificLoopKL_sub_le_loopEntrbd2 _ (renormIntensity_diag_nonneg (fun _ _ hx hy ↦
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hgNeq_nn _ _ hx hy)) (fun _ hx ↦
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hgEq_nn _ hx)) fun i : Fin (m ^ L) ↦
    coupledMicroWeights_nonneg hμ0 u i.val) (fun I ↦ pairIntensity_nonneg _ _ _ (fun _ _ hx hy ↦
    invEdgeIntensity_nonneg hB.le hx hy) (fun _ hx ↦ invLoopIntensity_nonneg hC hx)
    (coupledBlockWeight_nonneg hμ0 β γ m ℓ u ·.val) s(I, I))
    (invPair_diag_pos hδ_pos hη_nn hpos)).trans ?_
  rw [loopEntrbd2_def, ← Finset.card_univ (α := Fin (m ^ (L - ℓ)))]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I _ ↦ (entrbd2Kernel_le_entrbd2Pointwise
    (invPair_diag_pos hδ_pos hη_nn hpos I).le (hρ_nn ℓ) ?_).trans_eq ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  · rw [renormIntensity_diag, pairIntensity_diag, invEdgeIntensity_def, invLoopIntensity_def,
      show ∀ a b c d e : ℝ, (a + b) / 2 - (c * d * d + e) / 2 = ((a - c * d * d) + (b - e)) / 2
      from fun _ _ _ _ _ ↦ by ring, abs_div, abs_two]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add (abs_renormEdge_sub_le
      (γ := γ) m L ℓ hℓ hm hμ0 h_edge_bd u I I) (abs_renormLoop_sub_le (γ := γ) m L ℓ hℓ hm hμ0
      h_loop_bd u I))) zero_le_two
  · rw [pairIntensity_diag_eq hA hγ1 hδ_eq hη_eq μ m ℓ u I, pairIntensity_diag,
      invEdgeIntensity_def, invLoopIntensity_def, hq I]; dsimp only [γ]; congr 1; ring

/-- **Lemma `lem:approx2` (off-diagonal edges, Section 3.4 L1324–1339)**: under
`HasPowerLawTail μ A α` and `HasPolyLowerTail μ κ`, the edge specific relative entropy between
the block-power model and the stable-law attractor converges to `0` in `L¹` uniformly in
`L ≥ ℓ`. -/
theorem lem_approx2_edge (m : ℕ) (hm : 2 ≤ m) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) (hμ0 : μ (Set.Iio 0) = 0) {A α β B κ : ℝ} (hA : 0 < A) (hα : 0 < α)
    (hαβ : α < β) (hB : 0 < B) (hκ : 0 < κ) (htail : HasPowerLawTail μ A α)
    (hlow : HasPolyLowerTail μ κ) (C : ℝ) :
    let γ : ℝ := α / β; let δ : ℝ := B * (A * Real.Gamma (1 - γ)) ^ (2 / γ)
    let η : ℝ := C * (A * Real.Gamma (1 - γ)) ^ (1 / γ)
    let edgeKL (L ℓ : ℕ) (u : ℕ → ℝ) : ℝ := specificEdgeKL (Fin (m ^ (L - ℓ)))
      (coupledBlockProb m L ℓ μ β γ B C u) (coupledStableProb m L ℓ μ A β γ δ η u)
    (∀ᶠ ℓ : ℕ in atTop, ∀ L (_hℓ : ℓ ≤ L), Integrable (edgeKL L ℓ) unifSeqMeasure) ∧
    (∀ᶠ ℓ : ℕ in atTop, BddAbove (Set.range fun s : {L : ℕ // ℓ ≤ L} ↦
      ∫ u, edgeKL s.1 ℓ u ∂unifSeqMeasure)) ∧
    Tendsto (fun ℓ : ℕ ↦ ⨆ s : {L : ℕ // ℓ ≤ L}, ∫ u, edgeKL s.1 ℓ u ∂unifSeqMeasure)
      atTop (𝓝 0) := by
  intro γ δ η edgeKL
  rcases stable_params hA hα hαβ hB with ⟨hβ, hγ0, hγ1, hδ_pos, hδ_eq⟩; have hm0 : 0 < m := by omega
  refine uniform_avg_tendsto (γ := γ) hac hμ0 hβ hm0 (fun N ↦ nonDiagPairs (Fin N))
    ((uniformMeasure 0 1).prod (uniformMeasure 0 1)) (fun _ e w ↦ (w e.out.1, w e.out.2))
    (fun _ _ he ↦ TauCeti.measurePreserving_eval_pair _ (sym2_out_ne (mem_nonDiagPairs_iff.mp
      he))) (tendsto_integral_entrbd1Kernel_edge hμ0 hA hα hαβ hB hκ htail hlow hm)
    (fun _ p ↦ entrbd1Kernel_nonneg (mul_nonneg (mul_nonneg hB.le
      (std_quantile_nonneg hA hγ0 hγ1 p.1)) (std_quantile_nonneg hA hγ0 hγ1 p.2)))
    (fun _ _ _ _ ↦ specificEdgeKL_nonneg _ _ _)
    (fun _ _ _ ↦ aesm_block_edge_kl hac hμ0 hA hβ hγ0 hγ1 hm0 hB hδ_pos C η) (fun L ℓ _ ↦ ?_)
  filter_upwards [ae_all_quantile_and_pos hac hμ0 hA hβ hγ0 hγ1 hm0 ℓ (m ^ (L - ℓ))] with u
    ⟨hq, hpos⟩
  simp only [edgeKL, coupledBlockProb, coupledStableProb]
  simp_rw [funext (connProbOfIntensity_def _ _ _ _)]
  refine (specificEdgeKL_le_edgeEntrbd1 _ (fun _ he ↦ invPair_nonneg_of_ne hB.le
    (coupledBlockWeight_nonneg hμ0 β γ m ℓ u ·) he) (fun _ he ↦
    invPair_pos_of_ne hδ_pos hpos he)).trans_eq ?_
  rw [edgeEntrbd1_def, ← card_nonDiagPairs]
  refine congrArg _ (Finset.sum_congr rfl fun e he ↦ ?_)
  have hIJ := sym2_out_ne (mem_nonDiagPairs_iff.mp he)
  conv_lhs => rw [← Sym2.mk_fst_out_snd_out e]
  rw [pairIntensity_edge_eq hA hγ1 hδ_eq μ m ℓ u hIJ, pairIntensity_mk_of_ne _ _ _ _ hIJ,
    invEdgeIntensity_def, hq e.out.1, hq e.out.2]

/-- **Lemma `lem:approx2` (diagonal self-loops, Section 3.4 L1324–1339)**: under
`HasPowerLawTail μ A α` (`C ≥ 0`), the self-loop specific relative entropy between the
block-power model and the stable-law attractor converges to `0` in `L¹` uniformly in `L ≥ ℓ`. -/
theorem lem_approx2_loop (m : ℕ) (hm : 2 ≤ m) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) (hμ0 : μ (Set.Iio 0) = 0) {A α β B C : ℝ} (hA : 0 < A) (hα : 0 < α)
    (hαβ : α < β) (hB : 0 < B) (hC : 0 ≤ C) (htail : HasPowerLawTail μ A α) :
    let γ : ℝ := α / β; let δ : ℝ := B * (A * Real.Gamma (1 - γ)) ^ (2 / γ)
    let η : ℝ := C * (A * Real.Gamma (1 - γ)) ^ (1 / γ)
    let loopKL (L ℓ : ℕ) (u : ℕ → ℝ) : ℝ := specificLoopKL (Fin (m ^ (L - ℓ)))
      (coupledBlockProb m L ℓ μ β γ B C u) (coupledStableProb m L ℓ μ A β γ δ η u)
    (∀ᶠ ℓ : ℕ in atTop, ∀ L (_hℓ : ℓ ≤ L), Integrable (loopKL L ℓ) unifSeqMeasure) ∧
    (∀ᶠ ℓ : ℕ in atTop, BddAbove (Set.range fun s : {L : ℕ // ℓ ≤ L} ↦
      ∫ u, loopKL s.1 ℓ u ∂unifSeqMeasure)) ∧
    Tendsto (fun ℓ : ℕ ↦ ⨆ s : {L : ℕ // ℓ ≤ L}, ∫ u, loopKL s.1 ℓ u ∂unifSeqMeasure)
      atTop (𝓝 0) := by
  intro γ δ η loopKL
  rcases stable_params hA hα hαβ hB with ⟨hβ, hγ0, hγ1, hδ_pos, hδ_eq⟩; have hm0 : 0 < m := by omega
  have hη_eq : η = C * stableAttractorScale A γ := by
    dsimp only [η]; rw [stableAttractorScale_def]
  have hη_nn : 0 ≤ η := hη_eq ▸ mul_nonneg hC (stableAttractorScale_pos hA hγ1).le
  refine uniform_avg_tendsto (γ := γ) hac hμ0 hβ hm0 (fun N ↦ (Finset.univ : Finset (Fin N)))
    (uniformMeasure 0 1) (fun _ I w ↦ w I) (fun _ I _ ↦ measurePreserving_eval _ I)
    (tendsto_integral_entrbd1Kernel_loop hμ0 hA hα hαβ hB hC htail hm) (fun _ v ↦
      entrbd1Kernel_nonneg (by have := std_quantile_nonneg hA hγ0 hγ1 v; positivity))
    (fun _ _ _ _ ↦ specificLoopKL_nonneg _ _ _)
    (fun _ _ _ ↦ aesm_block_loop_kl hac hμ0 hA hβ hγ0 hγ1 hm0 hB hC hδ_pos hη_nn) (fun L ℓ _ ↦ ?_)
  filter_upwards [ae_all_quantile_and_pos hac hμ0 hA hβ hγ0 hγ1 hm0 ℓ (m ^ (L - ℓ))] with u
    ⟨hq, hpos⟩
  simp only [loopKL, coupledBlockProb, coupledStableProb]
  simp_rw [funext (connProbOfIntensity_def _ _ _ _)]
  refine (specificLoopKL_le_loopEntrbd1 _ (fun I ↦ pairIntensity_nonneg _ _ _ (fun _ _ hx hy ↦
    invEdgeIntensity_nonneg hB.le hx hy) (fun _ hx ↦ invLoopIntensity_nonneg hC hx)
    (coupledBlockWeight_nonneg hμ0 β γ m ℓ u ·.val) s(I, I))
    (invPair_diag_pos hδ_pos hη_nn hpos)).trans_eq ?_
  rw [loopEntrbd1_def, ← Finset.card_univ (α := Fin (m ^ (L - ℓ)))]
  refine congrArg _ (Finset.sum_congr rfl fun I _ ↦ ?_)
  rw [pairIntensity_diag_eq hA hγ1 hδ_eq hη_eq μ m ℓ u I, pairIntensity_diag,
    invEdgeIntensity_def, invLoopIntensity_def, hq I]; dsimp only [γ]; congr 1; ring

end ApproximationLemmas

/-! ### Repaired Theorem `thm2` and non-vacuity Pareto witness -/

section HeavyTailedTheorem

/-- **Repaired Theorem `thm2` (`C, KNeq, KEq ≥ 0`, explicit `unifSeqMeasure` coupling)**:
quantile coupling `(coupledMicroWeights μ, coupledStableWeight μ A β γ m ℓ)` on
`(ℕ → ℝ, unifSeqMeasure)` achieving uniform `L¹` and `ℝ≥0∞` convergence of `totalSpecificKL`. -/
theorem thm2_of_nonneg (m : ℕ) (hm : 2 ≤ m) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hac : μ ≪ volume) (hμ0 : μ (Set.Iio 0) = 0) {A α β B C KNeq KEq κ : ℝ} (hA : 0 < A)
    (hα : 0 < α) (hαβ : α < β) (hB : 0 < B) (hC : 0 ≤ C) (hKNeq : 0 ≤ KNeq) (hKEq : 0 ≤ KEq)
    (hκ : 0 < κ) (htail : HasPowerLawTail μ A α) (hlow : HasPolyLowerTail μ κ)
    (gNeq : ℝ → ℝ → ℝ) (hsym : ∀ x y, gNeq x y = gNeq y x)
    (hgNeq_nn : ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ gNeq x y)
    (hgNeq_meas : Measurable (Function.uncurry gNeq)) (gEq : ℝ → ℝ)
    (hgEq_nn : ∀ x, 0 ≤ x → 0 ≤ gEq x) (hgEq_meas : Measurable gEq)
    (h_edge_bd : ∀ x y, 0 ≤ x → 0 ≤ y → |gNeq x y - B * (x * y) ^ β| ≤ KNeq)
    (h_loop_bd : ∀ x, 0 ≤ x → |gEq x - C * x ^ β| ≤ KEq) :
    let γ : ℝ := α / β; let δ : ℝ := B * (A * Real.Gamma (1 - γ)) ^ (2 / γ)
    let η : ℝ := C * (A * Real.Gamma (1 - γ)) ^ (1 / γ)
    (∀ L, Measurable (fun u (i : Fin (m ^ L)) ↦ coupledMicroWeights μ u i.val)) ∧
    (∀ L ℓ (_hℓ : ℓ ≤ L), Measurable (fun u (I : Fin (m ^ (L - ℓ))) ↦
      coupledStableWeight μ A β γ m ℓ u I.val)) ∧
    (∀ L, unifSeqMeasure.map (fun u (i : Fin (m ^ L)) ↦ coupledMicroWeights μ u i.val) =
      Measure.pi fun _ : Fin (m ^ L) ↦ μ) ∧
    (∀ L ℓ (_hℓ : ℓ ≤ L), unifSeqMeasure.map (fun u (I : Fin (m ^ (L - ℓ))) ↦
      coupledStableWeight μ A β γ m ℓ u I.val) =
      Measure.pi fun _ : Fin (m ^ (L - ℓ)) ↦ stdPosStableMeasure γ) ∧
    (∀ᶠ ℓ : ℕ in atTop, ∀ L (hℓ : ℓ ≤ L), Integrable (fun u ↦ totalSpecificKL (Fin (m ^ (L - ℓ)))
      (coupledRenormProb m L ℓ hℓ hm μ γ gNeq hsym gEq u)
      (coupledStableProb m L ℓ μ A β γ δ η u)) unifSeqMeasure) ∧
    (∀ᶠ ℓ : ℕ in atTop, BddAbove (Set.range fun s : {L : ℕ // ℓ ≤ L} ↦ ∫ u, totalSpecificKL
      (Fin (m ^ (s.1 - ℓ))) (coupledRenormProb m s.1 ℓ s.2 hm μ γ gNeq hsym gEq u)
      (coupledStableProb m s.1 ℓ μ A β γ δ η u) ∂unifSeqMeasure)) ∧
    Tendsto (fun ℓ : ℕ ↦ ⨆ s : {L : ℕ // ℓ ≤ L}, ∫ u, totalSpecificKL (Fin (m ^ (s.1 - ℓ)))
      (coupledRenormProb m s.1 ℓ s.2 hm μ γ gNeq hsym gEq u)
      (coupledStableProb m s.1 ℓ μ A β γ δ η u) ∂unifSeqMeasure) atTop (𝓝 0) ∧
    Tendsto (fun ℓ : ℕ ↦ ⨆ (L : ℕ) (hℓ : ℓ ≤ L), ∫⁻ u, totalSpecificKLENNReal
      (Fin (m ^ (L - ℓ))) (coupledRenormProb m L ℓ hℓ hm μ γ gNeq hsym gEq u)
      (coupledStableProb m L ℓ μ A β γ δ η u) ∂unifSeqMeasure) atTop (𝓝 0) := by
  intro γ δ η
  rcases stable_params hA hα hαβ hB with ⟨hβ, hγ0, hγ1, hδ_pos, _⟩; have hm0 : 0 < m := by omega
  have hη_nn : 0 ≤ η := mul_nonneg hC (Real.rpow_nonneg (mul_pos hA (Real.Gamma_pos_of_pos
    (by linarith))).le _)
  let ren (L ℓ : ℕ) (hℓ : ℓ ≤ L) := coupledRenormProb m L ℓ hℓ hm μ γ gNeq hsym gEq
  let blk (L ℓ : ℕ) := coupledBlockProb m L ℓ μ β γ B C
  let stb (L ℓ : ℕ) := coupledStableProb m L ℓ μ A β γ δ η
  refine ⟨fun _ ↦ measurable_pi_iff.mpr fun i ↦ measurable_coupledMicroWeights μ i.val,
    fun _ _ _ ↦ measurable_pi_iff.mpr fun I ↦ measurable_coupledStableWeight μ A β γ m _ I.val,
    fun L ↦ map_coupledMicroWeights μ (m ^ L),
    fun L ℓ _ ↦ map_coupledStableWeight hac hμ0 hA hβ hγ0 hγ1 hm0 ℓ (m ^ (L - ℓ)), ?_⟩
  rcases lem_approx1_edge m hm μ hac hμ0 hA hα hαβ hB hκ hKNeq htail hlow gNeq hsym hgNeq_nn
    hgNeq_meas gEq h_edge_bd C with ⟨h1ei, h1eb, h1et⟩
  rcases lem_approx1_loop m hm μ hac hμ0 hA hα hαβ hB hC hKNeq hKEq htail gNeq hsym hgNeq_nn
    hgNeq_meas gEq hgEq_nn hgEq_meas h_edge_bd h_loop_bd with ⟨h1li, h1lb, h1lt⟩
  rcases lem_approx2_edge m hm μ hac hμ0 hA hα hαβ hB hκ htail hlow C with ⟨h2ei, h2eb, h2et⟩
  rcases lem_approx2_loop m hm μ hac hμ0 hA hα hαβ hB hC htail with ⟨h2li, h2lb, h2lt⟩
  let err (ℓ : ℕ) : ℝ :=
    (⨆ s : {L : ℕ // ℓ ≤ L}, ∫ u, |specificEdgeKL _ (ren s.1 ℓ s.2 u) (stb s.1 ℓ u) -
      specificEdgeKL _ (blk s.1 ℓ u) (stb s.1 ℓ u)| ∂unifSeqMeasure) +
    (⨆ s : {L : ℕ // ℓ ≤ L}, ∫ u, specificEdgeKL _ (blk s.1 ℓ u) (stb s.1 ℓ u) ∂unifSeqMeasure) +
    (⨆ s : {L : ℕ // ℓ ≤ L}, ∫ u, |specificLoopKL _ (ren s.1 ℓ s.2 u) (stb s.1 ℓ u) -
      specificLoopKL _ (blk s.1 ℓ u) (stb s.1 ℓ u)| ∂unifSeqMeasure) +
    (⨆ s : {L : ℕ // ℓ ≤ L}, ∫ u, specificLoopKL _ (blk s.1 ℓ u) (stb s.1 ℓ u) ∂unifSeqMeasure)
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa only [err, add_zero] using ((h1et.add h2et).add h1lt).add h2lt
  have hstep : ∀ᶠ ℓ in atTop, ∀ L (hℓ : ℓ ≤ L), Integrable (fun u ↦ totalSpecificKL _
      (ren L ℓ hℓ u) (stb L ℓ u)) unifSeqMeasure ∧
      (∫ u, totalSpecificKL _ (ren L ℓ hℓ u) (stb L ℓ u) ∂unifSeqMeasure) ≤ err ℓ := by
    filter_upwards [h1ei, h1eb, h2ei, h2eb, h1li, h1lb, h2li, h2lb] with ℓ i1 b1 i2 b2 i3 b3 i4 b4
      L hℓ
    rcases integrable_and_integral_le_of_abs_sub (fun _ ↦ specificEdgeKL_nonneg _ _ _)
      (aesm_renorm_edge_kl hac hμ0 hA hβ hγ0 hγ1 hℓ hm hδ_pos η hsym hgNeq_nn hgNeq_meas gEq)
      (i1 L hℓ) (i2 L hℓ) with ⟨hei, hel⟩
    rcases integrable_and_integral_le_of_abs_sub (fun _ ↦ specificLoopKL_nonneg _ _ _)
      (aesm_renorm_loop_kl hac hμ0 hA hβ hγ0 hγ1 hℓ hm hδ_pos hη_nn hsym hgNeq_nn hgNeq_meas
        hgEq_nn hgEq_meas) (i3 L hℓ) (i4 L hℓ) with ⟨hli, hll⟩
    simp_rw [totalSpecificKL_def]
    exact ⟨hei.add hli, (integral_add hei hli).trans_le ((add_le_add (hel.trans (add_le_add
      (le_ciSup b1 ⟨L, hℓ⟩) (le_ciSup b2 ⟨L, hℓ⟩))) (hll.trans (add_le_add (le_ciSup b3 ⟨L, hℓ⟩)
      (le_ciSup b4 ⟨L, hℓ⟩)))).trans_eq (by dsimp only [err]; ring))⟩
  rcases uniform_iSup_of_bound (fun _ _ _ ↦ integral_nonneg fun _ ↦ totalSpecificKL_nonneg _ _ _)
    (hstep.mono fun ℓ h L hℓ ↦ (h L hℓ).2) herr with ⟨hbdd, htr⟩
  refine ⟨hstep.mono fun ℓ h L hℓ ↦ (h L hℓ).1, hbdd, htr,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal herr)
      (Filter.Eventually.of_forall fun _ ↦ bot_le) ?_⟩
  filter_upwards [hstep] with ℓ h; refine iSup₂_le fun L hℓ ↦ ?_
  have hae : ∀ᵐ u ∂unifSeqMeasure, totalSpecificKLENNReal (Fin (m ^ (L - ℓ))) (ren L ℓ hℓ u)
      (stb L ℓ u) = ENNReal.ofReal (totalSpecificKL _ (ren L ℓ hℓ u) (stb L ℓ u)) := by
    filter_upwards [ae_all_quantile_and_pos hac hμ0 hA hβ hγ0 hγ1 hm0 ℓ (m ^ (L - ℓ))] with u
      ⟨_, hp⟩
    dsimp only [stb, coupledStableProb]; simp_rw [funext (connProbOfIntensity_def _ _ _ _)]
    exact totalSpecificKLENNReal_eq_ofReal _ _ _ (fun _ he ↦ coe_expConnProb_mem_Ioo_of_pos
      (invPair_pos_of_ne hδ_pos hp he)) (fun I ↦ coe_expConnProb_mem_Ioo_of_pos
      (invPair_diag_pos hδ_pos hη_nn hp I))
  rw [lintegral_congr_ae hae, ← ofReal_integral_eq_lintegral_ofReal (h L hℓ).1
    (Filter.Eventually.of_forall fun _ ↦ totalSpecificKL_nonneg _ _ _)]
  exact ENNReal.ofReal_le_ofReal (h L hℓ).2

/-- **Repaired Theorem `thm2` (Averaged stable-law attractor, Section 1.4 L414–430)**: under
`(■)` with `A, B, C, KNeq, KEq ∈ (0, ∞)`, `μ ≪ volume`, `α < β`, and `HasPolyLowerTail μ κ`
(`κ > 0`), there exists a quantile coupling `(X(U), Y(U))` via an i.i.d. `UNIF[0, 1]` sequence
`U` such that the expected total specific relative entropy converges to `0` uniformly in `L ≥ ℓ`
in both `ℝ` and `ℝ≥0∞`. -/
theorem thm2 (m : ℕ) (hm : 2 ≤ m) (μ : Measure ℝ) [IsProbabilityMeasure μ] (hac : μ ≪ volume)
    (hμ0 : μ (Set.Iio 0) = 0) {A α β B C KNeq KEq κ : ℝ} (hA : 0 < A) (hα : 0 < α)
    (hαβ : α < β) (hB : 0 < B) (hC : 0 < C) (hKNeq : 0 < KNeq) (hKEq : 0 < KEq) (hκ : 0 < κ)
    (htail : HasPowerLawTail μ A α) (hlow : HasPolyLowerTail μ κ) (gNeq : ℝ → ℝ → ℝ)
    (hsym : ∀ x y, gNeq x y = gNeq y x) (hgNeq_nn : ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ gNeq x y)
    (hgNeq_meas : Measurable (Function.uncurry gNeq)) (gEq : ℝ → ℝ)
    (hgEq_nn : ∀ x, 0 ≤ x → 0 ≤ gEq x) (hgEq_meas : Measurable gEq)
    (h_edge_bd : ∀ x y, 0 ≤ x → 0 ≤ y → |gNeq x y - B * (x * y) ^ β| ≤ KNeq)
    (h_loop_bd : ∀ x, 0 ≤ x → |gEq x - C * x ^ β| ≤ KEq) :
    let γ : ℝ := α / β; let δ : ℝ := B * (A * Real.Gamma (1 - γ)) ^ (2 / γ)
    let η : ℝ := C * (A * Real.Gamma (1 - γ)) ^ (1 / γ)
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (U : ℕ → Ω → ℝ) (X : ∀ L : ℕ, (ℕ → ℝ) → Fin (m ^ L) → ℝ)
      (Y : ∀ L ℓ : ℕ, ℓ ≤ L → (ℕ → ℝ) → Fin (m ^ (L - ℓ)) → ℝ),
      (∀ k, AEMeasurable (U k) P) ∧ iIndepFun U P ∧ (∀ k, P.map (U k) = uniformMeasure 0 1) ∧
      (∀ L, Measurable (X L)) ∧ (∀ L ℓ hℓ, Measurable (Y L ℓ hℓ)) ∧
      (∀ L, P.map (fun ω ↦ X L (fun k ↦ U k ω)) = Measure.pi fun _ : Fin (m ^ L) ↦ μ) ∧
      (∀ L ℓ hℓ, P.map (fun ω ↦ Y L ℓ hℓ (fun k ↦ U k ω)) = Measure.pi fun _ : Fin (m ^ (L - ℓ)) ↦
        stdPosStableMeasure γ) ∧
      (∀ᶠ ℓ : ℕ in atTop, ∀ L (hℓ : ℓ ≤ L), Integrable (fun ω : Ω ↦ totalSpecificKL
        (Fin (m ^ (L - ℓ))) (renormConnProb (blockAgg m L ℓ hℓ hm) (fun x y ↦ ((m ^ ℓ : ℕ) : ℝ) ^
          (-(2 / γ)) * gNeq x y) (fun x y ↦ by simp only [hsym x y]) (fun x ↦ ((m ^ ℓ : ℕ) : ℝ) ^
          (-(1 / γ)) * gEq x) (X L (fun k ↦ U k ω))) (connProbOfIntensity (invEdgeIntensity δ)
          (invEdgeIntensity_symm δ) (invLoopIntensity η) (Y L ℓ hℓ (fun k ↦ U k ω)))) P) ∧
      (∀ᶠ ℓ : ℕ in atTop, BddAbove (Set.range fun s : {L : ℕ // ℓ ≤ L} ↦ ∫ ω : Ω, totalSpecificKL
        (Fin (m ^ (s.1 - ℓ))) (renormConnProb (blockAgg m s.1 ℓ s.2 hm) (fun x y ↦
          ((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / γ)) * gNeq x y) (fun x y ↦ by simp only [hsym x y])
          (fun x ↦ ((m ^ ℓ : ℕ) : ℝ) ^ (-(1 / γ)) * gEq x) (X s.1 (fun k ↦ U k ω)))
        (connProbOfIntensity (invEdgeIntensity δ) (invEdgeIntensity_symm δ)
          (invLoopIntensity η) (Y s.1 ℓ s.2 (fun k ↦ U k ω))) ∂P)) ∧
      Tendsto (fun ℓ : ℕ ↦ ⨆ s : {L : ℕ // ℓ ≤ L}, ∫ ω : Ω, totalSpecificKL (Fin (m ^ (s.1 - ℓ)))
        (renormConnProb (blockAgg m s.1 ℓ s.2 hm) (fun x y ↦ ((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / γ)) *
          gNeq x y) (fun x y ↦ by simp only [hsym x y]) (fun x ↦ ((m ^ ℓ : ℕ) : ℝ) ^
          (-(1 / γ)) * gEq x) (X s.1 (fun k ↦ U k ω))) (connProbOfIntensity (invEdgeIntensity δ)
          (invEdgeIntensity_symm δ) (invLoopIntensity η) (Y s.1 ℓ s.2 (fun k ↦ U k ω))) ∂P)
        atTop (𝓝 0) ∧
      Tendsto (fun ℓ : ℕ ↦ ⨆ (L : ℕ) (hℓ : ℓ ≤ L), ∫⁻ ω : Ω, totalSpecificKLENNReal
        (Fin (m ^ (L - ℓ))) (renormConnProb (blockAgg m L ℓ hℓ hm) (fun x y ↦ ((m ^ ℓ : ℕ) : ℝ) ^
          (-(2 / γ)) * gNeq x y) (fun x y ↦ by simp only [hsym x y]) (fun x ↦ ((m ^ ℓ : ℕ) : ℝ) ^
          (-(1 / γ)) * gEq x) (X L (fun k ↦ U k ω))) (connProbOfIntensity (invEdgeIntensity δ)
          (invEdgeIntensity_symm δ) (invLoopIntensity η) (Y L ℓ hℓ (fun k ↦ U k ω))) ∂P)
        atTop (𝓝 0) := by
  intro γ δ η
  rcases thm2_of_nonneg m hm μ hac hμ0 hA hα hαβ hB hC.le hKNeq.le hKEq.le hκ htail hlow gNeq
    hsym hgNeq_nn hgNeq_meas gEq hgEq_nn hgEq_meas h_edge_bd h_loop_bd with
    ⟨hXm, hYm, hXlaw, hYlaw, hint, hbdd, htr, hte⟩
  have hindep : iIndepFun (fun k (u : ℕ → ℝ) ↦ u k) unifSeqMeasure := by
    simpa [unifSeqMeasure_def] using
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ uniformMeasure 0 1) fun _ ↦ measurable_id
  exact ⟨ℕ → ℝ, inferInstance, unifSeqMeasure, inferInstance, fun k u ↦ u k,
    fun L u i ↦ coupledMicroWeights μ u i.val,
    fun _ ℓ _ u I ↦ coupledStableWeight μ A β γ m ℓ u I.val,
    fun k ↦ (measurable_pi_apply k).aemeasurable, hindep,
    fun k ↦ unifSeqMeasure_def ▸ Measure.infinitePi_map_eval _ k,
    hXm, hYm, hXlaw, hYlaw, hint, hbdd, htr, hte⟩

/-- **Non-vacuity Pareto witness for repaired `thm2`**: `paretoMeasure 1 (1 / 2)`
(`α = 1 / 2 < β = 1`, `A = 1`, `κ = 1` in `HasPolyLowerTail`, `B = C = KNeq = KEq = 1`,
`gNeq(x, y) = x * y`, `gEq(x) = x`) jointly satisfies every hypothesis of repaired `thm2`,
has infinite `β`-moment (`¬ Integrable (fun x ↦ x ^ β) μ`), and yields the full uniform
`ℝ`/`ℝ≥0∞` convergence conclusion for every `m ≥ 2`. -/
theorem thm2_pareto_witness :
    let μ : Measure ℝ := paretoMeasure 1 (1 / 2)
    let α : ℝ := 1 / 2; let β : ℝ := 1; let A : ℝ := 1; let B : ℝ := 1; let C : ℝ := 1
    let KNeq : ℝ := 1; let KEq : ℝ := 1; let κ : ℝ := 1
    let gNeq : ℝ → ℝ → ℝ := invEdgeIntensity 1; let gEq : ℝ → ℝ := invLoopIntensity 1
    let γ : ℝ := α / β; let δ : ℝ := B * (A * Real.Gamma (1 - γ)) ^ (2 / γ)
    let η : ℝ := C * (A * Real.Gamma (1 - γ)) ^ (1 / γ)
    IsProbabilityMeasure μ ∧ (μ ≪ volume) ∧ μ (Set.Iio 0) = 0 ∧
      0 < α ∧ α < β ∧ 0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < KNeq ∧ 0 < KEq ∧ 0 < κ ∧
      HasPowerLawTail μ A α ∧ HasPolyLowerTail μ κ ∧ ¬ Integrable (fun x : ℝ ↦ x ^ β) μ ∧
      (∀ x y, gNeq x y = gNeq y x) ∧ (∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ gNeq x y) ∧
      Measurable (Function.uncurry gNeq) ∧ (∀ x, 0 ≤ x → 0 ≤ gEq x) ∧ Measurable gEq ∧
      (∀ x y, 0 ≤ x → 0 ≤ y → |gNeq x y - B * (x * y) ^ β| ≤ KNeq) ∧
      (∀ x, 0 ≤ x → |gEq x - C * x ^ β| ≤ KEq) ∧
      ∀ (m : ℕ) (hm : 2 ≤ m),
        (∀ᶠ ℓ : ℕ in atTop, ∀ L (hℓ : ℓ ≤ L), Integrable (fun u ↦ totalSpecificKL
          (Fin (m ^ (L - ℓ))) (coupledRenormProb m L ℓ hℓ hm μ γ gNeq
            (fun x y ↦ by simp only [gNeq, invEdgeIntensity_symm]) gEq u)
          (coupledStableProb m L ℓ μ A β γ δ η u)) unifSeqMeasure) ∧
        (∀ᶠ ℓ : ℕ in atTop, BddAbove (Set.range fun s : {L : ℕ // ℓ ≤ L} ↦ ∫ u, totalSpecificKL
          (Fin (m ^ (s.1 - ℓ))) (coupledRenormProb m s.1 ℓ s.2 hm μ γ gNeq
            (fun x y ↦ by simp only [gNeq, invEdgeIntensity_symm]) gEq u)
          (coupledStableProb m s.1 ℓ μ A β γ δ η u) ∂unifSeqMeasure)) ∧
        Tendsto (fun ℓ : ℕ ↦ ⨆ s : {L : ℕ // ℓ ≤ L}, ∫ u, totalSpecificKL
          (Fin (m ^ (s.1 - ℓ))) (coupledRenormProb m s.1 ℓ s.2 hm μ γ gNeq
            (fun x y ↦ by simp only [gNeq, invEdgeIntensity_symm]) gEq u)
          (coupledStableProb m s.1 ℓ μ A β γ δ η u) ∂unifSeqMeasure) atTop (𝓝 0) ∧
        Tendsto (fun ℓ : ℕ ↦ ⨆ (L : ℕ) (hℓ : ℓ ≤ L), ∫⁻ u, totalSpecificKLENNReal
          (Fin (m ^ (L - ℓ))) (coupledRenormProb m L ℓ hℓ hm μ γ gNeq
            (fun x y ↦ by simp only [gNeq, invEdgeIntensity_symm]) gEq u)
          (coupledStableProb m L ℓ μ A β γ δ η u) ∂unifSeqMeasure) atTop (𝓝 0) := by
  intro μ α β A B C KNeq KEq κ gNeq gEq γ δ η
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_paretoMeasure (by norm_num) (by norm_num)
  have hac : μ ≪ volume := by
    dsimp only [μ]; rw [TauCeti.Probability.paretoMeasure_eq_withDensity_ofReal]
    exact withDensity_absolutelyContinuous volume _
  have hμ0 : μ (Set.Iio 0) = 0 := measure_eq_zero_iff_ae_notMem.mpr
    ((TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 (1 / 2)).mono fun _ hx hlt ↦ by
      linarith [Set.mem_Iio.mp hlt])
  have htail : HasPowerLawTail μ A α := by
    rw [hasPowerLawTail_def]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 < x := zero_lt_one.trans_le hx
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf]
    dsimp only [μ, α, A]
    rw [TauCeti.Probability.cdf_paretoMeasure_eq
      (by norm_num) (by norm_num) x, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx),
      sub_sub_cancel]; simp only [one_div]
    rw [Real.inv_rpow hx0.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hx0 _).ne']
  have hlow : HasPolyLowerTail μ κ := by
    rw [hasPolyLowerTail_def]; refine ⟨1 / 2, by norm_num, 1, by norm_num, fun x hx ↦ ?_⟩
    rw [measureReal_def, measure_eq_zero_iff_ae_notMem.mpr
      ((TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 (1 / 2)).mono fun _ hy hmem ↦ by
        linarith [hx.2, Set.mem_Iic.mp hmem]), ENNReal.toReal_zero]
    exact mul_nonneg zero_le_one (Real.rpow_nonneg hx.1.le _)
  have hgNeq_m : Measurable (Function.uncurry gNeq) := by
    rw [show Function.uncurry gNeq = fun p : ℝ × ℝ ↦ 1 * p.1 * p.2 from funext fun p ↦
      invEdgeIntensity_def 1 p.1 p.2]; fun_prop
  have hgEq_m : Measurable gEq := by
    rw [show gEq = fun x : ℝ ↦ 1 * x from funext (invLoopIntensity_def 1)]; fun_prop
  have hgNeq_nn : ∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ gNeq x y :=
    fun _ _ hx hy ↦ invEdgeIntensity_nonneg zero_le_one hx hy
  have hgEq_nn : ∀ x, 0 ≤ x → 0 ≤ gEq x := fun _ hx ↦ invLoopIntensity_nonneg zero_le_one hx
  have hedge : ∀ x y, 0 ≤ x → 0 ≤ y → |gNeq x y - B * (x * y) ^ β| ≤ KNeq := fun _ _ _ _ ↦ by
    simp [gNeq, B, β, KNeq, invEdgeIntensity_def]
  have hloop : ∀ x, 0 ≤ x → |gEq x - C * x ^ β| ≤ KEq := fun _ _ ↦ by
    simp [gEq, C, β, KEq, invLoopIntensity_def]
  refine ⟨hprob, hac, hμ0, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    htail, hlow, (by dsimp only [μ, β]; rw [TauCeti.Probability.integrable_rpow_paretoMeasure_iff
      (by norm_num) (by norm_num)]; norm_num), invEdgeIntensity_symm 1, hgNeq_nn, hgNeq_m,
    hgEq_nn, hgEq_m, hedge, hloop, fun m hm ↦ (thm2_of_nonneg m hm μ hac hμ0 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) htail hlow gNeq (invEdgeIntensity_symm 1) hgNeq_nn hgNeq_m gEq hgEq_nn hgEq_m
    hedge hloop).2.2.2.2⟩

end HeavyTailedTheorem
end Papers.arxiv_2607_12459
