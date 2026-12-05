module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Hu, Chao Sun, Chen Bo, Jianzheng Wang,
   Zheming Wang, "Random Reshuffling-Based Distributed Nash Equilibrium Seeking",
   arXiv:2604.02858 (v2), https://arxiv.org/abs/2604.02858v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02858.NetworkDisagreement
public import Papers.arxiv_2604_02858.NetworkMatrix
public import Papers.arxiv_2604_02858.ProbabilisticFiltration
public import Papers.arxiv_2604_02858.ProblemSetup

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Partial-Information Consensus Error and One-Epoch Decision Bounds

Formalizes Lemma 2, finite-history measurability and
disintegration on `CanonProbSpace n m`, and the one-epoch decision-error recursion and contraction
(Appendix C) for Algorithm 1 in `arXiv:2604.02858v2` (`autosam1.tex`, Sections 3.2–3.3 and
Appendices B–C) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2604_02858

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped Matrix

/-! ### Lemma 2 Constants and Algebraic Identities -/
section ConsensusConstants

/-- Inner consensus contraction factor $s = (1 + q^2) / 2$. -/
noncomputable def consensusS (q : ℝ) : ℝ := (1 + q ^ 2) / 2
theorem consensusS_def : consensusS = fun q : ℝ ↦ (1 + q ^ 2) / 2 := by rfl
@[simp, grind =] theorem consensusS_apply (q : ℝ) : consensusS q = (1 + q ^ 2) / 2 := by rfl
theorem consensusS_mem_Ico {q : ℝ} (hq_nn : 0 ≤ q) (hq_lt : q < 1) :
    consensusS q ∈ Set.Ico (1 / 2) 1 := by
  rw [consensusS_apply]; have : 0 ≤ q ^ 2 := sq_nonneg q; have : q ^ 2 < 1 := by nlinarith
  exact ⟨by linarith, by linarith⟩

/-- Inner consensus additive constant $c_Y = \frac{1 + q^2}{1 - q^2} n M_Y^2$. -/
noncomputable def consensusCY (n : ℕ) (q M_Y : ℝ) : ℝ :=
  ((1 + q ^ 2) / (1 - q ^ 2)) * (n : ℝ) * M_Y ^ 2
theorem consensusCY_def : consensusCY = fun (n : ℕ) (q M_Y : ℝ) ↦
    ((1 + q ^ 2) / (1 - q ^ 2)) * (n : ℝ) * M_Y ^ 2 := by rfl
@[simp, grind =] theorem consensusCY_apply (n : ℕ) (q M_Y : ℝ) :
    consensusCY n q M_Y = ((1 + q ^ 2) / (1 - q ^ 2)) * (n : ℝ) * M_Y ^ 2 := by rfl
theorem consensusCY_nonneg (n : ℕ) {q : ℝ} (hq_nn : 0 ≤ q) (hq_lt : q < 1) (M_Y : ℝ) :
    0 ≤ consensusCY n q M_Y := by
  rw [consensusCY_apply]; have : 0 < 1 - q ^ 2 := by nlinarith
  positivity

/-- Geometric partial sum $S_m = (1 - s^m) / (1 - s)$. -/
noncomputable def consensusSm (m : ℕ) (s : ℝ) : ℝ := (1 - s ^ m) / (1 - s)
theorem consensusSm_def : consensusSm = fun (m : ℕ) (s : ℝ) ↦ (1 - s ^ m) / (1 - s) := by rfl
@[simp, grind =] theorem consensusSm_apply (m : ℕ) (s : ℝ) :
    consensusSm m s = (1 - s ^ m) / (1 - s) := by rfl
theorem consensusSm_eq_sum_range (m : ℕ) {s : ℝ} (hs : s ≠ 1) :
    consensusSm m s = ∑ r ∈ Finset.range m, s ^ r := by
  rw [consensusSm_apply, geom_sum_eq hs, ← neg_div_neg_eq (1 - s ^ m) (1 - s)]; simp only [neg_sub]
theorem consensusSm_nonneg (m : ℕ) {s : ℝ} (hs_nn : 0 ≤ s) (hs_lt : s < 1) :
    0 ≤ consensusSm m s := by
  rw [consensusSm_eq_sum_range m hs_lt.ne]; exact Finset.sum_nonneg fun _ _ ↦ pow_nonneg hs_nn _

/-- Double inner geometric sum $T_m = \sum_{\ell=0}^{m-1} \sum_{r=0}^{\ell-1} s^r$. -/
def consensusTm (m : ℕ) (s : ℝ) : ℝ := ∑ ℓ ∈ Finset.range m, ∑ r ∈ Finset.range ℓ, s ^ r
theorem consensusTm_def : consensusTm = fun (m : ℕ) (s : ℝ) ↦
    ∑ ℓ ∈ Finset.range m, ∑ r ∈ Finset.range ℓ, s ^ r := by rfl
@[simp, grind =] theorem consensusTm_apply (m : ℕ) (s : ℝ) :
    consensusTm m s = ∑ ℓ ∈ Finset.range m, ∑ r ∈ Finset.range ℓ, s ^ r := by rfl
theorem consensusTm_eq_div (m : ℕ) {s : ℝ} (hs : s ≠ 1) :
    consensusTm m s = ((m : ℝ) - consensusSm m s) / (1 - s) := by
  calc consensusTm m s
      = ∑ ℓ ∈ Finset.range m, (1 - s ^ ℓ) / (1 - s) := by
        rw [consensusTm_apply]
        exact Finset.sum_congr rfl fun ℓ _ ↦ (consensusSm_eq_sum_range ℓ hs).symm
    _ = (∑ ℓ ∈ Finset.range m, (1 - s ^ ℓ)) / (1 - s) := (Finset.sum_div _ _ _).symm
    _ = ((m : ℝ) - consensusSm m s) / (1 - s) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
          ← consensusSm_eq_sum_range m hs]
theorem consensusTm_nonneg (m : ℕ) {s : ℝ} (hs_nn : 0 ≤ s) : 0 ≤ consensusTm m s := by
  rw [consensusTm_apply]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg hs_nn _

/-- Epoch consensus contraction factor $r_Y = (1 + s^m) / 2$. -/
noncomputable def consensusRY (m : ℕ) (s : ℝ) : ℝ := (1 + s ^ m) / 2
theorem consensusRY_def : consensusRY = fun (m : ℕ) (s : ℝ) ↦ (1 + s ^ m) / 2 := by rfl
@[simp, grind =] theorem consensusRY_apply (m : ℕ) (s : ℝ) :
    consensusRY m s = (1 + s ^ m) / 2 := by rfl
theorem consensusRY_pos (m : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 < consensusRY m s := by
  rw [consensusRY_apply]; positivity
theorem consensusRY_lt_one {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (hs_nn : 0 ≤ s) (hs_lt : s < 1) :
    consensusRY m s < 1 := by
  rw [consensusRY_apply]; linarith [pow_lt_one₀ hs_nn hs_lt (Nat.one_le_iff_ne_zero.mp hm)]

/-- Epoch consensus additive constant $D_Y$. -/
noncomputable def consensusDY (n m : ℕ) (s c_Y M_Y : ℝ) : ℝ :=
  ((1 + s ^ m) / (2 * s ^ m)) * c_Y * consensusSm m s +
    ((1 + s ^ m) / (1 - s ^ m)) * (n : ℝ) * (m : ℝ) ^ 2 * M_Y ^ 2
theorem consensusDY_def : consensusDY = fun (n m : ℕ) (s c_Y M_Y : ℝ) ↦
    ((1 + s ^ m) / (2 * s ^ m)) * c_Y * consensusSm m s +
      ((1 + s ^ m) / (1 - s ^ m)) * (n : ℝ) * (m : ℝ) ^ 2 * M_Y ^ 2 := by rfl
@[simp, grind =] theorem consensusDY_apply (n m : ℕ) (s c_Y M_Y : ℝ) :
    consensusDY n m s c_Y M_Y = ((1 + s ^ m) / (2 * s ^ m)) * c_Y * consensusSm m s +
      ((1 + s ^ m) / (1 - s ^ m)) * (n : ℝ) * (m : ℝ) ^ 2 * M_Y ^ 2 := by rfl
theorem consensusDY_nonneg (n m : ℕ) {s c_Y : ℝ} (hs_nn : 0 ≤ s) (hs_lt : s < 1)
    (hcY : 0 ≤ c_Y) (M_Y : ℝ) : 0 ≤ consensusDY n m s c_Y M_Y := by
  rw [consensusDY_apply]
  have h1 : 0 ≤ (1 + s ^ m) / (2 * s ^ m) := div_nonneg (by positivity) (by positivity)
  have h2 : 0 ≤ consensusSm m s := consensusSm_nonneg m hs_nn hs_lt
  have h3 : 0 ≤ (1 + s ^ m) / (1 - s ^ m) :=
    div_nonneg (by positivity) (sub_nonneg.mpr (pow_le_one₀ hs_nn hs_lt.le))
  positivity

end ConsensusConstants

/-! ### Lemma 2 Deterministic Inner and Epoch Consensus Bounds -/
section DeterministicConsensus

private lemma norm_add_sq_le_young {E : Type*} [SeminormedAddCommGroup E] {θ : ℝ}
    (hθ : 0 < θ) (a b : E) : ‖a + b‖ ^ 2 ≤ (1 + θ) * ‖a‖ ^ 2 + (1 + θ⁻¹) * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  have h2 : 0 ≤ θ⁻¹ * (θ * ‖a‖ - ‖b‖) ^ 2 := by positivity
  have h3 : θ⁻¹ * (θ * ‖a‖ - ‖b‖) ^ 2 = (1 + θ) * ‖a‖ ^ 2 + (1 + θ⁻¹) * ‖b‖ ^ 2 -
      (‖a‖ + ‖b‖) ^ 2 := by have := hθ.ne'; field_simp; ring
  linarith

private lemma norm_sub_sq_le_young {E : Type*} [SeminormedAddCommGroup E] {θ : ℝ}
    (hθ : 0 < θ) (a b : E) : ‖a - b‖ ^ 2 ≤ (1 + θ) * ‖a‖ ^ 2 + (1 + θ⁻¹) * ‖b‖ ^ 2 := by
  simpa only [sub_eq_add_neg, norm_neg] using norm_add_sq_le_young hθ a (-b)

/-- One-step squared disagreement recursion within the inner loop of Algorithm 1. -/
theorem partialInfo_inner_disagreement_sq_step {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {Ω : Fin n → Set ℝ} {f : Fin n → Fin m → (Fin n → ℝ) → ℝ} {R Y L_x L_y G_R : ℝ}
    (hLy : 0 ≤ L_y)
    (hG : ∀ q : Fin n → Fin m, ∀ x ∈ localActionSet Ω R, ‖compPseudoGrad f q x‖ ≤ G_R)
    (hlip_y : ∀ q : Fin n → Fin m, ∀ y₁ ∈ localEstSet Ω R Y, ∀ y₂ ∈ localEstSet Ω R Y,
      ‖estPseudoGrad (partialGrad f) q y₁ - estPseudoGrad (partialGrad f) q y₂‖ ≤
        L_y * ‖y₁ - y₂‖)
    (π : Fin n → Equiv.Perm (Fin m)) {α_k w_k q : ℝ} (hq_nn : 0 ≤ q) (hq_lt : q < 1)
    (hcontr : ∀ v : EuclideanSpace ℝ (Fin n × Fin n),
      ‖v - w_k • WithLp.toLp 2 (networkMatrix A *ᵥ WithLp.ofLp v)‖ ≤ q * ‖v‖)
    (x_k : EuclideanSpace ℝ (Fin n)) (y_k : EuclideanSpace ℝ (Fin n × Fin n))
    {ℓ : ℕ} (hℓ : ℓ < m)
    (hx_l : (partialInfoInnerFold A (partialGrad f) π α_k w_k (x_k, y_k) ℓ).1 ∈
      localActionSet Ω R)
    (hdis_l : ‖disagreement (partialInfoInnerFold A (partialGrad f) π α_k w_k (x_k, y_k) ℓ).2
      (partialInfoInnerFold A (partialGrad f) π α_k w_k (x_k, y_k) ℓ).1‖ ≤ Y) :
    let M_Y := G_R + max L_x L_y * Y
    let fold := partialInfoInnerFold A (partialGrad f) π α_k w_k (x_k, y_k)
    ‖disagreement (fold (ℓ + 1)).2 (fold (ℓ + 1)).1‖ ^ 2 ≤
      consensusS q * ‖disagreement (fold ℓ).2 (fold ℓ).1‖ ^ 2 +
        consensusCY n q M_Y * α_k ^ 2 := by
  intro M_Y fold
  let qSel : Fin n → Fin m := fun i ↦ π i ⟨ℓ, hℓ⟩
  let g_l := estPseudoGrad (partialGrad f) qSel (fold ℓ).2
  have hg_l : ‖g_l‖ ≤ M_Y := estPseudoGrad_norm_le_of_local hLy hG hlip_y qSel hx_l hdis_l
  have hfold_succ : fold (ℓ + 1) =
      partialInfoInnerStep A (partialGrad f) qSel α_k w_k ((fold ℓ).1, (fold ℓ).2) := by
    simp [fold, partialInfoInnerFold_succ, hℓ, qSel]
  rw [hfold_succ, disagreement_partialInfoInnerStep_eq]
  set v := disagreement (fold ℓ).2 (fold ℓ).1
  set a := v - w_k • WithLp.toLp 2 (networkMatrix A *ᵥ WithLp.ofLp v); set b := α_k • onesKron g_l
  have hb_sq : ‖b‖ ^ 2 ≤ (n : ℝ) * M_Y ^ 2 * α_k ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_onesKron_sq]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hg_l 2) (Nat.cast_nonneg n)) (sq_nonneg α_k)).trans_eq
      (by ring)
  rcases eq_or_lt_of_le hq_nn with rfl | hq_pos
  · have ha0 : a = 0 := norm_eq_zero.mp (le_antisymm (by simpa using hcontr v) (norm_nonneg a))
    rw [ha0, zero_add, consensusS_apply, consensusCY_apply]
    have hnn : 0 ≤ ((1 + (0 : ℝ) ^ 2) / 2) * ‖v‖ ^ 2 := by positivity
    linarith [hb_sq, show ((1 + (0 : ℝ) ^ 2) / (1 - (0 : ℝ) ^ 2)) * (n : ℝ) * M_Y ^ 2 * α_k ^ 2 =
      (n : ℝ) * M_Y ^ 2 * α_k ^ 2 by ring]
  · set θ := (1 - q ^ 2) / (2 * q ^ 2); have h1q : 0 < 1 - q ^ 2 := by nlinarith
    have hθ : 0 < θ := div_pos h1q (by positivity)
    have hyoung := norm_add_sq_le_young hθ a b
    have ha_sq : ‖a‖ ^ 2 ≤ q ^ 2 * ‖v‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (hcontr v) 2).trans_eq (by ring)
    have hq_ne : q ≠ 0 := hq_pos.ne'; have h1q_ne : 1 - q ^ 2 ≠ 0 := h1q.ne'
    have hs_id : (1 + θ) * q ^ 2 = consensusS q := by
      dsimp only [θ]; rw [consensusS_apply]; field_simp; ring
    have hc_id : 1 + θ⁻¹ = (1 + q ^ 2) / (1 - q ^ 2) := by dsimp only [θ]; field_simp; ring
    have h1 : (1 + θ) * ‖a‖ ^ 2 ≤ consensusS q * ‖v‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left ha_sq (by linarith : 0 ≤ 1 + θ)).trans_eq
        (by rw [← hs_id]; ring)
    have h2 : (1 + θ⁻¹) * ‖b‖ ^ 2 ≤ consensusCY n q M_Y * α_k ^ 2 :=
      (mul_le_mul_of_nonneg_left hb_sq (by positivity)).trans_eq
        (by rw [consensusCY_apply, ← hc_id]; ring)
    linarith

section BoundedConsensusHelpers
variable {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {Ω : Fin n → Set ℝ}
  (hne : ∀ i, (Ω i).Nonempty) (hcomp : ∀ i, IsCompact (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
  {f : Fin n → Fin m → (Fin n → ℝ) → ℝ} {R Y L_x L_y G_R : ℝ}
  (hR : 0 ≤ R) (hG_nn : 0 ≤ G_R) (hLy : 0 ≤ L_y)
  (hG : ∀ q : Fin n → Fin m, ∀ x ∈ localActionSet Ω R, ‖compPseudoGrad f q x‖ ≤ G_R)
  (hlip_y : ∀ q : Fin n → Fin m, ∀ y₁ ∈ localEstSet Ω R Y, ∀ y₂ ∈ localEstSet Ω R Y,
    ‖estPseudoGrad (partialGrad f) q y₁ - estPseudoGrad (partialGrad f) q y₂‖ ≤ L_y * ‖y₁ - y₂‖)
  (π : Fin n → Equiv.Perm (Fin m)) {α_k w_k q : ℝ} (hα_nn : 0 ≤ α_k) (hq_nn : 0 ≤ q)
  (hq_lt : q < 1) (hα_le : α_k ≤ alphaBarY R Y n m q (G_R + max L_x L_y * Y))
  (hcontr : ∀ v : EuclideanSpace ℝ (Fin n × Fin n),
    ‖v - w_k • WithLp.toLp 2 (networkMatrix A *ᵥ WithLp.ofLp v)‖ ≤ q * ‖v‖)
  {x_k : EuclideanSpace ℝ (Fin n)} {y_k : EuclideanSpace ℝ (Fin n × Fin n)}
  (hx_mem : x_k ∈ jointActionSet Ω) (hy_dis : ‖disagreement y_k x_k‖ ≤ Y)
include hne hcomp hconv hR hG_nn hLy hG hlip_y hα_nn hq_nn hq_lt hα_le hcontr hx_mem hy_dis

/-- Unrolled inner squared disagreement bound across steps `ℓ ≤ m` (`\eqref{10}`). -/
theorem partialInfo_inner_disagreement_sq_unroll {ℓ : ℕ} (hℓ : ℓ ≤ m) :
    let M_Y := G_R + max L_x L_y * Y; let s := consensusS q; let c_Y := consensusCY n q M_Y
    let fold := partialInfoInnerFold A (partialGrad f) π α_k w_k (x_k, y_k)
    ‖disagreement (fold ℓ).2 (fold ℓ).1‖ ^ 2 ≤
      s ^ ℓ * ‖disagreement y_k x_k‖ ^ 2 + c_Y * α_k ^ 2 * ∑ r ∈ Finset.range ℓ, s ^ r := by
  intro M_Y s c_Y fold
  have hbound := (partialInfoEpoch_inner_boundedness hne hcomp hconv hR hG_nn hLy hG hlip_y
    π α_k w_k q hα_nn hq_nn hq_lt hα_le hcontr x_k y_k hx_mem hy_dis).1
  have hs_nn : 0 ≤ s := by linarith [(consensusS_mem_Ico hq_nn hq_lt).1]
  induction ℓ with
  | zero => simp [fold]
  | succ ℓ ih =>
    have hℓ_lt : ℓ < m := hℓ
    have hstep := partialInfo_inner_disagreement_sq_step (L_x := L_x) hLy hG hlip_y π hq_nn hq_lt
      hcontr x_k y_k hℓ_lt (hbound ℓ hℓ_lt.le).1 (hbound ℓ hℓ_lt.le).2.1
    have hmul := mul_le_mul_of_nonneg_left (ih hℓ_lt.le) hs_nn
    have hsum : s * ∑ r ∈ Finset.range ℓ, s ^ r + 1 = ∑ r ∈ Finset.range (ℓ + 1), s ^ r := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum,
        Finset.sum_congr rfl fun r _ ↦ (pow_succ' s r).symm]
    calc ‖disagreement (fold (ℓ + 1)).2 (fold (ℓ + 1)).1‖ ^ 2
        ≤ s * ‖disagreement (fold ℓ).2 (fold ℓ).1‖ ^ 2 + c_Y * α_k ^ 2 := hstep
      _ ≤ s * (s ^ ℓ * ‖disagreement y_k x_k‖ ^ 2 + c_Y * α_k ^ 2 * ∑ r ∈ Finset.range ℓ, s ^ r)
          + c_Y * α_k ^ 2 := add_le_add hmul le_rfl
      _ = s ^ (ℓ + 1) * ‖disagreement y_k x_k‖ ^ 2 +
            c_Y * α_k ^ 2 * ∑ r ∈ Finset.range (ℓ + 1), s ^ r := by rw [← hsum, pow_succ']; ring

/-- Inner-loop summed squared disagreement bound (`\eqref{eq:inner_consensus_sum}`). -/
theorem partialInfo_inner_disagreement_sum_le :
    let M_Y := G_R + max L_x L_y * Y; let s := consensusS q
    let c_Y := consensusCY n q M_Y; let S_m := consensusSm m s
    let fold := partialInfoInnerFold A (partialGrad f) π α_k w_k (x_k, y_k)
    ∑ ℓ ∈ Finset.range m, ‖disagreement (fold ℓ).2 (fold ℓ).1‖ ^ 2 ≤
      S_m * ‖disagreement y_k x_k‖ ^ 2 + c_Y * (((m : ℝ) - S_m) / (1 - s)) * α_k ^ 2 := by
  intro M_Y s c_Y S_m fold
  have hs_ne : s ≠ 1 := (consensusS_mem_Ico hq_nn hq_lt).2.ne
  calc ∑ ℓ ∈ Finset.range m, ‖disagreement (fold ℓ).2 (fold ℓ).1‖ ^ 2
      ≤ ∑ ℓ ∈ Finset.range m, (s ^ ℓ * ‖disagreement y_k x_k‖ ^ 2 +
          c_Y * α_k ^ 2 * ∑ r ∈ Finset.range ℓ, s ^ r) :=
        Finset.sum_le_sum fun ℓ hℓ ↦ partialInfo_inner_disagreement_sq_unroll hne hcomp hconv hR
          hG_nn hLy hG hlip_y π hα_nn hq_nn hq_lt hα_le hcontr hx_mem hy_dis
          (Finset.mem_range.mp hℓ).le
    _ = (∑ ℓ ∈ Finset.range m, s ^ ℓ) * ‖disagreement y_k x_k‖ ^ 2 +
          c_Y * consensusTm m s * α_k ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, consensusTm_apply]; ring
    _ = S_m * ‖disagreement y_k x_k‖ ^ 2 + c_Y * (((m : ℝ) - S_m) / (1 - s)) * α_k ^ 2 := by
        rw [← consensusSm_eq_sum_range m hs_ne, consensusTm_eq_div m hs_ne]

/-- Deterministic one-epoch squared disagreement bound at epoch boundary. -/
theorem partialInfo_epoch_disagreement_sq_le (hm : 1 ≤ m) :
    let M_Y := G_R + max L_x L_y * Y; let s := consensusS q; let c_Y := consensusCY n q M_Y
    let r_Y := consensusRY m s; let D_Y := consensusDY n m s c_Y M_Y
    let next := partialInfoEpoch A Ω hne hcomp hconv (partialGrad f) π α_k w_k (x_k, y_k)
    ‖disagreement next.2 next.1‖ ^ 2 ≤ r_Y * ‖disagreement y_k x_k‖ ^ 2 + D_Y * α_k ^ 2 := by
  intro M_Y s c_Y r_Y D_Y next
  let fold := partialInfoInnerFold A (partialGrad f) π α_k w_k (x_k, y_k)
  have hinner := (partialInfoEpoch_inner_boundedness hne hcomp hconv hR hG_nn hLy hG hlip_y
    π α_k w_k q hα_nn hq_nn hq_lt hα_le hcontr x_k y_k hx_mem hy_dis).1
  have hnext_eq : next = (projJoint Ω hne hcomp hconv (fold m).1, (fold m).2) := by
    simp only [next, partialInfoEpoch_def, fold, ← partialInfoInnerFold_m_eq_foldl]
  have hsplit : disagreement next.2 next.1 =
      disagreement (fold m).2 (fold m).1 + onesKron ((fold m).1 - next.1) := by
    rw [hnext_eq]; dsimp only; rw [disagreement_def, disagreement_def, ← onesKron_sub]; abel
  have hproj_sq : ‖onesKron ((fold m).1 - next.1)‖ ^ 2 ≤
      (n : ℝ) * (m : ℝ) ^ 2 * M_Y ^ 2 * α_k ^ 2 := by
    rw [norm_onesKron_sq]
    have hproj := (norm_sub_projJoint_le hne hcomp hconv (fold m).1 hx_mem).trans
      (hinner m le_rfl).2.2
    have hproj' : ‖(fold m).1 - next.1‖ ≤ α_k * (m : ℝ) * M_Y := by
      rw [congrArg Prod.fst hnext_eq]; exact hproj
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hproj' 2
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; nlinarith
  have hs_ico := consensusS_mem_Ico hq_nn hq_lt; have hs_pos : 0 < s := by linarith [hs_ico.1]
  have hsm_pos : 0 < s ^ m := pow_pos hs_pos m
  have h1sm_pos : 0 < 1 - s ^ m := sub_pos.mpr (pow_lt_one₀ hs_pos.le hs_ico.2 (by omega))
  set γ := (1 - s ^ m) / (2 * s ^ m)
  have hyoung := hsplit ▸ norm_add_sq_le_young (div_pos h1sm_pos (by positivity) : 0 < γ)
    (disagreement (fold m).2 (fold m).1) (onesKron ((fold m).1 - next.1))
  have hunroll := partialInfo_inner_disagreement_sq_unroll hne hcomp hconv hR hG_nn hLy hG hlip_y
    π hα_nn hq_nn hq_lt hα_le hcontr hx_mem hy_dis le_rfl (ℓ := m)
  dsimp only at hunroll; rw [← consensusSm_eq_sum_range m hs_ico.2.ne] at hunroll
  have hsm_ne : s ^ m ≠ 0 := hsm_pos.ne'; have h1sm_ne : 1 - s ^ m ≠ 0 := h1sm_pos.ne'
  have hr_id : (1 + γ) * s ^ m = r_Y := by
    dsimp only [γ, r_Y]; rw [consensusRY_apply]; field_simp; ring
  have h1γ_eq : 1 + γ = (1 + s ^ m) / (2 * s ^ m) := by dsimp only [γ]; field_simp; ring
  have h1γi_eq : 1 + γ⁻¹ = (1 + s ^ m) / (1 - s ^ m) := by dsimp only [γ]; field_simp; ring
  have hc1 := mul_le_mul_of_nonneg_left hunroll
    (by linarith [div_pos h1sm_pos (by positivity : 0 < 2 * s ^ m)] : 0 ≤ 1 + γ)
  have hc2 := mul_le_mul_of_nonneg_left hproj_sq (by positivity : 0 ≤ 1 + γ⁻¹)
  calc ‖disagreement next.2 next.1‖ ^ 2
      ≤ (1 + γ) * (s ^ m * ‖disagreement y_k x_k‖ ^ 2 + c_Y * α_k ^ 2 * consensusSm m s) +
          (1 + γ⁻¹) * ((n : ℝ) * (m : ℝ) ^ 2 * M_Y ^ 2 * α_k ^ 2) := by linarith
    _ = r_Y * ‖disagreement y_k x_k‖ ^ 2 + D_Y * α_k ^ 2 := by
        dsimp only [D_Y]; rw [← hr_id, consensusDY_apply, ← h1γ_eq, ← h1γi_eq]; ring

end BoundedConsensusHelpers
end DeterministicConsensus

/-! ### Finite-History Measurability, Integrability, and Disintegration -/
section FiniteHistoryMeasurability

private lemma measurable_canonPrefix (n m k : ℕ) :
    Measurable[epochFiltration (canonEpochPerm n m) (measurable_canonEpochPerm n m) k]
      (fun ω : CanonProbSpace n m ↦ fun j : Fin k ↦ canonEpochPerm n m j.val ω) :=
  (@measurable_pi_iff (CanonProbSpace n m) (Fin k) (fun _ ↦ Fin n → Equiv.Perm (Fin m))
    (epochFiltration (canonEpochPerm n m) (measurable_canonEpochPerm n m) k) _).mpr
    fun j ↦ measurable_epochFiltration_of_lt (measurable_canonEpochPerm n m) j.isLt

private lemma measurable_finite_discrete {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (F : α → β) : Measurable F :=
  fun s _ ↦ (Set.toFinite (F ⁻¹' s)).measurableSet

private lemma integrable_canonPrefix_comp {n m k : ℕ}
    (F : (Fin k → (Fin n → Equiv.Perm (Fin m))) → ℝ) :
    MeasureTheory.Integrable
      (fun ω : CanonProbSpace n m ↦ F (fun j : Fin k ↦ canonEpochPerm n m j.val ω))
      (canonProbMeasure n m) := by
  let ℱ := epochFiltration (canonEpochPerm n m) (measurable_canonEpochPerm n m)
  have hmeas : Measurable (fun ω : CanonProbSpace n m ↦
      F (fun j : Fin k ↦ canonEpochPerm n m j.val ω)) :=
    ((measurable_finite_discrete F).comp (measurable_canonPrefix n m k)).mono (ℱ.le k) le_rfl
  refine integrable_of_aestronglyMeasurable_bdd hmeas.aestronglyMeasurable
    (B := ∑ hist : Fin k → (Fin n → Equiv.Perm (Fin m)), |F hist|) fun ω ↦
    Finset.single_le_sum (f := fun hist ↦ |F hist|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)

private lemma integral_canonPrefix_comp_succ {n m k : ℕ}
    (Φ : (Fin k → (Fin n → Equiv.Perm (Fin m))) → (Fin n → Equiv.Perm (Fin m)) → ℝ) :
    ∫ ω : CanonProbSpace n m,
        Φ (fun j : Fin k ↦ canonEpochPerm n m j.val ω) (canonEpochPerm n m k ω)
        ∂canonProbMeasure n m =
      ∫ ω : CanonProbSpace n m,
        ∫ π, Φ (fun j : Fin k ↦ canonEpochPerm n m j.val ω) π ∂playerPermMeasure n m
        ∂canonProbMeasure n m := by
  refine integral_canonEpochPerm_comp k (measurable_canonPrefix n m k) Φ
    (fun π ↦ measurable_finite_discrete fun hist ↦ Φ hist π)
    ⟨∑ hist : Fin k → (Fin n → Equiv.Perm (Fin m)), ∑ π : Fin n → Equiv.Perm (Fin m),
      |Φ hist π|, fun hist π ↦ (Finset.single_le_sum (f := fun π' ↦ |Φ hist π'|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ π)).trans (Finset.single_le_sum
        (f := fun h' ↦ ∑ π' : Fin n → Equiv.Perm (Fin m), |Φ h' π'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ hist))⟩

section PrefixIterApi
variable {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Fin n → Set ℝ)
  (hne : ∀ i, (Ω i).Nonempty) (hcomp : ∀ i, IsCompact (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
  (g : Fin n → Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (α w : ℕ → ℝ)
  (state₀ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n × Fin n))

/-- Finite-prefix factorization of `partialInfoIterates` through the first `k` epoch perms. -/
noncomputable def partialInfoIteratesPrefix :
    ∀ k : ℕ, (Fin k → (Fin n → Equiv.Perm (Fin m))) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n × Fin n) :=
  Nat.rec (motive := fun k ↦ (Fin k → (Fin n → Equiv.Perm (Fin m))) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n × Fin n))
    (fun _ ↦ state₀) (fun k ih hist ↦ partialInfoEpoch A Ω hne hcomp hconv g
      (hist ⟨k, Nat.lt_succ_self k⟩) (α k) (w k) (ih fun j ↦ hist j.castSucc))

theorem partialInfoIteratesPrefix_def :
    partialInfoIteratesPrefix A Ω hne hcomp hconv g α w state₀ =
      Nat.rec (motive := fun k ↦ (Fin k → (Fin n → Equiv.Perm (Fin m))) →
          EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n × Fin n))
        (fun _ ↦ state₀) (fun k ih hist ↦ partialInfoEpoch A Ω hne hcomp hconv g
          (hist ⟨k, Nat.lt_succ_self k⟩) (α k) (w k) (ih fun j ↦ hist j.castSucc)) := by rfl

@[simp, grind =] theorem partialInfoIteratesPrefix_zero
    (hist : Fin 0 → (Fin n → Equiv.Perm (Fin m))) :
    partialInfoIteratesPrefix A Ω hne hcomp hconv g α w state₀ 0 hist = state₀ := by rfl

@[simp, grind =] theorem partialInfoIteratesPrefix_succ (k : ℕ)
    (hist : Fin (k + 1) → (Fin n → Equiv.Perm (Fin m))) :
    partialInfoIteratesPrefix A Ω hne hcomp hconv g α w state₀ (k + 1) hist =
      partialInfoEpoch A Ω hne hcomp hconv g (hist ⟨k, Nat.lt_succ_self k⟩) (α k) (w k)
        (partialInfoIteratesPrefix A Ω hne hcomp hconv g α w state₀ k
          fun j ↦ hist j.castSucc) := by rfl

theorem partialInfoIteratesPrefix_eq_iterates (ξ : ℕ → Fin n → Equiv.Perm (Fin m)) (k : ℕ) :
    partialInfoIteratesPrefix A Ω hne hcomp hconv g α w state₀ k (fun j : Fin k ↦ ξ j.val) =
      partialInfoIterates A Ω hne hcomp hconv g ξ α w state₀ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [partialInfoIteratesPrefix_succ, partialInfoIterates_succ, ← ih]; rfl

private lemma partialInfoIteratesPrefix_canon_eq (k : ℕ) (ω : CanonProbSpace n m) :
    partialInfoIteratesPrefix A Ω hne hcomp hconv g α w state₀ k
        (fun j : Fin k ↦ canonEpochPerm n m j.val ω) =
      partialInfoIterates A Ω hne hcomp hconv g (fun j ↦ canonEpochPerm n m j ω)
        α w state₀ k :=
  partialInfoIteratesPrefix_eq_iterates A Ω hne hcomp hconv g α w state₀
    (fun j ↦ canonEpochPerm n m j ω) k

/-- Bochner integrability of the squared decision error at epoch `k`. -/
theorem integrable_partialInfo_action_sq (xStar : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    MeasureTheory.Integrable (fun ω : CanonProbSpace n m ↦
      ‖(partialInfoIterates A Ω hne hcomp hconv g (fun j ↦ canonEpochPerm n m j ω)
        α w state₀ k).1 - xStar‖ ^ 2) (canonProbMeasure n m) := by
  simp_rw [← partialInfoIteratesPrefix_canon_eq A Ω hne hcomp hconv g α w state₀ k]
  exact integrable_canonPrefix_comp fun hist ↦
    ‖(partialInfoIteratesPrefix A Ω hne hcomp hconv g α w state₀ k hist).1 - xStar‖ ^ 2

/-- Bochner integrability of the squared disagreement error at epoch `k`. -/
theorem integrable_partialInfo_disagreement_sq (k : ℕ) :
    MeasureTheory.Integrable (fun ω : CanonProbSpace n m ↦
      ‖disagreement (partialInfoIterates A Ω hne hcomp hconv g
          (fun j ↦ canonEpochPerm n m j ω) α w state₀ k).2
        (partialInfoIterates A Ω hne hcomp hconv g (fun j ↦ canonEpochPerm n m j ω)
          α w state₀ k).1‖ ^ 2) (canonProbMeasure n m) := by
  simp_rw [← partialInfoIteratesPrefix_canon_eq A Ω hne hcomp hconv g α w state₀ k]
  exact integrable_canonPrefix_comp fun hist ↦
    let st := partialInfoIteratesPrefix A Ω hne hcomp hconv g α w state₀ k hist
    ‖disagreement st.2 st.1‖ ^ 2

/-- Epoch disintegration of expected squared decision error. -/
theorem integral_partialInfo_action_sq_succ (xStar : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ∫ ω : CanonProbSpace n m,
        ‖(partialInfoIterates A Ω hne hcomp hconv g (fun j ↦ canonEpochPerm n m j ω)
          α w state₀ (k + 1)).1 - xStar‖ ^ 2 ∂canonProbMeasure n m =
      ∫ ω : CanonProbSpace n m,
        ∫ π, ‖(partialInfoEpoch A Ω hne hcomp hconv g π (α k) (w k)
          (partialInfoIterates A Ω hne hcomp hconv g (fun j ↦ canonEpochPerm n m j ω)
            α w state₀ k)).1 - xStar‖ ^ 2 ∂playerPermMeasure n m ∂canonProbMeasure n m := by
  let Φ : (Fin k → (Fin n → Equiv.Perm (Fin m))) → (Fin n → Equiv.Perm (Fin m)) → ℝ :=
    fun hist π ↦ ‖(partialInfoEpoch A Ω hne hcomp hconv g π (α k) (w k)
      (partialInfoIteratesPrefix A Ω hne hcomp hconv g α w state₀ k hist)).1 - xStar‖ ^ 2
  have h := integral_canonPrefix_comp_succ Φ; dsimp only [Φ] at h
  simp_rw [partialInfoIteratesPrefix_canon_eq A Ω hne hcomp hconv g α w state₀ k] at h
  simpa only [partialInfoIterates_succ] using h

/-- Epoch disintegration of expected squared disagreement error. -/
theorem integral_partialInfo_disagreement_sq_succ (k : ℕ) :
    ∫ ω : CanonProbSpace n m,
        ‖disagreement
          (partialInfoIterates A Ω hne hcomp hconv g (fun j ↦ canonEpochPerm n m j ω)
            α w state₀ (k + 1)).2
          (partialInfoIterates A Ω hne hcomp hconv g (fun j ↦ canonEpochPerm n m j ω)
            α w state₀ (k + 1)).1‖ ^ 2 ∂canonProbMeasure n m =
      ∫ ω : CanonProbSpace n m,
        ∫ π, ‖disagreement
          (partialInfoEpoch A Ω hne hcomp hconv g π (α k) (w k)
            (partialInfoIterates A Ω hne hcomp hconv g (fun j ↦ canonEpochPerm n m j ω)
              α w state₀ k)).2
          (partialInfoEpoch A Ω hne hcomp hconv g π (α k) (w k)
            (partialInfoIterates A Ω hne hcomp hconv g (fun j ↦ canonEpochPerm n m j ω)
              α w state₀ k)).1‖ ^ 2 ∂playerPermMeasure n m ∂canonProbMeasure n m := by
  let Φ : (Fin k → (Fin n → Equiv.Perm (Fin m))) → (Fin n → Equiv.Perm (Fin m)) → ℝ :=
    fun hist π ↦ ‖disagreement
      (partialInfoEpoch A Ω hne hcomp hconv g π (α k) (w k)
        (partialInfoIteratesPrefix A Ω hne hcomp hconv g α w state₀ k hist)).2
      (partialInfoEpoch A Ω hne hcomp hconv g π (α k) (w k)
        (partialInfoIteratesPrefix A Ω hne hcomp hconv g α w state₀ k hist)).1‖ ^ 2
  have h := integral_canonPrefix_comp_succ Φ; dsimp only [Φ] at h
  simp_rw [partialInfoIteratesPrefix_canon_eq A Ω hne hcomp hconv g α w state₀ k] at h
  simpa only [partialInfoIterates_succ] using h

theorem partialInfo_action_sq_zero (x₀ : EuclideanSpace ℝ (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin n × Fin n)) (xStar : EuclideanSpace ℝ (Fin n)) :
    ∫ ω : CanonProbSpace n m, ‖(partialInfoIterates A Ω hne hcomp hconv g
      (fun j ↦ canonEpochPerm n m j ω) α w (x₀, y₀) 0).1 - xStar‖ ^ 2 ∂canonProbMeasure n m =
      ‖x₀ - xStar‖ ^ 2 := by simp [MeasureTheory.integral_const, probReal_univ]

theorem partialInfo_disagreement_sq_zero (x₀ : EuclideanSpace ℝ (Fin n))
    (y₀ : EuclideanSpace ℝ (Fin n × Fin n)) :
    ∫ ω : CanonProbSpace n m, ‖disagreement (partialInfoIterates A Ω hne hcomp hconv g
        (fun j ↦ canonEpochPerm n m j ω) α w (x₀, y₀) 0).2 (partialInfoIterates A Ω hne hcomp
        hconv g (fun j ↦ canonEpochPerm n m j ω) α w (x₀, y₀) 0).1‖ ^ 2 ∂canonProbMeasure n m =
      ‖disagreement y₀ x₀‖ ^ 2 := by simp [MeasureTheory.integral_const, probReal_univ]

end PrefixIterApi
end FiniteHistoryMeasurability

/-! ### Lemma 2 Probabilistic Consensus Recursion and Constant-Stepsize Bound -/
section ProbabilisticConsensus

section ProbConsensusVars
variable {n m : ℕ} (hm : 1 ≤ m) {A : Matrix (Fin n) (Fin n) ℝ} {Ω : Fin n → Set ℝ}
  (hne : ∀ i, (Ω i).Nonempty) (hcomp : ∀ i, IsCompact (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
  {f : Fin n → Fin m → (Fin n → ℝ) → ℝ} {R Y L_x L_y G_R : ℝ}
  (hR : 0 ≤ R) (hG_nn : 0 ≤ G_R) (hLy : 0 ≤ L_y)
  (hG : ∀ q : Fin n → Fin m, ∀ x ∈ localActionSet Ω R, ‖compPseudoGrad f q x‖ ≤ G_R)
  (hlip_y : ∀ q : Fin n → Fin m, ∀ y₁ ∈ localEstSet Ω R Y, ∀ y₂ ∈ localEstSet Ω R Y,
    ‖estPseudoGrad (partialGrad f) q y₁ - estPseudoGrad (partialGrad f) q y₂‖ ≤ L_y * ‖y₁ - y₂‖)
  {q : ℝ} (hq_nn : 0 ≤ q) (hq_lt : q < 1)
include hm hne hcomp hconv hR hG_nn hLy hG hlip_y hq_nn hq_lt

/-- **Lemma 2 (`\label{lem:partial_consensus}`, `\eqref{eq:epoch_consensus_recursion}`)**:
epoch-level expected squared consensus error recursion on `CanonProbSpace n m`. -/
theorem partialInfo_canon_disagreement_recursion (α w : ℕ → ℝ) (hα_nn : ∀ j, 0 ≤ α j)
    (hα_le : ∀ j, α j ≤ alphaBarY R Y n m q (G_R + max L_x L_y * Y))
    (hcontr : ∀ j, ∀ v : EuclideanSpace ℝ (Fin n × Fin n),
      ‖v - w j • WithLp.toLp 2 (networkMatrix A *ᵥ WithLp.ofLp v)‖ ≤ q * ‖v‖)
    {x₀ : EuclideanSpace ℝ (Fin n)} {y₀ : EuclideanSpace ℝ (Fin n × Fin n)}
    (hx₀ : x₀ ∈ jointActionSet Ω) (hy₀ : ‖disagreement y₀ x₀‖ ≤ Y) (k : ℕ) :
    let M_Y := G_R + max L_x L_y * Y; let s := consensusS q; let c_Y := consensusCY n q M_Y
    let r_Y := consensusRY m s; let D_Y := consensusDY n m s c_Y M_Y
    let iter := fun j (ω : CanonProbSpace n m) ↦ partialInfoIterates A Ω hne hcomp hconv
      (partialGrad f) (fun i ↦ canonEpochPerm n m i ω) α w (x₀, y₀) j
    let B := fun j ↦ ∫ ω, ‖disagreement (iter j ω).2 (iter j ω).1‖ ^ 2 ∂canonProbMeasure n m
    B (k + 1) ≤ r_Y * B k + D_Y * α k ^ 2 := by
  intro M_Y s c_Y r_Y D_Y iter B
  have hpoint : ∀ ω : CanonProbSpace n m,
      ∫ π, ‖disagreement (partialInfoEpoch A Ω hne hcomp hconv (partialGrad f) π (α k) (w k)
          (iter k ω)).2 (partialInfoEpoch A Ω hne hcomp hconv (partialGrad f) π (α k) (w k)
          (iter k ω)).1‖ ^ 2 ∂playerPermMeasure n m ≤
      r_Y * ‖disagreement (iter k ω).2 (iter k ω).1‖ ^ 2 + D_Y * α k ^ 2 := fun ω ↦ by
    have hbdd := partialInfo_inner_boundedness hne hcomp hconv hR hG_nn hLy hG hlip_y
      (fun j ↦ canonEpochPerm n m j ω) α w q hq_nn hq_lt hα_nn hα_le hcontr x₀ y₀ hx₀ hy₀ k
    refine (MeasureTheory.integral_mono MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite fun π ↦ partialInfo_epoch_disagreement_sq_le hne hcomp
      hconv hR hG_nn hLy hG hlip_y π (hα_nn k) hq_nn hq_lt (hα_le k) (hcontr k) hbdd.1
      hbdd.2.1 hm).trans_eq (by rw [MeasureTheory.integral_const, probReal_univ, one_smul])
  have hint_l : MeasureTheory.Integrable (fun ω : CanonProbSpace n m ↦
      ∫ π, ‖disagreement (partialInfoEpoch A Ω hne hcomp hconv (partialGrad f) π (α k) (w k)
        (iter k ω)).2 (partialInfoEpoch A Ω hne hcomp hconv (partialGrad f) π (α k) (w k)
        (iter k ω)).1‖ ^ 2 ∂playerPermMeasure n m) (canonProbMeasure n m) := by
    simp_rw [iter, ← partialInfoIteratesPrefix_canon_eq A Ω hne hcomp hconv (partialGrad f) α w
      (x₀, y₀) k]
    exact integrable_canonPrefix_comp fun hist ↦
      let p := partialInfoIteratesPrefix A Ω hne hcomp hconv (partialGrad f) α w (x₀, y₀) k hist
      ∫ π, ‖disagreement (partialInfoEpoch A Ω hne hcomp hconv (partialGrad f) π (α k) (w k) p).2
        (partialInfoEpoch A Ω hne hcomp hconv (partialGrad f) π (α k) (w k) p).1‖ ^ 2
        ∂playerPermMeasure n m
  have hint_a := (integrable_partialInfo_disagreement_sq A Ω hne hcomp hconv
    (partialGrad f) α w (x₀, y₀) k).const_mul r_Y
  calc B (k + 1)
      = ∫ ω, ∫ π, ‖disagreement (partialInfoEpoch A Ω hne hcomp hconv (partialGrad f) π
            (α k) (w k) (iter k ω)).2 (partialInfoEpoch A Ω hne hcomp hconv (partialGrad f) π
            (α k) (w k) (iter k ω)).1‖ ^ 2 ∂playerPermMeasure n m ∂canonProbMeasure n m :=
        integral_partialInfo_disagreement_sq_succ A Ω hne hcomp hconv (partialGrad f) α w
          (x₀, y₀) k
    _ ≤ ∫ ω, (r_Y * ‖disagreement (iter k ω).2 (iter k ω).1‖ ^ 2 + D_Y * α k ^ 2)
          ∂canonProbMeasure n m :=
        MeasureTheory.integral_mono hint_l (hint_a.add (MeasureTheory.integrable_const _)) hpoint
    _ = r_Y * B k + D_Y * α k ^ 2 := by
        have hadd := MeasureTheory.integral_add hint_a
          (MeasureTheory.integrable_const (D_Y * α k ^ 2) (μ := canonProbMeasure n m))
        rw [hadd, MeasureTheory.integral_const_mul, MeasureTheory.integral_const, probReal_univ,
          one_smul]

/-- **Lemma 2 constant-stepsize bound (`\eqref{eq:constant_consensus_bound}`)**:
for constant stepsize `α_k ≡ α`, `B k ≤ r_Y ^ k * B 0 + (D_Y / (1 - r_Y)) * α ^ 2`. -/
theorem partialInfo_const_disagreement_bound {α : ℝ} (hα_nn : 0 ≤ α)
    (hα_le : α ≤ alphaBarY R Y n m q (G_R + max L_x L_y * Y)) (w : ℕ → ℝ)
    (hcontr : ∀ j, ∀ v : EuclideanSpace ℝ (Fin n × Fin n),
      ‖v - w j • WithLp.toLp 2 (networkMatrix A *ᵥ WithLp.ofLp v)‖ ≤ q * ‖v‖)
    {x₀ : EuclideanSpace ℝ (Fin n)} {y₀ : EuclideanSpace ℝ (Fin n × Fin n)}
    (hx₀ : x₀ ∈ jointActionSet Ω) (hy₀ : ‖disagreement y₀ x₀‖ ≤ Y) (k : ℕ) :
    let M_Y := G_R + max L_x L_y * Y; let s := consensusS q; let c_Y := consensusCY n q M_Y
    let r_Y := consensusRY m s; let D_Y := consensusDY n m s c_Y M_Y
    let iter := fun j (ω : CanonProbSpace n m) ↦ partialInfoIterates A Ω hne hcomp hconv
      (partialGrad f) (fun i ↦ canonEpochPerm n m i ω) (fun _ ↦ α) w (x₀, y₀) j
    let B := fun j ↦ ∫ ω, ‖disagreement (iter j ω).2 (iter j ω).1‖ ^ 2 ∂canonProbMeasure n m
    B k ≤ r_Y ^ k * B 0 + (D_Y / (1 - r_Y)) * α ^ 2 := by
  intro M_Y s c_Y r_Y D_Y iter B
  have hs_ico := consensusS_mem_Ico hq_nn hq_lt; have hs_nn : 0 ≤ s := by linarith [hs_ico.1]
  have hr_pos : 0 < r_Y := consensusRY_pos m hs_nn
  have hr_lt : r_Y < 1 := consensusRY_lt_one hm hs_nn hs_ico.2
  have hDY_nn : 0 ≤ D_Y := consensusDY_nonneg n m hs_nn hs_ico.2
    (consensusCY_nonneg n hq_nn hq_lt M_Y) M_Y
  have hunroll : ∀ j : ℕ, B j ≤ r_Y ^ j * B 0 + D_Y * α ^ 2 * ∑ t ∈ Finset.range j, r_Y ^ t := by
    intro j; induction j with
    | zero =>
      simp only [pow_zero, one_mul, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero,
        le_refl]
    | succ j ih =>
      have hrec := partialInfo_canon_disagreement_recursion hm hne hcomp hconv hR hG_nn hLy hG
        hlip_y hq_nn hq_lt (fun _ ↦ α) w (fun _ ↦ hα_nn) (fun _ ↦ hα_le) hcontr hx₀ hy₀ j
      have hmul := mul_le_mul_of_nonneg_left ih hr_pos.le
      have hsum : r_Y * ∑ t ∈ Finset.range j, r_Y ^ t + 1 =
          ∑ t ∈ Finset.range (j + 1), r_Y ^ t := by
        rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum,
          Finset.sum_congr rfl fun t _ ↦ (pow_succ' r_Y t).symm]
      calc B (j + 1) ≤ r_Y * B j + D_Y * α ^ 2 := hrec
        _ ≤ r_Y * (r_Y ^ j * B 0 + D_Y * α ^ 2 * ∑ t ∈ Finset.range j, r_Y ^ t) +
              D_Y * α ^ 2 := add_le_add hmul le_rfl
        _ = r_Y ^ (j + 1) * B 0 + D_Y * α ^ 2 * ∑ t ∈ Finset.range (j + 1), r_Y ^ t := by
            rw [← hsum, pow_succ']; ring
  have hgeom : ∑ t ∈ Finset.range k, r_Y ^ t ≤ 1 / (1 - r_Y) := by
    rw [← consensusSm_eq_sum_range k hr_lt.ne, consensusSm_apply]
    exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr_pos.le k)) (by linarith)
  have hmul_g := mul_le_mul_of_nonneg_left hgeom (mul_nonneg hDY_nn (sq_nonneg α))
  linarith [hunroll k, show D_Y * α ^ 2 * (1 / (1 - r_Y)) = (D_Y / (1 - r_Y)) * α ^ 2 by ring]

end ProbConsensusVars
end ProbabilisticConsensus

/-! ### One-Epoch Decision-Error Recursion (Appendix C) -/
section OneEpochDecisionBound

/-- Decision-error drift constant $C_e = \frac{1}{2} L^2 M_Y^2 m^2 (m - 1)^2 + 2 m L^2 c_Y T_m$. -/
noncomputable def epochDecisionCE (m : ℕ) (L M_Y c_Y T_m : ℝ) : ℝ :=
  L ^ 2 * M_Y ^ 2 * (m : ℝ) ^ 2 * ((m : ℝ) - 1) ^ 2 / 2 + 2 * (m : ℝ) * L ^ 2 * c_Y * T_m
theorem epochDecisionCE_def : epochDecisionCE = fun (m : ℕ) (L M_Y c_Y T_m : ℝ) ↦
    L ^ 2 * M_Y ^ 2 * (m : ℝ) ^ 2 * ((m : ℝ) - 1) ^ 2 / 2 +
      2 * (m : ℝ) * L ^ 2 * c_Y * T_m := by rfl
@[simp, grind =] theorem epochDecisionCE_apply (m : ℕ) (L M_Y c_Y T_m : ℝ) :
    epochDecisionCE m L M_Y c_Y T_m =
      L ^ 2 * M_Y ^ 2 * (m : ℝ) ^ 2 * ((m : ℝ) - 1) ^ 2 / 2 +
        2 * (m : ℝ) * L ^ 2 * c_Y * T_m := by rfl
theorem epochDecisionCE_nonneg (m : ℕ) (L M_Y : ℝ) {c_Y T_m : ℝ}
    (hcY : 0 ≤ c_Y) (hTm : 0 ≤ T_m) : 0 ≤ epochDecisionCE m L M_Y c_Y T_m := by
  rw [epochDecisionCE_apply]; positivity

/-- Decision-error consensus coupling constant $C_b = 2 m L^2 S_m$. -/
def epochDecisionCB (m : ℕ) (L S_m : ℝ) : ℝ := 2 * (m : ℝ) * L ^ 2 * S_m
theorem epochDecisionCB_def :
    epochDecisionCB = fun (m : ℕ) (L S_m : ℝ) ↦ 2 * (m : ℝ) * L ^ 2 * S_m := by rfl
@[simp, grind =] theorem epochDecisionCB_apply (m : ℕ) (L S_m : ℝ) :
    epochDecisionCB m L S_m = 2 * (m : ℝ) * L ^ 2 * S_m := by rfl
theorem epochDecisionCB_nonneg (m : ℕ) (L : ℝ) {S_m : ℝ} (hSm : 0 ≤ S_m) :
    0 ≤ epochDecisionCB m L S_m := by rw [epochDecisionCB_apply]; positivity

private lemma sum_range_cast_nat (m : ℕ) :
    ∑ ℓ ∈ Finset.range m, (ℓ : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

section OneEpochActionVars
variable {n m : ℕ} (hm : 1 ≤ m) {A : Matrix (Fin n) (Fin n) ℝ} {Ω : Fin n → Set ℝ}
  (hne : ∀ i, (Ω i).Nonempty) (hcomp : ∀ i, IsCompact (Ω i)) (hconv : ∀ i, Convex ℝ (Ω i))
  {f : Fin n → Fin m → (Fin n → ℝ) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
  (hxStar : xStar ∈ jointActionSet Ω)
  (hnash : GameTheory.IsNashEquilibriumOn Ω (fun i y ↦ -avgCost f i y) (WithLp.ofLp xStar))
  (hdiff : ∀ i ℓ, DifferentiableAt ℝ (unilateralCost f i ℓ (WithLp.ofLp xStar)) (xStar i))
  (hconv_cost : ∀ i ℓ, ConvexOn ℝ (Ω i) (unilateralCost f i ℓ (WithLp.ofLp xStar)))
  {R Y μ L_x L_y G_R : ℝ} (hR : 0 ≤ R) (hLx : 0 ≤ L_x) (hLy : 0 ≤ L_y) (hG_nn : 0 ≤ G_R)
  (hstrong : GameTheory.IsStronglyMonotoneOperatorOn (jointActionSet Ω) μ (pseudoGrad f))
  (hlip_x : ∀ q : Fin n → Fin m, ∀ x ∈ localActionSet Ω R, ∀ z ∈ localActionSet Ω R,
    ‖compPseudoGrad f q x - compPseudoGrad f q z‖ ≤ L_x * ‖x - z‖)
  (hlip_y : ∀ q : Fin n → Fin m, ∀ y₁ ∈ localEstSet Ω R Y, ∀ y₂ ∈ localEstSet Ω R Y,
    ‖estPseudoGrad (partialGrad f) q y₁ - estPseudoGrad (partialGrad f) q y₂‖ ≤ L_y * ‖y₁ - y₂‖)
  (hG : ∀ q : Fin n → Fin m, ∀ x ∈ localActionSet Ω R, ‖compPseudoGrad f q x‖ ≤ G_R)

private lemma partialInfoEpoch_action_nonexp (hm_ : 1 ≤ m)
    (hnash_ : GameTheory.IsNashEquilibriumOn Ω (fun i y ↦ -avgCost f i y) (WithLp.ofLp xStar))
    (hdiff_ : ∀ i ℓ, DifferentiableAt ℝ (unilateralCost f i ℓ (WithLp.ofLp xStar)) (xStar i))
    (hconv_ : ∀ i ℓ, ConvexOn ℝ (Ω i) (unilateralCost f i ℓ (WithLp.ofLp xStar)))
    (π : Fin n → Equiv.Perm (Fin m)) {α_k w_k : ℝ} (hα_pos : 0 < α_k)
    (x_k : EuclideanSpace ℝ (Fin n)) (y_k : EuclideanSpace ℝ (Fin n × Fin n)) :
    let fold := partialInfoInnerFold A (partialGrad f) π α_k w_k (x_k, y_k)
    let ξ_k := ∑ ℓ : Fin m, (compPseudoGrad f (fun i ↦ π i ℓ) (fold ℓ.val).1 -
      compPseudoGrad f (fun i ↦ π i ℓ) x_k)
    let δ_k := ∑ ℓ : Fin m, (estPseudoGrad (partialGrad f) (fun i ↦ π i ℓ) (fold ℓ.val).2 -
      compPseudoGrad f (fun i ↦ π i ℓ) (fold ℓ.val).1)
    ‖(partialInfoEpoch A Ω hne hcomp hconv (partialGrad f) π α_k w_k (x_k, y_k)).1 - xStar‖ ≤
      ‖(x_k - xStar - ((m : ℝ) * α_k) • (pseudoGrad f x_k - pseudoGrad f xStar)) -
        α_k • (ξ_k + δ_k)‖ := by
  intro fold ξ_k δ_k
  have hxStar_fix : xStar =
      projJoint Ω hne hcomp hconv (xStar - ((m : ℝ) * α_k) • pseudoGrad f xStar) :=
    ((isNashEquilibriumOn_neg_avgCost_iff_projJoint_eq hne hcomp hconv
      (mul_pos (Nat.cast_pos.mpr hm_) hα_pos) (fun i ℓ _ ↦ hdiff_ i ℓ)
      (fun i ℓ _ ↦ hconv_ i ℓ)).mp hnash_).symm
  have hsum : ∑ ℓ : Fin m, estPseudoGrad (partialGrad f) (fun i ↦ π i ℓ) (fold ℓ.val).2 =
      (m : ℝ) • pseudoGrad f x_k + (ξ_k + δ_k) := by
    rw [← sum_compPseudoGrad_perm_eq_nsmul hm_ f π x_k]
    dsimp only [ξ_k, δ_k]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by abel
  let u := x_k - α_k • ∑ ℓ : Fin m, estPseudoGrad (partialGrad f) (fun i ↦ π i ℓ) (fold ℓ.val).2
  let v := xStar - ((m : ℝ) * α_k) • pseudoGrad f xStar
  have hlip := (lipschitzWith_one_projJoint Ω hne hcomp hconv).dist_le_mul u v
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hlip
  rw [partialInfoEpoch_fst_eq_projJoint]; nth_rw 1 [hxStar_fix]
  refine hlip.trans_eq (congrArg norm ?_)
  dsimp only [u, v]; rw [hsum, smul_add, smul_add, smul_smul, mul_comm α_k (m : ℝ), smul_sub]; abel

private lemma partialInfo_main_term_sq_le (hm_ : 1 ≤ m) (hxStar_ : xStar ∈ jointActionSet Ω)
    (hR_ : 0 ≤ R)
    (hstrong_ : GameTheory.IsStronglyMonotoneOperatorOn (jointActionSet Ω) μ (pseudoGrad f))
    (hlip_x_ : ∀ q : Fin n → Fin m, ∀ x ∈ localActionSet Ω R, ∀ z ∈ localActionSet Ω R,
      ‖compPseudoGrad f q x - compPseudoGrad f q z‖ ≤ L_x * ‖x - z‖)
    {L : ℝ} (hL_le : L_x ≤ L) {x_k : EuclideanSpace ℝ (Fin n)} (hx_mem : x_k ∈ jointActionSet Ω)
    {α_k : ℝ} (hα_nn : 0 ≤ α_k) :
    ‖x_k - xStar - ((m : ℝ) * α_k) • (pseudoGrad f x_k - pseudoGrad f xStar)‖ ^ 2 ≤
      (1 - 2 * (m : ℝ) * μ * α_k + (m : ℝ) ^ 2 * L ^ 2 * α_k ^ 2) * ‖x_k - xStar‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg m) hα_nn),
    mul_pow, real_inner_smul_right, real_inner_comm]
  have hlip_full : ‖pseudoGrad f x_k - pseudoGrad f xStar‖ ≤ L * ‖x_k - xStar‖ := by
    have hcomp_j := lipschitzOn_pseudoGrad_of_comp hm_ (S := jointActionSet Ω) fun q' x hx z hz ↦
      hlip_x_ q' x (jointActionSet_subset_localActionSet hR_ hx) z
        (jointActionSet_subset_localActionSet hR_ hz)
    exact (hcomp_j x_k hx_mem xStar hxStar_).trans
      (mul_le_mul_of_nonneg_right hL_le (norm_nonneg _))
  have h1 := mul_le_mul_of_nonneg_left (hstrong_ x_k hx_mem xStar hxStar_)
    (by positivity : 0 ≤ 2 * ((m : ℝ) * α_k))
  have h2 := mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) hlip_full 2).trans_eq (by ring) :
      ‖pseudoGrad f x_k - pseudoGrad f xStar‖ ^ 2 ≤ L ^ 2 * ‖x_k - xStar‖ ^ 2)
    (sq_nonneg ((m : ℝ) * α_k))
  linarith

private lemma partialInfo_xi_norm_le (hR_ : 0 ≤ R)
    (hlip_x_ : ∀ q : Fin n → Fin m, ∀ x ∈ localActionSet Ω R, ∀ z ∈ localActionSet Ω R,
      ‖compPseudoGrad f q x - compPseudoGrad f q z‖ ≤ L_x * ‖x - z‖)
    {L M_Y α_k w_k : ℝ} (hL_nn : 0 ≤ L) (hLx_le : L_x ≤ L)
    (π : Fin n → Equiv.Perm (Fin m)) {x_k : EuclideanSpace ℝ (Fin n)}
    (hx_mem : x_k ∈ jointActionSet Ω) (y_k : EuclideanSpace ℝ (Fin n × Fin n))
    (hinner : ∀ ℓ ≤ m,
      (partialInfoInnerFold A (partialGrad f) π α_k w_k (x_k, y_k) ℓ).1 ∈ localActionSet Ω R ∧
      ‖(partialInfoInnerFold A (partialGrad f) π α_k w_k (x_k, y_k) ℓ).1 - x_k‖ ≤
        α_k * (ℓ : ℝ) * M_Y) :
    let fold := partialInfoInnerFold A (partialGrad f) π α_k w_k (x_k, y_k)
    ‖∑ ℓ : Fin m, (compPseudoGrad f (fun i ↦ π i ℓ) (fold ℓ.val).1 -
      compPseudoGrad f (fun i ↦ π i ℓ) x_k)‖ ≤
      α_k * L * M_Y * ((m : ℝ) * ((m : ℝ) - 1) / 2) := by
  intro fold
  have hterm : ∀ ℓ : Fin m, ‖compPseudoGrad f (fun i ↦ π i ℓ) (fold ℓ.val).1 -
      compPseudoGrad f (fun i ↦ π i ℓ) x_k‖ ≤ α_k * L * M_Y * (ℓ.val : ℝ) := fun ℓ ↦ by
    obtain ⟨hx_l, hdiff_l⟩ := hinner ℓ.val ℓ.isLt.le
    exact ((hlip_x_ (fun i ↦ π i ℓ) (fold ℓ.val).1 hx_l x_k
      (jointActionSet_subset_localActionSet hR_ hx_mem)).trans
      (mul_le_mul_of_nonneg_right hLx_le (norm_nonneg _))).trans
      ((mul_le_mul_of_nonneg_left hdiff_l hL_nn).trans_eq (by ring))
  calc ‖∑ ℓ : Fin m, (compPseudoGrad f (fun i ↦ π i ℓ) (fold ℓ.val).1 -
          compPseudoGrad f (fun i ↦ π i ℓ) x_k)‖
      ≤ ∑ ℓ : Fin m, ‖compPseudoGrad f (fun i ↦ π i ℓ) (fold ℓ.val).1 -
          compPseudoGrad f (fun i ↦ π i ℓ) x_k‖ := norm_sum_le _ _
    _ ≤ ∑ ℓ : Fin m, α_k * L * M_Y * (ℓ.val : ℝ) := Finset.sum_le_sum fun ℓ _ ↦ hterm ℓ
    _ = α_k * L * M_Y * ∑ ℓ ∈ Finset.range m, (ℓ : ℝ) := by
        rw [← Finset.mul_sum, Finset.sum_fin_eq_sum_range]
        exact congrArg ((α_k * L * M_Y) * ·)
          (Finset.sum_congr rfl fun ℓ hℓ ↦ by simp [Finset.mem_range.mp hℓ])
    _ = α_k * L * M_Y * ((m : ℝ) * ((m : ℝ) - 1) / 2) := by rw [sum_range_cast_nat]

private lemma partialInfo_delta_norm_sq_le
    (hlip_y_ : ∀ q : Fin n → Fin m, ∀ y₁ ∈ localEstSet Ω R Y, ∀ y₂ ∈ localEstSet Ω R Y,
      ‖estPseudoGrad (partialGrad f) q y₁ - estPseudoGrad (partialGrad f) q y₂‖ ≤ L_y * ‖y₁ - y₂‖)
    {L : ℝ} (hY : 0 ≤ Y) (hLy_le : L_y ≤ L)
    (π : Fin n → Equiv.Perm (Fin m)) (α_k w_k : ℝ) (x_k : EuclideanSpace ℝ (Fin n))
    (y_k : EuclideanSpace ℝ (Fin n × Fin n))
    (hinner : ∀ ℓ ≤ m,
      (partialInfoInnerFold A (partialGrad f) π α_k w_k (x_k, y_k) ℓ).1 ∈ localActionSet Ω R ∧
      ‖disagreement (partialInfoInnerFold A (partialGrad f) π α_k w_k (x_k, y_k) ℓ).2
        (partialInfoInnerFold A (partialGrad f) π α_k w_k (x_k, y_k) ℓ).1‖ ≤ Y) :
    let fold := partialInfoInnerFold A (partialGrad f) π α_k w_k (x_k, y_k)
    ‖∑ ℓ : Fin m, (estPseudoGrad (partialGrad f) (fun i ↦ π i ℓ) (fold ℓ.val).2 -
      compPseudoGrad f (fun i ↦ π i ℓ) (fold ℓ.val).1)‖ ^ 2 ≤
      (m : ℝ) * L ^ 2 * ∑ ℓ ∈ Finset.range m, ‖disagreement (fold ℓ).2 (fold ℓ).1‖ ^ 2 := by
  intro fold
  have hnorm : ‖∑ ℓ : Fin m, (estPseudoGrad (partialGrad f) (fun i ↦ π i ℓ) (fold ℓ.val).2 -
      compPseudoGrad f (fun i ↦ π i ℓ) (fold ℓ.val).1)‖ ≤
      L * ∑ ℓ : Fin m, ‖disagreement (fold ℓ.val).2 (fold ℓ.val).1‖ := by
    have hterm : ∀ ℓ : Fin m, ‖estPseudoGrad (partialGrad f) (fun i ↦ π i ℓ) (fold ℓ.val).2 -
        compPseudoGrad f (fun i ↦ π i ℓ) (fold ℓ.val).1‖ ≤
        L * ‖disagreement (fold ℓ.val).2 (fold ℓ.val).1‖ := fun ℓ ↦ by
      obtain ⟨hx_l, hdis_l⟩ := hinner ℓ.val ℓ.isLt.le; rw [← estPseudoGrad_onesKron]
      have h1 := hlip_y_ (fun i ↦ π i ℓ) (fold ℓ.val).2
        (mem_localEstSet_of_disagreement_le hx_l hdis_l) (onesKron (fold ℓ.val).1)
        (localConsensusManifold_subset_localEstSet hY (onesKron_mem_localConsensusManifold hx_l))
      rw [← disagreement_def] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hLy_le (norm_nonneg _))
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun ℓ _ ↦ hterm ℓ).trans_eq
      (Finset.mul_sum _ _ _).symm)
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun ℓ : Fin m ↦ ‖disagreement (fold ℓ.val).2 (fold ℓ.val).1‖)
  simp only [Finset.card_univ, Fintype.card_fin] at hcs
  have hsum_eq : (∑ ℓ : Fin m, ‖disagreement (fold ℓ.val).2 (fold ℓ.val).1‖ ^ 2) =
      ∑ ℓ ∈ Finset.range m, ‖disagreement (fold ℓ).2 (fold ℓ).1‖ ^ 2 := by
    rw [Finset.sum_fin_eq_sum_range]
    exact Finset.sum_congr rfl fun ℓ hℓ ↦ by simp [Finset.mem_range.mp hℓ]
  have h1 := (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (by ring :
    (L * ∑ ℓ : Fin m, ‖disagreement (fold ℓ.val).2 (fold ℓ.val).1‖) ^ 2 =
      L ^ 2 * (∑ ℓ : Fin m, ‖disagreement (fold ℓ.val).2 (fold ℓ.val).1‖) ^ 2)
  rw [← hsum_eq]; exact (h1.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg L))).trans_eq (by ring)

include hm hne hcomp hconv hxStar hnash hdiff hconv_cost hR hLx hLy hG_nn hstrong hlip_x hlip_y hG

/-- Deterministic pointwise one-epoch decision-error bound for Algorithm 1. -/
theorem partialInfoEpoch_action_sq_le (π : Fin n → Equiv.Perm (Fin m)) {α_k w_k q : ℝ}
    (hα_nn : 0 ≤ α_k) (hq_nn : 0 ≤ q) (hq_lt : q < 1)
    (hα_le : α_k ≤ alphaBarY R Y n m q (G_R + max L_x L_y * Y))
    (hcontr : ∀ v : EuclideanSpace ℝ (Fin n × Fin n),
      ‖v - w_k • WithLp.toLp 2 (networkMatrix A *ᵥ WithLp.ofLp v)‖ ≤ q * ‖v‖)
    {x_k : EuclideanSpace ℝ (Fin n)} {y_k : EuclideanSpace ℝ (Fin n × Fin n)}
    (hx_mem : x_k ∈ jointActionSet Ω) (hy_dis : ‖disagreement y_k x_k‖ ≤ Y)
    {η : ℝ} (hη : 0 < η) :
    let L := max L_x L_y; let M_Y := G_R + L * Y; let s := consensusS q
    let c_Y := consensusCY n q M_Y; let S_m := consensusSm m s; let T_m := consensusTm m s
    let C_e := epochDecisionCE m L M_Y c_Y T_m; let C_b := epochDecisionCB m L S_m
    let next := partialInfoEpoch A Ω hne hcomp hconv (partialGrad f) π α_k w_k (x_k, y_k)
    ‖next.1 - xStar‖ ^ 2 ≤
      (1 + η) * (1 - 2 * (m : ℝ) * μ * α_k + (m : ℝ) ^ 2 * L ^ 2 * α_k ^ 2) *
          ‖x_k - xStar‖ ^ 2 +
        (1 + η⁻¹) * α_k ^ 2 * (C_e * α_k ^ 2 + C_b * ‖disagreement y_k x_k‖ ^ 2) := by
  intro L M_Y s c_Y S_m T_m C_e C_b next
  rcases eq_or_lt_of_le hα_nn with rfl | hα_pos
  · have hnext : next.1 = x_k := by
      dsimp only [next]; rw [partialInfoEpoch_fst_eq_projJoint, zero_smul, sub_zero,
        projJoint_eq_self hne hcomp hconv hx_mem]
    rw [hnext]; simp only [mul_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, mul_one]
    exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  · have hL_nn : 0 ≤ L := le_trans hLx (le_max_left L_x L_y)
    have hY : 0 ≤ Y := (norm_nonneg (disagreement y_k x_k)).trans hy_dis
    let fold := partialInfoInnerFold A (partialGrad f) π α_k w_k (x_k, y_k)
    let ξ_k := ∑ ℓ : Fin m, (compPseudoGrad f (fun i ↦ π i ℓ) (fold ℓ.val).1 -
      compPseudoGrad f (fun i ↦ π i ℓ) x_k)
    let δ_k := ∑ ℓ : Fin m, (estPseudoGrad (partialGrad f) (fun i ↦ π i ℓ) (fold ℓ.val).2 -
      compPseudoGrad f (fun i ↦ π i ℓ) (fold ℓ.val).1)
    have hproj_sq := pow_le_pow_left₀ (norm_nonneg _) (partialInfoEpoch_action_nonexp (A := A)
      hne hcomp hconv hm hnash hdiff hconv_cost π (w_k := w_k) hα_pos x_k y_k) 2
    have hyoung := norm_sub_sq_le_young hη
      (x_k - xStar - ((m : ℝ) * α_k) • (pseudoGrad f x_k - pseudoGrad f xStar))
      (α_k • (ξ_k + δ_k))
    have hmain := partialInfo_main_term_sq_le hm hxStar hR hstrong hlip_x (le_max_left L_x L_y)
      hx_mem hα_pos.le
    have hinner := (partialInfoEpoch_inner_boundedness hne hcomp hconv hR hG_nn hLy hG hlip_y
      π α_k w_k q hα_pos.le hq_nn hq_lt hα_le hcontr x_k y_k hx_mem hy_dis).1
    have hξ_norm := partialInfo_xi_norm_le (M_Y := M_Y) hR hlip_x hL_nn (le_max_left L_x L_y)
      π hx_mem y_k fun ℓ hℓ ↦ ⟨(hinner ℓ hℓ).1, (hinner ℓ hℓ).2.2⟩
    have hξ_sq : 2 * ‖ξ_k‖ ^ 2 ≤ L ^ 2 * M_Y ^ 2 * (m : ℝ) ^ 2 * ((m : ℝ) - 1) ^ 2 / 2 * α_k ^ 2 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hξ_norm 2)
        (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
    have hδ_base := partialInfo_delta_norm_sq_le hlip_y hY (le_max_right L_x L_y) π α_k w_k x_k
      y_k fun ℓ hℓ ↦ ⟨(hinner ℓ hℓ).1, (hinner ℓ hℓ).2.1⟩
    have hdis_sum := partialInfo_inner_disagreement_sum_le hne hcomp hconv hR hG_nn hLy hG hlip_y
      π hα_pos.le hq_nn hq_lt hα_le hcontr hx_mem hy_dis
    dsimp only at hdis_sum
    rw [← consensusTm_eq_div m (consensusS_mem_Ico hq_nn hq_lt).2.ne] at hdis_sum
    have hδ_sq : 2 * ‖δ_k‖ ^ 2 ≤
        2 * (m : ℝ) * L ^ 2 * (S_m * ‖disagreement y_k x_k‖ ^ 2 + c_Y * T_m * α_k ^ 2) := by
      have h1 := hδ_base.trans
        (mul_le_mul_of_nonneg_left hdis_sum (by positivity : 0 ≤ (m : ℝ) * L ^ 2))
      nlinarith
    have hpert_sq : ‖α_k • (ξ_k + δ_k)‖ ^ 2 ≤
        α_k ^ 2 * (C_e * α_k ^ 2 + C_b * ‖disagreement y_k x_k‖ ^ 2) := by
      have hsum_sq : ‖ξ_k + δ_k‖ ^ 2 ≤ 2 * ‖ξ_k‖ ^ 2 + 2 * ‖δ_k‖ ^ 2 := by
        simpa only [one_add_one_eq_two, inv_one] using norm_add_sq_le_young one_pos ξ_k δ_k
      rw [norm_smul, Real.norm_of_nonneg hα_pos.le, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg α_k)
      dsimp only [C_e, C_b]; rw [epochDecisionCE_apply, epochDecisionCB_apply]; linarith
    have h1 := mul_le_mul_of_nonneg_left hmain (by linarith : 0 ≤ 1 + η)
    have h2 := mul_le_mul_of_nonneg_left hpert_sq (by positivity : 0 ≤ 1 + η⁻¹)
    linarith

/-- **One-epoch decision-error recursion (Appendix C)** on `CanonProbSpace n m`. -/
theorem partialInfo_oneEpoch_action_recursion {q : ℝ} (hq_nn : 0 ≤ q) (hq_lt : q < 1)
    (α w : ℕ → ℝ) (hα_nn : ∀ j, 0 ≤ α j)
    (hα_le : ∀ j, α j ≤ alphaBarY R Y n m q (G_R + max L_x L_y * Y))
    (hcontr : ∀ j, ∀ v : EuclideanSpace ℝ (Fin n × Fin n),
      ‖v - w j • WithLp.toLp 2 (networkMatrix A *ᵥ WithLp.ofLp v)‖ ≤ q * ‖v‖)
    {x₀ : EuclideanSpace ℝ (Fin n)} {y₀ : EuclideanSpace ℝ (Fin n × Fin n)}
    (hx₀ : x₀ ∈ jointActionSet Ω) (hy₀ : ‖disagreement y₀ x₀‖ ≤ Y) (k : ℕ)
    {η : ℝ} (hη : 0 < η) :
    let L := max L_x L_y; let M_Y := G_R + L * Y; let s := consensusS q
    let c_Y := consensusCY n q M_Y; let S_m := consensusSm m s; let T_m := consensusTm m s
    let C_e := epochDecisionCE m L M_Y c_Y T_m; let C_b := epochDecisionCB m L S_m
    let iter := fun j (ω : CanonProbSpace n m) ↦ partialInfoIterates A Ω hne hcomp hconv
      (partialGrad f) (fun i ↦ canonEpochPerm n m i ω) α w (x₀, y₀) j
    let A_seq := fun j ↦ ∫ ω, ‖(iter j ω).1 - xStar‖ ^ 2 ∂canonProbMeasure n m
    let B_seq := fun j ↦ ∫ ω, ‖disagreement (iter j ω).2 (iter j ω).1‖ ^ 2 ∂canonProbMeasure n m
    A_seq (k + 1) ≤
      (1 + η) * (1 - 2 * (m : ℝ) * μ * α k + (m : ℝ) ^ 2 * L ^ 2 * α k ^ 2) * A_seq k +
        (1 + η⁻¹) * α k ^ 2 * (C_e * α k ^ 2 + C_b * B_seq k) := by
  intro L M_Y s c_Y S_m T_m C_e C_b iter A_seq B_seq
  set cA := (1 + η) * (1 - 2 * (m : ℝ) * μ * α k + (m : ℝ) ^ 2 * L ^ 2 * α k ^ 2)
  set cB := (1 + η⁻¹) * α k ^ 2 * C_b; set cC := (1 + η⁻¹) * α k ^ 2 * C_e * α k ^ 2
  have hpoint : ∀ ω : CanonProbSpace n m,
      ∫ π, ‖(partialInfoEpoch A Ω hne hcomp hconv (partialGrad f) π (α k) (w k)
          (iter k ω)).1 - xStar‖ ^ 2 ∂playerPermMeasure n m ≤
        cA * ‖(iter k ω).1 - xStar‖ ^ 2 + cB * ‖disagreement (iter k ω).2 (iter k ω).1‖ ^ 2 +
          cC := fun ω ↦ by
    have hbdd := partialInfo_inner_boundedness hne hcomp hconv hR hG_nn hLy hG hlip_y
      (fun j ↦ canonEpochPerm n m j ω) α w q hq_nn hq_lt hα_nn hα_le hcontr x₀ y₀ hx₀ hy₀ k
    refine (MeasureTheory.integral_mono MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite fun π ↦ ?_).trans_eq
        (by rw [MeasureTheory.integral_const, probReal_univ, one_smul])
    refine (partialInfoEpoch_action_sq_le hm hne hcomp hconv hxStar hnash hdiff hconv_cost hR hLx
      hLy hG_nn hstrong hlip_x hlip_y hG π (hα_nn k) hq_nn hq_lt (hα_le k) (hcontr k)
      hbdd.1 hbdd.2.1 hη).trans_eq ?_
    dsimp only [iter, L, M_Y, s, c_Y, S_m, T_m, C_e, C_b, cA, cB, cC]; ring
  have hint_l : MeasureTheory.Integrable (fun ω : CanonProbSpace n m ↦
      ∫ π, ‖(partialInfoEpoch A Ω hne hcomp hconv (partialGrad f) π (α k) (w k)
        (iter k ω)).1 - xStar‖ ^ 2 ∂playerPermMeasure n m) (canonProbMeasure n m) := by
    simp_rw [iter, ← partialInfoIteratesPrefix_canon_eq A Ω hne hcomp hconv (partialGrad f) α w
      (x₀, y₀) k]
    exact integrable_canonPrefix_comp fun hist ↦
      ∫ π, ‖(partialInfoEpoch A Ω hne hcomp hconv (partialGrad f) π (α k) (w k)
        (partialInfoIteratesPrefix A Ω hne hcomp hconv (partialGrad f) α w (x₀, y₀) k hist)).1 -
        xStar‖ ^ 2 ∂playerPermMeasure n m
  have hint_a := (integrable_partialInfo_action_sq A Ω hne hcomp hconv (partialGrad f) α w
    (x₀, y₀) xStar k).const_mul cA
  have hint_b := (integrable_partialInfo_disagreement_sq A Ω hne hcomp hconv (partialGrad f) α w
    (x₀, y₀) k).const_mul cB
  calc A_seq (k + 1)
      = ∫ ω, ∫ π, ‖(partialInfoEpoch A Ω hne hcomp hconv (partialGrad f) π (α k) (w k)
            (iter k ω)).1 - xStar‖ ^ 2 ∂playerPermMeasure n m ∂canonProbMeasure n m :=
        integral_partialInfo_action_sq_succ A Ω hne hcomp hconv (partialGrad f) α w
          (x₀, y₀) xStar k
    _ ≤ ∫ ω, (cA * ‖(iter k ω).1 - xStar‖ ^ 2 +
            cB * ‖disagreement (iter k ω).2 (iter k ω).1‖ ^ 2 + cC) ∂canonProbMeasure n m :=
        MeasureTheory.integral_mono hint_l
          ((hint_a.add hint_b).add (MeasureTheory.integrable_const cC)) hpoint
    _ = cA * A_seq k + cB * B_seq k + cC := by
        have h1 := MeasureTheory.integral_add (hint_a.add hint_b)
          (MeasureTheory.integrable_const cC (μ := canonProbMeasure n m))
        have h2 := MeasureTheory.integral_add hint_a hint_b
        simp only [Pi.add_apply] at h1 h2
        rw [h1, h2, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const, probReal_univ, one_smul]
    _ = cA * A_seq k + (1 + η⁻¹) * α k ^ 2 * (C_e * α k ^ 2 + C_b * B_seq k) := by
        dsimp only [cB, cC]; ring

/-- **One-epoch decision-error contraction step (Appendix C)** specializing
$\eta = m\mu\alpha_k / (2(1 - m\mu\alpha_k))$. -/
theorem partialInfo_oneEpoch_action_contraction (hμ : 0 < μ) {q : ℝ} (hq_nn : 0 ≤ q)
    (hq_lt : q < 1) (α w : ℕ → ℝ) (hα_nn : ∀ j, 0 ≤ α j)
    (hα_bar : ∀ j, α j ≤ alphaBarY R Y n m q (G_R + max L_x L_y * Y))
    (hcontr : ∀ j, ∀ v : EuclideanSpace ℝ (Fin n × Fin n),
      ‖v - w j • WithLp.toLp 2 (networkMatrix A *ᵥ WithLp.ofLp v)‖ ≤ q * ‖v‖)
    {x₀ : EuclideanSpace ℝ (Fin n)} {y₀ : EuclideanSpace ℝ (Fin n × Fin n)}
    (hx₀ : x₀ ∈ jointActionSet Ω) (hy₀ : ‖disagreement y₀ x₀‖ ≤ Y) (k : ℕ)
    (hk_pos : 0 < α k)
    (hk_le : α k ≤ min (alphaBarY R Y n m q (G_R + max L_x L_y * Y))
      (min (μ / ((m : ℝ) * (max L_x L_y) ^ 2)) (1 / (2 * (m : ℝ) * μ)))) :
    let L := max L_x L_y; let M_Y := G_R + L * Y; let s := consensusS q
    let c_Y := consensusCY n q M_Y; let S_m := consensusSm m s; let T_m := consensusTm m s
    let C_e := epochDecisionCE m L M_Y c_Y T_m; let C_b := epochDecisionCB m L S_m
    let iter := fun j (ω : CanonProbSpace n m) ↦ partialInfoIterates A Ω hne hcomp hconv
      (partialGrad f) (fun i ↦ canonEpochPerm n m i ω) α w (x₀, y₀) j
    let A_seq := fun j ↦ ∫ ω, ‖(iter j ω).1 - xStar‖ ^ 2 ∂canonProbMeasure n m
    let B_seq := fun j ↦ ∫ ω, ‖disagreement (iter j ω).2 (iter j ω).1‖ ^ 2 ∂canonProbMeasure n m
    A_seq (k + 1) ≤ (1 - (m : ℝ) * μ * α k / 2) * A_seq k +
      (2 * C_e / ((m : ℝ) * μ)) * α k ^ 3 + (2 * C_b / ((m : ℝ) * μ)) * α k * B_seq k := by
  intro L M_Y s c_Y S_m T_m C_e C_b iter A_seq B_seq
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'; have hμ_ne : μ ≠ 0 := hμ.ne'
  have hα_ne : α k ≠ 0 := hk_pos.ne'
  have hk_lip : α k ≤ μ / ((m : ℝ) * L ^ 2) :=
    hk_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hk_mu : α k ≤ 1 / (2 * (m : ℝ) * μ) :=
    hk_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmμα_pos : 0 < (m : ℝ) * μ * α k := by positivity
  have hmμα_le : (m : ℝ) * μ * α k ≤ 1 / 2 := by
    have h1 := (le_div_iff₀ (by positivity : 0 < 2 * (m : ℝ) * μ)).mp hk_mu; linarith
  have h1m_pos : 0 < 1 - (m : ℝ) * μ * α k := by linarith
  have h1m_ne : 1 - (m : ℝ) * μ * α k ≠ 0 := h1m_pos.ne'
  set η := (m : ℝ) * μ * α k / (2 * (1 - (m : ℝ) * μ * α k))
  have hη : 0 < η := div_pos hmμα_pos (by positivity)
  have hrec := partialInfo_oneEpoch_action_recursion hm hne hcomp hconv hxStar hnash hdiff
    hconv_cost hR hLx hLy hG_nn hstrong hlip_x hlip_y hG hq_nn hq_lt α w hα_nn hα_bar hcontr
    hx₀ hy₀ k hη
  have hquad : 1 - 2 * (m : ℝ) * μ * α k + (m : ℝ) ^ 2 * L ^ 2 * α k ^ 2 ≤
      1 - (m : ℝ) * μ * α k := by
    by_cases hL0 : L = 0
    · simp only [hL0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        div_zero] at hk_lip; linarith
    · have h1 : α k * ((m : ℝ) * L ^ 2) ≤ μ :=
        (le_div_iff₀ (mul_pos hm_pos (sq_pos_of_ne_zero hL0))).mp hk_lip
      nlinarith [hm_pos.le, hk_pos.le]
  have hA_nn : 0 ≤ A_seq k := MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B_seq k := MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  have hs_ico := consensusS_mem_Ico hq_nn hq_lt; have hs_nn : 0 ≤ s := by linarith [hs_ico.1]
  have hCe_nn : 0 ≤ C_e := epochDecisionCE_nonneg m L M_Y
    (consensusCY_nonneg n hq_nn hq_lt M_Y) (consensusTm_nonneg m hs_nn)
  have hCb_nn : 0 ≤ C_b := epochDecisionCB_nonneg m L (consensusSm_nonneg m hs_nn hs_ico.2)
  have hη_id : (1 + η) * (1 - (m : ℝ) * μ * α k) = 1 - (m : ℝ) * μ * α k / 2 := by
    dsimp only [η]; field_simp; ring
  have hηi_le : 1 + η⁻¹ ≤ 2 / ((m : ℝ) * μ * α k) := by
    rw [show 1 + η⁻¹ = (2 - (m : ℝ) * μ * α k) / ((m : ℝ) * μ * α k) by
      dsimp only [η]; field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith) hmμα_pos.le
  have hterm1 : (1 + η) * (1 - 2 * (m : ℝ) * μ * α k + (m : ℝ) ^ 2 * L ^ 2 * α k ^ 2) *
      A_seq k ≤ (1 - (m : ℝ) * μ * α k / 2) * A_seq k := by
    rw [← hη_id]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hquad (by linarith : 0 ≤ 1 + η)) hA_nn
  have hterm2 : (1 + η⁻¹) * α k ^ 2 * (C_e * α k ^ 2 + C_b * B_seq k) ≤
      (2 * C_e / ((m : ℝ) * μ)) * α k ^ 3 + (2 * C_b / ((m : ℝ) * μ)) * α k * B_seq k := by
    have hmul := mul_le_mul_of_nonneg_right hηi_le
      (mul_nonneg (sq_nonneg (α k)) (add_nonneg (mul_nonneg hCe_nn (sq_nonneg (α k)))
        (mul_nonneg hCb_nn hB_nn)))
    calc (1 + η⁻¹) * α k ^ 2 * (C_e * α k ^ 2 + C_b * B_seq k)
        = (1 + η⁻¹) * (α k ^ 2 * (C_e * α k ^ 2 + C_b * B_seq k)) := by ring
      _ ≤ (2 / ((m : ℝ) * μ * α k)) * (α k ^ 2 * (C_e * α k ^ 2 + C_b * B_seq k)) := hmul
      _ = (2 * C_e / ((m : ℝ) * μ)) * α k ^ 3 + (2 * C_b / ((m : ℝ) * μ)) * α k * B_seq k := by
          field_simp
  linarith

end OneEpochActionVars
end OneEpochDecisionBound

end Papers.arxiv_2604_02858
