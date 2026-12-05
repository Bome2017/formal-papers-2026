module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aimin Guo, "Gaussian limits for non-cyclic
   and elementary abelian Sylow subgroups of the multiplicative group", arXiv:2611.13753 (v1),
   https://arxiv.org/abs/2611.13753v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_13753.Defs
public import Papers.arxiv_2611_13753.BernoulliAssociation
public import Papers.arxiv_2611_13753.ModelDependence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Characteristic Function Comparison via Bernoulli Association

Formalizes the threshold-coordinate linear transformation and the Bulinski--Suquet characteristic
function comparison inequality (`eq:blockCF`) from Section 6.5 of `arXiv:2611.13753v1`:
- `thresholdCoeffs` and `sum_mul_modelCoordInd_eq_sum_thresholdCoeffs`: rewriting linear
  combinations of exact-rank indicators `Z_{i,q}` in terms of monotone threshold indicators
  `X_{h,q}`;
- `norm_integral_exp_mid_sub_prod_le`: finite-set comparison between the joint characteristic
  function of mid-range blocks and the product of marginal block characteristic functions;
- `tendsto_norm_charFun_mid_sub_prod_zero`: asymptotic vanishing of the comparison error at the
  Gaussian normalization scale.

All statements build on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers under standard
Lean axioms.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology ArithmeticFunction unitInterval

namespace ProbabilityTheory

open ArithmeticFunction

section LinearTransform

/-- Threshold-coordinate coefficients `c_h` (`h ∈ Fin K ⊕ Unit`) expressing
`∑ i : Fin (K + 1), b i * modelCoordInd K y i q ω` as
`∑ h : Fin K ⊕ Unit, c h * modelThresholdInd y h q ω`. -/
def thresholdCoeffs (K : ℕ) (b : Fin (K + 1) → ℝ) : Fin K ⊕ Unit → ℝ
  | Sum.inl i =>
      if _hi0 : i.1 = 0 then
        b 0 + (if h2 : 2 < K + 1 then b ⟨2, h2⟩ else 0)
      else if _hi1 : i.1 + 1 = K then
        -b ⟨K, Nat.lt_succ_self K⟩
      else
        b ⟨i.1 + 2, by omega⟩ - b ⟨i.1 + 1, by omega⟩
  | Sum.inr () => b 1

lemma thresholdCoeffs_def (K : ℕ) (b : Fin (K + 1) → ℝ) :
    thresholdCoeffs K b = fun h ↦ match h with
      | Sum.inl i =>
          if _hi0 : i.1 = 0 then
            b 0 + (if h2 : 2 < K + 1 then b ⟨2, h2⟩ else 0)
          else if _hi1 : i.1 + 1 = K then
            -b ⟨K, Nat.lt_succ_self K⟩
          else
            b ⟨i.1 + 2, by omega⟩ - b ⟨i.1 + 1, by omega⟩
      | Sum.inr () => b 1 := by
  ext h
  cases h <;> rfl

@[simp, grind =]
lemma thresholdCoeffs_inl (K : ℕ) (b : Fin (K + 1) → ℝ) (i : Fin K) :
    thresholdCoeffs K b (Sum.inl i) =
      if _hi0 : i.1 = 0 then
        b 0 + (if h2 : 2 < K + 1 then b ⟨2, h2⟩ else 0)
      else if _hi1 : i.1 + 1 = K then
        -b ⟨K, Nat.lt_succ_self K⟩
      else
        b ⟨i.1 + 2, by omega⟩ - b ⟨i.1 + 1, by omega⟩ := rfl

@[simp, grind =]
lemma thresholdCoeffs_inr (K : ℕ) (b : Fin (K + 1) → ℝ) :
    thresholdCoeffs K b (Sum.inr ()) = b 1 := rfl

/-- Exact algebraic identity rewriting any linear combination `∑ i, b i * Z_{i,q}` of coordinate
indicators as `∑ h, thresholdCoeffs K b h * X_{h,q}` in the monotone threshold coordinates. -/
theorem sum_mul_modelCoordInd_eq_sum_thresholdCoeffs (K : ℕ) (_hK : 2 ≤ K)
    (b : Fin (K + 1) → ℝ) (y : ℝ) (q : ℕ) (ω : ↥(Nat.primesLE ⌊y⌋₊) → Bool) :
    ∑ i : Fin (K + 1), b i * modelCoordInd K y i q ω =
      ∑ h : Fin K ⊕ Unit, thresholdCoeffs K b h * modelThresholdInd y h q ω := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' _hK
  let T : ℕ → ℝ := fun k ↦ if k + 2 ≤ modelClassCountPlus y q ω then 1 else 0
  let Xcap : ℝ :=
    if 1 ≤ modelClassCountPlus y q ω ∧ 1 ≤ modelClassCountMinus y q ω then 1 else 0
  have hT_inl : ∀ i : Fin (m + 2), modelThresholdInd y (Sum.inl i) q ω = T i.1 := fun _ ↦ rfl
  have hX_inr : modelThresholdInd (K := m + 2) y (Sum.inr ()) q ω = Xcap := rfl
  have hZ0 : modelCoordInd (m + 2) y 0 q ω = T 0 := by
    rw [modelCoordInd_def]
    simp [T]
  have hZ1 : modelCoordInd (m + 2) y 1 q ω = Xcap := by
    rw [modelCoordInd_def]
    have h11 : (1 : Fin (m + 3)).1 = 1 :=
      Nat.mod_eq_of_lt (Nat.succ_lt_succ (Nat.succ_pos (m + 1)))
    rw [h11]
    simp [Xcap]
  have hZ_tail : ∀ i : Fin (m + 1),
      modelCoordInd (m + 2) y ⟨i.1 + 2, by omega⟩ q ω = T i.1 - T (i.1 + 1) := fun i ↦ by
    rw [modelCoordInd_def]
    have hne0 : (⟨i.1 + 2, by omega⟩ : Fin (m + 3)).1 ≠ 0 := by dsimp; omega
    have hne1 : (⟨i.1 + 2, by omega⟩ : Fin (m + 3)).1 ≠ 1 := by dsimp; omega
    simp only [hne0, ↓reduceIte, hne1, T]
    by_cases hle1 : i.1 + 2 ≤ modelClassCountPlus y q ω <;>
      by_cases hle2 : i.1 + 1 + 2 ≤ modelClassCountPlus y q ω <;>
      simp only [hle1, hle2, ↓reduceIte]
    · have hne : modelClassCountPlus y q ω ≠ i.1 + 2 := by omega
      simp [hne]
    · have heq : modelClassCountPlus y q ω = i.1 + 2 := by omega
      simp [heq]
    · omega
    · have hne : modelClassCountPlus y q ω ≠ i.1 + 2 := by omega
      simp [hne]
  have hLHS : ∑ i : Fin (m + 3), b i * modelCoordInd (m + 2) y i q ω =
      (b 0 + b ⟨2, by omega⟩) * T 0 + b 1 * Xcap +
        (∑ i : Fin m, (b ⟨i.1 + 3, by omega⟩ - b ⟨i.1 + 2, by omega⟩) * T (i.1 + 1)) +
        (-b ⟨m + 2, by omega⟩) * T (m + 1) := by
    rw [Fin.sum_univ_succ]
    have h0' : b 0 * modelCoordInd (m + 2) y 0 q ω = b 0 * T 0 := by rw [hZ0]
    rw [h0', Fin.sum_univ_succ]
    have h1' : b (Fin.succ 0) * modelCoordInd (m + 2) y (Fin.succ 0) q ω = b 1 * Xcap := by
      change b 1 * modelCoordInd (m + 2) y 1 q ω = b 1 * Xcap
      rw [hZ1]
    have htail_rew : (∑ i : Fin (m + 1),
          b (Fin.succ (Fin.succ i)) * modelCoordInd (m + 2) y (Fin.succ (Fin.succ i)) q ω) =
        ∑ i : Fin (m + 1), b ⟨i.1 + 2, by omega⟩ * (T i.1 - T (i.1 + 1)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heq : Fin.succ (Fin.succ i) = (⟨i.1 + 2, by omega⟩ : Fin (m + 3)) := by
        ext; simp
      rw [heq, hZ_tail i]
    rw [h1', htail_rew]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hsumA : (∑ i : Fin (m + 1), b ⟨i.1 + 2, by omega⟩ * T i.1) =
        b ⟨2, by omega⟩ * T 0 + ∑ i : Fin m, b ⟨i.1 + 3, by omega⟩ * T (i.1 + 1) := by
      rw [Fin.sum_univ_succ]
      rfl
    have hsumB : (∑ i : Fin (m + 1), b ⟨i.1 + 2, by omega⟩ * T (i.1 + 1)) =
        (∑ i : Fin m, b ⟨i.1 + 2, by omega⟩ * T (i.1 + 1)) +
          b ⟨m + 2, by omega⟩ * T (m + 1) := by
      rw [Fin.sum_univ_castSucc]
      rfl
    rw [hsumA, hsumB]
    have hdiff : (∑ i : Fin m, b ⟨i.1 + 3, by omega⟩ * T (i.1 + 1)) -
        (∑ i : Fin m, b ⟨i.1 + 2, by omega⟩ * T (i.1 + 1)) =
        ∑ i : Fin m, (b ⟨i.1 + 3, by omega⟩ - b ⟨i.1 + 2, by omega⟩) * T (i.1 + 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have hRHS : (∑ h : Fin (m + 2) ⊕ Unit,
        thresholdCoeffs (m + 2) b h * modelThresholdInd y h q ω) =
      (b 0 + b ⟨2, by omega⟩) * T 0 + b 1 * Xcap +
        (∑ i : Fin m, (b ⟨i.1 + 3, by omega⟩ - b ⟨i.1 + 2, by omega⟩) * T (i.1 + 1)) +
        (-b ⟨m + 2, by omega⟩) * T (m + 1) := by
    rw [Fintype.sum_sum_type,
      Fintype.sum_unique (fun u : Unit ↦
        thresholdCoeffs (m + 2) b (Sum.inr u) * modelThresholdInd y (Sum.inr u) q ω),
      Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h_inr : thresholdCoeffs (m + 2) b (Sum.inr (default : Unit)) *
        modelThresholdInd (K := m + 2) y (Sum.inr (default : Unit)) q ω = b 1 * Xcap := by
      change thresholdCoeffs (m + 2) b (Sum.inr ()) *
          modelThresholdInd (K := m + 2) y (Sum.inr ()) q ω = b 1 * Xcap
      rw [thresholdCoeffs_inr, hX_inr]
    have hc0 : thresholdCoeffs (m + 2) b (Sum.inl 0) = b 0 + b ⟨2, by omega⟩ := by
      rw [thresholdCoeffs_inl, dite_eq_left_of_eq_true (eq_true (Fin.val_zero _)),
        dite_eq_left_of_eq_true (eq_true (by omega : 2 < m + 2 + 1))]
    have hc_last : thresholdCoeffs (m + 2) b (Sum.inl (Fin.succ (Fin.last m))) =
        -b ⟨m + 2, by omega⟩ := by
      have hne0 : (Fin.succ (Fin.last m) : Fin (m + 2)).1 ≠ 0 := by simp
      have hlast : (Fin.succ (Fin.last m) : Fin (m + 2)).1 + 1 = m + 2 := by simp
      rw [thresholdCoeffs_inl, dite_eq_right_of_eq_false (eq_false hne0),
        dite_eq_left_of_eq_true (eq_true hlast)]
    have hc_mid : ∑ i : Fin m,
        thresholdCoeffs (m + 2) b (Sum.inl (Fin.succ (Fin.castSucc i))) *
          modelThresholdInd y (Sum.inl (Fin.succ (Fin.castSucc i))) q ω =
        ∑ i : Fin m, (b ⟨i.1 + 3, by omega⟩ - b ⟨i.1 + 2, by omega⟩) * T (i.1 + 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hne0 : (Fin.succ (Fin.castSucc i) : Fin (m + 2)).1 ≠ 0 := by simp
      have hneL : (Fin.succ (Fin.castSucc i) : Fin (m + 2)).1 + 1 ≠ m + 2 := by
        simp; omega
      have hc : thresholdCoeffs (m + 2) b (Sum.inl (Fin.succ (Fin.castSucc i))) =
          b ⟨i.1 + 3, by omega⟩ - b ⟨i.1 + 2, by omega⟩ := by
        rw [thresholdCoeffs_inl, dite_eq_right_of_eq_false (eq_false hne0),
          dite_eq_right_of_eq_false (eq_false hneL)]
        congr 2
      rw [hc, hT_inl]
      rfl
    rw [h_inr, hc0, hc_last, hT_inl, hT_inl, hc_mid]
    simp only [Fin.val_zero, Fin.val_succ, Fin.val_last]
    ring
  exact hLHS.trans hRHS.symm

end LinearTransform

section CFComparison

/-- Lipschitz bound for the complex exponential on the imaginary axis:
`‖exp (i u) - exp (i v)‖ ≤ |u - v|` for `u, v : ℝ`. -/
theorem norm_exp_I_mul_sub_exp_I_mul_le (u v : ℝ) :
    ‖Complex.exp (Complex.I * (u : ℂ)) -
      Complex.exp (Complex.I * (v : ℂ))‖ ≤ |u - v| := by
  have hfac : Complex.exp (Complex.I * (u : ℂ)) - Complex.exp (Complex.I * (v : ℂ)) =
      Complex.exp (Complex.I * (v : ℂ)) *
        (Complex.exp (Complex.I * ((u - v : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add]
    push_cast
    ring_nf
  have hnorm1 : ‖Complex.exp (Complex.I * (v : ℂ))‖ = 1 := by
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I v
  rw [hfac, norm_mul, hnorm1, one_mul]
  simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := u - v)

private lemma monotone_modelThresholdInd_cf {K : ℕ} (y : ℝ) (h : Fin K ⊕ Unit) (q : ℕ) :
    Monotone (modelThresholdInd y h q) := by
  intro ω₁ ω₂ hle
  have hle_plus : modelClassCountPlus y q ω₁ ≤ modelClassCountPlus y q ω₂ := by
    rw [modelClassCountPlus_def, modelClassCountPlus_def]
    refine Finset.card_le_card fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨hp.1, ?_⟩
    have h1 : true ≤ ω₂ p := hp.2 ▸ hle p
    cases hω : ω₂ p with
    | true => rfl
    | false => rw [hω] at h1; exact absurd h1 (by decide)
  have hle_minus : modelClassCountMinus y q ω₁ ≤ modelClassCountMinus y q ω₂ := by
    rw [modelClassCountMinus_def, modelClassCountMinus_def]
    refine Finset.card_le_card fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨hp.1, ?_⟩
    have h1 : true ≤ ω₂ p := hp.2 ▸ hle p
    cases hω : ω₂ p with
    | true => rfl
    | false => rw [hω] at h1; exact absurd h1 (by decide)
  cases h with
  | inl i =>
      simp only [modelThresholdInd_def]
      split_ifs <;> first | exact le_rfl | omega | norm_num
  | inr u =>
      simp only [modelThresholdInd_def]
      split_ifs <;> first | exact le_rfl | omega | norm_num

private lemma norm_exp_block_step_le (K : ℕ) (y : ℝ) (c : Fin K ⊕ Unit → ℝ)
    (m : ℕ → ℝ) (t : ℝ) (q : ℕ) (s : Finset ℕ) :
    let P : Measure (↥(Nat.primesLE ⌊y⌋₊) → Bool) := bernoulliPrimeMeasure y
    let E : ℕ → (↥(Nat.primesLE ⌊y⌋₊) → Bool) → ℂ := fun r ω ↦
      Complex.exp (Complex.I *
        (t * (∑ h : Fin K ⊕ Unit, c h * modelThresholdInd y h r ω - m r)))
    ‖(∫ ω, E q ω * (∏ ℓ ∈ s, E ℓ ω) ∂P) -
        (∫ ω, E q ω ∂P) * (∫ ω, (∏ ℓ ∈ s, E ℓ ω) ∂P)‖ ≤
      4 * t ^ 2 * ∑ ℓ ∈ s, ∑ h : Fin K ⊕ Unit, ∑ j : Fin K ⊕ Unit,
        |c h * c j| * cov[modelThresholdInd y h q, modelThresholdInd y j ℓ; P] := by
  intro P E
  let κ := ↥(Nat.primesLE ⌊y⌋₊)
  let θ : κ → I := fun p ↦ primeInvUnitInterval p.1
  let ι₁ := Fin K ⊕ Unit
  let ι₂ := ↥s × (Fin K ⊕ Unit)
  let U : ι₁ → (κ → Bool) → ℝ := fun h ω ↦ modelThresholdInd y h q ω
  let V : ι₂ → (κ → Bool) → ℝ := fun p ω ↦ modelThresholdInd y p.2 p.1.1 ω
  let a : ι₁ → ℝ := fun h ↦ |t| * |c h|
  let d : ι₂ → ℝ := fun p ↦ |t| * |c p.2|
  let F : (ι₁ → ℝ) → ℂ := fun u ↦
    Complex.exp (Complex.I * (t * (∑ h, c h * u h - m q)))
  let G : (ι₂ → ℝ) → ℂ := fun v ↦
    Complex.exp (Complex.I * (t * ∑ ℓ : ↥s, (∑ j, c j * v (ℓ, j) - m ℓ.1)))
  have hU : ∀ h, Monotone (U h) := fun h ↦ monotone_modelThresholdInd_cf y h q
  have hV : ∀ p : ι₂, Monotone (V p) := fun p ↦ monotone_modelThresholdInd_cf y p.2 p.1.1
  have ha : ∀ h, 0 ≤ a h := fun h ↦ mul_nonneg (abs_nonneg t) (abs_nonneg (c h))
  have hd : ∀ p : ι₂, 0 ≤ d p := fun p ↦ mul_nonneg (abs_nonneg t) (abs_nonneg (c p.2))
  have hF : ∀ u u', ‖F u - F u'‖ ≤ ∑ h, a h * |u h - u' h| := fun u u' ↦ by
    dsimp [F]
    simp_rw [← Complex.ofReal_sub, ← Complex.ofReal_mul]
    refine (norm_exp_I_mul_sub_exp_I_mul_le _ _).trans ?_
    have hdiff : t * (∑ h, c h * u h - m q) - t * (∑ h, c h * u' h - m q) =
        t * ∑ h, c h * (u h - u' h) := by
      rw [← mul_sub, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun h _ ↦ ?_; ring
    rw [hdiff, abs_mul]
    calc |t| * |∑ h, c h * (u h - u' h)|
        ≤ |t| * ∑ h, |c h * (u h - u' h)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg t)
      _ = ∑ h, a h * |u h - u' h| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          rw [abs_mul, mul_assoc]
  have hG : ∀ v v', ‖G v - G v'‖ ≤ ∑ p : ι₂, d p * |v p - v' p| := fun v v' ↦ by
    dsimp only [G]
    simp_rw [← Complex.ofReal_mul]
    refine (norm_exp_I_mul_sub_exp_I_mul_le _ _).trans ?_
    have hdiff : (t * ∑ ℓ : ↥s, (∑ j, c j * v (ℓ, j) - m ℓ.1)) -
          (t * ∑ ℓ : ↥s, (∑ j, c j * v' (ℓ, j) - m ℓ.1)) =
        t * ∑ ℓ : ↥s, ∑ j, c j * (v (ℓ, j) - v' (ℓ, j)) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    rw [hdiff, abs_mul]
    calc |t| * |∑ ℓ : ↥s, ∑ j, c j * (v (ℓ, j) - v' (ℓ, j))|
        ≤ |t| * ∑ ℓ : ↥s, |∑ j, c j * (v (ℓ, j) - v' (ℓ, j))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg t)
      _ ≤ |t| * ∑ ℓ : ↥s, ∑ j, |c j * (v (ℓ, j) - v' (ℓ, j))| :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun ℓ _ ↦ Finset.abs_sum_le_sum_abs _ _) (abs_nonneg t)
      _ = ∑ ℓ : ↥s, ∑ j, (|t| * |c j|) * |v (ℓ, j) - v' (ℓ, j)| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [abs_mul, mul_assoc]
      _ = ∑ p : ι₂, d p * |v p - v' p| :=
          (Fintype.sum_prod_type (fun p : ι₂ ↦ d p * |v p - v' p|)).symm
  have hbound := norm_cov_complex_comp_le_four_mul_sum_cov θ U V hU hV a d ha hd F G hF hG
  have hP_eq : (Measure.pi fun k ↦ bernoulliMeasure true false (θ k)) = P := rfl
  have hF_eq : ∀ ω, F (fun h ↦ U h ω) = E q ω := fun _ ↦ rfl
  have hG_eq : ∀ ω, G (fun p ↦ V p ω) = ∏ ℓ ∈ s, E ℓ ω := fun ω ↦ by
    dsimp only [G, V]
    rw [← Complex.ofReal_mul, Finset.mul_sum, Complex.ofReal_sum, Finset.mul_sum,
      Complex.exp_sum]
    calc ∏ ℓ : ↥s, Complex.exp
          (Complex.I * ↑(t * (∑ j, c j * modelThresholdInd y j ℓ.1 ω - m ℓ.1)))
        = ∏ ℓ : ↥s, E ℓ.1 ω := by
            refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
            dsimp only [E]
            congr 2
            push_cast
            ring
      _ = ∏ ℓ ∈ s, E ℓ ω := Finset.prod_coe_sort s (fun ℓ ↦ E ℓ ω)
  rw [hP_eq] at hbound
  simp_rw [hF_eq, hG_eq] at hbound
  refine hbound.trans_eq ?_
  have hrhs : (4 * ∑ h : ι₁, ∑ p : ι₂,
        (|t| * |c h|) * (|t| * |c p.2|) * cov[U h, V p; P]) =
      4 * t ^ 2 * ∑ ℓ ∈ s, ∑ h : Fin K ⊕ Unit, ∑ j : Fin K ⊕ Unit,
        |c h * c j| * cov[modelThresholdInd y h q, modelThresholdInd y j ℓ; P] := by
    have hprod_sum : ∀ h : ι₁,
        (∑ p : ι₂, (|t| * |c h|) * (|t| * |c p.2|) * cov[U h, V p; P]) =
          t ^ 2 * ∑ ℓ : ↥s, ∑ j : Fin K ⊕ Unit,
            |c h * c j| * cov[modelThresholdInd y h q, modelThresholdInd y j ℓ.1; P] := by
      intro h
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have htc : (|t| * |c h|) * (|t| * |c j|) = t ^ 2 * |c h * c j| := by
        calc (|t| * |c h|) * (|t| * |c j|) = (|t| * |t|) * (|c h| * |c j|) := by ring
          _ = t ^ 2 * |c h * c j| := by rw [← sq, sq_abs, abs_mul]
      rw [htc, mul_assoc]
    simp_rw [hprod_sum, ← Finset.mul_sum]
    rw [← mul_assoc, Finset.sum_comm]
    congr 1
    exact Finset.sum_coe_sort s fun ℓ ↦ ∑ h : Fin K ⊕ Unit, ∑ j : Fin K ⊕ Unit,
      |c h * c j| * cov[modelThresholdInd y h q, modelThresholdInd y j ℓ; P]
  exact hrhs

/-- **Bulinski--Suquet characteristic-function comparison inequality (`eq:blockCF`)**:
for any finite set `Q_md` of primes, any threshold coefficients `c`, any centering constants `m`,
and any `t : ℝ`, the distance between the joint characteristic function of the centered block sums
and the product of marginal block characteristic functions is at most
`2 * t ^ 2 * ∑_{q ≠ ℓ} ∑_{h, j} |c_h c_j| Cov(X_{h,q}, X_{j,ℓ})`. -/
theorem norm_integral_exp_mid_sub_prod_le (K : ℕ) (_hK : 1 ≤ K) (y : ℝ)
    (Q_md : Finset ℕ) (c : Fin K ⊕ Unit → ℝ) (m : ℕ → ℝ) (t : ℝ) :
    let P : Measure (↥(Nat.primesLE ⌊y⌋₊) → Bool) := bernoulliPrimeMeasure y
    ‖(∫ ω, Complex.exp (Complex.I * (t * ∑ q ∈ Q_md,
          (∑ h : Fin K ⊕ Unit, c h * modelThresholdInd y h q ω - m q))) ∂P) -
        ∏ q ∈ Q_md, ∫ ω, Complex.exp (Complex.I * (t *
          (∑ h : Fin K ⊕ Unit, c h * modelThresholdInd y h q ω - m q))) ∂P‖ ≤
      2 * t ^ 2 * ∑ q ∈ Q_md, ∑ ℓ ∈ Q_md, (if q ≠ ℓ then
        ∑ h : Fin K ⊕ Unit, ∑ j : Fin K ⊕ Unit,
          |c h * c j| * cov[modelThresholdInd y h q, modelThresholdInd y j ℓ; P]
      else 0) := by
  classical
  intro P
  let E : ℕ → (↥(Nat.primesLE ⌊y⌋₊) → Bool) → ℂ := fun r ω ↦
    Complex.exp (Complex.I * (t * (∑ h : Fin K ⊕ Unit, c h * modelThresholdInd y h r ω - m r)))
  let Φ : ℕ → ℕ → ℝ := fun q ℓ ↦
    ∑ h : Fin K ⊕ Unit, ∑ j : Fin K ⊕ Unit,
      |c h * c j| * cov[modelThresholdInd y h q, modelThresholdInd y j ℓ; P]
  have hΦ_symm : ∀ q ℓ, Φ q ℓ = Φ ℓ q := fun q ℓ ↦ by
    dsimp [Φ]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    rw [mul_comm (c h) (c j), covariance_comm]
  have hE_norm : ∀ r ω, ‖E r ω‖ = 1 := fun r ω ↦ by
    dsimp [E]
    rw [← Complex.ofReal_sub, ← Complex.ofReal_mul, mul_comm Complex.I _]
    exact Complex.norm_exp_ofReal_mul_I _
  have h_intE_norm_le : ∀ r, ‖∫ ω, E r ω ∂P‖ ≤ 1 := fun r ↦ by
    calc ‖∫ ω, E r ω ∂P‖ ≤ ∫ ω, ‖E r ω‖ ∂P := norm_integral_le_integral_norm _
      _ = ∫ _ω, (1 : ℝ) ∂P := by simp_rw [hE_norm]
      _ = 1 := by simp
  have hsum_eq : ∀ s : Finset ℕ,
      (∫ ω, Complex.exp (Complex.I * (t * ∑ q ∈ s,
          (∑ h : Fin K ⊕ Unit, c h * modelThresholdInd y h q ω - m q))) ∂P) =
        ∫ ω, (∏ q ∈ s, E q ω) ∂P := fun s ↦ by
    refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
    dsimp only
    rw [Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum, Complex.exp_sum]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    dsimp [E]
    congr 2
    push_cast
    ring
  rw [hsum_eq Q_md]
  induction Q_md using Finset.induction_on with
  | empty =>
      simp
  | @insert q s hq ih =>
      have hprod_fun : (fun ω ↦ ∏ r ∈ insert q s, E r ω) =
          fun ω ↦ E q ω * ∏ ℓ ∈ s, E ℓ ω := by
        ext ω; exact Finset.prod_insert hq
      rw [hprod_fun, Finset.prod_insert hq]
      let A : ℂ := ∫ ω, E q ω * ∏ ℓ ∈ s, E ℓ ω ∂P
      let B : ℂ := ∫ ω, E q ω ∂P
      let D : ℂ := ∫ ω, ∏ ℓ ∈ s, E ℓ ω ∂P
      let C : ℂ := ∏ ℓ ∈ s, ∫ ω, E ℓ ω ∂P
      have hsplit : A - B * C = (A - B * D) + B * (D - C) := by ring
      have htri : ‖A - B * C‖ ≤ ‖A - B * D‖ + ‖D - C‖ := by
        rw [hsplit]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (h_intE_norm_le q)
      have hstep := norm_exp_block_step_le K y c m t q s
      have hrhs_insert : (2 * t ^ 2 * ∑ x ∈ insert q s, ∑ y' ∈ insert q s,
            (if x ≠ y' then Φ x y' else 0)) =
          4 * t ^ 2 * (∑ ℓ ∈ s, Φ q ℓ) +
            2 * t ^ 2 * ∑ x ∈ s, ∑ y' ∈ s, (if x ≠ y' then Φ x y' else 0) := by
        have hdiag : (if q ≠ q then Φ q q else 0) = 0 := by simp
        have h1 : (∑ y' ∈ insert q s, (if q ≠ y' then Φ q y' else 0)) =
            ∑ ℓ ∈ s, Φ q ℓ := by
          rw [Finset.sum_insert hq, hdiag, zero_add]
          refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
          have hne : q ≠ ℓ := fun h ↦ hq (h ▸ hℓ)
          simp [hne]
        have h2 : (∑ x ∈ s, ∑ y' ∈ insert q s, (if x ≠ y' then Φ x y' else 0)) =
            (∑ x ∈ s, Φ x q) +
              ∑ x ∈ s, ∑ y' ∈ s, (if x ≠ y' then Φ x y' else 0) := by
          have hinner : ∀ x ∈ s, (∑ y' ∈ insert q s, (if x ≠ y' then Φ x y' else 0)) =
              Φ x q + ∑ y' ∈ s, (if x ≠ y' then Φ x y' else 0) := fun x hx ↦ by
            rw [Finset.sum_insert hq]
            have hne : x ≠ q := fun h ↦ hq (h ▸ hx)
            simp [hne]
          rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
        have hsym : (∑ x ∈ s, Φ x q) = ∑ ℓ ∈ s, Φ q ℓ :=
          Finset.sum_congr rfl fun ℓ _ ↦ hΦ_symm ℓ q
        rw [Finset.sum_insert hq, h1, h2, hsym]
        ring
      rw [hrhs_insert]
      exact htri.trans (add_le_add hstep ih)

private lemma tendsto_sum_nhds_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hit ih =>
      have hi : Tendsto (f i) atTop (𝓝 0) := hf i (Finset.mem_insert_self i t)
      have ht : Tendsto (fun x ↦ ∑ j ∈ t, f j x) atTop (𝓝 0) :=
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      simpa only [Finset.sum_insert hit, add_zero] using hi.add ht

/-- **Asymptotic Gaussian-scale comparison error (`eq:blockCF`)**:
at the scaling `√(log_3 x / log_2 x)`, the distance between the joint characteristic function of
centered mid-range blocks `z(x) ≤ q ≤ Q(x)` and the product of marginal block characteristic
functions converges to `0` as `x → ∞`. -/
theorem tendsto_norm_charFun_mid_sub_prod_zero (K : ℕ) (hK : 2 ≤ K)
    (b : Fin (K + 1) → ℝ) (t : ℝ) :
    let Q_md : ℝ → Finset ℕ := fun x ↦
      (Nat.primesLE ⌊cutoffQ x⌋₊).filter (fun q : ℕ ↦ 5 ≤ q ∧ cutoffZ x ≤ (q : ℝ))
    let scale : ℝ → ℝ := fun x ↦ Real.sqrt (Real.iterLog 3 x / Real.iterLog 2 x)
    let m_q : ℝ → ℕ → ℝ := fun x q ↦
      ∫ ω, (∑ i : Fin (K + 1), b i * modelCoordInd K (cutoffY x) i q ω)
        ∂bernoulliPrimeMeasure (cutoffY x)
    Tendsto (fun x : ℝ ↦
      ‖(∫ ω, Complex.exp (Complex.I * (t * (scale x * ∑ q ∈ Q_md x,
          (∑ i : Fin (K + 1), b i * modelCoordInd K (cutoffY x) i q ω - m_q x q))))
          ∂bernoulliPrimeMeasure (cutoffY x)) -
        ∏ q ∈ Q_md x, ∫ ω, Complex.exp (Complex.I * (t * (scale x *
          (∑ i : Fin (K + 1), b i * modelCoordInd K (cutoffY x) i q ω - m_q x q))))
          ∂bernoulliPrimeMeasure (cutoffY x)‖) atTop (𝓝 0) := by
  intro Q_md scale m_q
  let c : Fin K ⊕ Unit → ℝ := thresholdCoeffs K b
  let U_bd : ℝ → ℝ := fun x ↦
    ∑ h : Fin K ⊕ Unit, ∑ j : Fin K ⊕ Unit, (2 * t ^ 2 * |c h * c j|) *
      ((Real.iterLog 3 x / Real.iterLog 2 x) *
        ∑ q ∈ Q_md x, ∑ ℓ ∈ Q_md x,
          if q ≠ ℓ then
            cov[modelThresholdInd (cutoffY x) h q, modelThresholdInd (cutoffY x) j ℓ;
              bernoulliPrimeMeasure (cutoffY x)]
          else 0)
  have hU_lim : Tendsto U_bd atTop (𝓝 0) := by
    refine tendsto_sum_nhds_zero Finset.univ _ fun h _ ↦
      tendsto_sum_nhds_zero Finset.univ _ fun j _ ↦ ?_
    have ht := (tendsto_sum_offdiag_cov_modelThresholdInd K (by omega) h j).const_mul
      (2 * t ^ 2 * |c h * c j|)
    simpa only [mul_zero] using ht
  have hle : ∀ᶠ x : ℝ in atTop,
      ‖(∫ ω, Complex.exp (Complex.I * (t * (scale x * ∑ q ∈ Q_md x,
          (∑ i : Fin (K + 1), b i * modelCoordInd K (cutoffY x) i q ω - m_q x q))))
          ∂bernoulliPrimeMeasure (cutoffY x)) -
        ∏ q ∈ Q_md x, ∫ ω, Complex.exp (Complex.I * (t * (scale x *
          (∑ i : Fin (K + 1), b i * modelCoordInd K (cutoffY x) i q ω - m_q x q))))
          ∂bernoulliPrimeMeasure (cutoffY x)‖ ≤ U_bd x := by
    filter_upwards [(Real.tendsto_iterLog_atTop 2).eventually_gt_atTop 0,
      (Real.tendsto_iterLog_atTop 3).eventually_gt_atTop 0] with x hl2 hl3
    let ts : ℝ := t * scale x
    have h_eq1 : (∫ ω, Complex.exp (Complex.I * (t * (scale x * ∑ q ∈ Q_md x,
          (∑ i : Fin (K + 1), b i * modelCoordInd K (cutoffY x) i q ω - m_q x q))))
          ∂bernoulliPrimeMeasure (cutoffY x)) =
        ∫ ω, Complex.exp (Complex.I * (ts * ∑ q ∈ Q_md x,
          (∑ h : Fin K ⊕ Unit, c h * modelThresholdInd (cutoffY x) h q ω - m_q x q)))
          ∂bernoulliPrimeMeasure (cutoffY x) := by
      refine integral_congr_ae (ae_of_all _ fun ω ↦
        congrArg (fun z : ℂ ↦ Complex.exp (Complex.I * z)) ?_)
      have hsum_q : ∑ q ∈ Q_md x,
            (∑ i : Fin (K + 1), b i * modelCoordInd K (cutoffY x) i q ω - m_q x q) =
          ∑ q ∈ Q_md x,
            (∑ h : Fin K ⊕ Unit, c h * modelThresholdInd (cutoffY x) h q ω - m_q x q) :=
        Finset.sum_congr rfl fun q _ ↦ by
          rw [sum_mul_modelCoordInd_eq_sum_thresholdCoeffs K hK b (cutoffY x) q ω]
      have hreal : t * (scale x * ∑ q ∈ Q_md x,
            (∑ i : Fin (K + 1), b i * modelCoordInd K (cutoffY x) i q ω - m_q x q)) =
          ts * ∑ q ∈ Q_md x,
            (∑ h : Fin K ⊕ Unit, c h * modelThresholdInd (cutoffY x) h q ω - m_q x q) := by
        rw [hsum_q, mul_assoc]
      have hcplx := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
      simpa only [Complex.ofReal_mul] using hcplx
    have h_eq2 : (∏ q ∈ Q_md x, ∫ ω, Complex.exp (Complex.I * (t * (scale x *
          (∑ i : Fin (K + 1), b i * modelCoordInd K (cutoffY x) i q ω - m_q x q))))
          ∂bernoulliPrimeMeasure (cutoffY x)) =
        ∏ q ∈ Q_md x, ∫ ω, Complex.exp (Complex.I * (ts *
          (∑ h : Fin K ⊕ Unit, c h * modelThresholdInd (cutoffY x) h q ω - m_q x q)))
          ∂bernoulliPrimeMeasure (cutoffY x) := by
      refine Finset.prod_congr rfl fun q _ ↦ integral_congr_ae (ae_of_all _ fun ω ↦
        congrArg (fun z : ℂ ↦ Complex.exp (Complex.I * z)) ?_)
      have hreal : t * (scale x *
            (∑ i : Fin (K + 1), b i * modelCoordInd K (cutoffY x) i q ω - m_q x q)) =
          ts *
            (∑ h : Fin K ⊕ Unit, c h * modelThresholdInd (cutoffY x) h q ω - m_q x q) := by
        rw [sum_mul_modelCoordInd_eq_sum_thresholdCoeffs K hK b (cutoffY x) q ω, mul_assoc]
      have hcplx := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
      simpa only [Complex.ofReal_mul, Complex.ofReal_sub] using hcplx
    rw [h_eq1, h_eq2]
    have hcf := norm_integral_exp_mid_sub_prod_le K (by omega) (cutoffY x) (Q_md x) c
      (m_q x) ts
    refine hcf.trans_eq ?_
    have hsq : ts ^ 2 = t ^ 2 * (Real.iterLog 3 x / Real.iterLog 2 x) := by
      dsimp only [ts, scale]
      rw [mul_pow, Real.sq_sqrt (div_nonneg hl3.le hl2.le)]
    rw [hsq]
    dsimp only [U_bd]
    have hswap1 : (∑ q ∈ Q_md x, ∑ ℓ ∈ Q_md x, (if q ≠ ℓ then
          ∑ h : Fin K ⊕ Unit, ∑ j : Fin K ⊕ Unit,
            |c h * c j| * cov[modelThresholdInd (cutoffY x) h q,
              modelThresholdInd (cutoffY x) j ℓ; bernoulliPrimeMeasure (cutoffY x)]
          else 0)) =
        ∑ h : Fin K ⊕ Unit, ∑ j : Fin K ⊕ Unit, |c h * c j| *
          ∑ q ∈ Q_md x, ∑ ℓ ∈ Q_md x,
            if q ≠ ℓ then
              cov[modelThresholdInd (cutoffY x) h q, modelThresholdInd (cutoffY x) j ℓ;
                bernoulliPrimeMeasure (cutoffY x)]
            else 0 := by
      have hite : ∀ q ℓ : ℕ,
          (if q ≠ ℓ then ∑ h : Fin K ⊕ Unit, ∑ j : Fin K ⊕ Unit,
            |c h * c j| * cov[modelThresholdInd (cutoffY x) h q,
              modelThresholdInd (cutoffY x) j ℓ; bernoulliPrimeMeasure (cutoffY x)] else 0) =
          ∑ h : Fin K ⊕ Unit, ∑ j : Fin K ⊕ Unit, |c h * c j| *
            (if q ≠ ℓ then cov[modelThresholdInd (cutoffY x) h q,
              modelThresholdInd (cutoffY x) j ℓ; bernoulliPrimeMeasure (cutoffY x)] else 0) :=
        fun q ℓ ↦ by
          by_cases hne : q ≠ ℓ <;> simp [hne]
      simp_rw [hite]
      calc (∑ q ∈ Q_md x, ∑ ℓ ∈ Q_md x, ∑ h : Fin K ⊕ Unit, ∑ j : Fin K ⊕ Unit,
              |c h * c j| * (if q ≠ ℓ then cov[modelThresholdInd (cutoffY x) h q,
                modelThresholdInd (cutoffY x) j ℓ; bernoulliPrimeMeasure (cutoffY x)] else 0))
          = ∑ q ∈ Q_md x, ∑ h : Fin K ⊕ Unit, ∑ ℓ ∈ Q_md x, ∑ j : Fin K ⊕ Unit,
              |c h * c j| * (if q ≠ ℓ then cov[modelThresholdInd (cutoffY x) h q,
                modelThresholdInd (cutoffY x) j ℓ; bernoulliPrimeMeasure (cutoffY x)] else 0) :=
            Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm
        _ = ∑ h : Fin K ⊕ Unit, ∑ q ∈ Q_md x, ∑ ℓ ∈ Q_md x, ∑ j : Fin K ⊕ Unit,
              |c h * c j| * (if q ≠ ℓ then cov[modelThresholdInd (cutoffY x) h q,
                modelThresholdInd (cutoffY x) j ℓ; bernoulliPrimeMeasure (cutoffY x)] else 0) :=
            Finset.sum_comm
        _ = ∑ h : Fin K ⊕ Unit, ∑ q ∈ Q_md x, ∑ j : Fin K ⊕ Unit, ∑ ℓ ∈ Q_md x,
              |c h * c j| * (if q ≠ ℓ then cov[modelThresholdInd (cutoffY x) h q,
                modelThresholdInd (cutoffY x) j ℓ; bernoulliPrimeMeasure (cutoffY x)] else 0) :=
            Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm
        _ = ∑ h : Fin K ⊕ Unit, ∑ j : Fin K ⊕ Unit, ∑ q ∈ Q_md x, ∑ ℓ ∈ Q_md x,
              |c h * c j| * (if q ≠ ℓ then cov[modelThresholdInd (cutoffY x) h q,
                modelThresholdInd (cutoffY x) j ℓ; bernoulliPrimeMeasure (cutoffY x)] else 0) :=
            Finset.sum_congr rfl fun h _ ↦ Finset.sum_comm
        _ = ∑ h : Fin K ⊕ Unit, ∑ j : Fin K ⊕ Unit, |c h * c j| *
              ∑ q ∈ Q_md x, ∑ ℓ ∈ Q_md x,
                if q ≠ ℓ then cov[modelThresholdInd (cutoffY x) h q,
                  modelThresholdInd (cutoffY x) j ℓ;
                  bernoulliPrimeMeasure (cutoffY x)] else 0 := by
            refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hswap1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU_lim
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hle

end CFComparison

end ProbabilityTheory

end
