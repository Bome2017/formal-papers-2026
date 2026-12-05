module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pachara Sawettamalya, Huacheng Yu,
   "Gap-Majority Lemmas in Communication Complexity", arXiv:2607.07396,
   https://arxiv.org/abs/2607.07396. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2607_07396.DirectSumRound
public import CslibFrontier.Probability.Hellinger
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.Entropy.Fano
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Information Helpers and Fixed-Weight Indexing Lower Bound

This module provides shared KL/Hellinger, conditional-independence, and Fano lemmas together with
**Theorem 6.2 (`thm:ind_info_lb`)** of Sawettamalya–Yu,
*Gap-Majority Lemmas in Communication Complexity* (`arXiv:2607.07396`):

- `two_mul_hellingerSq_le_sum_mul_log_div`, `half_hellingerSq_le_mutualInfo_bool`,
  `condMutualInfo_le_of_condIndep`, `sum_condMutualInfo_le_pi`, `condMutualInfo_X_out_eq_zero`,
  `binEntropy_div_log_two_le`.
- `FixedWeightVec`, `FixedWeightInd`, `encodePairedVec`, `indDist`, `indDist_balanced`.
- **Theorem 6.2 (`thm:ind_info_lb`)**: `ind_info_lb`.
-/

open scoped ENNReal BigOperators
open Cslib.Probability.PMF

namespace Papers.arxiv_2607_07396

public section

/-! ### Shared Information-Theoretic and Hellinger Lemmas -/

section InfoHelpers

open CommProtocol

/-- **Kullback–Leibler vs. squared Hellinger**: `2 h²(p, q) ≤ D_KL(p ‖ q)` (in nats) for finite
distributions with `p.support ⊆ q.support`. -/
theorem two_mul_hellingerSq_le_sum_mul_log_div {α : Type*} [Fintype α] {p q : PMF α}
    (h : p.support ⊆ q.support) :
    2 * hellingerSq p q ≤ ∑ a : α, (p a).toReal * Real.log ((p a).toReal / (q a).toReal) := by
  rw [hellingerSq_eq_one_sub_bhattacharyya, bhattacharyya_eq_sum]
  have h1 : (1 : ℝ) = ∑ a : α, (p a).toReal := (sum_toReal p).symm
  rw [h1, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  by_cases hp : p a = 0
  · simp [hp]
  · have hq : q a ≠ 0 := (PMF.mem_support_iff q a).mp (h ((PMF.mem_support_iff p a).mpr hp))
    have hp_pos : 0 < (p a).toReal :=
      ENNReal.toReal_pos hp (p.apply_ne_top a)
    have hq_pos : 0 < (q a).toReal :=
      ENNReal.toReal_pos hq (q.apply_ne_top a)
    set t : ℝ := Real.sqrt ((q a).toReal / (p a).toReal)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hq_pos hp_pos)
    have hlog : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht_pos
    have hlog_eq : Real.log t = -(1 / 2) * Real.log ((p a).toReal / (q a).toReal) := by
      dsimp only [t]
      rw [Real.log_sqrt (div_nonneg hq_pos.le hp_pos.le), Real.log_div hq_pos.ne' hp_pos.ne',
        Real.log_div hp_pos.ne' hq_pos.ne']
      ring
    have hpt : (p a).toReal * t = Real.sqrt ((p a).toReal * (q a).toReal) := by
      dsimp only [t]
      rw [Real.sqrt_div hq_pos.le]
      have hsq : (p a).toReal = Real.sqrt (p a).toReal * Real.sqrt (p a).toReal :=
        (Real.mul_self_sqrt hp_pos.le).symm
      rw [mul_div_assoc', Real.sqrt_mul hp_pos.le]
      have hsp : Real.sqrt (p a).toReal ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
      nth_rw 1 [hsq]
      field_simp [hsp]
    have h2 : 2 * (1 - t) ≤ Real.log ((p a).toReal / (q a).toReal) := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 hp_pos.le
    linarith

/-- For a fair coin `b : Bool` selecting `p₀` or `p₁`, the mutual information between the coin and
the sample satisfies `(1 / 2) h²(p₀, p₁) ≤ I(b ; Z)`. -/
theorem half_hellingerSq_le_mutualInfo_bool {α : Type*} [Finite α] (p₀ p₁ : PMF α) :
    (1 / 2 : ℝ) * hellingerSq p₀ p₁ ≤
      mutualInfo ((uniformOfFintype Bool).bind fun b ↦
        (if b then p₁ else p₀).map fun a ↦ (b, a)) := by
  classical
  let _ := Fintype.ofFinite α
  let joint : PMF (Bool × α) :=
    (uniformOfFintype Bool).bind fun b ↦ (if b then p₁ else p₀).map fun a ↦ (b, a)
  let pAvg : PMF α := (uniformOfFintype Bool).bind fun b ↦ if b then p₁ else p₀
  have hfst : joint.map Prod.fst = uniformOfFintype Bool := by
    ext b
    simp only [joint, PMF.map_bind, PMF.map_comp]
    have hconst : ∀ b' : Bool,
        (if b' then p₁ else p₀).map (Prod.fst ∘ fun a ↦ (b', a)) = PMF.pure b' := fun b' ↦ by
      change (if b' then p₁ else p₀).map (Function.const α b') = PMF.pure b'
      exact PMF.map_const _ _
    simp_rw [hconst, PMF.bind_pure]
  have hsnd : joint.map Prod.snd = pAvg := by
    simp only [joint, pAvg, PMF.map_bind, PMF.map_comp]
    refine congrArg (PMF.bind _) (funext fun b ↦ ?_)
    exact PMF.map_id _
  have hjoint_apply (b : Bool) (a : α) :
      joint (b, a) = (2 : ℝ≥0∞)⁻¹ * (if b then p₁ a else p₀ a) := by
    dsimp only [joint]
    rw [PMF.bind_apply, tsum_eq_single b]
    · rw [uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat,
        map_apply_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h)]
      split_ifs <;> rfl
    · intro b' hb'
      rw [mul_eq_zero]; right
      rw [PMF.map_apply]
      exact tsum_eq_zero_iff.mpr fun _ ↦ by
        rw [ite_eq_right]; intro h; exact hb' (congrArg Prod.fst h).symm
  have hpAvg_apply (a : α) : pAvg a = (2 : ℝ≥0∞)⁻¹ * (p₀ a + p₁ a) := by
    dsimp only [pAvg]
    rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    simp only [uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ↓reduceIte,
      Bool.false_eq_true]
    ring
  have hsupp₀ : p₀.support ⊆ pAvg.support := fun a ha ↦ by
    rw [PMF.mem_support_iff, hpAvg_apply]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (by norm_num))
      (fun h ↦ ha ((add_eq_zero.mp h).1))
  have hsupp₁ : p₁.support ⊆ pAvg.support := fun a ha ↦ by
    rw [PMF.mem_support_iff, hpAvg_apply]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (by norm_num))
      (fun h ↦ ha ((add_eq_zero.mp h).2))
  let : MeasurableSpace Bool := ⊤
  let : MeasurableSpace α := ⊤
  have hMI : mutualInfo joint =
      (∑ z : Bool × α, (joint z).toReal *
        Real.log ((joint z).toReal /
          (((joint.map Prod.fst).bind fun b ↦ (joint.map Prod.snd).map (b, ·)) z).toReal)) /
        Real.log 2 := by
    have hMI_def : mutualInfo joint =
        entropy (joint.map Prod.fst) + entropy (joint.map Prod.snd) - entropy joint := by
      have hid : (fun ω : Bool × α ↦ (ω.1, ω.2)) = id := funext fun ⟨_, _⟩ ↦ rfl
      simpa only [hid, PMF.map_id] using mutualInfo_map joint Prod.fst Prod.snd
    rw [hMI_def, entropy_map_fst_add_entropy_map_snd_sub_entropy, ← toMeasure_bind_pair,
      toReal_klDiv_toMeasure (support_subset_bind_map_prodMk joint)]
  have hprod_apply (b : Bool) (a : α) :
      ((joint.map Prod.fst).bind fun b' ↦ (joint.map Prod.snd).map (b', ·)) (b, a) =
        (2 : ℝ≥0∞)⁻¹ * pAvg a := by
    rw [bind_map_prodMk_apply, hfst, hsnd, uniformOfFintype_apply, Fintype.card_bool,
      Nat.cast_ofNat]
  have hsum_eq : (∑ z : Bool × α, (joint z).toReal *
        Real.log ((joint z).toReal /
          (((joint.map Prod.fst).bind fun b ↦ (joint.map Prod.snd).map (b, ·)) z).toReal)) =
      (1 / 2 : ℝ) * (∑ a : α, (p₀ a).toReal * Real.log ((p₀ a).toReal / (pAvg a).toReal)) +
        (1 / 2 : ℝ) * (∑ a : α, (p₁ a).toReal * Real.log ((p₁ a).toReal / (pAvg a).toReal)) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Finset.mul_sum, Finset.mul_sum, add_comm]
    congr 1 <;> refine Finset.sum_congr rfl fun a _ ↦ ?_
    · rw [hjoint_apply, hprod_apply]
      simp only [Bool.false_eq_true, ↓reduceIte, ENNReal.toReal_mul, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat]
      rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ)⁻¹ ≠ 0)]
      ring
    · rw [hjoint_apply, hprod_apply]
      simp only [↓reduceIte, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ)⁻¹ ≠ 0)]
      ring
  have hkl₀ := two_mul_hellingerSq_le_sum_mul_log_div hsupp₀
  have hkl₁ := two_mul_hellingerSq_le_sum_mul_log_div hsupp₁
  have htri : hellingerSq p₀ p₁ ≤ 2 * (hellingerSq p₀ pAvg + hellingerSq p₁ pAvg) := by
    have ht := hellingerDist_triangle p₀ pAvg p₁
    rw [hellingerDist_comm pAvg p₁] at ht
    have hsq := pow_le_pow_left₀ (hellingerDist_nonneg _ _) ht 2
    rw [hellingerDist_sq] at hsq
    nlinarith [sq_nonneg (hellingerDist p₀ pAvg - hellingerDist p₁ pAvg),
      hellingerDist_sq p₀ pAvg, hellingerDist_sq p₁ pAvg]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hMI, hsum_eq]
  have hnum : (1 / 2 : ℝ) * hellingerSq p₀ p₁ ≤
      (1 / 2 : ℝ) * (∑ a : α, (p₀ a).toReal * Real.log ((p₀ a).toReal / (pAvg a).toReal)) +
        (1 / 2 : ℝ) * (∑ a : α, (p₁ a).toReal * Real.log ((p₁ a).toReal / (pAvg a).toReal)) := by
    linarith
  have hdiv : ((1 / 2 : ℝ) * hellingerSq p₀ p₁) / Real.log 2 ≤
      ((1 / 2 : ℝ) * (∑ a : α, (p₀ a).toReal * Real.log ((p₀ a).toReal / (pAvg a).toReal)) +
        (1 / 2 : ℝ) * (∑ a : α, (p₁ a).toReal * Real.log ((p₁ a).toReal / (pAvg a).toReal))) /
        Real.log 2 :=
    div_le_div_of_nonneg_right hnum hlog2_pos.le
  have hge : (1 / 2 : ℝ) * hellingerSq p₀ p₁ ≤ ((1 / 2 : ℝ) * hellingerSq p₀ p₁) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    nlinarith [hellingerSq_nonneg p₀ p₁]
  exact hge.trans hdiv

/-- Conditioning on an extra variable `D` cannot increase `I(X ; M | C)` when `D ⊥ M | (C, X)`. -/
theorem condMutualInfo_le_of_condIndep {Ω γ δ α β : Type*} [Finite γ] [Finite δ] [Finite α]
    [Finite β] (ν : PMF Ω) (C : Ω → γ) (D : Ω → δ) (X : Ω → α) (M : Ω → β)
    (hind : condMutualInfo (ν.map fun ω ↦ ((C ω, X ω), D ω, M ω)) = 0) :
    condMutualInfo (ν.map fun ω ↦ ((C ω, D ω), X ω, M ω)) ≤
      condMutualInfo (ν.map fun ω ↦ (C ω, X ω, M ω)) := by
  have h1 := condMutualInfo_nonneg (ν.map fun ω ↦ (C ω, D ω, M ω))
  rw [condMutualInfo_map] at h1 hind ⊢
  rw [condMutualInfo_map]
  have r1 : entropy (ν.map fun ω ↦ ((C ω, D ω), X ω)) =
      entropy (ν.map fun ω ↦ ((C ω, X ω), D ω)) :=
    entropy_map_eq_of_comp ν
      (F := fun ω ↦ ((C ω, X ω), D ω)) (G := fun ω ↦ ((C ω, D ω), X ω))
      (e := fun t : (γ × α) × δ ↦ ((t.1.1, t.2), t.1.2))
      (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
  have r2 : entropy (ν.map fun ω ↦ ((C ω, D ω), M ω)) =
      entropy (ν.map fun ω ↦ (C ω, D ω, M ω)) :=
    entropy_map_eq_of_comp ν
      (F := fun ω ↦ (C ω, D ω, M ω)) (G := fun ω ↦ ((C ω, D ω), M ω))
      (e := fun t : γ × δ × β ↦ ((t.1, t.2.1), t.2.2))
      (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
  have r3 : entropy (ν.map fun ω ↦ ((C ω, D ω), X ω, M ω)) =
      entropy (ν.map fun ω ↦ ((C ω, X ω), D ω, M ω)) :=
    entropy_map_eq_of_comp ν
      (F := fun ω ↦ ((C ω, X ω), D ω, M ω)) (G := fun ω ↦ ((C ω, D ω), X ω, M ω))
      (e := fun t : (γ × α) × δ × β ↦ ((t.1.1, t.2.1), t.1.2, t.2.2))
      (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
  have r4 : entropy (ν.map fun ω ↦ ((C ω, X ω), M ω)) =
      entropy (ν.map fun ω ↦ (C ω, X ω, M ω)) :=
    entropy_map_eq_of_comp ν
      (F := fun ω ↦ (C ω, X ω, M ω)) (G := fun ω ↦ ((C ω, X ω), M ω))
      (e := fun t : γ × α × β ↦ ((t.1, t.2.1), t.2.2))
      (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
  linarith

/-- Superadditivity of conditional mutual information for a finite family of conditionally
independent inputs: if `Z_0, ..., Z_{k-1}` are mutually independent given `R`, then
`∑ i, I(Z_i ; M | R) ≤ I(Z ; M | R)`. -/
theorem sum_condMutualInfo_le_pi {Ω γ α β : Type*} [Finite γ] [Finite α] [Finite β]
    {k : ℕ} (ν : PMF Ω) (R : Ω → γ) (Z : Ω → Fin k → α) (M : Ω → β)
    (hind : ∀ i : Fin k,
      condMutualInfo (ν.map fun ω ↦
        (R ω, Z ω i, fun (j : Fin k) (_ : j < i) ↦ Z ω j)) = 0) :
    ∑ i : Fin k, condMutualInfo (ν.map fun ω ↦ (R ω, Z ω i, M ω)) ≤
      condMutualInfo (ν.map fun ω ↦ (R ω, Z ω, M ω)) := by
  classical
  have hstep : ∀ m (hm : m ≤ k),
      (∑ i : Fin k, if i.val < m then condMutualInfo (ν.map fun ω ↦ (R ω, Z ω i, M ω)) else 0) ≤
        condMutualInfo (ν.map fun ω ↦
          (R ω, (fun (j : Fin k) (_ : j.val < m) ↦ Z ω j), M ω)) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero]
      exact condMutualInfo_nonneg _
    | succ m ih =>
      intro hm
      have hm' : m ≤ k := Nat.le_of_succ_le hm
      let i : Fin k := ⟨m, hm⟩
      let Pm : Ω → (∀ j : Fin k, j.val < m → α) := fun ω j _ ↦ Z ω j
      let Pm1 : Ω → (∀ j : Fin k, j.val < m + 1 → α) := fun ω j _ ↦ Z ω j
      let e : (∀ j : Fin k, j.val < m → α) × α → (∀ j : Fin k, j.val < m + 1 → α) :=
        fun pa j hj ↦ if hlt : j.val < m then pa.1 j hlt else pa.2
      have he : Function.Injective e := fun p₁ p₂ h ↦ by
        apply Prod.ext
        · funext j hj
          have := congrFun (congrFun h j) (Nat.lt_succ_of_lt hj)
          simpa [e, hj] using this
        · have := congrFun (congrFun h i) (Nat.lt_succ_self m)
          simpa [e, i] using this
      have heq (ω : Ω) : Pm1 ω = e (Pm ω, Z ω i) := by
        funext j hj
        by_cases hlt : j.val < m
        · simp [e, Pm1, Pm, hlt]
        · have hji : j = i := Fin.ext (show j.val = m by omega)
          subst hji; simp [e, Pm1, i]
      rw [condMutualInfo_map_symm ν R Pm1 M,
        condMutualInfo_map_congr ν R M he (T := fun ω ↦ (Pm ω, Z ω i)) (T' := Pm1)
          (fun ω _ ↦ heq ω),
        condMutualInfo_map_pair_right, condMutualInfo_map_symm ν R M Pm,
        condMutualInfo_map_symm ν (fun ω ↦ (R ω, Pm ω)) M (fun ω ↦ Z ω i)]
      have hge : condMutualInfo (ν.map fun ω ↦ (R ω, Z ω i, M ω)) ≤
          condMutualInfo (ν.map fun ω ↦ ((R ω, Pm ω), Z ω i, M ω)) := by
        have h0 : condMutualInfo (ν.map fun ω ↦ (R ω, Z ω i, Pm ω)) = 0 := by
          have hi := hind i
          let f : (∀ j : Fin k, j < i → α) → (∀ j : Fin k, j.val < m → α) :=
            fun g j hj ↦ g j hj
          have hf : Function.Injective f := fun g₁ g₂ h ↦ funext fun j ↦ funext fun hj ↦
            congrFun (congrFun h j) hj
          rw [condMutualInfo_map_congr ν R (fun ω ↦ Z ω i) hf (T := fun ω j _ ↦ Z ω j) (T' := Pm)
            (fun _ _ ↦ rfl)]
          exact hi
        have hnonneg : 0 ≤ condMutualInfo (ν.map fun ω ↦ ((R ω, M ω), Z ω i, Pm ω)) :=
          condMutualInfo_nonneg _
        rw [condMutualInfo_map] at h0 hnonneg ⊢
        rw [condMutualInfo_map]
        have r1 : entropy (ν.map fun ω ↦ ((R ω, Pm ω), Z ω i)) =
            entropy (ν.map fun ω ↦ (R ω, Z ω i, Pm ω)) :=
          entropy_map_eq_of_comp ν
            (F := fun ω ↦ (R ω, Z ω i, Pm ω)) (G := fun ω ↦ ((R ω, Pm ω), Z ω i))
            (e := fun t : γ × α × _ ↦ ((t.1, t.2.2), t.2.1))
            (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
        have r2 : entropy (ν.map fun ω ↦ ((R ω, Pm ω), M ω)) =
            entropy (ν.map fun ω ↦ ((R ω, M ω), Pm ω)) :=
          entropy_map_eq_of_comp ν
            (F := fun ω ↦ ((R ω, M ω), Pm ω)) (G := fun ω ↦ ((R ω, Pm ω), M ω))
            (e := fun t : (γ × β) × _ ↦ ((t.1.1, t.2), t.1.2))
            (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
        have r3 : entropy (ν.map fun ω ↦ ((R ω, Pm ω), Z ω i, M ω)) =
            entropy (ν.map fun ω ↦ ((R ω, M ω), Z ω i, Pm ω)) :=
          entropy_map_eq_of_comp ν
            (F := fun ω ↦ ((R ω, M ω), Z ω i, Pm ω)) (G := fun ω ↦ ((R ω, Pm ω), Z ω i, M ω))
            (e := fun t : (γ × β) × α × _ ↦ ((t.1.1, t.2.2), t.2.1, t.1.2))
            (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
        have r4 : entropy (ν.map fun ω ↦ ((R ω, M ω), Z ω i)) =
            entropy (ν.map fun ω ↦ (R ω, Z ω i, M ω)) :=
          entropy_map_eq_of_comp ν
            (F := fun ω ↦ (R ω, Z ω i, M ω)) (G := fun ω ↦ ((R ω, M ω), Z ω i))
            (e := fun t : γ × α × β ↦ ((t.1, t.2.2), t.2.1))
            (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
        linarith
      have hsplit : (∑ j : Fin k, if j.val < m + 1 then
            condMutualInfo (ν.map fun ω ↦ (R ω, Z ω j, M ω)) else 0) =
          (∑ j : Fin k, if j.val < m then
            condMutualInfo (ν.map fun ω ↦ (R ω, Z ω j, M ω)) else 0) +
          condMutualInfo (ν.map fun ω ↦ (R ω, Z ω i, M ω)) := by
        trans (∑ j : Fin k, ((if j.val < m then
            condMutualInfo (ν.map fun ω ↦ (R ω, Z ω j, M ω)) else 0) +
            (if j = i then condMutualInfo (ν.map fun ω ↦ (R ω, Z ω i, M ω)) else 0)))
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hlt : j.val < m
          · have hne : j ≠ i := fun h ↦ by subst h; dsimp only [i] at hlt; omega
            have hlt1 : j.val < m + 1 := by omega
            simp [hlt, hlt1, hne]
          · by_cases hji : j = i
            · subst hji; simp [i]
            · have hlt1 : ¬j.val < m + 1 := by
                intro hc; apply hji; exact Fin.ext (show j.val = m by omega)
              simp [hlt, hlt1, hji]
        · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i]
          simp
      rw [hsplit]
      linarith [ih hm']
  have hfull := hstep k le_rfl
  simp only [Fin.is_lt, ↓reduceIte] at hfull
  refine hfull.trans_eq ?_
  let e : (Fin k → α) → (∀ j : Fin k, j.val < k → α) := fun z j _ ↦ z j
  have he : Function.Injective e := fun z₁ z₂ h ↦
    funext fun j ↦ congrFun (congrFun h j) j.isLt
  rw [condMutualInfo_map_symm ν R _ M,
    condMutualInfo_map_congr ν R M he (T := Z) (T' := fun ω j _ ↦ Z ω j) (fun _ _ ↦ rfl),
    condMutualInfo_map_symm]

/-- In any communication protocol, Bob's output `A` is conditionally independent of Alice's
input `X` given `(M, Y, R)`: `I(X ; A | M, Y, R) = 0`. -/
theorem condMutualInfo_X_out_eq_zero {X Y A : Type} [Finite X] [Finite Y] [Finite A]
    (π : CommProtocol X Y A) (μ : PMF (X × Y)) :
    condMutualInfo ((π.fullLaw μ).map fun ω ↦
      ((π.transcriptOf ω, ω.2.1, ω.2.2.1), ω.1, π.outOf ω)) = 0 := by
  classical
  refine condMutualInfo_eq_zero_of_apply_eq_mul _
    (fun c x ↦ μ (x, c.2.1) * π.pubDist c.2.2 * π.aliceWeight c.1 c.2.2 x)
    (fun c a ↦ π.bobWeight c.1 c.2.2 a c.2.1) fun ⟨m, y, pub⟩ x a ↦ ?_
  let ψ : X × Y × π.Pub × π.Transcript × A ≃ (π.Transcript × Y × π.Pub) × X × A :=
    { toFun := fun t ↦ ((t.2.2.2.1, t.2.1, t.2.2.1), t.1, t.2.2.2.2)
      invFun := fun s ↦ (s.2.1, s.1.2.1, s.1.2.2, s.1.1, s.2.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcomp : ((π.fullLaw μ).map fun ω ↦ ((π.transcriptOf ω, ω.2.1, ω.2.2.1), ω.1, π.outOf ω)) =
      ((π.fullLaw μ).map fun ω ↦ (ω.1, ω.2.1, ω.2.2.1, π.transcriptOf ω, π.outOf ω)).map ψ := by
    rw [PMF.map_comp]; rfl
  rw [hcomp, map_equiv_apply]
  exact π.joint_X_Y_R_M_A_apply μ x y pub m a

/-- Binary entropy in bits is bounded by `1 - 2 (p - 1/2)²` for all `p ∈ [0, 1]`. -/
theorem binEntropy_div_log_two_le (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.binEntropy p / Real.log 2 ≤ 1 - 2 * (p - 1 / 2) ^ 2 := by
  let q : PMF Bool := PMF.ofFintype (fun b ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p))
    (by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add hp0 (by linarith)]
      norm_num)
  have hqt : (q true).toReal = p := by
    simp [q, PMF.ofFintype_apply, ENNReal.toReal_ofReal hp0]
  have hqf : (q false).toReal = 1 - p := by
    simp [q, PMF.ofFintype_apply, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
  let : MeasurableSpace Bool := ⊤
  have hent : entropy q = Real.binEntropy p / Real.log 2 := by
    rw [entropy_bool, hqt]
  have hkl := entropy_eq_logb_card_sub_klDiv q
  rw [Fintype.card_bool, Nat.cast_ofNat, Real.logb_self_eq_one one_lt_two] at hkl
  have hpin := ofReal_two_mul_dist_sq_le_klDiv q (uniformOfFintype Bool)
  have hne : InformationTheory.klDiv q.toMeasure (uniformOfFintype Bool).toMeasure ≠ ⊤ :=
    klDiv_toMeasure_ne_top_iff.mpr fun b _ ↦ by simp [PMF.mem_support_iff]
  have hpinR : 2 * dist q (uniformOfFintype Bool) ^ 2 ≤
      (InformationTheory.klDiv q.toMeasure (uniformOfFintype Bool).toMeasure).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hne).mp hpin
  have hdist : dist q (uniformOfFintype Bool) = |p - 1 / 2| := by
    rw [dist_eq, Fintype.sum_bool, hqt, hqf]
    simp only [uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
    have habs : |(1 - p) - 1 / 2| = |p - 1 / 2| := by
      rw [show (1 - p) - 1 / 2 = -(p - 1 / 2) by ring, abs_neg]
    rw [habs]
    ring
  rw [hdist, sq_abs] at hpinR
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hdiv : 2 * (p - 1 / 2) ^ 2 ≤
      (InformationTheory.klDiv q.toMeasure (uniformOfFintype Bool).toMeasure).toReal /
        Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    nlinarith [sq_nonneg (p - 1 / 2)]
  linarith

end InfoHelpers

/-! ### Part 1: Unique Set-Disjointness and Theorem 6.1 (`thm:disj_info_lb`) -/


/-! ### Part 2: Fixed-Weight Indexing and Theorem 6.2 (`thm:ind_info_lb`) -/

section IndexingLB

open CommProtocol

/-- `N`-bit string with exact Hamming weight `k` (`6-lower_bounds.tex:24-27`). -/
abbrev FixedWeightVec (N k : ℕ) : Type :=
  {S : Fin N → Bool // (Finset.univ.filter fun i : Fin N ↦ S i = true).card = k}

/-- **Fixed-Weight Indexing** `IND_{N, k}` (`6-lower_bounds.tex:24-27`): Alice holds
`S : FixedWeightVec N k`, Bob holds `ℓ : Fin N`, and the target bit is `S.1 ℓ`. -/
@[expose] def FixedWeightInd (N k : ℕ) (S : FixedWeightVec N k) (ℓ : Fin N) : Bool :=
  S.1 ℓ

/-- Encode `b : Fin k → Bool` as an exact weight-`k` string of length `N` (when `2 * k ≤ N`) by
setting `(2 j, 2 j + 1)` to `(b j, !b j)` and all indices `≥ 2 k` to `false`. -/
@[expose] def encodePairedVec {N k : ℕ} (h2k : 2 * k ≤ N) (b : Fin k → Bool) :
    FixedWeightVec N k :=
  ⟨fun i ↦ if h : i.val < 2 * k then
      if i.val % 2 = 0 then b ⟨i.val / 2, by omega⟩ else !(b ⟨i.val / 2, by omega⟩)
    else false, by
    refine Finset.card_eq_of_bijective
      (f := fun j (hj : j < k) ↦
        ⟨2 * j + if b ⟨j, hj⟩ then 0 else 1, by
          split_ifs <;> omega⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      by_cases hlt : i.val < 2 * k
      · simp only [hlt, ↓reduceDIte] at hi
        refine ⟨i.val / 2, by omega, Fin.ext ?_⟩
        by_cases hev : i.val % 2 = 0
        · simp only [hev, ↓reduceIte] at hi
          simp only [hi, ↓reduceIte]; omega
        · simp only [hev, ↓reduceIte, Bool.not_eq_true'] at hi
          simp only [hi, Bool.false_eq_true, ↓reduceIte]; omega
      · simp [hlt] at hi
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases hbj : b ⟨j, hj⟩
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hlt : 2 * j + 1 < 2 * k := by omega
        have hdiv : (2 * j + 1) / 2 = j := by omega
        simp [hlt, hdiv, hbj]
      · simp only [↓reduceIte, add_zero]
        have hlt : 2 * j < 2 * k := by omega
        have hmod : (2 * j) % 2 = 0 := by omega
        have hdiv : (2 * j) / 2 = j := by omega
        simp [hlt, hmod, hdiv, hbj]
    · intro j₁ j₂ hj₁ hj₂ h
      have hv := congrArg Fin.val h
      dsimp only at hv
      split_ifs at hv <;> omega⟩

/-- Even coordinates `2 * j` of `encodePairedVec h2k b` recover `b j`. -/
theorem encodePairedVec_even {N k : ℕ} (h2k : 2 * k ≤ N) (b : Fin k → Bool) (j : Fin k) :
    (encodePairedVec h2k b).1 ⟨2 * j.val, by omega⟩ = b j := by
  have hlt : 2 * j.val < 2 * k := by omega
  have hmod : (2 * j.val) % 2 = 0 := by omega
  simp [encodePairedVec, hlt, hmod]

/-- `encodePairedVec h2k` is injective on `Fin k → Bool`. -/
theorem encodePairedVec_injective {N k : ℕ} (h2k : 2 * k ≤ N) :
    Function.Injective (encodePairedVec h2k) := fun b₁ b₂ h ↦ funext fun j ↦ by
  rw [← encodePairedVec_even h2k b₁ j, ← encodePairedVec_even h2k b₂ j, h]

/-- Hard balanced product distribution `indDist N k` for **Theorem 6.2** (`thm:ind_info_lb`):
Alice receives `encodePairedVec h2k b` for `b ~ Unif(Fin k → Bool)` and Bob independently receives
`2 * j` for `j ~ Unif(Fin k)`. -/
noncomputable def indDist {N k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ N) :
    PMF (FixedWeightVec N k × Fin N) :=
  let _ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  ((uniformOfFintype (Fin k → Bool)).map (encodePairedVec h2k)).bind fun S ↦
    ((uniformOfFintype (Fin k)).map fun j ↦ (⟨2 * j.val, by omega⟩ : Fin N)).map
      fun ℓ ↦ (S, ℓ)

/-- `indDist` is balanced: `E[sign (FixedWeightInd N k S ℓ)] = 0`. -/
theorem indDist_balanced {N k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ N) :
    pmfExpect (indDist hk h2k) (fun p ↦ sign (FixedWeightInd N k p.1 p.2)) = 0 := by
  classical
  let _ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hmap : indDist hk h2k =
      ((uniformOfFintype (Fin k → Bool)).bind fun b ↦
        (uniformOfFintype (Fin k)).map fun j ↦ (b, j)).map
        fun bj ↦ (encodePairedVec h2k bj.1, (⟨2 * bj.2.val, by omega⟩ : Fin N)) := by
    simp only [indDist, PMF.bind_map, PMF.map_bind, PMF.map_comp]; rfl
  have hsum : pmfExpect (indDist hk h2k) (fun p ↦ sign (FixedWeightInd N k p.1 p.2)) =
      ∑ b : Fin k → Bool, ∑ j : Fin k,
        (uniformOfFintype (Fin k → Bool) b).toReal *
          (uniformOfFintype (Fin k) j).toReal * sign (b j) := by
    rw [hmap, pmfExpect_map, pmfExpect_eq_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [bind_map_prodMk_apply, ENNReal.toReal_mul, FixedWeightInd, encodePairedVec_even]
  rw [hsum, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  let boolNot : Bool ≃ Bool :=
    { toFun := (!·), invFun := (!·), left_inv := Bool.not_not, right_inv := Bool.not_not }
  let flip : (Fin k → Bool) ≃ (Fin k → Bool) := Equiv.piCongrRight fun i ↦
    if i = j then boolNot else Equiv.refl Bool
  have hneg : (∑ b : Fin k → Bool,
      (uniformOfFintype (Fin k → Bool) b).toReal *
        (uniformOfFintype (Fin k) j).toReal * sign (b j)) =
      -(∑ b : Fin k → Bool,
        (uniformOfFintype (Fin k → Bool) b).toReal *
          (uniformOfFintype (Fin k) j).toReal * sign (b j)) := by
    rw [← Finset.sum_neg_distrib, ← Fintype.sum_equiv flip _ _ fun b ↦ ?_]
    have hfj : flip b j = !(b j) := by simp [flip, boolNot]
    rw [uniformOfFintype_apply, uniformOfFintype_apply, hfj]
    cases b j <;> simp
  linarith

/-- **Theorem 6.2 (`thm:ind_info_lb`, `6-lower_bounds.tex:30-33`)**: for every `1 ≤ k` with
`2 * k ≤ N`, any 1-round Alice-to-Bob protocol (`rounds = 1`, `AliceSpeaksLast`) deciding
`FixedWeightInd N k` with probability `≥ 0.501` over the balanced distribution `indDist hk h2k`
has internal information cost `IC(π) ≥ k / 500000`. -/
theorem ind_info_lb {N k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ N)
    (π : CommProtocol (FixedWeightVec N k) (Fin N) Bool)
    (h1 : π.rounds = 1) (hlast : π.AliceSpeaksLast)
    (hcorr : (501 / 1000 : ℝ) ≤
      π.successProb (indDist hk h2k) (fun S ℓ a ↦ a = FixedWeightInd N k S ℓ)) :
    (k : ℝ) / 500000 ≤ π.infoCost (indDist hk h2k) := by
  classical
  let _ : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  set ν := π.fullLaw (indDist hk h2k)
  -- In a 1-round protocol with Alice speaking last, `M` depends only on `(X, R, R_A)`.
  have htr_indep : ∀ (S : FixedWeightVec N k) (ℓ₁ ℓ₂ : Fin N) (pub : π.Pub) (ra : π.PrivA)
      (rb₁ rb₂ : π.PrivB),
      π.transcript S ℓ₁ pub ra rb₁ = π.transcript S ℓ₂ pub ra rb₂ := by
    intro S ℓ₁ ℓ₂ pub ra rb₁ rb₂
    have h1eq := (π.transcript_eq_iff S ℓ₁ pub ra rb₁ (π.transcript S ℓ₁ pub ra rb₁)).mp rfl
    refine ((π.transcript_eq_iff S ℓ₂ pub ra rb₂ (π.transcript S ℓ₁ pub ra rb₁)).mpr
      ⟨fun t hsp ↦ h1eq.1 t hsp, fun t hsp ↦ ?_⟩).symm
    have ht0 : t = ⟨π.rounds - 1, Nat.sub_lt hlast.1 Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst ht0
    exact Bool.noConfusion ((hlast.2 pub _).symm.trans hsp)
  -- Define the joint distribution of `(b, pub, ra, rb)` independent of `ℓ`, with `M₀ = transcript`
  -- evaluated at dummy `ℓ₀ = ⟨0, _⟩`.
  let ℓ₀ : Fin N := ⟨0, by omega⟩
  let νA : PMF ((Fin k → Bool) × π.Pub × π.PrivA × π.PrivB) :=
    (uniformOfFintype (Fin k → Bool)).bind fun b ↦
      π.pubDist.bind fun pub ↦
        (π.privADist pub).bind fun ra ↦
          (π.privBDist pub).map fun rb ↦ (b, pub, ra, rb)
  let trA : (Fin k → Bool) × π.Pub × π.PrivA × π.PrivB → π.Transcript :=
    fun t ↦ π.transcript (encodePairedVec h2k t.1) ℓ₀ t.2.1 t.2.2.1 t.2.2.2
  -- Pushforward of `νA × Unif(Fin k)` equals `ν = π.fullLaw (indDist hk h2k)`.
  have hν_eq : ν = νA.bind fun t ↦ (uniformOfFintype (Fin k)).map fun j ↦
      (encodePairedVec h2k t.1, (⟨2 * j.val, by omega⟩ : Fin N), t.2.1, t.2.2.1, t.2.2.2) := by
    ext ⟨S, ℓ, pub, ra, rb⟩
    dsimp only [ν]
    rw [π.fullLaw_apply, indDist, bind_map_prodMk_apply]
    simp only [νA, PMF.bind_bind, PMF.bind_map, PMF.bind_apply, PMF.map_apply, tsum_fintype,
      Function.comp_def]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single pub]
    · rw [Finset.sum_eq_single ra]
      · rw [Finset.sum_eq_single rb]
        · rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases h1 : S = encodePairedVec h2k b <;>
            by_cases h2 : ℓ = (⟨2 * j.val, by omega⟩ : Fin N)
          · simp [h1, h2]; ring
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
        · intro rb' _ hrb'
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [hrb'.symm]
        · intro h; exact absurd (Finset.mem_univ rb) h
      · intro ra' _ hra'
        refine Finset.sum_eq_zero fun rb' _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        simp [hra'.symm]
      · intro h; exact absurd (Finset.mem_univ ra) h
    · intro pub' _ hpub'
      refine Finset.sum_eq_zero fun ra' _ ↦ Finset.sum_eq_zero fun rb' _ ↦
        Finset.sum_eq_zero fun j _ ↦ ?_
      simp [hpub'.symm]
    · intro h; exact absurd (Finset.mem_univ pub) h
  -- Step 1: Show `I(b ; M | R)` under `νA` is `≤ π.infoCost (indDist hk h2k)`.
  have hIC_ge_MI : condMutualInfo (νA.map fun t ↦ (t.2.1, t.1, trA t)) ≤
      π.infoCost (indDist hk h2k) := by
    have hmarg : (ν.map fun ω ↦ ((ω.2.1, ω.2.2.1), ω.1, π.transcriptOf ω)) =
        (uniformOfFintype (Fin k)).bind fun j ↦
          (νA.map fun t ↦ (((⟨2 * j.val, by omega⟩ : Fin N), t.2.1),
            encodePairedVec h2k t.1, trA t)) := by
      rw [hν_eq, PMF.map_bind]
      simp_rw [PMF.map_comp]
      ext z
      rw [PMF.bind_apply, PMF.bind_apply, tsum_fintype, tsum_fintype]
      simp_rw [PMF.map_apply, tsum_fintype, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      have htr' : π.transcriptOf (encodePairedVec h2k t.1,
          (⟨2 * j.val, by omega⟩ : Fin N), t.2.1, t.2.2.1, t.2.2.2) = trA t :=
        htr_indep _ _ _ _ _ _ _
      simp only [Function.comp_def, htr']
      split_ifs <;> ring
    have hA_eq : condMutualInfo (ν.map fun ω ↦ ((ω.2.1, ω.2.2.1), ω.1, π.transcriptOf ω)) =
        condMutualInfo (νA.map fun t ↦ (t.2.1, t.1, trA t)) := by
      let νP : PMF ((Fin k) × ((Fin k → Bool) × π.Pub × π.PrivA × π.PrivB)) :=
        (uniformOfFintype (Fin k)).bind fun j ↦ νA.map fun t ↦ (j, t)
      have hνP_map : (ν.map fun ω ↦ ((ω.2.1, ω.2.2.1), ω.1, π.transcriptOf ω)) =
          νP.map fun jt ↦ (((⟨2 * jt.1.val, by omega⟩ : Fin N), jt.2.2.1),
            encodePairedVec h2k jt.2.1, trA jt.2) := by
        rw [hmarg]; simp only [νP, PMF.map_bind, PMF.map_comp]; rfl
      rw [hνP_map,
        condMutualInfo_map_congr_cond νP (fun jt ↦ encodePairedVec h2k jt.2.1) (fun jt ↦ trA jt.2)
          (C := fun jt ↦ (jt.1, jt.2.2.1))
          (C' := fun jt ↦ ((⟨2 * jt.1.val, by omega⟩ : Fin N), jt.2.2.1))
          (e := fun p : Fin k × π.Pub ↦ ((⟨2 * p.1.val, by omega⟩ : Fin N), p.2))
          (fun p₁ p₂ h ↦ by
            simp only [Prod.mk.injEq, Fin.mk.injEq] at h
            exact Prod.ext (Fin.ext (by omega)) h.2)
          (fun _ _ ↦ rfl),
        condMutualInfo_map_eq_sum_cond]
      have hcond_j (j : Fin k) :
          (conditionalSnd (νP.map fun jt ↦ (jt.1, jt)) j).map Prod.snd = νA := by
        have hfj : (νP.map Prod.fst) j = uniformOfFintype (Fin k) j := by
          simp only [νP, PMF.map_bind, PMF.map_comp]
          have hc (j' : Fin k) : νA.map (Prod.fst ∘ fun t ↦ (j', t)) = PMF.pure j' := by
            change νA.map (Function.const _ j') = PMF.pure j'; exact PMF.map_const _ _
          simp_rw [hc, PMF.bind_pure]
        have hne : (νP.map Prod.fst) j ≠ 0 := by
          rw [hfj, uniformOfFintype_apply]; exact ENNReal.inv_ne_zero.mpr (by simp)
        ext t
        rw [PMF.map_apply, tsum_eq_single (j, t)]
        · simp only [↓reduceIte, conditionalSnd_map_prodMk_apply νP Prod.fst hne, hfj]
          dsimp only [νP]
          rw [PMF.bind_apply, tsum_eq_single j]
          · rw [map_apply_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h),
              ENNReal.mul_div_right_comm,
              ENNReal.div_self (by simp [uniformOfFintype_apply]) (PMF.apply_ne_top _ _),
              one_mul]
          · intro j' hj'
            rw [mul_eq_zero]; right; rw [PMF.map_apply]
            exact tsum_eq_zero_iff.mpr fun _ ↦ by
              rw [ite_eq_right]; intro h; exact hj' (congrArg Prod.fst h).symm
        · rintro ⟨j', t'⟩ hne'
          by_cases ht' : t' = t
          · subst ht'
            have hj' : j' ≠ j := fun h ↦ hne' (by subst h; rfl)
            rw [ite_eq_left rfl, conditionalSnd_map_prodMk_apply νP Prod.fst hne]
            simp [hj']
          · rw [ite_eq_right (fun h ↦ absurd h.symm ht')]
      have hterm (j : Fin k) :
          condMutualInfo ((conditionalSnd (νP.map fun jt ↦ (jt.1, jt)) j).map fun jt ↦
            (jt.2.2.1, encodePairedVec h2k jt.2.1, trA jt.2)) =
          condMutualInfo (νA.map fun t ↦ (t.2.1, t.1, trA t)) := by
        have hcomp : ((conditionalSnd (νP.map fun jt ↦ (jt.1, jt)) j).map fun jt ↦
              (jt.2.2.1, encodePairedVec h2k jt.2.1, trA jt.2)) =
            νA.map fun t ↦ (t.2.1, encodePairedVec h2k t.1, trA t) := by
          rw [← hcond_j j, PMF.map_comp]; rfl
        rw [hcomp, condMutualInfo_map_symm,
          condMutualInfo_map_congr νA (fun t ↦ t.2.1) trA (encodePairedVec_injective h2k)
            (T := fun t ↦ t.1) (T' := fun t ↦ encodePairedVec h2k t.1) (fun _ _ ↦ rfl),
          condMutualInfo_map_symm]
      simp_rw [hterm, ← Finset.sum_mul, sum_toReal, one_mul]
    have hnn : 0 ≤ condMutualInfo (ν.map fun ω ↦ ((ω.1, ω.2.2.1), ω.2.1, π.transcriptOf ω)) :=
      condMutualInfo_nonneg _
    rw [infoCost]; linarith
  -- Step 2: `I(b ; M | R) = k - H(b | M, R) ≥ k - ∑ j, H(b j | M, R, R_B)`.
  have hH_b : conditionalEntropy (νA.map fun t ↦ (t.2.1, t.1)) = k := by
    let P := π.pubDist.bind fun pub ↦ (uniformOfFintype (Fin k → Bool)).map fun b ↦ (pub, b)
    have hprod : (νA.map fun t ↦ (t.2.1, t.1)) = P := by
      simp only [νA, P, PMF.map_bind, PMF.map_comp]
      have hc1 (b : Fin k → Bool) (pub : π.Pub) (ra : π.PrivA) :
          (π.privBDist pub).map ((fun t : (Fin k → Bool) × π.Pub × π.PrivA × π.PrivB ↦ (t.2.1, t.1))
            ∘ fun rb ↦ (b, pub, ra, rb)) = PMF.pure (pub, b) := by
        change (π.privBDist pub).map (Function.const π.PrivB (pub, b)) = PMF.pure (pub, b)
        exact PMF.map_const _ _
      simp_rw [hc1, PMF.bind_const]
      ext ⟨pub, b⟩
      rw [PMF.bind_apply, PMF.bind_apply, tsum_fintype, tsum_fintype]
      simp_rw [PMF.bind_apply, PMF.map_apply, PMF.pure_apply, tsum_fintype, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun pub' _ ↦ Finset.sum_congr rfl fun b' _ ↦ by
        split_ifs <;> ring
    have hPfst : P.map Prod.fst = π.pubDist := by
      simp only [P, PMF.map_bind, PMF.map_comp]
      have hc (pub : π.Pub) :
          (uniformOfFintype (Fin k → Bool)).map (Prod.fst ∘ fun b ↦ (pub, b)) = PMF.pure pub := by
        change (uniformOfFintype (Fin k → Bool)).map (Function.const _ pub) = PMF.pure pub
        exact PMF.map_const _ _
      simp_rw [hc, PMF.bind_pure]
    have hPsnd : P.map Prod.snd = uniformOfFintype (Fin k → Bool) := by
      simp only [P, PMF.map_bind, PMF.map_comp]
      have hc (pub : π.Pub) :
          (uniformOfFintype (Fin k → Bool)).map (Prod.snd ∘ fun b ↦ (pub, b)) =
            uniformOfFintype (Fin k → Bool) := by
        change (uniformOfFintype (Fin k → Bool)).map id = _; exact PMF.map_id _
      simp_rw [hc, PMF.bind_const]
    have hPind : entropy P = entropy (P.map Prod.fst) + entropy (P.map Prod.snd) :=
      (entropy_eq_entropy_map_fst_add_entropy_map_snd_iff P).mpr (by rw [hPfst, hPsnd])
    rw [hprod, conditionalEntropy, hPind, add_sub_cancel_left, hPsnd, entropy_uniform,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
  have hMI_sub : condMutualInfo (νA.map fun t ↦ (t.2.1, t.1, trA t)) =
      (k : ℝ) - conditionalEntropy (νA.map fun t ↦ ((t.2.1, trA t), t.1)) := by
    rw [condMutualInfo_map, conditionalEntropy, ← hH_b, conditionalEntropy]
    have e1 : entropy (νA.map fun t ↦ ((t.2.1, trA t), t.1)) =
        entropy (νA.map fun t ↦ (t.2.1, t.1, trA t)) :=
      entropy_map_eq_of_comp νA
        (F := fun t ↦ (t.2.1, t.1, trA t)) (G := fun t ↦ ((t.2.1, trA t), t.1))
        (e := fun p : π.Pub × (Fin k → Bool) × π.Transcript ↦ ((p.1, p.2.2), p.2.1))
        (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
    have e2 : entropy ((νA.map fun t ↦ ((t.2.1, trA t), t.1)).map Prod.fst) =
        entropy (νA.map fun t ↦ (t.2.1, trA t)) := by
      rw [PMF.map_comp]; rfl
    have e3 : entropy ((νA.map fun t ↦ (t.2.1, t.1)).map Prod.fst) =
        entropy (νA.map fun t ↦ t.2.1) := by
      rw [PMF.map_comp]; rfl
    rw [e1, e2, e3]; ring
  -- Subadditivity of conditional entropy: `H(b | (R, M)) ≤ ∑ j, H(b j | (R, M))`.
  have hsubadd : conditionalEntropy (νA.map fun t ↦ ((t.2.1, trA t), t.1)) ≤
      ∑ j : Fin k, conditionalEntropy (νA.map fun t ↦ ((t.2.1, trA t), t.1 j)) := by
    have hstep : ∀ m (hm : m ≤ k),
        conditionalEntropy (νA.map fun t ↦
            ((t.2.1, trA t), fun (j : Fin k) (_ : j.val < m) ↦ t.1 j)) ≤
          ∑ j : Fin k, if j.val < m then
            conditionalEntropy (νA.map fun t ↦ ((t.2.1, trA t), t.1 j)) else 0 := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero]
        rw [conditionalEntropy]
        have hle : entropy (νA.map fun t ↦
            ((t.2.1, trA t), fun (j : Fin k) (_ : j.val < 0) ↦ t.1 j)) =
            entropy ((νA.map fun t ↦
              ((t.2.1, trA t), fun (j : Fin k) (_ : j.val < 0) ↦ t.1 j)).map Prod.fst) := by
          rw [PMF.map_comp]
          exact entropy_map_eq_of_comp νA
            (F := fun t ↦ (t.2.1, trA t))
            (G := fun t ↦ ((t.2.1, trA t), fun (j : Fin k) (_ : j.val < 0) ↦ t.1 j))
            (e := fun p : π.Pub × π.Transcript ↦ (p, fun (j : Fin k) (hj : j.val < 0) ↦
              absurd hj (Nat.not_lt_zero _)))
            (fun _ _ h ↦ congrArg Prod.fst h)
            (fun _ _ ↦ Prod.ext rfl (funext fun _ ↦ funext fun hj ↦ absurd hj (Nat.not_lt_zero _)))
        linarith
      | succ m ih =>
        intro hm
        let i : Fin k := ⟨m, hm⟩
        let Pm := fun (t : (Fin k → Bool) × π.Pub × π.PrivA × π.PrivB) (j : Fin k) (_ : j.val < m) ↦
          t.1 j
        let Pm1 := fun (t : (Fin k → Bool) × π.Pub × π.PrivA × π.PrivB) (j : Fin k)
          (_ : j.val < m + 1) ↦ t.1 j
        let e : (∀ j : Fin k, j.val < m → Bool) × Bool → (∀ j : Fin k, j.val < m + 1 → Bool) :=
          fun pa j hj ↦ if hlt : j.val < m then pa.1 j hlt else pa.2
        have he : Function.Injective e := fun p₁ p₂ h ↦ by
          apply Prod.ext
          · funext j hj
            have := congrFun (congrFun h j) (Nat.lt_succ_of_lt hj)
            simpa [e, hj] using this
          · have := congrFun (congrFun h i) (Nat.lt_succ_self m)
            simpa [e, i] using this
        have heq (t : (Fin k → Bool) × π.Pub × π.PrivA × π.PrivB) : Pm1 t = e (Pm t, t.1 i) := by
          funext j hj
          by_cases hlt : j.val < m
          · simp [e, Pm1, Pm, hlt]
          · have hji : j = i := Fin.ext (show j.val = m by omega)
            subst hji; simp [e, Pm1, i]
        have hchain : conditionalEntropy (νA.map fun t ↦ ((t.2.1, trA t), Pm1 t)) ≤
            conditionalEntropy (νA.map fun t ↦ ((t.2.1, trA t), Pm t)) +
              conditionalEntropy (νA.map fun t ↦ ((t.2.1, trA t), t.1 i)) := by
          have hnn := condMutualInfo_nonneg (νA.map fun t ↦ ((t.2.1, trA t), Pm t, t.1 i))
          rw [condMutualInfo_map] at hnn
          rw [conditionalEntropy, conditionalEntropy, conditionalEntropy, PMF.map_comp,
            PMF.map_comp, PMF.map_comp]
          dsimp only [Function.comp_def]
          have h1 : entropy (νA.map fun t ↦ ((t.2.1, trA t), Pm1 t)) =
              entropy (νA.map fun t ↦ ((t.2.1, trA t), Pm t, t.1 i)) :=
            entropy_map_eq_of_comp νA
              (F := fun t ↦ ((t.2.1, trA t), Pm t, t.1 i)) (G := fun t ↦ ((t.2.1, trA t), Pm1 t))
              (e := Prod.map id e) (Function.injective_id.prodMap he)
              (fun t _ ↦ Prod.ext rfl (heq t))
          linarith
        have hsplit : (∑ j : Fin k, if j.val < m + 1 then
              conditionalEntropy (νA.map fun t ↦ ((t.2.1, trA t), t.1 j)) else 0) =
            (∑ j : Fin k, if j.val < m then
              conditionalEntropy (νA.map fun t ↦ ((t.2.1, trA t), t.1 j)) else 0) +
            conditionalEntropy (νA.map fun t ↦ ((t.2.1, trA t), t.1 i)) := by
          trans (∑ j : Fin k, ((if j.val < m then
              conditionalEntropy (νA.map fun t ↦ ((t.2.1, trA t), t.1 j)) else 0) +
              (if j = i then conditionalEntropy (νA.map fun t ↦ ((t.2.1, trA t), t.1 i)) else 0)))
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hlt : j.val < m
            · have hne : j ≠ i := fun h ↦ by subst h; dsimp only [i] at hlt; omega
              have hlt1 : j.val < m + 1 := by omega
              simp [hlt, hlt1, hne]
            · by_cases hji : j = i
              · subst hji; simp [i]
              · have hlt1 : ¬j.val < m + 1 := fun hc ↦ hji (Fin.ext (show j.val = m by omega))
                simp [hlt, hlt1, hji]
          · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i]; simp
        rw [hsplit]
        linarith [ih (Nat.le_of_succ_le hm)]
    have hfull := hstep k le_rfl
    simp only [Fin.is_lt, ↓reduceIte] at hfull
    refine le_trans (le_of_eq ?_) hfull
    rw [conditionalEntropy, conditionalEntropy, PMF.map_comp, PMF.map_comp]
    let e : (Fin k → Bool) → (∀ j : Fin k, j.val < k → Bool) := fun b j _ ↦ b j
    have he : Function.Injective e := fun b₁ b₂ h ↦
      funext fun j ↦ congrFun (congrFun h j) j.isLt
    have h1 := entropy_map_eq_of_comp νA (e := Prod.map id e) (Function.injective_id.prodMap he)
      (F := fun t ↦ ((t.2.1, trA t), t.1)) (G := fun t ↦ ((t.2.1, trA t), fun j _ ↦ t.1 j))
      (fun _ _ ↦ rfl)
    rw [h1]; rfl
  -- Step 3: Since `R_B ⊥ (b, M) | R` (in 1 round `trA` does not depend on `R_B`), conditioning on
  -- `R_B` preserves `H(b j | R, M)`, and Fano gives `H(b j | R, M, R_B) ≤ h₂(e_j)`.
  have htrA_rb : ∀ (b : Fin k → Bool) (pub : π.Pub) (ra : π.PrivA) (rb₁ rb₂ : π.PrivB),
      trA (b, pub, ra, rb₁) = trA (b, pub, ra, rb₂) := fun b pub ra rb₁ rb₂ ↦
    htr_indep _ _ _ _ _ _ _
  have hrb_indep (j : Fin k) :
      conditionalEntropy (νA.map fun t ↦ ((t.2.1, trA t), t.1 j)) =
        conditionalEntropy (νA.map fun t ↦ ((t.2.1, trA t, t.2.2.2), t.1 j)) := by
    have h0 : condMutualInfo (νA.map fun t ↦ ((t.2.1, trA t), t.1 j, t.2.2.2)) = 0 := by
      refine condMutualInfo_eq_zero_of_apply_eq_mul _
        (fun c bj ↦ ∑ b : Fin k → Bool, ∑ ra : π.PrivA,
          if b j = bj ∧ π.transcript (encodePairedVec h2k b) ℓ₀ c.1 ra
              ((π.privBDist c.1).support_nonempty.choose) = c.2 then
            uniformOfFintype (Fin k → Bool) b * π.pubDist c.1 * π.privADist c.1 ra else 0)
        (fun c rb ↦ π.privBDist c.1 rb) fun ⟨pub, m⟩ bj rb ↦ ?_
      rw [PMF.map_apply, tsum_fintype]
      have hνA_apply (t : (Fin k → Bool) × π.Pub × π.PrivA × π.PrivB) :
          νA t = uniformOfFintype (Fin k → Bool) t.1 * π.pubDist t.2.1 *
            π.privADist t.2.1 t.2.2.1 * π.privBDist t.2.1 t.2.2.2 := by
        rcases t with ⟨b, p, ra, rb'⟩
        dsimp only [νA]
        rw [PMF.bind_apply, tsum_eq_single b]
        · rw [PMF.bind_apply, tsum_eq_single p]
          · rw [PMF.bind_apply, tsum_eq_single ra]
            · rw [map_apply_of_injective _ (fun _ _ h ↦ by grind)]; ring
            · intro ra' hra'
              rw [mul_eq_zero]; right; rw [PMF.map_apply]
              exact tsum_eq_zero_iff.mpr fun _ ↦ by
                rw [ite_eq_right]; intro h; exact hra' (congrArg (fun x ↦ x.2.2.1) h).symm
          · intro p' hp'
            rw [mul_eq_zero]; right; rw [PMF.bind_apply]
            exact tsum_eq_zero_iff.mpr fun _ ↦ by
              rw [mul_eq_zero]; right; rw [PMF.map_apply]
              exact tsum_eq_zero_iff.mpr fun _ ↦ by
                rw [ite_eq_right]; intro h; exact hp' (congrArg (fun x ↦ x.2.1) h).symm
        · intro b' hb'
          rw [mul_eq_zero]; right; rw [PMF.bind_apply]
          exact tsum_eq_zero_iff.mpr fun _ ↦ by
            rw [mul_eq_zero]; right; rw [PMF.bind_apply]
            exact tsum_eq_zero_iff.mpr fun _ ↦ by
              rw [mul_eq_zero]; right; rw [PMF.map_apply]
              exact tsum_eq_zero_iff.mpr fun _ ↦ by
                rw [ite_eq_right]; intro h; exact hb' (congrArg Prod.fst h).symm
      simp_rw [hνA_apply]
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single pub]
      · rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ra _ ↦ ?_
        rw [Finset.sum_eq_single rb]
        · have ht_eq : trA (b, pub, ra, rb) =
              π.transcript (encodePairedVec h2k b) ℓ₀ pub ra
                ((π.privBDist pub).support_nonempty.choose) :=
            htrA_rb b pub ra rb _
          by_cases hc : b j = bj ∧
              π.transcript (encodePairedVec h2k b) ℓ₀ pub ra
                ((π.privBDist pub).support_nonempty.choose) = m
          · have h' : ((pub, m), bj, rb) = ((pub, trA (b, pub, ra, rb)), b j, rb) := by
              rw [ht_eq, hc.1, hc.2]
            rw [ite_eq_left h', ite_eq_left hc]
          · have h' : ((pub, m), bj, rb) ≠ ((pub, trA (b, pub, ra, rb)), b j, rb) := by
              intro h; apply hc; rw [ht_eq] at h
              exact ⟨(congrArg (fun x ↦ x.2.1) h).symm, (congrArg (fun x ↦ x.1.2) h).symm⟩
            rw [ite_eq_right (fun h ↦ absurd h h'), ite_eq_right (fun h ↦ absurd h hc), zero_mul]
        · intro rb' _ hrb'
          rw [ite_eq_right]; intro h; exact hrb' (congrArg (fun x ↦ x.2.2) h).symm
        · intro h; exact absurd (Finset.mem_univ rb) h
      · intro pub' _ hpub'
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        rw [ite_eq_right]; intro h; exact hpub' (congrArg (fun x ↦ x.1.1) h).symm
      · intro h; exact absurd (Finset.mem_univ pub) h
    rw [condMutualInfo_map] at h0
    rw [conditionalEntropy, conditionalEntropy, PMF.map_comp, PMF.map_comp]
    dsimp only [Function.comp_def]
    have e1 : entropy (νA.map fun t ↦ ((t.2.1, trA t, t.2.2.2), t.1 j)) =
        entropy (νA.map fun t ↦ ((t.2.1, trA t), t.1 j, t.2.2.2)) :=
      entropy_map_eq_of_comp νA
        (F := fun t ↦ ((t.2.1, trA t), t.1 j, t.2.2.2))
        (G := fun t ↦ ((t.2.1, trA t, t.2.2.2), t.1 j))
        (e := fun p : (π.Pub × π.Transcript) × Bool × π.PrivB ↦ ((p.1.1, p.1.2, p.2.2), p.2.1))
        (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
    have e2 : entropy (νA.map fun t ↦ (t.2.1, trA t, t.2.2.2)) =
        entropy (νA.map fun t ↦ ((t.2.1, trA t), t.2.2.2)) :=
      entropy_map_eq_of_comp νA
        (F := fun t ↦ ((t.2.1, trA t), t.2.2.2)) (G := fun t ↦ (t.2.1, trA t, t.2.2.2))
        (e := fun p : (π.Pub × π.Transcript) × π.PrivB ↦ (p.1.1, p.1.2, p.2))
        (fun _ _ h ↦ by grind) (fun _ _ ↦ rfl)
    linarith
  -- Step 4: Apply Fano to each coordinate `j : Fin k` with Bob's estimator `g j`.
  let g (j : Fin k) : π.Pub × π.Transcript × π.PrivB → Bool :=
    fun p ↦ π.out p.2.1 ⟨2 * j.val, by omega⟩ p.1 p.2.2
  let ej : Fin k → ℝ := fun j ↦
    (νA.toOuterMeasure {t | g j (t.2.1, trA t, t.2.2.2) ≠ t.1 j}).toReal
  have hfano (j : Fin k) :
      conditionalEntropy (νA.map fun t ↦ ((t.2.1, trA t, t.2.2.2), t.1 j)) ≤
        Real.binEntropy (ej j) / Real.log 2 := by
    have h := conditionalEntropy_map_le_binEntropy_add_mul_logb νA
      (fun t ↦ t.1 j) (fun t ↦ (t.2.1, trA t, t.2.2.2)) (g j)
    have hcard : Real.logb 2 ((Fintype.card Bool : ℝ) - 1) = 0 := by
      rw [Fintype.card_bool]; norm_num
    rw [hcard, mul_zero, add_zero] at h
    exact h
  have havg_err : (∑ j : Fin k, ej j) / k =
      π.errorProb (indDist hk h2k) (fun S ℓ a ↦ a = FixedWeightInd N k S ℓ) := by
    rw [CommProtocol.errorProb_eq_toOuterMeasure]
    have hsum_j : (νA.bind fun t ↦ (uniformOfFintype (Fin k)).map fun j ↦
          (encodePairedVec h2k t.1, (⟨2 * j.val, by omega⟩ : Fin N), t.2.1, t.2.2.1, t.2.2.2)) =
        (uniformOfFintype (Fin k)).bind fun j ↦ νA.map fun t ↦
          (encodePairedVec h2k t.1, (⟨2 * j.val, by omega⟩ : Fin N), t.2.1, t.2.2.1, t.2.2.2) := by
      ext ω
      rw [PMF.bind_apply, PMF.bind_apply, tsum_fintype, tsum_fintype]
      simp_rw [PMF.map_apply, tsum_fintype, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t _ ↦ by
        split_ifs <;> ring
    have hbind_eq : ((νA.bind fun t ↦ (uniformOfFintype (Fin k)).map fun j ↦
          (encodePairedVec h2k t.1, (⟨2 * j.val, by omega⟩ : Fin N), t.2.1, t.2.2.1,
            t.2.2.2)).toOuterMeasure
          {ω | ¬π.outOf ω = FixedWeightInd N k ω.1 ω.2.1}).toReal =
        (∑ j : Fin k, ej j) / k := by
      rw [hsum_j, PMF.toOuterMeasure_bind_apply, tsum_fintype, ENNReal.toReal_sum
        (fun j _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (toOuterMeasure_ne_top _ _))]
      simp_rw [ENNReal.toReal_mul, uniformOfFintype_apply, Fintype.card_fin,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, ← Finset.mul_sum, div_eq_inv_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [PMF.toOuterMeasure_map_apply]
      congr 2; ext t
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, outOf, transcriptOf, FixedWeightInd,
        encodePairedVec_even, g]
      have htr' : π.transcript (encodePairedVec h2k t.1) ⟨2 * j.val, by omega⟩
          t.2.1 t.2.2.1 t.2.2.2 = trA t := htr_indep _ _ _ _ _ _ _
      rw [htr']
    rw [show π.fullLaw (indDist hk h2k) = ν from rfl, hν_eq]
    exact hbind_eq.symm
  have herr_le : (∑ j : Fin k, ej j) / k ≤ 499 / 1000 := by
    rw [havg_err]
    exact (π.errorProb_le_iff_successProb_ge (indDist hk h2k)
      (fun S ℓ a ↦ a = FixedWeightInd N k S ℓ) (499 / 1000)).mpr (by linarith)
  have herr_nonneg : 0 ≤ (∑ j : Fin k, ej j) / k :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (Nat.cast_nonneg k)
  have hej_mem (j : Fin k) : ej j ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    dsimp only [ej]
    rw [toOuterMeasure_toReal_eq_sum_ite]
    calc ∑ t, (νA t).toReal * (if t ∈ _ then 1 else 0)
        ≤ ∑ t, (νA t).toReal := Finset.sum_le_sum fun t _ ↦ by
          split_ifs <;> nlinarith [ENNReal.toReal_nonneg (a := νA t)]
      _ = 1 := sum_toReal νA
  -- Step 5: Jensen on `Real.binEntropy` + `binEntropy_div_log_two_le`.
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hjensen := Real.strictConcave_binEntropy.concaveOn.le_map_sum
    (t := (Finset.univ : Finset (Fin k))) (w := fun _ ↦ (k : ℝ)⁻¹) (p := ej)
    (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hk_pos.ne'])
    (fun j _ ↦ hej_mem j)
  simp only [smul_eq_mul] at hjensen
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← div_eq_inv_mul, ← div_eq_inv_mul] at hjensen
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hH_sum_le : ∑ j : Fin k, conditionalEntropy (νA.map fun t ↦ ((t.2.1, trA t), t.1 j)) ≤
      (k : ℝ) * (1 - 1 / 500000) := by
    have h1 : (∑ j : Fin k, conditionalEntropy (νA.map fun t ↦ ((t.2.1, trA t), t.1 j))) / k ≤
        Real.binEntropy ((∑ j : Fin k, ej j) / k) / Real.log 2 := by
      calc (∑ j : Fin k, conditionalEntropy (νA.map fun t ↦ ((t.2.1, trA t), t.1 j))) / k
          ≤ (∑ j : Fin k, Real.binEntropy (ej j) / Real.log 2) / k := by
            refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ ?_) hk_pos.le
            rw [hrb_indep j]; exact hfano j
        _ = ((∑ j : Fin k, Real.binEntropy (ej j)) / k) / Real.log 2 := by
            rw [← Finset.sum_div, div_right_comm]
        _ ≤ Real.binEntropy ((∑ j : Fin k, ej j) / k) / Real.log 2 :=
            div_le_div_of_nonneg_right hjensen hlog2_pos.le
    have hbin := binEntropy_div_log_two_le ((∑ j : Fin k, ej j) / k) herr_nonneg (by linarith)
    have hsq : (1 / 1000000 : ℝ) ≤ ((∑ j : Fin k, ej j) / k - 1 / 2) ^ 2 := by nlinarith
    have h2 : (∑ j : Fin k, conditionalEntropy (νA.map fun t ↦ ((t.2.1, trA t), t.1 j))) / k ≤
        1 - 1 / 500000 := by linarith
    exact (div_le_iff₀ hk_pos).mp h2 |> fun h ↦ by linarith
  linarith

end IndexingLB

end

end Papers.arxiv_2607_07396
