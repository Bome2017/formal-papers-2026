module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Katzper Michno, "Boolean
   PCSPs through the lens of Fourier Analysis", arXiv:2604.22742,
   https://arxiv.org/abs/2604.22742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22742.PTFRegular

/-!
# General Noise Sensitivity Bound for Polynomial Threshold Functions

This module completes Appendix B (`appendix/s.ptfs-low-degree-concentration.tex`) of
arXiv:2604.22742 on top of `PTFRegular.lean`:

- `IsDeterminedPoly`, `random_restriction_determined` (**Lemma B.9**)
- `aux_for_induction` (**Claim B.10**)
- `ptf_noise_sensitivity_bound` (**Theorem B.1**):
  `NS_{1 - δ}^{(p)}[f] ≤ C(λ, k) * δ ^ (1 / (8 k + 2))` for `p ∈ (λ, 1 - λ)` and `f ∈ PTF_k`.
-/

public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory Cslib.BitString

namespace Papers.arxiv_2604_22742

/-- A multilinear polynomial `Q` is `ε`-determined over `μ_p` if either `Pr[Q > 0] ≤ ε` or
`Pr[Q ≤ 0] ≤ ε`. -/
@[expose] def IsDeterminedPoly {n : ℕ} (p ε : ℝ) (Q : Finset (Fin n) → ℝ) : Prop :=
  (∑ x with 0 < multilinearEval Q (fun i => biasedChiSingle p (x i)), bernoulliWeight p x ≤ ε) ∨
  (∑ x with multilinearEval Q (fun i => biasedChiSingle p (x i)) ≤ 0, bernoulliWeight p x ≤ ε)

/-- Generalized **Lemma B.9**: if `M ≤ criticalIndex Q ε_reg` satisfies
`k * (1 - ε_reg ^ 2) ^ M ≤ min (1 / 2) (ε_det / 8)`, then randomly restricting the top `M`
coordinates produces a `(β * ε_det)`-determined polynomial with probability `≥ τ(λ, k) > 0`. -/
theorem random_restriction_determined_of_le_critical {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1 / 2) {k : ℕ} (hk : 1 ≤ k) :
    ∃ β τ : ℝ, 0 < β ∧ 0 < τ ∧
      ∀ {n M : ℕ} {p ε_reg ε_det : ℝ}, lam < p → p < 1 - lam → 0 < ε_det →
        ∀ Q : Finset (Fin n) → ℝ, IsMultilinearDeg k Q →
          M ≤ criticalIndex Q ε_reg →
          (k : ℝ) * (1 - ε_reg ^ 2) ^ M ≤ min (1 / 2) (ε_det / 8) →
          let Z := criticalPrefix Q M
          τ ≤ bernoulliProb p fun x =>
            IsDeterminedPoly p (β * ε_det)
              (polyRestrict Q Z (fun i => biasedChiSingle p (x i))) := by
  classical
  obtain ⟨C₄, hC4_pos, h4⟩ := biased_hypercontractivity_2_4 hlam0 hlam1 k
  let τ : ℝ := 9 / (32 * C₄)
  let β : ℝ := 1 / τ
  have hτ_pos : 0 < τ := by positivity
  have hβ_pos : 0 < β := by positivity
  refine ⟨β, τ, hβ_pos, hτ_pos, fun {n M p ε_reg ε_det} hlp hpl hεd Q hdeg hMK hdecay => ?_⟩
  intro Z
  rw [bernoulliProb_eq_sum]
  have hp0 : 0 < p := lt_trans hlam0 hlp
  have hp1 : p < 1 := lt_trans hpl (by linarith)
  have hsum_w : ∑ x : Fin n → Bool, bernoulliWeight p x = 1 := by
    simpa [prodWeight_const] using sum_prodWeight (ι := Fin n) (fun _ => p)
  have hC4_ge1 : 1 ≤ C₄ := by
    have h1 := h4 (n := n) hlp hpl (fun S : Finset (Fin n) => if S = ∅ then 1 else 0)
      (fun S hS => by
        have hne : S ≠ ∅ := by intro h; rw [h] at hS; simp at hS
        simp [hne])
    have hev (x : Fin n → Bool) :
        multilinearEval (fun S : Finset (Fin n) => if S = ∅ then (1 : ℝ) else 0)
          (fun i => biasedChiSingle p (x i)) = 1 := by
      rw [multilinearEval_def, Finset.sum_eq_single ∅]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact (h (Finset.mem_univ ∅)).elim
    simp_rw [hev] at h1
    simp only [distExpect_eq_sum, one_pow, mul_one, hsum_w] at h1
    linarith
  have hτ_le1 : τ ≤ 1 := by dsimp only [τ]; rw [div_le_one (by positivity)]; linarith
  set tot : ℝ := ∑ S : Finset (Fin n), Q S ^ 2
  have htot_nn : 0 ≤ tot := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases eq_or_lt_of_le htot_nn with htot0 | htot_pos
  · -- Zero polynomial: `0 ≤ 0` everywhere, so `Pr[0 > 0] = 0 ≤ β * ε_det`.
    have hQ0 (S : Finset (Fin n)) : Q S = 0 := by
      have hle : Q S ^ 2 ≤ tot := Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ S)
      exact sq_eq_zero_iff.1 (le_antisymm (hle.trans htot0.symm.le) (sq_nonneg _))
    have hall (x : Fin n → Bool) :
        IsDeterminedPoly p (β * ε_det) (polyRestrict Q Z (fun i => biasedChiSingle p (x i))) := by
      left
      have hev0 (z : Fin n → Bool) :
          multilinearEval (polyRestrict Q Z (fun i => biasedChiSingle p (x i)))
            (fun i => biasedChiSingle p (z i)) = 0 := by
        rw [multilinearEval_polyRestrict, multilinearEval_def]
        exact Finset.sum_eq_zero fun S _ => by rw [hQ0 S, zero_mul]
      simp_rw [hev0, lt_irrefl, Finset.filter_false, Finset.sum_empty]
      positivity
    have hfilt : (Finset.univ.filter fun x : Fin n → Bool =>
        IsDeterminedPoly p (β * ε_det)
          (polyRestrict Q Z (fun i => biasedChiSingle p (x i)))) = Finset.univ := by
      ext x; simp [hall x]
    rw [hfilt, hsum_w]; exact hτ_le1
  -- Decompose `Q = Q_in + Q_out` according to `S ⊆ Z`.
  let Q_in : Finset (Fin n) → ℝ := fun S => if S ⊆ Z then Q S else 0
  let Q_out : Finset (Fin n) → ℝ := fun S => if S ⊆ Z then 0 else Q S
  have hQin_deg : IsMultilinearDeg k Q_in := fun S hS => by
    simp only [Q_in]; split_ifs <;> [exact hdeg S hS; rfl]
  set E_in : ℝ := ∑ S with S ⊆ Z, Q S ^ 2
  set E_out : ℝ := ∑ S with ¬ S ⊆ Z, Q S ^ 2
  have htot_eq : tot = E_in + E_out := by
    simpa only [tot, E_in, E_out] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin n) => S ⊆ Z)
        (fun S => Q S ^ 2)).symm
  have hEout_le : E_out ≤ (k : ℝ) * (1 - ε_reg ^ 2) ^ M * tot := by
    have h1 : E_out ≤ tailInfluenceSum Q M := by
      rw [← sum_compl_criticalPrefix_eq_tail]
      calc E_out
          ≤ ∑ S with ¬ S ⊆ Z, ((S \ Z).card : ℝ) * Q S ^ 2 := by
            refine Finset.sum_le_sum fun S hS => ?_
            have hns : ¬ S ⊆ Z := (Finset.mem_filter.1 hS).2
            have hne : (S \ Z).Nonempty := Finset.sdiff_nonempty.2 hns
            have h1 : (1 : ℝ) ≤ ((S \ Z).card : ℝ) := by
              exact_mod_cast Finset.one_le_card.2 hne
            exact le_mul_of_one_le_left (sq_nonneg _) h1
        _ = ∑ i with i ∉ Z, multilinearInfluence Q i := by
            simp_rw [multilinearInfluence_def, Finset.sum_filter]
            have hrhs : (∑ i : Fin n,
                if i ∉ Z then ∑ S : Finset (Fin n), if i ∈ S then Q S ^ 2 else 0 else 0) =
                ∑ i : Fin n, ∑ S : Finset (Fin n),
                  if i ∉ Z ∧ i ∈ S then Q S ^ 2 else 0 := by
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hi : i ∉ Z
              · simp [hi]
              · simp [hi]
            rw [hrhs, Finset.sum_comm]
            refine Finset.sum_congr rfl fun S _ => ?_
            by_cases hS : S ⊆ Z
            · simp only [hS, not_true_eq_false, ↓reduceIte]
              symm
              refine Finset.sum_eq_zero fun i _ => ?_
              by_cases hi : i ∈ Z
              · simp [hi]
              · have hiS : i ∉ S := fun h => hi (hS h)
                simp [hi, hiS]
            · simp only [hS, not_false_eq_true, ↓reduceIte]
              have hcnt : (∑ i : Fin n, if i ∉ Z ∧ i ∈ S then Q S ^ 2 else 0) =
                  ((S \ Z).card : ℝ) * Q S ^ 2 := by
                have hfilt : (Finset.univ.filter fun i : Fin n => i ∉ Z ∧ i ∈ S) = S \ Z := by
                  ext i; simp [and_comm]
                rw [← nsmul_eq_mul, ← Finset.sum_const, ← hfilt, Finset.sum_filter]
              exact hcnt.symm
    have h2 : tailInfluenceSum Q 0 ≤ (k : ℝ) * tot := by
      have h0eq : tailInfluenceSum Q 0 = ∑ i : Fin n, multilinearInfluence Q i := by
        rw [← sum_compl_criticalPrefix_eq_tail]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext i; simp [criticalPrefix_eq]
      rw [h0eq, sum_multilinearInfluence, Finset.mul_sum]
      refine Finset.sum_le_sum fun S _ => ?_
      rcases le_or_gt S.card k with hSk | hSk
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hSk) (sq_nonneg _)
      · rw [hdeg S hSk]; simp
    have hdec_nn : 0 ≤ (1 - ε_reg ^ 2) ^ M := by
      have h0 : 0 ≤ tailInfluenceSum Q M :=
        Finset.sum_nonneg fun _ _ => multilinearInfluence_nonneg Q _
      by_cases ht0 : tailInfluenceSum Q 0 = 0
      · have hpow_ge : 0 ≤ (k : ℝ) * (1 - ε_reg ^ 2) ^ M := by
          rcases M with _ | M'
          · simp
          · exfalso
            have h0lt : 0 < criticalIndex Q ε_reg := by omega
            obtain ⟨j₀, _, hj0_gt⟩ := exists_gt_of_lt_criticalIndex Q ε_reg h0lt
            rw [ht0, mul_zero] at hj0_gt
            have hle : multilinearInfluence Q (influenceSortPerm Q j₀) ≤ tailInfluenceSum Q 0 :=
              Finset.single_le_sum (fun _ _ => multilinearInfluence_nonneg Q _)
                (Finset.mem_filter.2 ⟨Finset.mem_univ j₀, Nat.zero_le _⟩)
            linarith
        exact nonneg_of_mul_nonneg_right hpow_ge (by exact_mod_cast (by omega : 0 < k))
      · have hpos0 : 0 < tailInfluenceSum Q 0 :=
          lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => multilinearInfluence_nonneg Q _)
            (Ne.symm ht0)
        have hp := tailInfluenceSum_le_pow Q hMK
        nlinarith
    calc E_out ≤ tailInfluenceSum Q M := h1
      _ ≤ (1 - ε_reg ^ 2) ^ M * tailInfluenceSum Q 0 := tailInfluenceSum_le_pow Q hMK
      _ ≤ (1 - ε_reg ^ 2) ^ M * ((k : ℝ) * tot) := mul_le_mul_of_nonneg_left h2 hdec_nn
      _ = (k : ℝ) * (1 - ε_reg ^ 2) ^ M * tot := by ring
  have hEout_small : E_out ≤ (ε_det / 4) * E_in := by
    have hd1 : (k : ℝ) * (1 - ε_reg ^ 2) ^ M ≤ 1 / 2 := hdecay.trans (min_le_left _ _)
    have hd2 : (k : ℝ) * (1 - ε_reg ^ 2) ^ M ≤ ε_det / 8 := hdecay.trans (min_le_right _ _)
    have hEout_half : E_out ≤ tot / 2 := by nlinarith
    have hEin_ge : tot / 2 ≤ E_in := by linarith
    have h1 : E_out ≤ (ε_det / 8) * tot := by nlinarith
    nlinarith
  have hEin_pos : 0 < E_in := by
    have hd1 : (k : ℝ) * (1 - ε_reg ^ 2) ^ M ≤ 1 / 2 := hdecay.trans (min_le_left _ _)
    nlinarith
  -- Define `f_in(x) = Q_in(χ(x))` and `f_out(x) = Q_out(χ(x))`.
  let f_in : (Fin n → Bool) → ℝ := fun x => multilinearEval Q_in (fun i => biasedChiSingle p (x i))
  let f_out : (Fin n → Bool) → ℝ :=
    fun x => multilinearEval Q_out (fun i => biasedChiSingle p (x i))
  have hfin_dep (x z : Fin n → Bool) : f_in (Z.piecewise x z) = f_in x := by
    simp only [f_in, multilinearEval_def, Q_in]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs with hSZ
    · congr 1
      refine Finset.prod_congr rfl fun i hi => by
        rw [Finset.piecewise_eq_of_mem _ _ _ (hSZ hi)]
    · simp
  have hsum_in_out (x : Fin n → Bool) :
      multilinearEval Q (fun i => biasedChiSingle p (x i)) = f_in x + f_out x := by
    simp only [f_in, f_out, multilinearEval_def, Q_in, Q_out, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
  have hE_fin2 : distExpect (bernoulliWeight p) (fun x => f_in x ^ 2) = E_in := by
    change bernoulliAverage p (fun x => f_in x ^ 2) = E_in
    rw [biased_parseval hp0 hp1]
    simp_rw [f_in, biasedFourierCoeff_multilinearEval hp0 hp1, Q_in]
    dsimp only [E_in]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
  have hE_fout2 : distExpect (bernoulliWeight p) (fun x => f_out x ^ 2) = E_out := by
    change bernoulliAverage p (fun x => f_out x ^ 2) = E_out
    rw [biased_parseval hp0 hp1]
    simp_rw [f_out, biasedFourierCoeff_multilinearEval hp0 hp1, Q_out]
    dsimp only [E_out]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
  have hE_fin4 : distExpect (bernoulliWeight p) (fun x => (f_in x ^ 2) ^ 2) ≤ C₄ * E_in ^ 2 := by
    have h := h4 hlp hpl Q_in hQin_deg
    simpa only [f_in, ← pow_mul, hE_fin2] using h
  -- Paley–Zygmund on `f_in^2` with `t = 1/4` gives `Pr[f_in^2 > E_in / 4] ≥ 2 τ`.
  have hE_fin4_pos : 0 < ∑ x : Fin n → Bool, bernoulliWeight p x * (f_in x ^ 2) ^ 2 := by
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n → Bool))
      (fun x => Real.sqrt (bernoulliWeight p x))
      (fun x => Real.sqrt (bernoulliWeight p x) * f_in x ^ 2)
    have hlhs : ∑ x : Fin n → Bool,
        Real.sqrt (bernoulliWeight p x) *
          (Real.sqrt (bernoulliWeight p x) * f_in x ^ 2) = E_in := by
      rw [← hE_fin2, distExpect_eq_sum]
      refine Finset.sum_congr rfl fun x _ => by
        rw [← mul_assoc, Real.mul_self_sqrt (bernoulliWeight_nonneg hp0.le hp1.le x)]
    have hr1 : ∑ x : Fin n → Bool, Real.sqrt (bernoulliWeight p x) ^ 2 = 1 := by
      rw [← hsum_w]
      exact Finset.sum_congr rfl fun x _ => Real.sq_sqrt (bernoulliWeight_nonneg hp0.le hp1.le x)
    have hr2 : ∑ x : Fin n → Bool, (Real.sqrt (bernoulliWeight p x) * f_in x ^ 2) ^ 2 =
        ∑ x : Fin n → Bool, bernoulliWeight p x * (f_in x ^ 2) ^ 2 :=
      Finset.sum_congr rfl fun x _ => by
        rw [mul_pow, Real.sq_sqrt (bernoulliWeight_nonneg hp0.le hp1.le x)]
    rw [hlhs, hr1, hr2, one_mul] at hCS
    exact lt_of_lt_of_le (sq_pos_of_pos hEin_pos) hCS
  have hPZ := paley_zygmunt_fin (bernoulliWeight_nonneg hp0.le hp1.le) hsum_w
    (fun x => sq_nonneg (f_in x)) (t := 1 / 4) (by norm_num) (by norm_num) hE_fin4_pos
  have hGood_prob : 2 * τ ≤ ∑ x with (1 / 4 : ℝ) * E_in < f_in x ^ 2, bernoulliWeight p x := by
    have h1 : 2 * τ ≤ (1 - (1 / 4 : ℝ)) ^ 2 * E_in ^ 2 /
        (∑ x : Fin n → Bool, bernoulliWeight p x * (f_in x ^ 2) ^ 2) := by
      rw [le_div_iff₀ hE_fin4_pos]
      calc 2 * τ * ∑ x : Fin n → Bool, bernoulliWeight p x * (f_in x ^ 2) ^ 2
          ≤ 2 * τ * (C₄ * E_in ^ 2) := mul_le_mul_of_nonneg_left hE_fin4 (by positivity)
        _ = (1 - (1 / 4 : ℝ)) ^ 2 * E_in ^ 2 := by dsimp only [τ]; field_simp [hC4_pos.ne']; ring
    rw [← hE_fin2] at h1 ⊢
    exact h1.trans hPZ
  -- Independent resampling of `Zᶜ` preserves `bernoulliWeight p`!
  have hpiece_expect (φ : (Fin n → Bool) → ℝ) :
      ∑ x : Fin n → Bool, bernoulliWeight p x *
          (∑ z : Fin n → Bool, bernoulliWeight p z * φ (Z.piecewise x z)) =
        ∑ w : Fin n → Bool, bernoulliWeight p w * φ w := by
    have hprod_id (x z : Fin n → Bool) :
        bernoulliWeight p x * bernoulliWeight p z =
          bernoulliWeight p (Z.piecewise x z) * bernoulliWeight p (Z.piecewise z x) := by
      simp only [bernoulliWeight, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ Z
      · simp [Finset.piecewise_eq_of_mem _ _ _ hi]
      · simp [Finset.piecewise_eq_of_notMem _ _ _ hi, mul_comm]
    let e : (Fin n → Bool) × (Fin n → Bool) ≃ (Fin n → Bool) × (Fin n → Bool) :=
      { toFun := fun q => (Z.piecewise q.1 q.2, Z.piecewise q.2 q.1)
        invFun := fun q => (Z.piecewise q.1 q.2, Z.piecewise q.2 q.1)
        left_inv := fun ⟨x, z⟩ => by
          ext i <;> by_cases hi : i ∈ Z <;> simp [hi]
        right_inv := fun ⟨x, z⟩ => by
          ext i <;> by_cases hi : i ∈ Z <;> simp [hi] }
    calc ∑ x : Fin n → Bool, bernoulliWeight p x *
            (∑ z : Fin n → Bool, bernoulliWeight p z * φ (Z.piecewise x z))
        = ∑ q : (Fin n → Bool) × (Fin n → Bool),
            bernoulliWeight p q.1 * bernoulliWeight p q.2 * φ (Z.piecewise q.1 q.2) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
      _ = ∑ q : (Fin n → Bool) × (Fin n → Bool),
            bernoulliWeight p (e q).1 * bernoulliWeight p (e q).2 * φ (e q).1 := by
          refine Finset.sum_congr rfl fun ⟨x, z⟩ _ => by
            dsimp only [e, Equiv.coe_fn_mk]; rw [hprod_id]
      _ = ∑ q : (Fin n → Bool) × (Fin n → Bool),
            bernoulliWeight p q.1 * bernoulliWeight p q.2 * φ q.1 :=
          e.sum_comp (fun q => bernoulliWeight p q.1 * bernoulliWeight p q.2 * φ q.1)
      _ = ∑ w : Fin n → Bool, bernoulliWeight p w * φ w := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun w _ => ?_
          have : ∑ z : Fin n → Bool, bernoulliWeight p w * bernoulliWeight p z * φ w =
              (∑ z : Fin n → Bool, bernoulliWeight p z) * (bernoulliWeight p w * φ w) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ => by ring
          rw [this, hsum_w, one_mul]
  -- Conditional probability `q_bad(x) := Pr_z[f_out(x_Z, z_{Zᶜ})^2 ≥ E_in/4]` has mean `≤ ε_det`.
  let q_bad (x : Fin n → Bool) : ℝ :=
    ∑ z with (1 / 4 : ℝ) * E_in ≤ f_out (Z.piecewise x z) ^ 2, bernoulliWeight p z
  have hEq_bad : ∑ x : Fin n → Bool, bernoulliWeight p x * q_bad x ≤ ε_det := by
    have heq_tot : ∑ x : Fin n → Bool, bernoulliWeight p x * q_bad x =
        ∑ w with (1 / 4 : ℝ) * E_in ≤ f_out w ^ 2, bernoulliWeight p w := by
      have h1 := hpiece_expect (fun w => if (1 / 4 : ℝ) * E_in ≤ f_out w ^ 2 then (1 : ℝ) else 0)
      have hl : ∑ x : Fin n → Bool, bernoulliWeight p x * q_bad x =
          ∑ x : Fin n → Bool, bernoulliWeight p x *
            ∑ z : Fin n → Bool, bernoulliWeight p z *
              (if (1 / 4 : ℝ) * E_in ≤ f_out (Z.piecewise x z) ^ 2 then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1; simp only [q_bad, Finset.sum_filter]
        refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
      have hr : ∑ w with (1 / 4 : ℝ) * E_in ≤ f_out w ^ 2, bernoulliWeight p w =
          ∑ w : Fin n → Bool, bernoulliWeight p w *
            (if (1 / 4 : ℝ) * E_in ≤ f_out w ^ 2 then (1 : ℝ) else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
      rw [hl, hr, h1]
    rw [heq_tot]
    have hmk : ((1 / 4 : ℝ) * E_in) *
        (∑ w with (1 / 4 : ℝ) * E_in ≤ f_out w ^ 2, bernoulliWeight p w) ≤ E_out := by
      rw [← hE_fout2, distExpect_eq_sum, Finset.mul_sum]
      calc ∑ w with (1 / 4 : ℝ) * E_in ≤ f_out w ^ 2,
              ((1 / 4 : ℝ) * E_in) * bernoulliWeight p w
          ≤ ∑ w with (1 / 4 : ℝ) * E_in ≤ f_out w ^ 2, bernoulliWeight p w * f_out w ^ 2 := by
            refine Finset.sum_le_sum fun w hw => ?_
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (Finset.mem_filter.1 hw).2
              (bernoulliWeight_nonneg hp0.le hp1.le w)
        _ ≤ ∑ w : Fin n → Bool, bernoulliWeight p w * f_out w ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun w =>
              mul_nonneg (bernoulliWeight_nonneg hp0.le hp1.le w) (sq_nonneg _)
    nlinarith
  -- By Markov, `Pr_x[q_bad x > β * ε_det] ≤ τ` (since `β = 1 / τ`).
  set Bad := Finset.univ.filter fun x : Fin n → Bool => β * ε_det < q_bad x
  have hBad_prob : ∑ x ∈ Bad, bernoulliWeight p x ≤ τ := by
    have hmk : (β * ε_det) * ∑ x ∈ Bad, bernoulliWeight p x ≤
        ∑ x : Fin n → Bool, bernoulliWeight p x * q_bad x := by
      rw [Finset.mul_sum]
      calc ∑ x ∈ Bad, (β * ε_det) * bernoulliWeight p x
          ≤ ∑ x ∈ Bad, bernoulliWeight p x * q_bad x := by
            refine Finset.sum_le_sum fun x hx => ?_
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (Finset.mem_filter.1 hx).2.le
              (bernoulliWeight_nonneg hp0.le hp1.le x)
        _ ≤ ∑ x : Fin n → Bool, bernoulliWeight p x * q_bad x :=
            Finset.sum_le_univ_sum_of_nonneg fun x =>
              mul_nonneg (bernoulliWeight_nonneg hp0.le hp1.le x)
                (Finset.sum_nonneg fun _ _ => bernoulliWeight_nonneg hp0.le hp1.le _)
    have h2 : β * ε_det * τ = ε_det := by dsimp only [β]; field_simp [hτ_pos.ne']
    nlinarith
  set Good := Finset.univ.filter fun x : Fin n → Bool => (1 / 4 : ℝ) * E_in < f_in x ^ 2
  set Det := Finset.univ.filter fun x : Fin n → Bool =>
    IsDeterminedPoly p (β * ε_det) (polyRestrict Q Z (fun i => biasedChiSingle p (x i)))
  have hsub : Good \ Bad ⊆ Det := by
    intro x hx
    rw [Finset.mem_sdiff] at hx
    have hfin_gt : (1 / 4 : ℝ) * E_in < f_in x ^ 2 := (Finset.mem_filter.1 hx.1).2
    have hqle : q_bad x ≤ β * ε_det := by
      by_contra hlt; push Not at hlt
      exact hx.2 (Finset.mem_filter.2 ⟨Finset.mem_univ x, hlt⟩)
    refine Finset.mem_filter.2 ⟨Finset.mem_univ x, ?_⟩
    have hQ_piece (z : Fin n → Bool) :
        multilinearEval (polyRestrict Q Z (fun i => biasedChiSingle p (x i)))
          (fun i => biasedChiSingle p (z i)) =
          f_in x + f_out (Z.piecewise x z) := by
      rw [multilinearEval_polyRestrict]
      have hpw : Z.piecewise (fun i => biasedChiSingle p (x i))
            (fun i => biasedChiSingle p (z i)) =
          fun i => biasedChiSingle p (Z.piecewise x z i) := by
        ext i; by_cases hi : i ∈ Z <;> simp [hi]
      rw [hpw, hsum_in_out, hfin_dep]
    rcases lt_or_ge 0 (f_in x) with hpos | hneg
    · right
      have hsub_z : (Finset.univ.filter fun z : Fin n → Bool =>
            multilinearEval (polyRestrict Q Z (fun i => biasedChiSingle p (x i)))
              (fun i => biasedChiSingle p (z i)) ≤ 0) ⊆
          Finset.univ.filter fun z : Fin n → Bool =>
            (1 / 4 : ℝ) * E_in ≤ f_out (Z.piecewise x z) ^ 2 := by
        intro z hz
        have hle0 := (Finset.mem_filter.1 hz).2
        rw [hQ_piece z] at hle0
        refine Finset.mem_filter.2 ⟨Finset.mem_univ z, ?_⟩
        have h1 : f_in x ^ 2 ≤ f_out (Z.piecewise x z) ^ 2 := by nlinarith only [hpos, hle0]
        linarith only [h1, hfin_gt]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_z
        fun _ _ _ => bernoulliWeight_nonneg hp0.le hp1.le _).trans hqle
    · left
      have hsub_z : (Finset.univ.filter fun z : Fin n → Bool =>
            0 < multilinearEval (polyRestrict Q Z (fun i => biasedChiSingle p (x i)))
              (fun i => biasedChiSingle p (z i))) ⊆
          Finset.univ.filter fun z : Fin n → Bool =>
            (1 / 4 : ℝ) * E_in ≤ f_out (Z.piecewise x z) ^ 2 := by
        intro z hz
        have hgt0 := (Finset.mem_filter.1 hz).2
        rw [hQ_piece z] at hgt0
        refine Finset.mem_filter.2 ⟨Finset.mem_univ z, ?_⟩
        have h1 : f_in x ^ 2 ≤ f_out (Z.piecewise x z) ^ 2 := by nlinarith only [hneg, hgt0]
        linarith only [h1, hfin_gt]
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_z
        fun _ _ _ => bernoulliWeight_nonneg hp0.le hp1.le _).trans hqle
  have hdiff_ge : (∑ x ∈ Good, bernoulliWeight p x) - (∑ x ∈ Bad, bernoulliWeight p x) ≤
      ∑ x ∈ Good \ Bad, bernoulliWeight p x := by
    have h1 : ∑ x ∈ Good, bernoulliWeight p x =
        (∑ x ∈ Good \ Bad, bernoulliWeight p x) + ∑ x ∈ Good ∩ Bad, bernoulliWeight p x := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter Good Bad), Finset.sdiff_union_inter]
    have h2 : ∑ x ∈ Good ∩ Bad, bernoulliWeight p x ≤ ∑ x ∈ Bad, bernoulliWeight p x :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun x _ _ => bernoulliWeight_nonneg hp0.le hp1.le x
    linarith
  have hmono : ∑ x ∈ Good \ Bad, bernoulliWeight p x ≤ ∑ x ∈ Det, bernoulliWeight p x :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => bernoulliWeight_nonneg hp0.le hp1.le x
  linarith

/-- **Lemma B.9** (`appendix/s.ptfs-low-degree-concentration.tex:266-304`):
if the `ε`-critical index `K(Q, ε)` is at least `c * log_{1 - ε^2}(ε / 2)`, then a random
restriction of the top `K` coordinates is `(β * ε)`-determined with probability `≥ τ(λ, k)`. -/
theorem random_restriction_determined {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ β c τ : ℝ, 0 < β ∧ 0 < c ∧ 0 < τ ∧
      ∀ {n : ℕ} {p ε : ℝ}, lam < p → p < 1 - lam → 0 < ε → ε < 1 →
        ∀ Q : Finset (Fin n) → ℝ, IsMultilinearDeg k Q →
          c * (Real.log (ε / 2) / Real.log (1 - ε ^ 2)) ≤ (criticalIndex Q ε : ℝ) →
          let Z := criticalPrefix Q (criticalIndex Q ε)
          τ ≤ bernoulliProb p fun x =>
            IsDeterminedPoly p (β * ε)
              (polyRestrict Q Z (fun i => biasedChiSingle p (x i))) := by
  obtain ⟨β, τ, hβ, hτ, hgen⟩ := random_restriction_determined_of_le_critical hlam0 hlam1 hk
  let c : ℝ := 1 + Real.log (8 * (k : ℝ)) / Real.log 2
  have hc_pos : 0 < c := by
    have h1 : (1 : ℝ) ≤ 8 * (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hlog_nn : 0 ≤ Real.log (8 * (k : ℝ)) := Real.log_nonneg h1
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  refine ⟨β, c, τ, hβ, hc_pos, hτ, fun {n p ε} hlp hpl hε0 hε1 Q hdeg hK => ?_⟩
  refine hgen hlp hpl hε0 Q hdeg le_rfl ?_
  have h1m : 0 < 1 - ε ^ 2 := by nlinarith
  have hlog_neg : Real.log (1 - ε ^ 2) < 0 := Real.log_neg h1m (by nlinarith)
  have hlog_e2 : Real.log (ε / 2) ≤ -Real.log 2 := by
    have : ε / 2 ≤ 1 / 2 := by linarith
    calc Real.log (ε / 2) ≤ Real.log (1 / 2) := Real.log_le_log (by positivity) this
      _ = -Real.log 2 := by rw [one_div, Real.log_inv]
  have hlog_prod : (criticalIndex Q ε : ℝ) * Real.log (1 - ε ^ 2) ≤
      Real.log (min (1 / 2) (ε / 8) / (k : ℝ)) := by
    have h1 := mul_le_mul_of_nonpos_right hK hlog_neg.le
    rw [mul_assoc, div_mul_cancel₀ _ hlog_neg.ne] at h1
    have h2 : c * Real.log (ε / 2) ≤ Real.log (min (1 / 2) (ε / 8) / (k : ℝ)) := by
      have hmin : ε / (8 * (k : ℝ)) ≤ min (1 / 2) (ε / 8) / (k : ℝ) := by
        have hmin_eq : min (1 / 2 : ℝ) (ε / 8) = ε / 8 := min_eq_right (by linarith)
        rw [hmin_eq, div_div]
      have h3 : Real.log (ε / (8 * (k : ℝ))) ≤ Real.log (min (1 / 2) (ε / 8) / (k : ℝ)) :=
        Real.log_le_log (by positivity) hmin
      have h4 : c * Real.log (ε / 2) ≤ Real.log (ε / (8 * (k : ℝ))) := by
        dsimp only [c]
        rw [add_mul, one_mul, Real.log_div hε0.ne' (by norm_num),
          Real.log_div hε0.ne' (by positivity), Real.log_mul (by norm_num) (by positivity)]
        have hlog8 : Real.log 8 = 3 * Real.log 2 := by
          rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hterm : Real.log (8 * (k : ℝ)) / Real.log 2 * Real.log (ε / 2) ≤
            -Real.log (8 * (k : ℝ)) := by
          have h1' : Real.log (8 * (k : ℝ)) / Real.log 2 * Real.log (ε / 2) ≤
              Real.log (8 * (k : ℝ)) / Real.log 2 * (-Real.log 2) := by
            have h8k1 : (1 : ℝ) ≤ 8 * (k : ℝ) := by
              have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
              linarith
            exact mul_le_mul_of_nonneg_left hlog_e2 (div_nonneg (Real.log_nonneg h8k1) hlog2.le)
          refine h1'.trans_eq ?_; field_simp [hlog2.ne']
        rw [Real.log_div hε0.ne' (by norm_num), Real.log_mul (by norm_num) (by positivity)] at hterm
        linarith [hlog8, hlog2, hterm]
      exact h4.trans h3
    exact h1.trans h2
  have hexp := Real.exp_le_exp.2 hlog_prod
  rw [mul_comm, ← Real.rpow_def_of_pos h1m, Real.rpow_natCast,
    Real.exp_log (div_pos (lt_min (by norm_num) (by positivity))
      (by exact_mod_cast (by omega : 0 < k)))] at hexp
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  exact (le_div_iff₀ hk_pos).1 hexp |> fun h => by linarith

/-! ### Claim B.10 and Theorem B.1: General PTF Noise Sensitivity Bound -/

/-- Noise sensitivity of an `ε`-determined Boolean function is at most `2 ε`. -/
private theorem noiseSensitivity_le_of_determined {n : ℕ} {p δ ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) {Q : Finset (Fin n) → ℝ} (hdet : IsDeterminedPoly p ε Q) :
    biasedNoiseSensitivity p δ
      (fun x => sgnBool (multilinearEval Q (fun i => biasedChiSingle p (x i)))) ≤ 2 * ε := by
  let f : (Fin n → Bool) → Bool :=
    fun x => sgnBool (multilinearEval Q (fun i => biasedChiSingle p (x i)))
  have hbound (b : Bool) :
      biasedNoiseSensitivity p δ f ≤
        2 * ∑ x with f x ≠ b, bernoulliWeight p x := by
    have hpt (x y : Fin n → Bool) :
        (if f x ≠ f y then (1 : ℝ) else 0) ≤
          (if f x ≠ b then 1 else 0) + (if f y ≠ b then 1 else 0) := by
      cases hx : f x <;> cases hy : f y <;> cases b <;> norm_num
    calc biasedNoiseSensitivity p δ f
        ≤ ∑ x : Fin n → Bool, bernoulliWeight p x *
            ∑ y : Fin n → Bool, noisyWeight p δ x y *
              ((if f x ≠ b then (1 : ℝ) else 0) + (if f y ≠ b then 1 else 0)) := by
          refine Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (hpt x y) (noisyWeight_nonneg hp0.le hp1.le hδ0 hδ1 x y))
              (bernoulliWeight_nonneg hp0.le hp1.le x)
      _ = (∑ x : Fin n → Bool, bernoulliWeight p x * (if f x ≠ b then (1 : ℝ) else 0)) +
          (∑ y : Fin n → Bool, bernoulliWeight p y * (if f y ≠ b then (1 : ℝ) else 0)) := by
          simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun x _ => ?_
            have : ∑ y : Fin n → Bool, bernoulliWeight p x *
                (noisyWeight p δ x y * if f x ≠ b then (1 : ℝ) else 0) =
                (∑ y : Fin n → Bool, noisyWeight p δ x y) *
                (bernoulliWeight p x * if f x ≠ b then (1 : ℝ) else 0) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ => by ring
            rw [this, sum_noisyWeight_right, one_mul]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            have : ∑ x : Fin n → Bool, bernoulliWeight p x *
                (noisyWeight p δ x y * if f y ≠ b then (1 : ℝ) else 0) =
                (∑ x : Fin n → Bool, bernoulliWeight p x * noisyWeight p δ x y) *
                (if f y ≠ b then (1 : ℝ) else 0) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring
            rw [this, sum_bernoulliWeight_mul_noisyWeight]
      _ = 2 * ∑ x with f x ≠ b, bernoulliWeight p x := by
          rw [Finset.sum_filter]
          have h1 : ∑ x : Fin n → Bool, bernoulliWeight p x * (if f x ≠ b then (1 : ℝ) else 0) =
              ∑ x : Fin n → Bool, if f x ≠ b then bernoulliWeight p x else 0 :=
            Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
          rw [h1]; ring
  rcases hdet with hpos | hneg
  · refine (hbound false).trans ?_
    have heq : (Finset.univ.filter fun x => f x ≠ false) =
        Finset.univ.filter fun x => 0 < multilinearEval Q (fun i => biasedChiSingle p (x i)) := by
      ext x; simp [f]
    rw [heq]; linarith
  · refine (hbound true).trans ?_
    have heq : (Finset.univ.filter fun x => f x ≠ true) =
        Finset.univ.filter fun x => multilinearEval Q (fun i => biasedChiSingle p (x i)) ≤ 0 := by
      ext x; simp [f]
    rw [heq]; linarith

/-- Noise sensitivity of the sign of an `ε_reg`-regular (possibly unnormalized) degree-`k`
multilinear polynomial. -/
private theorem noiseSensitivity_le_of_regularPoly {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam < 1 / 2) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {p ε ε_reg : ℝ}, lam < p → p < 1 - lam →
      0 < ε → ε ≤ 1 → 0 < ε_reg →
      ∀ Q : Finset (Fin n) → ℝ, IsMultilinearDeg k Q → IsRegularPoly ε_reg Q →
        biasedNoiseSensitivity p ε
          (fun x => sgnBool (multilinearEval Q (fun i => biasedChiSingle p (x i)))) ≤
          C * (ε ^ (((2 * k + 1 : ℕ) : ℝ)⁻¹) + ε_reg ^ (((3 * k + 1 : ℕ) : ℝ)⁻¹)) := by
  obtain ⟨C, hC_pos, hreg_ns⟩ := ptf_noise_sensitivity_of_regular_param hlam0 hlam1 hk
  refine ⟨C, hC_pos, fun {n p ε ε_reg} hlp hpl hε0 hε1 hreg_pos Q hdeg hreg => ?_⟩
  let f : (Fin n → Bool) → Bool :=
    fun x => sgnBool (multilinearEval Q (fun i => biasedChiSingle p (x i)))
  set V : ℝ := ∑ S with S ≠ ∅, Q S ^ 2
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases eq_or_lt_of_le hV_nn with hV0 | hV_pos
  · -- Zero variance: `f` is constant, so `NS = 0`.
    have hQ0 : ∀ S : Finset (Fin n), S ≠ ∅ → Q S = 0 := fun S hS => by
      have hle : Q S ^ 2 ≤ V :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _)
          (Finset.mem_filter.2 ⟨Finset.mem_univ S, hS⟩)
      exact sq_eq_zero_iff.1 (le_antisymm (hle.trans hV0.symm.le) (sq_nonneg _))
    have hconst (x : Fin n → Bool) : f x = sgnBool (Q ∅) := by
      simp only [f, multilinearEval_of_forall_nonempty (fun S hS => hQ0 S hS.ne_empty)]
    have hns0 : biasedNoiseSensitivity p ε f = 0 := by
      simp only [biasedNoiseSensitivity_eq, hconst, ne_eq, not_true_eq_false, ↓reduceIte, mul_zero,
        Finset.sum_const_zero]
    rw [hns0]; positivity
  · -- Normalize `Q` by `r = (√V)⁻¹`, preserving `sgnBool` and `IsRegularPoly`.
    let r : ℝ := (Real.sqrt V)⁻¹
    have hr_pos : 0 < r := inv_pos.2 (Real.sqrt_pos.2 hV_pos)
    let Q' : Finset (Fin n) → ℝ := fun S => r * Q S
    have hdeg' : IsMultilinearDeg k Q' := fun S hS => by simp [Q', hdeg S hS]
    have hnorm' : IsNormalizedPoly Q' := by
      simp only [isNormalizedPoly_iff, Q', mul_pow, ← Finset.mul_sum]
      rw [inv_pow, Real.sq_sqrt hV_pos.le, inv_mul_cancel₀ hV_pos.ne']
    have hsgn' (x : Fin n → Bool) :
        f x = sgnBool (multilinearEval Q' (fun i => biasedChiSingle p (x i))) := by
      have hmul : multilinearEval Q' (fun i => biasedChiSingle p (x i)) =
          r * multilinearEval Q (fun i => biasedChiSingle p (x i)) := by
        simp only [Q', multilinearEval_def, mul_assoc, ← Finset.mul_sum]
      rw [hmul]; dsimp only [f]
      by_cases hpos : 0 < multilinearEval Q (fun i => biasedChiSingle p (x i))
      · simp [sgnBool_eq_decide, hpos, mul_pos hr_pos hpos]
      · simp [sgnBool_eq_decide, hpos,
        not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hr_pos.le (not_lt.1 hpos))]
    have hinf' (i : Fin n) : multilinearInfluence Q' i = r ^ 2 * multilinearInfluence Q i := by
      simp only [multilinearInfluence_def, Q', mul_pow, ← Finset.mul_sum]
    have hreg' : IsRegularPoly ε_reg Q' := by
      simp only [isRegularPoly_iff, hinf', mul_pow, ← Finset.mul_sum]
      calc (r ^ 2) ^ 2 * ∑ i : Fin n, multilinearInfluence Q i ^ 2
          ≤ (r ^ 2) ^ 2 * (ε_reg ^ 2 * (∑ i : Fin n, multilinearInfluence Q i) ^ 2) :=
            mul_le_mul_of_nonneg_left hreg (by positivity)
        _ = ε_reg ^ 2 * ((r ^ 2) ^ 2 * (∑ i : Fin n, multilinearInfluence Q i) ^ 2) := by ring
    exact hreg_ns hlp hpl hε0 hε1 hreg_pos f ⟨Q', ⟨hdeg', hnorm', hsgn'⟩, hreg'⟩

/-- **Claim B.10 (sharpened `√ε` threshold)**
(`appendix/s.ptfs-low-degree-concentration.tex:310-324`):
for every `ε ∈ (0, 1/2]` and degree-`k` multilinear `Q`, setting `L = ⌈ln(8 k / ε) / ε⌉` and
`M = min (K(Q, √ε)) L`, restricting the top `M` coordinates yields noise sensitivity
`≤ Δ(λ, k) * ε ^ (1 / (6k + 2))` with probability at least `τ(λ, k) > 0`. -/
theorem aux_for_induction {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ Δ τ : ℝ, 0 < Δ ∧ 0 < τ ∧
      ∀ {n : ℕ} {p ε : ℝ}, lam < p → p < 1 - lam → 0 < ε → ε ≤ 1 / 2 →
        ∀ Q : Finset (Fin n) → ℝ, IsMultilinearDeg k Q →
          let L : ℕ := Nat.ceil (Real.log (8 * (k : ℝ) / ε) / ε)
          let Z := criticalPrefix Q (min (criticalIndex Q (Real.sqrt ε)) L)
          let f := fun x : Fin n → Bool =>
            sgnBool (multilinearEval Q (fun i => biasedChiSingle p (x i)))
          τ ≤ bernoulliProb p fun a =>
            biasedNoiseSensitivity p ε (boolRestrict f Z a) ≤
              Δ * ε ^ (((6 * k + 2 : ℕ) : ℝ)⁻¹) := by
  classical
  obtain ⟨α, τ₁, hα, hτ1, hreg_lem⟩ := random_restriction_regular hlam0 hlam1 k
  obtain ⟨β, τ₂, hβ, hτ2, hdet_lem⟩ := random_restriction_determined_of_le_critical hlam0 hlam1 hk
  obtain ⟨Creg, hCreg, hns_reg⟩ := noiseSensitivity_le_of_regularPoly hlam0 hlam1 hk
  let τ : ℝ := min τ₁ τ₂
  let Δ : ℝ := max (Creg * (1 + α ^ (((3 * k + 1 : ℕ) : ℝ)⁻¹))) (2 * β)
  have hτ_pos : 0 < τ := lt_min hτ1 hτ2
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le (by positivity : 0 < 2 * β) (le_max_right _ _)
  refine ⟨Δ, τ, hΔ_pos, hτ_pos, fun {n p ε} hlp hpl hε0 hεhalf Q hdeg => ?_⟩
  intro L Z f
  rw [bernoulliProb_eq_sum]
  have hp0 : 0 < p := lt_trans hlam0 hlp
  have hp1 : p < 1 := lt_trans hpl (by linarith)
  have hε1 : ε ≤ 1 := by linarith
  have hsε_pos : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε0
  have hbool_eq (a : Fin n → Bool) :
      boolRestrict f Z a = fun y =>
        sgnBool (multilinearEval (polyRestrict Q Z (fun i => biasedChiSingle p (a i)))
          (fun i => biasedChiSingle p (y i))) := by
    ext y
    simp only [boolRestrict_apply, f, multilinearEval_polyRestrict]
    congr 2; ext i; by_cases hi : i ∈ Z <;> simp [hi]
  by_cases hKL : criticalIndex Q (Real.sqrt ε) ≤ L
  · -- Case 1: `min K L = K`. Apply Lemma B.8 (`random_restriction_regular`) at `√ε`.
    have hZ_eq : Z = criticalPrefix Q (criticalIndex Q (Real.sqrt ε)) := by
      simp only [Z, min_eq_left hKL]
    have hprob := hreg_lem hlp hpl hsε_pos Q hdeg
    dsimp only at hprob
    rw [← hZ_eq, bernoulliProb_eq_sum] at hprob
    refine (min_le_left τ₁ τ₂).trans (hprob.trans ?_)
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_)
      fun _ _ _ => bernoulliWeight_nonneg hp0.le hp1.le _
    have hreg_a := (Finset.mem_filter.1 ha).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ a, ?_⟩
    rw [hbool_eq a]
    have hns := hns_reg hlp hpl hε0 hε1 (mul_pos hα hsε_pos) _ (polyRestrict_deg hdeg Z _) hreg_a
    have he1 : ε ^ (((2 * k + 1 : ℕ) : ℝ)⁻¹) ≤ ε ^ (((6 * k + 2 : ℕ) : ℝ)⁻¹) :=
      Real.rpow_le_rpow_of_exponent_ge hε0 hε1
        (inv_anti₀ (by positivity) (by exact_mod_cast (by omega : 2 * k + 1 ≤ 6 * k + 2)))
    have he2 : (α * Real.sqrt ε) ^ (((3 * k + 1 : ℕ) : ℝ)⁻¹) =
        α ^ (((3 * k + 1 : ℕ) : ℝ)⁻¹) * ε ^ (((6 * k + 2 : ℕ) : ℝ)⁻¹) := by
      rw [Real.mul_rpow hα.le hsε_pos.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hε0.le]
      congr 2
      have h3k : ((3 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h6k : ((6 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [h3k, h6k]; ring
    rw [he2] at hns
    have hC_le : Creg * (1 + α ^ (((3 * k + 1 : ℕ) : ℝ)⁻¹)) ≤ Δ := le_max_left _ _
    have hpow_nn : 0 ≤ ε ^ (((6 * k + 2 : ℕ) : ℝ)⁻¹) := by positivity
    calc biasedNoiseSensitivity p ε _
        ≤ Creg * (ε ^ (((2 * k + 1 : ℕ) : ℝ)⁻¹) +
            α ^ (((3 * k + 1 : ℕ) : ℝ)⁻¹) * ε ^ (((6 * k + 2 : ℕ) : ℝ)⁻¹)) := hns
      _ ≤ Creg * (ε ^ (((6 * k + 2 : ℕ) : ℝ)⁻¹) +
            α ^ (((3 * k + 1 : ℕ) : ℝ)⁻¹) * ε ^ (((6 * k + 2 : ℕ) : ℝ)⁻¹)) := by
          gcongr
      _ = Creg * (1 + α ^ (((3 * k + 1 : ℕ) : ℝ)⁻¹)) * ε ^ (((6 * k + 2 : ℕ) : ℝ)⁻¹) := by ring
      _ ≤ Δ * ε ^ (((6 * k + 2 : ℕ) : ℝ)⁻¹) := mul_le_mul_of_nonneg_right hC_le hpow_nn
  · -- Case 2: `L < K`. Apply `random_restriction_determined_of_le_critical` at `M = L`.
    push Not at hKL
    have hZ_eq : Z = criticalPrefix Q L := by simp only [Z, min_eq_right hKL.le]
    have hdecay : (k : ℝ) * (1 - Real.sqrt ε ^ 2) ^ L ≤ min (1 / 2) (ε / 8) := by
      rw [Real.sq_sqrt hε0.le]
      have h1me : 1 - ε ≤ Real.exp (-ε) := by linarith [Real.add_one_le_exp (-ε)]
      have hpow : (1 - ε) ^ L ≤ Real.exp (-(L : ℝ) * ε) := by
        calc (1 - ε) ^ L ≤ (Real.exp (-ε)) ^ L := pow_le_pow_left₀ (by linarith) h1me L
          _ = Real.exp ((L : ℝ) * (-ε)) := (Real.exp_nat_mul (-ε) L).symm
          _ = Real.exp (-(L : ℝ) * ε) := by ring_nf
      have hLge : Real.log (8 * (k : ℝ) / ε) ≤ (L : ℝ) * ε :=
        (div_le_iff₀ hε0).1 (Nat.le_ceil _)
      have hexp_le : Real.exp (-(L : ℝ) * ε) ≤ ε / (8 * (k : ℝ)) := by
        calc Real.exp (-(L : ℝ) * ε)
            ≤ Real.exp (-Real.log (8 * (k : ℝ) / ε)) := Real.exp_le_exp.2 (by linarith)
          _ = (8 * (k : ℝ) / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
          _ = ε / (8 * (k : ℝ)) := by rw [inv_div]
      have hmin_eq : min (1 / 2 : ℝ) (ε / 8) = ε / 8 := min_eq_right (by linarith)
      rw [hmin_eq]
      calc (k : ℝ) * (1 - ε) ^ L
          ≤ (k : ℝ) * (ε / (8 * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left (hpow.trans hexp_le) (Nat.cast_nonneg k)
        _ = ε / 8 := by field_simp [(by exact_mod_cast (by omega : k ≠ 0) : (k : ℝ) ≠ 0)]
    have hprob := hdet_lem hlp hpl hε0 Q hdeg hKL.le hdecay
    dsimp only at hprob
    rw [← hZ_eq, bernoulliProb_eq_sum] at hprob
    refine (min_le_right τ₁ τ₂).trans (hprob.trans ?_)
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => ?_)
      fun _ _ _ => bernoulliWeight_nonneg hp0.le hp1.le _
    have hdet_a := (Finset.mem_filter.1 ha).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ a, ?_⟩
    rw [hbool_eq a]
    have hns := noiseSensitivity_le_of_determined hp0 hp1 hε0.le hε1 hdet_a
    have he1 : ε ≤ ε ^ (((6 * k + 2 : ℕ) : ℝ)⁻¹) := by
      conv_lhs => rw [← Real.rpow_one ε]
      exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1
        (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ 6 * k + 2)))
    have h2β : 2 * β ≤ Δ := le_max_right _ _
    calc biasedNoiseSensitivity p ε _ ≤ 2 * (β * ε) := hns
      _ = (2 * β) * ε := by ring
      _ ≤ Δ * ε ^ (((6 * k + 2 : ℕ) : ℝ)⁻¹) := mul_le_mul h2β he1 hε0.le hΔ_pos.le

/-- One-step conditioning inequality for `biasedNoiseSensitivity`: fixing any subset `Z` of
coordinates incurs at most `#Z * δ` from flipping a coordinate in `Z`, plus the average
noise sensitivity of the restricted functions `boolRestrict f Z a`. -/
private theorem biasedNoiseSensitivity_le_restrict_step {n : ℕ} {p δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (f : (Fin n → Bool) → Bool) (Z : Finset (Fin n)) :
    biasedNoiseSensitivity p δ f ≤
      (Z.card : ℝ) * δ +
        ∑ a : Fin n → Bool,
          bernoulliWeight p a * biasedNoiseSensitivity p δ (boolRestrict f Z a) := by
  -- Split `(x, y)` into `∃ i ∈ Z, x i ≠ y i` vs `∀ i ∈ Z, x i = y i`.
  have hpt_split (x y : Fin n → Bool) :
      (if f x ≠ f y then (1 : ℝ) else 0) ≤
        (∑ i ∈ Z, if x i ≠ y i then (1 : ℝ) else 0) +
          if (∀ i ∈ Z, x i = y i) ∧ f x ≠ f y then 1 else 0 := by
    by_cases hall : ∀ i ∈ Z, x i = y i
    · simp only [eq_true hall, true_and]
      have hnn : 0 ≤ ∑ i ∈ Z, if x i ≠ y i then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      linarith
    · push Not at hall
      obtain ⟨i₀, hi0Z, hi0ne⟩ := hall
      have hge1 : (1 : ℝ) ≤ ∑ i ∈ Z, if x i ≠ y i then (1 : ℝ) else 0 := by
        have := Finset.single_le_sum (f := fun i => if x i ≠ y i then (1 : ℝ) else 0)
          (fun _ _ => by split_ifs <;> norm_num) hi0Z
        simpa [hi0ne] using this
      have h1 : (if f x ≠ f y then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      have h2 : (0 : ℝ) ≤ if (∀ i ∈ Z, x i = y i) ∧ f x ≠ f y then 1 else 0 := by
        split_ifs <;> norm_num
      linarith
  have hsum_split : biasedNoiseSensitivity p δ f ≤
      (∑ i ∈ Z, ∑ x : Fin n → Bool, bernoulliWeight p x *
        ∑ y : Fin n → Bool, noisyWeight p δ x y * if x i ≠ y i then (1 : ℝ) else 0) +
      (∑ x : Fin n → Bool, bernoulliWeight p x *
        ∑ y : Fin n → Bool, noisyWeight p δ x y *
          if (∀ i ∈ Z, x i = y i) ∧ f x ≠ f y then (1 : ℝ) else 0) := by
    calc biasedNoiseSensitivity p δ f
        ≤ ∑ x : Fin n → Bool, bernoulliWeight p x *
            ∑ y : Fin n → Bool, noisyWeight p δ x y *
              ((∑ i ∈ Z, if x i ≠ y i then (1 : ℝ) else 0) +
                if (∀ i ∈ Z, x i = y i) ∧ f x ≠ f y then 1 else 0) := by
          refine Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ =>
              mul_le_mul_of_nonneg_left (hpt_split x y) (noisyWeight_nonneg hp0 hp1 hδ0 hδ1 x y))
              (bernoulliWeight_nonneg hp0 hp1 x)
      _ = _ := by
          simp only [mul_add, Finset.sum_add_distrib]
          congr 1
          calc ∑ x : Fin n → Bool, bernoulliWeight p x *
                  ∑ y : Fin n → Bool, noisyWeight p δ x y *
                    ∑ i ∈ Z, (if x i ≠ y i then (1 : ℝ) else 0)
              = ∑ x : Fin n → Bool, ∑ i ∈ Z, bernoulliWeight p x *
                  ∑ y : Fin n → Bool, noisyWeight p δ x y *
                    (if x i ≠ y i then (1 : ℝ) else 0) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [← Finset.mul_sum]
                congr 1
                simp_rw [Finset.mul_sum]
                exact Finset.sum_comm
            _ = _ := Finset.sum_comm
  -- Term 1: for each coordinate `i`, `Pr[x i ≠ y i] ≤ δ`.
  have hcoord_flip (i : Fin n) :
      ∑ x : Fin n → Bool, bernoulliWeight p x *
        ∑ y : Fin n → Bool, noisyWeight p δ x y * (if x i ≠ y i then (1 : ℝ) else 0) ≤ δ := by
    have hinner (x : Fin n → Bool) :
        ∑ y : Fin n → Bool, noisyWeight p δ x y * (if x i ≠ y i then (1 : ℝ) else 0) ≤ δ := by
      let g : Fin n → Bool → ℝ := fun j b =>
        noisyBitWeight p δ (x j) b * (if j = i then (if x i ≠ b then 1 else 0) else 1)
      have heq : (fun y : Fin n → Bool =>
            noisyWeight p δ x y * (if x i ≠ y i then (1 : ℝ) else 0)) =
          fun y => ∏ j : Fin n, g j (y j) := by
        ext y
        simp only [g, Finset.prod_mul_distrib, noisyWeight_eq_prod]
        congr 1; simp [Finset.prod_ite_eq']
      rw [heq, ← Fintype.prod_sum]
      have hfac (j : Fin n) :
          ∑ b : Bool, g j b =
            if j = i then noisyBitWeight p δ (x i) (!x i) else 1 := by
        by_cases hj : j = i
        · subst hj
          cases hxi : x j <;> simp [g, hxi]
        · simp only [g, hj, ↓reduceIte, mul_one]
          exact sum_noisyBitWeight_right p δ (x j)
      simp only [hfac, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
      cases x i <;> simp only [noisyBitWeight_eq, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] <;> nlinarith
    have hsum_w : ∑ x : Fin n → Bool, bernoulliWeight p x = 1 := by
      simpa [prodWeight_const] using sum_prodWeight (ι := Fin n) (fun _ => p)
    calc ∑ x : Fin n → Bool, bernoulliWeight p x *
            ∑ y : Fin n → Bool, noisyWeight p δ x y * (if x i ≠ y i then (1 : ℝ) else 0)
        ≤ ∑ x : Fin n → Bool, bernoulliWeight p x * δ :=
          Finset.sum_le_sum fun x _ =>
            mul_le_mul_of_nonneg_left (hinner x) (bernoulliWeight_nonneg hp0 hp1 x)
      _ = δ := by rw [← Finset.sum_mul, hsum_w, one_mul]
  have hterm1 : (∑ i ∈ Z, ∑ x : Fin n → Bool, bernoulliWeight p x *
      ∑ y : Fin n → Bool, noisyWeight p δ x y * if x i ≠ y i then (1 : ℝ) else 0) ≤
      (Z.card : ℝ) * δ := by
    calc _ ≤ ∑ _i ∈ Z, δ := Finset.sum_le_sum fun i _ => hcoord_flip i
      _ = (Z.card : ℝ) * δ := by simp
  -- Term 2: `y|_Z = x|_Z` contributes at most `E_a[NS_{1-δ}[boolRestrict f Z a]]`.
  have hterm2 :
      (∑ x : Fin n → Bool, bernoulliWeight p x *
        ∑ y : Fin n → Bool, noisyWeight p δ x y *
          if (∀ i ∈ Z, x i = y i) ∧ f x ≠ f y then (1 : ℝ) else 0) ≤
      ∑ a : Fin n → Bool,
        bernoulliWeight p a * biasedNoiseSensitivity p δ (boolRestrict f Z a) := by
    -- Express the RHS as the sum over `(x, y)` agreeing on `Z`, weighted by `N(x i, y i)` on `Zᶜ`.
    have hrhs_eq :
        (∑ a : Fin n → Bool, bernoulliWeight p a *
          biasedNoiseSensitivity p δ (boolRestrict f Z a)) =
        ∑ x : Fin n → Bool, bernoulliWeight p x *
          ∑ y : Fin n → Bool, (∏ i ∈ Zᶜ, noisyBitWeight p δ (x i) (y i)) *
            if (∀ i ∈ Z, x i = y i) ∧ f x ≠ f y then (1 : ℝ) else 0 := by
      -- For fixed `a, u`, `∑ v, N(u, v) * 1[f(Z.pw a u) ≠ f(Z.pw a v)]`
      -- `= ∑_{v : v|_Z = a|_Z} (∏_{i ∈ Zᶜ} N(u i, v i)) * 1[f(Z.pw a u) ≠ f v]`.
      have hinner (a u : Fin n → Bool) :
          ∑ v : Fin n → Bool, noisyWeight p δ u v *
              (if boolRestrict f Z a u ≠ boolRestrict f Z a v then (1 : ℝ) else 0) =
            ∑ y : Fin n → Bool, (∏ i ∈ Zᶜ, noisyBitWeight p δ (u i) (y i)) *
              if (∀ i ∈ Z, a i = y i) ∧ f (Z.piecewise a u) ≠ f y then (1 : ℝ) else 0 := by
        -- Group `v` by `y := Z.piecewise a v` (which ranges over `{y | ∀ i ∈ Z, a i = y i}`)
        -- and `w := Z.piecewise v a` (the free `Z`-part of `v`, summing to `1`)!
        let splitZ : (Fin n → Bool) ≃ {y : Fin n → Bool // ∀ i ∈ Z, a i = y i} ×
            {w : Fin n → Bool // ∀ i ∉ Z, a i = w i} :=
          { toFun := fun v =>
              (⟨Z.piecewise a v, fun i hi => by simp [hi]⟩,
               ⟨Z.piecewise v a, fun i hi => by simp [hi]⟩)
            invFun := fun q => Z.piecewise q.2.1 q.1.1
            left_inv := fun v => by ext i; by_cases hi : i ∈ Z <;> simp [hi]
            right_inv := fun ⟨⟨y, hy⟩, ⟨w, hw⟩⟩ => by
              refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;>
                (ext i; by_cases hi : i ∈ Z)
              · simp [hi, hy i hi]
              · simp [hi]
              · simp [hi]
              · simp [hi, hw i hi] }
        rw [← splitZ.symm.sum_comp, Fintype.sum_prod_type]
        have hfac (y : {y : Fin n → Bool // ∀ i ∈ Z, a i = y i})
            (w : {w : Fin n → Bool // ∀ i ∉ Z, a i = w i}) :
            noisyWeight p δ u (splitZ.symm (y, w)) *
              (if boolRestrict f Z a u ≠ boolRestrict f Z a (splitZ.symm (y, w)) then (1 : ℝ)
                else 0) =
              (∏ i ∈ Z, noisyBitWeight p δ (u i) (w.1 i)) *
                ((∏ i ∈ Zᶜ, noisyBitWeight p δ (u i) (y.1 i)) *
                  if f (Z.piecewise a u) ≠ f y.1 then 1 else 0) := by
          have hpw : Z.piecewise a (splitZ.symm (y, w)) = y.1 := by
            ext i; by_cases hi : i ∈ Z
            · simp [hi, y.2 i hi]
            · simp [splitZ, hi]
          have hnw : noisyWeight p δ u (splitZ.symm (y, w)) =
              (∏ i ∈ Z, noisyBitWeight p δ (u i) (w.1 i)) *
                ∏ i ∈ Zᶜ, noisyBitWeight p δ (u i) (y.1 i) := by
            rw [noisyWeight_eq_prod, ← Finset.prod_mul_prod_compl Z]
            congr 1
            · refine Finset.prod_congr rfl fun i hi => by simp [splitZ, hi]
            · refine Finset.prod_congr rfl fun i hi => by
                simp [splitZ, Finset.mem_compl.1 hi]
          rw [boolRestrict_apply, boolRestrict_apply, hpw, hnw]; ring
        simp_rw [hfac, ← Finset.sum_mul]
        have hsum_wZ : ∑ w : {w : Fin n → Bool // ∀ i ∉ Z, a i = w i},
            ∏ i ∈ Z, noisyBitWeight p δ (u i) (w.1 i) = 1 := by
          let eZ : (Z → Bool) ≃ {w : Fin n → Bool // ∀ i ∉ Z, a i = w i} :=
            { toFun := fun g => ⟨fun i => if hi : i ∈ Z then g ⟨i, hi⟩ else a i,
                fun i hi => by simp [hi]⟩
              invFun := fun w i => w.1 i.1
              left_inv := fun g => by ext ⟨i, hi⟩; simp [hi]
              right_inv := fun ⟨w, hw⟩ => Subtype.ext <| by
                ext i; by_cases hi : i ∈ Z
                · simp [hi]
                · simp [hi, hw i hi] }
          rw [← eZ.sum_comp]
          have hprod (g : Z → Bool) :
              ∏ i ∈ Z, noisyBitWeight p δ (u i) ((eZ g).1 i) =
                ∏ i : Z, noisyBitWeight p δ (u i.1) (g i) := by
            rw [← Finset.prod_coe_sort Z]
            refine Finset.prod_congr rfl fun i _ => by simp [eZ, i.2]
          simp_rw [hprod, ← Fintype.prod_sum]
          exact Finset.prod_eq_one fun i _ => sum_noisyBitWeight_right p δ (u i.1)
        simp_rw [hsum_wZ, one_mul]
        have hsub_eq : (∑ y : {y : Fin n → Bool // ∀ i ∈ Z, a i = y i},
              (∏ i ∈ Zᶜ, noisyBitWeight p δ (u i) (y.1 i)) *
                (if f (Z.piecewise a u) ≠ f y.1 then (1 : ℝ) else 0)) =
            ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => ∀ i ∈ Z, a i = y i),
              (∏ i ∈ Zᶜ, noisyBitWeight p δ (u i) (y i)) *
                (if f (Z.piecewise a u) ≠ f y then (1 : ℝ) else 0) :=
          (Finset.sum_subtype (Finset.univ.filter fun y : Fin n → Bool => ∀ i ∈ Z, a i = y i)
            (fun y => by simp)
            (fun y => (∏ i ∈ Zᶜ, noisyBitWeight p δ (u i) (y i)) *
              (if f (Z.piecewise a u) ≠ f y then (1 : ℝ) else 0))).symm
        rw [hsub_eq, Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ => by
          by_cases h1 : ∀ i ∈ Z, a i = y i <;> by_cases h2 : f (Z.piecewise a u) ≠ f y <;>
            simp [h1, h2]
      -- Now swap `(a, u)` to `(x := Z.piecewise a u, r := Z.piecewise u a)`!
      simp only [biasedNoiseSensitivity_eq]
      simp_rw [hinner]
      let eSwap : (Fin n → Bool) × (Fin n → Bool) ≃ (Fin n → Bool) × (Fin n → Bool) :=
        { toFun := fun q => (Z.piecewise q.1 q.2, Z.piecewise q.2 q.1)
          invFun := fun q => (Z.piecewise q.1 q.2, Z.piecewise q.2 q.1)
          left_inv := fun ⟨a, u⟩ => by ext i <;> by_cases hi : i ∈ Z <;> simp [hi]
          right_inv := fun ⟨a, u⟩ => by ext i <;> by_cases hi : i ∈ Z <;> simp [hi] }
      have hbw (a u : Fin n → Bool) :
          bernoulliWeight p a * bernoulliWeight p u =
            bernoulliWeight p (Z.piecewise a u) * bernoulliWeight p (Z.piecewise u a) := by
        simp only [bernoulliWeight, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => by
          by_cases hi : i ∈ Z <;> simp [hi, mul_comm]
      have hsum_w : ∑ r : Fin n → Bool, bernoulliWeight p r = 1 := by
        simpa [prodWeight_const] using sum_prodWeight (ι := Fin n) (fun _ => p)
      calc ∑ a : Fin n → Bool, bernoulliWeight p a *
              ∑ u : Fin n → Bool, bernoulliWeight p u *
                ∑ y : Fin n → Bool, (∏ i ∈ Zᶜ, noisyBitWeight p δ (u i) (y i)) *
                  (if (∀ i ∈ Z, a i = y i) ∧ f (Z.piecewise a u) ≠ f y then (1 : ℝ) else 0)
          = ∑ q : (Fin n → Bool) × (Fin n → Bool),
              bernoulliWeight p (eSwap q).1 * bernoulliWeight p (eSwap q).2 *
                ∑ y : Fin n → Bool, (∏ i ∈ Zᶜ, noisyBitWeight p δ ((eSwap q).1 i) (y i)) *
                  (if (∀ i ∈ Z, (eSwap q).1 i = y i) ∧ f (eSwap q).1 ≠ f y then (1 : ℝ)
                    else 0) := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← mul_assoc, hbw a u]
            congr 1
            refine Finset.sum_congr rfl fun y _ => ?_
            have h1 : ∏ i ∈ Zᶜ, noisyBitWeight p δ (u i) (y i) =
                ∏ i ∈ Zᶜ, noisyBitWeight p δ (Z.piecewise a u i) (y i) :=
              Finset.prod_congr rfl fun i hi => by simp [Finset.mem_compl.1 hi]
            have h2 : (∀ i ∈ Z, a i = y i) ↔ (∀ i ∈ Z, Z.piecewise a u i = y i) := by
              constructor <;> intro h i hi <;> simpa [hi] using h i hi
            simp only [eSwap, Equiv.coe_fn_mk, h1, h2]
        _ = ∑ q : (Fin n → Bool) × (Fin n → Bool),
              bernoulliWeight p q.1 * bernoulliWeight p q.2 *
                ∑ y : Fin n → Bool, (∏ i ∈ Zᶜ, noisyBitWeight p δ (q.1 i) (y i)) *
                  (if (∀ i ∈ Z, q.1 i = y i) ∧ f q.1 ≠ f y then (1 : ℝ) else 0) :=
            eSwap.sum_comp (fun q => bernoulliWeight p q.1 * bernoulliWeight p q.2 *
              ∑ y : Fin n → Bool, (∏ i ∈ Zᶜ, noisyBitWeight p δ (q.1 i) (y i)) *
                (if (∀ i ∈ Z, q.1 i = y i) ∧ f q.1 ≠ f y then (1 : ℝ) else 0))
        _ = _ := by
            rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x _ => ?_
            have : ∑ r : Fin n → Bool, bernoulliWeight p x * bernoulliWeight p r *
                (∑ y : Fin n → Bool, (∏ i ∈ Zᶜ, noisyBitWeight p δ (x i) (y i)) *
                  (if (∀ i ∈ Z, x i = y i) ∧ f x ≠ f y then (1 : ℝ) else 0)) =
                (∑ r : Fin n → Bool, bernoulliWeight p r) * (bernoulliWeight p x *
                  ∑ y : Fin n → Bool, (∏ i ∈ Zᶜ, noisyBitWeight p δ (x i) (y i)) *
                    (if (∀ i ∈ Z, x i = y i) ∧ f x ≠ f y then (1 : ℝ) else 0)) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
            rw [this, hsum_w, one_mul]
    rw [hrhs_eq]
    refine Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_)
        (bernoulliWeight_nonneg hp0 hp1 x)
    refine mul_le_mul_of_nonneg_right ?_ (by split_ifs <;> norm_num)
    rw [noisyWeight_eq_prod, ← Finset.prod_mul_prod_compl Z]
    have hZle1 : ∏ i ∈ Z, noisyBitWeight p δ (x i) (y i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i _ => noisyBitWeight_nonneg hp0 hp1 hδ0 hδ1 (x i) (y i))
        (fun i _ => by cases x i <;> cases y i <;> simp [noisyBitWeight_eq] <;> nlinarith)
    exact mul_le_of_le_one_left
      (Finset.prod_nonneg fun i _ => noisyBitWeight_nonneg hp0 hp1 hδ0 hδ1 (x i) (y i)) hZle1
  linarith

/-- Iterated `t`-step tree induction: for any degree-`k` multilinear `Q`,
`NS_{1 - δ}^{(p)}[sgn(Q)] ≤ (1 - τ)^t + t * L * δ + Δ * ε ^ (1 / (6k + 2))`. -/
private theorem noiseSensitivity_tree_induction {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ Δ τ : ℝ, 0 < Δ ∧ 0 < τ ∧ τ ≤ 1 ∧
      ∀ (t : ℕ) {n : ℕ} {p ε δ : ℝ}, lam < p → p < 1 - lam →
        0 < ε → ε ≤ 1 / 2 → 0 < δ → δ ≤ ε →
        ∀ Q : Finset (Fin n) → ℝ, IsMultilinearDeg k Q →
          let L : ℕ := Nat.ceil (Real.log (8 * (k : ℝ) / ε) / ε)
          biasedNoiseSensitivity p δ
            (fun x => sgnBool (multilinearEval Q (fun i => biasedChiSingle p (x i)))) ≤
            (1 - τ) ^ t + (t : ℝ) * (L : ℝ) * δ + Δ * ε ^ (((6 * k + 2 : ℕ) : ℝ)⁻¹) := by
  obtain ⟨Δ, τ₀, hΔ, hτ0, hstep⟩ := aux_for_induction hlam0 hlam1 hk
  let τ : ℝ := min τ₀ 1
  have hτ_pos : 0 < τ := lt_min hτ0 zero_lt_one
  have hτ_le1 : τ ≤ 1 := min_le_right _ _
  refine ⟨Δ, τ, hΔ, hτ_pos, hτ_le1, fun t => ?_⟩
  induction t with
  | zero =>
    intro n p ε δ hlp hpl hε0 hεhalf hδ0 hδε Q _
    have hp0 : 0 < p := lt_trans hlam0 hlp
    have hp1 : p < 1 := lt_trans hpl (by linarith)
    have h1 := biasedNoiseSensitivity_le_one hp0.le hp1.le hδ0.le (by linarith)
      (fun x => sgnBool (multilinearEval Q (fun i => biasedChiSingle p (x i))))
    have hnn : 0 ≤ Δ * ε ^ (((6 * k + 2 : ℕ) : ℝ)⁻¹) := by positivity
    simp only [pow_zero, Nat.cast_zero, zero_mul, add_zero]
    linarith
  | succ t ih =>
    intro n p ε δ hlp hpl hε0 hεhalf hδ0 hδε Q hdeg L
    have hp0 : 0 < p := lt_trans hlam0 hlp
    have hp1 : p < 1 := lt_trans hpl (by linarith)
    let f : (Fin n → Bool) → Bool :=
      fun x => sgnBool (multilinearEval Q (fun i => biasedChiSingle p (x i)))
    let Z : Finset (Fin n) := criticalPrefix Q (min (criticalIndex Q (Real.sqrt ε)) L)
    have hZ_card : (Z.card : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast (card_criticalPrefix_le Q _).trans (min_le_right _ _)
    let B : ℝ := Δ * ε ^ (((6 * k + 2 : ℕ) : ℝ)⁻¹)
    set Good := Finset.univ.filter fun a : Fin n → Bool =>
      biasedNoiseSensitivity p ε (boolRestrict f Z a) ≤ B
    have hGood_prob : τ ≤ ∑ a ∈ Good, bernoulliWeight p a := by
      have hst := hstep hlp hpl hε0 hεhalf Q hdeg
      dsimp only at hst
      rw [bernoulliProb_eq_sum] at hst
      exact (min_le_left τ₀ 1).trans hst
    have hsum_w : ∑ a : Fin n → Bool, bernoulliWeight p a = 1 := by
      simpa [prodWeight_const] using sum_prodWeight (ι := Fin n) (fun _ => p)
    have hBad_prob : ∑ a ∈ Finset.univ.filter (fun a => ¬ biasedNoiseSensitivity p ε
        (boolRestrict f Z a) ≤ B), bernoulliWeight p a ≤ 1 - τ := by
      have htot := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun a : Fin n → Bool => biasedNoiseSensitivity p ε (boolRestrict f Z a) ≤ B)
        (bernoulliWeight p)
      rw [hsum_w] at htot; linarith
    have hrestrict_eq (a : Fin n → Bool) :
        boolRestrict f Z a = fun y =>
          sgnBool (multilinearEval (polyRestrict Q Z (fun i => biasedChiSingle p (a i)))
            (fun i => biasedChiSingle p (y i))) := by
      ext y
      simp only [boolRestrict_apply, f, multilinearEval_polyRestrict]
      congr 2; ext i; by_cases hi : i ∈ Z <;> simp [hi]
    have havg : ∑ a : Fin n → Bool,
          bernoulliWeight p a * biasedNoiseSensitivity p δ (boolRestrict f Z a) ≤
        (1 - τ) ^ (t + 1) + (t : ℝ) * (L : ℝ) * δ + B := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun a : Fin n → Bool => biasedNoiseSensitivity p ε (boolRestrict f Z a) ≤ B)]
      have hG : ∑ a ∈ Good,
          bernoulliWeight p a * biasedNoiseSensitivity p δ (boolRestrict f Z a) ≤
          (∑ a ∈ Good, bernoulliWeight p a) * B := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_
          (bernoulliWeight_nonneg hp0.le hp1.le a)
        exact (biasedNoiseSensitivity_mono hp0 hp1 hδε (by linarith) _).trans
          (Finset.mem_filter.1 ha).2
      have hBad_sum : ∑ a ∈ Finset.univ.filter (fun a => ¬ biasedNoiseSensitivity p ε
            (boolRestrict f Z a) ≤ B),
          bernoulliWeight p a * biasedNoiseSensitivity p δ (boolRestrict f Z a) ≤
          (∑ a ∈ Finset.univ.filter (fun a => ¬ biasedNoiseSensitivity p ε
            (boolRestrict f Z a) ≤ B), bernoulliWeight p a) *
            ((1 - τ) ^ t + (t : ℝ) * (L : ℝ) * δ + B) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_
          (bernoulliWeight_nonneg hp0.le hp1.le a)
        rw [hrestrict_eq a]
        exact ih hlp hpl hε0 hεhalf hδ0 hδε _ (polyRestrict_deg hdeg Z _)
      have htot := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun a : Fin n → Bool => biasedNoiseSensitivity p ε (boolRestrict f Z a) ≤ B)
        (bernoulliWeight p)
      rw [hsum_w] at htot
      set pG := ∑ a ∈ Good, bernoulliWeight p a
      set pB := ∑ a ∈ Finset.univ.filter (fun a => ¬ biasedNoiseSensitivity p ε
        (boolRestrict f Z a) ≤ B), bernoulliWeight p a
      have hpB_nn : 0 ≤ pB := Finset.sum_nonneg fun _ _ => bernoulliWeight_nonneg hp0.le hp1.le _
      have hpB_le1 : pB ≤ 1 := by linarith
      have h1 : pG * B + pB * ((1 - τ) ^ t + (t : ℝ) * (L : ℝ) * δ + B) =
          pB * (1 - τ) ^ t + pB * ((t : ℝ) * (L : ℝ) * δ) + (pG + pB) * B := by ring
      have h2 : pB * (1 - τ) ^ t ≤ (1 - τ) ^ (t + 1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right hBad_prob (pow_nonneg (by linarith) t)
      have h3 : pB * ((t : ℝ) * (L : ℝ) * δ) ≤ (t : ℝ) * (L : ℝ) * δ :=
        mul_le_of_le_one_left (by positivity) hpB_le1
      rw [htot, one_mul] at h1
      linarith
    have hstep1 := biasedNoiseSensitivity_le_restrict_step hp0.le hp1.le hδ0.le (by linarith) f Z
    have hZd : (Z.card : ℝ) * δ ≤ (L : ℝ) * δ := mul_le_mul_of_nonneg_right hZ_card hδ0.le
    rw [Nat.cast_succ]
    linarith

/-- **Theorem B.1** (`appendix/s.ptfs-low-degree-concentration.tex:7-12`, extending
Harsha–Klivans–Meka): for every `λ ∈ (0, 1/2)` and `k ≥ 1`, there exists `C = C(λ, k) > 0` such
that for every `p ∈ (λ, 1 - λ)`, `δ ∈ (0, 1]`, and `f ∈ PTF_k`,
`NS_{1 - δ}^{(p)}[f] ≤ C * δ ^ (1 / (8 k + 2))`. -/
theorem ptf_noise_sensitivity_bound {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {p δ : ℝ}, lam < p → p < 1 - lam → 0 < δ → δ ≤ 1 →
      ∀ f : (Fin n → Bool) → Bool, IsPTF k f →
        biasedNoiseSensitivity p δ f ≤ C * δ ^ (((8 * k + 2 : ℕ) : ℝ)⁻¹) := by
  obtain ⟨Δ, τ, hΔ, hτ_pos, hτ_le1, htree⟩ := noiseSensitivity_tree_induction hlam0 hlam1 hk
  let η : ℝ := (2 * ((6 * k + 4 : ℕ) : ℝ))⁻¹
  have hη_pos : 0 < η := by positivity
  let Ct : ℝ := (τ * η)⁻¹ + 1
  let CL : ℝ := Real.log (8 * (k : ℝ)) + η⁻¹ + 1
  have hlog8k_nn : 0 ≤ Real.log (8 * (k : ℝ)) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact Real.log_nonneg (by linarith)
  have hCt_pos : 0 < Ct := by positivity
  have hCL_pos : 0 < CL := by positivity
  let C : ℝ := max ((4 : ℝ) ^ (((8 * k + 2 : ℕ) : ℝ)⁻¹)) (1 + Ct * CL + Δ)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C, hC_pos, fun {n p δ} hlp hpl hδ0 hδ1 f hf => ?_⟩
  have hp0 : 0 < p := lt_trans hlam0 hlp
  have hp1 : p < 1 := lt_trans hpl (by linarith)
  by_cases hδ_small : δ ≤ 1 / 4
  · -- Small-noise regime `0 < δ ≤ 1/4`: apply `noiseSensitivity_tree_induction` directly.
    obtain ⟨Q, hdeg, hsgn⟩ := exists_multilinear_sign_of_isPTF hp0 hp1 hf
    have hf_eq : f = fun x => sgnBool (multilinearEval Q (fun i => biasedChiSingle p (x i))) :=
      funext hsgn
    rw [hf_eq]
    let e_exp : ℝ := ((6 * k + 2 : ℕ) : ℝ) / ((6 * k + 4 : ℕ) : ℝ)
    let ε : ℝ := δ ^ e_exp
    have he_lo : (1 / 2 : ℝ) ≤ e_exp := by
      dsimp only [e_exp]; rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      push_cast; linarith
    have he_le1 : e_exp ≤ 1 := by
      dsimp only [e_exp]
      exact (div_le_one (by positivity)).2 (by exact_mod_cast (by omega : 6 * k + 2 ≤ 6 * k + 4))
    have hε0 : 0 < ε := Real.rpow_pos_of_pos hδ0 _
    have hε_half : ε ≤ 1 / 2 := by
      calc ε = δ ^ e_exp := rfl
        _ ≤ δ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hδ0 (by linarith) he_lo
        _ ≤ (1 / 4 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hδ0.le hδ_small (by norm_num)
        _ = 1 / 2 := by
            rw [← Real.sqrt_eq_rpow]
            have : (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
            rw [this, Real.sqrt_sq (by norm_num)]
    have hδε : δ ≤ ε := by
      conv_lhs => rw [← Real.rpow_one δ]
      exact Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 he_le1
    let t : ℕ := Nat.ceil (Real.log (1 / ε) / τ)
    let L : ℕ := Nat.ceil (Real.log (8 * (k : ℝ) / ε) / ε)
    have hmain := htree t hlp hpl hε0 hε_half hδ0 hδε Q hdeg
    -- Key exponent simplification: `ε ^ (1 / (6k + 2)) = δ ^ (1 / (6k + 4))`.
    have hε_pow : ε ^ (((6 * k + 2 : ℕ) : ℝ)⁻¹) = δ ^ (((6 * k + 4 : ℕ) : ℝ)⁻¹) := by
      dsimp only [ε, e_exp]
      rw [← Real.rpow_mul hδ0.le]
      congr 1
      have hne : ((6 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    have hδ_mono : δ ^ (((6 * k + 4 : ℕ) : ℝ)⁻¹) ≤ δ ^ (((8 * k + 2 : ℕ) : ℝ)⁻¹) :=
      Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1
        (inv_anti₀ (by positivity) (by exact_mod_cast (by omega : 6 * k + 4 ≤ 8 * k + 2)))
    -- Term 1: `(1 - τ)^t ≤ ε ≤ δ ^ (1 / (6k + 4))`.
    have hterm1 : (1 - τ) ^ t ≤ δ ^ (((6 * k + 4 : ℕ) : ℝ)⁻¹) := by
      have h1mt : 1 - τ ≤ Real.exp (-τ) := by linarith [Real.add_one_le_exp (-τ)]
      have htge : Real.log (1 / ε) ≤ (t : ℝ) * τ := (div_le_iff₀ hτ_pos).1 (Nat.le_ceil _)
      have hpow : (1 - τ) ^ t ≤ ε := by
        calc (1 - τ) ^ t ≤ (Real.exp (-τ)) ^ t := pow_le_pow_left₀ (by linarith) h1mt t
          _ = Real.exp (-(t : ℝ) * τ) := by rw [← Real.exp_nat_mul]; ring_nf
          _ ≤ Real.exp (-Real.log (1 / ε)) := Real.exp_le_exp.2 (by linarith)
          _ = ε := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
      have hεle : ε ≤ ε ^ (((6 * k + 2 : ℕ) : ℝ)⁻¹) := by
        conv_lhs => rw [← Real.rpow_one ε]
        exact Real.rpow_le_rpow_of_exponent_ge hε0 (by linarith)
          (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ 6 * k + 2)))
      exact hpow.trans (hεle.trans_eq hε_pow)
    -- Term 2: `t * L * δ ≤ Ct * CL * δ ^ (1 / (6k + 4))`.
    have hlog_bound : Real.log (1 / ε) ≤ η⁻¹ * (1 / ε) ^ η := by
      have h1 : Real.log ((1 / ε) ^ η) ≤ (1 / ε) ^ η := by
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by positivity : 0 < 1 / ε) η)]
      rw [Real.log_rpow (by positivity)] at h1
      rw [inv_mul_eq_div, le_div_iff₀' hη_pos]
      linarith
    have hinvε_ge1 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε0).2 (by linarith)
    have hrpow_ge1 : (1 : ℝ) ≤ (1 / ε) ^ η := Real.one_le_rpow hinvε_ge1 hη_pos.le
    have ht_le : (t : ℝ) ≤ Ct * (1 / ε) ^ η := by
      have hceil : (t : ℝ) ≤ Real.log (1 / ε) / τ + 1 :=
        (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hinvε_ge1) hτ_pos.le)).le
      have h1 : Real.log (1 / ε) / τ ≤ (τ * η)⁻¹ * (1 / ε) ^ η := by
        rw [div_le_iff₀ hτ_pos]
        calc Real.log (1 / ε) ≤ η⁻¹ * (1 / ε) ^ η := hlog_bound
          _ = (τ * η)⁻¹ * (1 / ε) ^ η * τ := by field_simp [hτ_pos.ne', hη_pos.ne']
      dsimp only [Ct]; nlinarith
    have hL_le : (L : ℝ) ≤ CL * (1 / ε) ^ (1 + η) := by
      have hlog8 : Real.log (8 * (k : ℝ) / ε) = Real.log (8 * (k : ℝ)) + Real.log (1 / ε) := by
        rw [show 8 * (k : ℝ) / ε = (8 * (k : ℝ)) * (1 / ε) by ring,
          Real.log_mul (by positivity) (by positivity)]
      have hlog_nn : 0 ≤ Real.log (8 * (k : ℝ) / ε) := by
        rw [hlog8]; exact add_nonneg hlog8k_nn (Real.log_nonneg hinvε_ge1)
      have hceil : (L : ℝ) ≤ Real.log (8 * (k : ℝ) / ε) / ε + 1 :=
        (Nat.ceil_lt_add_one (div_nonneg hlog_nn hε0.le)).le
      have hnum : Real.log (8 * (k : ℝ) / ε) ≤ (Real.log (8 * (k : ℝ)) + η⁻¹) * (1 / ε) ^ η := by
        rw [hlog8]; nlinarith
      have h1p : (1 / ε) ^ (1 + η) = (1 / ε) * (1 / ε) ^ η := by
        rw [Real.rpow_add (by positivity), Real.rpow_one]
      have hge1 : (1 : ℝ) ≤ (1 / ε) ^ (1 + η) := Real.one_le_rpow hinvε_ge1 (by positivity)
      calc (L : ℝ) ≤ Real.log (8 * (k : ℝ) / ε) * (1 / ε) + 1 := by
            simpa [div_eq_mul_inv, one_div] using hceil
        _ ≤ (Real.log (8 * (k : ℝ)) + η⁻¹) * (1 / ε) ^ η * (1 / ε) + (1 / ε) ^ (1 + η) := by
            nlinarith [show 0 < 1 / ε by positivity]
        _ = CL * (1 / ε) ^ (1 + η) := by dsimp only [CL]; rw [h1p]; ring
    have hterm2 : (t : ℝ) * (L : ℝ) * δ ≤ Ct * CL * δ ^ (((6 * k + 4 : ℕ) : ℝ)⁻¹) := by
      have hprod_pow : (1 / ε) ^ η * (1 / ε) ^ (1 + η) * δ ≤ δ ^ (((6 * k + 4 : ℕ) : ℝ)⁻¹) := by
        rw [← Real.rpow_add (by positivity : 0 < 1 / ε)]
        have h1 : (1 / ε) ^ (η + (1 + η)) = δ ^ (-(e_exp * (1 + 2 * η))) := by
          dsimp only [ε]
          rw [one_div, Real.inv_rpow (Real.rpow_nonneg hδ0.le _), ← Real.rpow_mul hδ0.le,
            ← Real.rpow_neg hδ0.le]
          congr 1; ring
        rw [h1]
        conv_lhs => rhs; rw [← Real.rpow_one δ]
        rw [← Real.rpow_add hδ0]
        refine Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 ?_
        -- Check `1 / (6k + 4) ≤ 1 - ((6k + 2)/(6k + 4)) * (1 + 1/(6k + 4))`!
        dsimp only [e_exp, η]
        have h64 : (0 : ℝ) < ((6 * k + 4 : ℕ) : ℝ) := by positivity
        have h2 : 2 * (2 * ((6 * k + 4 : ℕ) : ℝ))⁻¹ = ((6 * k + 4 : ℕ) : ℝ)⁻¹ := by
          field_simp [h64.ne']
        rw [h2]
        have hdiff : ((6 * k + 4 : ℕ) : ℝ)⁻¹ ≤
            1 - ((6 * k + 2 : ℕ) : ℝ) / ((6 * k + 4 : ℕ) : ℝ) *
              (1 + ((6 * k + 4 : ℕ) : ℝ)⁻¹) := by
          rw [← sub_nonneg]
          have heq : 1 - ((6 * k + 2 : ℕ) : ℝ) / ((6 * k + 4 : ℕ) : ℝ) *
                (1 + ((6 * k + 4 : ℕ) : ℝ)⁻¹) - ((6 * k + 4 : ℕ) : ℝ)⁻¹ =
              (2 : ℝ) / ((6 * k + 4 : ℕ) : ℝ) ^ 2 := by
            push_cast; field_simp [h64.ne']; ring
          rw [heq]; positivity
        linarith
      calc (t : ℝ) * (L : ℝ) * δ
          ≤ (Ct * (1 / ε) ^ η) * (CL * (1 / ε) ^ (1 + η)) * δ := by gcongr
        _ = Ct * CL * ((1 / ε) ^ η * (1 / ε) ^ (1 + η) * δ) := by ring
        _ ≤ Ct * CL * δ ^ (((6 * k + 4 : ℕ) : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_left hprod_pow (by positivity)
    have hC_ge : 1 + Ct * CL + Δ ≤ C := le_max_right _ _
    have hpow_nn : 0 ≤ δ ^ (((8 * k + 2 : ℕ) : ℝ)⁻¹) := by positivity
    rw [hε_pow] at hmain
    calc biasedNoiseSensitivity p δ _
        ≤ (1 - τ) ^ t + (t : ℝ) * (L : ℝ) * δ + Δ * δ ^ (((6 * k + 4 : ℕ) : ℝ)⁻¹) := hmain
      _ ≤ (1 + Ct * CL + Δ) * δ ^ (((6 * k + 4 : ℕ) : ℝ)⁻¹) := by linarith
      _ ≤ C * δ ^ (((8 * k + 2 : ℕ) : ℝ)⁻¹) :=
          mul_le_mul hC_ge hδ_mono (by positivity) hC_pos.le
  · -- Large-noise regime `1/4 < δ ≤ 1`: trivial `NS ≤ 1`.
    push Not at hδ_small
    have h1 := biasedNoiseSensitivity_le_one hp0.le hp1.le hδ0.le hδ1 f
    have h2 : (4 : ℝ)⁻¹ ^ (((8 * k + 2 : ℕ) : ℝ)⁻¹) ≤ δ ^ (((8 * k + 2 : ℕ) : ℝ)⁻¹) :=
      Real.rpow_le_rpow (by norm_num) (by linarith) (by positivity)
    have h3 : (1 : ℝ) = (4 : ℝ) ^ (((8 * k + 2 : ℕ) : ℝ)⁻¹) *
        (4 : ℝ)⁻¹ ^ (((8 * k + 2 : ℕ) : ℝ)⁻¹) := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num), mul_inv_cancel₀ (by norm_num),
        Real.one_rpow]
    have hC_ge : (4 : ℝ) ^ (((8 * k + 2 : ℕ) : ℝ)⁻¹) ≤ C := le_max_left _ _
    calc biasedNoiseSensitivity p δ f ≤ 1 := h1
      _ = (4 : ℝ) ^ (((8 * k + 2 : ℕ) : ℝ)⁻¹) * (4 : ℝ)⁻¹ ^ (((8 * k + 2 : ℕ) : ℝ)⁻¹) := h3
      _ ≤ C * δ ^ (((8 * k + 2 : ℕ) : ℝ)⁻¹) :=
          mul_le_mul hC_ge h2 (by positivity) hC_pos.le

end Papers.arxiv_2604_22742
