module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack J. Mayo, "Minimax-Optimal Small-Loss
   Bounds for Online Linear Optimisation on $\ell_p$ Balls", arXiv:2610.36097 (v1),
   https://arxiv.org/abs/2610.36097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36097.PushReverseConstruction

/-!
# Push-Reverse State Invariants, Weight Normalization, and Stepwise Slack Bounds

Deterministic state invariants (`prState_invariants`), path weight normalization and positivity
(`prPrefixWeight_props`), unit dual-norm proofs (`prLossSeq_unit_props`), and pathwise push/reversal
slack bounds (`prStepSlack_push_le`, `prStepSlack_rev_le`) for `arXiv:2610.36097v1`
(`olo_paper_p_dependence.tex:134-257`), under standard Lean axioms only.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace Gradient

namespace Papers.arxiv_2610_36097

section PushReverseInvariants

/-- Number of realized push steps among the first `q` coins. -/
def pushCount {N₀ T : ℕ} (coins : Fin T → Bool × Bool × Fin N₀) (q : ℕ) : ℕ :=
  ∑ k ∈ Finset.range q, if hk : k < T then
    if (coins ⟨k, hk⟩).1 || (coins ⟨k, hk⟩).2.1 then 1 else 0 else 0

/-- Unfolding of `pushCount`. -/
theorem pushCount_apply {N₀ T : ℕ} (coins : Fin T → Bool × Bool × Fin N₀) (q : ℕ) :
    pushCount coins q = ∑ k ∈ Finset.range q, if hk : k < T then
      if (coins ⟨k, hk⟩).1 || (coins ⟨k, hk⟩).2.1 then 1 else 0 else 0 := by rfl

/-- Number of coupling indicator hits `b₀ = true` among the first `q` coins (`B_q ≤ q_+`). -/
def b0Count {N₀ T : ℕ} (coins : Fin T → Bool × Bool × Fin N₀) (q : ℕ) : ℕ :=
  ∑ k ∈ Finset.range q, if hk : k < T then if (coins ⟨k, hk⟩).1 then 1 else 0 else 0

/-- Unfolding of `b0Count`. -/
theorem b0Count_apply {N₀ T : ℕ} (coins : Fin T → Bool × Bool × Fin N₀) (q : ℕ) :
    b0Count coins q =
      ∑ k ∈ Finset.range q, if hk : k < T then if (coins ⟨k, hk⟩).1 then 1 else 0 else 0 := by rfl

/-- `b0Count` at prefix length `0`. -/
theorem b0Count_zero {N₀ T : ℕ} (coins : Fin T → Bool × Bool × Fin N₀) :
    b0Count coins 0 = 0 := by simp [b0Count]

/-- Recursive step of `b0Count`. -/
theorem b0Count_succ {N₀ T : ℕ} (coins : Fin T → Bool × Bool × Fin N₀) (q : ℕ) :
    b0Count coins (q + 1) =
      b0Count coins q + (if hq : q < T then if (coins ⟨q, hq⟩).1 then 1 else 0 else 0) := by
  simp [b0Count, Finset.sum_range_succ]

/-- Coupling domination `B_q ≤ q_+`. -/
theorem b0Count_le_pushCount {N₀ T : ℕ} (coins : Fin T → Bool × Bool × Fin N₀) (q : ℕ) :
    b0Count coins q ≤ pushCount coins q := by
  refine Finset.sum_le_sum fun k _ ↦ ?_
  split_ifs with hk h1 h2
  · exact le_rfl
  · simp [h1] at h2
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact le_rfl

private lemma rpow_add_ge_add_rpow {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 1 ≤ r) :
    a ^ r + b ^ r ≤ (a + b) ^ r := by
  rcases eq_or_lt_of_le (add_nonneg ha hb) with h0 | hab
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    subst ha0; subst hb0
    simp [(by linarith : r ≠ 0)]
  · have ha_le : (a / (a + b)) ^ r ≤ a / (a + b) :=
      Real.rpow_le_self_of_le_one (div_nonneg ha hab.le) ((div_le_one hab).2 (by linarith)) hr
    have hb_le : (b / (a + b)) ^ r ≤ b / (a + b) :=
      Real.rpow_le_self_of_le_one (div_nonneg hb hab.le) ((div_le_one hab).2 (by linarith)) hr
    rw [Real.div_rpow ha hab.le] at ha_le
    rw [Real.div_rpow hb hab.le] at hb_le
    have hsum : (a ^ r + b ^ r) / (a + b) ^ r ≤ 1 := by
      calc (a ^ r + b ^ r) / (a + b) ^ r
          = a ^ r / (a + b) ^ r + b ^ r / (a + b) ^ r := add_div _ _ _
        _ ≤ a / (a + b) + b / (a + b) := add_le_add ha_le hb_le
        _ = 1 := by field_simp [hab.ne']
    exact (div_le_one (Real.rpow_pos_of_pos hab r)).1 hsum

/-- Thin set size lower bound and nonemptiness along any prefix of length `k ≤ T`. -/
theorem prPrefixState_nonempty {N₀ T : ℕ} {p : ℝ} (hp : 2 < p) (hT : 2 ≤ T)
    (hN₀ : N₀ = universalN0 p T) :
    ∀ k ≤ T, ∀ sub : Fin k → Bool × Bool × Fin N₀,
      N₀ - (prPrefixState N₀ p k sub).1.card ≤ k ∧
      (prPrefixState N₀ p k sub).1.Nonempty := by
  have hNb := universalN0_bounds hp hT
  rw [← hN₀] at hNb
  intro k hk sub
  induction k with
  | zero =>
    have hN0_pos : 0 < N₀ := by omega
    rw [prPrefixState_zero]
    refine ⟨by simp, Finset.univ_nonempty_iff.2 ⟨⟨0, hN0_pos⟩⟩⟩
  | succ m ih =>
    have hm : m ≤ T := Nat.le_of_succ_le hk
    obtain ⟨hcard, hne⟩ := ih hm (fun i ↦ sub i.castSucc)
    rw [prPrefixState_succ]
    set st := prPrefixState N₀ p m fun i ↦ sub i.castSucc
    set c := sub (Fin.last m)
    by_cases hpush : (c.1 || c.2.1) = true
    · rw [prNextState_apply]; simp only [hpush, ↓reduceIte]
      exact ⟨by omega, hne⟩
    · have hpush_f : (c.1 || c.2.1) = false := Bool.eq_false_iff.2 hpush
      rw [prNextState_apply]; simp only [hpush_f, Bool.false_eq_true, ↓reduceIte]
      have hcard_erase := Finset.pred_card_le_card_erase (s := st.1) (a := c.2.2)
      have hsub' : N₀ - (st.1.erase c.2.2).card ≤ m + 1 := by omega
      have hne' : (st.1.erase c.2.2).Nonempty := by
        refine Finset.card_pos.1 ?_
        have := hNb.1
        omega
      exact ⟨hsub', hne'⟩

/-- Nonnegativity, probability normalization, and step-positivity for `prPrefixWeight`. -/
theorem prPrefixWeight_props {N₀ T : ℕ} {p π₀ : ℝ} (hp : 2 < p) (hT : 2 ≤ T)
    (hN₀ : N₀ = universalN0 p T) (hπ₀ : π₀ = 1 / (1 + (N₀ : ℝ) ^ (1 / p))) :
    (∀ k ≤ T, ∀ sub : Fin k → Bool × Bool × Fin N₀,
      0 ≤ prPrefixWeight N₀ p π₀ k sub) ∧
    (∀ k ≤ T, ∑ sub : Fin k → Bool × Bool × Fin N₀,
      prPrefixWeight N₀ p π₀ k sub = 1) ∧
    (∀ coins : Fin T → Bool × Bool × Fin N₀,
      ∀ (m : ℕ) (hm : m ≤ T),
        0 < prPrefixWeight N₀ p π₀ m (fun i ↦ coins ⟨i.1, i.2.trans_le hm⟩) →
        ∀ (k : ℕ) (hk : k < m), 0 < prStepWeight N₀ p π₀
          (prPrefixState N₀ p k fun i ↦ coins ⟨i.1, i.2.trans_le (hk.le.trans hm)⟩).1
          (coins ⟨k, hk.trans_le hm⟩)) := by
  have hN1 : 1 ≤ N₀ := by
    have := (universalN0_bounds hp hT).1; rw [← hN₀] at this; omega
  have hne := fun k hk sub ↦ (prPrefixState_nonempty hp hT hN₀ k hk sub).2
  have hnn : ∀ k ≤ T, ∀ sub : Fin k → Bool × Bool × Fin N₀,
      0 ≤ prPrefixWeight N₀ p π₀ k sub := by
    intro k hk sub
    induction k with
    | zero => rw [prPrefixWeight_zero]; exact zero_le_one
    | succ m ih =>
      rw [prPrefixWeight_succ]
      refine mul_nonneg (ih (Nat.le_of_succ_le hk) _) ?_
      exact (prStepWeight_props hp hπ₀
        (hne m (Nat.le_of_succ_le hk) _) hN1).1 _
  have hsum : ∀ k ≤ T, ∑ sub : Fin k → Bool × Bool × Fin N₀,
      prPrefixWeight N₀ p π₀ k sub = 1 := by
    intro k hk
    induction k with
    | zero =>
      simp [prPrefixWeight_zero]
    | succ m ih =>
      have hm : m ≤ T := Nat.le_of_succ_le hk
      rw [Fintype.sum_equiv (finSnocEquiv m (Bool × Bool × Fin N₀)) _
        (fun q : (Fin m → Bool × Bool × Fin N₀) × (Bool × Bool × Fin N₀) ↦
          prPrefixWeight N₀ p π₀ m q.1 *
            prStepWeight N₀ p π₀ (prPrefixState N₀ p m q.1).1 q.2)
        (fun f ↦ by
          rw [prPrefixWeight_succ]; simp only [finSnocEquiv_apply])]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      have hstep1 : ∀ sub : Fin m → Bool × Bool × Fin N₀,
          ∑ c : Bool × Bool × Fin N₀,
            prStepWeight N₀ p π₀ (prPrefixState N₀ p m sub).1 c = 1 := fun sub ↦
        (prStepWeight_props hp hπ₀ (hne m hm sub) hN1).2.1
      simp_rw [hstep1, mul_one]
      exact ih hm
  have hpos : ∀ coins : Fin T → Bool × Bool × Fin N₀,
      ∀ (m : ℕ) (hm : m ≤ T),
        0 < prPrefixWeight N₀ p π₀ m (fun i ↦ coins ⟨i.1, i.2.trans_le hm⟩) →
        ∀ (k : ℕ) (hk : k < m), 0 < prStepWeight N₀ p π₀
          (prPrefixState N₀ p k fun i ↦ coins ⟨i.1, i.2.trans_le (hk.le.trans hm)⟩).1
          (coins ⟨k, hk.trans_le hm⟩) := by
    intro coins m hm hwm
    induction m with
    | zero => intro k hk; omega
    | succ j ih =>
      have hj : j ≤ T := Nat.le_of_succ_le hm
      let subJ : Fin j → Bool × Bool × Fin N₀ := fun i ↦ coins ⟨i.1, i.2.trans_le hj⟩
      let wPrev := prPrefixWeight N₀ p π₀ j subJ
      let wStep := prStepWeight N₀ p π₀ (prPrefixState N₀ p j subJ).1 (coins ⟨j, hm⟩)
      have hw_eq : prPrefixWeight N₀ p π₀ (j + 1)
          (fun i ↦ coins ⟨i.1, i.2.trans_le hm⟩) = wPrev * wStep := by
        rw [prPrefixWeight_succ]; rfl
      rw [hw_eq] at hwm
      have hPrev_nn : 0 ≤ wPrev := hnn j hj subJ
      have hStep_nn : 0 ≤ wStep := (prStepWeight_props hp hπ₀ (hne j hj subJ) hN1).1 _
      have hPrev_pos : 0 < wPrev := by
        by_contra hle
        have h0 : wPrev = 0 := le_antisymm (not_lt.1 hle) hPrev_nn
        rw [h0, zero_mul] at hwm
        exact lt_irrefl 0 hwm
      have hStep_pos : 0 < wStep := by
        by_contra hle
        have h0 : wStep = 0 := le_antisymm (not_lt.1 hle) hStep_nn
        rw [h0, mul_zero] at hwm
        exact lt_irrefl 0 hwm
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | rfl
      · exact ih hj hPrev_pos k hlt
      · exact hStep_pos
  exact ⟨hnn, hsum, hpos⟩

/-- Pathwise state and coordinate invariants for the push-reverse construction. -/
theorem prState_invariants {d N₀ T : ℕ} {hd : N₀ ≤ d} {p : ℝ} (hp : 2 < p)
    (hT : 2 ≤ T) (hN₀ : N₀ = universalN0 p T) (σ : Fin N₀ → Bool)
    (coins : Fin T → Bool × Bool × Fin N₀) :
    ∀ (k : ℕ) (hk : k ≤ T),
      let sub : Fin k → Bool × Bool × Fin N₀ := fun i ↦ coins ⟨i.1, i.2.trans_le hk⟩
      let st := prPrefixState N₀ p k sub
      let Y := negCumLoss (prLossSeq d N₀ T hd p σ coins) (k + 1)
      let qp := pushCount coins k
      st.1.Nonempty ∧
      N₀ - st.1.card ≤ k - qp ∧
      qp ≤ k ∧
      0 < st.2 ∧
      st.2 ≤ (k + 1 : ℝ) / (p * (T : ℝ) * ((T : ℝ) + 1)) ∧
      (∀ i : Fin d, N₀ ≤ i.1 → Y.ofLp i = 0) ∧
      (∀ j : Fin N₀, j ∈ st.1 →
        Y.ofLp ⟨j.1, j.2.trans_le hd⟩ = (if σ j then (1 : ℝ) else (-1 : ℝ)) * st.2) ∧
      (∀ j : Fin N₀, j ∉ st.1 →
        |Y.ofLp ⟨j.1, j.2.trans_le hd⟩| ≤ 1) ∧
      (1 : ℝ) + (qp : ℝ) - (k : ℝ) / (p * (T : ℝ)) ≤
        (st.1.card : ℝ) * st.2 ^ dualExp p := by
  have hp1 : 1 < p := by linarith
  have hconj := (dualExp_holderConjugate hp1).symm
  have hr1 : 1 < dualExp p := hconj.lt
  have hr2 : dualExp p ≤ 2 := (one_lt_dualExp_le_two hp.le).2
  have hNb := universalN0_bounds hp hT
  rw [← hN₀] at hNb
  have hNT_pos : (0 : ℝ) < ((N₀ - T : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N₀ - T)
  have hNT_ge1 : (1 : ℝ) ≤ ((N₀ - T : ℕ) : ℝ) := hNb.2.2
  have hNT_pow : p * (T : ℝ) * ((T : ℝ) + 1) ≤ ((N₀ - T : ℕ) : ℝ) ^ (1 / dualExp p) := by
    have hsq : p * (T : ℝ) * ((T : ℝ) + 1) ≤ ((N₀ - T : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le hNb.2.1
    have hhalf_le : (1 / 2 : ℝ) ≤ 1 / dualExp p := one_div_le_one_div_of_le (by linarith) hr2
    exact hsq.trans (Real.rpow_le_rpow_of_exponent_le hNT_ge1 hhalf_le)
  have hpTT_pos : 0 < p * (T : ℝ) * ((T : ℝ) + 1) := by positivity
  have hstep_mu : ∀ {S : Finset (Fin N₀)} {k : ℕ}, k < T → N₀ - S.card ≤ k →
      (S.card : ℝ) ^ (-(1 / dualExp p)) ≤ 1 / (p * (T : ℝ) * ((T : ℝ) + 1)) := by
    intro S k hkT hkS
    have hNT_le_S : ((N₀ - T : ℕ) : ℝ) ≤ (S.card : ℝ) := by
      have : N₀ - T ≤ S.card := by omega
      exact_mod_cast this
    have h1 : (S.card : ℝ) ^ (-(1 / dualExp p)) ≤
        ((N₀ - T : ℕ) : ℝ) ^ (-(1 / dualExp p)) := by
      rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg hNT_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hNT_pos _)
        (Real.rpow_le_rpow hNT_pos.le hNT_le_S (by positivity))
    have h2 : ((N₀ - T : ℕ) : ℝ) ^ (-(1 / dualExp p)) ≤ 1 / (p * (T : ℝ) * ((T : ℝ) + 1)) := by
      rw [Real.rpow_neg hNT_pos.le, one_div (p * (T : ℝ) * ((T : ℝ) + 1))]
      exact inv_anti₀ hpTT_pos hNT_pow
    exact h1.trans h2
  have hsumS_ofLp : ∀ S : Finset (Fin N₀), ∀ i : Fin d, (∑ j ∈ S,
      (if σ j then (1 : ℝ) else (-1 : ℝ)) • coordVec d N₀ hd j).ofLp i =
      if h : i.1 < N₀ then
        if (⟨i.1, h⟩ : Fin N₀) ∈ S then
          (if σ ⟨i.1, h⟩ then (1 : ℝ) else (-1 : ℝ))
        else 0
      else 0 := fun S i ↦ by
    have hlin : (∑ j ∈ S,
        (if σ j then (1 : ℝ) else (-1 : ℝ)) • coordVec d N₀ hd j).ofLp i =
        ∑ j ∈ S, (if σ j then (1 : ℝ) else (-1 : ℝ)) * (coordVec d N₀ hd j).ofLp i := by
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih' =>
        rw [Finset.sum_cons, WithLp.ofLp_add, Pi.add_apply, Finset.sum_cons, ih',
          PiLp.smul_apply, smul_eq_mul]
    rw [hlin]
    simp_rw [coordVec_ofLp d N₀ hd _ i]
    by_cases hi : i.1 < N₀
    · simp only [hi, ↓reduceDIte]
      by_cases his : (⟨i.1, hi⟩ : Fin N₀) ∈ S
      · rw [Finset.sum_eq_single (⟨i.1, hi⟩ : Fin N₀)
          (fun j _ hj ↦ by simp [show j.1 ≠ i.1 from fun h ↦ hj (Fin.ext h)])
          (fun hnm ↦ False.elim (hnm his))]
        simp [his]
      · rw [Finset.sum_eq_zero fun j hj ↦ by
          simp [show j.1 ≠ i.1 from fun h ↦ his (by convert hj using 1; ext; exact h.symm)]]
        simp [his]
    · simp only [hi, ↓reduceDIte]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [show j.1 ≠ i.1 from fun h ↦ hi (h ▸ j.2)]
  intro k
  induction k with
  | zero =>
    intro _
    have hN₀_pos : 0 < N₀ := by omega
    have hN₀_r : (0 : ℝ) < N₀ := by exact_mod_cast hN₀_pos
    have hS_ne : (Finset.univ : Finset (Fin N₀)).Nonempty :=
      Finset.univ_nonempty_iff.2 ⟨⟨0, hN₀_pos⟩⟩
    have hμ0_pos : 0 < (N₀ : ℝ) ^ (-(1 / dualExp p)) := Real.rpow_pos_of_pos hN₀_r _
    have hμ0_le : (N₀ : ℝ) ^ (-(1 / dualExp p)) ≤ 1 / (p * (T : ℝ) * ((T : ℝ) + 1)) := by
      have := hstep_mu (S := Finset.univ) (k := 0) (by omega) (by simp)
      simpa using this
    have hY0 : negCumLoss (prLossSeq d N₀ T hd p σ coins) 1 =
        ((N₀ : ℝ) ^ (-(1 / dualExp p))) •
          ∑ j : Fin N₀, (if σ j then (1 : ℝ) else (-1 : ℝ)) • coordVec d N₀ hd j := by
      rw [negCumLoss_apply, Finset.sum_range_one, prLossSeq_zero, neg_smul, neg_neg]
    refine ⟨by rw [prPrefixState_zero]; exact hS_ne, by rw [prPrefixState_zero]; simp,
      by simp [pushCount], by rw [prPrefixState_zero]; exact hμ0_pos,
      by simpa [prPrefixState_zero] using hμ0_le, ?_, ?_, ?_, ?_⟩
    · intro i hi
      rw [hY0, PiLp.smul_apply, smul_eq_mul, hsumS_ofLp Finset.univ i]
      simp only [not_lt.2 hi, ↓reduceDIte, mul_zero]
    · intro j _
      rw [hY0, prPrefixState_zero, PiLp.smul_apply, smul_eq_mul,
        hsumS_ofLp Finset.univ ⟨j.1, j.2.trans_le hd⟩]
      simp only [j.2, Finset.mem_univ, ↓reduceDIte, ↓reduceIte]
      exact mul_comm _ _
    · intro j hj; rw [prPrefixState_zero] at hj; exact False.elim (hj (Finset.mem_univ j))
    · simp only [prPrefixState_zero, Finset.card_univ, Fintype.card_fin, pushCount,
        Finset.range_zero, Finset.sum_empty, Nat.cast_zero, add_zero, zero_div, sub_zero]
      rw [← Real.rpow_mul hN₀_r.le, neg_mul, one_div_mul_cancel (by linarith)]
      nth_rw 1 [← Real.rpow_one (N₀ : ℝ)]
      rw [← Real.rpow_add hN₀_r, add_neg_cancel, Real.rpow_zero]
  | succ m ih =>
    intro hm1
    have hm : m ≤ T := Nat.le_of_succ_le hm1
    have hm_lt : m < T := hm1
    obtain ⟨hS_ne, hcard_sub, hqp_le, hμ_pos, hμ_le, hY_hi, hY_thin, hY_fat, hRs_ge⟩ := ih hm
    dsimp only at hS_ne hcard_sub hqp_le hμ_pos hμ_le hY_hi hY_thin hY_fat hRs_ge
    let subM : Fin m → Bool × Bool × Fin N₀ := fun i ↦ coins ⟨i.1, i.2.trans_le hm⟩
    let subM1 : Fin (m + 1) → Bool × Bool × Fin N₀ := fun i ↦ coins ⟨i.1, i.2.trans_le hm1⟩
    have hsub_eq : (fun i : Fin m ↦ subM1 i.castSucc) = subM := rfl
    have hlast : subM1 (Fin.last m) = coins ⟨m, hm_lt⟩ := rfl
    have hst_eq : prPrefixState N₀ p (m + 1) subM1 =
        prNextState N₀ p (prPrefixState N₀ p m subM) (coins ⟨m, hm_lt⟩) := by
      rw [prPrefixState_succ, hsub_eq, hlast]
    set S := (prPrefixState N₀ p m subM).1
    set μ := (prPrefixState N₀ p m subM).2
    set c := coins ⟨m, hm_lt⟩
    have hμ_T : μ ≤ 1 / (p * (T : ℝ)) := by
      refine hμ_le.trans ?_
      have hmT : (m : ℝ) + 1 ≤ (T : ℝ) + 1 := by exact_mod_cast (by omega : m + 1 ≤ T + 1)
      calc ((m : ℝ) + 1) / (p * (T : ℝ) * ((T : ℝ) + 1))
          ≤ ((T : ℝ) + 1) / (p * (T : ℝ) * ((T : ℝ) + 1)) := by gcongr
        _ = 1 / (p * (T : ℝ)) := by field_simp [(by positivity : p * (T : ℝ) ≠ 0),
            (by positivity : (T : ℝ) + 1 ≠ 0)]
    have hμ_lt_one : μ < 1 := by
      have : 1 / (p * (T : ℝ)) ≤ 1 / 4 := by
        rw [one_div_le_one_div (by positivity) (by positivity)]
        have : (2 : ℝ) ≤ T := by exact_mod_cast hT
        nlinarith
      linarith
    have hqp_succ : pushCount coins (m + 1) =
        pushCount coins m + if c.1 || c.2.1 then 1 else 0 := by
      rw [pushCount, Finset.sum_range_succ]; simp only [hm_lt, ↓reduceDIte]; rfl
    have hY_succ : negCumLoss (prLossSeq d N₀ T hd p σ coins) (m + 2) =
        negCumLoss (prLossSeq d N₀ T hd p σ coins) (m + 1) -
          prStepLoss d N₀ hd p σ S c := by
      rw [negCumLoss_succ, prLossSeq_succ]; simp only [hm_lt, ↓reduceDIte]; rfl
    dsimp only
    rw [hst_eq]
    by_cases hpush : (c.1 || c.2.1) = true
    · have hnext : prNextState N₀ p (S, μ) c =
          (S, μ + (S.card : ℝ) ^ (-(1 / dualExp p))) := by
        rw [prNextState_apply]; simp only [hpush, ↓reduceIte]
      have hloss : prStepLoss d N₀ hd p σ S c = -((S.card : ℝ) ^ (-(1 / dualExp p))) •
          ∑ j ∈ S, (if σ j then (1 : ℝ) else (-1 : ℝ)) • coordVec d N₀ hd j := by
        rw [prStepLoss_apply]; simp only [hpush, ↓reduceIte]
      rw [show (prPrefixState N₀ p m subM) = (S, μ) from rfl, hnext, hqp_succ, hpush]
      simp only [↓reduceIte]
      have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.2 hS_ne.card_pos
      have hinc_pos : 0 < (S.card : ℝ) ^ (-(1 / dualExp p)) := Real.rpow_pos_of_pos hS_pos _
      have hinc_le := hstep_mu (S := S) hm_lt (hcard_sub.trans (Nat.sub_le m _))
      have hRs_eq : ((S.card : ℝ) * (μ + (S.card : ℝ) ^ (-(1 / dualExp p))) ^ dualExp p) =
          ((S.card : ℝ) ^ (1 / dualExp p) * μ + 1) ^ dualExp p := by
        have h1 : (S.card : ℝ) * (μ + (S.card : ℝ) ^ (-(1 / dualExp p))) ^ dualExp p =
            ((S.card : ℝ) ^ (1 / dualExp p) * (μ + (S.card : ℝ) ^ (-(1 / dualExp p)))) ^
              dualExp p := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul hS_pos.le, one_div_mul_cancel (by linarith), Real.rpow_one]
        have h2 : (S.card : ℝ) ^ (1 / dualExp p) * (μ + (S.card : ℝ) ^ (-(1 / dualExp p))) =
            (S.card : ℝ) ^ (1 / dualExp p) * μ + 1 := by
          rw [mul_add, Real.rpow_neg hS_pos.le,
            mul_inv_cancel₀ (Real.rpow_pos_of_pos hS_pos _).ne']
        rw [h1, h2]
      have hRs_super : (S.card : ℝ) * μ ^ dualExp p + 1 ≤
          (S.card : ℝ) * (μ + (S.card : ℝ) ^ (-(1 / dualExp p))) ^ dualExp p := by
        rw [hRs_eq]
        have hleft : (S.card : ℝ) * μ ^ dualExp p + 1 =
            ((S.card : ℝ) ^ (1 / dualExp p) * μ) ^ dualExp p + (1 : ℝ) ^ dualExp p := by
          rw [Real.mul_rpow (by positivity) hμ_pos.le,
            ← Real.rpow_mul hS_pos.le, one_div_mul_cancel (by linarith), Real.rpow_one,
            Real.one_rpow]
        rw [hleft]
        exact rpow_add_ge_add_rpow (by positivity) zero_le_one hr1.le
      refine ⟨hS_ne, ?_, by omega, by positivity, ?_, ?_, ?_, ?_, ?_⟩
      · omega
      · push_cast
        rw [add_div]
        have : 1 / (p * (T : ℝ) * ((T : ℝ) + 1)) = (((m : ℝ) + 1 + 1) - ((m : ℝ) + 1)) /
            (p * (T : ℝ) * ((T : ℝ) + 1)) := by ring
        linarith
      · intro i hi
        rw [hY_succ, hloss, WithLp.ofLp_sub, Pi.sub_apply, hY_hi i hi, PiLp.smul_apply,
          smul_eq_mul, hsumS_ofLp S i]
        simp only [not_lt.2 hi, ↓reduceDIte, mul_zero, sub_zero]
      · intro j hj
        rw [hY_succ, hloss, WithLp.ofLp_sub, Pi.sub_apply, hY_thin j hj, PiLp.smul_apply,
          smul_eq_mul, hsumS_ofLp S ⟨j.1, j.2.trans_le hd⟩]
        simp only [j.2, hj, ↓reduceDIte, ↓reduceIte]
        cases σ j <;> ring
      · intro j hj
        rw [hY_succ, hloss, WithLp.ofLp_sub, Pi.sub_apply, PiLp.smul_apply, smul_eq_mul,
          hsumS_ofLp S ⟨j.1, j.2.trans_le hd⟩]
        simp only [j.2, hj, ↓reduceDIte, ↓reduceIte, mul_zero, sub_zero]
        exact hY_fat j hj
      · have hk1 : ((m : ℝ) + 1) / (p * (T : ℝ)) =
            (m : ℝ) / (p * (T : ℝ)) + 1 / (p * (T : ℝ)) := by ring
        have hp_pos : 0 < 1 / (p * (T : ℝ)) := by positivity
        push_cast; rw [hk1]; linarith
    · have hpush_f : (c.1 || c.2.1) = false := Bool.eq_false_iff.2 hpush
      have hnext : prNextState N₀ p (S, μ) c = (S.erase c.2.2, μ) := by
        rw [prNextState_apply]; simp only [hpush_f, Bool.false_eq_true, ↓reduceIte]
      have hloss : prStepLoss d N₀ hd p σ S c =
          if c.2.2 ∈ S then (if σ c.2.2 then (1 : ℝ) else (-1 : ℝ)) • coordVec d N₀ hd c.2.2
          else 0 := by
        rw [prStepLoss_apply]; simp only [hpush_f, Bool.false_eq_true, ↓reduceIte]
      rw [show (prPrefixState N₀ p m subM) = (S, μ) from rfl, hnext, hqp_succ, hpush_f]
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      have hS_ne' : (S.erase c.2.2).Nonempty := by
        have hcard2 : 2 ≤ S.card := by omega
        have hpred := Finset.pred_card_le_card_erase (s := S) (a := c.2.2)
        exact Finset.card_pos.1 (by omega)
      have hcard_sub' : N₀ - (S.erase c.2.2).card ≤ m + 1 - pushCount coins m := by
        have := Finset.pred_card_le_card_erase (s := S) (a := c.2.2)
        omega
      have hμ_r_le : μ ^ dualExp p ≤ 1 / (p * (T : ℝ)) :=
        (Real.rpow_le_self_of_le_one hμ_pos.le hμ_lt_one.le hr1.le).trans hμ_T
      refine ⟨hS_ne', hcard_sub', by omega, hμ_pos, ?_, ?_, ?_, ?_, ?_⟩
      · refine hμ_le.trans ?_
        have : ((m : ℝ) + 1) / (p * (T : ℝ) * ((T : ℝ) + 1)) ≤
            (((m + 1 : ℕ) : ℝ) + 1) / (p * (T : ℝ) * ((T : ℝ) + 1)) := by
          push_cast
          exact div_le_div_of_nonneg_right (by linarith) hpTT_pos.le
        exact this
      · intro i hi
        rw [hY_succ, hloss, WithLp.ofLp_sub, Pi.sub_apply, hY_hi i hi]
        by_cases hcin : c.2.2 ∈ S
        · have hne : c.2.2.1 ≠ i.1 := fun h ↦ absurd (h ▸ c.2.2.2) (not_lt.2 hi)
          simp only [hcin, ↓reduceIte, PiLp.smul_apply, smul_eq_mul,
            coordVec_ofLp d N₀ hd c.2.2 i, hne, mul_zero, sub_zero]
        · simp only [hcin, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply, sub_zero]
      · intro j hj
        have hjS : j ∈ S := (Finset.mem_erase.1 hj).2
        have hjc : j ≠ c.2.2 := (Finset.mem_erase.1 hj).1
        rw [hY_succ, hloss, WithLp.ofLp_sub, Pi.sub_apply, hY_thin j hjS]
        by_cases hcin : c.2.2 ∈ S
        · have hne : c.2.2.1 ≠ (⟨j.1, j.2.trans_le hd⟩ : Fin d).1 :=
            fun h ↦ hjc (Fin.ext h.symm)
          simp only [hcin, ↓reduceIte, PiLp.smul_apply, smul_eq_mul,
            coordVec_ofLp d N₀ hd c.2.2 ⟨j.1, j.2.trans_le hd⟩, hne, mul_zero, sub_zero]
        · simp only [hcin, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply, sub_zero]
      · intro j hj
        rw [hY_succ, hloss, WithLp.ofLp_sub, Pi.sub_apply]
        by_cases hjc : j = c.2.2
        · subst hjc
          by_cases hjS : c.2.2 ∈ S
          · simp only [hjS, ↓reduceIte]
            rw [hY_thin c.2.2 hjS, PiLp.smul_apply, smul_eq_mul,
              coordVec_ofLp d N₀ hd c.2.2 ⟨c.2.2.1, c.2.2.2.trans_le hd⟩]
            simp only [↓reduceIte, mul_one]
            have heq : (if σ c.2.2 then (1 : ℝ) else (-1 : ℝ)) * μ -
                (if σ c.2.2 then (1 : ℝ) else (-1 : ℝ)) =
                (if σ c.2.2 then (1 : ℝ) else (-1 : ℝ)) * (μ - 1) := by ring
            rw [heq, abs_mul]
            have h1 : |if σ c.2.2 then (1 : ℝ) else (-1 : ℝ)| = 1 := by
              cases σ c.2.2 <;> norm_num
            rw [h1, one_mul, abs_of_nonpos (by linarith)]
            linarith
          · simp only [hjS, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply, sub_zero]
            exact hY_fat c.2.2 hjS
        · have hj_nS : j ∉ S := fun h ↦ hj (Finset.mem_erase.2 ⟨hjc, h⟩)
          by_cases hcin : c.2.2 ∈ S
          · have hne : c.2.2.1 ≠ (⟨j.1, j.2.trans_le hd⟩ : Fin d).1 :=
              fun h ↦ hjc (Fin.ext h.symm)
            simp only [hcin, ↓reduceIte, PiLp.smul_apply, smul_eq_mul,
              coordVec_ofLp d N₀ hd c.2.2 ⟨j.1, j.2.trans_le hd⟩, hne, mul_zero, sub_zero]
            exact hY_fat j hj_nS
          · simp only [hcin, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply, sub_zero]
            exact hY_fat j hj_nS
      · have hcard_eq : ((S.erase c.2.2).card : ℝ) * μ ^ dualExp p ≥
            (S.card : ℝ) * μ ^ dualExp p - μ ^ dualExp p := by
          by_cases hcin : c.2.2 ∈ S
          · rw [Finset.card_erase_of_mem hcin, Nat.cast_sub (Finset.card_pos.2 ⟨_, hcin⟩),
              Nat.cast_one]
            ring_nf; exact le_rfl
          · rw [Finset.erase_eq_of_notMem hcin]
            linarith [Real.rpow_pos_of_pos hμ_pos (dualExp p)]
        have hk1 : ((m : ℝ) + 1) / (p * (T : ℝ)) =
            (m : ℝ) / (p * (T : ℝ)) + 1 / (p * (T : ℝ)) := by ring
        push_cast; rw [hk1]; linarith

/-- Every round loss of `prLossSeq` has dual norm `≤ 1`, and `= 1` when path weight `> 0`. -/
theorem prLossSeq_unit_props {d N₀ T : ℕ} {hd : N₀ ≤ d} {p π₀ : ℝ} (hp : 2 < p)
    (hT : 2 ≤ T) (hN₀ : N₀ = universalN0 p T) (hπ₀ : π₀ = 1 / (1 + (N₀ : ℝ) ^ (1 / p)))
    (σ : Fin N₀ → Bool) (coins : Fin T → Bool × Bool × Fin N₀) :
    (∀ t < T + 1, supportFun p (prLossSeq d N₀ T hd p σ coins t) ≤ 1) ∧
    (0 < prPrefixWeight N₀ p π₀ T coins →
      ∀ t < T + 1, supportFun p (prLossSeq d N₀ T hd p σ coins t) = 1) := by
  have hp1 : 1 < p := by linarith
  have hinv := prState_invariants (hd := hd) hp hT hN₀ σ coins
  have hw_props := prPrefixWeight_props (T := T) hp hT hN₀ hπ₀
  have hN1 : 1 ≤ N₀ := by
    have := (universalN0_bounds hp hT).1; rw [← hN₀] at this; omega
  have hN_pos : (0 : ℝ) < N₀ := by positivity
  have hzero : supportFun p (prLossSeq d N₀ T hd p σ coins 0) = 1 := by
    rw [prLossSeq_zero, supportFun_smul hp1, abs_neg,
      abs_of_pos (Real.rpow_pos_of_pos hN_pos _),
      sum_signs_supportFun hp1 σ Finset.univ, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero]
  have hpush_eq : ∀ {S : Finset (Fin N₀)} (hS : S.Nonempty) {c : Bool × Bool × Fin N₀},
      (c.1 || c.2.1) = true → supportFun p (prStepLoss d N₀ hd p σ S c) = 1 := by
    intro S hS c hc
    have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.2 hS.card_pos
    rw [prStepLoss_apply]; simp only [hc, ↓reduceIte]
    rw [supportFun_smul hp1, abs_neg,
      abs_of_pos (Real.rpow_pos_of_pos hS_pos _), sum_signs_supportFun hp1 σ S,
      ← Real.rpow_add hS_pos, neg_add_cancel, Real.rpow_zero]
  have hrev_eq : ∀ {S : Finset (Fin N₀)} {c : Bool × Bool × Fin N₀},
      (c.1 || c.2.1) = false → c.2.2 ∈ S →
      supportFun p (prStepLoss d N₀ hd p σ S c) = 1 := by
    intro S c hc hmem
    rw [prStepLoss_apply]; simp only [hc, Bool.false_eq_true, hmem, ↓reduceIte]
    rw [supportFun_smul hp1, supportFun_coordVec hp1 c.2.2, mul_one]
    cases σ c.2.2 <;> norm_num
  refine ⟨fun t ht ↦ ?_, fun hpos t ht ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · exact hzero.le
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht_pos.ne'
      have hk : k < T := Nat.lt_of_succ_lt_succ ht
      have hS_ne := (hinv k hk.le).1
      rw [prLossSeq_succ]; simp only [hk, ↓reduceDIte]
      set S := (prPrefixState N₀ p k fun i ↦ coins ⟨i.1, i.2.trans_le hk.le⟩).1
      set c := coins ⟨k, hk⟩
      by_cases hpush : (c.1 || c.2.1) = true
      · exact (hpush_eq hS_ne hpush).le
      · have hpush_f : (c.1 || c.2.1) = false := Bool.eq_false_iff.2 hpush
        by_cases hmem : c.2.2 ∈ S
        · exact (hrev_eq hpush_f hmem).le
        · have h0 : prStepLoss d N₀ hd p σ S c = 0 := by
            rw [prStepLoss_apply]; simp only [hpush_f, Bool.false_eq_true, hmem, ↓reduceIte]
          rw [h0, supportFun_zero hp1]; exact zero_le_one
  · rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · exact hzero
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht_pos.ne'
      have hk : k < T := Nat.lt_of_succ_lt_succ ht
      have hS_ne := (hinv k hk.le).1
      rw [prLossSeq_succ]; simp only [hk, ↓reduceDIte]
      set S := (prPrefixState N₀ p k fun i ↦ coins ⟨i.1, i.2.trans_le hk.le⟩).1
      set c := coins ⟨k, hk⟩
      by_cases hpush : (c.1 || c.2.1) = true
      · exact hpush_eq hS_ne hpush
      · have hpush_f : (c.1 || c.2.1) = false := Bool.eq_false_iff.2 hpush
        have hw_step := hw_props.2.2 coins T le_rfl hpos k hk
        have hc1 : c.1 = false := Bool.eq_false_iff.2 fun h ↦ by simp [c, h] at hpush_f
        have hc2 : c.2.1 = false := Bool.eq_false_iff.2 fun h ↦ by simp [c, h] at hpush_f
        have hmem : c.2.2 ∈ S := by
          by_contra hnm
          have h0 : prStepWeight N₀ p π₀ S c = 0 := by
            rw [prStepWeight_apply]; simp only [hc1, hc2, Bool.false_eq_true, hnm, ↓reduceIte]
          rw [h0] at hw_step
          exact lt_irrefl 0 hw_step
        exact hrev_eq hpush_f hmem

private lemma prSupportFun_split {d N₀ T : ℕ} {hd : N₀ ≤ d} {p : ℝ} (hp : 2 < p)
    (hT : 2 ≤ T) (hN₀ : N₀ = universalN0 p T) (σ : Fin N₀ → Bool)
    (coins : Fin T → Bool × Bool × Fin N₀) (k : ℕ) (hk : k ≤ T) :
    let sub : Fin k → Bool × Bool × Fin N₀ := fun i ↦ coins ⟨i.1, i.2.trans_le hk⟩
    let st := prPrefixState N₀ p k sub
    let Y := negCumLoss (prLossSeq d N₀ T hd p σ coins) (k + 1)
    let Rf := (∑ j ∈ Finset.univ \ st.1, |Y.ofLp ⟨j.1, j.2.trans_le hd⟩| ^ dualExp p) ^
      (1 / dualExp p)
    let Rs := (st.1.card : ℝ) ^ (1 / dualExp p) * st.2
    0 ≤ Rf ∧ 0 < Rs ∧
    supportFun p Y = (Rf ^ dualExp p + Rs ^ dualExp p) ^ (1 / dualExp p) ∧
    Rf ^ dualExp p ≤ (k : ℝ) ∧
    ((1 : ℝ) + (pushCount coins k : ℝ)) / 2 ≤ Rs ^ dualExp p := by
  intro sub st Y Rf Rs
  have hp1 : 1 < p := by linarith
  have hconj := (dualExp_holderConjugate hp1).symm
  have hr0 : 0 < dualExp p := hconj.pos
  obtain ⟨hS_ne, hcard_sub, hqp_le, hμ_pos, _, hY_hi, hY_thin, hY_fat, hRs_ge⟩ :=
    prState_invariants (hd := hd) hp hT hN₀ σ coins k hk
  dsimp only at hS_ne hcard_sub hqp_le hμ_pos hY_hi hY_thin hY_fat hRs_ge
  have hS_pos : (0 : ℝ) < st.1.card := Nat.cast_pos.2 hS_ne.card_pos
  have hRf_nn : 0 ≤ Rf := Real.rpow_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  have hRs_pos : 0 < Rs := mul_pos (Real.rpow_pos_of_pos hS_pos _) hμ_pos
  have hRf_pow : Rf ^ dualExp p =
      ∑ j ∈ Finset.univ \ st.1, |Y.ofLp ⟨j.1, j.2.trans_le hd⟩| ^ dualExp p := by
    dsimp [Rf]
    rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel hr0.ne', Real.rpow_one]
  have hRs_pow : Rs ^ dualExp p = (st.1.card : ℝ) * st.2 ^ dualExp p := by
    dsimp [Rs]
    rw [Real.mul_rpow (Real.rpow_nonneg hS_pos.le _) hμ_pos.le,
      ← Real.rpow_mul hS_pos.le, one_div_mul_cancel hr0.ne', Real.rpow_one]
  have hthin_sum : ∑ j ∈ st.1, |Y.ofLp ⟨j.1, j.2.trans_le hd⟩| ^ dualExp p =
      (st.1.card : ℝ) * st.2 ^ dualExp p := by
    have hterm : ∀ j ∈ st.1, |Y.ofLp ⟨j.1, j.2.trans_le hd⟩| ^ dualExp p = st.2 ^ dualExp p :=
      fun j hj ↦ by
        have h2 : |st.2| = st.2 := abs_of_pos hμ_pos
        have h1 : |if σ j then (1 : ℝ) else (-1 : ℝ)| = 1 := by cases σ j <;> norm_num
        rw [hY_thin j hj, abs_mul, h2, h1, one_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hfull_sum : ∑ i : Fin d, |Y.ofLp i| ^ dualExp p = Rf ^ dualExp p + Rs ^ dualExp p := by
    have hfilt : ∑ i : Fin d, |Y.ofLp i| ^ dualExp p =
        ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < N₀), |Y.ofLp i| ^ dualExp p := by
      have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin d))
        (fun i : Fin d ↦ i.1 < N₀) (fun i ↦ |Y.ofLp i| ^ dualExp p)
      have hhi0 : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ i.1 < N₀),
          |Y.ofLp i| ^ dualExp p = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hi_ge : N₀ ≤ i.1 := not_lt.1 (Finset.mem_filter.1 hi).2
          rw [show Y.ofLp i = 0 from hY_hi i hi_ge, abs_zero, Real.zero_rpow hr0.ne']
      linarith
    have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ i.1 < N₀), |Y.ofLp i| ^ dualExp p =
        ∑ j : Fin N₀, |Y.ofLp ⟨j.1, j.2.trans_le hd⟩| ^ dualExp p := by
      refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.1 hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
        (fun j _ ↦ ⟨⟨j.1, j.2.trans_le hd⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
        (fun _ _ ↦ rfl)
    have hsplit_fin := Finset.sum_sdiff (Finset.subset_univ st.1)
      (f := fun j : Fin N₀ ↦ |Y.ofLp ⟨j.1, j.2.trans_le hd⟩| ^ dualExp p)
    rw [hfilt, hbij, ← hsplit_fin, hRf_pow, hthin_sum, hRs_pow, add_comm]
  have hsup : supportFun p Y = (Rf ^ dualExp p + Rs ^ dualExp p) ^ (1 / dualExp p) := by
    rw [supportFun_apply, Convex.lpVecNorm_apply, hfull_sum]
  have hRf_le : Rf ^ dualExp p ≤ (k : ℝ) := by
    rw [hRf_pow]
    have hterm_le : ∀ j ∈ Finset.univ \ st.1,
        |Y.ofLp ⟨j.1, j.2.trans_le hd⟩| ^ dualExp p ≤ 1 := fun j hj ↦ by
      have hj_nS : j ∉ st.1 := (Finset.mem_sdiff.1 hj).2
      exact Real.rpow_le_one (abs_nonneg _) (hY_fat j hj_nS) hr0.le
    calc ∑ j ∈ Finset.univ \ st.1, |Y.ofLp ⟨j.1, j.2.trans_le hd⟩| ^ dualExp p
        ≤ ∑ _j ∈ Finset.univ \ st.1, (1 : ℝ) := Finset.sum_le_sum hterm_le
      _ = ((Finset.univ \ st.1).card : ℝ) := by simp
      _ = ((N₀ - st.1.card : ℕ) : ℝ) := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin]
      _ ≤ ((k - pushCount coins k : ℕ) : ℝ) := by exact_mod_cast hcard_sub
      _ ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k _
  have hRs_low : ((1 : ℝ) + (pushCount coins k : ℝ)) / 2 ≤ Rs ^ dualExp p := by
    rw [hRs_pow]
    have hkT : (k : ℝ) / (p * (T : ℝ)) ≤ 1 / 2 := by
      have hk_le_T : (k : ℝ) ≤ T := by exact_mod_cast hk
      have hT_pos : (0 : ℝ) < T := by positivity
      calc (k : ℝ) / (p * (T : ℝ))
          ≤ (T : ℝ) / (p * (T : ℝ)) := by gcongr
        _ = 1 / p := by field_simp [hT_pos.ne']
        _ ≤ 1 / 2 := one_div_le_one_div_of_le zero_lt_two hp.le
    have hqp_nn : (0 : ℝ) ≤ pushCount coins k := Nat.cast_nonneg _
    linarith
  exact ⟨hRf_nn, hRs_pos, hsup, hRf_le, hRs_low⟩

/-- Stepwise push slack bound at step `k < T` (`eq:universal-push` + invariant bounds). -/
theorem prStepSlack_push_le {d N₀ T : ℕ} {hd : N₀ ≤ d} {p : ℝ} (hp : 2 < p)
    (hT : 2 ≤ T) (hN₀ : N₀ = universalN0 p T) (σ : Fin N₀ → Bool)
    (coins : Fin T → Bool × Bool × Fin N₀) (k : ℕ) (hk : k < T)
    (hpush : ((coins ⟨k, hk⟩).1 || (coins ⟨k, hk⟩).2.1) = true) :
    1 - (supportFun p (negCumLoss (prLossSeq d N₀ T hd p σ coins) (k + 2)) -
      supportFun p (negCumLoss (prLossSeq d N₀ T hd p σ coins) (k + 1))) ≤
      (1 / p) * Real.log (1 + 2 * (k : ℝ) / (1 + (pushCount coins k : ℝ))) := by
  have hp1 : 1 < p := by linarith
  have hr0 : 0 < dualExp p := (dualExp_holderConjugate hp1).symm.pos
  obtain ⟨hRf_nn, hRs_pos, hsup_Y, hRf_le, hRs_low⟩ :=
    prSupportFun_split (hd := hd) hp hT hN₀ σ coins k hk.le
  obtain ⟨hS_ne, _, _, hμ_pos, _, hY_hi, hY_thin, hY_fat, _⟩ :=
    prState_invariants (hd := hd) hp hT hN₀ σ coins k hk.le
  dsimp only at hRf_nn hRs_pos hsup_Y hRf_le hRs_low
  dsimp only at hS_ne hμ_pos hY_hi hY_thin hY_fat
  let sub : Fin k → Bool × Bool × Fin N₀ := fun i ↦ coins ⟨i.1, i.2.trans_le hk.le⟩
  let st := prPrefixState N₀ p k sub
  let sub1 : Fin (k + 1) → Bool × Bool × Fin N₀ := fun i ↦ coins ⟨i.1, i.2.trans_le hk⟩
  let st1 := prPrefixState N₀ p (k + 1) sub1
  let Y := negCumLoss (prLossSeq d N₀ T hd p σ coins) (k + 1)
  let Y' := negCumLoss (prLossSeq d N₀ T hd p σ coins) (k + 2)
  have hst1_eq : st1 = (st.1, st.2 + (st.1.card : ℝ) ^ (-(1 / dualExp p))) := by
    have hsub : (fun i : Fin k ↦ sub1 i.castSucc) = sub := rfl
    have hlast : sub1 (Fin.last k) = coins ⟨k, hk⟩ := rfl
    dsimp [st1]
    rw [prPrefixState_succ, hsub, hlast, prNextState_apply]
    simp only [hpush, ↓reduceIte]
    rfl
  have hS1 : st1.1 = st.1 := by rw [hst1_eq]
  have hmu1 : st1.2 = st.2 + (st.1.card : ℝ) ^ (-(1 / dualExp p)) := by rw [hst1_eq]
  have hY'_fat_eq : ∀ j ∉ st.1, Y'.ofLp ⟨j.1, j.2.trans_le hd⟩ = Y.ofLp ⟨j.1, j.2.trans_le hd⟩ := by
    intro j hj
    have hY_succ : Y' = Y - prStepLoss d N₀ hd p σ st.1 (coins ⟨k, hk⟩) := by
      dsimp [Y', Y]; rw [negCumLoss_succ, prLossSeq_succ]; simp only [hk, ↓reduceDIte]; rfl
    have hloss : prStepLoss d N₀ hd p σ st.1 (coins ⟨k, hk⟩) =
        -((st.1.card : ℝ) ^ (-(1 / dualExp p))) •
          ∑ m ∈ st.1, (if σ m then (1 : ℝ) else (-1 : ℝ)) • coordVec d N₀ hd m := by
      rw [prStepLoss_apply]; simp only [hpush, ↓reduceIte]
    rw [hY_succ, hloss, WithLp.ofLp_sub, Pi.sub_apply, PiLp.smul_apply, smul_eq_mul]
    have hcoord0 : (∑ m ∈ st.1, (if σ m then (1 : ℝ) else (-1 : ℝ)) •
        coordVec d N₀ hd m).ofLp ⟨j.1, j.2.trans_le hd⟩ = 0 := by
      have hlin : (∑ m ∈ st.1, (if σ m then (1 : ℝ) else (-1 : ℝ)) •
          coordVec d N₀ hd m).ofLp ⟨j.1, j.2.trans_le hd⟩ =
          ∑ m ∈ st.1, (if σ m then (1 : ℝ) else (-1 : ℝ)) *
            (coordVec d N₀ hd m).ofLp ⟨j.1, j.2.trans_le hd⟩ := by
        induction st.1 using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih' =>
          rw [Finset.sum_cons, WithLp.ofLp_add, Pi.add_apply, Finset.sum_cons, ih',
            PiLp.smul_apply, smul_eq_mul]
      rw [hlin]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hne : m ≠ j := fun h ↦ hj (h ▸ hm)
      have hidx : m.1 ≠ (⟨j.1, j.2.trans_le hd⟩ : Fin d).1 :=
        fun h ↦ hne (Fin.ext h)
      rw [coordVec_ofLp d N₀ hd m ⟨j.1, j.2.trans_le hd⟩]
      simp only [hidx, ↓reduceIte, mul_zero]
    rw [hcoord0, mul_zero, sub_zero]
  have hS_pos : (0 : ℝ) < st.1.card := Nat.cast_pos.2 hS_ne.card_pos
  let Rf := (∑ j ∈ Finset.univ \ st.1, |Y.ofLp ⟨j.1, j.2.trans_le hd⟩| ^ dualExp p) ^
    (1 / dualExp p)
  let Rs := (st.1.card : ℝ) ^ (1 / dualExp p) * st.2
  have hRf_pow : Rf ^ dualExp p =
      ∑ j ∈ Finset.univ \ st.1, |Y.ofLp ⟨j.1, j.2.trans_le hd⟩| ^ dualExp p := by
    dsimp [Rf]
    rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel hr0.ne', Real.rpow_one]
  have hRf'_pow : ∑ j ∈ Finset.univ \ st.1, |Y'.ofLp ⟨j.1, j.2.trans_le hd⟩| ^ dualExp p =
      Rf ^ dualExp p := by
    rw [hRf_pow]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hY'_fat_eq j (Finset.mem_sdiff.1 hj).2]
  have hRs'_eq : (st.1.card : ℝ) ^ (1 / dualExp p) * st1.2 = Rs + 1 := by
    rw [hmu1, mul_add]
    congr 1
    rw [Real.rpow_neg hS_pos.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hS_pos _).ne']
  obtain ⟨_, _, hsup_Y', _, _⟩ :=
    prSupportFun_split (hd := hd) hp hT hN₀ σ coins (k + 1) hk
  dsimp only at hsup_Y'
  have hsup_Y'_eq :
      supportFun p Y' = (Rf ^ dualExp p + (Rs + 1) ^ dualExp p) ^ (1 / dualExp p) := by
    rw [hsup_Y']
    have hsub1 : (prPrefixState N₀ p (k + 1) fun i ↦ coins ⟨i.1, i.2.trans_le hk⟩).1 = st.1 := by
      simpa [st1] using hS1
    have hmu1' : (prPrefixState N₀ p (k + 1) fun i ↦ coins ⟨i.1, i.2.trans_le hk⟩).2 = st1.2 := rfl
    have hRf_id : ((Rf ^ dualExp p) ^ (1 / dualExp p)) ^ dualExp p = Rf ^ dualExp p := by
      rw [← Real.rpow_mul (Real.rpow_nonneg hRf_nn _), one_div_mul_cancel hr0.ne',
        Real.rpow_one]
    rw [hsub1, hmu1', hRf'_pow, hRs'_eq, hRf_id]
  have hpush_bd := push_slack_bound hp hRf_nn hRs_pos
  dsimp only at hpush_bd
  rw [← hsup_Y, ← hsup_Y'_eq] at hpush_bd
  have hlog_le : Real.log (1 + Rf ^ dualExp p / Rs ^ dualExp p) ≤
      Real.log (1 + 2 * (k : ℝ) / (1 + (pushCount coins k : ℝ))) := by
    refine Real.log_le_log (by positivity) ?_
    have hRs_pow_pos : 0 < Rs ^ dualExp p := Real.rpow_pos_of_pos hRs_pos _
    have hquot : Rf ^ dualExp p / Rs ^ dualExp p ≤
        (k : ℝ) / (((1 : ℝ) + (pushCount coins k : ℝ)) / 2) :=
      div_le_div₀ (Nat.cast_nonneg k) hRf_le (by positivity) hRs_low
    have h2 : (k : ℝ) / (((1 : ℝ) + (pushCount coins k : ℝ)) / 2) =
        2 * (k : ℝ) / (1 + (pushCount coins k : ℝ)) := by field_simp
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ 1 / p)
  exact hpush_bd.trans hmul

/-- Stepwise reversal slack bound at step `k < T` when `0 < prStepWeight` (`c.2.2 ∈ S`). -/
theorem prStepSlack_rev_le {d N₀ T : ℕ} {hd : N₀ ≤ d} {p : ℝ} (hp : 2 < p)
    (hT : 2 ≤ T) (hN₀ : N₀ = universalN0 p T) (σ : Fin N₀ → Bool)
    (coins : Fin T → Bool × Bool × Fin N₀) (k : ℕ) (hk : k < T)
    (hrev : ((coins ⟨k, hk⟩).1 || (coins ⟨k, hk⟩).2.1) = false)
    (hmem : (coins ⟨k, hk⟩).2.2 ∈
      (prPrefixState N₀ p k fun i ↦ coins ⟨i.1, i.2.trans_le hk.le⟩).1) :
    1 - (supportFun p (negCumLoss (prLossSeq d N₀ T hd p σ coins) (k + 2)) -
      supportFun p (negCumLoss (prLossSeq d N₀ T hd p σ coins) (k + 1))) ≤
      (1 + Real.log (1 + (T : ℝ) ^ dualExp p)) / p + 3 / (p * (T : ℝ)) := by
  have hp1 : 1 < p := by linarith
  have hr0 : 0 < dualExp p := (dualExp_holderConjugate hp1).symm.pos
  have hinv := prState_invariants (hd := hd) hp hT hN₀ σ coins k hk.le
  obtain ⟨_, _, _, hμ_pos, hμ_le, _, hY_thin, _, _⟩ := hinv
  dsimp only at hμ_pos hμ_le hY_thin
  let sub : Fin k → Bool × Bool × Fin N₀ := fun i ↦ coins ⟨i.1, i.2.trans_le hk.le⟩
  let st := prPrefixState N₀ p k sub
  let μ := st.2
  let c := coins ⟨k, hk⟩
  let Y := negCumLoss (prLossSeq d N₀ T hd p σ coins) (k + 1)
  let Y' := negCumLoss (prLossSeq d N₀ T hd p σ coins) (k + 2)
  have hμ_T : μ ≤ 1 / (p * (T : ℝ)) := by
    refine hμ_le.trans ?_
    have hmT : (k : ℝ) + 1 ≤ (T : ℝ) + 1 := by exact_mod_cast (by omega : k + 1 ≤ T + 1)
    calc ((k : ℝ) + 1) / (p * (T : ℝ) * ((T : ℝ) + 1))
        ≤ ((T : ℝ) + 1) / (p * (T : ℝ) * ((T : ℝ) + 1)) := by gcongr
      _ = 1 / (p * (T : ℝ)) := by
          field_simp [(by positivity : p * (T : ℝ) ≠ 0), (by positivity : (T : ℝ) + 1 ≠ 0)]
  have h3μ_T : 3 * μ ≤ 3 / (p * (T : ℝ)) := by
    calc 3 * μ ≤ 3 * (1 / (p * (T : ℝ))) := by linarith
      _ = 3 / (p * (T : ℝ)) := by ring
  have h3μ_lt : 3 * μ < 1 := by
    have : 3 / (p * (T : ℝ)) ≤ 3 / 4 := by
      have : (2 : ℝ) ≤ T := by exact_mod_cast hT
      have : 4 ≤ p * (T : ℝ) := by nlinarith
      exact div_le_div_of_nonneg_left (by positivity) zero_lt_four this
    linarith
  have hY'_eq : Y' = Y - (if σ c.2.2 then (1 : ℝ) else (-1 : ℝ)) • coordVec d N₀ hd c.2.2 := by
    dsimp [Y', Y]
    rw [negCumLoss_succ, prLossSeq_succ]
    simp only [hk, ↓reduceDIte]
    rw [prStepLoss_apply]
    dsimp only [c]
    simp only [hrev, Bool.false_eq_true, hmem, ↓reduceIte]
  let idx : Fin d := ⟨c.2.2.1, c.2.2.2.trans_le hd⟩
  have hY_idx : |Y.ofLp idx| ^ dualExp p = μ ^ dualExp p := by
    rw [hY_thin c.2.2 hmem, abs_mul, abs_of_pos hμ_pos]
    have h1 : |if σ c.2.2 then (1 : ℝ) else (-1 : ℝ)| = 1 := by cases σ c.2.2 <;> norm_num
    rw [h1, one_mul]
  have hY'_idx : |Y'.ofLp idx| ^ dualExp p = (1 - μ) ^ dualExp p := by
    have hval : Y'.ofLp idx = (if σ c.2.2 then (1 : ℝ) else (-1 : ℝ)) * (μ - 1) := by
      rw [hY'_eq, WithLp.ofLp_sub, Pi.sub_apply, hY_thin c.2.2 hmem, PiLp.smul_apply,
        smul_eq_mul, coordVec_ofLp d N₀ hd c.2.2 idx]
      dsimp only [idx]
      simp only [↓reduceIte, mul_one]
      ring
    rw [hval, abs_mul]
    have h1 : |if σ c.2.2 then (1 : ℝ) else (-1 : ℝ)| = 1 := by cases σ c.2.2 <;> norm_num
    rw [h1, one_mul, abs_of_nonpos (by linarith)]
    ring_nf
  have hY'_other : ∀ i : Fin d, i ≠ idx → Y'.ofLp i = Y.ofLp i := by
    intro i hi
    have hne : c.2.2.1 ≠ i.1 := fun h ↦ hi (Fin.ext h.symm)
    rw [hY'_eq, WithLp.ofLp_sub, Pi.sub_apply, PiLp.smul_apply, smul_eq_mul,
      coordVec_ofLp d N₀ hd c.2.2 i]
    simp only [hne, ↓reduceIte, mul_zero, sub_zero]
  have hpow_eq : supportFun p Y' ^ dualExp p =
      supportFun p Y ^ dualExp p + ((1 - μ) ^ dualExp p - μ ^ dualExp p) := by
    have hY_pow : supportFun p Y ^ dualExp p = ∑ i : Fin d, |Y.ofLp i| ^ dualExp p := by
      rw [supportFun_apply, Convex.lpVecNorm_rpow hr0.ne']
    have hY'_pow : supportFun p Y' ^ dualExp p = ∑ i : Fin d, |Y'.ofLp i| ^ dualExp p := by
      rw [supportFun_apply, Convex.lpVecNorm_rpow hr0.ne']
    rw [hY_pow, hY'_pow, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx)]
    have hrest : ∑ i ∈ Finset.univ.erase idx, |Y'.ofLp i| ^ dualExp p =
        ∑ i ∈ Finset.univ.erase idx, |Y.ofLp i| ^ dualExp p :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hY'_other i (Finset.ne_of_mem_erase hi)]
    rw [hrest, hY_idx, hY'_idx]
    ring
  have hR_le_T : supportFun p Y ≤ T := by
    have htri : ∀ m : ℕ, supportFun p (negCumLoss (prLossSeq d N₀ T hd p σ coins) m) ≤
        cumLossNorm p (prLossSeq d N₀ T hd p σ coins) m := fun m ↦ by
      induction m with
      | zero => simp [negCumLoss_zero, cumLossNorm_zero, supportFun_zero hp1]
      | succ j ih =>
        rw [negCumLoss_succ, sub_eq_add_neg, cumLossNorm_succ]
        exact (supportFun_add_le hp1 _ _).trans (by rw [supportFun_neg]; linarith)
    have hunit : ∀ t < T + 1, supportFun p (prLossSeq d N₀ T hd p σ coins t) ≤ 1 := by
      intro t ht
      have hπ₀ : (1 / (1 + (N₀ : ℝ) ^ (1 / p))) = 1 / (1 + (N₀ : ℝ) ^ (1 / p)) := rfl
      exact (prLossSeq_unit_props (hd := hd) hp hT hN₀ hπ₀ σ coins).1 t ht
    have hsum_le : cumLossNorm p (prLossSeq d N₀ T hd p σ coins) (k + 1) ≤ (k + 1 : ℕ) := by
      rw [cumLossNorm_apply]
      calc ∑ t ∈ Finset.range (k + 1), supportFun p (prLossSeq d N₀ T hd p σ coins t)
          ≤ ∑ _t ∈ Finset.range (k + 1), (1 : ℝ) := Finset.sum_le_sum fun t ht ↦
            hunit t ((Finset.mem_range.1 ht).trans_le (by omega))
        _ = ((k + 1 : ℕ) : ℝ) := by simp
    exact (htri (k + 1)).trans (hsum_le.trans (by exact_mod_cast hk))
  have hY'_eq_rpow : supportFun p Y' =
      (supportFun p Y ^ dualExp p + ((1 - μ) ^ dualExp p - μ ^ dualExp p)) ^ (1 / dualExp p) := by
    rw [← hpow_eq, ← Real.rpow_mul (supportFun_nonneg p Y'), mul_one_div_cancel hr0.ne',
      Real.rpow_one]
  have hrev_bd := rev_slack_bound hp (supportFun_nonneg p Y) hR_le_T hμ_pos.le h3μ_lt
  dsimp only at hrev_bd
  rw [← hY'_eq_rpow] at hrev_bd
  dsimp only [μ] at h3μ_T
  linarith [hrev_bd, h3μ_T]

end PushReverseInvariants

end Papers.arxiv_2610_36097
