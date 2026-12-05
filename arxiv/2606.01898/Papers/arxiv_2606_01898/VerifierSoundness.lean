module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thierry Coquand, "Auto formalisation of
   Goedel's Second Incompleteness Theorem in Binary Recursive Arithmetic", arXiv:2606.01898,
   https://arxiv.org/abs/2606.01898. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01898.Verifier

/-!
# Soundness of Guard's Proof Verifier `thmT` (Section 4)

This module proves the standard-model soundness of `thmT`: every natural number `n` is mapped by
`eval₁ thmT` to the Gödel code of a genuinely provable formula of BRA. Combined with completeness
(`eval₁_thmT_encDeriv`), this yields the exact range characterization `eval₁_thmT_range_iff`,
certifying that `thmT` neither trivializes provability nor accepts malformed codes (Section 4 of
Coquand, `arXiv:2606.01898`).

## Main results

- `thmT_sound`: for every `n : ℕ`, there exists `A : Formula` with `Provable A` and
  `eval₁ thmT n = encFormula A`.
- `eval₁_thmT_range_iff`: `c` is in the range of `eval₁ thmT` iff `c = encFormula A` for some
  provable formula `A`.
-/

public section

namespace Papers.arxiv_2606_01898

private theorem eval₁_fst_le_self (x : ℕ) : eval₁ fst x ≤ x := by
  cases x with
  | zero => simp only [eval₁_fst_zero, Nat.le_refl]
  | succ _ => exact Nat.le_of_lt (eval₁_fst_lt (Nat.succ_pos _))

private theorem eval₁_snd_le_self (x : ℕ) : eval₁ snd x ≤ x := by
  cases x with
  | zero => simp only [eval₁_snd_zero, Nat.le_refl]
  | succ _ => exact Nat.le_of_lt (eval₁_snd_lt (Nat.succ_pos _))

private theorem mul_ne_zero_iff_both {a b : ℕ} (h : a * b ≠ 0) : a ≠ 0 ∧ b ≠ 0 :=
  ⟨fun ha ↦ h (by rw [ha, Nat.zero_mul]), fun hb ↦ h (by rw [hb, Nat.mul_zero])⟩

private theorem eval₁_isFun₁_eq_one_of_ne_zero {x : ℕ} (h : eval₁ isFun₁ x ≠ 0) :
    eval₁ isFun₁ x = 1 := by
  rw [eval₁_isFun₁_eq] at h ⊢
  by_cases hc : eval₁ isFun x = 1
  · simp only [hc, ↓reduceIte]
  · simp only [hc, ↓reduceIte] at h; exact absurd rfl h

private theorem eval₁_isFun₂_eq_one_of_ne_zero {x : ℕ} (h : eval₁ isFun₂ x ≠ 0) :
    eval₁ isFun₂ x = 1 := by
  rw [eval₁_isFun₂_eq] at h ⊢
  by_cases hc : eval₁ isFun x = 2
  · simp only [hc, ↓reduceIte]
  · simp only [hc, ↓reduceIte] at h; exact absurd rfl h

private theorem eval₁_isTerm_le_one (n : ℕ) : eval₁ isTerm n ≤ 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [eval₁_isTerm_zero]; exact Nat.le_refl 1
    | succ m =>
      have hPayLt : eval₁ snd (m + 1) < m + 1 := eval₁_snd_lt (Nat.succ_pos m)
      have hSndLt : eval₁ snd (eval₁ snd (m + 1)) < m + 1 := by
        have := eval₁_snd_le_self (eval₁ snd (m + 1)); omega
      have h21Lt : eval₁ fst (eval₁ snd (eval₁ snd (m + 1))) < m + 1 := by
        have := eval₁_fst_le_self (eval₁ snd (eval₁ snd (m + 1))); omega
      have h22Lt : eval₁ snd (eval₁ snd (eval₁ snd (m + 1))) < m + 1 := by
        have := eval₁_snd_le_self (eval₁ snd (eval₁ snd (m + 1))); omega
      rw [eval₁_isTerm_succ_unfold]
      split
      · exact Nat.le_refl 1
      · split
        · have hf : eval₁ isFun₁ (eval₁ fst (eval₁ snd (m + 1))) ≤ 1 := by
            rw [eval₁_isFun₁_eq]; split <;> omega
          exact Nat.mul_le_mul hf (ih _ hSndLt)
        · split
          · have hg : eval₁ isFun₂ (eval₁ fst (eval₁ snd (m + 1))) ≤ 1 := by
              rw [eval₁_isFun₂_eq]; split <;> omega
            have hp : eval₁ isPos (eval₁ snd (eval₁ snd (m + 1))) ≤ 1 := by
              rw [eval₁_isPos]; split <;> omega
            exact Nat.mul_le_mul hg (Nat.mul_le_mul hp (Nat.mul_le_mul (ih _ h21Lt) (ih _ h22Lt)))
          · exact Nat.zero_le 1

private theorem eval₁_isTerm_eq_one_of_ne_zero {x : ℕ} (h : eval₁ isTerm x ≠ 0) :
    eval₁ isTerm x = 1 := by
  have := eval₁_isTerm_le_one x; omega

private theorem eval₁_isFormula_le_one (n : ℕ) : eval₁ isFormula n ≤ 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [eval₁_isFormula_zero]; exact Nat.zero_le 1
    | succ m =>
      have hPayLt : eval₁ snd (m + 1) < m + 1 := eval₁_snd_lt (Nat.succ_pos m)
      have h1Lt : eval₁ fst (eval₁ snd (m + 1)) < m + 1 := by
        have := eval₁_fst_le_self (eval₁ snd (m + 1)); omega
      have h2Lt : eval₁ snd (eval₁ snd (m + 1)) < m + 1 := by
        have := eval₁_snd_le_self (eval₁ snd (m + 1)); omega
      rw [eval₁_isFormula_succ_unfold]
      split
      · have hp : eval₁ isPos (eval₁ snd (m + 1)) ≤ 1 := by
          rw [eval₁_isPos]; split <;> omega
        exact Nat.mul_le_mul hp (Nat.mul_le_mul (eval₁_isTerm_le_one _) (eval₁_isTerm_le_one _))
      · split
        · exact ih _ hPayLt
        · split
          · exact Nat.mul_le_mul (ih _ h1Lt) (ih _ h2Lt)
          · exact Nat.zero_le 1

private theorem eval₁_isFormula_eq_one_of_ne_zero {x : ℕ} (h : eval₁ isFormula x ≠ 0) :
    eval₁ isFormula x = 1 := by
  have := eval₁_isFormula_le_one x; omega

/-- Soundness of `thmT` (Section 4): every value enumerated by `thmT` is the Gödel code of a
    genuinely provable formula of BRA. -/
theorem thmT_sound (n : ℕ) : ∃ A : Formula, Provable A ∧ eval₁ thmT n = encFormula A := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact ⟨pTrue, ⟨eqRefl .O⟩, eval₁_thmT_zero⟩
    | succ m =>
      have hPayLt : eval₁ snd (m + 1) < m + 1 := eval₁_snd_lt (Nat.succ_pos m)
      have h1Lt : eval₁ fst (eval₁ snd (m + 1)) < m + 1 := by
        have := eval₁_fst_le_self (eval₁ snd (m + 1)); omega
      have h2Lt : eval₁ snd (eval₁ snd (m + 1)) < m + 1 := by
        have := eval₁_snd_le_self (eval₁ snd (m + 1)); omega
      have h21Lt : eval₁ fst (eval₁ snd (eval₁ snd (m + 1))) < m + 1 := by
        have := eval₁_fst_le_self (eval₁ snd (eval₁ snd (m + 1))); omega
      have h22Lt : eval₁ snd (eval₁ snd (eval₁ snd (m + 1))) < m + 1 := by
        have := eval₁_snd_le_self (eval₁ snd (eval₁ snd (m + 1))); omega
      refine eval₁_thmT_succ_elim (P := fun v ↦ ∃ A : Formula, Provable A ∧ v = encFormula A) m
        ⟨pTrue, ⟨eqRefl .O⟩, rfl⟩
        ⟨.neg (.eq (.ap₁ .s .O) .O), ⟨.ax_succ_nonzero⟩, rfl⟩
        (fun h ↦ ?_) (fun h ↦ ?_) (fun h ↦ ?_) (fun h ↦ ?_) (fun h ↦ ?_) (fun h ↦ ?_)
        (fun h ↦ ?_) (fun h ↦ ?_) (fun h ↦ ?_) (fun h ↦ ?_) (fun h ↦ ?_) (fun h ↦ ?_)
        (fun h ↦ ?_) (fun h ↦ ?_) (fun h ↦ ?_) (fun h ↦ ?_)
      · rcases (eval₁_isTerm_eq_one_iff _).1 (eval₁_isTerm_eq_one_of_ne_zero h) with ⟨t, ht⟩
        exact ⟨.eq (.ap₁ .o t) .O, ⟨.ax_o t⟩, by rw [ht]; rfl⟩
      · rcases (eval₁_isTerm_eq_one_iff _).1 (eval₁_isTerm_eq_one_of_ne_zero h) with ⟨t, ht⟩
        exact ⟨.eq (.ap₁ .u t) t, ⟨.ax_u t⟩, by rw [ht]; rfl⟩
      · have ⟨h1, h2⟩ := mul_ne_zero_iff_both h
        rcases (eval₁_isTerm_eq_one_iff _).1 (eval₁_isTerm_eq_one_of_ne_zero h1) with ⟨a, ha⟩
        rcases (eval₁_isTerm_eq_one_iff _).1 (eval₁_isTerm_eq_one_of_ne_zero h2) with ⟨b, hb⟩
        exact ⟨.eq (.ap₂ .v a b) b, ⟨.ax_v a b⟩, by rw [ha, hb]; rfl⟩
      · have ⟨h1, h23⟩ := mul_ne_zero_iff_both h
        have ⟨h2, h3⟩ := mul_ne_zero_iff_both h23
        rcases (eval₁_isTerm_eq_one_iff _).1 (eval₁_isTerm_eq_one_of_ne_zero h1) with ⟨x, hx⟩
        rcases (eval₁_isTerm_eq_one_iff _).1 (eval₁_isTerm_eq_one_of_ne_zero h2) with ⟨y, hy⟩
        rcases (eval₁_isTerm_eq_one_iff _).1 (eval₁_isTerm_eq_one_of_ne_zero h3) with ⟨z, hz⟩
        exact ⟨.imp (.eq x y) (.imp (.eq x z) (.eq y z)), ⟨.ax_eqTrans x y z⟩,
          by rw [hx, hy, hz]; rfl⟩
      · have ⟨h1, h23⟩ := mul_ne_zero_iff_both h
        have ⟨h2, h3⟩ := mul_ne_zero_iff_both h23
        rcases (eval₁_isFun₁_eq_one_iff _).1 (eval₁_isFun₁_eq_one_of_ne_zero h1) with ⟨f, hf⟩
        rcases (eval₁_isTerm_eq_one_iff _).1 (eval₁_isTerm_eq_one_of_ne_zero h2) with ⟨a, ha⟩
        rcases (eval₁_isTerm_eq_one_iff _).1 (eval₁_isTerm_eq_one_of_ne_zero h3) with ⟨b, hb⟩
        exact ⟨.imp (.eq a b) (.eq (.ap₁ f a) (.ap₁ f b)), ⟨.ax_eqCong₁ f a b⟩,
          by rw [hf, ha, hb]; rfl⟩
      · have ⟨h1, h234⟩ := mul_ne_zero_iff_both h
        have ⟨h2, h34⟩ := mul_ne_zero_iff_both h234
        have ⟨h3, h4⟩ := mul_ne_zero_iff_both h34
        rcases (eval₁_isFun₂_eq_one_iff _).1 (eval₁_isFun₂_eq_one_of_ne_zero h1) with ⟨g, hg⟩
        rcases (eval₁_isTerm_eq_one_iff _).1 (eval₁_isTerm_eq_one_of_ne_zero h2) with ⟨a, ha⟩
        rcases (eval₁_isTerm_eq_one_iff _).1 (eval₁_isTerm_eq_one_of_ne_zero h3) with ⟨b, hb⟩
        rcases (eval₁_isTerm_eq_one_iff _).1 (eval₁_isTerm_eq_one_of_ne_zero h4) with ⟨c, hc⟩
        exact ⟨.imp (.eq a b) (.eq (.ap₂ g a c) (.ap₂ g b c)), ⟨.ax_eqCongL g a b c⟩,
          by rw [hg, ha, hb, hc]; rfl⟩
      · have ⟨h1, h234⟩ := mul_ne_zero_iff_both h
        have ⟨h2, h34⟩ := mul_ne_zero_iff_both h234
        have ⟨h3, h4⟩ := mul_ne_zero_iff_both h34
        rcases (eval₁_isFun₂_eq_one_iff _).1 (eval₁_isFun₂_eq_one_of_ne_zero h1) with ⟨g, hg⟩
        rcases (eval₁_isTerm_eq_one_iff _).1 (eval₁_isTerm_eq_one_of_ne_zero h2) with ⟨a, ha⟩
        rcases (eval₁_isTerm_eq_one_iff _).1 (eval₁_isTerm_eq_one_of_ne_zero h3) with ⟨b, hb⟩
        rcases (eval₁_isTerm_eq_one_iff _).1 (eval₁_isTerm_eq_one_of_ne_zero h4) with ⟨c, hc⟩
        exact ⟨.imp (.eq a b) (.eq (.ap₂ g c a) (.ap₂ g c b)), ⟨.ax_eqCongR g a b c⟩,
          by rw [hg, ha, hb, hc]; rfl⟩
      · have ⟨h1, h234⟩ := mul_ne_zero_iff_both h
        have ⟨h2, h34⟩ := mul_ne_zero_iff_both h234
        have ⟨h3, h4⟩ := mul_ne_zero_iff_both h34
        rcases (eval₁_isFun₂_eq_one_iff _).1 (eval₁_isFun₂_eq_one_of_ne_zero h1) with ⟨g, hg⟩
        rcases (eval₁_isFun₁_eq_one_iff _).1 (eval₁_isFun₁_eq_one_of_ne_zero h2) with ⟨f₁, hf₁⟩
        rcases (eval₁_isFun₁_eq_one_iff _).1 (eval₁_isFun₁_eq_one_of_ne_zero h3) with ⟨f₂, hf₂⟩
        rcases (eval₁_isTerm_eq_one_iff _).1 (eval₁_isTerm_eq_one_of_ne_zero h4) with ⟨t, ht⟩
        exact ⟨.eq (.ap₁ (.C g f₁ f₂) t) (.ap₂ g (.ap₁ f₁ t) (.ap₁ f₂ t)), ⟨.ax_C g f₁ f₂ t⟩,
          by rw [hg, hf₁, hf₂, ht]; rfl⟩
      · have ⟨h1, h234⟩ := mul_ne_zero_iff_both h
        have ⟨h2, h34⟩ := mul_ne_zero_iff_both h234
        have ⟨h3, h4⟩ := mul_ne_zero_iff_both h34
        rcases (eval₁_isFun₁_eq_one_iff _).1 (eval₁_isFun₁_eq_one_of_ne_zero h1) with ⟨f, hf⟩
        rcases (eval₁_isFun₂_eq_one_iff _).1 (eval₁_isFun₂_eq_one_of_ne_zero h2) with ⟨g₁, hg₁⟩
        rcases (eval₁_isFun₂_eq_one_iff _).1 (eval₁_isFun₂_eq_one_of_ne_zero h3) with ⟨g₂, hg₂⟩
        rcases (eval₁_isTerm_eq_one_iff _).1 (eval₁_isTerm_eq_one_of_ne_zero h4) with ⟨x, hx⟩
        exact ⟨.eq (.ap₂ (.R f g₁ g₂) x .O) (.ap₁ f x), ⟨.ax_R_base f g₁ g₂ x⟩,
          by rw [hf, hg₁, hg₂, hx]; rfl⟩
      · have ⟨h1, h2345⟩ := mul_ne_zero_iff_both h
        have ⟨h2, h345⟩ := mul_ne_zero_iff_both h2345
        have ⟨h3, h45⟩ := mul_ne_zero_iff_both h345
        have ⟨h4, h5⟩ := mul_ne_zero_iff_both h45
        rcases (eval₁_isFun₁_eq_one_iff _).1 (eval₁_isFun₁_eq_one_of_ne_zero h1) with ⟨f, hf⟩
        rcases (eval₁_isFun₂_eq_one_iff _).1 (eval₁_isFun₂_eq_one_of_ne_zero h2) with ⟨g₁, hg₁⟩
        rcases (eval₁_isFun₂_eq_one_iff _).1 (eval₁_isFun₂_eq_one_of_ne_zero h3) with ⟨g₂, hg₂⟩
        rcases (eval₁_isTerm_eq_one_iff _).1 (eval₁_isTerm_eq_one_of_ne_zero h4) with ⟨x, hx⟩
        rcases (eval₁_isTerm_eq_one_iff _).1 (eval₁_isTerm_eq_one_of_ne_zero h5) with ⟨k, hk⟩
        exact ⟨.eq (.ap₂ (.R f g₁ g₂) x (.ap₁ .s k))
            (.ap₂ g₁ (.ap₂ g₂ x k) (.ap₂ (.R f g₁ g₂) x k)),
          ⟨.ax_R_step f g₁ g₂ x k⟩, by rw [hf, hg₁, hg₂, hx, hk]; rfl⟩
      · have ⟨h1, h2⟩ := mul_ne_zero_iff_both h
        rcases (eval₁_isFormula_eq_one_iff _).1 (eval₁_isFormula_eq_one_of_ne_zero h1) with ⟨A, hA⟩
        rcases (eval₁_isFormula_eq_one_iff _).1 (eval₁_isFormula_eq_one_of_ne_zero h2) with ⟨B, hB⟩
        exact ⟨.imp A (.imp B A), ⟨.axK A B⟩, by rw [hA, hB]; rfl⟩
      · have ⟨h1, h23⟩ := mul_ne_zero_iff_both h
        have ⟨h2, h3⟩ := mul_ne_zero_iff_both h23
        rcases (eval₁_isFormula_eq_one_iff _).1 (eval₁_isFormula_eq_one_of_ne_zero h1) with ⟨A, hA⟩
        rcases (eval₁_isFormula_eq_one_iff _).1 (eval₁_isFormula_eq_one_of_ne_zero h2) with ⟨B, hB⟩
        rcases (eval₁_isFormula_eq_one_iff _).1 (eval₁_isFormula_eq_one_of_ne_zero h3) with ⟨C, hC⟩
        exact ⟨.imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C)), ⟨.axS A B C⟩,
          by rw [hA, hB, hC]; rfl⟩
      · have ⟨h1, h2⟩ := mul_ne_zero_iff_both h
        rcases (eval₁_isFormula_eq_one_iff _).1 (eval₁_isFormula_eq_one_of_ne_zero h1) with ⟨A, hA⟩
        rcases (eval₁_isFormula_eq_one_iff _).1 (eval₁_isFormula_eq_one_of_ne_zero h2) with ⟨B, hB⟩
        exact ⟨.imp (.imp (.neg A) (.neg B)) (.imp B A), ⟨.axNeg A B⟩, by rw [hA, hB]; rfl⟩
      · have ⟨h1, h2⟩ := mul_ne_zero_iff_both h
        rcases ih (eval₁ fst (eval₁ snd (m + 1))) h1Lt with ⟨Ap, ⟨dAp⟩, hAp⟩
        rcases ih (eval₁ snd (eval₁ snd (m + 1))) h2Lt with ⟨Aq, ⟨dAq⟩, hAq⟩
        rw [hAp] at h1 h2 ⊢
        rw [hAq] at h2
        cases Ap with
        | imp A B =>
          simp only [encFormula_imp, eval₁_fst_pair, eval₁_snd_pair] at h2 ⊢
          have hEqA : encFormula A = encFormula Aq := by
            split at h2
            · assumption
            · exact absurd rfl h2
          have hA : A = Aq := encFormula_injective hEqA
          subst hA
          exact ⟨B, ⟨.mp dAp dAq⟩, rfl⟩
        | eq _ _ =>
          simp only [encFormula_eq, eval₁_fst_pair, tagEq_ne_tagImp, ↓reduceIte] at h1
          exact absurd rfl h1
        | neg _ =>
          simp only [encFormula_neg, eval₁_fst_pair, tagNeg_ne_tagImp, ↓reduceIte] at h1
          exact absurd rfl h1
      · have ⟨hPos, hT⟩ := mul_ne_zero_iff_both h
        have hp1Pos : 0 < eval₁ fst (eval₁ snd (m + 1)) := by
          rw [eval₁_isPos] at hPos; split at hPos <;> omega
        rcases (eval₁_isTerm_eq_one_iff _).1 (eval₁_isTerm_eq_one_of_ne_zero hT) with ⟨t, ht⟩
        rcases ih (eval₁ snd (eval₁ snd (m + 1))) h2Lt with ⟨A, ⟨dA⟩, hA⟩
        refine ⟨substF (eval₁ fst (eval₁ fst (eval₁ snd (m + 1)))) t A, ⟨.ruleInst _ t dA⟩, ?_⟩
        rw [hA, ← eval₂_pair_fst_snd hp1Pos, ht, eval₂_sbf_encFormula, eval₁_fst_pair]
      · have ⟨h1, h23⟩ := mul_ne_zero_iff_both h
        have ⟨h2, h3⟩ := mul_ne_zero_iff_both h23
        rcases ih (eval₁ fst (eval₁ snd (eval₁ snd (m + 1)))) h21Lt with ⟨Ab, ⟨dAb⟩, hAb⟩
        rcases ih (eval₁ snd (eval₁ snd (eval₁ snd (m + 1)))) h22Lt with ⟨As, ⟨dAs⟩, hAs⟩
        rw [hAs] at h1 h2 h3 ⊢
        rw [hAb] at h2
        cases As with
        | imp A B =>
          simp only [encFormula_imp, eval₁_fst_pair, eval₁_snd_pair] at h2 h3 ⊢
          let k := eval₁ fst (eval₁ snd (m + 1))
          have hBaseEq : encFormula (substF k .O A) = encFormula Ab := by
            rw [← eval₂_sbf_encFormula k .O A]
            split at h2
            · assumption
            · exact absurd rfl h2
          have hStepEq : encFormula (substF k (.ap₁ .s (.var k)) A) = encFormula B := by
            rw [← eval₂_sbf_encFormula k (.ap₁ .s (.var k)) A]
            split at h3
            · assumption
            · exact absurd rfl h3
          have hB1 : Ab = substF k .O A := (encFormula_injective hBaseEq).symm
          have hB2 : B = substF k (.ap₁ .s (.var k)) A := (encFormula_injective hStepEq).symm
          subst hB1; subst hB2
          exact ⟨A, ⟨.ruleIndNat k dAb dAs⟩, rfl⟩
        | eq _ _ =>
          simp only [encFormula_eq, eval₁_fst_pair, tagEq_ne_tagImp, ↓reduceIte] at h1
          exact absurd rfl h1
        | neg _ =>
          simp only [encFormula_neg, eval₁_fst_pair, tagNeg_ne_tagImp, ↓reduceIte] at h1
          exact absurd rfl h1

/-- Exact characterization of `thmT`: the image of `eval₁ thmT` equals the set of Gödel codes of
    provable formulas of BRA. -/
theorem eval₁_thmT_range_iff (c : ℕ) :
    (∃ n : ℕ, eval₁ thmT n = c) ↔ ∃ A : Formula, Provable A ∧ encFormula A = c := by
  constructor
  · rintro ⟨n, rfl⟩
    rcases thmT_sound n with ⟨A, hP, hEq⟩
    exact ⟨A, hP, hEq.symm⟩
  · rintro ⟨A, ⟨d⟩, rfl⟩
    exact ⟨encDeriv d, eval₁_thmT_encDeriv d⟩

end Papers.arxiv_2606_01898
