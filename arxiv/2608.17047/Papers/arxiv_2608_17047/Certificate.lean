module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Williamson, "Secret Sharing at
   the Shannon Ceiling", arXiv:2608.17047, https://arxiv.org/abs/2608.17047. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17047.EntropyScheme
public import Papers.arxiv_2608_17047.MatchingSelector
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Entropy Certificate, Averaged Ledger, and Charged-Share Lower Bound

This module formalizes Sections 4 and 6 and Theorem 2 (`thm:charged`) of
Christopher Williamson, *Secret Sharing at the Shannon Ceiling* (`arXiv:2608.17047`).

For `k ≥ 3` and any perfect secret-sharing scheme `sch` realizing `Γ_k`, we define the
`4k`-term entropy certificate `B = H + C` split into its seven parts `H₁, H₂, H₃, H₄`
and `C₁, C₂, C₃`, verify the `k + 1` authorization/non-authorization premises of
Lemma 1 (`lem:dealer`) for every symmetry image `g B` (`g ∈ Sym k`), derive the seven
averaged orbit expansions `(eq:C1)`–`(eq:C3)` and `(eq:H1)`–`(eq:H4)`, prove the full
cancellation `Av(B) = 2[X_0]` (`eq:average-identity`), and deduce Theorem 2
(`thm:charged`):

`∑_{i ∈ ZMod k} (H(X_i) + H(Y_i)) ≥ k (k + 1) H(S)`.

## Main definitions

* `Papers.arxiv_2608_17047.certH1`, `certH2`, `certH3`, `certH4`, `certH`,
  `certC1`, `certC2`, `certC3`, `certC`, `certB`: the `g`-shifted parts of the entropy
  certificate `g B = g H + g C`.

## Main results

* `Papers.arxiv_2608_17047.certB_ge`: `g B ≥ (k + 1) H(S)` for every `g ∈ Sym k`
  (`eq:seed` at `g = 1`, and `eq:all-images`).
* `Papers.arxiv_2608_17047.groupAvg_certB_eq`: `Av(B) = 2 [X_0]`
  (`eq:average-identity`).
* `Papers.arxiv_2608_17047.charged_share_entropy_sum_ge`: **Theorem 2** (`thm:charged`),
  `∑_{i ∈ ZMod k} (H(X_i) + H(Y_i)) ≥ k (k + 1) H(S)`.
* `Papers.arxiv_2608_17047.charged_share_entropy_range_sum_ge`: the `Finset.range k`
  indexed form `∑_{i = 0}^{k - 1} (H(X_i) + H(Y_i)) ≥ k (k + 1) H(S)`.
-/

public section

namespace Papers.arxiv_2608_17047

open Cslib.Crypto.Protocols.SecretSharing

private theorem orbitAvg_eq_of_image {k : ℕ} [NeZero k] (f : Finset (Participant k) → ℝ)
    {A B : Finset (Participant k)} (g₀ : Sym k) (h : A.image g₀.apply = B) :
    orbitAvg k f A = orbitAvg k f B := by
  rw [← h, orbitAvg_image]

section AuthorizationPremises

/-! ### Authorization and non-authorization checks for Section 4 -/

private theorem not_auth_H1_first {k : ℕ} (hk : 3 ≤ k) [NeZero k] :
    ¬ (matchingSelectorAccess k).authorized
      (setXMinus k ∪ {Participant.Y 1} ∪ setR k) := by
  rw [matchingSelectorAccess_authorized_iff]
  rintro ⟨s, hs, hcov⟩
  have hsR : Participant.h s ∈ setR k := by
    simp only [Finset.mem_union, Finset.mem_singleton] at hs
    rcases hs with (hX | hY) | hR
    · exact absurd hX (h_notMem_xRange s)
    · cases hY
    · exact hR
  rw [h_mem_hRange_iff (by omega)] at hsR
  have hcov0 := hcov (-s)
  simp only [neg_add_cancel, Finset.mem_union, Finset.mem_singleton] at hcov0
  rcases hcov0 with ((hY1 | hY2) | hY3) | ((hX1 | hX2) | hX3)
  · exact absurd hY1 (Y_notMem_xRange (-s))
  · have hneg : -s = 1 := Participant.Y.inj hY2
    have hs_eq : s = -1 := by linear_combination -hneg
    have hval : s.val = k - 1 := by
      rw [hs_eq]
      have hk1 : ((k - 1 : ℕ) : ZMod k) = (-1 : ZMod k) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
      rw [← hk1, ZMod.val_natCast_of_lt (by omega)]
    omega
  · exact absurd hY3 (Y_notMem_hRange (-s))
  · rw [X_mem_xRange_iff (by omega), ZMod.val_zero] at hX1
    omega
  · cases hX2
  · exact absurd hX3 (X_notMem_hRange 0)

private theorem auth_H1_first_insert {k : ℕ} (hk : 3 ≤ k) [NeZero k] :
    (matchingSelectorAccess k).authorized
      (insert (Participant.X 0) (setXMinus k ∪ {Participant.Y 1} ∪ setR k)) := by
  rw [matchingSelectorAccess_authorized_iff]
  refine ⟨0, ?_, fun i ↦ Or.inr ?_⟩
  · apply Finset.mem_insert_of_mem
    apply Finset.mem_union_right
    rw [h_mem_hRange_iff (by omega), ZMod.val_zero]
    omega
  · rw [add_zero]
    by_cases hi : i = 0
    · subst hi; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      rw [X_mem_xRange_iff (by omega)]
      have hpos : 0 < i.val := Nat.pos_of_ne_zero fun h0 ↦ hi ((ZMod.val_eq_zero i).mp h0)
      exact ⟨hpos, Nat.le_sub_one_of_lt i.val_lt⟩

private theorem not_auth_H1_second {k : ℕ} (hk : 3 ≤ k) [NeZero k] :
    ¬ (matchingSelectorAccess k).authorized
      (yRange k 0 (k - 2) ∪ setHAll k) := by
  rw [matchingSelectorAccess_authorized_iff]
  rintro ⟨s, _, hcov⟩
  have hcov' := hcov ((k - 1 : ℕ) : ZMod k)
  simp only [Finset.mem_union] at hcov'
  rcases hcov' with (hY1 | hY2) | (hX1 | hX2)
  · rw [Y_mem_yRange_iff (by omega), ZMod.val_natCast_of_lt (by omega)] at hY1
    omega
  · exact absurd hY2 (Y_notMem_hRange _)
  · exact absurd hX1 (X_notMem_yRange _)
  · exact absurd hX2 (X_notMem_hRange _)

private theorem auth_H1_second_insert {k : ℕ} (hk : 3 ≤ k) [NeZero k] :
    (matchingSelectorAccess k).authorized
      (insert (Participant.X 0) (yRange k 0 (k - 2) ∪ setHAll k)) := by
  rw [matchingSelectorAccess_authorized_iff]
  refine ⟨1, ?_, fun i ↦ ?_⟩
  · apply Finset.mem_insert_of_mem
    apply Finset.mem_union_right
    exact h_mem_setHAll 1
  · by_cases hi : i.val ≤ k - 2
    · left
      apply Finset.mem_insert_of_mem
      apply Finset.mem_union_left
      rw [Y_mem_yRange_iff (by omega)]
      exact ⟨Nat.zero_le _, hi⟩
    · right
      have hval : i.val = k - 1 := by
        have := i.val_lt
        omega
      have hi_eq : i + 1 = 0 := by
        rw [← ZMod.natCast_zmod_val i, hval, Nat.cast_sub (by omega), Nat.cast_one,
          ZMod.natCast_self, zero_sub, neg_add_cancel]
      rw [hi_eq]
      exact Finset.mem_insert_self _ _

private theorem not_auth_H3_t {k t : ℕ} (hk : 3 ≤ k) (ht2 : t ≤ k - 2) [NeZero k] :
    ¬ (matchingSelectorAccess k).authorized
      (setXMinus k ∪ {Participant.Y 0} ∪ hRange k 1 t) := by
  rw [matchingSelectorAccess_authorized_iff]
  rintro ⟨s, hs, hcov⟩
  have hsh : Participant.h s ∈ hRange k 1 t := by
    simp only [Finset.mem_union, Finset.mem_singleton] at hs
    rcases hs with (hX | hY) | hh
    · exact absurd hX (h_notMem_xRange s)
    · cases hY
    · exact hh
  rw [h_mem_hRange_iff (by omega)] at hsh
  have hs_ne0 : s ≠ 0 := by
    intro h0
    subst h0
    rw [ZMod.val_zero] at hsh
    omega
  have hcov0 := hcov (-s)
  simp only [neg_add_cancel, Finset.mem_union, Finset.mem_singleton] at hcov0
  rcases hcov0 with ((hY1 | hY2) | hY3) | ((hX1 | hX2) | hX3)
  · exact absurd hY1 (Y_notMem_xRange (-s))
  · exact hs_ne0 (neg_eq_zero.mp (Participant.Y.inj hY2))
  · exact absurd hY3 (Y_notMem_hRange (-s))
  · rw [X_mem_xRange_iff (by omega), ZMod.val_zero] at hX1
    omega
  · cases hX2
  · exact absurd hX3 (X_notMem_hRange 0)

private theorem auth_H3_t_insert_X0 {k t : ℕ} (hk : 3 ≤ k) (ht1 : 1 ≤ t) (ht2 : t ≤ k - 2)
    [NeZero k] :
    (matchingSelectorAccess k).authorized
      (insert (Participant.X 0) (setXMinus k ∪ {Participant.Y 0} ∪ hRange k 1 t)) := by
  rw [matchingSelectorAccess_authorized_iff]
  refine ⟨1, ?_, fun i ↦ Or.inr ?_⟩
  · apply Finset.mem_insert_of_mem
    apply Finset.mem_union_right
    rw [h_mem_hRange_iff (by omega)]
    have h1 : (1 : ZMod k).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)]
    rw [h1]
    exact ⟨le_rfl, ht1⟩
  · by_cases hi : i + 1 = 0
    · rw [hi]; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_union_left
      apply Finset.mem_union_left
      rw [X_mem_xRange_iff (by omega)]
      have hpos : 0 < (i + 1).val := Nat.pos_of_ne_zero fun h0 ↦ hi ((ZMod.val_eq_zero _).mp h0)
      exact ⟨hpos, Nat.le_sub_one_of_lt (i + 1).val_lt⟩

private theorem auth_H3_t_insert_h0 {k t : ℕ} (hk : 3 ≤ k) [NeZero k] :
    (matchingSelectorAccess k).authorized
      (insert (Participant.h 0) (setXMinus k ∪ {Participant.Y 0} ∪ hRange k 1 t)) := by
  rw [matchingSelectorAccess_authorized_iff]
  refine ⟨0, Finset.mem_insert_self _ _, fun i ↦ ?_⟩
  by_cases hi : i = 0
  · subst hi
    left
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union_left
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  · right
    rw [add_zero]
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    rw [X_mem_xRange_iff (by omega)]
    have hpos : 0 < i.val := Nat.pos_of_ne_zero fun h0 ↦ hi ((ZMod.val_eq_zero i).mp h0)
    exact ⟨hpos, Nat.le_sub_one_of_lt i.val_lt⟩

private theorem not_auth_C3 {k : ℕ} (hk : 3 ≤ k) [NeZero k] :
    ¬ (matchingSelectorAccess k).authorized (setXMinus k ∪ {Participant.h 0}) := by
  rw [matchingSelectorAccess_authorized_iff]
  rintro ⟨s, hs, hcov⟩
  have hs0 : s = 0 := by
    simp only [Finset.mem_union, Finset.mem_singleton] at hs
    rcases hs with hX | hh
    · exact absurd hX (h_notMem_xRange s)
    · exact Participant.h.inj hh
  subst hs0
  have hcov0 := hcov 0
  simp only [add_zero, Finset.mem_union, Finset.mem_singleton] at hcov0
  rcases hcov0 with (hY1 | hY2) | (hX1 | hX2)
  · exact absurd hY1 (Y_notMem_xRange 0)
  · cases hY2
  · rw [X_mem_xRange_iff (by omega), ZMod.val_zero] at hX1
    omega
  · cases hX2

private theorem auth_C3_insert_X0 {k : ℕ} (hk : 3 ≤ k) [NeZero k] :
    (matchingSelectorAccess k).authorized
      (insert (Participant.X 0) (setXMinus k ∪ {Participant.h 0})) := by
  rw [matchingSelectorAccess_authorized_iff]
  refine ⟨0, Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_singleton_self _)),
    fun i ↦ Or.inr ?_⟩
  rw [add_zero]
  by_cases hi : i = 0
  · subst hi; exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    apply Finset.mem_union_left
    rw [X_mem_xRange_iff (by omega)]
    have hpos : 0 < i.val := Nat.pos_of_ne_zero fun h0 ↦ hi ((ZMod.val_eq_zero i).mp h0)
    exact ⟨hpos, Nat.le_sub_one_of_lt i.val_lt⟩

private theorem auth_C3_insert_Y0 {k : ℕ} (hk : 3 ≤ k) [NeZero k] :
    (matchingSelectorAccess k).authorized
      (insert (Participant.Y 0) (setXMinus k ∪ {Participant.h 0})) := by
  rw [matchingSelectorAccess_authorized_iff]
  refine ⟨0, Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_singleton_self _)),
    fun i ↦ ?_⟩
  by_cases hi : i = 0
  · subst hi; exact Or.inl (Finset.mem_insert_self _ _)
  · right
    rw [add_zero]
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union_left
    rw [X_mem_xRange_iff (by omega)]
    have hpos : 0 < i.val := Nat.pos_of_ne_zero fun h0 ↦ hi ((ZMod.val_eq_zero i).mp h0)
    exact ⟨hpos, Nat.le_sub_one_of_lt i.val_lt⟩

end AuthorizationPremises

section Certificate

variable {k : ℕ} {Secret : Type*} {Share : Participant k → Type*}
variable [Finite Secret] [∀ a, Finite (Share a)]

/-- Shifted conditional entropy `H(g U | g W)` for `g ∈ Sym k`. -/
noncomputable def shiftedCondEntropy
    (sch : PerfectScheme (matchingSelectorAccess k) Secret Share)
    (g : Sym k) (U W : Finset (Participant k)) : ℝ :=
  sch.condEntropy (U.image g.apply) (W.image g.apply)

/-- Shifted conditional mutual information `I(g U; g V | g W)` for `g ∈ Sym k`. -/
noncomputable def shiftedCondMutualInfo
    (sch : PerfectScheme (matchingSelectorAccess k) Secret Share)
    (g : Sym k) (U V W : Finset (Participant k)) : ℝ :=
  sch.condMutualInfo (U.image g.apply) (V.image g.apply) (W.image g.apply)

private theorem shiftedCondEntropy_ge_of_dealer
    (sch : PerfectScheme (matchingSelectorAccess k) Secret Share) (g : Sym k)
    {W : Finset (Participant k)} {a : Participant k}
    (hW : ¬ (matchingSelectorAccess k).authorized W)
    (hWa : (matchingSelectorAccess k).authorized (insert a W)) :
    sch.secretEntropy ≤ shiftedCondEntropy sch g {a} W := by
  unfold shiftedCondEntropy
  rw [Finset.image_singleton]
  refine sch.dealer_condEntropy_ge ?_ ?_
  · rwa [Sym.authorized_image_iff]
  · rw [← Finset.image_insert, Sym.authorized_image_iff]
    exact hWa

private theorem shiftedCondMutualInfo_ge_of_dealer
    (sch : PerfectScheme (matchingSelectorAccess k) Secret Share) (g : Sym k)
    {W : Finset (Participant k)} {a b : Participant k}
    (hW : ¬ (matchingSelectorAccess k).authorized W)
    (hWa : (matchingSelectorAccess k).authorized (insert a W))
    (hWb : (matchingSelectorAccess k).authorized (insert b W)) :
    sch.secretEntropy ≤ shiftedCondMutualInfo sch g {a} {b} W := by
  unfold shiftedCondMutualInfo
  rw [Finset.image_singleton, Finset.image_singleton]
  refine sch.dealer_condMutualInfo_ge ?_ ?_ ?_
  · rwa [Sym.authorized_image_iff]
  · rw [← Finset.image_insert, Sym.authorized_image_iff]
    exact hWa
  · rw [← Finset.image_insert, Sym.authorized_image_iff]
    exact hWb

/-- First part `g H₁` of the certificate `g H`:
`H(g X_0 | g(X⁻ Y_1 R)) + H(g X_0 | g(Y_{0:k-2} h))`. -/
noncomputable def certH1 (sch : PerfectScheme (matchingSelectorAccess k) Secret Share)
    (g : Sym k) : ℝ :=
  shiftedCondEntropy sch g {.X 0} (setXMinus k ∪ {.Y 1} ∪ setR k) +
    shiftedCondEntropy sch g {.X 0} (yRange k 0 (k - 2) ∪ setHAll k)

/-- Second part `g H₂` of the certificate `g H`:
`I(g X_0; g h_0 | g X⁻) + I(g X_0; g h_0 | g Y⁻)`. -/
noncomputable def certH2 (sch : PerfectScheme (matchingSelectorAccess k) Secret Share)
    (g : Sym k) : ℝ :=
  shiftedCondMutualInfo sch g {.X 0} {.h 0} (setXMinus k) +
    shiftedCondMutualInfo sch g {.X 0} {.h 0} (setYMinus k)

/-- Single summand `g H_{3,t}` of `g H₃` for `1 ≤ t ≤ k - 2`. -/
noncomputable def certH3Term (sch : PerfectScheme (matchingSelectorAccess k) Secret Share)
    (g : Sym k) (t : ℕ) : ℝ :=
  shiftedCondMutualInfo sch g {.X 0} {.h 0} (setXMinus k ∪ {.Y 0} ∪ hRange k 1 t) +
    shiftedCondMutualInfo sch g {.X 0} {.h 0} (setYMinus k ∪ hRange k 1 t)

/-- Third part `g H₃ = ∑_{t=1}^{k-2} g H_{3,t}` of the certificate `g H`. -/
noncomputable def certH3 (sch : PerfectScheme (matchingSelectorAccess k) Secret Share)
    (g : Sym k) : ℝ :=
  ∑ t ∈ Finset.Icc 1 (k - 2), certH3Term sch g t

/-- Fourth part `g H₄ = I(g X_0; g h_0 | g(Y⁻ h_{1:k-1}))` of the certificate `g H`. -/
noncomputable def certH4 (sch : PerfectScheme (matchingSelectorAccess k) Secret Share)
    (g : Sym k) : ℝ :=
  shiftedCondMutualInfo sch g {.X 0} {.h 0} (setYMinus k ∪ hRange k 1 (k - 1))

/-- The `H`-part `g H = g H₁ + g H₂ + g H₃ + g H₄` of the certificate `(eq:H)`. -/
noncomputable def certH (sch : PerfectScheme (matchingSelectorAccess k) Secret Share)
    (g : Sym k) : ℝ :=
  certH1 sch g + certH2 sch g + certH3 sch g + certH4 sch g

/-- First part `g C₁ = ∑_{j=1}^{k-1} I(g X_0; g X_j | g X_{j+1:k-1})` of `g C`. -/
noncomputable def certC1 (sch : PerfectScheme (matchingSelectorAccess k) Secret Share)
    (g : Sym k) : ℝ :=
  ∑ j ∈ Finset.Icc 1 (k - 1),
    shiftedCondMutualInfo sch g {.X 0} {.X (j : ZMod k)} (xRange k (j + 1) (k - 1))

/-- Second part `g C₂ = ∑_{j=0}^{k-2} I(g X_0; g Y_0 | g X_{1:j})` of `g C`. -/
noncomputable def certC2 (sch : PerfectScheme (matchingSelectorAccess k) Secret Share)
    (g : Sym k) : ℝ :=
  ∑ j ∈ Finset.range (k - 1),
    shiftedCondMutualInfo sch g {.X 0} {.Y 0} (xRange k 1 j)

/-- Third part `g C₃ = I(g X_0; g Y_0 | g(X⁻ h_0))` of `g C`. -/
noncomputable def certC3 (sch : PerfectScheme (matchingSelectorAccess k) Secret Share)
    (g : Sym k) : ℝ :=
  shiftedCondMutualInfo sch g {.X 0} {.Y 0} (setXMinus k ∪ {.h 0})

/-- The `C`-part `g C = g C₁ + g C₂ + g C₃` of the certificate `(eq:C)`. -/
noncomputable def certC (sch : PerfectScheme (matchingSelectorAccess k) Secret Share)
    (g : Sym k) : ℝ :=
  certC1 sch g + certC2 sch g + certC3 sch g

/-- The full `g`-shifted `4k`-term entropy certificate `g B = g H + g C`. -/
noncomputable def certB (sch : PerfectScheme (matchingSelectorAccess k) Secret Share)
    (g : Sym k) : ℝ :=
  certH sch g + certC sch g

/-- Lower bound `(eq:seed)` and `(eq:all-images)`: for every symmetry `g ∈ Sym k`,
`g B ≥ (k + 1) H(S)`. -/
theorem certB_ge (hk : 3 ≤ k) [NeZero k]
    (sch : PerfectScheme (matchingSelectorAccess k) Secret Share) (g : Sym k) :
    ((k : ℝ) + 1) * sch.secretEntropy ≤ certB sch g := by
  have hH1 : 2 * sch.secretEntropy ≤ certH1 sch g := by
    have h1 := shiftedCondEntropy_ge_of_dealer sch g
      (not_auth_H1_first hk) (auth_H1_first_insert hk)
    have h2 := shiftedCondEntropy_ge_of_dealer sch g
      (not_auth_H1_second hk) (auth_H1_second_insert hk)
    unfold certH1
    linarith
  have hH2 : 0 ≤ certH2 sch g :=
    add_nonneg (sch.condMutualInfo_nonneg _ _ _) (sch.condMutualInfo_nonneg _ _ _)
  have hH3 : ((k : ℝ) - 2) * sch.secretEntropy ≤ certH3 sch g := by
    have hterm : ∀ t ∈ Finset.Icc 1 (k - 2), sch.secretEntropy ≤ certH3Term sch g t := by
      intro t ht
      rw [Finset.mem_Icc] at ht
      have h1 := shiftedCondMutualInfo_ge_of_dealer sch g
        (not_auth_H3_t hk ht.2) (auth_H3_t_insert_X0 hk ht.1 ht.2) (auth_H3_t_insert_h0 hk)
      have h2 := sch.condMutualInfo_nonneg
        (({Participant.X 0} : Finset (Participant k)).image g.apply)
        (({Participant.h 0} : Finset (Participant k)).image g.apply)
        ((setYMinus k ∪ hRange k 1 t).image g.apply)
      unfold certH3Term shiftedCondMutualInfo at h1 ⊢
      linarith
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum
    have hcard : ((k - 2 + 1 - 1 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      have : k - 2 + 1 - 1 = k - 2 := by omega
      rw [this, Nat.cast_sub (by omega), Nat.cast_ofNat]
    rwa [hcard] at hsum
  have hH4 : 0 ≤ certH4 sch g := sch.condMutualInfo_nonneg _ _ _
  have hC1 : 0 ≤ certC1 sch g := Finset.sum_nonneg fun _ _ ↦ sch.condMutualInfo_nonneg _ _ _
  have hC2 : 0 ≤ certC2 sch g := Finset.sum_nonneg fun _ _ ↦ sch.condMutualInfo_nonneg _ _ _
  have hC3 : sch.secretEntropy ≤ certC3 sch g :=
    shiftedCondMutualInfo_ge_of_dealer sch g
      (not_auth_C3 hk) (auth_C3_insert_X0 hk) (auth_C3_insert_Y0 hk)
  unfold certB certH certC
  linarith

/-! ### Orbit-average expansions for Section 6 (`eq:C1`–`eq:C3`, `eq:H1`–`eq:H4`) -/

private theorem groupAvg_shiftedCondEntropy [NeZero k]
    (sch : PerfectScheme (matchingSelectorAccess k) Secret Share)
    (U W : Finset (Participant k)) :
    groupAvg k (fun g ↦ shiftedCondEntropy sch g U W) =
      orbitAvg k sch.coalitionEntropy (U ∪ W) - orbitAvg k sch.coalitionEntropy W := by
  have hpoint (g : Sym k) :
      shiftedCondEntropy sch g U W =
        sch.coalitionEntropy ((U ∪ W).image g.apply) - sch.coalitionEntropy (W.image g.apply) := by
    unfold shiftedCondEntropy
    rw [sch.condEntropy_eq_sub, Finset.image_union]
  simp_rw [hpoint]
  rw [groupAvg_sub, ← orbitAvg_eq_groupAvg, ← orbitAvg_eq_groupAvg]

private theorem groupAvg_shiftedCondMutualInfo [NeZero k]
    (sch : PerfectScheme (matchingSelectorAccess k) Secret Share)
    (U V W : Finset (Participant k)) :
    groupAvg k (fun g ↦ shiftedCondMutualInfo sch g U V W) =
      orbitAvg k sch.coalitionEntropy (U ∪ W) + orbitAvg k sch.coalitionEntropy (V ∪ W) -
        orbitAvg k sch.coalitionEntropy W - orbitAvg k sch.coalitionEntropy (U ∪ V ∪ W) := by
  have hpoint (g : Sym k) :
      shiftedCondMutualInfo sch g U V W =
        sch.coalitionEntropy ((U ∪ W).image g.apply) +
          sch.coalitionEntropy ((V ∪ W).image g.apply) -
          sch.coalitionEntropy (W.image g.apply) -
          sch.coalitionEntropy ((U ∪ V ∪ W).image g.apply) := by
    unfold shiftedCondMutualInfo
    rw [sch.condMutualInfo_eq_four, Finset.image_union, Finset.image_union, Finset.image_union,
      Finset.image_union]
  simp_rw [hpoint]
  rw [groupAvg_sub, groupAvg_sub, groupAvg_add,
    ← orbitAvg_eq_groupAvg, ← orbitAvg_eq_groupAvg, ← orbitAvg_eq_groupAvg, ← orbitAvg_eq_groupAvg]

private theorem union_X0_XMinus :
    ({Participant.X 0} : Finset (Participant k)) ∪ setXMinus k = setXAll k := by
  rw [Finset.singleton_union]
  simpa only [Nat.cast_zero] using insert_X_xRange (k := k) (a := 0) (b := k - 1) (Nat.zero_le _)

private theorem union_h0_hRange (a : ℕ) :
    ({Participant.h 0} : Finset (Participant k)) ∪ hRange k 1 a = hRange k 0 a := by
  rw [Finset.singleton_union]
  simpa only [Nat.cast_zero] using insert_h_hRange (k := k) (a := 0) (b := a) (by omega)

private theorem image_XMinus_eq_P (hk : 3 ≤ k) (q : ZMod k) :
    (setXMinus k).image (Sym.D .pos (-1) q).apply = setP k := by
  have h : k - 1 = (k - 2) + 1 := by omega
  change (xRange k 1 (k - 1)).image (Sym.D .pos (-1) q).apply = xRange k 0 (k - 2)
  rw [h]
  exact image_D_pos_negOne_xRange (a := 0) (b := k - 2) q

/-- Averaged expansion `(eq:C1)`: `Av(C₁) = [X_0] + [P] - [X]`. -/
theorem groupAvg_certC1 (hk : 3 ≤ k) [NeZero k]
    (sch : PerfectScheme (matchingSelectorAccess k) Secret Share) :
    groupAvg k (certC1 sch) =
      orbitAvg k sch.coalitionEntropy {.X 0} +
        orbitAvg k sch.coalitionEntropy (setP k) -
        orbitAvg k sch.coalitionEntropy (setXAll k) := by
  have havg : groupAvg k (certC1 sch) =
      ∑ j ∈ Finset.Icc 1 (k - 1),
        ((orbitAvg k sch.coalitionEntropy ({.X 0} ∪ xRange k (j + 1) (k - 1)) -
            orbitAvg k sch.coalitionEntropy (xRange k (j + 1) (k - 1))) -
         (orbitAvg k sch.coalitionEntropy ({.X 0} ∪ xRange k j (k - 1)) -
            orbitAvg k sch.coalitionEntropy (xRange k j (k - 1)))) := by
    unfold certC1
    rw [groupAvg_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [groupAvg_shiftedCondMutualInfo]
    have hstep : ({Participant.X (j : ZMod k)} : Finset (Participant k)) ∪
        xRange k (j + 1) (k - 1) = xRange k j (k - 1) := by
      rw [Finset.singleton_union]
      exact insert_X_xRange (by omega)
    have hstep2 : ({Participant.X 0} : Finset (Participant k)) ∪
        {Participant.X (j : ZMod k)} ∪ xRange k (j + 1) (k - 1) =
        {Participant.X 0} ∪ xRange k j (k - 1) := by
      rw [Finset.union_assoc, hstep]
    rw [hstep, hstep2]
    ring
  rw [havg]
  let F : ℕ → ℝ := fun j ↦
    orbitAvg k sch.coalitionEntropy ({.X 0} ∪ xRange k j (k - 1)) -
      orbitAvg k sch.coalitionEntropy (xRange k j (k - 1))
  have hIcc : Finset.Icc 1 (k - 1) = (Finset.range (k - 1)).image (· + 1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hj; exact ⟨j - 1, by omega, by omega⟩
    · rintro ⟨m, hm, rfl⟩; omega
  have htele : ∑ j ∈ Finset.Icc 1 (k - 1), (F (j + 1) - F j) = F k - F 1 := by
    rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
    have hsub := Finset.sum_range_sub (fun m ↦ F (m + 1)) (k - 1)
    have hk1 : k - 1 + 1 = k := by omega
    simpa only [hk1, zero_add] using hsub
  change ∑ j ∈ Finset.Icc 1 (k - 1), (F (j + 1) - F j) = _
  rw [htele]
  dsimp only [F]
  have hempty : xRange k k (k - 1) = ∅ := xRange_empty_of_gt (by omega)
  have hbr0 : orbitAvg k sch.coalitionEntropy ∅ = 0 := by
    rw [orbitAvg_empty, sch.coalitionEntropy_empty]
  have hXall : ({Participant.X 0} : Finset (Participant k)) ∪ setXMinus k = setXAll k :=
    union_X0_XMinus
  have hXP : orbitAvg k sch.coalitionEntropy (setXMinus k) =
      orbitAvg k sch.coalitionEntropy (setP k) :=
    orbitAvg_eq_of_image sch.coalitionEntropy (Sym.D .pos (-1) (-1)) (image_XMinus_eq_P hk (-1))
  rw [hempty, Finset.union_empty, hbr0, hXall, hXP]
  ring

/-- Averaged expansion `(eq:C2)`: `Av(C₂) = [X_0] + [P] - [P Y_0]`. -/
theorem groupAvg_certC2 (hk : 3 ≤ k) [NeZero k]
    (sch : PerfectScheme (matchingSelectorAccess k) Secret Share) :
    groupAvg k (certC2 sch) =
      orbitAvg k sch.coalitionEntropy {.X 0} +
        orbitAvg k sch.coalitionEntropy (setP k) -
        orbitAvg k sch.coalitionEntropy (setP k ∪ {.Y 0}) := by
  have havg : groupAvg k (certC2 sch) =
      (∑ j ∈ Finset.range (k - 1),
        (orbitAvg k sch.coalitionEntropy (xRange k 1 (j + 1)) -
          orbitAvg k sch.coalitionEntropy (xRange k 1 j))) +
        ∑ j ∈ Finset.range (k - 1),
          (orbitAvg k sch.coalitionEntropy ({.Y 0} ∪ xRange k 1 j) -
            orbitAvg k sch.coalitionEntropy ({.Y 0} ∪ xRange k 1 (j + 1))) := by
    unfold certC2
    rw [groupAvg_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [groupAvg_shiftedCondMutualInfo]
    have hX0A : ({Participant.X 0} : Finset (Participant k)) ∪ xRange k 1 j = xRange k 0 j := by
      rw [Finset.singleton_union]
      simpa only [Nat.cast_zero] using insert_X_xRange (k := k) (a := 0) (b := j) (by omega)
    have hsym1 : orbitAvg k sch.coalitionEntropy (xRange k 0 j) =
        orbitAvg k sch.coalitionEntropy (xRange k 1 (j + 1)) :=
      orbitAvg_eq_of_image sch.coalitionEntropy (Sym.D .pos 1 1)
        (image_D_pos_one_xRange (a := 0) (b := j) 1)
    have hsym2 :
        orbitAvg k sch.coalitionEntropy ({.X 0} ∪ {.Y 0} ∪ xRange k 1 j) =
          orbitAvg k sch.coalitionEntropy ({.Y 0} ∪ xRange k 1 (j + 1)) := by
      have hset : ({Participant.X 0} : Finset (Participant k)) ∪ {.Y 0} ∪ xRange k 1 j =
          {.Y 0} ∪ xRange k 0 j := by
        rw [← hX0A]
        ext x; simp only [Finset.mem_union]; tauto
      rw [hset]
      refine orbitAvg_eq_of_image sch.coalitionEntropy (Sym.D .pos 1 0) ?_
      rw [Finset.image_union, Finset.image_singleton, Sym.apply_D_Y, mul_zero, add_zero,
        image_D_pos_one_xRange (a := 0) (b := j) 0]
    rw [hX0A, hsym1, hsym2]
    ring
  rw [havg, Finset.sum_range_sub (fun j ↦ orbitAvg k sch.coalitionEntropy (xRange k 1 j)),
    Finset.sum_range_sub' (fun j ↦ orbitAvg k sch.coalitionEntropy ({.Y 0} ∪ xRange k 1 j))]
  have hA0 : xRange k 1 0 = ∅ := xRange_empty_of_gt (by omega)
  have hbr0 : orbitAvg k sch.coalitionEntropy ∅ = 0 := by
    rw [orbitAvg_empty, sch.coalitionEntropy_empty]
  have hXP : orbitAvg k sch.coalitionEntropy (setXMinus k) =
      orbitAvg k sch.coalitionEntropy (setP k) :=
    orbitAvg_eq_of_image sch.coalitionEntropy (Sym.D .pos (-1) (-1)) (image_XMinus_eq_P hk (-1))
  have hYX : orbitAvg k sch.coalitionEntropy {.Y 0} = orbitAvg k sch.coalitionEntropy {.X 0} :=
    orbitAvg_eq_of_image sch.coalitionEntropy (Sym.W .pos 0 0) (by simp)
  have hXYP : orbitAvg k sch.coalitionEntropy ({.Y 0} ∪ setXMinus k) =
      orbitAvg k sch.coalitionEntropy (setP k ∪ {.Y 0}) := by
    refine orbitAvg_eq_of_image sch.coalitionEntropy (Sym.D .pos (-1) 0) ?_
    rw [Finset.image_union, Finset.image_singleton, Sym.apply_D_Y, mul_zero, add_zero,
      image_XMinus_eq_P hk 0, Finset.union_comm]
  rw [hA0, Finset.union_empty, hbr0, hXP, hYX, hXYP]
  ring

/-- Averaged expansion `(eq:C3)`:
`Av(C₃) = -[P h_0] + [X h_0] + [X⁻ Y_0 h_0] - [X Y_0 h_0]`. -/
theorem groupAvg_certC3 (hk : 3 ≤ k) [NeZero k]
    (sch : PerfectScheme (matchingSelectorAccess k) Secret Share) :
    groupAvg k (certC3 sch) =
      -orbitAvg k sch.coalitionEntropy (setP k ∪ {.h 0}) +
        orbitAvg k sch.coalitionEntropy (setXAll k ∪ {.h 0}) +
        orbitAvg k sch.coalitionEntropy (setXMinus k ∪ {.Y 0} ∪ {.h 0}) -
        orbitAvg k sch.coalitionEntropy (setXAll k ∪ {.Y 0} ∪ {.h 0}) := by
  unfold certC3
  rw [groupAvg_shiftedCondMutualInfo]
  have h1 : ({Participant.X 0} : Finset (Participant k)) ∪ (setXMinus k ∪ {.h 0}) =
      setXAll k ∪ {.h 0} := by
    rw [← Finset.union_assoc, union_X0_XMinus]
  have h2 : ({Participant.Y 0} : Finset (Participant k)) ∪ (setXMinus k ∪ {.h 0}) =
      setXMinus k ∪ {.Y 0} ∪ {.h 0} := by
    rw [← Finset.union_assoc, Finset.union_comm {.Y 0} (setXMinus k)]
  have h3 : ({Participant.X 0} : Finset (Participant k)) ∪ {.Y 0} ∪ (setXMinus k ∪ {.h 0}) =
      setXAll k ∪ {.Y 0} ∪ {.h 0} := by
    calc ({Participant.X 0} : Finset (Participant k)) ∪ {.Y 0} ∪ (setXMinus k ∪ {.h 0})
      _ = (({Participant.X 0} ∪ setXMinus k) ∪ {.Y 0}) ∪ {.h 0} := by
        ext x; simp only [Finset.mem_union]; tauto
      _ = setXAll k ∪ {.Y 0} ∪ {.h 0} := by rw [union_X0_XMinus]
  have h4 : orbitAvg k sch.coalitionEntropy (setXMinus k ∪ {.h 0}) =
      orbitAvg k sch.coalitionEntropy (setP k ∪ {.h 0}) := by
    refine orbitAvg_eq_of_image sch.coalitionEntropy (Sym.D .pos (-1) (-1)) ?_
    rw [Finset.image_union, image_XMinus_eq_P hk (-1), Finset.image_singleton]
    simp [Sym.apply_D_h]
  rw [h1, h2, h3, h4]
  ring

/-- Averaged expansion `(eq:H1)`:
`Av(H₁) = -[P Y_0 R] + [X Y_0 R] - [P h] + [P Y_0 h]`. -/
theorem groupAvg_certH1 (hk : 3 ≤ k) [NeZero k]
    (sch : PerfectScheme (matchingSelectorAccess k) Secret Share) :
    groupAvg k (certH1 sch) =
      -orbitAvg k sch.coalitionEntropy (setP k ∪ {.Y 0} ∪ setR k) +
        orbitAvg k sch.coalitionEntropy (setXAll k ∪ {.Y 0} ∪ setR k) -
        orbitAvg k sch.coalitionEntropy (setP k ∪ setHAll k) +
        orbitAvg k sch.coalitionEntropy (setP k ∪ {.Y 0} ∪ setHAll k) := by
  unfold certH1
  rw [groupAvg_add, groupAvg_shiftedCondEntropy, groupAvg_shiftedCondEntropy]
  have h1 : ({Participant.X 0} : Finset (Participant k)) ∪ (setXMinus k ∪ {.Y 1} ∪ setR k) =
      setXAll k ∪ {.Y 1} ∪ setR k := by
    rw [← Finset.union_assoc, ← Finset.union_assoc, union_X0_XMinus]
  have hs1 : orbitAvg k sch.coalitionEntropy (setXAll k ∪ {.Y 1} ∪ setR k) =
      orbitAvg k sch.coalitionEntropy (setXAll k ∪ {.Y 0} ∪ setR k) := by
    refine orbitAvg_eq_of_image sch.coalitionEntropy (Sym.D .pos (-1) (-1)) ?_
    rw [Finset.image_union, Finset.image_union, image_D_setXAll, Finset.image_singleton,
      Sym.apply_D_Y, Sign.toZMod_pos, one_mul, add_neg_cancel, image_D_pos_diag_hRange]
  have hs2 : orbitAvg k sch.coalitionEntropy (setXMinus k ∪ {.Y 1} ∪ setR k) =
      orbitAvg k sch.coalitionEntropy (setP k ∪ {.Y 0} ∪ setR k) := by
    refine orbitAvg_eq_of_image sch.coalitionEntropy (Sym.D .pos (-1) (-1)) ?_
    rw [Finset.image_union, Finset.image_union, image_XMinus_eq_P hk (-1), Finset.image_singleton,
      Sym.apply_D_Y, Sign.toZMod_pos, one_mul, add_neg_cancel, image_D_pos_diag_hRange]
  have hs3 : orbitAvg k sch.coalitionEntropy ({.X 0} ∪ (yRange k 0 (k - 2) ∪ setHAll k)) =
      orbitAvg k sch.coalitionEntropy (setP k ∪ {.Y 0} ∪ setHAll k) := by
    refine orbitAvg_eq_of_image sch.coalitionEntropy (Sym.W .pos 0 0) ?_
    rw [Finset.image_union, Finset.image_union, Finset.image_singleton, Sym.apply_W_X, mul_zero,
      add_zero, image_W_pos_zero_zero_yRange, image_W_setHAll]
    rw [← Finset.union_assoc, Finset.union_comm {.Y 0} (setP k)]
  have hs4 : orbitAvg k sch.coalitionEntropy (yRange k 0 (k - 2) ∪ setHAll k) =
      orbitAvg k sch.coalitionEntropy (setP k ∪ setHAll k) := by
    refine orbitAvg_eq_of_image sch.coalitionEntropy (Sym.W .pos 0 0) ?_
    rw [Finset.image_union, image_W_pos_zero_zero_yRange, image_W_setHAll]
  rw [h1, hs1, hs2, hs3, hs4]
  ring

/-- Averaged expansion `(eq:H2)`:
`Av(H₂) = -2[P] + [X] + [P Y_0] + 2[P h_0] - [X h_0] - [X⁻ Y_0 h_0]`. -/
theorem groupAvg_certH2 (hk : 3 ≤ k) [NeZero k]
    (sch : PerfectScheme (matchingSelectorAccess k) Secret Share) :
    groupAvg k (certH2 sch) =
      -2 * orbitAvg k sch.coalitionEntropy (setP k) +
        orbitAvg k sch.coalitionEntropy (setXAll k) +
        orbitAvg k sch.coalitionEntropy (setP k ∪ {.Y 0}) +
        2 * orbitAvg k sch.coalitionEntropy (setP k ∪ {.h 0}) -
        orbitAvg k sch.coalitionEntropy (setXAll k ∪ {.h 0}) -
        orbitAvg k sch.coalitionEntropy (setXMinus k ∪ {.Y 0} ∪ {.h 0}) := by
  unfold certH2
  rw [groupAvg_add, groupAvg_shiftedCondMutualInfo, groupAvg_shiftedCondMutualInfo]
  have hXall : ({Participant.X 0} : Finset (Participant k)) ∪ setXMinus k = setXAll k :=
    union_X0_XMinus
  have hXallh : ({Participant.X 0} : Finset (Participant k)) ∪ {.h 0} ∪ setXMinus k =
      setXAll k ∪ {.h 0} := by
    calc ({Participant.X 0} : Finset (Participant k)) ∪ {.h 0} ∪ setXMinus k
      _ = ({Participant.X 0} ∪ setXMinus k) ∪ {.h 0} := by
        ext x; simp only [Finset.mem_union]; tauto
      _ = setXAll k ∪ {.h 0} := by rw [hXall]
  have hs1 : orbitAvg k sch.coalitionEntropy (setXMinus k) =
      orbitAvg k sch.coalitionEntropy (setP k) :=
    orbitAvg_eq_of_image sch.coalitionEntropy (Sym.D .pos (-1) (-1)) (image_XMinus_eq_P hk (-1))
  have hs2 : orbitAvg k sch.coalitionEntropy ({.h 0} ∪ setXMinus k) =
      orbitAvg k sch.coalitionEntropy (setP k ∪ {.h 0}) := by
    refine orbitAvg_eq_of_image sch.coalitionEntropy (Sym.D .pos (-1) (-1)) ?_
    rw [Finset.image_union, Finset.image_singleton, image_XMinus_eq_P hk (-1), Finset.union_comm]
    simp [Sym.apply_D_h]
  have hs3 : orbitAvg k sch.coalitionEntropy (setYMinus k) =
      orbitAvg k sch.coalitionEntropy (setP k) :=
    orbitAvg_eq_of_image sch.coalitionEntropy (Sym.W .neg (-1) (-1))
      (image_W_neg_negOne_YMinus (by omega) (-1))
  have hs4 : orbitAvg k sch.coalitionEntropy ({.h 0} ∪ setYMinus k) =
      orbitAvg k sch.coalitionEntropy (setP k ∪ {.h 0}) := by
    refine orbitAvg_eq_of_image sch.coalitionEntropy (Sym.W .neg (-1) (-1)) ?_
    rw [Finset.image_union, Finset.image_singleton, image_W_neg_negOne_YMinus (by omega) (-1),
      Finset.union_comm]
    simp [Sym.apply_W_h]
  have hs5 : orbitAvg k sch.coalitionEntropy ({.X 0} ∪ setYMinus k) =
      orbitAvg k sch.coalitionEntropy (setP k ∪ {.Y 0}) := by
    refine orbitAvg_eq_of_image sch.coalitionEntropy (Sym.W .pos 0 (-1)) ?_
    rw [Finset.image_union, Finset.image_singleton, Sym.apply_W_X, mul_zero, add_zero,
      image_W_pos_zero_negOne_YMinus (by omega), Finset.union_comm]
  have hs6 : orbitAvg k sch.coalitionEntropy ({.X 0} ∪ {.h 0} ∪ setYMinus k) =
      orbitAvg k sch.coalitionEntropy (setXMinus k ∪ {.Y 0} ∪ {.h 0}) := by
    refine orbitAvg_eq_of_image sch.coalitionEntropy (Sym.W .pos 0 0) ?_
    rw [Finset.image_union, Finset.image_union, Finset.image_singleton, Finset.image_singleton,
      Sym.apply_W_X, Sym.apply_W_h, mul_zero, add_zero, neg_zero, sub_zero, add_zero,
      image_W_pos_zero_zero_yRange]
    ext x; simp only [Finset.mem_union]; tauto
  rw [hXall, hXallh, hs1, hs2, hs3, hs4, hs5, hs6]
  ring

/-- Averaged expansion of a single summand `H_{3,t}` for `1 ≤ t ≤ k - 2`:
`Av(H_{3,t}) = ([P h_{0:t}] - [X Y_0 h_{0:t}]) - ([P h_{0:t-1}] - [X Y_0 h_{0:t-1}])`. -/
private theorem groupAvg_certH3Term (hk : 3 ≤ k) {t : ℕ} (ht1 : 1 ≤ t) [NeZero k]
    (sch : PerfectScheme (matchingSelectorAccess k) Secret Share) :
    groupAvg k (fun g ↦ certH3Term sch g t) =
      (orbitAvg k sch.coalitionEntropy (setP k ∪ hRange k 0 t) -
        orbitAvg k sch.coalitionEntropy (setXAll k ∪ {.Y 0} ∪ hRange k 0 t)) -
      (orbitAvg k sch.coalitionEntropy (setP k ∪ hRange k 0 (t - 1)) -
        orbitAvg k sch.coalitionEntropy (setXAll k ∪ {.Y 0} ∪ hRange k 0 (t - 1))) := by
  unfold certH3Term
  rw [groupAvg_add, groupAvg_shiftedCondMutualInfo, groupAvg_shiftedCondMutualInfo]
  have h1 : ({Participant.X 0} : Finset (Participant k)) ∪
      (setXMinus k ∪ {.Y 0} ∪ hRange k 1 t) = setXAll k ∪ {.Y 0} ∪ hRange k 1 t := by
    rw [← Finset.union_assoc, ← Finset.union_assoc, union_X0_XMinus]
  have h2 : ({Participant.X 0} : Finset (Participant k)) ∪ {.h 0} ∪
      (setXMinus k ∪ {.Y 0} ∪ hRange k 1 t) = setXAll k ∪ {.Y 0} ∪ hRange k 0 t := by
    calc ({Participant.X 0} : Finset (Participant k)) ∪ {.h 0} ∪
          (setXMinus k ∪ {.Y 0} ∪ hRange k 1 t)
      _ = ({Participant.X 0} ∪ setXMinus k) ∪ {.Y 0} ∪ ({.h 0} ∪ hRange k 1 t) := by
        ext x; simp only [Finset.mem_union]; tauto
      _ = setXAll k ∪ {.Y 0} ∪ hRange k 0 t := by rw [union_X0_XMinus, union_h0_hRange t]
  have hc1 : orbitAvg k sch.coalitionEntropy ({.h 0} ∪ (setXMinus k ∪ {.Y 0} ∪ hRange k 1 t)) =
      orbitAvg k sch.coalitionEntropy ({.X 0} ∪ {.h 0} ∪ (setYMinus k ∪ hRange k 1 t)) := by
    refine orbitAvg_eq_of_image sch.coalitionEntropy (Sym.W .neg 0 0) ?_
    rw [Finset.image_union, Finset.image_union, Finset.image_union, Finset.image_singleton,
      Finset.image_singleton, Sym.apply_W_h, Sym.apply_W_Y, mul_zero, neg_zero, sub_zero,
      add_zero, image_W_neg_zero_zero_XMinus (by omega), image_W_neg_diag_hRange 0]
    ext x; simp only [Finset.mem_union]; tauto
  have hc2 : orbitAvg k sch.coalitionEntropy (setXMinus k ∪ {.Y 0} ∪ hRange k 1 t) =
      orbitAvg k sch.coalitionEntropy ({.X 0} ∪ (setYMinus k ∪ hRange k 1 t)) := by
    refine orbitAvg_eq_of_image sch.coalitionEntropy (Sym.W .neg 0 0) ?_
    rw [Finset.image_union, Finset.image_union, Finset.image_singleton, Sym.apply_W_Y, mul_zero,
      add_zero, image_W_neg_zero_zero_XMinus (by omega), image_W_neg_diag_hRange 0]
    ext x; simp only [Finset.mem_union]; tauto
  have ht_eq : t = (t - 1) + 1 := by omega
  have hs1 : orbitAvg k sch.coalitionEntropy (setXAll k ∪ {.Y 0} ∪ hRange k 1 t) =
      orbitAvg k sch.coalitionEntropy (setXAll k ∪ {.Y 0} ∪ hRange k 0 (t - 1)) := by
    refine orbitAvg_eq_of_image sch.coalitionEntropy (Sym.D .pos (-1) 0) ?_
    rw [Finset.image_union, Finset.image_union, image_D_setXAll, Finset.image_singleton,
      Sym.apply_D_Y, mul_zero, add_zero]
    have hh : (hRange k 1 t).image (Sym.D .pos (-1) 0).apply = hRange k 0 (t - 1) := by
      conv_lhs => rw [ht_eq]
      exact image_D_pos_negOne_zero_hRange (a := 0) (b := t - 1)
    rw [hh]
  have hs2 : orbitAvg k sch.coalitionEntropy ({.h 0} ∪ (setYMinus k ∪ hRange k 1 t)) =
      orbitAvg k sch.coalitionEntropy (setP k ∪ hRange k 0 t) := by
    have hrew : ({Participant.h 0} : Finset (Participant k)) ∪ (setYMinus k ∪ hRange k 1 t) =
        setYMinus k ∪ hRange k 0 t := by
      calc ({Participant.h 0} : Finset (Participant k)) ∪ (setYMinus k ∪ hRange k 1 t)
        _ = setYMinus k ∪ ({.h 0} ∪ hRange k 1 t) := by
          ext x; simp only [Finset.mem_union]; tauto
        _ = setYMinus k ∪ hRange k 0 t := by rw [union_h0_hRange t]
    rw [hrew]
    refine orbitAvg_eq_of_image sch.coalitionEntropy (Sym.W .neg (-1) (-1)) ?_
    rw [Finset.image_union, image_W_neg_negOne_YMinus (by omega) (-1),
      image_W_neg_diag_hRange (-1)]
  have hs3 : orbitAvg k sch.coalitionEntropy (setYMinus k ∪ hRange k 1 t) =
      orbitAvg k sch.coalitionEntropy (setP k ∪ hRange k 0 (t - 1)) := by
    refine orbitAvg_eq_of_image sch.coalitionEntropy (Sym.W .neg 0 (-1)) ?_
    rw [Finset.image_union, image_W_neg_negOne_YMinus (by omega) 0]
    have hh : (hRange k 1 t).image (Sym.W .neg 0 (-1)).apply = hRange k 0 (t - 1) := by
      conv_lhs => rw [ht_eq]
      exact image_W_neg_zero_negOne_hRange (a := 0) (b := t - 1)
    rw [hh]
  rw [h1, h2, hc1, hc2, hs1, hs2, hs3]
  ring

/-- Averaged expansion `(eq:H3)`:
`Av(H₃) = -[P h_0] + [X Y_0 h_0] + [P R] - [X Y_0 R]`. -/
theorem groupAvg_certH3 (hk : 3 ≤ k) [NeZero k]
    (sch : PerfectScheme (matchingSelectorAccess k) Secret Share) :
    groupAvg k (certH3 sch) =
      -orbitAvg k sch.coalitionEntropy (setP k ∪ {.h 0}) +
        orbitAvg k sch.coalitionEntropy (setXAll k ∪ {.Y 0} ∪ {.h 0}) +
        orbitAvg k sch.coalitionEntropy (setP k ∪ setR k) -
        orbitAvg k sch.coalitionEntropy (setXAll k ∪ {.Y 0} ∪ setR k) := by
  let E : ℕ → ℝ := fun t ↦
    orbitAvg k sch.coalitionEntropy (setP k ∪ hRange k 0 t) -
      orbitAvg k sch.coalitionEntropy (setXAll k ∪ {.Y 0} ∪ hRange k 0 t)
  unfold certH3
  rw [groupAvg_sum]
  have hcongr : ∑ t ∈ Finset.Icc 1 (k - 2), groupAvg k (fun g ↦ certH3Term sch g t) =
      ∑ t ∈ Finset.Icc 1 (k - 2), (E t - E (t - 1)) :=
    Finset.sum_congr rfl fun t ht ↦ groupAvg_certH3Term hk (Finset.mem_Icc.mp ht).1 sch
  rw [hcongr]
  have hIcc : Finset.Icc 1 (k - 2) = (Finset.range (k - 2)).image (· + 1) := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ht; exact ⟨t - 1, by omega, by omega⟩
    · rintro ⟨m, hm, rfl⟩; omega
  rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
  have hsub := Finset.sum_range_sub E (k - 2)
  have hsimp : ∑ m ∈ Finset.range (k - 2), (E (m + 1) - E (m + 1 - 1)) = E (k - 2) - E 0 := by
    simpa only [Nat.add_sub_cancel] using hsub
  rw [hsimp]
  dsimp only [E]
  have h0 : hRange k 0 0 = {.h 0} := by
    simpa only [Nat.cast_zero] using hRange_self k 0
  rw [h0]
  ring

/-- Averaged expansion `(eq:H4)`:
`Av(H₄) = -[P R] + [P Y_0 R] + [P h] - [P Y_0 h]`. -/
theorem groupAvg_certH4 (hk : 3 ≤ k) [NeZero k]
    (sch : PerfectScheme (matchingSelectorAccess k) Secret Share) :
    groupAvg k (certH4 sch) =
      -orbitAvg k sch.coalitionEntropy (setP k ∪ setR k) +
        orbitAvg k sch.coalitionEntropy (setP k ∪ {.Y 0} ∪ setR k) +
        orbitAvg k sch.coalitionEntropy (setP k ∪ setHAll k) -
        orbitAvg k sch.coalitionEntropy (setP k ∪ {.Y 0} ∪ setHAll k) := by
  unfold certH4
  rw [groupAvg_shiftedCondMutualInfo]
  have hh1 : ({Participant.h 0} : Finset (Participant k)) ∪ (setYMinus k ∪ hRange k 1 (k - 1)) =
      setYMinus k ∪ setHAll k := by
    calc ({Participant.h 0} : Finset (Participant k)) ∪ (setYMinus k ∪ hRange k 1 (k - 1))
      _ = setYMinus k ∪ ({.h 0} ∪ hRange k 1 (k - 1)) := by
        ext x; simp only [Finset.mem_union]; tauto
      _ = setYMinus k ∪ setHAll k := by rw [union_h0_hRange (k - 1)]
  have hh2 : ({Participant.X 0} : Finset (Participant k)) ∪ {.h 0} ∪
      (setYMinus k ∪ hRange k 1 (k - 1)) = {.X 0} ∪ setYMinus k ∪ setHAll k := by
    calc ({Participant.X 0} : Finset (Participant k)) ∪ {.h 0} ∪
          (setYMinus k ∪ hRange k 1 (k - 1))
      _ = {.X 0} ∪ setYMinus k ∪ ({.h 0} ∪ hRange k 1 (k - 1)) := by
        ext x; simp only [Finset.mem_union]; tauto
      _ = {.X 0} ∪ setYMinus k ∪ setHAll k := by rw [union_h0_hRange (k - 1)]
  have hs1 : orbitAvg k sch.coalitionEntropy ({.X 0} ∪ (setYMinus k ∪ hRange k 1 (k - 1))) =
      orbitAvg k sch.coalitionEntropy (setP k ∪ {.Y 0} ∪ setR k) := by
    refine orbitAvg_eq_of_image sch.coalitionEntropy (Sym.W .pos 0 (-1)) ?_
    rw [Finset.image_union, Finset.image_union, Finset.image_singleton, Sym.apply_W_X, mul_zero,
      add_zero, image_W_pos_zero_negOne_YMinus (by omega),
      image_W_pos_zero_negOne_hMinus (by omega)]
    ext x; simp only [Finset.mem_union]; tauto
  have hs2 : orbitAvg k sch.coalitionEntropy (setYMinus k ∪ setHAll k) =
      orbitAvg k sch.coalitionEntropy (setP k ∪ setHAll k) := by
    refine orbitAvg_eq_of_image sch.coalitionEntropy (Sym.W .pos 0 (-1)) ?_
    rw [Finset.image_union, image_W_pos_zero_negOne_YMinus (by omega), image_W_setHAll]
  have hs3 : orbitAvg k sch.coalitionEntropy (setYMinus k ∪ hRange k 1 (k - 1)) =
      orbitAvg k sch.coalitionEntropy (setP k ∪ setR k) := by
    refine orbitAvg_eq_of_image sch.coalitionEntropy (Sym.W .pos 0 (-1)) ?_
    rw [Finset.image_union, image_W_pos_zero_negOne_YMinus (by omega),
      image_W_pos_zero_negOne_hMinus (by omega)]
  have hs4 : orbitAvg k sch.coalitionEntropy ({.X 0} ∪ setYMinus k ∪ setHAll k) =
      orbitAvg k sch.coalitionEntropy (setP k ∪ {.Y 0} ∪ setHAll k) := by
    refine orbitAvg_eq_of_image sch.coalitionEntropy (Sym.W .pos 0 (-1)) ?_
    rw [Finset.image_union, Finset.image_union, Finset.image_singleton, Sym.apply_W_X, mul_zero,
      add_zero, image_W_pos_zero_negOne_YMinus (by omega), image_W_setHAll]
    ext x; simp only [Finset.mem_union]; tauto
  rw [hh1, hh2, hs1, hs2, hs3, hs4]
  ring

/-- Complete ledger cancellation `(eq:average-identity)`: `Av(B) = 2 [X_0]`. -/
theorem groupAvg_certB_eq (hk : 3 ≤ k) [NeZero k]
    (sch : PerfectScheme (matchingSelectorAccess k) Secret Share) :
    groupAvg k (certB sch) = 2 * orbitAvg k sch.coalitionEntropy {.X 0} := by
  have hsplit : groupAvg k (certB sch) =
      groupAvg k (certH1 sch) + groupAvg k (certH2 sch) +
        groupAvg k (certH3 sch) + groupAvg k (certH4 sch) +
      groupAvg k (certC1 sch) + groupAvg k (certC2 sch) + groupAvg k (certC3 sch) := by
    unfold certB certH certC
    simp only [groupAvg_add]
    ring
  rw [hsplit, groupAvg_certH1 hk sch, groupAvg_certH2 hk sch, groupAvg_certH3 hk sch,
    groupAvg_certH4 hk sch, groupAvg_certC1 hk sch, groupAvg_certC2 hk sch, groupAvg_certC3 hk sch]
  ring

/-- **Theorem 2** (`thm:charged`): Every perfect secret-sharing scheme for `Γ_k` (`k ≥ 3`)
satisfies `∑_{i ∈ ZMod k} (H(X_i) + H(Y_i)) ≥ k (k + 1) H(S)`. -/
theorem charged_share_entropy_sum_ge (hk : 3 ≤ k) [NeZero k]
    (sch : PerfectScheme (matchingSelectorAccess k) Secret Share) :
    (k : ℝ) * ((k : ℝ) + 1) * sch.secretEntropy ≤
      ∑ i : ZMod k, (sch.shareEntropy (.X i) + sch.shareEntropy (.Y i)) := by
  have havg_ge : ((k : ℝ) + 1) * sch.secretEntropy ≤ groupAvg k (certB sch) :=
    le_groupAvg (certB_ge hk sch)
  rw [groupAvg_certB_eq hk sch, orbitAvg_singleton_X0] at havg_ge
  simp only [sch.coalitionEntropy_singleton] at havg_ge
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmul := mul_le_mul_of_nonneg_left havg_ge hk_pos.le
  have hrhs : (k : ℝ) *
      (2 * ((∑ i : ZMod k, (sch.shareEntropy (.X i) + sch.shareEntropy (.Y i))) /
        (2 * (k : ℝ)))) =
      ∑ i : ZMod k, (sch.shareEntropy (.X i) + sch.shareEntropy (.Y i)) := by
    field_simp
  linarith

/-- **Theorem 2** (`thm:charged`), indexed over `Finset.range k`:
`∑_{i = 0}^{k - 1} (H(X_i) + H(Y_i)) ≥ k (k + 1) H(S)`. -/
theorem charged_share_entropy_range_sum_ge (hk : 3 ≤ k) [NeZero k]
    (sch : PerfectScheme (matchingSelectorAccess k) Secret Share) :
    (k : ℝ) * ((k : ℝ) + 1) * sch.secretEntropy ≤
      ∑ i ∈ Finset.range k,
        (sch.shareEntropy (.X (i : ZMod k)) + sch.shareEntropy (.Y (i : ZMod k))) := by
  let e : Fin k ≃ ZMod k :=
    { toFun := fun i ↦ (i.1 : ZMod k)
      invFun := fun z ↦ ⟨z.val, z.val_lt⟩
      left_inv := fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.2)
      right_inv := fun z ↦ ZMod.natCast_zmod_val z }
  have hsum :
      ∑ i ∈ Finset.range k,
        (sch.shareEntropy (.X (i : ZMod k)) + sch.shareEntropy (.Y (i : ZMod k))) =
      ∑ i : ZMod k, (sch.shareEntropy (.X i) + sch.shareEntropy (.Y i)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  rw [hsum]
  exact charged_share_entropy_sum_ge hk sch

end Certificate

end Papers.arxiv_2608_17047
