module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Ulanovskii, Ilya Zlotnikov,
   "Periodic Non-uniqueness Sets for Shift-invariant Spaces and Parity-Based Obstructions to the
   Frame Property for Gabor Systems", arXiv:2606.31450, https://arxiv.org/abs/2606.31450v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31450.Basic
public import Mathlib.Data.Set.Card

/-!
# Periodic Non-Uniqueness Sets and Auxiliary Shift Functions

Formalizes the symmetric point set `F_n`, the `k`-periodic sets `Λ_k`, `Γ_k`, `Θ_k` (Section 3.1),
and the auxiliary shift series `f_k`, `φ_k` with Lemmas 4.1, 4.3 and Corollaries 4.2, 4.4
(Section 4) of Ulanovskii--Zlotnikov (`arXiv:2606.31450v1`), under standard Lean axioms.

## Main declarations & source correspondence (`arxiv.tex`)

- `\label{eq:set_F_def}`--`\label{eq:set_Theta_def}` (`arxiv.tex:216-233`):
  `symmetricPointSet`, `periodicSetLambda`, `periodicSetGamma`, `periodicSetTheta`, and
  `[0, k)` cardinalities `ncard_periodicSet{Lambda,Gamma,Theta}_inter_Ico`.
- `\label{lem:f_k_properties}` (`arxiv.tex:367-376`) & `\label{claim:linear_indep}` (`390-399`):
  `auxFk`, `lem_f_k_properties`, `oddEvenFamily`, `oddOddFamily`, `cor_claim_linear_indep_even`,
  `cor_claim_linear_indep_odd`.
- `\label{lem:fk_phi_k}` (`arxiv.tex:451-464`) & `\label{lem:phi_f_linear_independence}`
  (`arxiv.tex:466-478`): `auxPhik`, `lem_fk_phi_k`, `evenOddFamily`,
  `cor_phi_f_linear_independence_odd`, `cor_phi_f_linear_independence_even`.
-/

public section
noncomputable section

open MeasureTheory Set Filter

namespace Papers.arxiv_2606_31450

/-! ### 1. Symmetric point set `F_n` and `k`-periodic sets `Λ_k`, `Γ_k`, `Θ_k` -/

/-- The symmetric point set `F_n(x_1, ..., x_n) = {±x_1, ..., ±x_n}` in `ℝ`. -/
def symmetricPointSet {n : ℕ} (x : Fin n → ℝ) : Set ℝ :=
  Set.range x ∪ Set.range (fun i : Fin n ↦ -x i)

/-- Definitional equation for `symmetricPointSet`. -/
theorem symmetricPointSet_def {n : ℕ} (x : Fin n → ℝ) :
    symmetricPointSet x = Set.range x ∪ Set.range (fun i : Fin n ↦ -x i) := by rfl

/-- Membership characterization for `symmetricPointSet`. -/
@[simp, grind =] theorem mem_symmetricPointSet_iff {n : ℕ} (x : Fin n → ℝ) (s : ℝ) :
    s ∈ symmetricPointSet x ↔ (∃ i : Fin n, x i = s) ∨ (∃ i : Fin n, -x i = s) := by
  simp only [symmetricPointSet_def, Set.mem_union, Set.mem_range]

/-- When `n = 0`, `symmetricPointSet` is empty. -/
theorem symmetricPointSet_zero (x : Fin 0 → ℝ) : symmetricPointSet x = ∅ := by
  ext s; simp only [mem_symmetricPointSet_iff, Set.mem_empty_iff_false, iff_false]
  rintro (⟨i, _⟩ | ⟨i, _⟩) <;> exact Fin.elim0 i

/-- Reflection preserves `symmetricPointSet`. -/
theorem neg_image_symmetricPointSet {n : ℕ} (x : Fin n → ℝ) :
    Neg.neg '' symmetricPointSet x = symmetricPointSet x := by
  ext s; simp only [Set.mem_image, mem_symmetricPointSet_iff]
  exact ⟨by rintro ⟨t, (⟨i, rfl⟩ | ⟨i, rfl⟩), rfl⟩
            exacts [.inr ⟨i, rfl⟩, .inl ⟨i, (neg_neg _).symm⟩],
    by rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
       exacts [⟨-x i, .inr ⟨i, rfl⟩, neg_neg _⟩, ⟨x i, .inl ⟨i, rfl⟩, rfl⟩]⟩

/-- The `k`-periodic set `Λ_k = (F_{⌊k/2⌋} ∪ {0, k/2}) + kℤ`. -/
def periodicSetLambda (k : ℕ) (x : Fin (k / 2) → ℝ) : Set ℝ :=
  {t : ℝ | ∃ s ∈ symmetricPointSet x ∪ {(0 : ℝ), (k : ℝ) / 2},
    ∃ m : ℤ, t = s + (k : ℝ) * (m : ℝ)}

/-- Definitional equation for `periodicSetLambda`. -/
theorem periodicSetLambda_def (k : ℕ) (x : Fin (k / 2) → ℝ) :
    periodicSetLambda k x = {t : ℝ | ∃ s ∈ symmetricPointSet x ∪ {(0 : ℝ), (k : ℝ) / 2},
      ∃ m : ℤ, t = s + (k : ℝ) * (m : ℝ)} := by rfl

/-- Membership characterization for `periodicSetLambda`. -/
@[simp, grind =] theorem mem_periodicSetLambda_iff (k : ℕ) (x : Fin (k / 2) → ℝ) (t : ℝ) :
    t ∈ periodicSetLambda k x ↔
      ∃ s : ℝ, (((∃ i, x i = s) ∨ (∃ i, -x i = s)) ∨ (s = 0 ∨ s = (k : ℝ) / 2)) ∧
        ∃ m : ℤ, t = s + (k : ℝ) * (m : ℝ) := by
  simp only [periodicSetLambda_def, Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, mem_symmetricPointSet_iff]

/-- The `k`-periodic set `Γ_k = (F_{(k-1)/2} ∪ {k/2}) + kℤ` (for odd `k`). -/
def periodicSetGamma (k : ℕ) (x : Fin ((k - 1) / 2) → ℝ) : Set ℝ :=
  {t : ℝ | ∃ s ∈ symmetricPointSet x ∪ {(k : ℝ) / 2}, ∃ m : ℤ, t = s + (k : ℝ) * (m : ℝ)}

/-- Definitional equation for `periodicSetGamma`. -/
theorem periodicSetGamma_def (k : ℕ) (x : Fin ((k - 1) / 2) → ℝ) :
    periodicSetGamma k x =
      {t : ℝ | ∃ s ∈ symmetricPointSet x ∪ {(k : ℝ) / 2}, ∃ m : ℤ, t = s + (k : ℝ) * (m : ℝ)} := by
  rfl

/-- Membership characterization for `periodicSetGamma`. -/
@[simp, grind =] theorem mem_periodicSetGamma_iff (k : ℕ) (x : Fin ((k - 1) / 2) → ℝ) (t : ℝ) :
    t ∈ periodicSetGamma k x ↔
      ∃ s : ℝ, (((∃ i, x i = s) ∨ (∃ i, -x i = s)) ∨ s = (k : ℝ) / 2) ∧
        ∃ m : ℤ, t = s + (k : ℝ) * (m : ℝ) := by
  simp only [periodicSetGamma_def, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff,
    mem_symmetricPointSet_iff]

/-- The `k`-periodic set `Θ_k = F_{k/2} + kℤ` (for even `k`). -/
def periodicSetTheta (k : ℕ) (x : Fin (k / 2) → ℝ) : Set ℝ :=
  {t : ℝ | ∃ s ∈ symmetricPointSet x, ∃ m : ℤ, t = s + (k : ℝ) * (m : ℝ)}

/-- Definitional equation for `periodicSetTheta`. -/
theorem periodicSetTheta_def (k : ℕ) (x : Fin (k / 2) → ℝ) :
    periodicSetTheta k x =
      {t : ℝ | ∃ s ∈ symmetricPointSet x, ∃ m : ℤ, t = s + (k : ℝ) * (m : ℝ)} := by rfl

/-- Membership characterization for `periodicSetTheta`. -/
@[simp, grind =] theorem mem_periodicSetTheta_iff (k : ℕ) (x : Fin (k / 2) → ℝ) (t : ℝ) :
    t ∈ periodicSetTheta k x ↔
      ∃ s : ℝ, ((∃ i, x i = s) ∨ (∃ i, -x i = s)) ∧ ∃ m : ℤ, t = s + (k : ℝ) * (m : ℝ) := by
  simp only [periodicSetTheta_def, Set.mem_ofPred_eq, mem_symmetricPointSet_iff]

private lemma mem_periodic_add_int_mul {B : Set ℝ} (k : ℕ) (t : ℝ) (m : ℤ) :
    (∃ s ∈ B, ∃ n : ℤ, t + (k : ℝ) * (m : ℝ) = s + (k : ℝ) * (n : ℝ)) ↔
      (∃ s ∈ B, ∃ n : ℤ, t = s + (k : ℝ) * (n : ℝ)) :=
  ⟨fun ⟨s, hs, n, h⟩ ↦ ⟨s, hs, n - m, by push_cast; linarith⟩,
    fun ⟨s, hs, n, h⟩ ↦ ⟨s, hs, n + m, by subst h; push_cast; ring⟩⟩

private lemma add_nat_image_of_add_int_mul {S : Set ℝ} {k : ℕ}
    (hper : ∀ (t : ℝ) (m : ℤ), t + (k : ℝ) * (m : ℝ) ∈ S ↔ t ∈ S) :
    (fun t : ℝ ↦ t + (k : ℝ)) '' S = S := by
  ext t; refine ⟨fun ⟨u, hu, h⟩ ↦ h ▸ ?_, fun ht ↦ ⟨t - (k : ℝ), ?_, by ring⟩⟩
  · simpa only [Int.cast_one, mul_one] using (hper u 1).mpr hu
  · have h := (hper (t - (k : ℝ)) 1).mp; rw [Int.cast_one, mul_one, sub_add_cancel] at h; exact h ht

/-- `periodicSetLambda` is invariant under shifts by `k * m` (`m : ℤ`). -/
theorem periodicSetLambda_add_int_mul (k : ℕ) (x : Fin (k / 2) → ℝ) (t : ℝ) (m : ℤ) :
    t + (k : ℝ) * (m : ℝ) ∈ periodicSetLambda k x ↔ t ∈ periodicSetLambda k x :=
  mem_periodic_add_int_mul k t m

/-- Translating `periodicSetLambda` by `k` fixes it. -/
theorem add_nat_image_periodicSetLambda (k : ℕ) (x : Fin (k / 2) → ℝ) :
    (fun t : ℝ ↦ t + (k : ℝ)) '' periodicSetLambda k x = periodicSetLambda k x :=
  add_nat_image_of_add_int_mul (periodicSetLambda_add_int_mul k x)

/-- Reflection preserves `periodicSetLambda`. -/
theorem neg_image_periodicSetLambda (k : ℕ) (x : Fin (k / 2) → ℝ) :
    Neg.neg '' periodicSetLambda k x = periodicSetLambda k x := by
  have hmem : ∀ {u : ℝ}, u ∈ periodicSetLambda k x → -u ∈ periodicSetLambda k x
  | _, ⟨_, .inl (.inl ⟨i, rfl⟩), m, rfl⟩ => ⟨-x i, .inl (.inr ⟨i, rfl⟩), -m, by push_cast; ring⟩
  | _, ⟨_, .inl (.inr ⟨i, rfl⟩), m, rfl⟩ => ⟨x i, .inl (.inl ⟨i, rfl⟩), -m, by push_cast; ring⟩
  | _, ⟨_, .inr (.inl rfl), m, rfl⟩ => ⟨0, .inr (.inl rfl), -m, by push_cast; ring⟩
  | _, ⟨_, .inr (.inr rfl), m, rfl⟩ => ⟨(k : ℝ) / 2, .inr (.inr rfl), -1 - m, by push_cast; ring⟩
  ext t; exact ⟨fun ⟨u, hu, hut⟩ ↦ hut ▸ hmem hu, fun ht ↦ ⟨-t, hmem ht, neg_neg t⟩⟩

/-- `periodicSetGamma` is invariant under shifts by `k * m` (`m : ℤ`). -/
theorem periodicSetGamma_add_int_mul (k : ℕ) (x : Fin ((k - 1) / 2) → ℝ) (t : ℝ) (m : ℤ) :
    t + (k : ℝ) * (m : ℝ) ∈ periodicSetGamma k x ↔ t ∈ periodicSetGamma k x :=
  mem_periodic_add_int_mul k t m

/-- Translating `periodicSetGamma` by `k` fixes it. -/
theorem add_nat_image_periodicSetGamma (k : ℕ) (x : Fin ((k - 1) / 2) → ℝ) :
    (fun t : ℝ ↦ t + (k : ℝ)) '' periodicSetGamma k x = periodicSetGamma k x :=
  add_nat_image_of_add_int_mul (periodicSetGamma_add_int_mul k x)

/-- Reflection preserves `periodicSetGamma`. -/
theorem neg_image_periodicSetGamma (k : ℕ) (x : Fin ((k - 1) / 2) → ℝ) :
    Neg.neg '' periodicSetGamma k x = periodicSetGamma k x := by
  have hmem : ∀ {u : ℝ}, u ∈ periodicSetGamma k x → -u ∈ periodicSetGamma k x
  | _, ⟨_, .inl (.inl ⟨i, rfl⟩), m, rfl⟩ => ⟨-x i, .inl (.inr ⟨i, rfl⟩), -m, by push_cast; ring⟩
  | _, ⟨_, .inl (.inr ⟨i, rfl⟩), m, rfl⟩ => ⟨x i, .inl (.inl ⟨i, rfl⟩), -m, by push_cast; ring⟩
  | _, ⟨_, .inr rfl, m, rfl⟩ => ⟨(k : ℝ) / 2, .inr rfl, -1 - m, by push_cast; ring⟩
  ext t; exact ⟨fun ⟨u, hu, hut⟩ ↦ hut ▸ hmem hu, fun ht ↦ ⟨-t, hmem ht, neg_neg t⟩⟩

/-- `periodicSetTheta` is invariant under shifts by `k * m` (`m : ℤ`). -/
theorem periodicSetTheta_add_int_mul (k : ℕ) (x : Fin (k / 2) → ℝ) (t : ℝ) (m : ℤ) :
    t + (k : ℝ) * (m : ℝ) ∈ periodicSetTheta k x ↔ t ∈ periodicSetTheta k x :=
  mem_periodic_add_int_mul k t m

/-- Translating `periodicSetTheta` by `k` fixes it. -/
theorem add_nat_image_periodicSetTheta (k : ℕ) (x : Fin (k / 2) → ℝ) :
    (fun t : ℝ ↦ t + (k : ℝ)) '' periodicSetTheta k x = periodicSetTheta k x :=
  add_nat_image_of_add_int_mul (periodicSetTheta_add_int_mul k x)

/-- Reflection preserves `periodicSetTheta`. -/
theorem neg_image_periodicSetTheta (k : ℕ) (x : Fin (k / 2) → ℝ) :
    Neg.neg '' periodicSetTheta k x = periodicSetTheta k x := by
  have hmem : ∀ {u : ℝ}, u ∈ periodicSetTheta k x → -u ∈ periodicSetTheta k x
  | _, ⟨_, .inl ⟨i, rfl⟩, m, rfl⟩ => ⟨-x i, .inr ⟨i, rfl⟩, -m, by push_cast; ring⟩
  | _, ⟨_, .inr ⟨i, rfl⟩, m, rfl⟩ => ⟨x i, .inl ⟨i, rfl⟩, -m, by push_cast; ring⟩
  ext t; exact ⟨fun ⟨u, hu, hut⟩ ↦ hut ▸ hmem hu, fun ht ↦ ⟨-t, hmem ht, neg_neg t⟩⟩

private lemma int_eq_zero_of_add_mem_Ico {k : ℕ} (hk : 0 < k) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s < (k : ℝ)) {m : ℤ} (ht0 : 0 ≤ s + (k : ℝ) * (m : ℝ))
    (ht1 : s + (k : ℝ) * (m : ℝ) < (k : ℝ)) : m = 0 := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hm1 : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith)
  have hm2 : -1 < m := by exact_mod_cast (show (-1 : ℝ) < (m : ℝ) by nlinarith)
  omega

private lemma int_eq_one_of_neg_add_mem_Ico {k : ℕ} (hk : 0 < k) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < (k : ℝ)) {m : ℤ} (ht0 : 0 ≤ -s + (k : ℝ) * (m : ℝ))
    (ht1 : -s + (k : ℝ) * (m : ℝ) < (k : ℝ)) : m = 1 := by
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hm1 : 0 < m := by exact_mod_cast (show (0 : ℝ) < (m : ℝ) by nlinarith)
  have hm2 : m < 2 := by exact_mod_cast (show (m : ℝ) < 2 by nlinarith)
  omega

private lemma ncard_periodic_inter_Ico {k n : ℕ} (hk : 0 < k) {x : Fin n → ℝ}
    (hmono : StrictMono x) (hpos : ∀ i, 0 < x i) (hlt : ∀ i, x i < (k : ℝ) / 2)
    (S₀ : Finset ℝ) (hS₀ : ∀ t ∈ S₀, t = 0 ∨ t = (k : ℝ) / 2) :
    ({t : ℝ | ∃ s ∈ symmetricPointSet x ∪ (S₀ : Set ℝ), ∃ m : ℤ, t = s + (k : ℝ) * (m : ℝ)} ∩
      Set.Ico 0 (k : ℝ)).ncard = S₀.card + 2 * n := by
  classical
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  let S₁ : Finset ℝ := Finset.univ.image x
  let S₂ : Finset ℝ := Finset.univ.image (fun i ↦ (k : ℝ) - x i)
  have hset : ((S₀ ∪ S₁ ∪ S₂ : Finset ℝ) : Set ℝ) =
      {t : ℝ | ∃ s ∈ symmetricPointSet x ∪ (S₀ : Set ℝ), ∃ m : ℤ, t = s + (k : ℝ) * (m : ℝ)} ∩
        Set.Ico 0 (k : ℝ) := by
    ext t; simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, S₁, S₂, Finset.mem_image,
      Finset.mem_univ, true_and, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_symmetricPointSet_iff,
      Set.mem_Ico]
    refine ⟨?_, ?_⟩
    · rintro ((ht0 | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · rcases hS₀ t ht0 with rfl | rfl
        exacts [⟨⟨0, .inr ht0, 0, by simp⟩, le_rfl, hkR⟩,
          ⟨⟨(k : ℝ) / 2, .inr ht0, 0, by simp⟩, by positivity, by linarith⟩]
      · exact ⟨⟨x i, .inl (.inl ⟨i, rfl⟩), 0, by simp⟩, (hpos i).le, by linarith [hlt i]⟩
      · exact ⟨⟨-x i, .inl (.inr ⟨i, rfl⟩), 1, by push_cast; ring⟩,
          by linarith [hlt i], by linarith [hpos i]⟩
    · rintro ⟨⟨s, (⟨i, rfl⟩ | ⟨i, rfl⟩) | hs₀, m, rfl⟩, ht0, ht1⟩
      · rw [int_eq_zero_of_add_mem_Ico hk (hpos i).le (by linarith [hlt i]) ht0 ht1]
        exact .inl (.inr ⟨i, by simp⟩)
      · rw [int_eq_one_of_neg_add_mem_Ico hk (hpos i) (by linarith [hlt i]) ht0 ht1]
        exact .inr ⟨i, by push_cast; ring⟩
      · rcases hS₀ s hs₀ with rfl | rfl
        · rw [int_eq_zero_of_add_mem_Ico hk le_rfl hkR ht0 ht1]
          exact .inl (.inl (by simpa using hs₀))
        · rw [int_eq_zero_of_add_mem_Ico hk (by positivity) (by linarith) ht0 ht1]
          exact .inl (.inl (by simpa using hs₀))
  have hd01 : Disjoint S₀ S₁ := Finset.disjoint_left.mpr fun _ ht0 ht1 ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht1
    rcases hS₀ _ ht0 with h | h <;> linarith [hpos i, hlt i]
  have hd02 : Disjoint S₀ S₂ := Finset.disjoint_left.mpr fun _ ht0 ht2 ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht2
    rcases hS₀ _ ht0 with h | h <;> linarith [hpos i, hlt i]
  have hd12 : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun _ ht1 ht2 ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht1; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ht2
    linarith [hlt i, hlt j]
  rw [← hset, Set.ncard_coe_finset,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
    Finset.card_union_of_disjoint hd01, Finset.card_image_of_injective _ hmono.injective,
    Finset.card_image_of_injective _ (fun _ _ h ↦ hmono.injective (by linarith)), Finset.card_fin]
  omega

/-- Fundamental-domain `[0, k)` cardinality of `periodicSetLambda k x`: `2 * ⌊k/2⌋ + 2`. -/
theorem ncard_periodicSetLambda_inter_Ico {k : ℕ} (hk : 0 < k) {x : Fin (k / 2) → ℝ}
    (hmono : StrictMono x) (hpos : ∀ i, 0 < x i) (hlt : ∀ i, x i < (k : ℝ) / 2) :
    (periodicSetLambda k x ∩ Set.Ico 0 (k : ℝ)).ncard = 2 * (k / 2) + 2 := by
  classical
  have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h := ncard_periodic_inter_Ico hk hmono hpos hlt {(0 : ℝ), (k : ℝ) / 2}
    (fun t ht ↦ by simpa using ht)
  rw [Finset.coe_pair] at h; rw [periodicSetLambda_def, h, Finset.card_pair (by linarith)]; omega

/-- Fundamental-domain `[0, k)` cardinality of `periodicSetGamma k x`: `k` (for odd `k`). -/
theorem ncard_periodicSetGamma_inter_Ico {k : ℕ} (hodd_k : Odd k)
    {x : Fin ((k - 1) / 2) → ℝ} (hmono : StrictMono x) (hpos : ∀ i, 0 < x i)
    (hlt : ∀ i, x i < (k : ℝ) / 2) :
    (periodicSetGamma k x ∩ Set.Ico 0 (k : ℝ)).ncard = k := by
  have h := ncard_periodic_inter_Ico hodd_k.pos hmono hpos hlt {(k : ℝ) / 2}
    (fun _ ht ↦ .inr (Finset.mem_singleton.mp ht))
  rw [Finset.coe_singleton] at h; rw [periodicSetGamma_def, h, Finset.card_singleton]
  obtain ⟨m, rfl⟩ := hodd_k; omega

/-- Fundamental-domain `[0, k)` cardinality of `periodicSetTheta k x`: `k` (for even `k > 0`). -/
theorem ncard_periodicSetTheta_inter_Ico {k : ℕ} (hk : 0 < k) (heven_k : Even k)
    {x : Fin (k / 2) → ℝ} (hmono : StrictMono x) (hpos : ∀ i, 0 < x i)
    (hlt : ∀ i, x i < (k : ℝ) / 2) :
    (periodicSetTheta k x ∩ Set.Ico 0 (k : ℝ)).ncard = k := by
  have h := ncard_periodic_inter_Ico hk hmono hpos hlt ∅ (fun _ ht ↦ absurd ht (by simp))
  rw [Finset.coe_empty, Set.union_empty] at h; rw [periodicSetTheta_def, h, Finset.card_empty]
  obtain ⟨m, rfl⟩ := heven_k; omega

/-! ### 2. Closure of `V^∞(g)` under scalar multiplication and finite sums -/

/-- The zero function belongs to `V^∞(g)`. -/
theorem memShiftInvariantInfty_zero (g : ℝ → ℂ) : Gabor.memShiftInvariantInfty g 0 :=
  Gabor.memShiftInvariantInfty_iff.mpr
    ⟨0, ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩, fun x ↦ by simp [Gabor.shiftSeries_apply]⟩

/-- Scalar multiples of elements of `V^∞(g)` belong to `V^∞(g)`. -/
theorem memShiftInvariantInfty_const_mul {g f : ℝ → ℂ} (hf : Gabor.memShiftInvariantInfty g f)
    (a : ℂ) : Gabor.memShiftInvariantInfty g (fun x ↦ a * f x) := by
  obtain ⟨c, ⟨C, hC⟩, hfeq⟩ := Gabor.memShiftInvariantInfty_iff.mp hf
  refine Gabor.memShiftInvariantInfty_iff.mpr ⟨fun n ↦ a * c n,
    ⟨‖a‖ * C, by rintro _ ⟨n, rfl⟩; dsimp only; rw [norm_mul]
                 exact mul_le_mul_of_nonneg_left (hC ⟨n, rfl⟩) (norm_nonneg a)⟩,
    fun x ↦ by rw [hfeq x, Gabor.shiftSeries_const_mul_right]⟩

/-- Sums of two elements of `V^∞(g)` belong to `V^∞(g)` when `g ∈ W(L∞, ℓ¹)`. -/
theorem memShiftInvariantInfty_add {g f₁ f₂ : ℝ → ℂ} (hg : Gabor.MemWienerShiftSpace g)
    (h₁ : Gabor.memShiftInvariantInfty g f₁) (h₂ : Gabor.memShiftInvariantInfty g f₂) :
    Gabor.memShiftInvariantInfty g (fun x ↦ f₁ x + f₂ x) := by
  obtain ⟨c₁, ⟨C₁, hC₁⟩, hf₁⟩ := Gabor.memShiftInvariantInfty_iff.mp h₁
  obtain ⟨c₂, ⟨C₂, hC₂⟩, hf₂⟩ := Gabor.memShiftInvariantInfty_iff.mp h₂
  refine Gabor.memShiftInvariantInfty_iff.mpr ⟨fun n ↦ c₁ n + c₂ n,
    ⟨C₁ + C₂, by rintro _ ⟨n, rfl⟩; dsimp only
                 exact (norm_add_le _ _).trans (add_le_add (hC₁ ⟨n, rfl⟩) (hC₂ ⟨n, rfl⟩))⟩,
    fun x ↦ by rw [hf₁ x, hf₂ x, Gabor.shiftSeries_add_right
      (Gabor.summable_shiftSeries_of_bdd hg ⟨C₁, hC₁⟩ x)
      (Gabor.summable_shiftSeries_of_bdd hg ⟨C₂, hC₂⟩ x)]⟩

/-- Finite sums of elements of `V^∞(g)` belong to `V^∞(g)` when `g ∈ W(L∞, ℓ¹)`. -/
theorem memShiftInvariantInfty_sum {ι : Type*} (s : Finset ι) {g : ℝ → ℂ}
    (hg : Gabor.MemWienerShiftSpace g) {F : ι → ℝ → ℂ}
    (hF : ∀ i ∈ s, Gabor.memShiftInvariantInfty g (F i)) :
    Gabor.memShiftInvariantInfty g (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Pi.zero_def.symm] using memShiftInvariantInfty_zero g
  | @insert a s has ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x from
      funext fun _ ↦ Finset.sum_insert has]
    exact memShiftInvariantInfty_add hg (hF a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-! ### 3. Auxiliary functions `f_k` and `φ_k`, Lemma 4.1, and Corollary 4.2 -/

/-- Auxiliary `k`-periodic shift series `f_k(x) = ∑_{n ∈ ℤ} g(x - k n)`. -/
def auxFk (g : ℝ → ℂ) (k : ℕ) (x : ℝ) : ℂ := ∑' n : ℤ, g (x - (k : ℝ) * (n : ℝ))

/-- Definitional equation for `auxFk`. -/
theorem auxFk_def (g : ℝ → ℂ) (k : ℕ) :
    auxFk g k = fun x : ℝ ↦ ∑' n : ℤ, g (x - (k : ℝ) * (n : ℝ)) := by rfl

/-- Evaluation formula for `auxFk`. -/
@[simp, grind =] theorem auxFk_apply (g : ℝ → ℂ) (k : ℕ) (x : ℝ) :
    auxFk g k x = ∑' n : ℤ, g (x - (k : ℝ) * (n : ℝ)) := by rfl

/-- Auxiliary `2k`-periodic alternating shift series `φ_k(x) = ∑_{n ∈ ℤ} (-1)^n g(x - k n)`. -/
def auxPhik (g : ℝ → ℂ) (k : ℕ) (x : ℝ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n * g (x - (k : ℝ) * (n : ℝ))

/-- Definitional equation for `auxPhik`. -/
theorem auxPhik_def (g : ℝ → ℂ) (k : ℕ) :
    auxPhik g k = fun x : ℝ ↦ ∑' n : ℤ, (-1 : ℂ) ^ n * g (x - (k : ℝ) * (n : ℝ)) := by rfl

/-- Evaluation formula for `auxPhik`. -/
@[simp, grind =] theorem auxPhik_apply (g : ℝ → ℂ) (k : ℕ) (x : ℝ) :
    auxPhik g k x = ∑' n : ℤ, (-1 : ℂ) ^ n * g (x - (k : ℝ) * (n : ℝ)) := by rfl

private lemma memShiftInvariantInfty_periodic {g : ℝ → ℂ} {k : ℕ} (hk : 0 < k)
    {w : ℤ → ℂ} (hw : ∀ n : ℤ, ‖w n‖ ≤ 1) :
    Gabor.memShiftInvariantInfty g (fun x : ℝ ↦ ∑' n : ℤ, w n * g (x - (k : ℝ) * (n : ℝ))) := by
  let c : ℤ → ℂ := fun m ↦ if (k : ℤ) ∣ m then w (m / (k : ℤ)) else 0
  refine Gabor.memShiftInvariantInfty_iff.mpr ⟨c, ⟨1, ?_⟩, fun x ↦ ?_⟩
  · rintro _ ⟨m, rfl⟩; dsimp only [c]; split_ifs
    · exact hw _
    · norm_num
  · rw [Gabor.shiftSeries_apply]
    refine (tsum_eq_tsum_of_ne_zero_bij (f := fun m : ℤ ↦ c m * g (x - (m : ℝ)))
      (g := fun n : ℤ ↦ w n * g (x - (k : ℝ) * (n : ℝ))) (fun n ↦ (k : ℤ) * n.1)
      (fun _ _ h ↦ Subtype.ext (mul_left_cancel₀ (by positivity : (k : ℤ) ≠ 0) h))
      (fun m hm ↦ ?_) (fun ⟨n, _⟩ ↦ ?_)).symm
    · rw [Function.mem_support] at hm
      by_cases hdiv : (k : ℤ) ∣ m
      · obtain ⟨n, rfl⟩ := hdiv
        refine ⟨⟨n, Function.mem_support.mpr fun h0 ↦ hm ?_⟩, rfl⟩
        dsimp only [c]; rw [ite_eq_left_iff.mpr fun hnd ↦ absurd (dvd_mul_right (k : ℤ) n) hnd,
          Int.mul_ediv_cancel_left n (by positivity : (k : ℤ) ≠ 0)]; push_cast; exact h0
      · exact absurd (by dsimp only [c]; simp [hdiv]) hm
    · dsimp only [c]; rw [ite_eq_left_iff.mpr fun hnd ↦ absurd (dvd_mul_right (k : ℤ) n) hnd,
        Int.mul_ediv_cancel_left n (by positivity : (k : ℤ) ≠ 0)]; push_cast; rfl

/-- For `k > 0`, `auxFk g k` belongs to `V^∞(g)`. -/
theorem memShiftInvariantInfty_auxFk {g : ℝ → ℂ} {k : ℕ} (hk : 0 < k) :
    Gabor.memShiftInvariantInfty g (auxFk g k) := by
  simpa only [one_mul, auxFk_def] using
    memShiftInvariantInfty_periodic (g := g) hk (w := fun _ ↦ 1) (fun _ ↦ by norm_num)

/-- For `k > 0`, `auxPhik g k` belongs to `V^∞(g)`. -/
theorem memShiftInvariantInfty_auxPhik {g : ℝ → ℂ} {k : ℕ} (hk : 0 < k) :
    Gabor.memShiftInvariantInfty g (auxPhik g k) := by
  simpa only [auxPhik_def] using memShiftInvariantInfty_periodic (g := g) hk
    (w := fun n : ℤ ↦ (-1 : ℂ) ^ n) (fun n ↦ by rw [norm_zpow, norm_neg, norm_one, one_zpow])

/-- `auxFk g k` is invariant under shifts by `k * m` (`m : ℤ`). -/
theorem auxFk_add_int_mul (g : ℝ → ℂ) (k : ℕ) (x : ℝ) (m : ℤ) :
    auxFk g k (x + (k : ℝ) * (m : ℝ)) = auxFk g k x := by
  simp only [auxFk_apply]
  rw [← (Equiv.addRight m).tsum_eq (fun n : ℤ ↦ g (x + (k : ℝ) * (m : ℝ) - (k : ℝ) * (n : ℝ)))]
  exact tsum_congr fun n ↦ by simp only [Equiv.coe_addRight, Int.cast_add]; congr 1; ring

/-- Lemma 4.1 `(A₁)`: `auxFk g k` is `k`-periodic. -/
theorem auxFk_add_nat (g : ℝ → ℂ) (k : ℕ) (x : ℝ) :
    auxFk g k (x + (k : ℝ)) = auxFk g k x := by
  simpa only [Int.cast_one, mul_one] using auxFk_add_int_mul g k x 1

/-- Lemma 4.1 `(A₂)`: when `g` is odd, `auxFk g k` is odd. -/
theorem auxFk_neg_of_odd {g : ℝ → ℂ} (hodd : Function.Odd g) (k : ℕ) (x : ℝ) :
    auxFk g k (-x) = -auxFk g k x := by
  simp only [auxFk_apply]
  rw [← tsum_neg, ← (Equiv.neg ℤ).tsum_eq (fun n : ℤ ↦ -g (x - (k : ℝ) * (n : ℝ)))]
  exact tsum_congr fun n ↦ by
    simp only [Equiv.neg_apply, Int.cast_neg]
    rw [show -x - (k : ℝ) * (n : ℝ) = -(x - (k : ℝ) * -(n : ℝ)) by ring, hodd]

/-- Lemma 4.1 `(A₃)`: when `g` is odd, `auxFk g k (-x + k / 2) = -auxFk g k (x + k / 2)`. -/
theorem auxFk_neg_add_half_of_odd {g : ℝ → ℂ} (hodd : Function.Odd g) (k : ℕ) (x : ℝ) :
    auxFk g k (-x + (k : ℝ) / 2) = -auxFk g k (x + (k : ℝ) / 2) := by
  rw [show -x + (k : ℝ) / 2 = -(x - (k : ℝ) / 2) by ring, auxFk_neg_of_odd hodd]
  congr 1; rw [← auxFk_add_nat g k (x - (k : ℝ) / 2)]; congr 1; ring

private lemma complex_eq_zero_of_eq_neg {z : ℂ} (h : z = -z) : z = 0 := by
  linear_combination (1 / 2 : ℂ) * h

/-- Lemma 4.1 `(A₄)` (first half): when `g` is odd, `auxFk g k (k * n) = 0`. -/
theorem auxFk_mul_int_eq_zero_of_odd {g : ℝ → ℂ} (hodd : Function.Odd g) (k : ℕ) (n : ℤ) :
    auxFk g k ((k : ℝ) * (n : ℝ)) = 0 := by
  rw [show (k : ℝ) * (n : ℝ) = 0 + (k : ℝ) * (n : ℝ) by ring, auxFk_add_int_mul]
  have h0 := auxFk_neg_of_odd hodd k 0; rw [neg_zero] at h0; exact complex_eq_zero_of_eq_neg h0

/-- Lemma 4.1 `(A₄)` (second half): when `g` is odd, `auxFk g k (k / 2 + k * n) = 0`. -/
theorem auxFk_half_add_mul_int_eq_zero_of_odd {g : ℝ → ℂ} (hodd : Function.Odd g) (k : ℕ)
    (n : ℤ) : auxFk g k ((k : ℝ) / 2 + (k : ℝ) * (n : ℝ)) = 0 := by
  rw [auxFk_add_int_mul]
  have h0 := auxFk_neg_add_half_of_odd hodd k 0; rw [neg_zero, zero_add] at h0
  exact complex_eq_zero_of_eq_neg h0

private lemma mod_toNat_lt {k : ℕ} (hk : 0 < k) (m : ℤ) : (m % (k : ℤ)).toNat < k := by
  have := Int.emod_lt_of_pos m (by positivity : (0 : ℤ) < k)
  have := Int.emod_nonneg m (by positivity : (k : ℤ) ≠ 0); omega

private lemma shiftSeries_block_mod {g : ℝ → ℂ} (hg : Gabor.MemWienerShiftSpace g)
    {k : ℕ} (hk : 0 < k) {w : ℤ → ℂ} (hw : ∀ n : ℤ, ‖w n‖ = 1) (α : Fin k → ℂ) (x : ℝ) :
    Gabor.shiftSeries g
        (fun m : ℤ ↦ w (m / (k : ℤ)) * α ⟨(m % (k : ℤ)).toNat, mod_toNat_lt hk m⟩) x =
      ∑ j : Fin k, α j * ∑' n : ℤ, w n * g (x - (j.1 : ℝ) - (k : ℝ) * (n : ℝ)) := by
  let cj : Fin k → ℤ → ℂ := fun j m ↦
    if m % (k : ℤ) = (j.1 : ℤ) then w (m / (k : ℤ)) * α j else 0
  have hcj_bdd : ∀ j : Fin k, BddAbove (Set.range fun m : ℤ ↦ ‖cj j m‖) := fun j ↦
    ⟨‖α j‖, by rintro _ ⟨m, rfl⟩; dsimp only [cj]; split_ifs <;> simp [hw]⟩
  have hsum_j : ∀ j : Fin k, (∑' m : ℤ, cj j m * g (x - (m : ℝ))) =
      α j * ∑' n : ℤ, w n * g (x - (j.1 : ℝ) - (k : ℝ) * (n : ℝ)) := fun j ↦ by
    rw [← tsum_mul_left]
    refine tsum_eq_tsum_of_ne_zero_bij (f := fun m : ℤ ↦ cj j m * g (x - (m : ℝ)))
      (g := fun n : ℤ ↦ α j * (w n * g (x - (j.1 : ℝ) - (k : ℝ) * (n : ℝ))))
      (fun n ↦ (k : ℤ) * n.1 + (j.1 : ℤ))
      (fun _ _ h ↦ Subtype.ext
        (mul_left_cancel₀ (by positivity : (k : ℤ) ≠ 0) (add_right_cancel h)))
      (fun m hm ↦ ?_) (fun ⟨n, _⟩ ↦ ?_)
    · rw [Function.mem_support] at hm
      by_cases hmod : m % (k : ℤ) = (j.1 : ℤ)
      · have hdec : m = (k : ℤ) * (m / (k : ℤ)) + (j.1 : ℤ) := by
          have := Int.emod_add_mul_ediv m (k : ℤ); omega
        refine ⟨⟨m / (k : ℤ), Function.mem_support.mpr fun h0 ↦ hm ?_⟩, hdec.symm⟩
        dsimp only [cj]; rw [ite_eq_left_iff.mpr fun hn ↦ absurd hmod hn]
        rw [show (m : ℝ) = (k : ℝ) * ((m / (k : ℤ) : ℤ) : ℝ) + (j.1 : ℝ) by exact_mod_cast hdec,
          show x - ((k : ℝ) * ((m / (k : ℤ) : ℤ) : ℝ) + (j.1 : ℝ)) =
            x - (j.1 : ℝ) - (k : ℝ) * ((m / (k : ℤ) : ℤ) : ℝ) by ring]
        linear_combination h0
      · exact absurd (by dsimp only [cj]; simp [hmod]) hm
    · have hjlt : (j.1 : ℤ) < (k : ℤ) := by exact_mod_cast j.2
      have hmod : ((k : ℤ) * n + (j.1 : ℤ)) % (k : ℤ) = (j.1 : ℤ) := by
        rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by positivity) hjlt]
      have hdiv : ((k : ℤ) * n + (j.1 : ℤ)) / (k : ℤ) = n := by
        rw [add_comm, Int.add_mul_ediv_left _ _ (by positivity : (k : ℤ) ≠ 0),
          Int.ediv_eq_zero_of_lt (by positivity) hjlt, zero_add]
      dsimp only [cj]; rw [ite_eq_left_iff.mpr fun hn ↦ absurd hmod hn, hdiv]; push_cast
      rw [show x - ((k : ℝ) * (n : ℝ) + (j.1 : ℝ)) = x - (j.1 : ℝ) - (k : ℝ) * (n : ℝ) by ring]
      ring
  have hsum_eq : (fun m : ℤ ↦ (w (m / (k : ℤ)) * α ⟨(m % (k : ℤ)).toNat, mod_toNat_lt hk m⟩) *
        g (x - (m : ℝ))) = fun m : ℤ ↦ ∑ j : Fin k, cj j m * g (x - (m : ℝ)) := by
    funext m; rw [← Finset.sum_mul]; congr 1
    let j₀ : Fin k := ⟨(m % (k : ℤ)).toNat, mod_toNat_lt hk m⟩
    have hm_nn : 0 ≤ m % (k : ℤ) := Int.emod_nonneg m (by positivity)
    have hj₀ : ∀ j : Fin k, cj j m = if j = j₀ then w (m / (k : ℤ)) * α j₀ else 0 := fun j ↦ by
      dsimp only [cj]; split_ifs with h1 h2 h2
      · rw [Fin.ext (show j.1 = j₀.1 by dsimp only [j₀]; omega)]
      · exact absurd (Fin.ext (by dsimp only [j₀]; omega)) h2
      · subst h2; dsimp only [j₀] at h1; omega
      · rfl
    simp_rw [hj₀]
    rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ j₀) h]
  rw [Gabor.shiftSeries_apply, hsum_eq, Summable.tsum_finsetSum fun j _ ↦
    Gabor.summable_shiftSeries_of_bdd hg (hcj_bdd j) x]
  exact Finset.sum_congr rfl fun j _ ↦ hsum_j j

private lemma linearIndependent_block_shifts {g : ℝ → ℂ} (hg : Gabor.IsContWiener g)
    (hstab : Gabor.HasStableIntegerShifts g) {k : ℕ} (hk : 0 < k)
    {w : ℤ → ℂ} (hw : ∀ n : ℤ, ‖w n‖ = 1) (hw0 : w 0 = 1) :
    LinearIndependent ℂ
      (fun j : Fin k ↦ fun x : ℝ ↦ ∑' n : ℤ, w n * g (x - (j.1 : ℝ) - (k : ℝ) * (n : ℝ))) := by
  rw [Fintype.linearIndependent_iff]; intro α hzero
  let c : ℤ → ℂ := fun m ↦ w (m / (k : ℤ)) * α ⟨(m % (k : ℤ)).toNat, mod_toNat_lt hk m⟩
  let c_lp : lp (fun _ : ℤ ↦ ℂ) ⊤ := ⟨c, memℓp_infty_iff.mpr ⟨∑ j : Fin k, ‖α j‖, by
    rintro _ ⟨m, rfl⟩; dsimp only [c]; rw [norm_mul, hw, one_mul]
    exact Finset.single_le_sum (fun j _ ↦ norm_nonneg (α j)) (Finset.mem_univ _)⟩⟩
  have hshift_zero : ∀ x : ℝ, Gabor.shiftSeries g c_lp x = 0 := fun x ↦ by
    change Gabor.shiftSeries g c x = 0
    rw [shiftSeries_block_mod hg.memWienerShiftSpace hk hw α x]
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hzero x
  obtain ⟨A, _, hApos, _, hbounds⟩ := Gabor.HasStableShiftsLp.iSup_bounds_of_top
    hg.continuous hg.memWienerShiftSpace (hstab.hasStableShiftsLp le_top)
  have hle0 : A * ‖c_lp‖ ≤ 0 := by
    have hsup : (⨆ x : ℝ, ‖Gabor.shiftSeries g c_lp x‖) = 0 := by
      simp only [hshift_zero, norm_zero, ciSup_const]
    linarith [(hbounds c_lp).1]
  have hclp0 : c_lp = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg c_lp])
  intro j
  have hcj : c_lp (j.1 : ℤ) = 0 := by rw [hclp0]; rfl
  change w ((j.1 : ℤ) / (k : ℤ)) * α ⟨((j.1 : ℤ) % (k : ℤ)).toNat, _⟩ = 0 at hcj
  have hdiv : ((j.1 : ℤ) / (k : ℤ)) = 0 :=
    Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast j.2)
  have hmod : ((j.1 : ℤ) % (k : ℤ)).toNat = j.1 := by
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.2), Int.toNat_natCast]
  rw [hdiv, hw0, one_mul] at hcj
  rwa [show (⟨((j.1 : ℤ) % (k : ℤ)).toNat, _⟩ : Fin k) = j from Fin.ext hmod] at hcj

/-- Lemma 4.1 `(A₅)`: when `g ∈ W₀` has stable integer shifts and `k > 0`, the `k` translates
`x ↦ auxFk g k (x - j)` (`j : Fin k`) are `ℂ`-linearly independent. -/
theorem linearIndependent_auxFk_shifts {g : ℝ → ℂ} (hg : Gabor.IsContWiener g)
    (hstab : Gabor.HasStableIntegerShifts g) {k : ℕ} (hk : 0 < k) :
    LinearIndependent ℂ (fun j : Fin k ↦ fun x : ℝ ↦ auxFk g k (x - (j.1 : ℝ))) := by
  simpa only [one_mul, auxFk_apply] using
    linearIndependent_block_shifts hg hstab hk (w := fun _ ↦ 1) (fun _ ↦ norm_one) rfl

/-- Bundled **Lemma 4.1**: properties `(A₁)`--`(A₅)` of `auxFk g k` for an odd continuous
Wiener window `g` with stable integer shifts and `k > 0`. -/
theorem lem_f_k_properties {g : ℝ → ℂ} (hg : Gabor.IsContWiener g)
    (hstab : Gabor.HasStableIntegerShifts g) (hodd : Function.Odd g) {k : ℕ} (hk : 0 < k) :
    (∀ x : ℝ, auxFk g k (x + (k : ℝ)) = auxFk g k x) ∧
      (∀ x : ℝ, auxFk g k (-x) = -auxFk g k x) ∧
      (∀ x : ℝ, auxFk g k (-x + (k : ℝ) / 2) = -auxFk g k (x + (k : ℝ) / 2)) ∧
      (∀ n : ℤ, auxFk g k ((k : ℝ) * (n : ℝ)) = 0 ∧
        auxFk g k ((k : ℝ) / 2 + (k : ℝ) * (n : ℝ)) = 0) ∧
      LinearIndependent ℂ (fun j : Fin k ↦ fun x : ℝ ↦ auxFk g k (x - (j.1 : ℝ))) :=
  ⟨auxFk_add_nat g k, auxFk_neg_of_odd hodd k, auxFk_neg_add_half_of_odd hodd k,
    fun n ↦ ⟨auxFk_mul_int_eq_zero_of_odd hodd k n,
      auxFk_half_add_mul_int_eq_zero_of_odd hodd k n⟩,
    linearIndependent_auxFk_shifts hg hstab hk⟩

/-- Symmetric family `ℳ_e` of `k / 2 + 1` functions built from `auxFk g k` when `k` is even. -/
def oddEvenFamily (g : ℝ → ℂ) (k : ℕ) : Fin (k / 2 + 1) → ℝ → ℂ := fun j x ↦
  if j.1 = 0 then auxFk g k x
  else if j.1 = k / 2 then auxFk g k (x - (k : ℝ) / 2)
  else auxFk g k (x - (j.1 : ℝ)) + auxFk g k (x - (k : ℝ) + (j.1 : ℝ))

/-- Definitional equation for `oddEvenFamily`. -/
theorem oddEvenFamily_def (g : ℝ → ℂ) (k : ℕ) :
    oddEvenFamily g k = fun j x ↦
      if j.1 = 0 then auxFk g k x
      else if j.1 = k / 2 then auxFk g k (x - (k : ℝ) / 2)
      else auxFk g k (x - (j.1 : ℝ)) + auxFk g k (x - (k : ℝ) + (j.1 : ℝ)) := by rfl

/-- Evaluation formula for `oddEvenFamily`. -/
@[simp, grind =] theorem oddEvenFamily_apply (g : ℝ → ℂ) (k : ℕ) (j : Fin (k / 2 + 1)) (x : ℝ) :
    oddEvenFamily g k j x =
      if j.1 = 0 then auxFk g k x
      else if j.1 = k / 2 then auxFk g k (x - (k : ℝ) / 2)
      else auxFk g k (x - (j.1 : ℝ)) + auxFk g k (x - (k : ℝ) + (j.1 : ℝ)) := by rfl

/-- Symmetric family `ℳ_o` of `(k + 1) / 2` functions built from `auxFk g k` when `k` is odd. -/
def oddOddFamily (g : ℝ → ℂ) (k : ℕ) : Fin ((k + 1) / 2) → ℝ → ℂ := fun j x ↦
  if j.1 = 0 then auxFk g k x
  else auxFk g k (x - (j.1 : ℝ)) + auxFk g k (x - (k : ℝ) + (j.1 : ℝ))

/-- Definitional equation for `oddOddFamily`. -/
theorem oddOddFamily_def (g : ℝ → ℂ) (k : ℕ) :
    oddOddFamily g k = fun j x ↦
      if j.1 = 0 then auxFk g k x
      else auxFk g k (x - (j.1 : ℝ)) + auxFk g k (x - (k : ℝ) + (j.1 : ℝ)) := by rfl

/-- Evaluation formula for `oddOddFamily`. -/
@[simp, grind =] theorem oddOddFamily_apply (g : ℝ → ℂ) (k : ℕ) (j : Fin ((k + 1) / 2)) (x : ℝ) :
    oddOddFamily g k j x =
      if j.1 = 0 then auxFk g k x
      else auxFk g k (x - (j.1 : ℝ)) + auxFk g k (x - (k : ℝ) + (j.1 : ℝ)) := by rfl

/-- **Corollary 4.2 `(i)`**: for even `k > 0`, `oddEvenFamily g k` is `ℂ`-linearly
independent. -/
theorem cor_claim_linear_indep_even {g : ℝ → ℂ} (hg : Gabor.IsContWiener g)
    (hstab : Gabor.HasStableIntegerShifts g) {k : ℕ} (hk : 0 < k) (heven_k : Even k) :
    LinearIndependent ℂ (oddEvenFamily g k) := by
  classical
  have hkdiv2 : 2 * (k / 2) = k := by obtain ⟨m, rfl⟩ := heven_k; omega
  have hhalf : (k : ℝ) / 2 = ((k / 2 : ℕ) : ℝ) := by
    obtain ⟨m, rfl⟩ := heven_k; rw [show (m + m) / 2 = m by omega]; push_cast; ring
  let idxOf : Fin k → Fin (k / 2 + 1) := fun i ↦
    ⟨if i.1 ≤ k / 2 then i.1 else k - i.1, by have := i.2; split_ifs <;> omega⟩
  rw [Fintype.linearIndependent_iff]; intro a hzero
  have hsum_eq : ∑ j : Fin (k / 2 + 1), a j • oddEvenFamily g k j =
      ∑ i : Fin k, a (idxOf i) • (fun x : ℝ ↦ auxFk g k (x - (i.1 : ℝ))) := by
    ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (g := idxOf) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [oddEvenFamily_apply]
    by_cases h0 : j.1 = 0
    · have hfib : Finset.univ.filter (fun i : Fin k ↦ idxOf i = j) = {⟨0, hk⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, idxOf]; have := i.2; split_ifs <;> omega
      have hj0 : idxOf ⟨0, hk⟩ = j := Fin.ext (by dsimp only [idxOf]; simp [h0])
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h, hfib, Finset.sum_singleton, hj0]; simp
    · by_cases hmid : j.1 = k / 2
      · have hfib : Finset.univ.filter (fun i : Fin k ↦ idxOf i = j) = {⟨k / 2, by omega⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, idxOf]; have := i.2; split_ifs <;> omega
        have hjmid : idxOf ⟨k / 2, by omega⟩ = j := Fin.ext (by dsimp only [idxOf]; simp [hmid])
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0,
          ite_eq_left_iff.mpr fun h ↦ absurd hmid h, hfib, Finset.sum_singleton, hjmid, hhalf]
      · have i₁_lt : j.1 < k := by have := j.2; omega
        have i₂_lt : k - j.1 < k := by omega
        have hfib : Finset.univ.filter (fun i : Fin k ↦ idxOf i = j) =
            {⟨j.1, i₁_lt⟩, ⟨k - j.1, i₂_lt⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, idxOf]; have := i.2; have := j.2; split_ifs <;> omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, ite_eq_right_iff.mpr fun h ↦ absurd h hmid,
          hfib, Finset.sum_pair (fun h ↦ by have := Fin.mk.inj h; have := j.2; omega),
          show idxOf ⟨j.1, i₁_lt⟩ = j from
            Fin.ext (by dsimp only [idxOf]; have := j.2; split_ifs <;> omega),
          show idxOf ⟨k - j.1, i₂_lt⟩ = j from
            Fin.ext (by dsimp only [idxOf]; have := j.2; split_ifs <;> omega)]
        dsimp only; rw [Nat.cast_sub i₁_lt.le,
          show x - ((k : ℝ) - (j.1 : ℝ)) = x - (k : ℝ) + (j.1 : ℝ) by ring]; ring
  have hb0 := (Fintype.linearIndependent_iff.mp (linearIndependent_auxFk_shifts hg hstab hk))
    (fun i ↦ a (idxOf i)) (hsum_eq ▸ hzero)
  intro j; have hj := hb0 ⟨j.1, by have := j.2; omega⟩
  rwa [show idxOf ⟨j.1, by have := j.2; omega⟩ = j from
    Fin.ext (ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_iff.mp j.2) h)] at hj

private lemma linearIndependent_odd_paired {F : ℝ → ℂ} {k : ℕ} (hodd_k : Odd k)
    (hli : LinearIndependent ℂ (fun i : Fin k ↦ fun x : ℝ ↦ F (x - (i.1 : ℝ)))) (s : ℂ) :
    LinearIndependent ℂ (fun j : Fin ((k + 1) / 2) ↦ fun x : ℝ ↦
      if j.1 = 0 then F x else F (x - (j.1 : ℝ)) + s * F (x - (k : ℝ) + (j.1 : ℝ))) := by
  classical
  have hk : 0 < k := hodd_k.pos
  have hkdiv : 2 * ((k + 1) / 2) = k + 1 := by obtain ⟨m, rfl⟩ := hodd_k; omega
  let idxOf : Fin k → Fin ((k + 1) / 2) := fun i ↦
    ⟨if i.1 < (k + 1) / 2 then i.1 else k - i.1, by have := i.2; split_ifs <;> omega⟩
  let coeffOf : (Fin ((k + 1) / 2) → ℂ) → Fin k → ℂ := fun a i ↦
    if i.1 < (k + 1) / 2 then a (idxOf i) else s * a (idxOf i)
  rw [Fintype.linearIndependent_iff]; intro a hzero
  have hsum_eq : (∑ j : Fin ((k + 1) / 2), a j • (fun x : ℝ ↦
        if j.1 = 0 then F x else F (x - (j.1 : ℝ)) + s * F (x - (k : ℝ) + (j.1 : ℝ)))) =
      ∑ i : Fin k, (coeffOf a i) • (fun x : ℝ ↦ F (x - (i.1 : ℝ))) := by
    ext x; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (g := idxOf) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h0 : j.1 = 0
    · have hfib : Finset.univ.filter (fun i : Fin k ↦ idxOf i = j) = {⟨0, hk⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, idxOf]; have := i.2; split_ifs <;> omega
      have h0lt : 0 < (k + 1) / 2 := by omega
      have hj0 : idxOf ⟨0, hk⟩ = j := Fin.ext (by dsimp only [idxOf]; simp [h0lt, h0])
      simp [h0, hfib, coeffOf, h0lt, hj0]
    · have i₁_lt : j.1 < k := by have := j.2; omega
      have i₂_lt : k - j.1 < k := by omega
      have hnlt : ¬ k - j.1 < (k + 1) / 2 := by have := j.2; omega
      have hfib : Finset.univ.filter (fun i : Fin k ↦ idxOf i = j) =
          {⟨j.1, i₁_lt⟩, ⟨k - j.1, i₂_lt⟩} := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, idxOf]; have := i.2; have := j.2; split_ifs <;> omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, hfib,
        Finset.sum_pair (fun h ↦ by have := Fin.mk.inj h; have := j.2; omega)]
      dsimp only [coeffOf]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd j.2 h, ite_eq_right_iff.mpr fun h ↦ absurd h hnlt,
        show idxOf ⟨j.1, i₁_lt⟩ = j from
          Fin.ext (by dsimp only [idxOf]; exact ite_eq_left_iff.mpr fun h ↦ absurd j.2 h),
        show idxOf ⟨k - j.1, i₂_lt⟩ = j from
          Fin.ext (by dsimp only [idxOf]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnlt]; omega),
        Nat.cast_sub i₁_lt.le, show x - ((k : ℝ) - (j.1 : ℝ)) = x - (k : ℝ) + (j.1 : ℝ) by ring]
      ring
  have hb0 := (Fintype.linearIndependent_iff.mp hli) (coeffOf a) (hsum_eq ▸ hzero)
  intro j; have hj := hb0 ⟨j.1, by have := j.2; omega⟩
  dsimp only [coeffOf, idxOf] at hj; rw [ite_eq_left_iff.mpr fun h ↦ absurd j.2 h] at hj
  rwa [show (⟨if j.1 < (k + 1) / 2 then j.1 else k - j.1, _⟩ : Fin ((k + 1) / 2)) = j from
    Fin.ext (ite_eq_left_iff.mpr fun h ↦ absurd j.2 h)] at hj

/-- **Corollary 4.2 `(ii)`**: for odd `k`, `oddOddFamily g k` is `ℂ`-linearly independent. -/
theorem cor_claim_linear_indep_odd {g : ℝ → ℂ} (hg : Gabor.IsContWiener g)
    (hstab : Gabor.HasStableIntegerShifts g) {k : ℕ} (hodd_k : Odd k) :
    LinearIndependent ℂ (oddOddFamily g k) := by
  simpa only [one_mul, oddOddFamily_def] using
    linearIndependent_odd_paired hodd_k (linearIndependent_auxFk_shifts hg hstab hodd_k.pos) 1

/-! ### 4. Properties of `φ_k` and `f_k` for even generators (Lemma 4.3 & Corollary 4.4) -/

/-- `auxPhik g k` transforms by `(-1)^m` under shifts by `k * m` (`m : ℤ`). -/
theorem auxPhik_add_int_mul (g : ℝ → ℂ) (k : ℕ) (x : ℝ) (m : ℤ) :
    auxPhik g k (x + (k : ℝ) * (m : ℝ)) = (-1 : ℂ) ^ m * auxPhik g k x := by
  simp only [auxPhik_apply, ← tsum_mul_left]
  rw [← (Equiv.addRight m).tsum_eq
    (fun n : ℤ ↦ (-1 : ℂ) ^ n * g (x + (k : ℝ) * (m : ℝ) - (k : ℝ) * (n : ℝ)))]
  exact tsum_congr fun n ↦ by
    simp only [Equiv.coe_addRight, Int.cast_add]
    rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), mul_comm ((-1 : ℂ) ^ n) _, mul_assoc]; congr 3; ring

/-- Lemma 4.3 `(B₁)` (first part): `auxPhik g k (x + k) = -auxPhik g k x`. -/
theorem auxPhik_add_nat (g : ℝ → ℂ) (k : ℕ) (x : ℝ) :
    auxPhik g k (x + (k : ℝ)) = -auxPhik g k x := by
  simpa only [Int.cast_one, mul_one, zpow_one, neg_one_mul] using auxPhik_add_int_mul g k x 1

/-- Lemma 4.3 `(B₁)` (second part): `auxPhik g k` is `2k`-periodic. -/
theorem auxPhik_add_two_mul_nat (g : ℝ → ℂ) (k : ℕ) (x : ℝ) :
    auxPhik g k (x + 2 * (k : ℝ)) = auxPhik g k x := by
  rw [show x + 2 * (k : ℝ) = (x + (k : ℝ)) + (k : ℝ) by ring,
    auxPhik_add_nat, auxPhik_add_nat, neg_neg]

/-- Lemma 4.3 `(B₂)`: when `g` is even, `auxPhik g k` is even. -/
theorem auxPhik_neg_of_even {g : ℝ → ℂ} (heven : Function.Even g) (k : ℕ) (x : ℝ) :
    auxPhik g k (-x) = auxPhik g k x := by
  simp only [auxPhik_apply]
  rw [← (Equiv.neg ℤ).tsum_eq (fun n : ℤ ↦ (-1 : ℂ) ^ n * g (x - (k : ℝ) * (n : ℝ)))]
  exact tsum_congr fun n ↦ by
    simp only [Equiv.neg_apply, Int.cast_neg]
    rw [zpow_neg, ← inv_zpow, inv_neg, inv_one,
      show -x - (k : ℝ) * (n : ℝ) = -(x - (k : ℝ) * -(n : ℝ)) by ring, heven]

/-- Lemma 4.3 `(B₃)`: when `g` is even, `auxPhik g k (-x + k / 2) = -auxPhik g k (x + k / 2)`. -/
theorem auxPhik_neg_add_half_of_even {g : ℝ → ℂ} (heven : Function.Even g) (k : ℕ) (x : ℝ) :
    auxPhik g k (-x + (k : ℝ) / 2) = -auxPhik g k (x + (k : ℝ) / 2) := by
  rw [show -x + (k : ℝ) / 2 = -(x - (k : ℝ) / 2) by ring, auxPhik_neg_of_even heven]
  have h := auxPhik_add_nat g k (x - (k : ℝ) / 2)
  rw [show x - (k : ℝ) / 2 + (k : ℝ) = x + (k : ℝ) / 2 by ring] at h; linear_combination h

/-- Lemma 4.3 `(B₄)`: when `g` is even, `auxPhik g k (k / 2 + k * n) = 0`. -/
theorem auxPhik_half_add_mul_int_eq_zero_of_even {g : ℝ → ℂ} (heven : Function.Even g) (k : ℕ)
    (n : ℤ) : auxPhik g k ((k : ℝ) / 2 + (k : ℝ) * (n : ℝ)) = 0 := by
  rw [auxPhik_add_int_mul]; have h0 := auxPhik_neg_add_half_of_even heven k 0
  rw [neg_zero, zero_add] at h0; rw [complex_eq_zero_of_eq_neg h0, mul_zero]

/-- Lemma 4.3 `(B₅)`: when `g ∈ W₀` has stable integer shifts and `k > 0`, the `k` translates
`x ↦ auxPhik g k (x - j)` (`j : Fin k`) are `ℂ`-linearly independent. -/
theorem linearIndependent_auxPhik_shifts {g : ℝ → ℂ} (hg : Gabor.IsContWiener g)
    (hstab : Gabor.HasStableIntegerShifts g) {k : ℕ} (hk : 0 < k) :
    LinearIndependent ℂ (fun j : Fin k ↦ fun x : ℝ ↦ auxPhik g k (x - (j.1 : ℝ))) := by
  simpa only [auxPhik_apply] using linearIndependent_block_shifts hg hstab hk
    (w := fun n : ℤ ↦ (-1 : ℂ) ^ n) (fun n ↦ by rw [norm_zpow, norm_neg, norm_one, one_zpow]) rfl

/-- Lemma 4.3 `(C₂)`: when `g` is even, `auxFk g k` is even. -/
theorem auxFk_neg_of_even {g : ℝ → ℂ} (heven : Function.Even g) (k : ℕ) (x : ℝ) :
    auxFk g k (-x) = auxFk g k x := by
  simp only [auxFk_apply]
  rw [← (Equiv.neg ℤ).tsum_eq (fun n : ℤ ↦ g (x - (k : ℝ) * (n : ℝ)))]
  exact tsum_congr fun n ↦ by
    simp only [Equiv.neg_apply, Int.cast_neg]
    rw [show -x - (k : ℝ) * (n : ℝ) = -(x - (k : ℝ) * -(n : ℝ)) by ring, heven]

/-- Bundled **Lemma 4.3**: properties `(B₁)`--`(B₅)` of `auxPhik g k` and `(C₁)`--`(C₃)` of
`auxFk g k` for an even continuous Wiener window `g` with stable integer shifts and `k > 0`. -/
theorem lem_fk_phi_k {g : ℝ → ℂ} (hg : Gabor.IsContWiener g)
    (hstab : Gabor.HasStableIntegerShifts g) (heven : Function.Even g) {k : ℕ} (hk : 0 < k) :
    ((∀ x : ℝ, auxPhik g k (x + (k : ℝ)) = -auxPhik g k x ∧
        auxPhik g k (x + 2 * (k : ℝ)) = auxPhik g k x) ∧
      (∀ x : ℝ, auxPhik g k (-x) = auxPhik g k x) ∧
      (∀ x : ℝ, auxPhik g k (-x + (k : ℝ) / 2) = -auxPhik g k (x + (k : ℝ) / 2)) ∧
      (∀ n : ℤ, auxPhik g k ((k : ℝ) / 2 + (k : ℝ) * (n : ℝ)) = 0) ∧
      LinearIndependent ℂ (fun j : Fin k ↦ fun x : ℝ ↦ auxPhik g k (x - (j.1 : ℝ)))) ∧
      ((∀ x : ℝ, auxFk g k (x + (k : ℝ)) = auxFk g k x) ∧
        (∀ x : ℝ, auxFk g k (-x) = auxFk g k x) ∧
        LinearIndependent ℂ (fun j : Fin k ↦ fun x : ℝ ↦ auxFk g k (x - (j.1 : ℝ)))) :=
  ⟨⟨fun x ↦ ⟨auxPhik_add_nat g k x, auxPhik_add_two_mul_nat g k x⟩, auxPhik_neg_of_even heven k,
      auxPhik_neg_add_half_of_even heven k, auxPhik_half_add_mul_int_eq_zero_of_even heven k,
      linearIndependent_auxPhik_shifts hg hstab hk⟩,
    ⟨auxFk_add_nat g k, auxFk_neg_of_even heven k, linearIndependent_auxFk_shifts hg hstab hk⟩⟩

/-- Antisymmetric family of `(k + 1) / 2` functions built from `auxPhik g k` when `k` is odd. -/
def evenOddFamily (g : ℝ → ℂ) (k : ℕ) : Fin ((k + 1) / 2) → ℝ → ℂ := fun j x ↦
  if j.1 = 0 then auxPhik g k x
  else auxPhik g k (x - (j.1 : ℝ)) - auxPhik g k (x - (k : ℝ) + (j.1 : ℝ))

/-- Definitional equation for `evenOddFamily`. -/
theorem evenOddFamily_def (g : ℝ → ℂ) (k : ℕ) :
    evenOddFamily g k = fun j x ↦ if j.1 = 0 then auxPhik g k x
      else auxPhik g k (x - (j.1 : ℝ)) - auxPhik g k (x - (k : ℝ) + (j.1 : ℝ)) := by rfl

/-- Evaluation formula for `evenOddFamily`. -/
@[simp, grind =] theorem evenOddFamily_apply (g : ℝ → ℂ) (k : ℕ) (j : Fin ((k + 1) / 2)) (x : ℝ) :
    evenOddFamily g k j x = if j.1 = 0 then auxPhik g k x
      else auxPhik g k (x - (j.1 : ℝ)) - auxPhik g k (x - (k : ℝ) + (j.1 : ℝ)) := by rfl

/-- **Corollary 4.4 `(i)`**: for odd `k`, `evenOddFamily g k` is `ℂ`-linearly independent. -/
theorem cor_phi_f_linear_independence_odd {g : ℝ → ℂ} (hg : Gabor.IsContWiener g)
    (hstab : Gabor.HasStableIntegerShifts g) {k : ℕ} (hodd_k : Odd k) :
    LinearIndependent ℂ (evenOddFamily g k) := by
  convert linearIndependent_odd_paired hodd_k
    (linearIndependent_auxPhik_shifts hg hstab hodd_k.pos) (-1) using 1
  ext j x; simp only [evenOddFamily_apply]; split_ifs <;> ring

/-- **Corollary 4.4 `(ii)`**: for even `k > 0`, `oddEvenFamily g k` is `ℂ`-linearly
independent. -/
theorem cor_phi_f_linear_independence_even {g : ℝ → ℂ} (hg : Gabor.IsContWiener g)
    (hstab : Gabor.HasStableIntegerShifts g) {k : ℕ} (hk : 0 < k) (heven_k : Even k) :
    LinearIndependent ℂ (oddEvenFamily g k) :=
  cor_claim_linear_indep_even hg hstab hk heven_k

end Papers.arxiv_2606_31450
