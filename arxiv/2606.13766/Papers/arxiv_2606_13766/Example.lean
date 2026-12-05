module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Thomas Schürmann, "Non-Simple T-Prescriptions Yield T-Complexity Gains Infinitely Often",
arXiv:2606.13766 (v1), https://arxiv.org/abs/2606.13766.
Original paper copyright (c) 2026 Thomas Schürmann, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2606_13766.Defs

/-!
# Example 1: The First Binary Instance ($N = 4$)

This file formalizes Example 1 of Thomas Schürmann,
"Non-Simple T-Prescriptions Yield T-Complexity Gains Infinitely Often" (`arXiv:2606.13766v1`,
Section 3):

* On $\mathcal{A} = \{0, 1\}$ (`Fin 2`), the 2-step simple prescription $P_2 = ((0, 1), (1, 1))$
  (`binaryP2`) produces intermediate code $\{00, 01, 1\}$ after the first step, has
  $\ell_{\max}(P_2) = 3$, and has $C_{\mathrm{T}}(P_2) = 2$.
* Replacing the second copy factor by $2$ yields the valid non-simple prescription
  $\widehat{P}_2 = ((0, 1), (1, 2))$ (`binaryP2Hat`), which satisfies
  $\ell_{\max}(\widehat{P}_2) = 4$ and
  $C_{\mathrm{T}}(\widehat{P}_2) = 1 + \log_2 3 = \log_2 6 > 2$.
* No simple binary T-prescription of arity $m \ge 3$ has maximum codeword length at most $4$;
  every simple binary prescription with $\ell_{\max}(P) \le 4$ has at most $2$ steps and
  T-complexity at most $2 < C_{\mathrm{T}}(\widehat{P}_2)$. Moreover, every valid binary
  T-prescription with $\ell_{\max}(P) \le 3$ is matched or outperformed in T-complexity by a
  simple prescription of the exact same length, so $N = 4$ is the first occurrence.

## Main declarations

* `Papers.arxiv_2606_13766.binaryP2`, `Papers.arxiv_2606_13766.binaryP2Hat`
* `Papers.arxiv_2606_13766.tAugment_initialTCode_fin_two_zero`
* `Papers.arxiv_2606_13766.isSimpleTPrescription_binaryP2`,
  `Papers.arxiv_2606_13766.isTPrescription_binaryP2`,
  `Papers.arxiv_2606_13766.maxCodewordLength_binaryP2`,
  `Papers.arxiv_2606_13766.tComplexity_binaryP2`
* `Papers.arxiv_2606_13766.isTPrescription_binaryP2Hat`,
  `Papers.arxiv_2606_13766.not_isSimpleTPrescription_binaryP2Hat`,
  `Papers.arxiv_2606_13766.maxCodewordLength_binaryP2Hat`,
  `Papers.arxiv_2606_13766.tComplexity_binaryP2Hat`,
  `Papers.arxiv_2606_13766.tComplexity_binaryP2Hat_eq_logb_six`,
  `Papers.arxiv_2606_13766.two_lt_tComplexity_binaryP2Hat`
* `Papers.arxiv_2606_13766.four_le_sum_length_of_nodup_fin_two`,
  `Papers.arxiv_2606_13766.five_le_maxCodewordLength_of_isSimpleTPrescription_fin_two`,
  `Papers.arxiv_2606_13766.length_le_two_of_isSimpleTPrescription_maxCodewordLength_le_four`,
  `Papers.arxiv_2606_13766.tComplexity_le_two_of_isSimpleTPrescription_maxCodewordLength_le_four`,
  `Papers.arxiv_2606_13766.tComplexity_lt_binaryP2Hat_of_simple_le_four`,
  `Papers.arxiv_2606_13766.exists_isSimpleTPrescription_tComplexity_ge_of_le_three_fin_two`

## Source correspondence

* Section 3, Example 1: all declarations in this module.
-/

public section

namespace Papers.arxiv_2606_13766

open InformationTheory

/-! ### Definitions of $P_2$ and $\widehat{P}_2$ -/

/-- The 2-step simple binary T-prescription $P_2 = ((0, 1), (1, 1))$ over
$\mathcal{A} = \{0, 1\}$. -/
def binaryP2 : List (List (Fin 2) × ℕ) :=
  [([0], 1), ([1], 1)]

/-- Definitional expansion of `binaryP2`. -/
theorem binaryP2_def : binaryP2 = [([0], 1), ([1], 1)] := by
  rfl

/-- The 2-step non-simple binary T-prescription $\widehat{P}_2 = ((0, 1), (1, 2))$ over
$\mathcal{A} = \{0, 1\}$ obtained from $P_2$ by replacing the last copy factor by $2$. -/
def binaryP2Hat : List (List (Fin 2) × ℕ) :=
  [([0], 1), ([1], 2)]

/-- Definitional expansion of `binaryP2Hat`. -/
theorem binaryP2Hat_def : binaryP2Hat = [([0], 1), ([1], 2)] := by
  rfl

/-! ### First-step intermediate code $\{00, 01, 1\}$ -/

/-- After the first T-augmentation step at `[0]` with copy factor `1` starting from the binary
alphabet $\{0, 1\}$, the intermediate code is $\{00, 01, 1\}$. -/
theorem tAugment_initialTCode_fin_two_zero :
    tAugment (initialTCode (Fin 2)) [0] 1 = {[0, 0], [0, 1], [1]} := by
  rw [tAugment_def, initialTCode_def]
  decide

/-- The singleton codeword `[1]` belongs to $(\{0, 1\})_{(0)}^{(1)} = \{00, 01, 1\}$. -/
theorem singleton_one_mem_tAugment_initialTCode_fin_two_zero :
    ([1] : List (Fin 2)) ∈ tAugment (initialTCode (Fin 2)) [0] 1 := by
  rw [tAugment_initialTCode_fin_two_zero]
  decide

/-! ### Properties of $P_2 = ((0, 1), (1, 1))$ -/

/-- The prescription $P_2 = ((0, 1), (1, 1))$ is a valid binary T-prescription. -/
theorem isTPrescription_binaryP2 : IsTPrescription binaryP2 := by
  rw [binaryP2_def, isTPrescription_iff, isTPrescriptionFrom_cons, isTPrescriptionFrom_cons]
  exact ⟨singleton_mem_initialTCode 0, le_rfl,
    singleton_one_mem_tAugment_initialTCode_fin_two_zero, le_rfl,
    isTPrescriptionFrom_nil _⟩

/-- The prescription $P_2 = ((0, 1), (1, 1))$ is a simple binary T-prescription. -/
theorem isSimpleTPrescription_binaryP2 : IsSimpleTPrescription binaryP2 := by
  rw [isSimpleTPrescription_iff]
  refine ⟨isTPrescription_binaryP2, ?_⟩
  rw [binaryP2_def]
  decide

/-- The maximum codeword length of $P_2 = ((0, 1), (1, 1))$ is $\ell_{\max}(P_2) = 3$. -/
theorem maxCodewordLength_binaryP2 : maxCodewordLength binaryP2 = 3 := by
  rw [maxCodewordLength_eq_of_isSimpleTPrescription isSimpleTPrescription_binaryP2, binaryP2_def]
  rfl

/-- The T-complexity of $P_2 = ((0, 1), (1, 1))$ is $C_{\mathrm{T}}(P_2) = 2$. -/
theorem tComplexity_binaryP2 : tComplexity binaryP2 = 2 := by
  rw [tComplexity_eq_of_isSimpleTPrescription isSimpleTPrescription_binaryP2, binaryP2_def]
  norm_num

/-! ### Properties of $\widehat{P}_2 = ((0, 1), (1, 2))$ -/

/-- The prescription $\widehat{P}_2 = ((0, 1), (1, 2))$ is a valid binary T-prescription. -/
theorem isTPrescription_binaryP2Hat : IsTPrescription binaryP2Hat := by
  rw [binaryP2Hat_def, isTPrescription_iff, isTPrescriptionFrom_cons, isTPrescriptionFrom_cons]
  exact ⟨singleton_mem_initialTCode 0, le_rfl,
    singleton_one_mem_tAugment_initialTCode_fin_two_zero, by decide,
    isTPrescriptionFrom_nil _⟩

/-- The prescription $\widehat{P}_2 = ((0, 1), (1, 2))$ is not simple because its second step has
copy factor $2 \ne 1$. -/
theorem not_isSimpleTPrescription_binaryP2Hat : ¬IsSimpleTPrescription binaryP2Hat := by
  rw [isSimpleTPrescription_iff, binaryP2Hat_def]
  rintro ⟨-, h⟩
  have h2 : (([1] : List (Fin 2)), 2).2 = 1 := h ([1], 2) (by simp)
  contradiction

/-- The maximum codeword length of $\widehat{P}_2 = ((0, 1), (1, 2))$ is
$\ell_{\max}(\widehat{P}_2) = 4$. -/
theorem maxCodewordLength_binaryP2Hat : maxCodewordLength binaryP2Hat = 4 := by
  rw [maxCodewordLength_eq isTPrescription_binaryP2Hat, binaryP2Hat_def]
  rfl

/-- The T-complexity of $\widehat{P}_2 = ((0, 1), (1, 2))$ is
$C_{\mathrm{T}}(\widehat{P}_2) = 1 + \log_2 3$. -/
theorem tComplexity_binaryP2Hat : tComplexity binaryP2Hat = 1 + Real.logb 2 3 := by
  rw [binaryP2Hat_def, tComplexity_cons, tComplexity_cons, tComplexity_nil]
  have hlog2 : Real.logb 2 ((1 : ℝ) + 1) = 1 := by norm_num
  have h3 : ((2 : ℝ) + 1) = 3 := by norm_num
  simp [hlog2, h3]

/-- The T-complexity of $\widehat{P}_2 = ((0, 1), (1, 2))$ equals $\log_2 6$. -/
theorem tComplexity_binaryP2Hat_eq_logb_six : tComplexity binaryP2Hat = Real.logb 2 6 := by
  rw [tComplexity_binaryP2Hat]
  have h6 : (6 : ℝ) = 2 * 3 := by norm_num
  have hlog2 : Real.logb 2 2 = 1 := by norm_num
  rw [h6, Real.logb_mul (by norm_num) (by norm_num), hlog2]

/-- The T-complexity of $\widehat{P}_2 = ((0, 1), (1, 2))$ strictly exceeds $2$. -/
theorem two_lt_tComplexity_binaryP2Hat : (2 : ℝ) < tComplexity binaryP2Hat := by
  rw [tComplexity_binaryP2Hat_eq_logb_six, Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
  norm_num

/-! ### Lower bound on 3-step binary simple prescriptions and optimality for $N \le 3$ -/

private theorem eq_zero_or_eq_one_or_two_le_length_fin_two {w : List (Fin 2)} (hne : w ≠ []) :
    w = [0] ∨ w = [1] ∨ 2 ≤ w.length := by
  rcases w with _ | ⟨a, _ | ⟨b, tl⟩⟩
  · exact False.elim (hne rfl)
  · fin_cases a
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (by simp))

/-- Any duplicate-free list of at least $3$ nonempty binary words has total length at least
$1 + 1 + 2 = 4$, since there are only two binary words of length $1$ (`[0]` and `[1]`). -/
theorem four_le_sum_length_of_nodup_fin_two {L : List (List (Fin 2))}
    (hnd : L.Nodup) (hne : ∀ w ∈ L, w ≠ []) (hlen : 3 ≤ L.length) :
    4 ≤ (L.map List.length).sum := by
  rcases L with _ | ⟨w₁, _ | ⟨w₂, _ | ⟨w₃, tl⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    rcases hnd with ⟨⟨hw12, hw13, -⟩, ⟨hw23, -⟩, -⟩
    have h1ne : w₁ ≠ [] := hne w₁ (by simp)
    have h2ne : w₂ ≠ [] := hne w₂ (by simp)
    have h3ne : w₃ ≠ [] := hne w₃ (by simp)
    have h1pos : 1 ≤ w₁.length := List.length_pos_iff.mpr h1ne
    have h2pos : 1 ≤ w₂.length := List.length_pos_iff.mpr h2ne
    have h3pos : 1 ≤ w₃.length := List.length_pos_iff.mpr h3ne
    have h1 := eq_zero_or_eq_one_or_two_le_length_fin_two h1ne
    have h2 := eq_zero_or_eq_one_or_two_le_length_fin_two h2ne
    have h3 := eq_zero_or_eq_one_or_two_le_length_fin_two h3ne
    simp only [List.map_cons, List.sum_cons]
    rcases h1 with rfl | rfl | h1len <;>
      rcases h2 with rfl | rfl | h2len <;>
      rcases h3 with rfl | rfl | h3len <;>
      first | contradiction | omega

/-- Every simple binary T-prescription with at least $3$ steps has maximum codeword length at
least $5$. -/
theorem five_le_maxCodewordLength_of_isSimpleTPrescription_fin_two
    {P : List (List (Fin 2) × ℕ)} (hP : IsSimpleTPrescription P) (hm : 3 ≤ P.length) :
    5 ≤ maxCodewordLength P := by
  rw [maxCodewordLength_eq_of_isSimpleTPrescription hP]
  have hnd : (P.map Prod.fst).Nodup := isTPrescription_nodup_map_fst hP.isTPrescription
  have hne : ∀ w ∈ P.map Prod.fst, w ≠ [] := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨step, hstep, rfl⟩
    exact hP.isTPrescription.ne_nil_of_mem hstep
  have hlen : 3 ≤ (P.map Prod.fst).length := by simpa using hm
  have hsum : 4 ≤ ((P.map Prod.fst).map List.length).sum :=
    four_le_sum_length_of_nodup_fin_two hnd hne hlen
  rw [List.map_map] at hsum
  exact Nat.add_le_add_left hsum 1

/-- Every simple binary T-prescription with maximum codeword length at most $4$ has at most $2$
steps. -/
theorem length_le_two_of_isSimpleTPrescription_maxCodewordLength_le_four
    {P : List (List (Fin 2) × ℕ)} (hP : IsSimpleTPrescription P)
    (hlen : maxCodewordLength P ≤ 4) :
    P.length ≤ 2 := by
  by_contra h
  have h5 : 5 ≤ maxCodewordLength P :=
    five_le_maxCodewordLength_of_isSimpleTPrescription_fin_two hP (by omega)
  omega

/-- Every simple binary T-prescription with maximum codeword length at most $4$ has T-complexity at
most $2$. -/
theorem tComplexity_le_two_of_isSimpleTPrescription_maxCodewordLength_le_four
    {P : List (List (Fin 2) × ℕ)} (hP : IsSimpleTPrescription P)
    (hlen : maxCodewordLength P ≤ 4) :
    tComplexity P ≤ 2 := by
  rw [tComplexity_eq_of_isSimpleTPrescription hP]
  have hle : P.length ≤ 2 :=
    length_le_two_of_isSimpleTPrescription_maxCodewordLength_le_four hP hlen
  exact_mod_cast hle

/-- Every simple binary T-prescription with maximum codeword length at most $4$ has T-complexity
strictly less than $C_{\mathrm{T}}(\widehat{P}_2) = \log_2 6$. -/
theorem tComplexity_lt_binaryP2Hat_of_simple_le_four
    {P : List (List (Fin 2) × ℕ)} (hP : IsSimpleTPrescription P)
    (hlen : maxCodewordLength P ≤ 4) :
    tComplexity P < tComplexity binaryP2Hat :=
  (tComplexity_le_two_of_isSimpleTPrescription_maxCodewordLength_le_four hP hlen).trans_lt
    two_lt_tComplexity_binaryP2Hat

private theorem term_le_sum_mul_length {P : List (List (Fin 2) × ℕ)} {step : List (Fin 2) × ℕ}
    (hstep : step ∈ P) :
    step.2 * step.1.length ≤ (P.map fun s ↦ s.2 * s.1.length).sum := by
  induction P with
  | nil => cases hstep
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hstep with rfl | hmem
    · exact Nat.le_add_right _ _
    · exact (ih hmem).trans (Nat.le_add_left _ _)

/-- Every valid binary T-prescription with `maxCodewordLength P ≤ 3` has T-complexity bounded
above by a simple binary T-prescription of the exact same maximum codeword length. Thus $N = 4$ is
indeed the first occurrence of a non-simple gain. -/
theorem exists_isSimpleTPrescription_tComplexity_ge_of_le_three_fin_two
    {P : List (List (Fin 2) × ℕ)} (hP : IsTPrescription P) (hlen : maxCodewordLength P ≤ 3) :
    ∃ Q : List (List (Fin 2) × ℕ),
      IsSimpleTPrescription Q ∧ maxCodewordLength Q = maxCodewordLength P ∧
        tComplexity P ≤ tComplexity Q := by
  by_cases hsimp : ∀ step ∈ P, step.2 = 1
  · exact ⟨P, isSimpleTPrescription_iff.mpr ⟨hP, hsimp⟩, rfl, le_rfl⟩
  · push Not at hsimp
    obtain ⟨step, hstep, hkne1⟩ := hsimp
    have hkpos : 1 ≤ step.2 := hP.pos_of_mem hstep
    have hk2 : 2 ≤ step.2 := by omega
    have hlen_eq := maxCodewordLength_eq hP
    rcases P with _ | ⟨hd, _ | ⟨hd₂, tl₂⟩⟩
    · cases hstep
    · obtain rfl := List.mem_singleton.mp hstep
      have hhd_len : step.1.length = 1 :=
        length_eq_one_of_mem_initialTCode
          (isTPrescriptionFrom_cons.mp (isTPrescription_iff.mp hP)).1
      rw [List.map_singleton, List.sum_singleton, hhd_len, Nat.mul_one] at hlen_eq
      have hkd : step.2 = 2 := by omega
      have hmax_eq : maxCodewordLength [step] = 3 := by omega
      refine ⟨binaryP2, isSimpleTPrescription_binaryP2, hmax_eq ▸ maxCodewordLength_binaryP2, ?_⟩
      rw [tComplexity_singleton, hkd, tComplexity_binaryP2]
      have hlog3 : Real.logb 2 ((2 : ℝ) + 1) < 2 := by
        rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
        norm_num
      exact le_of_lt (by simpa using hlog3)
    · have h1 : 1 ≤ hd.2 := hP.pos_of_mem (by simp)
      have h2 : 1 ≤ hd₂.2 := hP.pos_of_mem (by simp)
      have hl1 : 1 ≤ hd.1.length := List.length_pos_iff.mpr (hP.ne_nil_of_mem (by simp))
      have hl2 : 1 ≤ hd₂.1.length := List.length_pos_iff.mpr (hP.ne_nil_of_mem (by simp))
      have hsl : 1 ≤ step.1.length := List.length_pos_iff.mpr (hP.ne_nil_of_mem hstep)
      have hsmul : 2 ≤ step.2 * step.1.length := Nat.mul_le_mul hk2 hsl
      have hsum_ge :
          3 ≤ ((hd :: hd₂ :: tl₂).map fun s ↦ s.2 * s.1.length).sum := by
        rcases List.mem_cons.mp hstep with rfl | hmem_tl
        · have : 1 ≤ hd₂.2 * hd₂.1.length := Nat.mul_le_mul h2 hl2
          simp only [List.map_cons, List.sum_cons]
          omega
        · rcases List.mem_cons.mp hmem_tl with rfl | hmem_tl2
          · have : 1 ≤ hd.2 * hd.1.length := Nat.mul_le_mul h1 hl1
            simp only [List.map_cons, List.sum_cons]
            omega
          · have h1m : 1 ≤ hd.2 * hd.1.length := Nat.mul_le_mul h1 hl1
            have h2m : 1 ≤ hd₂.2 * hd₂.1.length := Nat.mul_le_mul h2 hl2
            have hsle := term_le_sum_mul_length hmem_tl2
            simp only [List.map_cons, List.sum_cons]
            omega
      omega

end Papers.arxiv_2606_13766

end
