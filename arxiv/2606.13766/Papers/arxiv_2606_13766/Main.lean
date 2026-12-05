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

public import Papers.arxiv_2606_13766.BoundedPrescriptions
public import Papers.arxiv_2606_13766.Example
public import Papers.arxiv_2606_13766.Thresholds

/-!
# Last-Step Modification $\widehat{P}_m$ and Main Theorem

This file formalizes the last-step copy-factor-$2$ modification $\widehat{P}_m$ and Theorem 1 of
Thomas Schürmann,
"Non-Simple T-Prescriptions Yield T-Complexity Gains Infinitely Often" (`arXiv:2606.13766v1`,
Sections 2, 3, and 4):

* The last-step factor-$2$ modification $\widehat{P}_m$ (`modifyLastCopyFactorTwo`) replacing the
  final step $(p_m, 1)$ of a simple prescription $P_m$ by $(p_m, 2)$, which yields a valid
  non-simple prescription with
  $C_{\mathrm{T}}(\widehat{P}_m) = (m - 1) + \log_2 3 = C_{\mathrm{T}}(P_m) + (\log_2 3 - 1) > m$
  and, at every upward jump $d_m < d_{m+1}$ of a length-minimizing simple prescription $P_m$ of
  arity $m$, maximum codeword length $N_m = L_m + |p_m| \le L_m + d_m < L_{m+1}$.
* Theorem 1 that for every finite alphabet of size $r \ge 2$,
  $C_{\mathrm{T}}(N) > C_{\mathrm{T}}^{(1),\le}(N)$ and
  $C_{\mathrm{T}}(N) > C_{\mathrm{T}}^{(1)}(N)$ hold for infinitely many lengths $N \ge 1$
  (`infinite_maxSimpleTComplexityEnvelope_lt_maxTComplexityExact`,
  `infinite_maxSimpleTComplexityLe_lt_maxTComplexityExact`,
  `infinite_maxSimpleTComplexityExact_lt_maxTComplexityExact`,
  `infinite_exists_nonSimple_tComplexity_gt_simple_le`,
  `theorem1_infinitely_many_nonSimple_gains`).
* Specialization to the first binary instance at $N = 4$ vs. $N \le 3$ (`Example 1`):
  `maxSimpleTComplexityEnvelope_lt_maxTComplexityExact_fin_two_four`,
  `maxSimpleTComplexityExact_lt_maxTComplexityExact_fin_two_four`, and
  `maxTComplexityExact_eq_maxSimpleTComplexityExact_of_le_three_fin_two`.

## Main declarations

* `Papers.arxiv_2606_13766.modifyLastCopyFactorTwo`: replaces the copy factor of the last step
  of a prescription by `2`.
* `Papers.arxiv_2606_13766.exists_nonSimple_gain_of_minSimpleLengthDiff_lt`: jump-index
  construction $\widehat{P}_m$ with $L_m + 1 \le N_m < L_{m+1}$ and strict complexity gain.
* `Papers.arxiv_2606_13766.infinite_maxSimpleTComplexityEnvelope_lt_maxTComplexityExact`,
  `Papers.arxiv_2606_13766.infinite_maxSimpleTComplexityLe_lt_maxTComplexityExact`,
  `Papers.arxiv_2606_13766.infinite_maxSimpleTComplexityExact_lt_maxTComplexityExact`,
  `Papers.arxiv_2606_13766.infinite_exists_nonSimple_tComplexity_gt_simple_le`,
  `Papers.arxiv_2606_13766.theorem1_infinitely_many_nonSimple_gains`: Theorem 1.
* `Papers.arxiv_2606_13766.maxSimpleTComplexityEnvelope_lt_maxTComplexityExact_fin_two_four`,
  `Papers.arxiv_2606_13766.maxSimpleTComplexityExact_lt_maxTComplexityExact_fin_two_four`,
  `Papers.arxiv_2606_13766.maxTComplexityExact_eq_maxSimpleTComplexityExact_of_le_three_fin_two`:
  first binary occurrence at $N = 4$.

## Source correspondence

* Section 2, Theorem 1:
  `infinite_maxSimpleTComplexityEnvelope_lt_maxTComplexityExact`,
  `infinite_maxSimpleTComplexityLe_lt_maxTComplexityExact`,
  `infinite_maxSimpleTComplexityExact_lt_maxTComplexityExact`,
  `infinite_exists_nonSimple_tComplexity_gt_simple_le`,
  `theorem1_infinitely_many_nonSimple_gains`.
* Section 3, Example 1: `modifyLastCopyFactorTwo_binaryP2`,
  `maxSimpleTComplexityEnvelope_lt_maxTComplexityExact_fin_two_four`,
  `maxSimpleTComplexityExact_lt_maxTComplexityExact_fin_two_four`,
  `maxTComplexityExact_eq_maxSimpleTComplexityExact_of_le_three_fin_two`.
* Section 4, Proof of Theorem 1 (lines 313–374): `modifyLastCopyFactorTwo`,
  `isTPrescription_modifyLastCopyFactorTwo_of_simple`,
  `not_isSimpleTPrescription_modifyLastCopyFactorTwo`,
  `maxCodewordLength_modifyLastCopyFactorTwo_append_singleton`,
  `tComplexity_modifyLastCopyFactorTwo_of_simple`,
  `tComplexity_modifyLastCopyFactorTwo_sub_of_simple`,
  `maxSimpleTComplexityEnvelope_le_of_lt_minSimpleLength_succ`,
  `exists_nonSimple_gain_of_minSimpleLengthDiff_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_13766

open InformationTheory

variable {α : Type*}

/-! ### Last-step copy-factor-$2$ modification $\widehat{P}_m$ -/

private theorem exists_append_singleton_of_ne_nil {β : Type*} {L : List β} (hL : L ≠ []) :
    ∃ L₀ : List β, ∃ x : β, L = L₀ ++ [x] := by
  induction L with
  | nil => exact False.elim (hL rfl)
  | cons a tl ih =>
    by_cases htl : tl = []
    · subst htl
      exact ⟨[], a, rfl⟩
    · obtain ⟨L₀, x, rfl⟩ := ih htl
      exact ⟨a :: L₀, x, rfl⟩

/-- Replaces the copy factor of the last step of a T-prescription `P` by `2`, leaving earlier
steps unchanged (and mapping `[]` to `[]`). -/
def modifyLastCopyFactorTwo : List (List α × ℕ) → List (List α × ℕ)
  | [] => []
  | [(p, _)] => [(p, 2)]
  | step₁ :: step₂ :: P => step₁ :: modifyLastCopyFactorTwo (step₂ :: P)

/-- Definitional expansion of `modifyLastCopyFactorTwo`. -/
theorem modifyLastCopyFactorTwo_def (P : List (List α × ℕ)) :
    modifyLastCopyFactorTwo P =
      match P with
      | [] => []
      | [(p, _)] => [(p, 2)]
      | step₁ :: step₂ :: P => step₁ :: modifyLastCopyFactorTwo (step₂ :: P) := by
  rcases P with _ | ⟨⟨p, k⟩, _ | ⟨step₂, P⟩⟩ <;> rfl

@[simp, grind =]
theorem modifyLastCopyFactorTwo_nil :
    modifyLastCopyFactorTwo ([] : List (List α × ℕ)) = [] := by
  rfl

@[simp, grind =]
theorem modifyLastCopyFactorTwo_singleton (p : List α) (k : ℕ) :
    modifyLastCopyFactorTwo [(p, k)] = [(p, 2)] := by
  rfl

@[simp, grind =]
theorem modifyLastCopyFactorTwo_cons_cons (step₁ step₂ : List α × ℕ) (P : List (List α × ℕ)) :
    modifyLastCopyFactorTwo (step₁ :: step₂ :: P) =
      step₁ :: modifyLastCopyFactorTwo (step₂ :: P) := by
  rfl

/-- Cons decomposition of `modifyLastCopyFactorTwo` when the tail is nonempty. -/
theorem modifyLastCopyFactorTwo_cons_of_ne_nil (step : List α × ℕ) {P : List (List α × ℕ)}
    (hP : P ≠ []) :
    modifyLastCopyFactorTwo (step :: P) = step :: modifyLastCopyFactorTwo P := by
  rcases P with _ | ⟨step₂, tl⟩
  · exact False.elim (hP rfl)
  · rfl

@[simp, grind =]
theorem modifyLastCopyFactorTwo_append_singleton (P : List (List α × ℕ)) (p : List α) (k : ℕ) :
    modifyLastCopyFactorTwo (P ++ [(p, k)]) = P ++ [(p, 2)] := by
  induction P with
  | nil => rfl
  | cons step P ih =>
    have hne : P ++ [(p, k)] ≠ [] := by simp
    rw [List.cons_append, modifyLastCopyFactorTwo_cons_of_ne_nil step hne, ih, List.cons_append]

@[simp, grind =]
theorem length_modifyLastCopyFactorTwo (P : List (List α × ℕ)) :
    (modifyLastCopyFactorTwo P).length = P.length := by
  induction P with
  | nil => rfl
  | cons step P ih =>
    rcases P with _ | ⟨step₂, tl⟩
    · rfl
    · simp only [modifyLastCopyFactorTwo_cons_cons, List.length_cons] at ih ⊢
      omega

/-- Applying `modifyLastCopyFactorTwo` to the binary prescription $P_2 = ((0, 1), (1, 1))$ yields
$\widehat{P}_2 = ((0, 1), (1, 2))$. -/
@[simp]
theorem modifyLastCopyFactorTwo_binaryP2 :
    modifyLastCopyFactorTwo binaryP2 = binaryP2Hat := by
  rw [binaryP2_def, binaryP2Hat_def]
  rfl

/-- Replacing the last copy factor of any valid T-prescription from `C` by `2` preserves validity
from `C`. -/
theorem isTPrescriptionFrom_modifyLastCopyFactorTwo {C : Finset (List α)}
    {P : List (List α × ℕ)} (hP : IsTPrescriptionFrom C P) :
    IsTPrescriptionFrom C (modifyLastCopyFactorTwo P) := by
  induction P generalizing C with
  | nil => exact isTPrescriptionFrom_nil C
  | cons step P ih =>
    rcases step with ⟨p, k⟩
    rcases isTPrescriptionFrom_cons.mp hP with ⟨hp, hk, hP'⟩
    rcases P with _ | ⟨step₂, tl⟩
    · simp only [modifyLastCopyFactorTwo_singleton, isTPrescriptionFrom_cons]
      exact ⟨hp, by decide, isTPrescriptionFrom_nil _⟩
    · simp only [modifyLastCopyFactorTwo_cons_cons, isTPrescriptionFrom_cons]
      exact ⟨hp, hk, ih hP'⟩

/-- Replacing the last copy factor of any valid T-prescription by `2` yields a valid
T-prescription. -/
theorem isTPrescription_modifyLastCopyFactorTwo [Fintype α]
    {P : List (List α × ℕ)} (hP : IsTPrescription P) :
    IsTPrescription (modifyLastCopyFactorTwo P) :=
  isTPrescription_iff.mpr (isTPrescriptionFrom_modifyLastCopyFactorTwo (isTPrescription_iff.mp hP))

/-- Replacing the last copy factor of a simple T-prescription by `2` yields a valid
T-prescription. -/
theorem isTPrescription_modifyLastCopyFactorTwo_of_simple [Fintype α]
    {P : List (List α × ℕ)} (hP : IsSimpleTPrescription P) :
    IsTPrescription (modifyLastCopyFactorTwo P) :=
  isTPrescription_modifyLastCopyFactorTwo hP.isTPrescription

/-- For any nonempty prescription `P`, `modifyLastCopyFactorTwo P` is not simple because its final
step has copy factor `2 ≠ 1`. -/
theorem not_isSimpleTPrescription_modifyLastCopyFactorTwo [Fintype α]
    {P : List (List α × ℕ)} (hP : P ≠ []) :
    ¬IsSimpleTPrescription (modifyLastCopyFactorTwo P) := by
  obtain ⟨P₀, ⟨p, k⟩, rfl⟩ := exists_append_singleton_of_ne_nil hP
  rw [modifyLastCopyFactorTwo_append_singleton]
  intro hsimp
  have h2 : (p, 2).2 = 1 := hsimp.snd_eq_one (by simp)
  omega

/-- For a simple T-prescription $P = P_0 \mathbin{+\!\!+} [(p, 1)]$, the maximum codeword length of
`modifyLastCopyFactorTwo P` is $\ell_{\max}(P) + |p|$. -/
theorem maxCodewordLength_modifyLastCopyFactorTwo_append_singleton [Fintype α] [Nonempty α]
    {P₀ : List (List α × ℕ)} {p : List α}
    (hP : IsSimpleTPrescription (P₀ ++ [(p, 1)])) :
    maxCodewordLength (modifyLastCopyFactorTwo (P₀ ++ [(p, 1)])) =
      maxCodewordLength (P₀ ++ [(p, 1)]) + p.length := by
  have hvalid : IsTPrescription (modifyLastCopyFactorTwo (P₀ ++ [(p, 1)])) :=
    isTPrescription_modifyLastCopyFactorTwo_of_simple hP
  rw [modifyLastCopyFactorTwo_append_singleton] at hvalid ⊢
  rw [maxCodewordLength_eq hvalid, maxCodewordLength_eq hP.isTPrescription]
  simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
    Nat.one_mul]
  omega

/-- For a nonempty simple T-prescription `P` of arity $m \ge 1$, the T-complexity of
`modifyLastCopyFactorTwo P` is $(m - 1) + \log_2 3$. -/
theorem tComplexity_modifyLastCopyFactorTwo_of_simple [Fintype α]
    {P : List (List α × ℕ)} (hP : IsSimpleTPrescription P) (hne : P ≠ []) :
    tComplexity (modifyLastCopyFactorTwo P) = ((P.length - 1 : ℕ) : ℝ) + Real.logb 2 3 := by
  obtain ⟨P₀, ⟨p, k⟩, rfl⟩ := exists_append_singleton_of_ne_nil hne
  have hP₀ : IsSimpleTPrescription P₀ := (isSimpleTPrescription_append.mp hP).1
  rw [modifyLastCopyFactorTwo_append_singleton, tComplexity_append,
    tComplexity_eq_of_isSimpleTPrescription hP₀, tComplexity_singleton, List.length_append,
    List.length_singleton, Nat.add_sub_cancel]
  have h3 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
  rw [h3]

/-- Replacing the last step of a nonempty simple T-prescription `P` by copy factor `2` yields a
T-complexity gain of exactly $\log_2 3 - 1$. -/
theorem tComplexity_modifyLastCopyFactorTwo_sub_of_simple [Fintype α]
    {P : List (List α × ℕ)} (hP : IsSimpleTPrescription P) (hne : P ≠ []) :
    tComplexity (modifyLastCopyFactorTwo P) - tComplexity P = Real.logb 2 3 - 1 := by
  rw [tComplexity_modifyLastCopyFactorTwo_of_simple hP hne,
    tComplexity_eq_of_isSimpleTPrescription hP]
  have hpos : 1 ≤ P.length := List.length_pos_iff.mpr hne
  have hcast : (P.length : ℝ) = ((P.length - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel hpos).symm
  rw [hcast]
  ring

/-- Since $\log_2 3 > 1$, the T-complexity of `modifyLastCopyFactorTwo P` strictly exceeds the
arity $m$ of any nonempty simple T-prescription $P$. -/
theorem length_lt_tComplexity_modifyLastCopyFactorTwo_of_simple [Fintype α]
    {P : List (List α × ℕ)} (hP : IsSimpleTPrescription P) (hne : P ≠ []) :
    (P.length : ℝ) < tComplexity (modifyLastCopyFactorTwo P) := by
  rw [tComplexity_modifyLastCopyFactorTwo_of_simple hP hne]
  have hpos : 1 ≤ P.length := List.length_pos_iff.mpr hne
  have hcast : (P.length : ℝ) = ((P.length - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel hpos).symm
  have hlog : (1 : ℝ) < Real.logb 2 3 := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
    norm_num
  linarith

/-! ### Proof of Theorem 1 -/

/-- If `Q` is a simple T-prescription with arity `Q.length ≥ m + 1`, then
`minSimpleLength α (m + 1) ≤ maxCodewordLength Q`. -/
theorem minSimpleLength_succ_le_maxCodewordLength_of_isSimpleTPrescription
    [Fintype α] [Nonempty α] {Q : List (List α × ℕ)} (hQ : IsSimpleTPrescription Q)
    {m : ℕ} (hm : m + 1 ≤ Q.length) :
    minSimpleLength α (m + 1) ≤ maxCodewordLength Q := by
  have htake_simp : IsSimpleTPrescription (Q.take (m + 1)) := hQ.take (m + 1)
  have htake_len : (Q.take (m + 1)).length = m + 1 := List.length_take_of_le hm
  have hmin : minSimpleLength α (m + 1) ≤ maxCodewordLength (Q.take (m + 1)) :=
    minSimpleLength_le_maxCodewordLength htake_simp htake_len
  have hsplit := maxCodewordLength_eq_take_add_drop hQ (m + 1)
  omega

/-- If `Q` is a simple T-prescription with `maxCodewordLength Q ≤ N` and
`N < minSimpleLength α (m + 1)`, then `Q` has at most `m` steps (`Q.length ≤ m`). -/
theorem length_le_of_isSimpleTPrescription_of_lt_minSimpleLength_succ
    [Fintype α] [Nonempty α] {Q : List (List α × ℕ)} (hQ : IsSimpleTPrescription Q)
    {N m : ℕ} (hQN : maxCodewordLength Q ≤ N) (hN : N < minSimpleLength α (m + 1)) :
    Q.length ≤ m := by
  by_contra hgt
  have hmin :=
    minSimpleLength_succ_le_maxCodewordLength_of_isSimpleTPrescription hQ
      (by omega : m + 1 ≤ Q.length)
  omega

/-- If `Q` is a simple T-prescription with `maxCodewordLength Q ≤ N` and
`N < minSimpleLength α (m + 1)`, then `tComplexity Q ≤ m`. -/
theorem tComplexity_le_of_isSimpleTPrescription_of_lt_minSimpleLength_succ
    [Fintype α] [Nonempty α] {Q : List (List α × ℕ)} (hQ : IsSimpleTPrescription Q)
    {N m : ℕ} (hQN : maxCodewordLength Q ≤ N) (hN : N < minSimpleLength α (m + 1)) :
    tComplexity Q ≤ (m : ℝ) := by
  rw [tComplexity_eq_of_isSimpleTPrescription hQ]
  exact_mod_cast length_le_of_isSimpleTPrescription_of_lt_minSimpleLength_succ hQ hQN hN

/-- If `N < minSimpleLength α (m + 1)`, then the simple upper envelope in `WithBot ℝ` satisfies
`maxSimpleTComplexityEnvelope α N ≤ m`. -/
theorem maxSimpleTComplexityEnvelope_le_of_lt_minSimpleLength_succ
    [Fintype α] [Nonempty α] {N m : ℕ} (hN : N < minSimpleLength α (m + 1)) :
    maxSimpleTComplexityEnvelope α N ≤ ((m : ℝ) : WithBot ℝ) := by
  rw [maxSimpleTComplexityEnvelope_def]
  refine Finset.sup_le fun Q hQ ↦ ?_
  rcases mem_simpleTPrescriptionsLe_iff.mp hQ with ⟨hsimp, hQN⟩
  exact WithBot.coe_le_coe.mpr
    (tComplexity_le_of_isSimpleTPrescription_of_lt_minSimpleLength_succ hsimp hQN hN)

/-- If `1 ≤ N < minSimpleLength α (m + 1)`, then the real-valued simple upper envelope satisfies
`maxSimpleTComplexityLe α N ≤ m`. -/
theorem maxSimpleTComplexityLe_le_of_lt_minSimpleLength_succ
    [Fintype α] [Nonempty α] {N m : ℕ} (hN1 : 1 ≤ N) (hN : N < minSimpleLength α (m + 1)) :
    maxSimpleTComplexityLe α N ≤ (m : ℝ) := by
  obtain ⟨Q, hsimp, hQN, hQ_eq⟩ := exists_eq_maxSimpleTComplexityLe α hN1
  rw [← hQ_eq]
  exact tComplexity_le_of_isSimpleTPrescription_of_lt_minSimpleLength_succ hsimp hQN hN

/-- At every upward jump index $m \ge 1$ where $d_m < d_{m+1}$, modifying the last copy factor of
a length-minimizing simple T-prescription $P_m$ of arity $m$ from $1$ to $2$ yields a valid
non-simple T-prescription $\widehat{P}_m$ of maximum codeword length $N_m$ satisfying
$L_m + 1 \le N_m < L_{m+1}$ whose T-complexity strictly exceeds the T-complexity of every simple
T-prescription of maximum codeword length at most $N_m$. -/
theorem exists_nonSimple_gain_of_minSimpleLengthDiff_lt (α : Type*) [Fintype α] [Nonempty α]
    {m : ℕ} (hm : 1 ≤ m) (hjump : minSimpleLengthDiff α m < minSimpleLengthDiff α (m + 1)) :
    ∃ N : ℕ,
      minSimpleLength α m + 1 ≤ N ∧
      N < minSimpleLength α (m + 1) ∧
      ∃ P : List (List α × ℕ),
        IsTPrescription P ∧
        ¬IsSimpleTPrescription P ∧
        maxCodewordLength P = N ∧
        (m : ℝ) < tComplexity P ∧
        ∀ Q : List (List α × ℕ),
          IsSimpleTPrescription Q → maxCodewordLength Q ≤ N → tComplexity Q < tComplexity P := by
  obtain ⟨Pm, hPm, hlen, hmax⟩ :=
    exists_isSimpleTPrescription_maxCodewordLength_eq_minSimpleLength α m
  have hPm_ne : Pm ≠ [] := by
    rw [← List.length_pos_iff, hlen]
    omega
  obtain ⟨P₀, ⟨pm, km⟩, hPm_eq⟩ := exists_append_singleton_of_ne_nil hPm_ne
  have hkm : (pm, km).2 = 1 := hPm.snd_eq_one (by rw [hPm_eq]; simp)
  dsimp at hkm
  subst hkm
  have hP₀_simp : IsSimpleTPrescription P₀ := by
    rw [hPm_eq, isSimpleTPrescription_append] at hPm
    exact hPm.1
  have hP₀_len : P₀.length = m - 1 := by
    have := congrArg List.length hPm_eq
    simp only [List.length_append, List.length_singleton] at this
    omega
  have hP₀_ge : minSimpleLength α (m - 1) ≤ maxCodewordLength P₀ :=
    minSimpleLength_le_maxCodewordLength hP₀_simp hP₀_len
  have hPm_split : maxCodewordLength Pm = maxCodewordLength P₀ + pm.length := by
    rw [maxCodewordLength_eq_of_isSimpleTPrescription hPm, hPm_eq,
      maxCodewordLength_eq_of_isSimpleTPrescription hP₀_simp]
    simp [Nat.add_assoc]
  have hpm_pos : 1 ≤ pm.length := by
    have hpm_ne : (pm, 1).1 ≠ [] :=
      hPm.isTPrescription.ne_nil_of_mem (by rw [hPm_eq]; simp)
    exact List.length_pos_iff.mpr hpm_ne
  have hpm_le_diff : pm.length ≤ minSimpleLengthDiff α m := by
    rw [minSimpleLengthDiff_def, ← hmax, hPm_split]
    omega
  let Phat := modifyLastCopyFactorTwo Pm
  let Nm := maxCodewordLength Phat
  have hNm_eq : Nm = minSimpleLength α m + pm.length := by
    dsimp [Nm, Phat]
    rw [← hmax, hPm_eq,
      maxCodewordLength_modifyLastCopyFactorTwo_append_singleton (by rwa [← hPm_eq])]
  have hNm_ge : minSimpleLength α m + 1 ≤ Nm := by
    omega
  have hNm_lt : Nm < minSimpleLength α (m + 1) := by
    rw [minSimpleLength_succ_eq_add_diff]
    omega
  have hPhat_valid : IsTPrescription Phat :=
    isTPrescription_modifyLastCopyFactorTwo_of_simple hPm
  have hPhat_not_simp : ¬IsSimpleTPrescription Phat :=
    not_isSimpleTPrescription_modifyLastCopyFactorTwo hPm_ne
  have hPhat_gt : (m : ℝ) < tComplexity Phat := by
    rw [← hlen]
    exact length_lt_tComplexity_modifyLastCopyFactorTwo_of_simple hPm hPm_ne
  refine ⟨Nm, hNm_ge, hNm_lt, Phat, hPhat_valid, hPhat_not_simp, rfl, hPhat_gt, ?_⟩
  intro Q hQ hQNm
  exact (tComplexity_le_of_isSimpleTPrescription_of_lt_minSimpleLength_succ hQ hQNm hNm_lt).trans_lt
    hPhat_gt

/-- Over any finite alphabet `α` of size at least $2$, there are infinitely many maximum codeword
lengths $N \ge 1$ at which there exists a valid non-simple T-prescription $P$ of exact maximum
codeword length $N$ whose T-complexity strictly exceeds the T-complexity of every simple
T-prescription $Q$ with $\ell_{\max}(Q) \le N$. -/
theorem infinite_exists_nonSimple_tComplexity_gt_simple_le (α : Type*) [Fintype α]
    (hα : 2 ≤ Fintype.card α) :
    {N : ℕ | 1 ≤ N ∧ ∃ P : List (List α × ℕ),
      IsTPrescription P ∧
      ¬IsSimpleTPrescription P ∧
      maxCodewordLength P = N ∧
      ∀ Q : List (List α × ℕ),
        IsSimpleTPrescription Q → maxCodewordLength Q ≤ N →
          tComplexity Q < tComplexity P}.Infinite := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  refine Set.infinite_of_forall_exists_gt fun M ↦ ?_
  obtain ⟨m, hmM, hm1, hjump⟩ := exists_ge_minSimpleLengthDiff_lt α hα M
  obtain ⟨N, hN_ge, -, P, hP_valid, hP_not_simp, hP_len, -, hP_dom⟩ :=
    exists_nonSimple_gain_of_minSimpleLengthDiff_lt α hm1 hjump
  have hLm : 1 + m ≤ minSimpleLength α m := one_add_le_minSimpleLength α m
  have hN1 : 1 ≤ N := by omega
  exact ⟨N, ⟨hN1, P, hP_valid, hP_not_simp, hP_len, hP_dom⟩, by omega⟩

/-- For every finite alphabet `α` of size at least $2$, there are infinitely many lengths $N \ge 1$
such that the unrestricted exact-length maximum T-complexity strictly exceeds the simple upper
envelope: $C_{\mathrm{T}}(N) > C_{\mathrm{T}}^{(1),\le}(N)$. -/
theorem infinite_maxSimpleTComplexityEnvelope_lt_maxTComplexityExact (α : Type*) [Fintype α]
    (hα : 2 ≤ Fintype.card α) :
    {N : ℕ | 1 ≤ N ∧ maxSimpleTComplexityEnvelope α N < maxTComplexityExact α N}.Infinite := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  refine (infinite_exists_nonSimple_tComplexity_gt_simple_le α hα).mono ?_
  rintro N ⟨hN1, P, hP_valid, -, hP_len, hP_dom⟩
  refine ⟨hN1, ?_⟩
  obtain ⟨Q, hQ_simp, hQ_len, hQ_eq⟩ := exists_eq_maxSimpleTComplexityEnvelope α hN1
  have hlt : (tComplexity Q : WithBot ℝ) < (tComplexity P : WithBot ℝ) :=
    WithBot.coe_lt_coe.mpr (hP_dom Q hQ_simp hQ_len)
  rw [← hQ_eq]
  exact hlt.trans_le (le_maxTComplexityExact hP_valid hP_len)

/-- For every finite alphabet `α` of size at least $2$, there are infinitely many lengths $N \ge 1$
such that the real-valued simple upper envelope `maxSimpleTComplexityLe α N` is strictly less than
the unrestricted exact-length maximum `maxTComplexityExact α N`. -/
theorem infinite_maxSimpleTComplexityLe_lt_maxTComplexityExact (α : Type*) [Fintype α]
    (hα : 2 ≤ Fintype.card α) :
    {N : ℕ | 1 ≤ N ∧
      ((maxSimpleTComplexityLe α N : ℝ) : WithBot ℝ) < maxTComplexityExact α N}.Infinite := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  refine (infinite_maxSimpleTComplexityEnvelope_lt_maxTComplexityExact α hα).mono ?_
  rintro N ⟨hN1, hlt⟩
  refine ⟨hN1, ?_⟩
  simpa [coe_maxSimpleTComplexityLe_eq_envelope α hN1] using hlt

/-- For every finite alphabet `α` of size at least $2$, there are infinitely many lengths $N \ge 1$
such that the unrestricted exact-length maximum T-complexity strictly exceeds the simple
exact-length maximum: $C_{\mathrm{T}}(N) > C_{\mathrm{T}}^{(1)}(N)$. -/
theorem infinite_maxSimpleTComplexityExact_lt_maxTComplexityExact (α : Type*) [Fintype α]
    (hα : 2 ≤ Fintype.card α) :
    {N : ℕ | 1 ≤ N ∧ maxSimpleTComplexityExact α N < maxTComplexityExact α N}.Infinite := by
  refine (infinite_maxSimpleTComplexityEnvelope_lt_maxTComplexityExact α hα).mono ?_
  rintro N ⟨hN1, hlt⟩
  exact ⟨hN1, (maxSimpleTComplexityExact_le_envelope α N).trans_lt hlt⟩

/-- Theorem 1: for every alphabet size $r \ge 2$, there are infinitely many
lengths $N \ge 1$ such that $C_{\mathrm{T}}(N) > C_{\mathrm{T}}^{(1),\le}(N)$, and in particular
infinitely many lengths $N \ge 1$ such that $C_{\mathrm{T}}(N) > C_{\mathrm{T}}^{(1)}(N)$. -/
theorem theorem1_infinitely_many_nonSimple_gains (r : ℕ) (hr : 2 ≤ r) :
    {N : ℕ | 1 ≤ N ∧
        maxSimpleTComplexityEnvelope (Fin r) N < maxTComplexityExact (Fin r) N}.Infinite ∧
      {N : ℕ | 1 ≤ N ∧
        maxSimpleTComplexityExact (Fin r) N < maxTComplexityExact (Fin r) N}.Infinite := by
  have hcard : 2 ≤ Fintype.card (Fin r) := by simpa using hr
  exact ⟨infinite_maxSimpleTComplexityEnvelope_lt_maxTComplexityExact (Fin r) hcard,
    infinite_maxSimpleTComplexityExact_lt_maxTComplexityExact (Fin r) hcard⟩

/-! ### Binary first occurrence at $N = 4$ (`Example 1`) -/

/-- On the binary alphabet $\mathcal{A} = \{0, 1\}$ (`Fin 2`), strict gain over the simple upper
envelope holds at $N = 4$: $C_{\mathrm{T}}^{(1),\le}(4) < C_{\mathrm{T}}(4)$. -/
theorem maxSimpleTComplexityEnvelope_lt_maxTComplexityExact_fin_two_four :
    maxSimpleTComplexityEnvelope (Fin 2) 4 < maxTComplexityExact (Fin 2) 4 := by
  obtain ⟨Q, hQ_simp, hQ_len, hQ_eq⟩ :=
    exists_eq_maxSimpleTComplexityEnvelope (Fin 2) (by decide : 1 ≤ 4)
  rw [← hQ_eq]
  have hlt : (tComplexity Q : WithBot ℝ) < (tComplexity binaryP2Hat : WithBot ℝ) :=
    WithBot.coe_lt_coe.mpr (tComplexity_lt_binaryP2Hat_of_simple_le_four hQ_simp hQ_len)
  exact hlt.trans_le
    (le_maxTComplexityExact isTPrescription_binaryP2Hat maxCodewordLength_binaryP2Hat)

/-- On the binary alphabet $\mathcal{A} = \{0, 1\}$ (`Fin 2`), strict gain over the simple
exact-length maximum holds at $N = 4$: $C_{\mathrm{T}}^{(1)}(4) < C_{\mathrm{T}}(4)$. -/
theorem maxSimpleTComplexityExact_lt_maxTComplexityExact_fin_two_four :
    maxSimpleTComplexityExact (Fin 2) 4 < maxTComplexityExact (Fin 2) 4 :=
  (maxSimpleTComplexityExact_le_envelope (Fin 2) 4).trans_lt
    maxSimpleTComplexityEnvelope_lt_maxTComplexityExact_fin_two_four

/-- On the binary alphabet $\mathcal{A} = \{0, 1\}$ (`Fin 2`), for every $N \le 3$ we have
$C_{\mathrm{T}}(N) = C_{\mathrm{T}}^{(1)}(N) \le C_{\mathrm{T}}^{(1),\le}(N)$, confirming that
$N = 4$ is the first occurrence of a strict non-simple T-complexity gain. -/
theorem maxTComplexityExact_eq_maxSimpleTComplexityExact_of_le_three_fin_two
    {N : ℕ} (hN : N ≤ 3) :
    maxTComplexityExact (Fin 2) N = maxSimpleTComplexityExact (Fin 2) N := by
  apply le_antisymm
  · rw [maxTComplexityExact_def]
    refine Finset.sup_le fun P hP ↦ ?_
    rcases mem_validTPrescriptionsExact_iff.mp hP with ⟨hP_valid, hP_len⟩
    obtain ⟨Q, hQ_simp, hQ_len, hQ_le⟩ :=
      exists_isSimpleTPrescription_tComplexity_ge_of_le_three_fin_two hP_valid (hP_len.le.trans hN)
    exact (WithBot.coe_le_coe.mpr hQ_le).trans
      (le_maxSimpleTComplexityExact hQ_simp (hQ_len.trans hP_len))
  · exact maxSimpleTComplexityExact_le_maxTComplexityExact (Fin 2) N

end Papers.arxiv_2606_13766

end
