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
# Bounded-Length T-Prescriptions, Finiteness, and Attainment of Maxima

This module formalizes the finiteness of bounded-length T-prescription classes and the
exact-length and upper-envelope T-complexity optimization problems from Thomas Schürmann,
"Non-Simple T-Prescriptions Yield T-Complexity Gains Infinitely Often" (`arXiv:2606.13766v1`,
Sections 2 and 3):

* Arity and copy-factor bounds: if a valid T-prescription `P` satisfies `maxCodewordLength P ≤ N`,
  then `P.length ≤ N - 1` and `step.2 ≤ N - 1` for every step `step ∈ P`.
* Finite sets of valid and simple T-prescriptions (`validTPrescriptionsBoundedFrom`,
  `validTPrescriptionsLe`, `validTPrescriptionsExact`, `simpleTPrescriptionsLe`,
  `simpleTPrescriptionsExact`) with exact membership characterizations.
* The unrestricted exact-length maximum $C_{\mathrm{T}}(N)$ (`maxTComplexityExact`), the simple
  exact-length maximum $C_{\mathrm{T}}^{(1)}(N)$ (`maxSimpleTComplexityExact`), and the simple
  upper envelope $C_{\mathrm{T}}^{(1),\le}(N)$ (`maxSimpleTComplexityEnvelope` in `WithBot ℝ`,
  `maxSimpleTComplexityLe` in `ℝ`), together with attainment and comparison inequalities.

## Main declarations

* `Papers.arxiv_2606_13766.length_le_pred_maxCodewordLength`,
  `Papers.arxiv_2606_13766.snd_le_pred_maxCodewordLength`,
  `Papers.arxiv_2606_13766.length_le_pred_of_maxCodewordLength_le`,
  `Papers.arxiv_2606_13766.snd_le_pred_of_maxCodewordLength_le`
* `Papers.arxiv_2606_13766.validTPrescriptionsBoundedFrom`,
  `Papers.arxiv_2606_13766.validTPrescriptionsLe`,
  `Papers.arxiv_2606_13766.validTPrescriptionsExact`,
  `Papers.arxiv_2606_13766.simpleTPrescriptionsLe`,
  `Papers.arxiv_2606_13766.simpleTPrescriptionsExact`
* `Papers.arxiv_2606_13766.maxTComplexityExact`,
  `Papers.arxiv_2606_13766.maxSimpleTComplexityExact`,
  `Papers.arxiv_2606_13766.maxSimpleTComplexityEnvelope`,
  `Papers.arxiv_2606_13766.maxSimpleTComplexityLe`
* `Papers.arxiv_2606_13766.maxSimpleTComplexityExact_le_envelope`,
  `Papers.arxiv_2606_13766.maxSimpleTComplexityExact_le_maxTComplexityExact`,
  `Papers.arxiv_2606_13766.maxSimpleTComplexityEnvelope_mono`

## Source correspondence

* Section 2, equations (4)–(7): `maxTComplexityExact`,
  `maxSimpleTComplexityExact`, `maxSimpleTComplexityEnvelope`, `maxSimpleTComplexityLe`,
  `maxSimpleTComplexityExact_le_envelope`.
* Section 3 (finiteness of bounded-length prescriptions and attainment of maxima):
  `length_le_pred_of_maxCodewordLength_le`, `snd_le_pred_of_maxCodewordLength_le`,
  `validTPrescriptionsLe`, `validTPrescriptionsExact`, `simpleTPrescriptionsLe`,
  `simpleTPrescriptionsExact`, `exists_eq_maxTComplexityExact`,
  `exists_eq_maxSimpleTComplexityExact`, `exists_eq_maxSimpleTComplexityEnvelope`,
  `exists_eq_maxSimpleTComplexityLe`.
-/

public section

namespace Papers.arxiv_2606_13766

open InformationTheory

variable {α : Type*}

/-! ### Arity and copy-factor bounds for bounded-length prescriptions -/

private theorem length_le_sum_mul_length {P : List (List α × ℕ)}
    (hk : ∀ step ∈ P, 1 ≤ step.2) (hne : ∀ step ∈ P, step.1 ≠ []) :
    P.length ≤ (P.map fun step ↦ step.2 * step.1.length).sum := by
  induction P with
  | nil => simp
  | cons step P ih =>
    have hstep_k : 1 ≤ step.2 := hk step List.mem_cons_self
    have hstep_l : 1 ≤ step.1.length :=
      List.length_pos_iff.mpr (hne step List.mem_cons_self)
    have hmul : 1 ≤ step.2 * step.1.length := Nat.mul_le_mul hstep_k hstep_l
    have hP : P.length ≤ (P.map fun s ↦ s.2 * s.1.length).sum :=
      ih (fun s hs ↦ hk s (List.mem_cons_of_mem _ hs))
        (fun s hs ↦ hne s (List.mem_cons_of_mem _ hs))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem snd_le_sum_mul_length {P : List (List α × ℕ)}
    (hne : ∀ step ∈ P, step.1 ≠ []) {step : List α × ℕ} (hstep : step ∈ P) :
    step.2 ≤ (P.map fun s ↦ s.2 * s.1.length).sum := by
  induction P with
  | nil => cases hstep
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hstep with rfl | hmem
    · have hlen : 1 ≤ step.1.length :=
        List.length_pos_iff.mpr (hne step List.mem_cons_self)
      have hmul : step.2 * 1 ≤ step.2 * step.1.length :=
        Nat.mul_le_mul_left step.2 hlen
      omega
    · have htl := ih (fun s hs ↦ hne s (List.mem_cons_of_mem _ hs)) hmem
      omega

/-- The arity of a valid T-prescription `P` is at most `maxCodewordLength P - 1`. -/
theorem length_le_pred_maxCodewordLength [Fintype α]
    {P : List (List α × ℕ)} (hP : IsTPrescription P) :
    P.length ≤ maxCodewordLength P - 1 := by
  cases P with
  | nil => simp
  | cons step P =>
    have hmem : step.1 ∈ initialTCode α :=
      (isTPrescriptionFrom_cons.mp (isTPrescription_iff.mp hP)).1
    rcases mem_initialTCode_iff.mp hmem with ⟨a, -⟩
    have : Nonempty α := ⟨a⟩
    rw [maxCodewordLength_eq hP]
    have hle := length_le_sum_mul_length
      (fun s hs ↦ hP.pos_of_mem hs) (fun s hs ↦ hP.ne_nil_of_mem hs)
    omega

/-- Every copy factor in a valid T-prescription `P` is at most `maxCodewordLength P - 1`. -/
theorem snd_le_pred_maxCodewordLength [Fintype α]
    {P : List (List α × ℕ)} (hP : IsTPrescription P)
    {step : List α × ℕ} (hstep : step ∈ P) :
    step.2 ≤ maxCodewordLength P - 1 := by
  cases P with
  | nil => cases hstep
  | cons hd tl =>
    have hmem : hd.1 ∈ initialTCode α :=
      (isTPrescriptionFrom_cons.mp (isTPrescription_iff.mp hP)).1
    rcases mem_initialTCode_iff.mp hmem with ⟨a, -⟩
    have : Nonempty α := ⟨a⟩
    rw [maxCodewordLength_eq hP]
    have hle := snd_le_sum_mul_length (fun s hs ↦ hP.ne_nil_of_mem hs) hstep
    omega

/-- If a valid T-prescription `P` satisfies `maxCodewordLength P ≤ N`, then its arity is at most
`N - 1`. -/
theorem length_le_pred_of_maxCodewordLength_le [Fintype α]
    {P : List (List α × ℕ)} (hP : IsTPrescription P) {N : ℕ}
    (hlen : maxCodewordLength P ≤ N) :
    P.length ≤ N - 1 :=
  (length_le_pred_maxCodewordLength hP).trans (Nat.sub_le_sub_right hlen 1)

/-- If a valid T-prescription `P` satisfies `maxCodewordLength P ≤ N`, then every copy factor in `P`
is at most `N - 1`. -/
theorem snd_le_pred_of_maxCodewordLength_le [Fintype α]
    {P : List (List α × ℕ)} (hP : IsTPrescription P) {N : ℕ}
    (hlen : maxCodewordLength P ≤ N) {step : List α × ℕ} (hstep : step ∈ P) :
    step.2 ≤ N - 1 :=
  (snd_le_pred_maxCodewordLength hP hstep).trans (Nat.sub_le_sub_right hlen 1)

/-! ### Finite sets of bounded-length and exact-length T-prescriptions -/

/-- The finite set of valid T-prescriptions starting from a finite code `C` with arity at most `m`
and all copy factors at most `K`. -/
noncomputable def validTPrescriptionsBoundedFrom (K : ℕ) :
    ℕ → Finset (List α) → Finset (List (List α × ℕ))
  | 0, _ => {[]}
  | m + 1, C => by
    classical
    exact insert [] (C.biUnion fun p ↦
      (Finset.Icc 1 K).biUnion fun k ↦
        (validTPrescriptionsBoundedFrom K m (tAugment C p k)).image fun P ↦ (p, k) :: P)

/-- Definitional expansion of `validTPrescriptionsBoundedFrom`. -/
theorem validTPrescriptionsBoundedFrom_def [DecidableEq α] (K m : ℕ) (C : Finset (List α)) :
    validTPrescriptionsBoundedFrom K m C =
      match m with
      | 0 => {[]}
      | m + 1 =>
        insert [] (C.biUnion fun p ↦
          (Finset.Icc 1 K).biUnion fun k ↦
            (validTPrescriptionsBoundedFrom K m (tAugment C p k)).image fun P ↦ (p, k) :: P) := by
  cases m with
  | zero => rfl
  | succ m =>
    rw [validTPrescriptionsBoundedFrom]
    convert rfl

@[simp, grind =]
theorem mem_validTPrescriptionsBoundedFrom_iff {K m : ℕ} {C : Finset (List α)}
    {P : List (List α × ℕ)} :
    P ∈ validTPrescriptionsBoundedFrom K m C ↔
      IsTPrescriptionFrom C P ∧ P.length ≤ m ∧ ∀ step ∈ P, step.2 ≤ K := by
  classical
  induction m generalizing C P with
  | zero =>
    rw [validTPrescriptionsBoundedFrom_def]
    simp only [Finset.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
    constructor
    · rintro rfl
      exact ⟨isTPrescriptionFrom_nil C, rfl, by simp⟩
    · rintro ⟨-, rfl, -⟩
      rfl
  | succ m ih =>
    rw [validTPrescriptionsBoundedFrom_def, Finset.mem_insert]
    cases P with
    | nil => simp
    | cons step P =>
      rcases step with ⟨p, k⟩
      simp only [reduceCtorEq, false_or, Finset.mem_biUnion, Finset.mem_Icc,
        Finset.mem_image, List.cons.injEq, Prod.mk.injEq, ih, isTPrescriptionFrom_cons,
        List.length_cons, Nat.add_le_add_iff_right, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨q, hqC, h, ⟨hh1, hhK⟩, P', ⟨hvalid, hlen, hK⟩, ⟨rfl, rfl⟩, rfl⟩
        exact ⟨⟨hqC, hh1, hvalid⟩, hlen, hhK, hK⟩
      · rintro ⟨⟨hpC, hk1, hvalid⟩, hlen, hkK, hK⟩
        exact ⟨p, hpC, k, ⟨hk1, hkK⟩, P, ⟨hvalid, hlen, hK⟩, ⟨rfl, rfl⟩, rfl⟩

/-- The finite set of all valid T-prescriptions `P` over a finite alphabet `α` satisfying
`maxCodewordLength P ≤ N`. -/
noncomputable def validTPrescriptionsLe (α : Type*) [Fintype α] (N : ℕ) :
    Finset (List (List α × ℕ)) :=
  (validTPrescriptionsBoundedFrom (N - 1) (N - 1) (initialTCode α)).filter
    fun P ↦ maxCodewordLength P ≤ N

/-- Definitional expansion of `validTPrescriptionsLe`. -/
theorem validTPrescriptionsLe_def (α : Type*) [Fintype α] (N : ℕ) :
    validTPrescriptionsLe α N =
      (validTPrescriptionsBoundedFrom (N - 1) (N - 1) (initialTCode α)).filter
        fun P ↦ maxCodewordLength P ≤ N := by
  rfl

@[simp, grind =]
theorem mem_validTPrescriptionsLe_iff [Fintype α] {N : ℕ} {P : List (List α × ℕ)} :
    P ∈ validTPrescriptionsLe α N ↔
      IsTPrescription P ∧ maxCodewordLength P ≤ N := by
  rw [validTPrescriptionsLe_def, Finset.mem_filter, mem_validTPrescriptionsBoundedFrom_iff,
    ← isTPrescription_iff]
  constructor
  · rintro ⟨⟨hP, -, -⟩, hlen⟩
    exact ⟨hP, hlen⟩
  · rintro ⟨hP, hlen⟩
    exact ⟨⟨hP, length_le_pred_of_maxCodewordLength_le hP hlen,
      fun step hstep ↦ snd_le_pred_of_maxCodewordLength_le hP hlen hstep⟩, hlen⟩

/-- The finite set of all valid T-prescriptions `P` over a finite alphabet `α` of exact maximum
codeword length `maxCodewordLength P = N`. -/
noncomputable def validTPrescriptionsExact (α : Type*) [Fintype α] (N : ℕ) :
    Finset (List (List α × ℕ)) :=
  (validTPrescriptionsLe α N).filter fun P ↦ maxCodewordLength P = N

/-- Definitional expansion of `validTPrescriptionsExact`. -/
theorem validTPrescriptionsExact_def (α : Type*) [Fintype α] (N : ℕ) :
    validTPrescriptionsExact α N =
      (validTPrescriptionsLe α N).filter fun P ↦ maxCodewordLength P = N := by
  rfl

@[simp, grind =]
theorem mem_validTPrescriptionsExact_iff [Fintype α] {N : ℕ} {P : List (List α × ℕ)} :
    P ∈ validTPrescriptionsExact α N ↔
      IsTPrescription P ∧ maxCodewordLength P = N := by
  rw [validTPrescriptionsExact_def, Finset.mem_filter, mem_validTPrescriptionsLe_iff]
  constructor
  · rintro ⟨⟨hP, -⟩, hN⟩
    exact ⟨hP, hN⟩
  · rintro ⟨hP, hN⟩
    exact ⟨⟨hP, hN.le⟩, hN⟩

/-- The finite set of all simple T-prescriptions `P` over a finite alphabet `α` satisfying
`maxCodewordLength P ≤ N`. -/
noncomputable def simpleTPrescriptionsLe (α : Type*) [Fintype α] (N : ℕ) :
    Finset (List (List α × ℕ)) :=
  (validTPrescriptionsLe α N).filter fun P ↦ ∀ step ∈ P, step.2 = 1

/-- Definitional expansion of `simpleTPrescriptionsLe`. -/
theorem simpleTPrescriptionsLe_def (α : Type*) [Fintype α] (N : ℕ) :
    simpleTPrescriptionsLe α N =
      (validTPrescriptionsLe α N).filter fun P ↦ ∀ step ∈ P, step.2 = 1 := by
  rfl

@[simp, grind =]
theorem mem_simpleTPrescriptionsLe_iff [Fintype α] {N : ℕ} {P : List (List α × ℕ)} :
    P ∈ simpleTPrescriptionsLe α N ↔
      IsSimpleTPrescription P ∧ maxCodewordLength P ≤ N := by
  rw [simpleTPrescriptionsLe_def, Finset.mem_filter, mem_validTPrescriptionsLe_iff,
    isSimpleTPrescription_iff]
  tauto

/-- For every `N ≥ 1` over a nonempty finite alphabet `α`, the empty prescription `[]` belongs to
`simpleTPrescriptionsLe α N`, so `simpleTPrescriptionsLe α N` is nonempty. -/
theorem simpleTPrescriptionsLe_nonempty (α : Type*) [Fintype α] [Nonempty α]
    {N : ℕ} (hN : 1 ≤ N) :
    (simpleTPrescriptionsLe α N).Nonempty := by
  refine ⟨[], mem_simpleTPrescriptionsLe_iff.mpr ⟨isSimpleTPrescription_nil, ?_⟩⟩
  simpa using hN

/-- The finite set of all simple T-prescriptions `P` over a finite alphabet `α` of exact maximum
codeword length `maxCodewordLength P = N`. -/
noncomputable def simpleTPrescriptionsExact (α : Type*) [Fintype α] (N : ℕ) :
    Finset (List (List α × ℕ)) :=
  (simpleTPrescriptionsLe α N).filter fun P ↦ maxCodewordLength P = N

/-- Definitional expansion of `simpleTPrescriptionsExact`. -/
theorem simpleTPrescriptionsExact_def (α : Type*) [Fintype α] (N : ℕ) :
    simpleTPrescriptionsExact α N =
      (simpleTPrescriptionsLe α N).filter fun P ↦ maxCodewordLength P = N := by
  rfl

@[simp, grind =]
theorem mem_simpleTPrescriptionsExact_iff [Fintype α] {N : ℕ} {P : List (List α × ℕ)} :
    P ∈ simpleTPrescriptionsExact α N ↔
      IsSimpleTPrescription P ∧ maxCodewordLength P = N := by
  rw [simpleTPrescriptionsExact_def, Finset.mem_filter, mem_simpleTPrescriptionsLe_iff]
  constructor
  · rintro ⟨⟨hP, -⟩, hN⟩
    exact ⟨hP, hN⟩
  · rintro ⟨hP, hN⟩
    exact ⟨⟨hP, hN.le⟩, hN⟩

/-! ### Exact-length maxima and simple upper envelope -/

/-- The unrestricted exact-length maximum T-complexity
$C_{\mathrm{T}}(N) = \max\{C_{\mathrm{T}}(P) : P \text{ is valid and } \ell_{\max}(P) = N\}$,
valued in `WithBot ℝ` so that an empty exact-length class has maximum `⊥` ($-\infty$). -/
noncomputable def maxTComplexityExact (α : Type*) [Fintype α] (N : ℕ) : WithBot ℝ :=
  (validTPrescriptionsExact α N).sup fun P ↦ (tComplexity P : WithBot ℝ)

/-- Definitional expansion of `maxTComplexityExact`. -/
theorem maxTComplexityExact_def (α : Type*) [Fintype α] (N : ℕ) :
    maxTComplexityExact α N =
      (validTPrescriptionsExact α N).sup fun P ↦ (tComplexity P : WithBot ℝ) := by
  rfl

/-- Every valid T-prescription `P` of exact maximum codeword length `N` has T-complexity at most
`maxTComplexityExact α N`. -/
theorem le_maxTComplexityExact [Fintype α] {P : List (List α × ℕ)} {N : ℕ}
    (hP : IsTPrescription P) (hlen : maxCodewordLength P = N) :
    (tComplexity P : WithBot ℝ) ≤ maxTComplexityExact α N :=
  Finset.le_sup (f := fun Q ↦ (tComplexity Q : WithBot ℝ))
    (mem_validTPrescriptionsExact_iff.mpr ⟨hP, hlen⟩)

/-- Whenever at least one valid T-prescription has exact maximum codeword length `N`, the maximum
`maxTComplexityExact α N` is attained by some valid T-prescription of exact maximum codeword
length `N`. -/
theorem exists_eq_maxTComplexityExact [Fintype α] {N : ℕ}
    (hne : (validTPrescriptionsExact α N).Nonempty) :
    ∃ P : List (List α × ℕ),
      IsTPrescription P ∧ maxCodewordLength P = N ∧
        (tComplexity P : WithBot ℝ) = maxTComplexityExact α N := by
  obtain ⟨P, hP, hsup⟩ :=
    Finset.exists_mem_eq_sup (validTPrescriptionsExact α N) hne
      (fun Q ↦ (tComplexity Q : WithBot ℝ))
  rcases mem_validTPrescriptionsExact_iff.mp hP with ⟨hvalid, hlen⟩
  exact ⟨P, hvalid, hlen, hsup.symm⟩

/-- Every prescription in a nonempty `validTPrescriptionsExact α N` over `[Nonempty α]` satisfies
`1 ≤ N`. -/
theorem one_le_of_validTPrescriptionsExact_nonempty [Fintype α] [Nonempty α] {N : ℕ}
    (hne : (validTPrescriptionsExact α N).Nonempty) : 1 ≤ N := by
  obtain ⟨P, hP⟩ := hne
  rcases mem_validTPrescriptionsExact_iff.mp hP with ⟨hvalid, hlen⟩
  rw [← hlen, maxCodewordLength_eq hvalid]
  omega

/-- The unrestricted exact-length maximum `maxTComplexityExact α N` equals `⊥` ($-\infty$) if and
only if no valid T-prescription has exact maximum codeword length `N`. -/
@[simp]
theorem maxTComplexityExact_eq_bot_iff [Fintype α] {N : ℕ} :
    maxTComplexityExact α N = ⊥ ↔ validTPrescriptionsExact α N = ∅ := by
  rw [maxTComplexityExact_def, Finset.sup_eq_bot_iff, Finset.eq_empty_iff_forall_notMem]
  simp only [WithBot.coe_ne_bot, imp_false]

/-- The simple exact-length maximum T-complexity
$C_{\mathrm{T}}^{(1)}(N) = \max\{C_{\mathrm{T}}(P) : P \text{ is simple and }
\ell_{\max}(P) = N\}$,
valued in `WithBot ℝ` so that an empty exact-length class has maximum `⊥` ($-\infty$). -/
noncomputable def maxSimpleTComplexityExact (α : Type*) [Fintype α] (N : ℕ) : WithBot ℝ :=
  (simpleTPrescriptionsExact α N).sup fun P ↦ (tComplexity P : WithBot ℝ)

/-- Definitional expansion of `maxSimpleTComplexityExact`. -/
theorem maxSimpleTComplexityExact_def (α : Type*) [Fintype α] (N : ℕ) :
    maxSimpleTComplexityExact α N =
      (simpleTPrescriptionsExact α N).sup fun P ↦ (tComplexity P : WithBot ℝ) := by
  rfl

/-- Every simple T-prescription `P` of exact maximum codeword length `N` has T-complexity at most
`maxSimpleTComplexityExact α N`. -/
theorem le_maxSimpleTComplexityExact [Fintype α] {P : List (List α × ℕ)} {N : ℕ}
    (hP : IsSimpleTPrescription P) (hlen : maxCodewordLength P = N) :
    (tComplexity P : WithBot ℝ) ≤ maxSimpleTComplexityExact α N :=
  Finset.le_sup (f := fun Q ↦ (tComplexity Q : WithBot ℝ))
    (mem_simpleTPrescriptionsExact_iff.mpr ⟨hP, hlen⟩)

/-- Whenever at least one simple T-prescription has exact maximum codeword length `N`, the maximum
`maxSimpleTComplexityExact α N` is attained by some simple T-prescription of exact maximum
codeword length `N`. -/
theorem exists_eq_maxSimpleTComplexityExact [Fintype α] {N : ℕ}
    (hne : (simpleTPrescriptionsExact α N).Nonempty) :
    ∃ P : List (List α × ℕ),
      IsSimpleTPrescription P ∧ maxCodewordLength P = N ∧
        (tComplexity P : WithBot ℝ) = maxSimpleTComplexityExact α N := by
  obtain ⟨P, hP, hsup⟩ :=
    Finset.exists_mem_eq_sup (simpleTPrescriptionsExact α N) hne
      (fun Q ↦ (tComplexity Q : WithBot ℝ))
  rcases mem_simpleTPrescriptionsExact_iff.mp hP with ⟨hsimp, hlen⟩
  exact ⟨P, hsimp, hlen, hsup.symm⟩

/-- The simple exact-length maximum `maxSimpleTComplexityExact α N` equals `⊥` ($-\infty$) if and
only if no simple T-prescription has exact maximum codeword length `N`. -/
@[simp]
theorem maxSimpleTComplexityExact_eq_bot_iff [Fintype α] {N : ℕ} :
    maxSimpleTComplexityExact α N = ⊥ ↔ simpleTPrescriptionsExact α N = ∅ := by
  rw [maxSimpleTComplexityExact_def, Finset.sup_eq_bot_iff, Finset.eq_empty_iff_forall_notMem]
  simp only [WithBot.coe_ne_bot, imp_false]

/-- The simple upper-envelope T-complexity
$C_{\mathrm{T}}^{(1),\le}(N) = \max\{C_{\mathrm{T}}(P) : P \text{ is simple and }
\ell_{\max}(P) \le N\}$,
valued in `WithBot ℝ` for direct comparison with `maxTComplexityExact` and
`maxSimpleTComplexityExact`. -/
noncomputable def maxSimpleTComplexityEnvelope (α : Type*) [Fintype α] (N : ℕ) : WithBot ℝ :=
  (simpleTPrescriptionsLe α N).sup fun P ↦ (tComplexity P : WithBot ℝ)

/-- Definitional expansion of `maxSimpleTComplexityEnvelope`. -/
theorem maxSimpleTComplexityEnvelope_def (α : Type*) [Fintype α] (N : ℕ) :
    maxSimpleTComplexityEnvelope α N =
      (simpleTPrescriptionsLe α N).sup fun P ↦ (tComplexity P : WithBot ℝ) := by
  rfl

/-- Every simple T-prescription `P` with `maxCodewordLength P ≤ N` has T-complexity at most
`maxSimpleTComplexityEnvelope α N`. -/
theorem le_maxSimpleTComplexityEnvelope [Fintype α] {P : List (List α × ℕ)} {N : ℕ}
    (hP : IsSimpleTPrescription P) (hlen : maxCodewordLength P ≤ N) :
    (tComplexity P : WithBot ℝ) ≤ maxSimpleTComplexityEnvelope α N :=
  Finset.le_sup (f := fun Q ↦ (tComplexity Q : WithBot ℝ))
    (mem_simpleTPrescriptionsLe_iff.mpr ⟨hP, hlen⟩)

/-- For every `N ≥ 1` over a nonempty finite alphabet `α`, the simple upper envelope
`maxSimpleTComplexityEnvelope α N` is attained by some simple T-prescription `P` with
`maxCodewordLength P ≤ N`. -/
theorem exists_eq_maxSimpleTComplexityEnvelope (α : Type*) [Fintype α] [Nonempty α]
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ P : List (List α × ℕ),
      IsSimpleTPrescription P ∧ maxCodewordLength P ≤ N ∧
        (tComplexity P : WithBot ℝ) = maxSimpleTComplexityEnvelope α N := by
  obtain ⟨P, hP, hsup⟩ :=
    Finset.exists_mem_eq_sup (simpleTPrescriptionsLe α N)
      (simpleTPrescriptionsLe_nonempty α hN)
      (fun Q ↦ (tComplexity Q : WithBot ℝ))
  rcases mem_simpleTPrescriptionsLe_iff.mp hP with ⟨hsimp, hlen⟩
  exact ⟨P, hsimp, hlen, hsup.symm⟩

/-- The real-valued simple upper-envelope T-complexity
$C_{\mathrm{T}}^{(1),\le}(N) \in \mathbb{R}$, intended for $N \ge 1$ over a nonempty alphabet
(totalized to `0` on `⊥` when `N = 0` or `α` is empty). -/
noncomputable def maxSimpleTComplexityLe (α : Type*) [Fintype α] (N : ℕ) : ℝ :=
  (maxSimpleTComplexityEnvelope α N).unbotD 0

/-- Definitional expansion of `maxSimpleTComplexityLe`. -/
theorem maxSimpleTComplexityLe_def (α : Type*) [Fintype α] (N : ℕ) :
    maxSimpleTComplexityLe α N = (maxSimpleTComplexityEnvelope α N).unbotD 0 := by
  rfl

/-- For every `N ≥ 1` over a nonempty finite alphabet `α`, the real-valued simple upper envelope
`maxSimpleTComplexityLe α N` is attained by some simple T-prescription `P` with
`maxCodewordLength P ≤ N`. -/
theorem exists_eq_maxSimpleTComplexityLe (α : Type*) [Fintype α] [Nonempty α]
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ P : List (List α × ℕ),
      IsSimpleTPrescription P ∧ maxCodewordLength P ≤ N ∧
        tComplexity P = maxSimpleTComplexityLe α N := by
  obtain ⟨P, hsimp, hlen, heq⟩ := exists_eq_maxSimpleTComplexityEnvelope α hN
  refine ⟨P, hsimp, hlen, ?_⟩
  rw [maxSimpleTComplexityLe_def, ← heq]
  rfl

/-- For every `N ≥ 1` over a nonempty finite alphabet `α`, the coercion of
`maxSimpleTComplexityLe α N` to `WithBot ℝ` equals `maxSimpleTComplexityEnvelope α N`. -/
theorem coe_maxSimpleTComplexityLe_eq_envelope (α : Type*) [Fintype α] [Nonempty α]
    {N : ℕ} (hN : 1 ≤ N) :
    ((maxSimpleTComplexityLe α N : ℝ) : WithBot ℝ) = maxSimpleTComplexityEnvelope α N := by
  obtain ⟨P, -, -, heq⟩ := exists_eq_maxSimpleTComplexityEnvelope α hN
  rw [maxSimpleTComplexityLe_def, ← heq]
  rfl

/-- Every simple T-prescription `P` with `maxCodewordLength P ≤ N` has T-complexity at most
`maxSimpleTComplexityLe α N`. -/
theorem le_maxSimpleTComplexityLe [Fintype α] {P : List (List α × ℕ)} {N : ℕ}
    (hP : IsSimpleTPrescription P) (hlen : maxCodewordLength P ≤ N) :
    tComplexity P ≤ maxSimpleTComplexityLe α N := by
  have hmem : P ∈ simpleTPrescriptionsLe α N := mem_simpleTPrescriptionsLe_iff.mpr ⟨hP, hlen⟩
  obtain ⟨Q, -, hsup⟩ :=
    Finset.exists_mem_eq_sup (simpleTPrescriptionsLe α N) ⟨P, hmem⟩
      (fun R ↦ (tComplexity R : WithBot ℝ))
  have hle : (tComplexity P : WithBot ℝ) ≤ (tComplexity Q : WithBot ℝ) := by
    rw [← hsup]
    exact le_maxSimpleTComplexityEnvelope hP hlen
  rw [maxSimpleTComplexityLe_def, maxSimpleTComplexityEnvelope_def, hsup]
  exact WithBot.coe_le_coe.mp hle

/-- The simple exact-length maximum is bounded above by the simple upper envelope:
$C_{\mathrm{T}}^{(1)}(N) \le C_{\mathrm{T}}^{(1),\le}(N)$. -/
theorem maxSimpleTComplexityExact_le_envelope (α : Type*) [Fintype α] (N : ℕ) :
    maxSimpleTComplexityExact α N ≤ maxSimpleTComplexityEnvelope α N := by
  rw [maxSimpleTComplexityExact_def, maxSimpleTComplexityEnvelope_def]
  refine Finset.sup_mono fun P hP ↦ ?_
  rcases mem_simpleTPrescriptionsExact_iff.mp hP with ⟨hsimp, hlen⟩
  exact mem_simpleTPrescriptionsLe_iff.mpr ⟨hsimp, hlen.le⟩

/-- The simple exact-length maximum is bounded above by the unrestricted exact-length maximum:
$C_{\mathrm{T}}^{(1)}(N) \le C_{\mathrm{T}}(N)$. -/
theorem maxSimpleTComplexityExact_le_maxTComplexityExact (α : Type*) [Fintype α] (N : ℕ) :
    maxSimpleTComplexityExact α N ≤ maxTComplexityExact α N := by
  rw [maxSimpleTComplexityExact_def, maxTComplexityExact_def]
  refine Finset.sup_mono fun P hP ↦ ?_
  rcases mem_simpleTPrescriptionsExact_iff.mp hP with ⟨hsimp, hlen⟩
  exact mem_validTPrescriptionsExact_iff.mpr ⟨hsimp.isTPrescription, hlen⟩

/-- The simple upper envelope `N ↦ maxSimpleTComplexityEnvelope α N` is monotone. -/
theorem maxSimpleTComplexityEnvelope_mono (α : Type*) [Fintype α] {N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    maxSimpleTComplexityEnvelope α N₁ ≤ maxSimpleTComplexityEnvelope α N₂ := by
  rw [maxSimpleTComplexityEnvelope_def, maxSimpleTComplexityEnvelope_def]
  refine Finset.sup_mono fun P hP ↦ ?_
  rcases mem_simpleTPrescriptionsLe_iff.mp hP with ⟨hsimp, hlen⟩
  exact mem_simpleTPrescriptionsLe_iff.mpr ⟨hsimp, hlen.trans h⟩

end Papers.arxiv_2606_13766

end
