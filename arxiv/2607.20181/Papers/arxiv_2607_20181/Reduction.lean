module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe de Groote, Vincent Tourneur, "A
   Typing System for the Linear Lambda-Calculus in de Bruijn Notation", arXiv:2607.20181,
   https://arxiv.org/abs/2607.20181, DOI: https://doi.org/10.4204/EPTCS.449.5. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Relation
public import Papers.arxiv_2607_20181.Syntax

/-!
# Beta-Reduction with de Bruijn Indices

This module formalizes under standard Lean axioms de Bruijn index lifting, substitution,
one-step $\beta$-contraction, and reflexive-transitive $\beta$-reduction for untyped and simply
typed $\lambda$-terms in de Bruijn notation, together with occurrence-counting equations and
admissibility of generalized weakening in the simply typed $\lambda$-calculus.

## Main declarations

* `Papers.arxiv_2607_20181.lift`: de Bruijn lifting operation `↑^k_i(t)` incrementing free
  indices at or above `i` by `k`.
* `Papers.arxiv_2607_20181.STTyping.lift_insert` and
  `Papers.arxiv_2607_20181.STTyping.lift_append_right`: admissibility of generalized environment
  weakening in the simply typed $\lambda$-calculus via lifting.
* `Papers.arxiv_2607_20181.subst`: de Bruijn substitution `t[i := u]` replacing index `i` by
  lifted term `↑^i_0(u)` and decrementing free indices strictly above `i`.
* `Papers.arxiv_2607_20181.BetaContract`: one-step $\beta$-contraction relation `t →_β u`.
* `Papers.arxiv_2607_20181.BetaReduce`: reflexive-transitive $\beta$-reduction closure
  `t →*_β u`.

## Source correspondence

Formalizes Section 5 of `LSFA9.tex`:
* Generalized weakening discussion for `STTyping` (lines 881–900): `STTyping.lift_insert` and
  `STTyping.lift_append_right`.
* Definition 15 (`\liftt{t}{k}{i}`, lines 902–915): `lift`, `lift_var_def`, `lift_zero_left`, and
  occurrence equations `occ_lift_of_lt`, `occ_lift_of_between`, and `occ_lift_add`.
* Definition 16 (`\sbstt{t}{i}{u}`, lines 920–936): `subst`, `subst_var_def`, `subst_var_self`,
  `subst_of_occ_eq_zero_of_lt`, and occurrence equations `occ_subst_of_lt` and `occ_subst_of_ge`.
* Definition 17 (`\label{def:beta}`, lines 940–965) and reflexive-transitive closure (line 967):
  `BetaContract`, `BetaReduce`, congruence rules, and concrete $\beta$-contraction identities.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_20181

/-! ### De Bruijn index lifting -/

/-- De Bruijn lifting `lift t k i` (`↑^k_i(t)`), incrementing every index `j ≥ i` occurring in `t`
at binder depth `0` by `k` while incrementing the cutoff `i` under each $\lambda$-abstraction. -/
def lift {C : Type*} : Term C → ℕ → ℕ → Term C
  | .const c, _, _ => .const c
  | .var j, k, i => if j < i then .var j else .var (j + k)
  | .app t₁ t₂, k, i => .app (lift t₁ k i) (lift t₂ k i)
  | .abs t₁, k, i => .abs (lift t₁ k (i + 1))

@[simp]
lemma lift_const {C : Type*} (c : C) (k i : ℕ) :
    lift (.const c) k i = .const c :=
  rfl

/-- Unfolding equation for `lift` on a de Bruijn index `.var j`. -/
lemma lift_var_def {C : Type*} (j k i : ℕ) :
    lift (.var j : Term C) k i = if j < i then .var j else .var (j + k) :=
  rfl

lemma lift_var_of_lt {C : Type*} {j i : ℕ} (k : ℕ) (h : j < i) :
    lift (.var j : Term C) k i = .var j := by
  simp [lift_var_def, h]

lemma lift_var_of_ge {C : Type*} {j i : ℕ} (k : ℕ) (h : i ≤ j) :
    lift (.var j : Term C) k i = .var (j + k) := by
  simp [lift_var_def, Nat.not_lt.mpr h]

@[simp]
lemma lift_var_zero {C : Type*} (j k : ℕ) :
    lift (.var j : Term C) k 0 = .var (j + k) :=
  lift_var_of_ge k (Nat.zero_le j)

@[simp]
lemma lift_app {C : Type*} (t₁ t₂ : Term C) (k i : ℕ) :
    lift (.app t₁ t₂) k i = .app (lift t₁ k i) (lift t₂ k i) :=
  rfl

@[simp]
lemma lift_abs {C : Type*} (t₁ : Term C) (k i : ℕ) :
    lift (.abs t₁) k i = .abs (lift t₁ k (i + 1)) :=
  rfl

/-- Lifting by `0` leaves every $\lambda$-term unchanged at any cutoff `i`. -/
@[simp]
lemma lift_zero_left {C : Type*} (t : Term C) (i : ℕ) :
    lift t 0 i = t := by
  induction t generalizing i with
  | const c => rfl
  | var j =>
    rw [lift_var_def]
    split_ifs <;> simp
  | app t₁ t₂ ih₁ ih₂ => simp [ih₁ i, ih₂ i]
  | abs t₁ ih => simp [ih (i + 1)]

/-- If all free indices of `t` are strictly below `i`, lifting at cutoff `i` leaves `t`
unchanged. -/
lemma lift_eq_self_of_occ_eq_zero {C : Type*} {t : Term C} {i : ℕ} (k : ℕ)
    (h : ∀ j, i ≤ j → occ j t = 0) : lift t k i = t := by
  induction t generalizing i with
  | const c => rfl
  | var j =>
    by_cases hji : j < i
    · exact lift_var_of_lt k hji
    · have hij : i ≤ j := Nat.le_of_not_lt hji
      have hocc : occ j (.var j : Term C) = 0 := h j hij
      simp at hocc
  | app t₁ t₂ ih₁ ih₂ =>
    have h₁ : ∀ j, i ≤ j → occ j t₁ = 0 := fun j hj ↦ by
      have hsum : occ j t₁ + occ j t₂ = 0 := h j hj
      omega
    have h₂ : ∀ j, i ≤ j → occ j t₂ = 0 := fun j hj ↦ by
      have hsum : occ j t₁ + occ j t₂ = 0 := h j hj
      omega
    simp [ih₁ h₁, ih₂ h₂]
  | abs t₁ ih =>
    have h₁ : ∀ j, i + 1 ≤ j → occ j t₁ = 0 := by
      intro j hj
      cases j with
      | zero => omega
      | succ m =>
        have hm : i ≤ m := Nat.le_of_succ_le_succ hj
        exact h m hm
    simp [ih h₁]

/-- Composing two lifts with nested cutoffs `i ≤ m ≤ i + k₁` collapses to a single lift by
`k₁ + k₂` at cutoff `i`. -/
lemma lift_lift_of_le_of_le {C : Type*} (t : Term C) {k₁ k₂ i m : ℕ}
    (him : i ≤ m) (hmi : m ≤ i + k₁) :
    lift (lift t k₁ i) k₂ m = lift t (k₁ + k₂) i := by
  induction t generalizing i m with
  | const c => rfl
  | var j =>
    by_cases hji : j < i
    · have hjm : j < m := Nat.lt_of_lt_of_le hji him
      rw [lift_var_of_lt k₁ hji, lift_var_of_lt k₂ hjm, lift_var_of_lt (k₁ + k₂) hji]
    · have hij : i ≤ j := Nat.le_of_not_lt hji
      have hjkm : m ≤ j + k₁ := by omega
      rw [lift_var_of_ge k₁ hij, lift_var_of_ge k₂ hjkm, lift_var_of_ge (k₁ + k₂) hij,
        Nat.add_assoc]
  | app t₁ t₂ ih₁ ih₂ =>
    simp [ih₁ him hmi, ih₂ him hmi]
  | abs t₁ ih =>
    simp [ih (Nat.succ_le_succ him) (by omega)]

/-- Occurrence count below the cutoff `i` is unchanged by `lift t k i`. -/
lemma occ_lift_of_lt {C : Type*} (t : Term C) (k : ℕ) {j i : ℕ} (h : j < i) :
    occ j (lift t k i) = occ j t := by
  induction t generalizing j i with
  | const c => rfl
  | var m =>
    by_cases hmi : m < i
    · rw [lift_var_of_lt k hmi]
    · have him : i ≤ m := Nat.le_of_not_lt hmi
      rw [lift_var_of_ge k him, occ_var_of_ne (by omega), occ_var_of_ne (by omega)]
  | app t₁ t₂ ih₁ ih₂ =>
    simp [ih₁ h, ih₂ h]
  | abs t₁ ih =>
    simp [ih (Nat.succ_lt_succ h)]

/-- Indices in the freshly opened interval `[i, i + k)` do not occur free in `lift t k i`. -/
lemma occ_lift_of_between {C : Type*} (t : Term C) {j k i : ℕ}
    (hij : i ≤ j) (hjk : j < i + k) : occ j (lift t k i) = 0 := by
  induction t generalizing j i with
  | const c => rfl
  | var m =>
    by_cases hmi : m < i
    · rw [lift_var_of_lt k hmi, occ_var_of_ne (by omega)]
    · rw [lift_var_of_ge k (Nat.le_of_not_lt hmi), occ_var_of_ne (by omega)]
  | app t₁ t₂ ih₁ ih₂ =>
    simp [ih₁ hij hjk, ih₂ hij hjk]
  | abs t₁ ih =>
    simp [ih (Nat.succ_le_succ hij) (by omega)]

/-- Occurrence count at `j + k` in `lift t k i` equals the occurrence count at `j` in `t` whenever
`i ≤ j`. -/
lemma occ_lift_add {C : Type*} (t : Term C) (k : ℕ) {j i : ℕ} (hij : i ≤ j) :
    occ (j + k) (lift t k i) = occ j t := by
  induction t generalizing j i with
  | const c => rfl
  | var m =>
    by_cases hmi : m < i
    · rw [lift_var_of_lt k hmi, occ_var_of_ne (by omega), occ_var_of_ne (by omega)]
    · rw [lift_var_of_ge k (Nat.le_of_not_lt hmi), occ_var, occ_var]
      by_cases hjm : j = m <;> simp [hjm]
  | app t₁ t₂ ih₁ ih₂ =>
    simp [ih₁ hij, ih₂ hij]
  | abs t₁ ih =>
    have hshift : j + k + 1 = j + 1 + k := by omega
    rw [lift_abs, occ_abs, occ_abs, hshift]
    exact ih (Nat.succ_le_succ hij)

/-! ### Generalized weakening in the simply typed lambda-calculus -/

/-- Generalized environment insertion (weakening) for the simply typed $\lambda$-calculus in de
Bruijn notation: inserting `Δ` of length `k` to the left of suffix `Γ₂` of length `i` preserves
typing when `t` is lifted by `lift t k i`. -/
theorem STTyping.lift_insert {C A : Type*} {τ : C → Ty A}
    {Γ₁ Γ₂ : Env A} (Δ : Env A) {t : Term C} {α : Ty A} {k i : ℕ}
    (h : STTyping τ (Γ₁ ++ Γ₂) t α) (hi : Γ₂.length = i) (hk : Δ.length = k) :
    STTyping τ (Γ₁ ++ Δ ++ Γ₂) (lift t k i) α := by
  induction t generalizing Γ₂ α i with
  | const c =>
    rw [stTyping_const_iff] at h
    subst h
    exact .const _ c
  | var j =>
    rw [stTyping_var_iff] at h
    by_cases hji : j < i
    · rw [lift_var_of_lt k hji, stTyping_var_iff]
      have hj₂ : j < Γ₂.length := hi ▸ hji
      rw [envGet_append_right hj₂] at h ⊢
      exact h
    · have hij : i ≤ j := Nat.le_of_not_lt hji
      rw [lift_var_of_ge k hij, stTyping_var_iff]
      have hj₂ : Γ₂.length ≤ j := hi ▸ hij
      rw [envGet_append_left hj₂] at h
      have hjk₂ : Γ₂.length ≤ j + k := by omega
      rw [envGet_append_left hjk₂]
      have hΔ : Δ.length ≤ j + k - Γ₂.length := by omega
      rw [envGet_append_left hΔ]
      have hidx : j + k - Γ₂.length - Δ.length = j - Γ₂.length := by omega
      rw [hidx]
      exact h
  | app t₁ t₂ ih₁ ih₂ =>
    rcases stTyping_app_iff.mp h with ⟨β, h₁, h₂⟩
    exact .app (ih₁ h₁ hi) (ih₂ h₂ hi)
  | abs t₁ ih =>
    rcases stTyping_abs_iff.mp h with ⟨β, γ, rfl, h₁⟩
    rw [lift_abs]
    apply STTyping.abs
    have hassoc₁ : (Γ₁ ++ Γ₂) ++ [β] = Γ₁ ++ (Γ₂ ++ [β]) := List.append_assoc Γ₁ Γ₂ [β]
    have hassoc₂ : (Γ₁ ++ Δ ++ Γ₂) ++ [β] = Γ₁ ++ Δ ++ (Γ₂ ++ [β]) :=
      List.append_assoc (Γ₁ ++ Δ) Γ₂ [β]
    rw [hassoc₂]
    apply ih (hassoc₁ ▸ h₁)
    simp [hi]

/-- Right-append weakening rule for the simply typed $\lambda$-calculus in de Bruijn notation:
if `⊢_st Γ ↣ t : α`, then `⊢_st (Γ ++ Δ) ↣ ↑^|Δ|_0(t) : α`. -/
theorem STTyping.lift_append_right {C A : Type*} {τ : C → Ty A}
    {Γ : Env A} (Δ : Env A) {t : Term C} {α : Ty A}
    (h : STTyping τ Γ t α) :
    STTyping τ (Γ ++ Δ) (lift t Δ.length 0) α := by
  have h' : STTyping τ (Γ ++ []) t α := by simpa using h
  simpa using h'.lift_insert Δ (Γ₂ := []) rfl rfl

/-! ### De Bruijn substitution -/

/-- De Bruijn substitution `subst t i u` (`t[i := u]`), replacing free occurrences of index `i` by
`lift u i 0` and decrementing free indices strictly greater than `i`. -/
def subst {C : Type*} : Term C → ℕ → Term C → Term C
  | .const c, _, _ => .const c
  | .var j, i, u =>
      if j < i then .var j
      else if j = i then lift u i 0
      else .var (j - 1)
  | .app t₁ t₂, i, u => .app (subst t₁ i u) (subst t₂ i u)
  | .abs t₁, i, u => .abs (subst t₁ (i + 1) u)

@[simp]
lemma subst_const {C : Type*} (c : C) (i : ℕ) (u : Term C) :
    subst (.const c) i u = .const c :=
  rfl

/-- Unfolding equation for `subst` on a de Bruijn index `.var j`. -/
lemma subst_var_def {C : Type*} (j i : ℕ) (u : Term C) :
    subst (.var j) i u =
      if j < i then .var j
      else if j = i then lift u i 0
      else .var (j - 1) :=
  rfl

lemma subst_var_of_lt {C : Type*} {j i : ℕ} (u : Term C) (h : j < i) :
    subst (.var j) i u = .var j := by
  simp [subst_var_def, h]

@[simp]
lemma subst_var_self {C : Type*} (i : ℕ) (u : Term C) :
    subst (.var i) i u = lift u i 0 := by
  simp [subst_var_def]

lemma subst_var_of_gt {C : Type*} {j i : ℕ} (u : Term C) (h : i < j) :
    subst (.var j) i u = .var (j - 1) := by
  simp [subst_var_def, Nat.not_lt.mpr (Nat.le_of_lt h), Nat.ne_of_gt h]

@[simp]
lemma subst_app {C : Type*} (t₁ t₂ : Term C) (i : ℕ) (u : Term C) :
    subst (.app t₁ t₂) i u = .app (subst t₁ i u) (subst t₂ i u) :=
  rfl

@[simp]
lemma subst_abs {C : Type*} (t₁ : Term C) (i : ℕ) (u : Term C) :
    subst (.abs t₁) i u = .abs (subst t₁ (i + 1) u) :=
  rfl

/-- If every free index of `t` is strictly below `i`, substituting at `i` leaves `t` unchanged. -/
lemma subst_of_occ_eq_zero_of_lt {C : Type*} {t : Term C} {i : ℕ} (u : Term C)
    (h : ∀ j, i ≤ j → occ j t = 0) : subst t i u = t := by
  induction t generalizing i with
  | const c => rfl
  | var j =>
    by_cases hji : j < i
    · exact subst_var_of_lt u hji
    · have hij : i ≤ j := Nat.le_of_not_lt hji
      have hocc : occ j (.var j : Term C) = 0 := h j hij
      simp at hocc
  | app t₁ t₂ ih₁ ih₂ =>
    have h₁ : ∀ j, i ≤ j → occ j t₁ = 0 := fun j hj ↦ by
      have hsum : occ j t₁ + occ j t₂ = 0 := h j hj
      omega
    have h₂ : ∀ j, i ≤ j → occ j t₂ = 0 := fun j hj ↦ by
      have hsum : occ j t₁ + occ j t₂ = 0 := h j hj
      omega
    simp [ih₁ h₁, ih₂ h₂]
  | abs t₁ ih =>
    have h₁ : ∀ j, i + 1 ≤ j → occ j t₁ = 0 := by
      intro j hj
      cases j with
      | zero => omega
      | succ m => exact h m (Nat.le_of_succ_le_succ hj)
    simp [ih h₁]

/-- Substituting any term `u` for a fresh lifted index in `lift t 1 i` recovers `t`. -/
@[simp]
lemma subst_lift_one {C : Type*} (t : Term C) (i : ℕ) (u : Term C) :
    subst (lift t 1 i) i u = t := by
  induction t generalizing i with
  | const c => rfl
  | var j =>
    by_cases hji : j < i
    · rw [lift_var_of_lt 1 hji, subst_var_of_lt u hji]
    · have hij : i ≤ j := Nat.le_of_not_lt hji
      rw [lift_var_of_ge 1 hij, subst_var_of_gt u (by omega)]
      simp
  | app t₁ t₂ ih₁ ih₂ =>
    simp [ih₁ i, ih₂ i]
  | abs t₁ ih =>
    simp [ih (i + 1)]

/-- Free occurrences at indices `j < i` are unaffected by substituting `u` at `i`, because
`lift u i 0` has no free indices strictly below `i`. -/
lemma occ_subst_of_lt {C : Type*} (t u : Term C) {j i : ℕ} (h : j < i) :
    occ j (subst t i u) = occ j t := by
  induction t generalizing j i with
  | const c => rfl
  | var m =>
    rcases lt_trichotomy m i with hmi | rfl | him
    · rw [subst_var_of_lt u hmi]
    · rw [subst_var_self, occ_lift_of_between u (Nat.zero_le j) (by omega),
        occ_var_of_ne (Nat.ne_of_lt h)]
    · rw [subst_var_of_gt u him, occ_var_of_ne (by omega), occ_var_of_ne (by omega)]
  | app t₁ t₂ ih₁ ih₂ =>
    simp [ih₁ h, ih₂ h]
  | abs t₁ ih =>
    simp [ih (Nat.succ_lt_succ h)]

/-- Free occurrences at index `j ≥ i` in `subst t i u` come from shifted occurrences at `j + 1` in
`t` together with `occ i t` copies of `occ (j - i) u`. -/
lemma occ_subst_of_ge {C : Type*} (t u : Term C) {j i : ℕ} (hij : i ≤ j) :
    occ j (subst t i u) = occ (j + 1) t + occ i t * occ (j - i) u := by
  induction t generalizing j i with
  | const c => simp
  | var m =>
    rcases lt_trichotomy m i with hmi | hmeq | him
    · rw [subst_var_of_lt u hmi, occ_var_of_ne (by omega), occ_var_of_ne (by omega),
        occ_var_of_ne (by omega)]
      simp
    · subst hmeq
      rw [subst_var_self, occ_var_of_ne (by omega), occ_var_self]
      have hji : j - m + m = j := Nat.sub_add_cancel hij
      have hl : occ j (lift u m 0) = occ (j - m) u := by
        simpa [hji] using occ_lift_add u m (Nat.zero_le (j - m))
      omega
    · rw [subst_var_of_gt u him, occ_var_of_ne (Nat.ne_of_lt him)]
      by_cases hjm : j + 1 = m
      · subst hjm
        simp
      · rw [occ_var_of_ne (by omega), occ_var_of_ne hjm]
        simp
  | app t₁ t₂ ih₁ ih₂ =>
    rw [subst_app, occ_app, ih₁ hij, ih₂ hij, occ_app, occ_app, Nat.add_mul]
    omega
  | abs t₁ ih =>
    have hsub : j + 1 - (i + 1) = j - i := Nat.succ_sub_succ_eq_sub j i
    rw [subst_abs, occ_abs, ih (Nat.succ_le_succ hij), occ_abs, occ_abs, hsub]

/-! ### Beta-contraction and beta-reduction -/

/-- One-step $\beta$-contraction `BetaContract t u` (`t →_β u`) on de Bruijn $\lambda$-terms,
generated by redex contraction `((λ t) u) →_β t[0 := u]` and compatibility under application and
$\lambda$-abstraction. -/
inductive BetaContract {C : Type*} : Term C → Term C → Prop
  /-- Contraction of a $\beta$-redex `((λ t) u)` to `subst t 0 u`. -/
  | beta (t u : Term C) : BetaContract (.app (.abs t) u) (subst t 0 u)
  /-- Left congruence under application. -/
  | appLeft {t u : Term C} (v : Term C) :
      BetaContract t u → BetaContract (.app t v) (.app u v)
  /-- Right congruence under application. -/
  | appRight (v : Term C) {t u : Term C} :
      BetaContract t u → BetaContract (.app v t) (.app v u)
  /-- Congruence under $\lambda$-abstraction. -/
  | abs {t u : Term C} :
      BetaContract t u → BetaContract (.abs t) (.abs u)

/-- Reflexive-transitive $\beta$-reduction relation `BetaReduce t u` (`t →*_β u`), defined as the
reflexive-transitive closure of `BetaContract`. -/
def BetaReduce {C : Type*} (t u : Term C) : Prop :=
  Relation.ReflTransGen BetaContract t u

/-- Unfolding equation for `BetaReduce`. -/
lemma betaReduce_def {C : Type*} (t u : Term C) :
    BetaReduce t u = Relation.ReflTransGen BetaContract t u :=
  rfl

/-- Equivalence characterization of `BetaReduce` via `Relation.ReflTransGen`. -/
lemma betaReduce_iff {C : Type*} {t u : Term C} :
    BetaReduce t u ↔ Relation.ReflTransGen BetaContract t u :=
  Iff.rfl

@[simp]
lemma not_betaContract_const {C : Type*} (c : C) (u : Term C) :
    ¬ BetaContract (.const c) u := by
  rintro ⟨⟩

@[simp]
lemma not_betaContract_var {C : Type*} (i : ℕ) (u : Term C) :
    ¬ BetaContract (.var i : Term C) u := by
  rintro ⟨⟩

@[simp]
lemma betaContract_abs_iff {C : Type*} {t w : Term C} :
    BetaContract (.abs t) w ↔ ∃ u, w = .abs u ∧ BetaContract t u := by
  constructor
  · intro h
    cases h with
    | abs h' => exact ⟨_, rfl, h'⟩
  · rintro ⟨u, rfl, h⟩
    exact .abs h

lemma betaContract_app_iff {C : Type*} {t₁ t₂ w : Term C} :
    BetaContract (.app t₁ t₂) w ↔
      (∃ s, t₁ = .abs s ∧ w = subst s 0 t₂) ∨
        (∃ u₁, w = .app u₁ t₂ ∧ BetaContract t₁ u₁) ∨
        (∃ u₂, w = .app t₁ u₂ ∧ BetaContract t₂ u₂) := by
  constructor
  · intro h
    cases h with
    | beta s u => exact Or.inl ⟨s, rfl, rfl⟩
    | appLeft _ h₁ => exact Or.inr (Or.inl ⟨_, rfl, h₁⟩)
    | appRight _ h₂ => exact Or.inr (Or.inr ⟨_, rfl, h₂⟩)
  · rintro (⟨s, rfl, rfl⟩ | ⟨u₁, rfl, h₁⟩ | ⟨u₂, rfl, h₂⟩)
    · exact .beta s t₂
    · exact .appLeft t₂ h₁
    · exact .appRight t₁ h₂

/-- Reflexivity of $\beta$-reduction. -/
@[refl]
lemma BetaReduce.refl {C : Type*} (t : Term C) : BetaReduce t t :=
  Relation.ReflTransGen.refl

/-- Every one-step $\beta$-contraction is a $\beta$-reduction. -/
lemma BetaReduce.single {C : Type*} {t u : Term C} (h : BetaContract t u) :
    BetaReduce t u :=
  Relation.ReflTransGen.single h

/-- Transitivity of $\beta$-reduction. -/
@[trans]
lemma BetaReduce.trans {C : Type*} {t u v : Term C}
    (h₁ : BetaReduce t u) (h₂ : BetaReduce u v) : BetaReduce t v :=
  Relation.ReflTransGen.trans h₁ h₂

/-- Prepending a single $\beta$-contraction to a $\beta$-reduction sequence. -/
lemma BetaReduce.head {C : Type*} {t u v : Term C}
    (h₁ : BetaContract t u) (h₂ : BetaReduce u v) : BetaReduce t v :=
  Relation.ReflTransGen.head h₁ h₂

/-- Appending a single $\beta$-contraction to a $\beta$-reduction sequence. -/
lemma BetaReduce.tail {C : Type*} {t u v : Term C}
    (h₁ : BetaReduce t u) (h₂ : BetaContract u v) : BetaReduce t v :=
  Relation.ReflTransGen.tail h₁ h₂

/-- Left application congruence for $\beta$-reduction. -/
lemma BetaReduce.appLeft {C : Type*} {t u : Term C} (v : Term C)
    (h : BetaReduce t u) : BetaReduce (.app t v) (.app u v) := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.tail (.appLeft v hstep)

/-- Right application congruence for $\beta$-reduction. -/
lemma BetaReduce.appRight {C : Type*} (v : Term C) {t u : Term C}
    (h : BetaReduce t u) : BetaReduce (.app v t) (.app v u) := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.tail (.appRight v hstep)

/-- Simultaneous application congruence for $\beta$-reduction. -/
lemma BetaReduce.app {C : Type*} {t₁ u₁ t₂ u₂ : Term C}
    (h₁ : BetaReduce t₁ u₁) (h₂ : BetaReduce t₂ u₂) :
    BetaReduce (.app t₁ t₂) (.app u₁ u₂) :=
  (h₁.appLeft t₂).trans (h₂.appRight u₁)

/-- Congruence under $\lambda$-abstraction for $\beta$-reduction. -/
lemma BetaReduce.abs {C : Type*} {t u : Term C}
    (h : BetaReduce t u) : BetaReduce (.abs t) (.abs u) := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.tail (.abs hstep)

@[simp]
lemma betaReduce_const_iff {C : Type*} {c : C} {u : Term C} :
    BetaReduce (.const c) u ↔ u = .const c :=
  Relation.reflTransGen_iff_eq (not_betaContract_const c)

@[simp]
lemma betaReduce_var_iff {C : Type*} {i : ℕ} {u : Term C} :
    BetaReduce (.var i : Term C) u ↔ u = .var i :=
  Relation.reflTransGen_iff_eq (not_betaContract_var i)

/-! ### Concrete beta-contraction sanity checks -/

/-- Applying the identity combinator `(λ 0)` to any term `u` $\beta$-contracts in one step to
`u`. -/
theorem betaContract_id_app {C : Type*} (u : Term C) :
    BetaContract (.app (.abs (.var 0)) u) u := by
  simpa using BetaContract.beta (.var 0) u

/-- Applying `(λ (λ (1 0)))` to a term `u` $\beta$-contracts in one step to `(λ (↑^1_0(u) 0))`,
illustrating index lifting of `u` when substituted underneath an inner $\lambda$-abstraction. -/
theorem betaContract_eta_redex_under_abs {C : Type*} (u : Term C) :
    BetaContract (.app (.abs (.abs (.app (.var 1) (.var 0)))) u)
      (.abs (.app (lift u 1 0) (.var 0))) := by
  have h0 : subst (.var 0 : Term C) 1 u = .var 0 := subst_var_of_lt u Nat.zero_lt_one
  simpa [h0] using BetaContract.beta (.abs (.app (.var 1) (.var 0))) u

end Papers.arxiv_2607_20181
