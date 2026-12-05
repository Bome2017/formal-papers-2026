module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Wang, "Sparse Polynomial-Weighted
   Expansions", arXiv:2606.24972 (v4), https://arxiv.org/abs/2606.24972. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24972.PolynomialLocking
public import Papers.arxiv_2606_24972.InteriorBlocks
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Top-Newton Dichotomy, Trajectory Helpers, and Integral-Fibre Sampling

This module establishes the top-Newton coefficient dynamics under `graphStep` and `graphWalk`,
interior successor uniqueness, forward invariance and geometric growth of strictly exterior states,
the post-prefix trajectory decomposition into `interiorPrefix`, `transitionMidWord`, and
`exteriorSuffix` together with canonical interior walks and exterior suffix helpers, the
post-prefix interior-exterior span dichotomy, complex-root sublevel bounds for real polynomials,
dense integer Lagrange sampling estimates, and the Vandermonde integral-fibre cardinality bound,
following `arXiv:2606.24972v4` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_24972.topState_graphStep`,
  `Papers.arxiv_2606_24972.topState_graphWalk`,
  `Papers.arxiv_2606_24972.interior_successor_unique`,
  `Papers.arxiv_2606_24972.strictlyExterior_forward_invariant`,
  `Papers.arxiv_2606_24972.strictlyExterior_stateWalk_bounds`: top-Newton state evolution,
  interior successor uniqueness, and strictly exterior growth bounds.
- `Papers.arxiv_2606_24972.interiorPrefix`,
  `Papers.arxiv_2606_24972.canonicalInteriorWalk`,
  `Papers.arxiv_2606_24972.exteriorSuffix`,
  `Papers.arxiv_2606_24972.transitionMidWord`,
  `Papers.arxiv_2606_24972.trajectory_decomposition_and_span`,
  `Papers.arxiv_2606_24972.interior_exterior_dichotomy`: trajectory decomposition, canonical
  interior walk prefix properties, and post-prefix interior-exterior span dichotomy.
- `Papers.arxiv_2606_24972.card_int_sublevel_le`,
  `Papers.arxiv_2606_24972.sup_abs_eval_le_of_int_samples`,
  `Papers.arxiv_2606_24972.card_int_fibre_le`: polynomial sublevel bound, dense integer
  sampling inequality, and Vandermonde integral-fibre cardinality estimate.

## Source correspondence

- `EP260_v5.tex`, lines 493–566 and 728–765 (`arXiv:2606.24972v4`).
-/

public section

namespace Papers.arxiv_2606_24972

open Polynomial

/-! ### Top-Newton state map and interior-exterior dichotomy -/

/-- Single-gap carry-graph transform acts on the normalized top Newton state
$\mu = \vartheta_d / A$ by $\mu \mapsto b^g \mu - 1$. -/
theorem topState_graphStep {b Q d : ℕ} {A : ℤ} {w P : ℚ[X]} (hA_ne : A ≠ 0)
    (hA : (A : ℚ) = (Q : ℚ) * newtonCoeff w d) (hP : P.natDegree ≤ d) (g : ℕ) :
    topState A d (graphStep b Q w P g) = stateStep b (topState A d P) g := by
  have hA_q : (A : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hA_ne
  rw [topState_def, graphStep_def, newtonCoeff_sub, newtonCoeff_smul, newtonCoeff_smul,
    newtonCoeff_comp_X_sub_C_top hP (g : ℚ), stateStep_def, topState_def]
  rw [sub_div, mul_div_assoc, ← hA, div_self hA_q]

/-- Iterated carry-graph walk acts on the normalized top Newton state by `stateWalk`. -/
theorem topState_graphWalk {b Q d : ℕ} {A : ℤ} {w P : ℚ[X]} (hA_ne : A ≠ 0)
    (hA : (A : ℚ) = (Q : ℚ) * newtonCoeff w d) (hw : w.natDegree ≤ d) (hP : P.natDegree ≤ d)
    (gs : List ℕ) :
    topState A d (graphWalk b Q w P gs) = stateWalk b (topState A d P) gs := by
  induction gs generalizing P with
  | nil => simp
  | cons g gs ih =>
    rw [graphWalk_cons, stateWalk_cons, ← topState_graphStep hA_ne hA hP g]
    exact ih (natDegree_graphStep_le b Q hw hP g)

/-- From an interior state $0 < (b - 1) \mu < 1$, at most one gap $g$ leads to another interior
state. -/
theorem interior_successor_unique {b : ℕ} (hb : 2 ≤ b) {μ : ℚ} (hμ : IsInteriorState b μ)
    {g₁ g₂ : ℕ} (h₁ : IsInteriorState b (stateStep b μ g₁))
    (h₂ : IsInteriorState b (stateStep b μ g₂)) : g₁ = g₂ := by
  rw [isInteriorState_iff] at hμ h₁ h₂
  have hbm1 : (0 : ℚ) < ((b - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < b - 1)
  have hμ_pos : 0 < μ := (mul_pos_iff_of_pos_left hbm1).mp hμ.1
  have hstep_iff : ∀ g : ℕ,
      (0 < ((b - 1 : ℕ) : ℚ) * stateStep b μ g ∧
          ((b - 1 : ℕ) : ℚ) * stateStep b μ g < 1) ↔
        1 < (b : ℚ) ^ g * μ ∧ (b : ℚ) ^ g * μ < (b : ℚ) / ((b - 1 : ℕ) : ℚ) := fun g ↦ by
    rw [stateStep_def]
    have hmul : ((b - 1 : ℕ) : ℚ) * ((b : ℚ) ^ g * μ - 1) =
        ((b : ℚ) ^ g * μ) * ((b - 1 : ℕ) : ℚ) - ((b - 1 : ℕ) : ℚ) := by ring
    have hb_eq : 1 + ((b - 1 : ℕ) : ℚ) = (b : ℚ) := by exact_mod_cast (by omega : 1 + (b - 1) = b)
    rw [hmul, sub_pos, sub_lt_iff_lt_add, hb_eq, lt_div_iff₀ hbm1]
    refine ⟨fun ⟨hl, hu⟩ ↦ ⟨?_, hu⟩, fun ⟨hl, hu⟩ ↦ ⟨?_, hu⟩⟩
    · exact (mul_lt_mul_iff_left₀ hbm1).mp (by linarith)
    · have := (mul_lt_mul_iff_left₀ hbm1).mpr hl; linarith
  have h1' := (hstep_iff g₁).mp h₁
  have h2' := (hstep_iff g₂).mp h₂
  suffices haux : ∀ {x y : ℕ}, x < y →
      (1 < (b : ℚ) ^ x * μ ∧ (b : ℚ) ^ x * μ < (b : ℚ) / ((b - 1 : ℕ) : ℚ)) →
      (1 < (b : ℚ) ^ y * μ ∧ (b : ℚ) ^ y * μ < (b : ℚ) / ((b - 1 : ℕ) : ℚ)) → False by
    rcases lt_trichotomy g₁ g₂ with hlt | rfl | hgt
    · exact (haux hlt h1' h2').elim
    · rfl
    · exact (haux hgt h2' h1').elim
  intro x y hlt hx hy
  have hb1 : (1 : ℚ) ≤ (b : ℚ) := by exact_mod_cast (by omega : 1 ≤ b)
  have hpow : (b : ℚ) ^ (x + 1) ≤ (b : ℚ) ^ y := pow_le_pow_right₀ hb1 (Nat.succ_le_of_lt hlt)
  have hmul_b : (b : ℚ) * ((b : ℚ) ^ x * μ) ≤ (b : ℚ) ^ y * μ := by
    calc
      (b : ℚ) * ((b : ℚ) ^ x * μ) = (b : ℚ) ^ (x + 1) * μ := by rw [pow_succ']; ring
      _ ≤ (b : ℚ) ^ y * μ := mul_le_mul_of_nonneg_right hpow hμ_pos.le
  have hb0 : (0 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : 0 < b)
  have hge_b : (b : ℚ) < (b : ℚ) ^ y * μ := lt_of_lt_of_le (by nlinarith [hb0, hx.1]) hmul_b
  have hb_div : (b : ℚ) / ((b - 1 : ℕ) : ℚ) ≤ (b : ℚ) :=
    div_le_self hb0.le (by exact_mod_cast (by omega : 1 ≤ b - 1))
  linarith [hy.2]

/-- Lower strictly exterior state $\mu < 0$ is forward invariant with geometric growth
$\mu' < b^g \mu < 0$ under `stateStep`. -/
theorem stateStep_lt_mul_of_neg {b : ℕ} (hb : 2 ≤ b) {μ : ℚ} (hμ : μ < 0) (g : ℕ) :
    stateStep b μ g < (b : ℚ) ^ g * μ ∧ (b : ℚ) ^ g * μ < 0 := by
  have hpow : (0 : ℚ) < (b : ℚ) ^ g := pow_pos (by exact_mod_cast (by omega : 0 < b)) g
  rw [stateStep_def]
  exact ⟨by linarith, mul_neg_of_pos_of_neg hpow hμ⟩

/-- Upper strictly exterior displacement $E = (b - 1) \mu - 1 > 0$ grows by at least $b^g$
under `stateStep` for any gap $g \ge 1$. -/
theorem upperExterior_stateStep_ge {b : ℕ} (hb : 2 ≤ b) {μ : ℚ}
    (hE : 0 < ((b - 1 : ℕ) : ℚ) * μ - 1) {g : ℕ} (hg : 1 ≤ g) :
    0 < (b : ℚ) ^ g * (((b - 1 : ℕ) : ℚ) * μ - 1) ∧
      (b : ℚ) ^ g * (((b - 1 : ℕ) : ℚ) * μ - 1) ≤ ((b - 1 : ℕ) : ℚ) * stateStep b μ g - 1 := by
  have hpow0 : (0 : ℚ) < (b : ℚ) ^ g := pow_pos (by exact_mod_cast (by omega : 0 < b)) g
  refine ⟨mul_pos hpow0 hE, ?_⟩
  rw [stateStep_def]
  have hb_eq : ((b - 1 : ℕ) : ℚ) + 1 = (b : ℚ) := by exact_mod_cast (by omega : (b - 1) + 1 = b)
  have hdiff : ((b - 1 : ℕ) : ℚ) * ((b : ℚ) ^ g * μ - 1) - 1 -
      (b : ℚ) ^ g * (((b - 1 : ℕ) : ℚ) * μ - 1) = (b : ℚ) ^ g - (b : ℚ) := by
    calc
      ((b - 1 : ℕ) : ℚ) * ((b : ℚ) ^ g * μ - 1) - 1 -
          (b : ℚ) ^ g * (((b - 1 : ℕ) : ℚ) * μ - 1)
        = (b : ℚ) ^ g - (((b - 1 : ℕ) : ℚ) + 1) := by ring
      _ = (b : ℚ) ^ g - (b : ℚ) := by rw [hb_eq]
  have hpow : (b : ℚ) ≤ (b : ℚ) ^ g := by
    simpa using pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ b)) hg
  linarith

/-- Strict exteriority is forward invariant along any positive gap $g \ge 1$. -/
theorem strictlyExterior_forward_invariant {b : ℕ} (hb : 2 ≤ b) {μ : ℚ}
    (hμ : IsStrictlyExteriorState b μ) {g : ℕ} (hg : 1 ≤ g) :
    IsStrictlyExteriorState b (stateStep b μ g) := by
  rw [isStrictlyExteriorState_iff] at hμ ⊢
  rcases hμ with hneg | hup
  · exact Or.inl (by linarith [stateStep_lt_mul_of_neg hb hneg g])
  · have hge := upperExterior_stateStep_ge hb (sub_pos.mpr hup) hg
    exact Or.inr (by linarith [hge.1, hge.2])

/-- Along any positive gap word `gs` of span $F$, lower exteriority gives
$\mu' \le b^F \mu < 0$ and upper exterior displacement satisfies $E' \ge b^F E > 0$. -/
theorem strictlyExterior_stateWalk_bounds {b : ℕ} (hb : 2 ≤ b) {μ : ℚ} (gs : List ℕ)
    (hgs : ∀ g ∈ gs, 1 ≤ g) :
    (μ < 0 → stateWalk b μ gs ≤ (b : ℚ) ^ wordSpan gs * μ ∧ (b : ℚ) ^ wordSpan gs * μ < 0) ∧
      (0 < ((b - 1 : ℕ) : ℚ) * μ - 1 →
        (b : ℚ) ^ wordSpan gs * (((b - 1 : ℕ) : ℚ) * μ - 1) ≤
          ((b - 1 : ℕ) : ℚ) * stateWalk b μ gs - 1) := by
  induction gs generalizing μ with
  | nil => simp [wordSpan_nil]
  | cons g gs ih =>
    have hg : 1 ≤ g := hgs g (by simp)
    have hgs' : ∀ g' ∈ gs, 1 ≤ g' := fun g' hg' ↦ hgs g' (by simp [hg'])
    have hpow_g : (0 : ℚ) < (b : ℚ) ^ g := pow_pos (by exact_mod_cast (by omega : 0 < b)) g
    have hpow_gs : (0 : ℚ) < (b : ℚ) ^ wordSpan gs :=
      pow_pos (by exact_mod_cast (by omega : 0 < b)) (wordSpan gs)
    constructor
    · intro hneg
      have h1 := stateStep_lt_mul_of_neg hb hneg g
      have ih' := (ih (μ := stateStep b μ g) hgs').1 (by linarith)
      rw [stateWalk_cons, wordSpan_cons, pow_add]
      refine ⟨?_, mul_neg_of_pos_of_neg (mul_pos hpow_g hpow_gs) hneg⟩
      calc
        stateWalk b (stateStep b μ g) gs ≤ (b : ℚ) ^ wordSpan gs * stateStep b μ g := ih'.1
        _ ≤ (b : ℚ) ^ wordSpan gs * ((b : ℚ) ^ g * μ) :=
              mul_le_mul_of_nonneg_left h1.1.le hpow_gs.le
        _ = (b : ℚ) ^ g * (b : ℚ) ^ wordSpan gs * μ := by ring
    · intro hE
      have h1 := upperExterior_stateStep_ge hb hE hg
      have ih' := (ih (μ := stateStep b μ g) hgs').2 (lt_of_lt_of_le h1.1 h1.2)
      rw [stateWalk_cons, wordSpan_cons, pow_add]
      calc
        (b : ℚ) ^ g * (b : ℚ) ^ wordSpan gs * (((b - 1 : ℕ) : ℚ) * μ - 1)
          = (b : ℚ) ^ wordSpan gs * ((b : ℚ) ^ g * (((b - 1 : ℕ) : ℚ) * μ - 1)) := by ring
        _ ≤ (b : ℚ) ^ wordSpan gs * (((b - 1 : ℕ) : ℚ) * stateStep b μ g - 1) :=
              mul_le_mul_of_nonneg_left h1.2 hpow_gs.le
        _ ≤ ((b - 1 : ℕ) : ℚ) * stateWalk b (stateStep b μ g) gs - 1 := ih'

/-! ### Post-prefix trajectory decomposition and canonical interior walk -/

/-- Longest prefix of `gs` along which `μ` and every intermediate and terminal state remain
interior. -/
noncomputable def interiorPrefix (b : ℕ) (μ : ℚ) : List ℕ → List ℕ
  | [] => []
  | g :: gs => by
    classical
    exact if IsInteriorState b μ ∧ IsInteriorState b (stateStep b μ g) then
      g :: interiorPrefix b (stateStep b μ g) gs
    else []

/-- Tail after `interiorPrefix b μ gs`. -/
noncomputable def postInteriorTail (b : ℕ) (μ : ℚ) : List ℕ → List ℕ
  | [] => []
  | g :: gs => by
    classical
    exact if IsInteriorState b μ ∧ IsInteriorState b (stateStep b μ g) then
      postInteriorTail b (stateStep b μ g) gs
    else g :: gs

private theorem interiorPrefix_cons_of_pos {b : ℕ} {μ : ℚ} {g : ℕ} (gs : List ℕ)
    (h : IsInteriorState b μ ∧ IsInteriorState b (stateStep b μ g)) :
    interiorPrefix b μ (g :: gs) = g :: interiorPrefix b (stateStep b μ g) gs := by
  rw [interiorPrefix]; split_ifs; simp_all

private theorem interiorPrefix_cons_of_neg {b : ℕ} {μ : ℚ} {g : ℕ} (gs : List ℕ)
    (h : ¬ (IsInteriorState b μ ∧ IsInteriorState b (stateStep b μ g))) :
    interiorPrefix b μ (g :: gs) = [] := by
  rw [interiorPrefix]; split_ifs; simp_all

private theorem postInteriorTail_cons_of_pos {b : ℕ} {μ : ℚ} {g : ℕ} (gs : List ℕ)
    (h : IsInteriorState b μ ∧ IsInteriorState b (stateStep b μ g)) :
    postInteriorTail b μ (g :: gs) = postInteriorTail b (stateStep b μ g) gs := by
  rw [postInteriorTail]; split_ifs; simp_all

private theorem postInteriorTail_cons_of_neg {b : ℕ} {μ : ℚ} {g : ℕ} (gs : List ℕ)
    (h : ¬ (IsInteriorState b μ ∧ IsInteriorState b (stateStep b μ g))) :
    postInteriorTail b μ (g :: gs) = g :: gs := by
  rw [postInteriorTail]; split_ifs; simp_all

/-- Splitting `gs` into `interiorPrefix` and `postInteriorTail`. -/
theorem interiorPrefix_append_postInteriorTail (b : ℕ) (μ : ℚ) (gs : List ℕ) :
    interiorPrefix b μ gs ++ postInteriorTail b μ gs = gs := by
  induction gs generalizing μ with
  | nil => rfl
  | cons g gs ih =>
    by_cases h : IsInteriorState b μ ∧ IsInteriorState b (stateStep b μ g)
    · rw [interiorPrefix_cons_of_pos gs h, postInteriorTail_cons_of_pos gs h]; simp [ih]
    · rw [interiorPrefix_cons_of_neg gs h, postInteriorTail_cons_of_neg gs h]; rfl

/-- Every nonempty `interiorPrefix b μ gs` is an `IsInteriorWalk` from `μ`. -/
theorem isInteriorWalk_interiorPrefix {b : ℕ} {μ : ℚ} {gs : List ℕ}
    (hne : interiorPrefix b μ gs ≠ []) :
    IsInteriorWalk b μ (interiorPrefix b μ gs) := by
  induction gs generalizing μ with
  | nil => exact (hne rfl).elim
  | cons g gs ih =>
    by_cases h : IsInteriorState b μ ∧ IsInteriorState b (stateStep b μ g)
    · rw [interiorPrefix_cons_of_pos gs h, isInteriorWalk_cons_iff]
      refine ⟨h.1, ?_⟩
      by_cases hsub : interiorPrefix b (stateStep b μ g) gs = []
      · rw [hsub, isInteriorWalk_nil_iff]; exact h.2
      · exact ih hsub
    · rw [interiorPrefix_cons_of_neg gs h] at hne; exact (hne rfl).elim

/-- Canonical interior walk of at most `n` steps from `μ`, advancing at each step by the unique
gap `g` with `IsInteriorState b μ ∧ IsInteriorState b (stateStep b μ g)` when one exists, and
terminating with `[]` otherwise. -/
noncomputable def canonicalInteriorWalk (b : ℕ) (μ : ℚ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => by
    classical
    exact if h : ∃ g : ℕ, IsInteriorState b μ ∧ IsInteriorState b (stateStep b μ g) then
      h.choose :: canonicalInteriorWalk b (stateStep b μ h.choose) n
    else []

private theorem canonicalInteriorWalk_succ_of_step {b : ℕ} (hb : 2 ≤ b) {μ : ℚ} {g : ℕ}
    (hg : IsInteriorState b μ ∧ IsInteriorState b (stateStep b μ g)) (n : ℕ) :
    canonicalInteriorWalk b μ (n + 1) = g :: canonicalInteriorWalk b (stateStep b μ g) n := by
  rw [canonicalInteriorWalk]; split_ifs with hex
  · rw [interior_successor_unique hb hg.1 hex.choose_spec.2 hg.2]
  · exact (hex ⟨g, hg⟩).elim

/-- Length bound `(canonicalInteriorWalk b μ n).length ≤ n`. -/
theorem length_canonicalInteriorWalk_le (b : ℕ) (μ : ℚ) (n : ℕ) :
    (canonicalInteriorWalk b μ n).length ≤ n := by
  induction n generalizing μ with
  | zero => simp [canonicalInteriorWalk]
  | succ n ih => rw [canonicalInteriorWalk]; split_ifs with h <;> simp [ih]

/-- `interiorPrefix b μ gs` coincides with `canonicalInteriorWalk` truncated to its length. -/
theorem interiorPrefix_eq_canonicalInteriorWalk {b : ℕ} (hb : 2 ≤ b) (μ : ℚ) (gs : List ℕ) :
    interiorPrefix b μ gs = canonicalInteriorWalk b μ (interiorPrefix b μ gs).length := by
  induction gs generalizing μ with
  | nil => rfl
  | cons g gs ih =>
    by_cases hg : IsInteriorState b μ ∧ IsInteriorState b (stateStep b μ g)
    · rw [interiorPrefix_cons_of_pos gs hg, List.length_cons,
        canonicalInteriorWalk_succ_of_step hb hg]
      exact congrArg (g :: ·) (ih (stateStep b μ g))
    · rw [interiorPrefix_cons_of_neg gs hg]; rfl

private theorem canonicalInteriorWalk_prefix_of_le (b : ℕ) (μ : ℚ) {n m : ℕ} (h : n ≤ m) :
    canonicalInteriorWalk b μ n <+: canonicalInteriorWalk b μ m := by
  induction n generalizing μ m with
  | zero => simp [canonicalInteriorWalk]
  | succ n ih =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [canonicalInteriorWalk, canonicalInteriorWalk]
    split_ifs with hex
    · rcases ih (stateStep b μ hex.choose) (m := m') (by omega) with ⟨t, ht⟩
      exact ⟨t, congrArg (_ :: ·) ht⟩
    · simp

/-- Whenever `gs.length ≤ m`, `interiorPrefix b μ gs` is a prefix of
`canonicalInteriorWalk b μ m`. -/
theorem interiorPrefix_prefix_canonicalInteriorWalk {b : ℕ} (hb : 2 ≤ b) (μ : ℚ) {gs : List ℕ}
    {m : ℕ} (hlen : gs.length ≤ m) :
    interiorPrefix b μ gs <+: canonicalInteriorWalk b μ m := by
  have hpref_len : (interiorPrefix b μ gs).length ≤ gs.length := by
    have hcat := congrArg List.length (interiorPrefix_append_postInteriorTail b μ gs)
    rw [List.length_append] at hcat; omega
  rw [interiorPrefix_eq_canonicalInteriorWalk hb μ gs]
  exact canonicalInteriorWalk_prefix_of_le b μ (hpref_len.trans hlen)

/-- The interior prefix is uniquely determined by `(b, μ, ν)` where `ν = length`. -/
theorem interiorPrefix_unique_of_length {b : ℕ} (hb : 2 ≤ b) (μ : ℚ) {gs₁ gs₂ : List ℕ}
    (hlen : (interiorPrefix b μ gs₁).length = (interiorPrefix b μ gs₂).length) :
    interiorPrefix b μ gs₁ = interiorPrefix b μ gs₂ := by
  rw [interiorPrefix_eq_canonicalInteriorWalk hb μ gs₁,
    interiorPrefix_eq_canonicalInteriorWalk hb μ gs₂, hlen]

/-- Upper-boundary unit-gap run starting from state `μ`. -/
def upperBoundaryRun (b : ℕ) (μ : ℚ) : List ℕ → List ℕ
  | [] => []
  | g :: gs =>
    if ((b - 1 : ℕ) : ℚ) * μ = 1 ∧ g = 1 then
      1 :: upperBoundaryRun b (stateStep b μ 1) gs
    else []

/-- Remaining tail after `upperBoundaryRun`. -/
def afterUpperBoundary (b : ℕ) (μ : ℚ) : List ℕ → List ℕ
  | [] => []
  | g :: gs =>
    if ((b - 1 : ℕ) : ℚ) * μ = 1 ∧ g = 1 then
      afterUpperBoundary b (stateStep b μ 1) gs
    else g :: gs

private theorem upperBoundaryRun_append_afterUpperBoundary (b : ℕ) (μ : ℚ) (gs : List ℕ) :
    upperBoundaryRun b μ gs ++ afterUpperBoundary b μ gs = gs := by
  induction gs generalizing μ with
  | nil => rfl
  | cons g gs ih =>
    dsimp [upperBoundaryRun, afterUpperBoundary]
    split_ifs with h
    · simp [ih, h.2]
    · rfl

private theorem upperBoundaryRun_eq_replicate (b : ℕ) (μ : ℚ) (gs : List ℕ) :
    upperBoundaryRun b μ gs = List.replicate (upperBoundaryRun b μ gs).length 1 := by
  induction gs generalizing μ with
  | nil => rfl
  | cons g gs ih =>
    dsimp [upperBoundaryRun]
    split_ifs with h
    · simp only [List.length_cons, List.replicate_succ]
      exact congrArg (1 :: ·) (ih (stateStep b μ 1))
    · rfl

private theorem stateStep_upperBoundary_one {b : ℕ} (hb : 2 ≤ b) {μ : ℚ}
    (hμ : ((b - 1 : ℕ) : ℚ) * μ = 1) :
    stateStep b μ 1 = μ := by
  rw [stateStep_def, pow_one]
  have hb_eq : (b : ℚ) = ((b - 1 : ℕ) : ℚ) + 1 := by exact_mod_cast (by omega : b = (b - 1) + 1)
  have hbm1_ne : ((b - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : b - 1 ≠ 0)
  have hcalc : ((b - 1 : ℕ) : ℚ) * (((b : ℚ) * μ - 1) - μ) = 0 := by
    calc
      ((b - 1 : ℕ) : ℚ) * (((b : ℚ) * μ - 1) - μ)
        = ((b - 1 : ℕ) : ℚ) * (((b - 1 : ℕ) : ℚ) * μ) - ((b - 1 : ℕ) : ℚ) := by rw [hb_eq]; ring
      _ = 0 := by rw [hμ]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hcalc).resolve_left hbm1_ne)

private theorem upperBoundary_nonone_isStrictlyExterior {b : ℕ} (hb : 2 ≤ b) {μ : ℚ}
    (hμ : ((b - 1 : ℕ) : ℚ) * μ = 1) {g : ℕ} (hg1 : 1 ≤ g) (hg_ne : g ≠ 1) :
    IsStrictlyExteriorState b (stateStep b μ g) := by
  rw [isStrictlyExteriorState_iff, stateStep_def]
  right
  have hb_eq : ((b - 1 : ℕ) : ℚ) + 1 = (b : ℚ) := by exact_mod_cast (by omega : (b - 1) + 1 = b)
  have h1 : ((b - 1 : ℕ) : ℚ) * ((b : ℚ) ^ g * μ - 1) = (b : ℚ) ^ g - ((b - 1 : ℕ) : ℚ) := by
    calc
      ((b - 1 : ℕ) : ℚ) * ((b : ℚ) ^ g * μ - 1)
        = (b : ℚ) ^ g * (((b - 1 : ℕ) : ℚ) * μ) - ((b - 1 : ℕ) : ℚ) := by ring
      _ = (b : ℚ) ^ g - ((b - 1 : ℕ) : ℚ) := by rw [hμ, mul_one]
  have hpow : (b : ℚ) ^ 2 ≤ (b : ℚ) ^ g :=
    pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ b)) (by omega)
  have hb2 : (b : ℚ) < (b : ℚ) ^ 2 := by
    have : (1 : ℚ) < (b : ℚ) := by exact_mod_cast (by omega : 1 < b)
    nlinarith
  linarith

/-- Longest suffix starting at the first strictly exterior state along the state walk, or `[]`
if no state along the walk is strictly exterior. -/
noncomputable def exteriorSuffix (b : ℕ) (μ : ℚ) : List ℕ → List ℕ
  | [] => []
  | g :: gs => by
    classical
    exact if IsStrictlyExteriorState b μ then g :: gs
      else exteriorSuffix b (stateStep b μ g) gs

/-- Exact deterministic transition record `(ν, g_exit1, u, g_exit2)` bridging `interiorPrefix`
and `exteriorSuffix`. -/
noncomputable def transitionMidWord (b : ℕ) (μ : ℚ) (gs : List ℕ) : List ℕ := by
  classical
  exact
    let μ₁ := stateWalk b μ (interiorPrefix b μ gs)
    match postInteriorTail b μ gs with
    | [] => []
    | g₁ :: t₁ =>
      if IsStrictlyExteriorState b μ₁ then []
      else if ((b - 1 : ℕ) : ℚ) * μ₁ = 1 then
        let run := upperBoundaryRun b μ₁ (g₁ :: t₁)
        match afterUpperBoundary b μ₁ (g₁ :: t₁) with
        | [] => run
        | g₂ :: _ => run ++ [g₂]
      else if μ₁ = 0 then [g₁]
      else if stateStep b μ₁ g₁ = 0 then
        match t₁ with
        | [] => [g₁]
        | g₂ :: _ => [g₁, g₂]
      else if ((b - 1 : ℕ) : ℚ) * stateStep b μ₁ g₁ = 1 then
        let run := upperBoundaryRun b (stateStep b μ₁ g₁) t₁
        match afterUpperBoundary b (stateStep b μ₁ g₁) t₁ with
        | [] => g₁ :: run
        | g₂ :: _ => g₁ :: (run ++ [g₂])
      else [g₁]

private theorem exteriorSuffix_cons_of_not {b : ℕ} {μ : ℚ} (h : ¬ IsStrictlyExteriorState b μ)
    (g : ℕ) (gs : List ℕ) :
    exteriorSuffix b μ (g :: gs) = exteriorSuffix b (stateStep b μ g) gs := by
  rw [exteriorSuffix]; split_ifs; simp_all

private theorem exteriorSuffix_cons_of_ext {b : ℕ} {μ : ℚ} (h : IsStrictlyExteriorState b μ)
    (g : ℕ) (gs : List ℕ) :
    exteriorSuffix b μ (g :: gs) = g :: gs := by
  rw [exteriorSuffix]; split_ifs; simp_all

private theorem exists_prefix_exteriorSuffix (b : ℕ) (μ : ℚ) (gs : List ℕ) :
    ∃ pre₀ : List ℕ, pre₀ ++ exteriorSuffix b μ gs = gs ∧
      (exteriorSuffix b μ gs ≠ [] → IsStrictlyExteriorState b (stateWalk b μ pre₀)) := by
  induction gs generalizing μ with
  | nil => exact ⟨[], rfl, fun h ↦ (h rfl).elim⟩
  | cons g gs ih =>
    by_cases hext : IsStrictlyExteriorState b μ
    · rw [exteriorSuffix_cons_of_ext hext]
      exact ⟨[], rfl, fun _ ↦ by simpa using hext⟩
    · rw [exteriorSuffix_cons_of_not hext]
      obtain ⟨pre₀, hcat₀, hstate₀⟩ := ih (stateStep b μ g)
      refine ⟨g :: pre₀, by simp [hcat₀], fun hne ↦ ?_⟩
      rw [stateWalk_cons]; exact hstate₀ hne

/-- Whenever `exteriorSuffix b μ gs` is nonempty and `pre ++ exteriorSuffix b μ gs = gs`, the
state `stateWalk b μ pre` at the start of `exteriorSuffix` is strictly exterior. -/
theorem isStrictlyExteriorState_before_exteriorSuffix {b : ℕ} {μ : ℚ} {gs pre : List ℕ}
    (hne : exteriorSuffix b μ gs ≠ []) (hcat : pre ++ exteriorSuffix b μ gs = gs) :
    IsStrictlyExteriorState b (stateWalk b μ pre) := by
  obtain ⟨pre₀, hcat₀, hstate₀⟩ := exists_prefix_exteriorSuffix b μ gs
  have heq : pre ++ exteriorSuffix b μ gs = pre₀ ++ exteriorSuffix b μ gs :=
    hcat.trans hcat₀.symm
  have hlen : pre.length = pre₀.length := by
    have := congrArg List.length heq; simp only [List.length_append] at this; omega
  rw [(List.append_inj heq hlen).1]; exact hstate₀ hne

/-- Every gap in `exteriorSuffix b μ gs` is at least `1` whenever every gap in `gs` is at
least `1`. -/
theorem forall_mem_exteriorSuffix_pos {b : ℕ} {μ : ℚ} {gs : List ℕ}
    (hpos : ∀ g ∈ gs, 1 ≤ g) : ∀ g ∈ exteriorSuffix b μ gs, 1 ≤ g := by
  obtain ⟨pre₀, hcat₀, -⟩ := exists_prefix_exteriorSuffix b μ gs
  exact fun g hg ↦ hpos g (by rw [← hcat₀]; exact List.mem_append_right _ hg)

private theorem not_strictlyExterior_of_interior {b : ℕ} (hb : 2 ≤ b) {μ : ℚ}
    (h : IsInteriorState b μ) : ¬ IsStrictlyExteriorState b μ := by
  rw [isInteriorState_iff] at h; rw [isStrictlyExteriorState_iff]
  have hbm1 : (0 : ℚ) < ((b - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < b - 1)
  rintro (hneg | hgt)
  · nlinarith [h.1]
  · linarith [h.2]

private theorem not_strictlyExterior_of_upper {b : ℕ} (hb : 2 ≤ b) {μ : ℚ}
    (h : ((b - 1 : ℕ) : ℚ) * μ = 1) : ¬ IsStrictlyExteriorState b μ := by
  rw [isStrictlyExteriorState_iff]
  have hbm1 : (0 : ℚ) < ((b - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < b - 1)
  rintro (hneg | hgt)
  · nlinarith
  · linarith

private theorem exteriorSuffix_step_to_ext {b : ℕ} {μ : ℚ} (hnot : ¬ IsStrictlyExteriorState b μ)
    (g : ℕ) (t : List ℕ) (hext : IsStrictlyExteriorState b (stateStep b μ g)) :
    [g] ++ exteriorSuffix b μ (g :: t) = g :: t := by
  rw [exteriorSuffix_cons_of_not hnot]
  cases t with
  | nil => rfl
  | cons g' t' => rw [exteriorSuffix_cons_of_ext hext]; rfl

private theorem upperBoundary_decomp {b : ℕ} (hb : 2 ≤ b) {μ : ℚ}
    (hup : ((b - 1 : ℕ) : ℚ) * μ = 1) (l : List ℕ) (hpos : ∀ g ∈ l, 1 ≤ g) :
    (match afterUpperBoundary b μ l with
        | [] => upperBoundaryRun b μ l | g₂ :: _ => upperBoundaryRun b μ l ++ [g₂]) ++
      exteriorSuffix b μ l = l ∧
      ∃ g₂_opt : Option ℕ, (upperBoundaryRun b μ l).length ≤ l.length ∧
        (∀ g, g₂_opt = some g → g ∈ l) ∧
        (match afterUpperBoundary b μ l with
          | [] => upperBoundaryRun b μ l | g₂ :: _ => upperBoundaryRun b μ l ++ [g₂]) =
          List.replicate (upperBoundaryRun b μ l).length 1 ++ g₂_opt.toList := by
  have hnot_μ : ¬ IsStrictlyExteriorState b μ := not_strictlyExterior_of_upper hb hup
  have hrun_ext : ∀ t, exteriorSuffix b μ t = exteriorSuffix b μ (afterUpperBoundary b μ t) := by
    intro t; induction t with
    | nil => rfl
    | cons x xs ih =>
      dsimp [afterUpperBoundary]; split_ifs with hc
      · rw [exteriorSuffix_cons_of_not hnot_μ, hc.2, stateStep_upperBoundary_one hb hup, ih]
      · rfl
  have happ := upperBoundaryRun_append_afterUpperBoundary b μ l
  have hrep := upperBoundaryRun_eq_replicate b μ l
  have hlen : (upperBoundaryRun b μ l).length ≤ l.length := by
    have := congrArg List.length happ; rw [List.length_append] at this; omega
  have hne1 : ∀ a r', afterUpperBoundary b μ l = a :: r' → a ≠ 1 := by
    have haux : ∀ t a r', afterUpperBoundary b μ t = a :: r' → a ≠ 1 := by
      intro t; induction t with
      | nil => intro a r' h; simp [afterUpperBoundary] at h
      | cons x xs ih =>
        intro a r' h; dsimp [afterUpperBoundary] at h; split_ifs at h with hc
        · rw [stateStep_upperBoundary_one hb hup] at h; exact ih a r' h
        · cases h; exact fun ha1 ↦ hc ⟨hup, ha1⟩
    exact haux l
  rw [hrun_ext l]
  cases hrem : afterUpperBoundary b μ l with
  | nil =>
    rw [hrem, List.append_nil] at happ
    exact ⟨by simpa [exteriorSuffix] using happ, none, hlen, by simp, by simpa using hrep⟩
  | cons g₂ t₂ =>
    have hg₂_mem : g₂ ∈ l := by rw [← happ, hrem]; simp
    have hext2 : IsStrictlyExteriorState b (stateStep b μ g₂) :=
      upperBoundary_nonone_isStrictlyExterior hb hup (hpos g₂ hg₂_mem) (hne1 g₂ t₂ hrem)
    have hcat : (upperBoundaryRun b μ l ++ [g₂]) ++ exteriorSuffix b μ (g₂ :: t₂) = l := by
      rw [List.append_assoc, exteriorSuffix_step_to_ext hnot_μ g₂ t₂ hext2, ← hrem]; exact happ
    refine ⟨hcat, some g₂, hlen, fun g hg ↦ by cases hg; exact hg₂_mem, ?_⟩
    simp only [Option.toList_some]; exact congrArg (· ++ [g₂]) hrep

/-- Post-prefix trajectory decomposition
`gs = interiorPrefix b μ gs ++ transitionMidWord b μ gs ++ exteriorSuffix b μ gs` and
explicit record structure `(g₁_opt, u, g₂_opt)` for the boundary segment. -/
theorem trajectory_decomposition_and_span (b : ℕ) (hb : 2 ≤ b) (μ : ℚ) (gs : List ℕ)
    (hpos : ∀ g ∈ gs, 1 ≤ g) :
    interiorPrefix b μ gs ++ transitionMidWord b μ gs ++ exteriorSuffix b μ gs = gs ∧
      ∃ g₁_opt g₂_opt : Option ℕ, ∃ u : ℕ, u ≤ gs.length ∧
        (∀ g, g₁_opt = some g → g ∈ gs) ∧ (∀ g, g₂_opt = some g → g ∈ gs) ∧
        transitionMidWord b μ gs = g₁_opt.toList ++ List.replicate u 1 ++ g₂_opt.toList := by
  classical
  have hsplit := interiorPrefix_append_postInteriorTail b μ gs
  set pref := interiorPrefix b μ gs; set tail := postInteriorTail b μ gs
  set μ₁ := stateWalk b μ pref
  have hmem_tail : ∀ g ∈ tail, g ∈ gs := fun g hg ↦ by
    rw [← hsplit]; exact List.mem_append_right _ hg
  have hlen_tail : tail.length ≤ gs.length := by
    have := congrArg List.length hsplit; rw [List.length_append] at this; omega
  have hext_eq : exteriorSuffix b μ gs = exteriorSuffix b μ₁ tail := by
    have haux : ∀ (μ' : ℚ) (l : List ℕ), exteriorSuffix b μ' l =
        exteriorSuffix b (stateWalk b μ' (interiorPrefix b μ' l)) (postInteriorTail b μ' l) := by
      intro μ' l; induction l generalizing μ' with
      | nil => rw [interiorPrefix, postInteriorTail, stateWalk_nil]
      | cons g l ih =>
        by_cases h : IsInteriorState b μ' ∧ IsInteriorState b (stateStep b μ' g)
        · rw [interiorPrefix_cons_of_pos l h, postInteriorTail_cons_of_pos l h]
          rw [exteriorSuffix_cons_of_not (not_strictlyExterior_of_interior hb h.1), stateWalk_cons]
          exact ih (stateStep b μ' g)
        · rw [interiorPrefix_cons_of_neg l h, postInteriorTail_cons_of_neg l h, stateWalk_nil]
    exact haux μ gs
  suffices htail_Goal : transitionMidWord b μ gs ++ exteriorSuffix b μ₁ tail = tail ∧
      ∃ g₁_opt g₂_opt : Option ℕ, ∃ u : ℕ, u ≤ tail.length ∧
        (∀ g, g₁_opt = some g → g ∈ tail) ∧ (∀ g, g₂_opt = some g → g ∈ tail) ∧
        transitionMidWord b μ gs = g₁_opt.toList ++ List.replicate u 1 ++ g₂_opt.toList by
    rcases htail_Goal with ⟨hcat_t, g₁_o, g₂_o, u, hu, hg₁, hg₂, hmid⟩
    refine ⟨?_, g₁_o, g₂_o, u, hu.trans hlen_tail, fun g h ↦ hmem_tail g (hg₁ g h),
      fun g h ↦ hmem_tail g (hg₂ g h), hmid⟩
    rw [List.append_assoc, hext_eq, hcat_t]; exact hsplit
  rw [transitionMidWord, show postInteriorTail b μ gs = tail from rfl,
    show stateWalk b μ (interiorPrefix b μ gs) = μ₁ from rfl]
  cases htail : tail with
  | nil => exact ⟨rfl, none, none, 0, Nat.zero_le _, by simp, by simp, rfl⟩
  | cons g₁ t₁ =>
    have hpos_tail : ∀ g ∈ g₁ :: t₁, 1 ≤ g := fun g hg ↦ hpos g (hmem_tail g (htail ▸ hg))
    dsimp only
    by_cases h_ext₁ : IsStrictlyExteriorState b μ₁
    · rw [ite_eq_left_iff.mpr fun hn ↦ (hn h_ext₁).elim, List.nil_append,
        exteriorSuffix_cons_of_ext h_ext₁]
      exact ⟨rfl, none, none, 0, Nat.zero_le _, by simp, by simp, rfl⟩
    · rw [ite_eq_right_iff.mpr fun hp ↦ (h_ext₁ hp).elim]
      by_cases h_up₁ : ((b - 1 : ℕ) : ℚ) * μ₁ = 1
      · rw [ite_eq_left_iff.mpr fun hn ↦ (hn h_up₁).elim]
        obtain ⟨hcat_u, g₂_o, hlen_u, hg₂_u, hmid_u⟩ :=
          upperBoundary_decomp hb h_up₁ (g₁ :: t₁) hpos_tail
        exact ⟨hcat_u, none, g₂_o, _, hlen_u, by simp, hg₂_u, by simpa using hmid_u⟩
      · rw [ite_eq_right_iff.mpr fun hp ↦ (h_up₁ hp).elim]
        by_cases h_zero₁ : μ₁ = 0
        · rw [ite_eq_left_iff.mpr fun hn ↦ (hn h_zero₁).elim]
          have hext_s : IsStrictlyExteriorState b (stateStep b μ₁ g₁) := by
            rw [isStrictlyExteriorState_iff, stateStep_def, h_zero₁]; left; norm_num
          exact ⟨exteriorSuffix_step_to_ext h_ext₁ g₁ t₁ hext_s, some g₁, none, 0,
            Nat.zero_le _, fun g hg ↦ by cases hg; simp, by simp, rfl⟩
        · rw [ite_eq_right_iff.mpr fun hp ↦ (h_zero₁ hp).elim]
          by_cases h_step0 : stateStep b μ₁ g₁ = 0
          · rw [ite_eq_left_iff.mpr fun hn ↦ (hn h_step0).elim, exteriorSuffix_cons_of_not h_ext₁,
              h_step0]
            have hnot0 : ¬ IsStrictlyExteriorState b 0 := by rw [isStrictlyExteriorState_iff]; simp
            cases t₁ with
            | nil =>
              exact ⟨rfl, some g₁, none, 0, Nat.zero_le _, fun g hg ↦ by cases hg; simp,
                by simp, rfl⟩
            | cons g₂ t₂ =>
              have hext2 : IsStrictlyExteriorState b (stateStep b 0 g₂) := by
                rw [isStrictlyExteriorState_iff, stateStep_def]; left; norm_num
              have hcat2 : [g₁, g₂] ++ exteriorSuffix b 0 (g₂ :: t₂) = g₁ :: g₂ :: t₂ := by
                change g₁ :: ([g₂] ++ exteriorSuffix b 0 (g₂ :: t₂)) = g₁ :: g₂ :: t₂
                rw [exteriorSuffix_step_to_ext hnot0 g₂ t₂ hext2]
              exact ⟨hcat2, some g₁, some g₂, 0, Nat.zero_le _,
                fun g hg ↦ by cases hg; simp, fun g hg ↦ by cases hg; simp, rfl⟩
          · rw [ite_eq_right_iff.mpr fun hp ↦ (h_step0 hp).elim]
            have hnot_both :
                ¬ (IsInteriorState b μ₁ ∧ IsInteriorState b (stateStep b μ₁ g₁)) := by
              have haux : ∀ (μ' : ℚ) (l : List ℕ) (a : ℕ) (r : List ℕ),
                  postInteriorTail b μ' l = a :: r →
                  ¬ (IsInteriorState b (stateWalk b μ' (interiorPrefix b μ' l)) ∧
                    IsInteriorState b
                      (stateStep b (stateWalk b μ' (interiorPrefix b μ' l)) a)) := by
                intro μ' l; induction l generalizing μ' with
                | nil => intro a r h; simp [postInteriorTail] at h
                | cons x l' ih' =>
                  intro a r h
                  by_cases hc : IsInteriorState b μ' ∧ IsInteriorState b (stateStep b μ' x)
                  · rw [interiorPrefix_cons_of_pos l' hc, stateWalk_cons]
                    rw [postInteriorTail_cons_of_pos l' hc] at h
                    exact ih' (stateStep b μ' x) a r h
                  · rw [interiorPrefix_cons_of_neg l' hc, stateWalk_nil]
                    rw [postInteriorTail_cons_of_neg l' hc] at h; cases h; exact hc
              exact haux μ gs g₁ t₁ htail
            have hbm1 : (0 : ℚ) < ((b - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < b - 1)
            have hμ₁_int : IsInteriorState b μ₁ := by
              rw [isInteriorState_iff]
              have hμ_gt0 : 0 < μ₁ := lt_of_le_of_ne
                (not_lt.mp fun hn ↦ h_ext₁ ((isStrictlyExteriorState_iff b μ₁).mpr (Or.inl hn)))
                (Ne.symm h_zero₁)
              exact ⟨mul_pos hbm1 hμ_gt0,
                lt_of_le_of_ne
                  (not_lt.mp fun hg ↦ h_ext₁ ((isStrictlyExteriorState_iff b μ₁).mpr (Or.inr hg)))
                  h_up₁⟩
            have h_not_int2 : ¬ IsInteriorState b (stateStep b μ₁ g₁) :=
              fun h2 ↦ hnot_both ⟨hμ₁_int, h2⟩
            by_cases h_up₂ : ((b - 1 : ℕ) : ℚ) * stateStep b μ₁ g₁ = 1
            · rw [ite_eq_left_iff.mpr fun hn ↦ (hn h_up₂).elim, exteriorSuffix_cons_of_not h_ext₁]
              obtain ⟨hcat_u, g₂_o, hlen_u, hg₂_u, hmid_u⟩ :=
                upperBoundary_decomp hb h_up₂ t₁ (fun g hg ↦ hpos_tail g (by simp [hg]))
              have hcons_m :
                  (match afterUpperBoundary b (stateStep b μ₁ g₁) t₁ with
                    | [] => g₁ :: upperBoundaryRun b (stateStep b μ₁ g₁) t₁
                    | g₂ :: _ => g₁ :: (upperBoundaryRun b (stateStep b μ₁ g₁) t₁ ++ [g₂])) =
                  g₁ :: (match afterUpperBoundary b (stateStep b μ₁ g₁) t₁ with
                    | [] => upperBoundaryRun b (stateStep b μ₁ g₁) t₁
                    | g₂ :: _ => upperBoundaryRun b (stateStep b μ₁ g₁) t₁ ++ [g₂]) := by
                cases afterUpperBoundary b (stateStep b μ₁ g₁) t₁ <;> rfl
              rw [hcons_m, List.cons_append, hcat_u, hmid_u]
              exact ⟨rfl, some g₁, g₂_o, _, Nat.le_succ_of_le hlen_u,
                fun g hg ↦ by cases hg; simp, fun g hg ↦ by simp [hg₂_u g hg], by simp⟩
            · rw [ite_eq_right_iff.mpr fun hp ↦ (h_up₂ hp).elim]
              have hext₂ : IsStrictlyExteriorState b (stateStep b μ₁ g₁) := by
                rw [isInteriorState_iff] at h_not_int2; rw [isStrictlyExteriorState_iff]
                rcases lt_trichotomy (stateStep b μ₁ g₁) 0 with hneg | h0 | hpos2
                · exact Or.inl hneg
                · exact (h_step0 h0).elim
                · have hge1 : 1 ≤ ((b - 1 : ℕ) : ℚ) * stateStep b μ₁ g₁ := by
                    by_contra hlt; push Not at hlt; exact h_not_int2 ⟨mul_pos hbm1 hpos2, hlt⟩
                  exact Or.inr (lt_of_le_of_ne hge1 (Ne.symm h_up₂))
              exact ⟨exteriorSuffix_step_to_ext h_ext₁ g₁ t₁ hext₂, some g₁, none, 0,
                Nat.zero_le _, fun g hg ↦ by cases hg; simp, by simp, rfl⟩

/-- Interior-exterior span dichotomy for any nonrare long window post-prefix word `gs`:
if every gap in `gs` is at most `G_gap`, `gs.length ≤ m`, `wordSpan gs ≥ (3 / 4) * V_k`, and
`2 * G_gap + m ≤ (1 / 4) * V_k`, then either `interiorPrefix` or `exteriorSuffix` has span at
least `(1 / 4) * V_k`. -/
theorem interior_exterior_dichotomy {b : ℕ} (hb : 2 ≤ b) (μ : ℚ) (gs : List ℕ)
    (hpos : ∀ g ∈ gs, 1 ≤ g) {G_gap m : ℕ} {V_k : ℝ}
    (hgap_le : ∀ g ∈ gs, g ≤ G_gap) (hlen : gs.length ≤ m)
    (hspan_ge : (3 / 4 : ℝ) * V_k ≤ (wordSpan gs : ℝ))
    (hbudget : 2 * (G_gap : ℝ) + (m : ℝ) ≤ (1 / 4 : ℝ) * V_k) :
    (1 / 4 : ℝ) * V_k ≤ (wordSpan (interiorPrefix b μ gs) : ℝ) ∨
      (1 / 4 : ℝ) * V_k ≤ (wordSpan (exteriorSuffix b μ gs) : ℝ) := by
  obtain ⟨hcat, g₁_opt, g₂_opt, u, hu, hg₁, hg₂, hmid⟩ :=
    trajectory_decomposition_and_span b hb μ gs hpos
  have hmid_span : (wordSpan (transitionMidWord b μ gs) : ℝ) ≤ 2 * (G_gap : ℝ) + (m : ℝ) := by
    rw [hmid, wordSpan_append, wordSpan_append]
    have h1 : (wordSpan g₁_opt.toList : ℝ) ≤ (G_gap : ℝ) := by
      cases hg1 : g₁_opt with
      | none => simp
      | some g =>
        simp only [Option.toList_some, wordSpan_cons, wordSpan_nil, add_zero]
        exact_mod_cast hgap_le g (hg₁ g hg1)
    have h2 : (wordSpan g₂_opt.toList : ℝ) ≤ (G_gap : ℝ) := by
      cases hg2 : g₂_opt with
      | none => simp
      | some g =>
        simp only [Option.toList_some, wordSpan_cons, wordSpan_nil, add_zero]
        exact_mod_cast hgap_le g (hg₂ g hg2)
    have hu_span : wordSpan (List.replicate u 1) = u := by
      rw [wordSpan_def, List.sum_replicate, smul_eq_mul, mul_one]
    have h3 : (wordSpan (List.replicate u 1) : ℝ) ≤ (m : ℝ) := by
      rw [hu_span]; exact_mod_cast hu.trans hlen
    push_cast; linarith
  have hspan_sum :
      wordSpan (interiorPrefix b μ gs) + wordSpan (transitionMidWord b μ gs) +
          wordSpan (exteriorSuffix b μ gs) = wordSpan gs := by
    have h := congrArg wordSpan hcat
    rw [wordSpan_append, wordSpan_append] at h
    omega
  have hsum_real :
      (wordSpan (interiorPrefix b μ gs) : ℝ) + (wordSpan (transitionMidWord b μ gs) : ℝ) +
          (wordSpan (exteriorSuffix b μ gs) : ℝ) = (wordSpan gs : ℝ) := by
    exact_mod_cast hspan_sum
  by_contra hboth; push Not at hboth; linarith

/-! ### Sublevel bound, polynomial sampling, and integral fibres -/

private theorem norm_multiset_prod_complex (m : Multiset ℂ) :
    ‖m.prod‖ = (m.map norm).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a m ih => rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]

/-- Complex-root sublevel cardinality bound: for any degree-$d \ge 1$ real polynomial $H$ and any
set $J \subseteq \mathbb{Z}$, the sublevel set $\{n \in J : |H(n)| \le Y\}$ is finite and has
cardinality at most $d + 2d (Y / |a_d|)^{1/d}$. -/
theorem card_int_sublevel_le {H : ℝ[X]} {d : ℕ} (hdeg : H.natDegree = d) (hd : 1 ≤ d)
    {Y : ℝ} (hY : 0 ≤ Y) (J : Set ℤ) :
    let E : Set ℤ := {n ∈ J | |H.eval (n : ℝ)| ≤ Y}
    E.Finite ∧
      (E.ncard : ℝ) ≤ (d : ℝ) + 2 * (d : ℝ) * (Y / |H.leadingCoeff|) ^ ((1 : ℝ) / (d : ℝ)) := by
  intro E
  let HC : ℂ[X] := H.map (algebraMap ℝ ℂ)
  have hsplits : HC.Splits := IsAlgClosed.splits HC
  have hH0 : H ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdeg; omega
  have ha_pos : 0 < |H.leadingCoeff| := abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hH0)
  have hHC_deg : HC.natDegree = d :=
    (Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ)) H).trans hdeg
  have hroots_card : HC.roots.card = d := hsplits.natDegree_eq_card_roots.symm.trans hHC_deg
  have hHC_lc : HC.leadingCoeff = (H.leadingCoeff : ℂ) :=
    Polynomial.leadingCoeff_map_of_injective (RingHom.injective (algebraMap ℝ ℂ)) H
  let R : ℝ := (Y / |H.leadingCoeff|) ^ ((1 : ℝ) / (d : ℝ))
  have hR_nonneg : 0 ≤ R := Real.rpow_nonneg (div_nonneg hY ha_pos.le) _
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hR_pow : R ^ d = Y / |H.leadingCoeff| := by
    dsimp [R]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hY ha_pos.le),
      one_div_mul_cancel hd_pos.ne', Real.rpow_one]
  have heval_prod : ∀ n : ℤ,
      |H.eval (n : ℝ)| = |H.leadingCoeff| * (HC.roots.map fun z ↦ ‖(n : ℂ) - z‖).prod := fun n ↦ by
    have hmap : HC.eval (n : ℂ) = ((H.eval (n : ℝ) : ℝ) : ℂ) := by
      simpa [HC] using Polynomial.eval_intCast_map (algebraMap ℝ ℂ) H n
    have h1 : ‖HC.eval (n : ℂ)‖ = |H.eval (n : ℝ)| := by
      rw [hmap, Complex.norm_real, Real.norm_eq_abs]
    rw [← h1, hsplits.eval_eq_prod_roots, hHC_lc, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_multiset_prod_complex, Multiset.map_map]
    rfl
  let B_root : ℂ → Finset ℤ := fun z ↦ Finset.Icc ⌈z.re - R⌉ ⌊z.re + R⌋
  have hB_card : ∀ z : ℂ, ((B_root z).card : ℝ) ≤ 2 * R + 1 := fun z ↦ by
    have hcard_eq : (B_root z).card = (⌊z.re + R⌋ + 1 - ⌈z.re - R⌉).toNat :=
      Int.card_Icc ⌈z.re - R⌉ ⌊z.re + R⌋
    rw [hcard_eq]
    by_cases hle : ⌊z.re + R⌋ + 1 - ⌈z.re - R⌉ ≤ 0
    · rw [Int.toNat_of_nonpos hle, Nat.cast_zero]; linarith
    · have hnn : 0 ≤ ⌊z.re + R⌋ + 1 - ⌈z.re - R⌉ := by omega
      have hcast : (((⌊z.re + R⌋ + 1 - ⌈z.re - R⌉).toNat : ℕ) : ℝ) =
          (⌊z.re + R⌋ : ℝ) + 1 - (⌈z.re - R⌉ : ℝ) := by
        have hz : ((⌊z.re + R⌋ + 1 - ⌈z.re - R⌉).toNat : ℤ) =
            ⌊z.re + R⌋ + 1 - ⌈z.re - R⌉ := Int.toNat_of_nonneg hnn
        exact_mod_cast hz
      rw [hcast]
      linarith [Int.floor_le (z.re + R), Int.le_ceil (z.re - R)]
  let U : Finset ℤ := HC.roots.toFinset.biUnion B_root
  have hE_sub : E ⊆ (U : Set ℤ) := fun n ⟨_, hn_le⟩ ↦ by
    by_contra hn_not
    have hgt : ∀ z ∈ HC.roots, R < ‖(n : ℂ) - z‖ := fun z hz ↦ by
      have hn_not_B : n ∉ B_root z := fun hnB ↦
        hn_not (Finset.mem_coe.mpr
          (Finset.mem_biUnion.mpr ⟨z, Multiset.mem_toFinset.mpr hz, hnB⟩))
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn_not_B
      have hre : R < |(n : ℝ) - z.re| := by
        rcases hn_not_B with hlt | hgt
        · have h1 : (n : ℝ) < z.re - R := by
            by_contra hge; push Not at hge; exact (not_lt_of_ge (Int.ceil_le.mpr hge)) hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have h2 : z.re + R < (n : ℝ) := by
            by_contra hle; push Not at hle; exact (not_le_of_gt hgt) (Int.le_floor.mpr hle)
          rw [abs_of_pos (by linarith)]; linarith
      have hre_eq : ((n : ℂ) - z).re = (n : ℝ) - z.re := by simp
      exact lt_of_lt_of_le hre (by
        rw [← hre_eq]; simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm ((n : ℂ) - z))
    have hprod_pos : ∀ m : Multiset ℂ, m ≠ 0 → (∀ z ∈ m, R < ‖(n : ℂ) - z‖) →
        R ^ m.card < (m.map fun z ↦ ‖(n : ℂ) - z‖).prod := by
      intro m hm_ne hm_gt
      induction m using Multiset.induction_on with
      | empty => exact (hm_ne rfl).elim
      | @cons a m ih =>
        have ha_gt : R < ‖(n : ℂ) - a‖ := hm_gt a (Multiset.mem_cons_self a m)
        rw [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, pow_succ']
        by_cases hm0 : m = 0
        · subst hm0; simpa using ha_gt
        · have hm_lt := ih hm0 (fun z hz ↦ hm_gt z (Multiset.mem_cons_of_mem hz))
          nlinarith [pow_nonneg hR_nonneg m.card, norm_nonneg ((n : ℂ) - a)]
    have hne0 : HC.roots ≠ 0 := fun h0 ↦ by rw [h0, Multiset.card_zero] at hroots_card; omega
    have hprod_gt : R ^ d < (HC.roots.map fun z ↦ ‖(n : ℂ) - z‖).prod := by
      simpa [hroots_card] using hprod_pos HC.roots hne0 hgt
    have heval_gt : Y < |H.eval (n : ℝ)| := by
      rw [heval_prod]
      calc
        Y = |H.leadingCoeff| * (Y / |H.leadingCoeff|) := by field_simp [ha_pos.ne']
        _ = |H.leadingCoeff| * R ^ d := by rw [hR_pow]
        _ < |H.leadingCoeff| * (HC.roots.map fun z ↦ ‖(n : ℂ) - z‖).prod :=
              mul_lt_mul_of_pos_left hprod_gt ha_pos
    linarith
  have hE_fin : E.Finite := U.finite_toSet.subset hE_sub
  refine ⟨hE_fin, ?_⟩
  have hncard_le : (E.ncard : ℝ) ≤ (U.card : ℝ) := by
    exact_mod_cast (Set.ncard_le_ncard hE_sub U.finite_toSet |>.trans_eq (Set.ncard_coe_finset U))
  have hU_card : (U.card : ℝ) ≤ (d : ℝ) + 2 * (d : ℝ) * R := by
    have h1 : (U.card : ℝ) ≤ ∑ z ∈ HC.roots.toFinset, ((B_root z).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le : U.card ≤ ∑ z ∈ HC.roots.toFinset, (B_root z).card)
    have h3 : (HC.roots.toFinset.card : ℝ) ≤ (d : ℝ) := by
      rw [← hroots_card]; exact_mod_cast Multiset.toFinset_card_le HC.roots
    calc
      (U.card : ℝ) ≤ ∑ z ∈ HC.roots.toFinset, ((B_root z).card : ℝ) := h1
      _ ≤ ∑ _z ∈ HC.roots.toFinset, (2 * R + 1) := Finset.sum_le_sum fun z _ ↦ hB_card z
      _ = (HC.roots.toFinset.card : ℝ) * (2 * R + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) * (2 * R + 1) := mul_le_mul_of_nonneg_right h3 (by linarith)
      _ = (d : ℝ) + 2 * (d : ℝ) * R := by ring
  exact hncard_le.trans hU_card

/-- Dense integer polynomial sampling bound: if a real polynomial $f$ of degree $\le d$ satisfies
$|f(x)| \le Y$ on at least $U \ge 2d + 1$ distinct integers in $[a, b_{\mathrm{end}}]$ of length
$H_{\mathrm{len}} = b_{\mathrm{end}} - a$, then for every $z \in [a, b_{\mathrm{end}}]$,
$|f(z)| \le (d + 1) (2d)^d Y (1 + H_{\mathrm{len}} / U)^d$. -/
theorem sup_abs_eval_le_of_int_samples {a b_end Y : ℝ} (hab : a ≤ b_end) (hY : 0 ≤ Y)
    {d : ℕ} {f : ℝ[X]} (hf : f.natDegree ≤ d) {S_pts : Finset ℤ}
    (hcard : 2 * d + 1 ≤ S_pts.card)
    (hsamp : ∀ x ∈ S_pts, (x : ℝ) ∈ Set.Icc a b_end ∧ |f.eval (x : ℝ)| ≤ Y) :
    ∀ z ∈ Set.Icc a b_end,
      |f.eval z| ≤ ((d + 1 : ℕ) * (2 * d) ^ d : ℝ) * Y *
        (1 + (b_end - a) / (S_pts.card : ℝ)) ^ d := by
  intro z hz
  by_cases hd0 : d = 0
  · subst hd0
    have hfC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hf
    obtain ⟨x₀, hx₀⟩ : S_pts.Nonempty := Finset.card_pos.mp (by omega)
    have hx₀_bd := (hsamp x₀ hx₀).2
    rw [hfC, Polynomial.eval_C] at hx₀_bd ⊢
    simpa using hx₀_bd
  · have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
    set U : ℕ := S_pts.card
    have hU_ge : 2 * d + 1 ≤ U := hcard
    have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (by omega : 0 < U)
    set step : ℕ := (U - 1) / d
    have hstep_ge : 2 ≤ step := (Nat.le_div_iff_mul_le hd_pos).mpr (by omega)
    have hstep_mul_le : d * step ≤ U - 1 := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self (U - 1) d
    have hU_le_step : U ≤ 2 * d * step := by
      have hdiv : U - 1 < d * (step + 1) := by
        simpa [step, Nat.mul_comm] using Nat.lt_mul_div_succ (U - 1) hd_pos
      rw [Nat.mul_add, Nat.mul_one] at hdiv
      calc
        U ≤ d * step + d := by omega
        _ ≤ d * step + d * step := Nat.add_le_add_left (Nat.le_mul_of_pos_right d (by omega)) _
        _ = 2 * d * step := by ring
    let emb : Fin U ↪o ℤ := S_pts.orderEmbOfFin rfl
    let idx : Fin (d + 1) → Fin U := fun j ↦ ⟨j.val * step, by
      have hmul : j.val * step ≤ d * step := Nat.mul_le_mul_right step (Nat.le_of_lt_succ j.isLt)
      omega⟩
    let univ_d : Finset (Fin (d + 1)) := Finset.univ
    let t : Fin (d + 1) → ℝ := fun j ↦ (emb (idx j) : ℝ)
    have ht_mono : StrictMono (fun j : Fin (d + 1) ↦ emb (idx j)) := fun _ _ hij ↦
      emb.strictMono (by
        dsimp [idx, Fin.lt_def]; exact Nat.mul_lt_mul_of_pos_right hij (by omega))
    have ht_inj : Set.InjOn t univ_d := (Int.cast_injective.comp ht_mono.injective).injOn
    have hf_deg_lt : f.degree < ↑univ_d.card := by
      simp only [univ_d, Finset.card_univ, Fintype.card_fin]
      exact Polynomial.degree_le_natDegree.trans_lt
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hf))
    have hf_interp : f = Lagrange.interpolate univ_d t (fun j ↦ f.eval (t j)) :=
      Lagrange.eq_interpolate ht_inj hf_deg_lt
    have heval_sum :
        f.eval z = ∑ j : Fin (d + 1), f.eval (t j) * (Lagrange.basis univ_d t j).eval z := by
      conv_lhs => rw [hf_interp]
      rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Polynomial.eval_mul, Polynomial.eval_C]
    have hbasis_le : ∀ j : Fin (d + 1),
        |(Lagrange.basis univ_d t j).eval z| ≤
          ((2 * d : ℕ) ^ d : ℝ) * (1 + (b_end - a) / (U : ℝ)) ^ d := fun j ↦ by
      rw [Lagrange.basis, Polynomial.eval_prod]
      have hprod_eq : (∏ k ∈ univ_d.erase j, (Lagrange.basisDivisor (t j) (t k)).eval z) =
          ∏ k ∈ univ_d.erase j, ((z - t k) / (t j - t k)) :=
        Finset.prod_congr rfl fun k _ ↦ by simp [Lagrange.basisDivisor, div_eq_inv_mul]
      rw [hprod_eq, Finset.abs_prod]
      have hcard_erase : (univ_d.erase j).card = d := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
        omega
      have hterm : ∀ k ∈ univ_d.erase j,
          |(z - t k) / (t j - t k)| ≤ (2 * d : ℝ) * (1 + (b_end - a) / (U : ℝ)) := fun k hk ↦ by
        have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
        have htk_Icc : t k ∈ Set.Icc a b_end := (hsamp _ (S_pts.orderEmbOfFin_mem rfl (idx k))).1
        have hnum : |z - t k| ≤ b_end - a := by
          rw [abs_sub_le_iff]; constructor <;> linarith [hz.1, hz.2, htk_Icc.1, htk_Icc.2]
        have hsep : (U : ℝ) / (2 * d : ℝ) ≤ |t j - t k| := by
          have hij_nat : (step : ℤ) ≤ |emb (idx j) - emb (idx k)| := by
            have hdiff : step ≤ (idx j).val - (idx k).val ∨
                step ≤ (idx k).val - (idx j).val := by
              dsimp [idx]
              rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
              · right
                have hmul := Nat.mul_le_mul_right step (show j.val + 1 ≤ k.val from hlt)
                rw [Nat.succ_mul] at hmul; omega
              · left
                have hmul := Nat.mul_le_mul_right step (show k.val + 1 ≤ j.val from hgt)
                rw [Nat.succ_mul] at hmul; omega
            have hemb_diff : ∀ {p q : Fin U}, p.val + step ≤ q.val →
                (step : ℤ) ≤ emb q - emb p := fun {p q} hpq ↦ by
              have hmono_diff : ∀ (m n : ℕ) (hm : m < U) (hn : n < U), m ≤ n →
                  ((n - m : ℕ) : ℤ) ≤ emb ⟨n, hn⟩ - emb ⟨m, hm⟩ := by
                intro m n hm hn hmn
                induction n generalizing m with
                | zero =>
                  have hm0 : m = 0 := by omega
                  subst hm0; simp
                | succ n ihn =>
                  rcases eq_or_lt_of_le hmn with rfl | hlt
                  · simp
                  · have hn' : n < U := Nat.lt_of_succ_lt hn
                    have h1 := ihn m hm hn' (Nat.lt_succ_iff.mp hlt)
                    have h2 : emb ⟨n, hn'⟩ < emb ⟨n + 1, hn⟩ :=
                      emb.strictMono (by simp [Fin.lt_def])
                    omega
              have h1 := hmono_diff p.val q.val p.isLt q.isLt (by omega)
              have h2 : (step : ℤ) ≤ ((q.val - p.val : ℕ) : ℤ) := by
                exact_mod_cast (by omega : step ≤ q.val - p.val)
              linarith
            rcases hdiff with h1 | h2
            · have hle := hemb_diff (p := idx k) (q := idx j) (by omega)
              rw [abs_of_nonneg (by omega)]; exact hle
            · have hle := hemb_diff (p := idx j) (q := idx k) (by omega)
              rw [abs_of_nonpos (by omega)]; omega
          have hij_real : (step : ℝ) ≤ |t j - t k| := by
            have hcast : ((step : ℤ) : ℝ) ≤ |((emb (idx j) - emb (idx k) : ℤ) : ℝ)| := by
              exact_mod_cast hij_nat
            simpa [t] using hcast
          have hstep_real : (U : ℝ) / (2 * d : ℝ) ≤ (step : ℝ) := by
            rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < 2 * d))]
            have hle_r : (U : ℝ) ≤ 2 * (d : ℝ) * (step : ℝ) := by exact_mod_cast hU_le_step
            linarith
          exact hstep_real.trans hij_real
        rw [abs_div]
        have hdiv_le : |z - t k| / |t j - t k| ≤ (b_end - a) / ((U : ℝ) / (2 * d : ℝ)) :=
          div_le_div₀ (by linarith [hab]) hnum (div_pos hU_pos (by positivity)) hsep
        have hrhs : (b_end - a) / ((U : ℝ) / (2 * d : ℝ)) ≤
            (2 * d : ℝ) * (1 + (b_end - a) / (U : ℝ)) := by
          have h1 : (b_end - a) / ((U : ℝ) / (2 * d : ℝ)) =
              (2 * d : ℝ) * ((b_end - a) / (U : ℝ)) := by field_simp [hU_pos.ne']
          rw [h1]; nlinarith [show (0 : ℝ) ≤ (2 * d : ℝ) by positivity]
        exact hdiv_le.trans hrhs
      calc
        ∏ k ∈ univ_d.erase j, |(z - t k) / (t j - t k)|
          ≤ ∏ _k ∈ univ_d.erase j, ((2 * d : ℝ) * (1 + (b_end - a) / (U : ℝ))) := by
            gcongr with k hk; exact hterm k hk
        _ = ((2 * d : ℝ) * (1 + (b_end - a) / (U : ℝ))) ^ d := by
            rw [Finset.prod_const, hcard_erase]
        _ = ((2 * d : ℕ) ^ d : ℝ) * (1 + (b_end - a) / (U : ℝ)) ^ d := by push_cast; rw [mul_pow]
    calc
      |f.eval z| =
          |∑ j : Fin (d + 1), f.eval (t j) * (Lagrange.basis univ_d t j).eval z| := by
        rw [heval_sum]
      _ ≤ ∑ j : Fin (d + 1), |f.eval (t j) * (Lagrange.basis univ_d t j).eval z| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (d + 1),
          Y * (((2 * d : ℕ) ^ d : ℝ) * (1 + (b_end - a) / (U : ℝ)) ^ d) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        have hfj : |f.eval (t j)| ≤ Y := (hsamp _ (S_pts.orderEmbOfFin_mem rfl (idx j))).2
        exact mul_le_mul hfj (hbasis_le j) (abs_nonneg _) hY
      _ = ((d + 1 : ℕ) * (2 * d) ^ d : ℝ) * Y * (1 + (b_end - a) / (U : ℝ)) ^ d := by
        simp [Finset.sum_const]; ring

/-- Vandermonde integral-fibre cardinality bound: for a degree-$d \ge 1$ polynomial
$P \in \mathbb{Q}[X]$ whose leading monomial coefficient has reduced denominator $q_0$, the set of
integers in $[a, b_{\mathrm{end}}]$ with $P(x) \in \mathbb{Z}$ is finite and has cardinality at
most $d + d H_{\mathrm{len}} q_0^{-1/s}$ where $s = d(d+1)/2$. -/
theorem card_int_fibre_le {d : ℕ} (hd : 1 ≤ d) {a b_end : ℝ} (hab : a ≤ b_end) {P : ℚ[X]}
    (hP : P.natDegree = d) :
    let F : Set ℤ := {x : ℤ | (x : ℝ) ∈ Set.Icc a b_end ∧ ∃ m : ℤ, P.eval (x : ℚ) = (m : ℚ)}
    let q₀ : ℕ := P.leadingCoeff.den
    F.Finite ∧
      (F.ncard : ℝ) ≤
        (d : ℝ) + (d : ℝ) * (b_end - a) * (q₀ : ℝ) ^ (-(1 : ℝ) / (triangularDim d : ℝ)) := by
  intro F q₀
  have hIcc_sub : F ⊆ (Finset.Icc ⌈a⌉ ⌊b_end⌋ : Set ℤ) := fun x hx ↦ by
    simp only [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨Int.ceil_le.mpr hx.1.1, Int.le_floor.mpr hx.1.2⟩
  have hF_fin : F.Finite := (Finset.Icc ⌈a⌉ ⌊b_end⌋).finite_toSet.subset hIcc_sub
  refine ⟨hF_fin, ?_⟩
  let F_fin : Finset ℤ := hF_fin.toFinset
  have hF_card : F.ncard = F_fin.card := by
    rw [← Set.ncard_coe_finset F_fin]; exact congrArg Set.ncard hF_fin.coe_toFinset.symm
  rw [hF_card]
  set K : ℕ := F_fin.card
  have hq₀_pos : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero P.leadingCoeff.den_nz)
  have hs_pos : (0 : ℝ) < (triangularDim d : ℝ) := by
    have : 1 ≤ triangularDim d := by
      rw [triangularDim_def]; exact Nat.div_pos (by nlinarith) (by omega)
    exact_mod_cast this
  by_cases hKd : K ≤ d
  · have hrhs_nonneg :
        0 ≤ (d : ℝ) * (b_end - a) * (q₀ : ℝ) ^ (-(1 : ℝ) / (triangularDim d : ℝ)) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (sub_nonneg.mpr hab))
        (Real.rpow_nonneg hq₀_pos.le _)
    have hK_le : (K : ℝ) ≤ (d : ℝ) := by exact_mod_cast hKd
    linarith
  · push Not at hKd
    let emb : Fin K ↪o ℤ := F_fin.orderEmbOfFin rfl
    have hemb_mem : ∀ i : Fin K, emb i ∈ F := fun i ↦
      hF_fin.mem_toFinset.mp (F_fin.orderEmbOfFin_mem rfl i)
    let m_span : ℕ := K - d
    have hmK : m_span + d = K := Nat.sub_add_cancel hKd.le
    have hm_pos : 1 ≤ m_span := by omega
    let g_val : ℕ → ℝ := fun k ↦ if hk : k < K then (emb ⟨k, hk⟩ : ℝ) else 0
    have hgap_sum_le :
        (∑ i ∈ Finset.range m_span, (g_val (i + d) - g_val i)) ≤ (d : ℝ) * (b_end - a) := by
      have htel : ∀ i : ℕ, g_val (i + d) - g_val i =
          ∑ j ∈ Finset.range d, (g_val (i + j + 1) - g_val (i + j)) := fun i ↦ by
        simpa [Nat.add_assoc] using (Finset.sum_range_sub (fun j ↦ g_val (i + j)) d).symm
      simp_rw [htel]
      rw [Finset.sum_comm]
      have hinner : ∀ j ∈ Finset.range d,
          (∑ i ∈ Finset.range m_span, (g_val (i + j + 1) - g_val (i + j))) ≤ b_end - a :=
        fun j hj ↦ by
          have hj_lt : j < d := Finset.mem_range.mp hj
          have hsub : (∑ i ∈ Finset.range m_span, (g_val (i + j + 1) - g_val (i + j))) =
              g_val (m_span + j) - g_val j := by
            have h := Finset.sum_range_sub (fun i ↦ g_val (i + j)) m_span
            simpa [Nat.add_right_comm, Nat.zero_add] using h
          rw [hsub]
          have h1 : g_val (m_span + j) = (emb ⟨m_span + j, by omega⟩ : ℝ) := by
            dsimp [g_val]; split_ifs with hk
            · rfl
            · omega
          have h2 : g_val j = (emb ⟨j, by omega⟩ : ℝ) := by
            dsimp [g_val]; split_ifs with hk
            · rfl
            · omega
          rw [h1, h2]
          linarith [(hemb_mem ⟨j, by omega⟩).1.1, (hemb_mem ⟨m_span + j, by omega⟩).1.2]
      calc
        ∑ j ∈ Finset.range d, ∑ i ∈ Finset.range m_span, (g_val (i + j + 1) - g_val (i + j))
          ≤ ∑ _j ∈ Finset.range d, (b_end - a) := Finset.sum_le_sum hinner
        _ = (d : ℝ) * (b_end - a) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    obtain ⟨i₀, hi₀_mem, hi₀⟩ : ∃ i₀ ∈ Finset.range m_span,
        g_val (i₀ + d) - g_val i₀ ≤ (d : ℝ) * (b_end - a) / (m_span : ℝ) := by
      by_contra hall; push Not at hall
      have hsum_gt : (d : ℝ) * (b_end - a) <
          ∑ i ∈ Finset.range m_span, (g_val (i + d) - g_val i) := by
        calc
          (d : ℝ) * (b_end - a)
            = ∑ _i ∈ Finset.range m_span, ((d : ℝ) * (b_end - a) / (m_span : ℝ)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              have hm_ne : (m_span : ℝ) ≠ 0 := by exact_mod_cast (by omega : m_span ≠ 0)
              field_simp [hm_ne]
          _ < ∑ i ∈ Finset.range m_span, (g_val (i + d) - g_val i) :=
              Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hall
      linarith
    have hi₀_lt : i₀ < m_span := Finset.mem_range.mp hi₀_mem
    let n : Fin (d + 1) → ℤ := fun j ↦ emb ⟨i₀ + j.val, by have := j.isLt; omega⟩
    have hn_mono : StrictMono n := fun j₁ j₂ hj ↦ emb.strictMono (Nat.add_lt_add_left hj i₀)
    have hn_mem : ∀ j : Fin (d + 1), n j ∈ F := fun _ ↦ hemb_mem _
    let y : Fin (d + 1) → ℤ := fun j ↦ (hn_mem j).2.choose
    have hy_eq : ∀ j : Fin (d + 1), P.eval (n j : ℚ) = (y j : ℚ) := fun j ↦
      (hn_mem j).2.choose_spec
    let P_R : ℝ[X] := P.map (algebraMap ℚ ℝ)
    have hPR_deg : P_R.natDegree = d :=
      (Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℚ ℝ)) P).trans hP
    have hPR_eval : ∀ j : Fin (d + 1), P_R.eval (n j : ℝ) = (y j : ℝ) := fun j ↦ by
      have h1 := Polynomial.eval_intCast_map (algebraMap ℚ ℝ) P (n j)
      simpa [P_R, hy_eq j] using h1
    have hdd_eq : Lagrange.dividedDiff (fun j : Fin (d + 1) ↦ (n j : ℝ)) (fun t ↦ P_R.eval t) =
        (P.leadingCoeff : ℝ) := by
      have hinj : Function.Injective (fun j : Fin (d + 1) ↦ (n j : ℝ)) :=
        Int.cast_injective.comp hn_mono.injective
      rw [Lagrange.dividedDiff_eq_coeff_interpolate hinj (fun t ↦ P_R.eval t)]
      let univ_d : Finset (Fin (d + 1)) := Finset.univ
      have hPR_deg_lt : P_R.degree < ↑univ_d.card := by
        simp only [univ_d, Finset.card_univ, Fintype.card_fin]
        exact Polynomial.degree_le_natDegree.trans_lt
          (by rw [hPR_deg]; exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self d))
      have hinterp : P_R = Lagrange.interpolate univ_d (fun j : Fin (d + 1) ↦ (n j : ℝ))
          ((fun t ↦ P_R.eval t) ∘ fun j ↦ (n j : ℝ)) :=
        Lagrange.eq_interpolate hinj.injOn hPR_deg_lt
      rw [← hinterp, Nat.add_sub_cancel, ← hPR_deg, ← Polynomial.leadingCoeff]
      exact Polynomial.leadingCoeff_map_of_injective (RingHom.injective (algebraMap ℚ ℝ)) P
    have hdiv_int := Lagrange.vandermondeProd_mul_dividedDiff_eq_sum hn_mono
      (f := fun t : ℝ ↦ P_R.eval t) hPR_eval
    rw [hdd_eq] at hdiv_int
    set V : ℤ := Lagrange.vandermondeProd n
    set C_sum : ℤ := ∑ i : Fin (d + 1), y i * Lagrange.vandermondeCofactor n i
    have hq_rat : (V : ℚ) * P.leadingCoeff = (C_sum : ℚ) := by exact_mod_cast hdiv_int
    have hq₀_dvd : (q₀ : ℤ) ∣ V := by
      have hden_ne : (q₀ : ℚ) ≠ 0 := by exact_mod_cast hq₀_pos.ne'
      have hnum : P.leadingCoeff * (q₀ : ℚ) = (P.leadingCoeff.num : ℚ) :=
        ((div_eq_iff hden_ne).mp (Rat.num_div_den P.leadingCoeff)).symm
      have hrat2 : ((V : ℤ) : ℚ) * (P.leadingCoeff.num : ℚ) = ((C_sum : ℤ) : ℚ) * (q₀ : ℚ) := by
        calc
          ((V : ℤ) : ℚ) * (P.leadingCoeff.num : ℚ)
            = ((V : ℤ) : ℚ) * (P.leadingCoeff * (q₀ : ℚ)) := by rw [hnum]
          _ = (((V : ℤ) : ℚ) * P.leadingCoeff) * (q₀ : ℚ) := by ring
          _ = ((C_sum : ℤ) : ℚ) * (q₀ : ℚ) := by rw [hq_rat]
      have hint2 : V * P.leadingCoeff.num = C_sum * (q₀ : ℤ) := by exact_mod_cast hrat2
      have hdvdZ : (q₀ : ℤ) ∣ V * P.leadingCoeff.num := ⟨C_sum, by linarith⟩
      have hcopZ : IsCoprime (q₀ : ℤ) P.leadingCoeff.num :=
        Int.isCoprime_iff_nat_coprime.mpr
          (by rw [Int.natAbs_natCast]; exact P.leadingCoeff.reduced.symm)
      exact hcopZ.dvd_of_dvd_mul_right hdvdZ
    have hV_pos : 0 < V := by
      change 0 < Lagrange.vandermondeProd n
      rw [Lagrange.vandermondeProd_apply]
      refine Finset.prod_pos fun r _ ↦ Finset.prod_pos fun s hs ↦ ?_
      have hlt : n r < n s := hn_mono (Finset.mem_filter.mp hs).2
      omega
    have hq₀_le_V : (q₀ : ℝ) ≤ (V : ℝ) := by exact_mod_cast Int.le_of_dvd hV_pos hq₀_dvd
    have hV_le_pow : (V : ℝ) ≤ ((d : ℝ) * (b_end - a) / (m_span : ℝ)) ^ triangularDim d := by
      obtain ⟨k, hk⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
      subst hk
      have hg_last : g_val (i₀ + (k + 1)) = (n (Fin.last (k + 1)) : ℝ) := by
        dsimp [g_val, n]; split_ifs with hk
        · rfl
        · omega
      have hg_zero : g_val i₀ = (n 0 : ℝ) := by
        dsimp [g_val, n]; split_ifs with hk
        · simp
        · omega
      have hi₀' : (n (Fin.last (k + 1)) : ℝ) - (n 0 : ℝ) ≤
          ((k + 1 : ℕ) : ℝ) * (b_end - a) / (m_span : ℝ) := by
        rwa [← hg_last, ← hg_zero]
      have habs := Lagrange.abs_vandermondeProd_le_pow (K := k) hn_mono.monotone hi₀'
      have hexp : (k + 2) * (k + 1) / 2 = triangularDim (k + 1) := by
        rw [triangularDim_def, Nat.mul_comm]
      rwa [hexp, abs_of_pos (by exact_mod_cast hV_pos)] at habs
    have hq₀_le_pow : (q₀ : ℝ) ≤ ((d : ℝ) * (b_end - a) / (m_span : ℝ)) ^ triangularDim d :=
      hq₀_le_V.trans hV_le_pow
    have hspan_nonneg : 0 ≤ (d : ℝ) * (b_end - a) / (m_span : ℝ) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg d) (sub_nonneg.mpr hab)) (Nat.cast_nonneg m_span)
    have hroot_le : (q₀ : ℝ) ^ ((1 : ℝ) / (triangularDim d : ℝ)) ≤
        (d : ℝ) * (b_end - a) / (m_span : ℝ) := by
      calc
        (q₀ : ℝ) ^ ((1 : ℝ) / (triangularDim d : ℝ))
          ≤ (((d : ℝ) * (b_end - a) / (m_span : ℝ)) ^ triangularDim d) ^
              ((1 : ℝ) / (triangularDim d : ℝ)) :=
            Real.rpow_le_rpow hq₀_pos.le hq₀_le_pow (by positivity)
        _ = (d : ℝ) * (b_end - a) / (m_span : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hspan_nonneg,
              mul_one_div_cancel hs_pos.ne', Real.rpow_one]
    have hm_le : (m_span : ℝ) ≤
        (d : ℝ) * (b_end - a) * (q₀ : ℝ) ^ (-(1 : ℝ) / (triangularDim d : ℝ)) := by
      have hm_pos_r : (0 : ℝ) < (m_span : ℝ) := by exact_mod_cast hm_pos
      have hrpow_pos : 0 < (q₀ : ℝ) ^ ((1 : ℝ) / (triangularDim d : ℝ)) :=
        Real.rpow_pos_of_pos hq₀_pos _
      have h1 : (m_span : ℝ) * (q₀ : ℝ) ^ ((1 : ℝ) / (triangularDim d : ℝ)) ≤
          (d : ℝ) * (b_end - a) := (le_div_iff₀' hm_pos_r).mp hroot_le
      have hneg_rpow : (q₀ : ℝ) ^ (-(1 : ℝ) / (triangularDim d : ℝ)) =
          ((q₀ : ℝ) ^ ((1 : ℝ) / (triangularDim d : ℝ)))⁻¹ := by
        rw [neg_div, Real.rpow_neg hq₀_pos.le]
      rw [hneg_rpow, ← div_eq_mul_inv]
      exact (le_div_iff₀ hrpow_pos).mpr h1
    have hK_eq : (K : ℝ) = (d : ℝ) + (m_span : ℝ) := by exact_mod_cast (by omega : K = d + m_span)
    linarith

end Papers.arxiv_2606_24972
