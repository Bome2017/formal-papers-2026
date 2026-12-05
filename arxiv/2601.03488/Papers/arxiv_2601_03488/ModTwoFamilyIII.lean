module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Allagan, "Exact Dominion of the
   Prism Graph: Enumeration by Congruence Class via Cyclic Words", arXiv:2601.03488,
   https://arxiv.org/abs/2601.03488. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_03488.Defs
public import Papers.arxiv_2601_03488.DominationAndMod0
public import Papers.arxiv_2601_03488.OddCase
public import Papers.arxiv_2601_03488.ModTwoStructure

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Family III Normal Form, Exact Count, and Section 3.4 Counterexamples ($n = 4t + 2$)

Formalizes canonical Family III minimum dominating words (`mod2FamilyIIIWord`), their two-gap
normal-form equivalence and exact count `card_isMod2FamilyIII` for $n = 4t + 2 \ge 6$, together
with formal counterexamples refuting all six intermediate Section 3.4 lemmas and claims in
Julian Allagan, *"Exact Dominion of the Prism Graph: Enumeration by Congruence Class via Cyclic
Words"* (`arXiv:2601.03488`).

## Main declarations

- **Canonical Family III words**: `mod2FamilyIIIWord`, `mod2FamilyIIIWord_ne_D`,
  `isDomWord_mod2FamilyIIIWord`, `wordWeight_mod2FamilyIIIWord`, `isMinDomWord_mod2FamilyIIIWord`,
  `isSize2GapAt_mod2FamilyIIIWord_zero`, `isSize2GapAt_mod2FamilyIIIWord_second`,
  `colExcess_mod2FamilyIIIWord_eq`, `isMod2FamilyIII_mod2FamilyIIIWord`.
- **Family III structure & count**: `isMod2FamilyIII_of_isSize2GapAt`,
  `isMod2FamilyIII_two_gaps_and_excess`, `card_isSize2GapAt_eq_two_of_isMod2FamilyIII`,
  `eq_mod2FamilyIIIWord_of_gap_zero`, `mod2FamilyIIIMarkedEquiv`,
  `isMod2FamilyIII_iff_exists_wordShiftBack`, `isMod2FamilyIII_iff_exists_wordShift`,
  `card_isMod2FamilyIII`.
- **Section 3.4 counterexamples ($t \ge 2$)**: `mod2_two_gap_counterexample`,
  `mod2_gap_mono_counterexample`, `IsBackboneInterval`, `mod2_backbone_counterexample`,
  `halfPeriodMod2Word`, `trivial_stab_counterexample`, `IsAnchoredMonoWord`, `rotationOrbit`,
  `orbit_anchor_counterexample`, `anchoredMonoEquiv`, `anchor_count_counterexample`.

## Source correspondence

- `mod2_two_gap_counterexample`: counterexample to Lemma `\label{lem:mod2-two-gap}`.
- `mod2_gap_mono_counterexample`: counterexample to Lemma `\label{lem:mod2-gap-mono}`.
- `IsBackboneInterval`, `mod2_backbone_counterexample`: Definition `\label{def:backbone}` and
  counterexample to Lemma `\label{lem:mod2-backbone}`.
- `halfPeriodMod2Word`, `trivial_stab_counterexample`: counterexample to Lemma
  `\label{lem:trivial-stab}`.
- `IsAnchoredMonoWord`, `rotationOrbit`, `orbit_anchor_counterexample`: anchored set
  $\mathcal{A}_n$ and counterexample to Lemma `\label{lem:orbit-anchor}`.
- `anchoredMonoEquiv`, `anchor_count_counterexample`: counterexample to
  $|\mathcal{A}_n| = 2(n + 2)$ (`0_Main.tex:698`).

## Formalization Notes

- All six Section 3.4 intermediate lemmas (`lem:mod2-two-gap`, `lem:mod2-gap-mono`,
  `lem:mod2-backbone`, `lem:trivial-stab`, `lem:orbit-anchor`, and $|\mathcal{A}_n| = 2(n+2)$)
  fail for every $n = 4t + 2 \ge 10$ ($t \ge 2$), as witnessed by the six counterexample theorems
  in Section 3 below.
-/

public section

namespace Papers.arxiv_2601_03488

/-! ### 1. Local Helpers and Canonical Family III Word -/

section Helpers

private def altStep (u : ColLetter) (k : ℕ) : ColLetter :=
  match k % 4 with | 0 => .C | 1 => u | 2 => .C | _ => u.rowSwap

private lemma altStep_ne_D {u : ColLetter} (hu : u = .A ∨ u = .B) (k : ℕ) :
    altStep u k ≠ .D := by
  have hr : k % 4 < 4 := Nat.mod_lt _ (by decide)
  rcases hu with rfl | rfl <;> interval_cases h : k % 4 <;> simp [altStep, h]

private lemma altStep_two_mul (u : ColLetter) (m : ℕ) : altStep u (2 * m) = .C := by
  have hm : (2 * m) % 4 = 0 ∨ (2 * m) % 4 = 2 := by omega
  rcases hm with h | h <;> simp [altStep, h]

private lemma altStep_odd_AB {u : ColLetter} (hu : u = .A ∨ u = .B) {k : ℕ} (hk : k % 2 = 1) :
    altStep u k = .A ∨ altStep u k = .B := by
  have hmod : k % 4 = 1 ∨ k % 4 = 3 := by omega
  rcases hu with rfl | rfl <;> rcases hmod with h | h <;> simp [altStep, h]

private lemma altStep_eq_C_iff {u : ColLetter} (hu : u = .A ∨ u = .B) (k : ℕ) :
    altStep u k = .C ↔ k % 2 = 0 := by
  have hr : k % 4 < 4 := Nat.mod_lt _ (by decide)
  refine ⟨fun hc ↦ ?_, fun hev ↦ ?_⟩
  · rcases hu with rfl | rfl <;> interval_cases h : k % 4 <;> simp [altStep, h] at hc <;> omega
  · rw [show k = 2 * (k / 2) by omega]; exact altStep_two_mul u (k / 2)

private lemma altStep_weight_pair {u : ColLetter} (hu : u = .A ∨ u = .B) (m : ℕ) :
    (altStep u (2 * m)).weight + (altStep u (2 * m + 1)).weight = 1 := by
  rw [altStep_two_mul]
  rcases altStep_odd_AB hu (show (2 * m + 1) % 2 = 1 by omega) with h | h <;> simp [h]

private lemma altStep_dom_triple {u : ColLetter} (hu : u = .A ∨ u = .B) (k : ℕ) :
    let p := altStep u k; let c := altStep u (k + 1); let s := altStep u (k + 2)
    ((c.topBit || c.botBit || p.topBit || s.topBit) = true ∧
      (c.botBit || c.topBit || p.botBit || s.botBit) = true) := by
  dsimp only; have hr : k % 4 < 4 := Nat.mod_lt _ (by decide)
  have h1 : (k + 1) % 4 = (k % 4 + 1) % 4 := Nat.add_mod _ _ _
  have h2 : (k + 2) % 4 = (k % 4 + 2) % 4 := Nat.add_mod _ _ _
  simp only [altStep, h1, h2]; rcases hu with rfl | rfl <;> interval_cases k % 4 <;> decide

private lemma altStep_next_of_colSupply_eq_two {p c s : ColLetter}
    (hdom : (c = .A ∨ c = .B → p = .C ∧ s = .C) ∧
      (c = .C → (p = .A ∧ s = .B) ∨ (p = .B ∧ s = .A) ∨
        (p = .C ∧ s = .D) ∨ (p = .D ∧ s = .C)))
    (hsD : s ≠ .D) {u : ColLetter} (hu : u = .A ∨ u = .B) (k : ℕ)
    (hp : p = altStep u k) (hc : c = altStep u (k + 1)) :
    s = altStep u (k + 2) := by
  have hr : k % 4 < 4 := Nat.mod_lt _ (by decide)
  have h1 : (k + 1) % 4 = (k % 4 + 1) % 4 := Nat.add_mod _ _ _
  have h2 : (k + 2) % 4 = (k % 4 + 2) % 4 := Nat.add_mod _ _ _
  simp only [altStep, h1, h2] at hp hc ⊢
  rcases hu with rfl | rfl <;> interval_cases hmod : k % 4 <;> cases s <;> simp_all

private lemma dom_of_eq_AB {n : ℕ} {w : Fin n → ColLetter} {i : Fin n}
    (h : w i = .A ∨ w i = .B) :
    ((w i).topBit || (w i).botBit || (w (colPred i)).topBit || (w (colSucc i)).topBit) = true ∧
      ((w i).botBit || (w i).topBit || (w (colPred i)).botBit || (w (colSucc i)).botBit) =
        true := by rcases h with h | h <;> rw [h] <;> simp

private lemma dom_of_comp_neighbors {n : ℕ} {w : Fin n → ColLetter} {i : Fin n}
    (h : (w (colPred i) = .A ∧ w (colSucc i) = .B) ∨
      (w (colPred i) = .B ∧ w (colSucc i) = .A)) :
    ((w i).topBit || (w i).botBit || (w (colPred i)).topBit || (w (colSucc i)).topBit) = true ∧
      ((w i).botBit || (w i).topBit || (w (colPred i)).botBit || (w (colSucc i)).botBit) =
        true := by rcases h with ⟨hp, hs⟩ | ⟨hp, hs⟩ <;> rw [hp, hs] <;> simp

private lemma tight_chain_eq_altStep {n K : ℕ} {w : Fin n → ColLetter}
    (hw : IsDomWord w) (s : Fin n)
    (hnoD : ∀ k : ℕ, 2 ≤ k → k ≤ K + 1 → w (colAddNat s k) ≠ .D)
    {u : ColLetter} (hu : u = .A ∨ u = .B) (hs0 : w s = .C) (hs1 : w (colSucc s) = u)
    (htight : ∀ k : ℕ, 1 ≤ k → k ≤ K → colSupply w (colAddNat s k) = 2) :
    ∀ k : ℕ, k ≤ K + 1 → w (colAddNat s k) = altStep u k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    rcases k with _ | _ | k
    · simpa [altStep] using hs0
    · simpa [colAddNat_one, altStep] using hs1
    · have hsup := htight (k + 1) (by omega) (by omega)
      have hpred : colPred (colAddNat s (k + 1)) = colAddNat s k := by
        rw [colAddNat_succ, colPred_colSucc]
      have hsucc : colSucc (colAddNat s (k + 1)) = colAddNat s (k + 2) :=
        (colAddNat_succ s (k + 1)).symm
      rw [← hsucc]
      exact altStep_next_of_colSupply_eq_two (colSupply_eq_two_imp hw hsup).2
        (by rw [hsucc]; exact hnoD (k + 2) (by omega) hk) hu k
        (by rw [hpred]; exact ih k (by omega) (by omega)) (ih (k + 1) (by omega) (by omega))

private lemma eq_zero_of_sum_subset_eq {α : Type*} [Fintype α]
    (S : Finset α) (f : α → ℕ) (hsum : ∑ x ∈ S, f x = ∑ x : α, f x) {x : α} (hx : x ∉ S) :
    f x = 0 := by
  classical
  have := Finset.sum_sdiff (f := f) (Finset.subset_univ S)
  exact Finset.sum_eq_zero_iff.mp (by omega : ∑ y ∈ Finset.univ \ S, f y = 0) x
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)

private lemma colSucc_mk_lt {n m : ℕ} (hm : m + 1 < n) :
    colSucc (⟨m, by omega⟩ : Fin n) = ⟨m + 1, hm⟩ := by
  ext; rw [val_colSucc]; exact Nat.mod_eq_of_lt hm

private lemma colPred_mk_pos {n m : ℕ} (h0 : 0 < m) (hm : m < n) :
    colPred (⟨m, hm⟩ : Fin n) = ⟨m - 1, by omega⟩ := by
  ext; rw [val_colPred, show m + n - 1 = (m - 1) + n by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

private lemma colPred_mk_zero {n m : ℕ} (hm : m + 1 = n) :
    colPred (⟨0, by omega⟩ : Fin n) = ⟨m, by omega⟩ := by
  ext; rw [val_colPred]; dsimp only; rw [show 0 + n - 1 = m by omega]
  exact Nat.mod_eq_of_lt (by omega)

private lemma colAddNat_mk_eq {n m k p : ℕ} (hm : m < n) (hp : p < n) (h : m + k = p) :
    colAddNat (⟨m, hm⟩ : Fin n) k = ⟨p, hp⟩ := by
  ext; rw [val_colAddNat]; dsimp only; rw [h]; exact Nat.mod_eq_of_lt hp

private lemma colAddNat_mk_wrap {n m k p : ℕ} (hm : m < n) (hp : p < n) (h : m + k = p + n) :
    colAddNat (⟨m, hm⟩ : Fin n) k = ⟨p, hp⟩ := by
  ext; rw [val_colAddNat]; dsimp only; rw [h, Nat.add_mod_right]; exact Nat.mod_eq_of_lt hp

private lemma colAddNat_self_sub {n : ℕ} (i : Fin n) : colAddNat i (n - i.val) = ⟨0, i.pos⟩ := by
  ext; rw [val_colAddNat, show i.val + (n - i.val) = n by omega, Nat.mod_self]

private lemma colAddNat_ne_self {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) (i : Fin n) :
    colAddNat i k ≠ i := by
  intro h; have hv := congrArg Fin.val h; rw [val_colAddNat] at hv; have hi := i.isLt
  rcases lt_or_ge (i.val + k) n with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have hsub : i.val + k - n < n := by omega
    have heq : (i.val + k) % n = i.val + k - n := by
      conv_lhs => rw [show i.val + k = (i.val + k - n) + n by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
    rw [heq] at hv; omega

private lemma sum_fin_eq_sum_range {n : ℕ} (f : Fin n → ℕ) :
    ∑ i : Fin n, f i = ∑ m ∈ Finset.range n, if h : m < n then f ⟨m, h⟩ else 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun m ↦ if h : m < n then f ⟨m, h⟩ else 0)]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]

private lemma sum_pair_two {M : ℕ} (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range (2 * M), f i = ∑ m ∈ Finset.range M, (f (2 * m) + f (2 * m + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [show 2 * (M + 1) = 2 * M + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]; omega

private lemma sum_Ico_altStep {L R M : ℕ} (hRM : R - L = 2 * M) (f : ℕ → ℕ)
    {u : ColLetter} (hu : u = .A ∨ u = .B)
    (hf : ∀ k < 2 * M, f (L + k) = (altStep u k).weight) : ∑ i ∈ Finset.Ico L R, f i = M := by
  rw [Finset.sum_Ico_eq_sum_range, hRM, sum_pair_two]
  have hterm : ∀ m ∈ Finset.range M, f (L + 2 * m) + f (L + (2 * m + 1)) = 1 := fun m hm ↦ by
    have hm' := Finset.mem_range.mp hm
    rw [hf (2 * m) (by omega), hf (2 * m + 1) (by omega), altStep_weight_pair hu m]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

private lemma fin_ne_of_val_ne {n a b : ℕ} (ha : a < n) (hb : b < n) (h : a ≠ b) :
    (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ := fun heq ↦ h (congrArg Fin.val heq)

end Helpers

section FamilyIIIWord

/-- Canonical Family III minimum dominating word of length `4 * t + 2` with size-2 gaps at
`0` and `2 * r + 3`, parameterized by `r < 2 * t - 1` and singleton flags `b₁, b₂ : Bool`. -/
def mod2FamilyIIIWord (t r : ℕ) (b₁ b₂ : Bool) (i : Fin (4 * t + 2)) : ColLetter :=
  let x₁ := if b₁ then .B else .A
  let x₂ := if b₂ then .B else .A
  if i.val = 0 then altStep x₂.rowSwap (4 * t + 2 - (2 * r + 5))
  else if i.val = 1 then x₁
  else if i.val ≤ 2 * r + 3 then altStep x₁.rowSwap (i.val - 2)
  else if i.val = 2 * r + 4 then x₂
  else altStep x₂.rowSwap (i.val - (2 * r + 5))

@[simp]
lemma mod2FamilyIIIWord_apply (t r : ℕ) (b₁ b₂ : Bool) (i : Fin (4 * t + 2)) :
    mod2FamilyIIIWord t r b₁ b₂ i =
      let x₁ := if b₁ then .B else .A
      let x₂ := if b₂ then .B else .A
      if i.val = 0 then
        match (4 * t + 2 - (2 * r + 5)) % 4 with
        | 0 => .C | 1 => x₂.rowSwap | 2 => .C | _ => x₂
      else if i.val = 1 then x₁
      else if i.val ≤ 2 * r + 3 then
        match (i.val - 2) % 4 with
        | 0 => .C | 1 => x₁.rowSwap | 2 => .C | _ => x₁
      else if i.val = 2 * r + 4 then x₂
      else
        match (i.val - (2 * r + 5)) % 4 with
        | 0 => .C | 1 => x₂.rowSwap | 2 => .C | _ => x₂ := by
  dsimp only [mod2FamilyIIIWord, altStep]; cases b₁ <;> cases b₂ <;> rfl

lemma mod2FamilyIIIWord_def (t r : ℕ) (b₁ b₂ : Bool) :
    mod2FamilyIIIWord t r b₁ b₂ = fun i ↦
      let x₁ := if b₁ then .B else .A
      let x₂ := if b₂ then .B else .A
      if i.val = 0 then
        match (4 * t + 2 - (2 * r + 5)) % 4 with
        | 0 => .C | 1 => x₂.rowSwap | 2 => .C | _ => x₂
      else if i.val = 1 then x₁
      else if i.val ≤ 2 * r + 3 then
        match (i.val - 2) % 4 with
        | 0 => .C | 1 => x₁.rowSwap | 2 => .C | _ => x₁
      else if i.val = 2 * r + 4 then x₂
      else
        match (i.val - (2 * r + 5)) % 4 with
        | 0 => .C | 1 => x₂.rowSwap | 2 => .C | _ => x₂ :=
  funext (mod2FamilyIIIWord_apply t r b₁ b₂)

private lemma mod2FamilyIIIWord_zero_eq {t r : ℕ} (b₁ b₂ : Bool) :
    mod2FamilyIIIWord t r b₁ b₂ ⟨0, by omega⟩ =
      altStep (if b₂ then ColLetter.B else ColLetter.A).rowSwap (4 * t + 2 - (2 * r + 5)) := rfl

private lemma mod2FamilyIIIWord_one_eq {t r : ℕ} (b₁ b₂ : Bool) :
    mod2FamilyIIIWord t r b₁ b₂ ⟨1, by omega⟩ = if b₁ then .B else .A := rfl

private lemma mod2FamilyIIIWord_mid_eq {t r m : ℕ} (hm2 : 2 ≤ m) (hmr : m ≤ 2 * r + 3)
    (hmn : m < 4 * t + 2) (b₁ b₂ : Bool) :
    mod2FamilyIIIWord t r b₁ b₂ ⟨m, hmn⟩ =
      altStep (if b₁ then ColLetter.B else ColLetter.A).rowSwap (m - 2) := by
  simp only [mod2FamilyIIIWord, show m ≠ 0 by omega, show m ≠ 1 by omega, hmr, ↓reduceIte]

private lemma mod2FamilyIIIWord_second_eq {t r : ℕ} (hr : r < 2 * t - 1) (b₁ b₂ : Bool) :
    mod2FamilyIIIWord t r b₁ b₂ ⟨2 * r + 4, by omega⟩ = if b₂ then .B else .A := by
  simp only [mod2FamilyIIIWord, show 2 * r + 4 ≠ 0 by omega, show 2 * r + 4 ≠ 1 by omega,
    show ¬ (2 * r + 4 ≤ 2 * r + 3) by omega, ↓reduceIte]

private lemma mod2FamilyIIIWord_tail_eq {t r m : ℕ} (hm : 2 * r + 5 ≤ m) (hmn : m < 4 * t + 2)
    (b₁ b₂ : Bool) :
    mod2FamilyIIIWord t r b₁ b₂ ⟨m, hmn⟩ =
      altStep (if b₂ then ColLetter.B else ColLetter.A).rowSwap (m - (2 * r + 5)) := by
  simp only [mod2FamilyIIIWord, show m ≠ 0 by omega, show m ≠ 1 by omega,
    show ¬ (m ≤ 2 * r + 3) by omega, show m ≠ 2 * r + 4 by omega, ↓reduceIte]

private lemma mod2FamilyIIIWord_tail_colAddNat {t r : ℕ} (ht : 1 ≤ t) (hr : r < 2 * t - 1)
    (b₁ b₂ : Bool) {k : ℕ} (hk : k ≤ 4 * t + 2 - (2 * r + 5)) :
    mod2FamilyIIIWord t r b₁ b₂ (colAddNat ⟨2 * r + 5, by omega⟩ k) =
      altStep (if b₂ then ColLetter.B else ColLetter.A).rowSwap k := by
  rcases lt_or_eq_of_le hk with hlt | rfl
  · rw [colAddNat_mk_eq (p := 2 * r + 5 + k) (by omega) (by omega) rfl,
      mod2FamilyIIIWord_tail_eq (by omega) (by omega), Nat.add_sub_cancel_left]
  · rw [colAddNat_mk_wrap (p := 0) (by omega) (by omega) (by omega), mod2FamilyIIIWord_zero_eq]

/-- Every `mod2FamilyIIIWord t r b₁ b₂` is `D`-free. -/
theorem mod2FamilyIIIWord_ne_D (t r : ℕ) (b₁ b₂ : Bool) (i : Fin (4 * t + 2)) :
    mod2FamilyIIIWord t r b₁ b₂ i ≠ .D := by
  have hA : ∀ k, altStep .A k ≠ .D := altStep_ne_D (Or.inl rfl)
  have hB : ∀ k, altStep .B k ≠ .D := altStep_ne_D (Or.inr rfl)
  dsimp only [mod2FamilyIIIWord]; cases b₁ <;> cases b₂ <;> split_ifs <;> simp [hA, hB]

/-- Every `mod2FamilyIIIWord t r b₁ b₂` ($t \ge 1$, $r < 2t - 1$) is a dominating word. -/
theorem isDomWord_mod2FamilyIIIWord {t r : ℕ} (ht : 1 ≤ t) (hr : r < 2 * t - 1)
    (b₁ b₂ : Bool) : IsDomWord (mod2FamilyIIIWord t r b₁ b₂) := by
  intro i; have hi := i.isLt
  rcases eq_or_ne i.val 0 with h0 | hne0
  · refine dom_of_eq_AB ?_
    rw [show i = ⟨0, by omega⟩ from Fin.ext h0, mod2FamilyIIIWord_zero_eq]
    exact altStep_odd_AB (by cases b₂ <;> simp) (by omega)
  · rcases eq_or_ne i.val 1 with h1 | hne1
    · refine dom_of_eq_AB ?_
      rw [show i = ⟨1, by omega⟩ from Fin.ext h1, mod2FamilyIIIWord_one_eq]; cases b₁ <;> simp
    · rcases eq_or_ne i.val 2 with h2 | hne2
      · refine dom_of_comp_neighbors ?_
        rw [show i = ⟨2, by omega⟩ from Fin.ext h2, colPred_mk_pos (by omega) (by omega),
          colSucc_mk_lt (m := 2) (by omega), mod2FamilyIIIWord_one_eq,
          mod2FamilyIIIWord_mid_eq (m := 3) (by omega) (by omega) (by omega)]
        simp only [show 3 - 2 = 1 by decide, altStep]; cases b₁ <;> simp
      · rcases le_or_gt i.val (2 * r + 2) with hmid | hgtmid
        · rw [show i = ⟨i.val, hi⟩ from rfl, colPred_mk_pos (by omega) hi,
            colSucc_mk_lt (by omega),
            mod2FamilyIIIWord_mid_eq (by omega) (by omega) (by omega),
            mod2FamilyIIIWord_mid_eq (by omega) (by omega) (by omega),
            mod2FamilyIIIWord_mid_eq (by omega) (by omega) (by omega),
            show i.val - 1 - 2 = i.val - 3 by omega,
            show i.val - 2 = (i.val - 3) + 1 by omega,
            show i.val + 1 - 2 = (i.val - 3) + 2 by omega]
          exact altStep_dom_triple (by cases b₁ <;> simp) (i.val - 3)
        · rcases eq_or_ne i.val (2 * r + 3) with h2r3 | hne2r3
          · refine dom_of_eq_AB ?_
            rw [show i = ⟨2 * r + 3, by omega⟩ from Fin.ext h2r3,
              mod2FamilyIIIWord_mid_eq (by omega) le_rfl (by omega)]
            exact altStep_odd_AB (by cases b₁ <;> simp) (by omega)
          · rcases eq_or_ne i.val (2 * r + 4) with h2r4 | hne2r4
            · refine dom_of_eq_AB ?_
              rw [show i = ⟨2 * r + 4, by omega⟩ from Fin.ext h2r4,
                mod2FamilyIIIWord_second_eq hr]; cases b₂ <;> simp
            · rcases eq_or_ne i.val (2 * r + 5) with h2r5 | hne2r5
              · refine dom_of_comp_neighbors ?_
                have h25 : i = ⟨2 * r + 5, by omega⟩ := Fin.ext h2r5
                rw [h25, colPred_mk_pos (by omega) (by omega), ← colAddNat_one,
                  show (⟨2 * r + 5 - 1, by omega⟩ : Fin (4 * t + 2)) =
                    ⟨2 * r + 4, by omega⟩ from Fin.ext (show 2 * r + 5 - 1 = 2 * r + 4 by omega),
                  mod2FamilyIIIWord_second_eq hr,
                  mod2FamilyIIIWord_tail_colAddNat ht hr b₁ b₂ (k := 1) (by omega)]
                simp only [altStep]; cases b₂ <;> simp
              · let c5 : Fin (4 * t + 2) := ⟨2 * r + 5, by omega⟩
                let k := i.val - (2 * r + 6)
                have hik : i = colAddNat c5 (k + 1) :=
                  (colAddNat_mk_eq (p := i.val) (by omega) hi (by dsimp [k]; omega)).symm
                have hp : colPred (colAddNat c5 (k + 1)) = colAddNat c5 k := by
                  rw [colAddNat_succ, colPred_colSucc]
                have hs : colSucc (colAddNat c5 (k + 1)) = colAddNat c5 (k + 2) :=
                  (colAddNat_succ c5 (k + 1)).symm
                rw [hik, hp, hs,
                  mod2FamilyIIIWord_tail_colAddNat ht hr b₁ b₂ (k := k) (by dsimp [k]; omega),
                  mod2FamilyIIIWord_tail_colAddNat ht hr b₁ b₂ (k := k + 1) (by dsimp [k]; omega),
                  mod2FamilyIIIWord_tail_colAddNat ht hr b₁ b₂ (k := k + 2) (by dsimp [k]; omega)]
                exact altStep_dom_triple (by cases b₂ <;> simp) k

/-- Every `mod2FamilyIIIWord t r b₁ b₂` ($t \ge 1$, $r < 2t - 1$) has weight `2 * t + 2`. -/
theorem wordWeight_mod2FamilyIIIWord {t r : ℕ} (ht : 1 ≤ t) (hr : r < 2 * t - 1)
    (b₁ b₂ : Bool) : wordWeight (mod2FamilyIIIWord t r b₁ b₂) = 2 * t + 2 := by
  let f : ℕ → ℕ := fun m ↦
    if h : m < 4 * t + 2 then (mod2FamilyIIIWord t r b₁ b₂ ⟨m, h⟩).weight else 0
  have hx : ∀ b : Bool, (if b then ColLetter.B else ColLetter.A).rowSwap = .A ∨
      (if b then ColLetter.B else ColLetter.A).rowSwap = .B := fun b ↦ by cases b <;> simp
  have hsum : wordWeight (mod2FamilyIIIWord t r b₁ b₂) = ∑ m ∈ Finset.range (4 * t + 2), f m := by
    rw [wordWeight_def, sum_fin_eq_sum_range]
  have h0 : f 0 = 1 := by
    simp only [f, show 0 < 4 * t + 2 by omega, ↓reduceDIte, mod2FamilyIIIWord_zero_eq]
    rcases altStep_odd_AB (hx b₂) (show (4 * t + 2 - (2 * r + 5)) % 2 = 1 by omega)
      with heq | heq <;> rw [heq] <;> rfl
  have h1 : f 1 = 1 := by
    simp only [f, show 1 < 4 * t + 2 by omega, ↓reduceDIte, mod2FamilyIIIWord_one_eq]
    cases b₁ <;> rfl
  have hmid : ∑ m ∈ Finset.Ico 2 (2 * r + 4), f m = r + 1 := by
    refine sum_Ico_altStep (M := r + 1) (by omega) f (hx b₁) fun k hk ↦ ?_
    have hklt : 2 + k < 4 * t + 2 := by omega
    simp only [f, hklt, ↓reduceDIte]
    rw [mod2FamilyIIIWord_mid_eq (by omega) (by omega) hklt, Nat.add_sub_cancel_left]
  have h2r4 : f (2 * r + 4) = 1 := by
    simp only [f, show 2 * r + 4 < 4 * t + 2 by omega, ↓reduceDIte,
      mod2FamilyIIIWord_second_eq hr]
    cases b₂ <;> rfl
  have htail : ∑ m ∈ Finset.Ico (2 * r + 5) (4 * t + 1), f m = 2 * t - r - 2 := by
    refine sum_Ico_altStep (M := 2 * t - r - 2) (by omega) f (hx b₂) fun k hk ↦ ?_
    have hklt : 2 * r + 5 + k < 4 * t + 2 := by omega
    simp only [f, hklt, ↓reduceDIte]
    rw [mod2FamilyIIIWord_tail_eq (by omega) hklt, Nat.add_sub_cancel_left]
  have hlast : f (4 * t + 1) = 0 := by
    simp only [f, show 4 * t + 1 < 4 * t + 2 by omega, ↓reduceDIte]
    rw [mod2FamilyIIIWord_tail_eq (by omega) (by omega),
      show 4 * t + 1 - (2 * r + 5) = 2 * (2 * t - r - 2) by omega, altStep_two_mul]; rfl
  rw [hsum, Finset.sum_range_succ,
    ← Finset.sum_range_add_sum_Ico f (show 2 * r + 5 ≤ 4 * t + 1 by omega),
    Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico f (show 2 ≤ 2 * r + 4 by omega),
    Finset.sum_range_succ, Finset.sum_range_one, h0, h1, hmid, h2r4, htail, hlast]; omega

/-- Every `mod2FamilyIIIWord t r b₁ b₂` ($t \ge 1$, $r < 2t - 1$) is a minimum dominating
word. -/
theorem isMinDomWord_mod2FamilyIIIWord {t r : ℕ} (ht : 1 ≤ t) (hr : r < 2 * t - 1)
    (b₁ b₂ : Bool) : IsMinDomWord (mod2FamilyIIIWord t r b₁ b₂) :=
  ⟨isDomWord_mod2FamilyIIIWord ht hr b₁ b₂,
    (wordWeight_mod2FamilyIIIWord ht hr b₁ b₂).trans
      (dominationNumber_prismGraph_mod_two ht).symm⟩

/-- Column `0` of `mod2FamilyIIIWord t r b₁ b₂` starts a size-2 gap. -/
theorem isSize2GapAt_mod2FamilyIIIWord_zero {t r : ℕ} (ht : 1 ≤ t) (hr : r < 2 * t - 1)
    (b₁ b₂ : Bool) : IsSize2GapAt (mod2FamilyIIIWord t r b₁ b₂) ⟨0, by omega⟩ := by
  rw [isSize2GapAt_iff, colPred_mk_zero rfl, colSucc_mk_lt (m := 0) (by omega),
    colSucc_mk_lt (m := 1) (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mod2FamilyIIIWord_tail_eq (by omega) (by omega),
      show 4 * t + 1 - (2 * r + 5) = 2 * (2 * t - r - 2) by omega, altStep_two_mul]
  · rw [mod2FamilyIIIWord_zero_eq]; exact altStep_odd_AB (by cases b₂ <;> simp) (by omega)
  · rw [mod2FamilyIIIWord_one_eq]; cases b₁ <;> simp
  · rw [mod2FamilyIIIWord_mid_eq (by omega) (by omega) (by omega), show 2 - 2 = 0 by decide]; rfl

/-- Column `2 * r + 3` of `mod2FamilyIIIWord t r b₁ b₂` starts the second size-2 gap. -/
theorem isSize2GapAt_mod2FamilyIIIWord_second {t r : ℕ} (ht : 1 ≤ t) (hr : r < 2 * t - 1)
    (b₁ b₂ : Bool) : IsSize2GapAt (mod2FamilyIIIWord t r b₁ b₂) ⟨2 * r + 3, by omega⟩ := by
  rw [isSize2GapAt_iff, colPred_mk_pos (by omega) (by omega),
    colSucc_mk_lt (m := 2 * r + 3) (by omega), colSucc_mk_lt (m := 2 * r + 4) (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mod2FamilyIIIWord_mid_eq (by omega) (by omega) (by omega),
      show 2 * r + 3 - 1 - 2 = 2 * r by omega, altStep_two_mul]
  · rw [mod2FamilyIIIWord_mid_eq (by omega) le_rfl (by omega)]
    exact altStep_odd_AB (by cases b₁ <;> simp) (by omega)
  · rw [mod2FamilyIIIWord_second_eq hr]; cases b₂ <;> simp
  · rw [mod2FamilyIIIWord_tail_eq (by omega) (by omega), Nat.sub_self]; rfl

/-- In `mod2FamilyIIIWord t r b₁ b₂`, columns `0, 1, 2*r+3, 2*r+4` have excess `1` and all
other columns have excess `0`. -/
theorem colExcess_mod2FamilyIIIWord_eq {t r : ℕ} (ht : 1 ≤ t) (hr : r < 2 * t - 1)
    (b₁ b₂ : Bool) (i : Fin (4 * t + 2)) :
    colExcess (mod2FamilyIIIWord t r b₁ b₂) i =
      if i.val = 0 ∨ i.val = 1 ∨ i.val = 2 * r + 3 ∨ i.val = 2 * r + 4 then 1 else 0 := by
  let w := mod2FamilyIIIWord t r b₁ b₂
  have hdom := isDomWord_mod2FamilyIIIWord ht hr b₁ b₂
  have hg0 := (isSize2GapAt_iff_colExcess_eq_one hdom (mod2FamilyIIIWord_ne_D t r b₁ b₂)
    ⟨0, by omega⟩).mp (isSize2GapAt_mod2FamilyIIIWord_zero ht hr b₁ b₂)
  have hg2 := (isSize2GapAt_iff_colExcess_eq_one hdom (mod2FamilyIIIWord_ne_D t r b₁ b₂)
    ⟨2 * r + 3, by omega⟩).mp (isSize2GapAt_mod2FamilyIIIWord_second ht hr b₁ b₂)
  rw [colSucc_mk_lt (m := 0) (by omega)] at hg0
  rw [colSucc_mk_lt (m := 2 * r + 3) (by omega)] at hg2
  let i0 : Fin (4 * t + 2) := ⟨0, by omega⟩
  let i1 : Fin (4 * t + 2) := ⟨1, by omega⟩
  let i2 : Fin (4 * t + 2) := ⟨2 * r + 3, by omega⟩
  let i3 : Fin (4 * t + 2) := ⟨2 * r + 4, by omega⟩
  have hdisj : i0 ≠ i1 ∧ i0 ≠ i2 ∧ i0 ≠ i3 ∧ i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact fin_ne_of_val_ne (by omega) (by omega) (by omega)
  have hS : ∑ j ∈ ({i0, i1, i2, i3} : Finset (Fin (4 * t + 2))), colExcess w j =
      ∑ j : Fin (4 * t + 2), colExcess w j := by
    rw [Finset.sum_insert (by simp [hdisj.1, hdisj.2.1, hdisj.2.2.1]),
      Finset.sum_insert (by simp [hdisj.2.2.2.1, hdisj.2.2.2.2.1]),
      Finset.sum_pair hdisj.2.2.2.2.2, hg0.1, hg0.2, hg2.1, hg2.2,
      sum_colExcess_mod_two ht (isMinDomWord_mod2FamilyIIIWord ht hr b₁ b₂)]; rfl
  split_ifs with h
  · rcases h with h | h | h | h
    · rw [show i = i0 from Fin.ext h]; exact hg0.1
    · rw [show i = i1 from Fin.ext h]; exact hg0.2
    · rw [show i = i2 from Fin.ext h]; exact hg2.1
    · rw [show i = i3 from Fin.ext h]; exact hg2.2
  · refine eq_zero_of_sum_subset_eq {i0, i1, i2, i3} (colExcess w) hS ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun e ↦ h (Or.inl (congrArg Fin.val e)),
      fun e ↦ h (Or.inr (Or.inl (congrArg Fin.val e))),
      fun e ↦ h (Or.inr (Or.inr (Or.inl (congrArg Fin.val e)))),
      fun e ↦ h (Or.inr (Or.inr (Or.inr (congrArg Fin.val e))))⟩

/-- Every `mod2FamilyIIIWord t r b₁ b₂` ($t \ge 1$, $r < 2t - 1$) belongs to Family III. -/
theorem isMod2FamilyIII_mod2FamilyIIIWord {t r : ℕ} (ht : 1 ≤ t) (hr : r < 2 * t - 1)
    (b₁ b₂ : Bool) : IsMod2FamilyIII (mod2FamilyIIIWord t r b₁ b₂) := by
  refine ⟨isMinDomWord_mod2FamilyIIIWord ht hr b₁ b₂,
    mod2FamilyIIIWord_ne_D t r b₁ b₂, fun i ↦ ?_⟩
  rw [colExcess_mod2FamilyIIIWord_eq ht hr b₁ b₂ i]; split_ifs <;> decide

end FamilyIIIWord

/-! ### 2. Family III Structure, Gap Pairs, and Normal Form Bijection ($t \ge 1$) -/

section FamilyIIIStructure

@[simp]
lemma isMod2FamilyIII_wordShift_iff {t : ℕ} (k : ℕ) (w : Fin (4 * t + 2) → ColLetter) :
    IsMod2FamilyIII (wordShift k w) ↔ IsMod2FamilyIII w := by
  simp only [isMod2FamilyIII_iff, isMinDomWord_wordShift_iff, wordShift_apply,
    colExcess_wordShift]
  refine and_congr_right fun _ ↦ and_congr ?_ ?_
  · refine ⟨fun h i ↦ ?_, fun h i ↦ h (colAddNat i k)⟩
    have hi := h (colAddNat i (4 * t + 2 - k % (4 * t + 2)))
    rwa [colAddNat_add, Nat.add_comm _ k, ← colAddNat_add, colAddNat_add_cancel] at hi
  · refine ⟨fun h i ↦ ?_, fun h i ↦ h (colAddNat i k)⟩
    have hi := h (colAddNat i (4 * t + 2 - k % (4 * t + 2)))
    rwa [colAddNat_add, Nat.add_comm _ k, ← colAddNat_add, colAddNat_add_cancel] at hi

@[simp]
lemma isMod2FamilyIII_wordShiftBack_iff {t : ℕ} (p : Fin (4 * t + 2))
    (u : Fin (4 * t + 2) → ColLetter) :
    IsMod2FamilyIII (wordShiftBack p u) ↔ IsMod2FamilyIII u := by
  rw [wordShiftBack_def, isMod2FamilyIII_wordShift_iff]

/-- Any `D`-free minimum dominating word of $G_{4t+2}$ ($t \ge 1$) containing at least one
size-2 gap belongs to Family III. -/
theorem isMod2FamilyIII_of_isSize2GapAt {t : ℕ} (ht : 1 ≤ t) {w : Fin (4 * t + 2) → ColLetter}
    (hw : IsMinDomWord w) (hnoD : ∀ i, w i ≠ .D) {s : Fin (4 * t + 2)}
    (hs : IsSize2GapAt w s) : IsMod2FamilyIII w := by
  rcases mod2_family_trichotomy hw with hI | hII | hIII
  · obtain ⟨_, i, hi⟩ := hI; exact absurd hi (hnoD i)
  · exfalso
    obtain ⟨_, _, c, hc⟩ := hII
    have hsup_c : colSupply w c = 4 := by
      have h2 := two_le_colSupply_of_isDomWord hw.1 c; rw [colExcess_def] at hc; omega
    have hwt_le : ∀ j, (w j).weight ≤ 1 := fun j ↦ by
      have := hnoD j; cases h : w j <;> simp_all
    have hw_all : (w c).weight = 1 ∧ (w (colPred c)).weight = 1 ∧ (w (colSucc c)).weight = 1 := by
      have h1 := hwt_le c; have h2 := hwt_le (colPred c); have h3 := hwt_le (colSucc c)
      rw [colSupply_def] at hsup_c; omega
    have hex_p : 1 ≤ colExcess w (colPred c) := by
      rw [colExcess_def, colSupply_def, colSucc_colPred, hw_all.2.1, hw_all.1]; omega
    have hex_s : 1 ≤ colExcess w (colSucc c) := by
      rw [colExcess_def, colSupply_def, colPred_colSucc, hw_all.2.2, hw_all.1]; omega
    have hcp : c ≠ colPred c := (colPred_ne_self (by omega) c).symm
    have hcs : c ≠ colSucc c := (colSucc_ne_self (by omega) c).symm
    have hps : colPred c ≠ colSucc c := (colSucc_ne_colPred (by omega) c).symm
    have hsum : ∑ j : Fin (4 * t + 2), colExcess w j = 4 := sum_colExcess_mod_two ht hw
    have hS : ∑ j ∈ ({colPred c, c, colSucc c} : Finset (Fin (4 * t + 2))), colExcess w j =
        ∑ j : Fin (4 * t + 2), colExcess w j := by
      rw [Finset.sum_insert (by simp [hps, hcp.symm]), Finset.sum_pair hcs, hsum]
      have hsub := Finset.sum_le_sum_of_subset (f := colExcess w)
        (Finset.subset_univ ({colPred c, c, colSucc c} : Finset (Fin (4 * t + 2))))
      rw [Finset.sum_insert (by simp [hps, hcp.symm]), Finset.sum_pair hcs, hsum] at hsub; omega
    have hzero : ∀ j, j ≠ colPred c → j ≠ c → j ≠ colSucc c → colExcess w j = 0 :=
      fun j hj1 hj2 hj3 ↦ eq_zero_of_sum_subset_eq {colPred c, c, colSucc c} (colExcess w) hS
        (by simp [hj1, hj2, hj3])
    obtain ⟨hgs, hgss⟩ := (isSize2GapAt_iff_colExcess_eq_one hw.1 hnoD s).mp hs
    have hs_mem : s = colPred c ∨ s = c ∨ s = colSucc c := by
      by_contra hnot; push Not at hnot; have := hzero s hnot.1 hnot.2.1 hnot.2.2; omega
    rcases hs_mem with rfl | rfl | rfl
    · rw [colSucc_colPred, hc] at hgss; omega
    · rw [hc] at hgs; omega
    · have hss_ne1 : colSucc (colSucc c) ≠ colPred c := fun h ↦ by
        have h3 : colAddNat c 3 = c := by
          rw [show 3 = 1 + 1 + 1 by decide, ← colAddNat_add, ← colAddNat_add,
            colAddNat_one, colAddNat_one, colAddNat_one, h, colSucc_colPred]
        exact colAddNat_ne_self (by omega) (by omega) c h3
      have hss_ne2 : colSucc (colSucc c) ≠ c := by
        rw [show colSucc (colSucc c) = colAddNat c 2 by rw [colAddNat_succ, colAddNat_one]]
        exact colAddNat_ne_self (by omega) (by omega) c
      have := hzero (colSucc (colSucc c)) hss_ne1 hss_ne2 (colSucc_ne_self (by omega) (colSucc c))
      omega
  · exact hIII

private lemma exists_gap_mem_of_colExcess_eq_one {n : ℕ} {w : Fin n → ColLetter}
    (hw : IsDomWord w) (hnoD : ∀ j, w j ≠ .D) (hle : ∀ j, colExcess w j ≤ 1)
    {i : Fin n} (hi : colExcess w i = 1) :
    ∃ s : Fin n, IsSize2GapAt w s ∧ (i = s ∨ i = colSucc s) := by
  have hi_wt : (w i).weight = 1 := by
    have hneC : w i ≠ .C := fun hC ↦ by rw [colExcess_eq_zero_of_eq_C hw hnoD hC] at hi; omega
    have := hnoD i; cases h : w i <;> simp_all
  have hwt_le : ∀ j, (w j).weight ≤ 1 := fun j ↦ by
    have := hnoD j; cases h : w j <;> simp_all
  have hsum : (w (colPred i)).weight + (w (colSucc i)).weight = 1 := by
    rw [colExcess_def, colSupply_def, hi_wt] at hi; omega
  rcases Nat.eq_zero_or_pos (w (colSucc i)).weight with hs0 | hspos
  · have hp_wt : (w (colPred i)).weight = 1 := by omega
    have hp_ex : colExcess w (colPred i) = 1 := by
      have := hle (colPred i)
      rw [colExcess_def, colSupply_def, colSucc_colPred, hp_wt, hi_wt] at *; omega
    refine ⟨colPred i, (isSize2GapAt_iff_colExcess_eq_one hw hnoD (colPred i)).mpr ?_,
      Or.inr (colSucc_colPred i).symm⟩
    rw [colSucc_colPred]; exact ⟨hp_ex, hi⟩
  · have hs_wt : (w (colSucc i)).weight = 1 := by have := hwt_le (colSucc i); omega
    have hs_ex : colExcess w (colSucc i) = 1 := by
      have := hle (colSucc i)
      rw [colExcess_def, colSupply_def, colPred_colSucc, hs_wt, hi_wt] at *; omega
    exact ⟨i, (isSize2GapAt_iff_colExcess_eq_one hw hnoD i).mpr ⟨hi, hs_ex⟩, Or.inl rfl⟩

private lemma disjoint_gap_pairs_of_ne {n : ℕ} {w : Fin n → ColLetter} {s₁ s₂ : Fin n}
    (hs₁ : IsSize2GapAt w s₁) (hs₂ : IsSize2GapAt w s₂) (hne : s₁ ≠ s₂) :
    s₁ ≠ colSucc s₂ ∧ s₂ ≠ colSucc s₁ ∧ colSucc s₁ ≠ colSucc s₂ := by
  refine ⟨?_, ?_, fun h ↦ hne (colSucc_injective h)⟩
  · rintro rfl; have hC := ((isSize2GapAt_iff w s₂).mp hs₂).2.2.2
    rcases ((isSize2GapAt_iff w (colSucc s₂)).mp hs₁).2.2.1 with h | h <;>
      rw [hC] at h <;> cases h
  · rintro rfl; have hC := ((isSize2GapAt_iff w s₁).mp hs₁).2.2.2
    rcases ((isSize2GapAt_iff w (colSucc s₁)).mp hs₂).2.2.1 with h | h <;>
      rw [hC] at h <;> cases h

/-- Every Family III word ($t \ge 1$) has exactly two disjoint size-2 gaps exhausting its
four excess-`1` columns. -/
theorem isMod2FamilyIII_two_gaps_and_excess {t : ℕ} (ht : 1 ≤ t)
    {w : Fin (4 * t + 2) → ColLetter} (hw : IsMod2FamilyIII w) :
    ∃ s₁ s₂ : Fin (4 * t + 2),
      IsSize2GapAt w s₁ ∧ IsSize2GapAt w s₂ ∧
      s₁ ≠ s₂ ∧ s₁ ≠ colSucc s₂ ∧ s₂ ≠ colSucc s₁ ∧ colSucc s₁ ≠ colSucc s₂ ∧
      {s₁, colSucc s₁, s₂, colSucc s₂} = (Finset.univ.filter fun i ↦ colExcess w i = 1) ∧
      ({s₁, colSucc s₁, s₂, colSucc s₂} : Finset (Fin (4 * t + 2))).card = 4 ∧
      ∀ s, IsSize2GapAt w s ↔ s = s₁ ∨ s = s₂ := by
  obtain ⟨hw_min, hnoD, hle1⟩ := hw
  let S : Finset (Fin (4 * t + 2)) := Finset.univ.filter fun i ↦ colExcess w i = 1
  have hScard : S.card = 4 := by
    have hsum := sum_colExcess_mod_two ht hw_min
    have hsum_eq : ∑ j : Fin (4 * t + 2), (if colExcess w j = 1 then 1 else 0) =
        ∑ j : Fin (4 * t + 2), colExcess w j :=
      Finset.sum_congr rfl fun j _ ↦ by have := hle1 j; split_ifs with hj <;> omega
    rw [Finset.card_filter]; omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨s₁, hs₁, _⟩ :=
    exists_gap_mem_of_colExcess_eq_one hw_min.1 hnoD hle1 (Finset.mem_filter.mp ha).2
  have hp1_sub : ({s₁, colSucc s₁} : Finset (Fin (4 * t + 2))) ⊆ S := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases ((isSize2GapAt_iff_colExcess_eq_one hw_min.1 hnoD s₁).mp hs₁) with ⟨h1, h2⟩
    rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
  have hp1_ne : s₁ ≠ colSucc s₁ := (colSucc_ne_self (by omega) s₁).symm
  have hsdiff_ne : (S \ {s₁, colSucc s₁}).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hp1_sub, hScard,
      Finset.card_pair hp1_ne]; omega
  obtain ⟨b, hb⟩ := hsdiff_ne; rw [Finset.mem_sdiff] at hb
  obtain ⟨s₂, hs₂, hbs₂⟩ :=
    exists_gap_mem_of_colExcess_eq_one hw_min.1 hnoD hle1 (Finset.mem_filter.mp hb.1).2
  have hs12 : s₁ ≠ s₂ := by
    rintro rfl; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    rcases hbs₂ with rfl | rfl <;> [exact hb.2.1 rfl; exact hb.2.2 rfl]
  obtain ⟨h1s2, h2s1, hss⟩ := disjoint_gap_pairs_of_ne hs₁ hs₂ hs12
  have hp2_ne : s₂ ≠ colSucc s₂ := (colSucc_ne_self (by omega) s₂).symm
  let T : Finset (Fin (4 * t + 2)) := {s₁, colSucc s₁, s₂, colSucc s₂}
  have hTcard : T.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hp1_ne, hs12, h1s2]),
      Finset.card_insert_of_notMem (by simp [h2s1.symm, hss]), Finset.card_pair hp2_ne]
  have hTeq : T = S := Finset.eq_of_subset_of_card_le (fun x hx ↦ by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases ((isSize2GapAt_iff_colExcess_eq_one hw_min.1 hnoD s₁).mp hs₁) with ⟨h1, h2⟩
    rcases ((isSize2GapAt_iff_colExcess_eq_one hw_min.1 hnoD s₂).mp hs₂) with ⟨h3, h4⟩
    rcases hx with rfl | rfl | rfl | rfl <;>
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩) (by omega)
  refine ⟨s₁, s₂, hs₁, hs₂, hs12, h1s2, h2s1, hss, hTeq, hTcard, fun s ↦ ⟨fun hs ↦ ?_, ?_⟩⟩
  · have hs_mem : s ∈ T := hTeq ▸ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ((isSize2GapAt_iff_colExcess_eq_one hw_min.1 hnoD s).mp hs).1⟩
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hs_mem
    rcases hs_mem with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exfalso; have hC := ((isSize2GapAt_iff w s₁).mp hs₁).2.2.2
      rcases ((isSize2GapAt_iff w (colSucc s₁)).mp hs).2.2.1 with h | h <;>
        rw [hC] at h <;> cases h
    · exact Or.inr rfl
    · exfalso; have hC := ((isSize2GapAt_iff w s₂).mp hs₂).2.2.2
      rcases ((isSize2GapAt_iff w (colSucc s₂)).mp hs).2.2.1 with h | h <;>
        rw [hC] at h <;> cases h
  · rintro (rfl | rfl) <;> assumption

/-- Every Family III word ($t \ge 1$) has exactly `2` size-2 gaps. -/
theorem card_isSize2GapAt_eq_two_of_isMod2FamilyIII {t : ℕ} (ht : 1 ≤ t)
    {w : Fin (4 * t + 2) → ColLetter} (hw : IsMod2FamilyIII w) :
    (Finset.univ.filter fun s : Fin (4 * t + 2) ↦ IsSize2GapAt w s).card = 2 := by
  obtain ⟨s₁, s₂, _, _, hs12, _, _, _, _, _, hiff⟩ := isMod2FamilyIII_two_gaps_and_excess ht hw
  have hfilt : (Finset.univ.filter fun s : Fin (4 * t + 2) ↦ IsSize2GapAt w s) = {s₁, s₂} := by
    ext s; simp [hiff s]
  rw [hfilt, Finset.card_pair hs12]

private lemma mod2FamilyIIIWord_inj {t : ℕ} (ht : 1 ≤ t) {r₁ r₂ : Fin (2 * t - 1)}
    {b₁ b₂ b₁' b₂' : Bool}
    (h : mod2FamilyIIIWord t r₁.val b₁ b₂ = mod2FamilyIIIWord t r₂.val b₁' b₂') :
    r₁ = r₂ ∧ b₁ = b₁' ∧ b₂ = b₂' := by
  have hex1 : colExcess (mod2FamilyIIIWord t r₁.val b₁ b₂) ⟨2 * r₁.val + 3, by omega⟩ = 1 := by
    rw [colExcess_mod2FamilyIIIWord_eq ht r₁.isLt b₁ b₂]
    exact ite_eq_left_iff.mpr fun hn ↦ absurd (Or.inr (Or.inr (Or.inl rfl))) hn
  have hex : colExcess (mod2FamilyIIIWord t r₂.val b₁' b₂') ⟨2 * r₁.val + 3, by omega⟩ = 1 :=
    (congrArg (fun u ↦ colExcess u ⟨2 * r₁.val + 3, by omega⟩) h).symm.trans hex1
  rw [colExcess_mod2FamilyIIIWord_eq ht r₂.isLt b₁' b₂'] at hex
  have hr_eq : r₁ = r₂ := by
    ext
    have hmem : 2 * r₁.val + 3 = 0 ∨ 2 * r₁.val + 3 = 1 ∨ 2 * r₁.val + 3 = 2 * r₂.val + 3 ∨
        2 * r₁.val + 3 = 2 * r₂.val + 4 := by
      by_contra hn; exact absurd hex (by rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]; decide)
    rcases hmem with h0 | h0 | h0 | h0 <;> omega
  subst hr_eq
  have h1 := congrFun h ⟨1, by omega⟩
  have h2 := congrFun h ⟨2 * r₁.val + 4, by omega⟩
  rw [mod2FamilyIIIWord_one_eq, mod2FamilyIIIWord_one_eq] at h1
  rw [mod2FamilyIIIWord_second_eq r₁.isLt, mod2FamilyIIIWord_second_eq r₁.isLt] at h2
  refine ⟨rfl, ?_, ?_⟩ <;> [cases b₁ <;> cases b₁'; cases b₂ <;> cases b₂'] <;> simp_all

/-- Normal form at gap `0`: every Family III word ($t \ge 1$) with a size-2 gap at `0` equals
`mod2FamilyIIIWord t r.val b₁ b₂` for a unique `(r, b₁, b₂)`. -/
theorem eq_mod2FamilyIIIWord_of_gap_zero {t : ℕ} (ht : 1 ≤ t)
    {w : Fin (4 * t + 2) → ColLetter} (hw : IsMod2FamilyIII w)
    (hgap0 : IsSize2GapAt w ⟨0, by omega⟩) :
    ∃! x : Fin (2 * t - 1) × Bool × Bool, w = mod2FamilyIIIWord t x.1.val x.2.1 x.2.2 := by
  have hw_min := hw.1; have hnoD := hw.2.1; have hle1 := hw.2.2
  obtain ⟨s₁, s₂, hs₁, hs₂, hs12, _, _, _, hTeq, _, hgap_iff⟩ :=
    isMod2FamilyIII_two_gaps_and_excess ht hw
  have h01 : colSucc (⟨0, by omega⟩ : Fin (4 * t + 2)) = ⟨1, by omega⟩ := colSucc_mk_lt (by omega)
  obtain ⟨s, hs, hsne0, hS_eq⟩ : ∃ s : Fin (4 * t + 2), IsSize2GapAt w s ∧ s ≠ ⟨0, by omega⟩ ∧
      ({⟨0, by omega⟩, ⟨1, by omega⟩, s, colSucc s} : Finset (Fin (4 * t + 2))) =
        (Finset.univ.filter fun i ↦ colExcess w i = 1) := by
    rcases (hgap_iff ⟨0, by omega⟩).mp hgap0 with h | h
    · rw [← h, h01] at hTeq; exact ⟨s₂, hs₂, h ▸ hs12.symm, hTeq⟩
    · rw [← h, h01] at hTeq; refine ⟨s₁, hs₁, h ▸ hs12, ?_⟩
      convert hTeq using 1; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hw1_ab : w ⟨1, by omega⟩ = .A ∨ w ⟨1, by omega⟩ = .B := by
    have h := ((isSize2GapAt_iff w ⟨0, by omega⟩).mp hgap0).2.2.1; rwa [h01] at h
  have hw2_C : w ⟨2, by omega⟩ = .C := by
    have h := ((isSize2GapAt_iff w ⟨0, by omega⟩).mp hgap0).2.2.2
    rwa [h01, colSucc_mk_lt (m := 1) (by omega)] at h
  have hw0_ab : w ⟨0, by omega⟩ = .A ∨ w ⟨0, by omega⟩ = .B :=
    ((isSize2GapAt_iff w ⟨0, by omega⟩).mp hgap0).2.1
  have hlast0 : colSucc (⟨4 * t + 1, by omega⟩ : Fin (4 * t + 2)) = ⟨0, by omega⟩ := by
    ext; rw [val_colSucc]; dsimp only; rw [show 4 * t + 1 + 1 = 4 * t + 2 by omega, Nat.mod_self]
  have hnot1 : s.val ≠ 1 := fun h1 ↦ by
    have h := ((isSize2GapAt_iff w s).mp hs).2.2.1
    rw [(Fin.ext h1 : s = ⟨1, by omega⟩), colSucc_mk_lt (m := 1) (by omega), hw2_C] at h
    rcases h with h | h <;> cases h
  have hnot2 : s.val ≠ 2 := fun h2 ↦ by
    have hp := ((isSize2GapAt_iff w s).mp hs).1
    rw [(Fin.ext h2 : s = ⟨2, by omega⟩), colPred_mk_pos (by omega) (by omega)] at hp
    rcases hw1_ab with h | h <;> rw [hp] at h <;> cases h
  have hnot4t1 : s.val ≠ 4 * t + 1 := fun hlast ↦ by
    have hp := ((isSize2GapAt_iff w s).mp hs).2.2.2
    rw [(Fin.ext hlast : s = ⟨4 * t + 1, by omega⟩), hlast0, h01] at hp
    rcases hw1_ab with h | h <;> rw [hp] at h <;> cases h
  have hnot4t : s.val ≠ 4 * t := fun h4t ↦ by
    have h0' := ((isSize2GapAt_iff w s).mp hs).2.2.2
    rw [(Fin.ext h4t : s = ⟨4 * t, by omega⟩), colSucc_mk_lt (m := 4 * t) (by omega),
      hlast0] at h0'
    rcases hw0_ab with h | h <;> rw [h0'] at h <;> cases h
  have hs_ne0 : s.val ≠ 0 := fun h ↦ hsne0 (Fin.ext h)
  have hs_lo : 3 ≤ s.val := by omega
  have hs_hi : s.val ≤ 4 * t - 1 := by have := s.isLt; omega
  have hw1'_ab : (w ⟨1, by omega⟩).rowSwap = .A ∨ (w ⟨1, by omega⟩).rowSwap = .B := by
    rcases hw1_ab with h | h <;> rw [h] <;> simp
  have hw3 : w (colSucc ⟨2, by omega⟩) = (w ⟨1, by omega⟩).rowSwap := by
    have hcomp := c_forces_comp_of_isDomWord hw_min.1 hw2_C ⟨hnoD _, hnoD _⟩
    rw [colPred_mk_pos (m := 2) (by omega) (by omega)] at hcomp
    rcases hw1_ab with h | h <;> rcases hcomp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  have hmem_val : ∀ x ∈ ({⟨0, by omega⟩, ⟨1, by omega⟩, s, colSucc s} : Finset (Fin (4 * t + 2))),
      x.val = 0 ∨ x.val = 1 ∨ x.val = s.val ∨ x.val = (colSucc s).val := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  have htight1 : ∀ k : ℕ, 1 ≤ k → k ≤ s.val - 3 →
      colSupply w (colAddNat ⟨2, by omega⟩ k) = 2 := fun k hk1 hkK ↦ by
    rw [← colExcess_eq_zero_iff hw_min.1]; by_contra hne0
    have hex1 : colExcess w (colAddNat ⟨2, by omega⟩ k) = 1 := by
      have := hle1 (colAddNat ⟨2, by omega⟩ k); omega
    have hmem_filt : colAddNat ⟨2, by omega⟩ k ∈
        ({⟨0, by omega⟩, ⟨1, by omega⟩, s, colSucc s} : Finset (Fin (4 * t + 2))) := by
      rw [hS_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex1⟩
    have hv := hmem_val _ hmem_filt
    rw [colAddNat_mk_eq (p := 2 + k) (by omega) (by omega) rfl] at hv
    have hsc : (colSucc s).val = s.val + 1 := by
      rw [val_colSucc]; exact Nat.mod_eq_of_lt (by omega)
    dsimp only at hv; rw [hsc] at hv; rcases hv with h | h | h | h <;> omega
  have hchain1 := tight_chain_eq_altStep (K := s.val - 3) hw_min.1 ⟨2, by omega⟩
    (fun _ _ _ ↦ hnoD _) hw1'_ab hw2_C hw3 htight1
  have hchain1_at : ∀ m (_hm2 : 2 ≤ m) (hms : m ≤ s.val),
      w ⟨m, by omega⟩ = altStep (w ⟨1, by omega⟩).rowSwap (m - 2) := fun m hm2 hms ↦ by
    have hk := hchain1 (m - 2) (by omega)
    rwa [colAddNat_mk_eq (m := 2) (p := m) (by omega) (by omega) (by omega)] at hk
  have hs_even : (s.val - 3) % 2 = 0 := by
    have hp := ((isSize2GapAt_iff w s).mp hs).1
    rw [show colPred s = ⟨s.val - 1, by omega⟩ from by
      ext; rw [val_colPred, show s.val + (4 * t + 2) - 1 = (s.val - 1) + (4 * t + 2) by omega,
        Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)] at hp
    have hk := hchain1_at (s.val - 1) (by omega) (by omega)
    rw [hp, show s.val - 1 - 2 = s.val - 3 by omega] at hk
    exact (altStep_eq_C_iff hw1'_ab (s.val - 3)).mp hk.symm
  let r : Fin (2 * t - 1) := ⟨(s.val - 3) / 2, by omega⟩
  have hs_val : s.val = 2 * r.val + 3 := by dsimp [r]; omega
  have hs_eq : s = ⟨2 * r.val + 3, by omega⟩ := Fin.ext hs_val
  have h2r4_ab : w ⟨2 * r.val + 4, by omega⟩ = .A ∨ w ⟨2 * r.val + 4, by omega⟩ = .B := by
    have h := ((isSize2GapAt_iff w s).mp hs).2.2.1
    rwa [hs_eq, colSucc_mk_lt (m := 2 * r.val + 3) (by omega)] at h
  have h2r5_C : w ⟨2 * r.val + 5, by omega⟩ = .C := by
    have h := ((isSize2GapAt_iff w s).mp hs).2.2.2
    rwa [hs_eq, colSucc_mk_lt (m := 2 * r.val + 3) (by omega),
      colSucc_mk_lt (m := 2 * r.val + 4) (by omega)] at h
  have h2r4'_ab : (w ⟨2 * r.val + 4, by omega⟩).rowSwap = .A ∨
      (w ⟨2 * r.val + 4, by omega⟩).rowSwap = .B := by
    rcases h2r4_ab with h | h <;> rw [h] <;> simp
  have h2r6 : w (colSucc ⟨2 * r.val + 5, by omega⟩) = (w ⟨2 * r.val + 4, by omega⟩).rowSwap := by
    have hcomp := c_forces_comp_of_isDomWord hw_min.1 h2r5_C ⟨hnoD _, hnoD _⟩
    rw [colPred_mk_pos (m := 2 * r.val + 5) (by omega) (by omega)] at hcomp
    rcases h2r4_ab with h | h <;> rcases hcomp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all
  let K₂ := 4 * t + 2 - (2 * r.val + 5) - 1
  have htight2 : ∀ k : ℕ, 1 ≤ k → k ≤ K₂ →
      colSupply w (colAddNat ⟨2 * r.val + 5, by omega⟩ k) = 2 := fun k hk1 hkK ↦ by
    rw [← colExcess_eq_zero_iff hw_min.1]; by_contra hne0
    have hex1 : colExcess w (colAddNat ⟨2 * r.val + 5, by omega⟩ k) = 1 := by
      have := hle1 (colAddNat ⟨2 * r.val + 5, by omega⟩ k); omega
    have hmem_filt : colAddNat ⟨2 * r.val + 5, by omega⟩ k ∈
        ({⟨0, by omega⟩, ⟨1, by omega⟩, s, colSucc s} : Finset (Fin (4 * t + 2))) := by
      rw [hS_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex1⟩
    have hv := hmem_val _ hmem_filt
    rw [colAddNat_mk_eq (p := 2 * r.val + 5 + k) (by omega)
      (by dsimp [K₂] at hkK; omega) rfl] at hv
    have hsc : (colSucc s).val = 2 * r.val + 4 := by
      rw [val_colSucc, hs_val]; exact Nat.mod_eq_of_lt (by omega)
    dsimp only at hv; rw [hsc] at hv; rcases hv with h | h | h | h <;> omega
  have hchain2 := tight_chain_eq_altStep (K := K₂) hw_min.1 ⟨2 * r.val + 5, by omega⟩
    (fun _ _ _ ↦ hnoD _) h2r4'_ab h2r5_C h2r6 htight2
  let b₁ : Bool := decide (w ⟨1, by omega⟩ = .B)
  let b₂ : Bool := decide (w ⟨2 * r.val + 4, by omega⟩ = .B)
  have hb₁ : (if b₁ then ColLetter.B else ColLetter.A) = w ⟨1, by omega⟩ := by
    rcases hw1_ab with h | h <;> simp only [b₁, h] <;> decide
  have hb₂ : (if b₂ then ColLetter.B else ColLetter.A) = w ⟨2 * r.val + 4, by omega⟩ := by
    rcases h2r4_ab with h | h <;> simp only [b₂, h] <;> decide
  have hw_eq : w = mod2FamilyIIIWord t r.val b₁ b₂ := by
    ext j; have hj := j.isLt
    rcases eq_or_ne j.val 0 with hj0 | hjne0
    · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, mod2FamilyIIIWord_zero_eq, hb₂]
      have hk := hchain2 (K₂ + 1) le_rfl
      rw [colAddNat_mk_wrap (n := 4 * t + 2) (m := 2 * r.val + 5) (k := K₂ + 1) (p := 0)
        (by omega) (by omega) (by dsimp only [K₂]; omega)] at hk
      rwa [show K₂ + 1 = 4 * t + 2 - (2 * r.val + 5) by dsimp only [K₂]; omega] at hk
    · rcases eq_or_ne j.val 1 with hj1 | hjne1
      · rw [show j = ⟨1, by omega⟩ from Fin.ext hj1, mod2FamilyIIIWord_one_eq, hb₁]
      · rcases le_or_gt j.val (2 * r.val + 3) with hjmid | hjgt
        · rw [show j = ⟨j.val, hj⟩ from rfl,
            mod2FamilyIIIWord_mid_eq (by omega) hjmid hj, hb₁]
          exact hchain1_at j.val (by omega) (by omega)
        · rcases eq_or_ne j.val (2 * r.val + 4) with hj2r4 | hjne2r4
          · rw [show j = ⟨2 * r.val + 4, by omega⟩ from Fin.ext hj2r4,
              mod2FamilyIIIWord_second_eq r.isLt, hb₂]
          · have hk := hchain2 (j.val - (2 * r.val + 5)) (by dsimp [K₂]; omega)
            rw [colAddNat_mk_eq (by omega) hj (by omega)] at hk
            rwa [show j = ⟨j.val, hj⟩ from rfl, mod2FamilyIIIWord_tail_eq (by omega) hj, hb₂]
  refine ⟨(r, b₁, b₂), hw_eq, fun ⟨r', b₁', b₂'⟩ hw' ↦ ?_⟩
  have hinj := mod2FamilyIIIWord_inj ht (hw_eq.symm.trans hw')
  exact Prod.ext hinj.1.symm (Prod.ext hinj.2.1.symm hinj.2.2.symm)

private def extractFamilyIIIParams (t : ℕ) (ht : 1 ≤ t) (u : Fin (4 * t + 2) → ColLetter) :
    Fin (2 * t - 1) × Bool × Bool :=
  let sumGap := (Finset.univ.filter fun s : Fin (4 * t + 2) ↦ IsSize2GapAt u s).sum Fin.val
  let r : Fin (2 * t - 1) := ⟨((sumGap - 3) / 2) % (2 * t - 1), Nat.mod_lt _ (by omega)⟩
  (r, decide (u ⟨1, by omega⟩ = .B), decide (u ⟨2 * r.val + 4, by omega⟩ = .B))

private lemma extractFamilyIIIParams_spec {t : ℕ} (ht : 1 ≤ t)
    (r : Fin (2 * t - 1)) (b₁ b₂ : Bool) :
    extractFamilyIIIParams t ht (mod2FamilyIIIWord t r.val b₁ b₂) = (r, b₁, b₂) := by
  let u := mod2FamilyIIIWord t r.val b₁ b₂
  have hcard := card_isSize2GapAt_eq_two_of_isMod2FamilyIII ht
    (isMod2FamilyIII_mod2FamilyIIIWord ht r.isLt b₁ b₂)
  have hne : (⟨0, by omega⟩ : Fin (4 * t + 2)) ≠ ⟨2 * r.val + 3, by omega⟩ :=
    fin_ne_of_val_ne (by omega) (by omega) (by omega)
  have hfilt : (Finset.univ.filter fun s : Fin (4 * t + 2) ↦ IsSize2GapAt u s) =
      {⟨0, by omega⟩, ⟨2 * r.val + 3, by omega⟩} := by
    refine (Finset.eq_of_subset_of_card_le (fun s hs ↦ ?_) (by
      rw [hcard, Finset.card_pair hne])).symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        isSize2GapAt_mod2FamilyIIIWord_zero ht r.isLt b₁ b₂⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        isSize2GapAt_mod2FamilyIIIWord_second ht r.isLt b₁ b₂⟩
  have hsum : (Finset.univ.filter fun s : Fin (4 * t + 2) ↦ IsSize2GapAt u s).sum Fin.val =
      2 * r.val + 3 := by rw [hfilt, Finset.sum_pair hne]; dsimp; omega
  have hr_eq : (extractFamilyIIIParams t ht u).1 = r := by
    ext; dsimp only [extractFamilyIIIParams]
    rw [hsum, show (2 * r.val + 3 - 3) / 2 = r.val by omega, Nat.mod_eq_of_lt r.isLt]
  refine Prod.ext hr_eq (Prod.ext ?_ ?_)
  · dsimp only [extractFamilyIIIParams]; rw [mod2FamilyIIIWord_one_eq]; cases b₁ <;> rfl
  · change decide (u ⟨2 * (extractFamilyIIIParams t ht u).1.val + 4, _⟩ = .B) = b₂
    have hidx : (⟨2 * (extractFamilyIIIParams t ht u).1.val + 4, by omega⟩ :
        Fin (4 * t + 2)) = ⟨2 * r.val + 4, by omega⟩ := Fin.ext (by simp [hr_eq])
    have hu2 : u ⟨2 * r.val + 4, by omega⟩ = if b₂ then .B else .A :=
      mod2FamilyIIIWord_second_eq r.isLt b₁ b₂
    rw [hidx]; cases b₂ <;> simp [hu2]

/-- Marked-gap normal form bijection for Family III ($t \ge 1$). -/
def mod2FamilyIIIMarkedEquiv (t : ℕ) (ht : 1 ≤ t) :
    {p : {w : Fin (4 * t + 2) → ColLetter // IsMod2FamilyIII w} × Fin (4 * t + 2) //
      IsSize2GapAt p.1.1 p.2} ≃ Fin (4 * t + 2) × Fin (2 * t - 1) × Bool × Bool where
  toFun p := (p.1.2, extractFamilyIIIParams t ht (wordShift p.1.2.val p.1.1.1))
  invFun q :=
    ⟨(⟨wordShiftBack q.1 (mod2FamilyIIIWord t q.2.1.val q.2.2.1 q.2.2.2),
        (isMod2FamilyIII_wordShiftBack_iff q.1 _).mpr
          (isMod2FamilyIII_mod2FamilyIIIWord ht q.2.1.isLt q.2.2.1 q.2.2.2)⟩, q.1),
      by
        dsimp only
        rw [wordShiftBack_def, isSize2GapAt_wordShift_iff, colAddNat_self_sub]
        exact isSize2GapAt_mod2FamilyIIIWord_zero ht q.2.1.isLt q.2.2.1 q.2.2.2⟩
  left_inv p := by
    have hu_iii := (isMod2FamilyIII_wordShift_iff p.1.2.val p.1.1.1).mpr p.1.1.2
    have hu_gap : IsSize2GapAt (wordShift p.1.2.val p.1.1.1) ⟨0, by omega⟩ := by
      rw [isSize2GapAt_wordShift_iff, colAddNat_mk_eq (p := p.1.2.val) (by omega) p.1.2.isLt
        (zero_add _), Fin.eta]
      exact p.2
    obtain ⟨x, hx, _⟩ := eq_mod2FamilyIIIWord_of_gap_zero ht hu_iii hu_gap
    have hextract : extractFamilyIIIParams t ht (wordShift p.1.2.val p.1.1.1) = x := by
      rw [hx]; exact extractFamilyIIIParams_spec ht x.1 x.2.1 x.2.2
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) rfl)
    dsimp only; rw [hextract, ← hx]
    exact (wordShiftBack_eq_iff p.1.2 _ p.1.1.1).mpr rfl
  right_inv q := by
    rcases q with ⟨s, r, b₁, b₂⟩; dsimp only
    have hshift : wordShift s.val (wordShiftBack s (mod2FamilyIIIWord t r.val b₁ b₂)) =
        mod2FamilyIIIWord t r.val b₁ b₂ :=
      ((wordShiftBack_eq_iff s _ _).mp rfl).symm
    rw [hshift, extractFamilyIIIParams_spec ht r b₁ b₂]

@[simp]
lemma coe_mod2FamilyIIIMarkedEquiv_symm_apply (t : ℕ) (ht : 1 ≤ t)
    (q : Fin (4 * t + 2) × Fin (2 * t - 1) × Bool × Bool) :
    ((mod2FamilyIIIMarkedEquiv t ht).symm q).1.1.1 =
      wordShiftBack q.1 (mod2FamilyIIIWord t q.2.1.val q.2.2.1 q.2.2.2) := by rfl

@[simp]
lemma mod2FamilyIIIMarkedEquiv_symm_apply_snd (t : ℕ) (ht : 1 ≤ t)
    (q : Fin (4 * t + 2) × Fin (2 * t - 1) × Bool × Bool) :
    ((mod2FamilyIIIMarkedEquiv t ht).symm q).1.2 = q.1 := by rfl

/-- Backward-shift characterization of Family III ($t \ge 1$). -/
theorem isMod2FamilyIII_iff_exists_wordShiftBack {t : ℕ} (ht : 1 ≤ t)
    (w : Fin (4 * t + 2) → ColLetter) :
    IsMod2FamilyIII w ↔ ∃ (s : Fin (4 * t + 2)) (r : Fin (2 * t - 1)) (b₁ b₂ : Bool),
      w = wordShiftBack s (mod2FamilyIIIWord t r.val b₁ b₂) := by
  refine ⟨fun hw ↦ ?_, ?_⟩
  · obtain ⟨s, _, hs, _⟩ := isMod2FamilyIII_two_gaps_and_excess ht hw
    have hu_iii := (isMod2FamilyIII_wordShift_iff s.val w).mpr hw
    have hu_gap : IsSize2GapAt (wordShift s.val w) ⟨0, by omega⟩ := by
      rw [isSize2GapAt_wordShift_iff, colAddNat_mk_eq (p := s.val) (by omega) s.isLt
        (zero_add _), Fin.eta]
      exact hs
    obtain ⟨⟨r, b₁, b₂⟩, h, _⟩ := eq_mod2FamilyIIIWord_of_gap_zero ht hu_iii hu_gap
    exact ⟨s, r, b₁, b₂, ((wordShiftBack_eq_iff s _ w).mpr h.symm).symm⟩
  · rintro ⟨s, r, b₁, b₂, rfl⟩
    rw [isMod2FamilyIII_wordShiftBack_iff]
    exact isMod2FamilyIII_mod2FamilyIIIWord ht r.isLt b₁ b₂

/-- Cyclic-shift characterization of Family III ($t \ge 1$). -/
theorem isMod2FamilyIII_iff_exists_wordShift {t : ℕ} (ht : 1 ≤ t)
    (w : Fin (4 * t + 2) → ColLetter) :
    IsMod2FamilyIII w ↔ ∃ (p : Fin (4 * t + 2)) (r : Fin (2 * t - 1)) (b₁ b₂ : Bool),
      w = wordShift p.val (mod2FamilyIIIWord t r.val b₁ b₂) := by
  rw [isMod2FamilyIII_iff_exists_wordShiftBack ht w]
  constructor
  · rintro ⟨s, r, b₁, b₂, rfl⟩
    refine ⟨⟨(4 * t + 2 - s.val) % (4 * t + 2), Nat.mod_lt _ (by omega)⟩, r, b₁, b₂, ?_⟩
    ext i; simp only [wordShiftBack_apply, wordShift_apply]; congr 1; ext
    rw [val_colAddNat, val_colAddNat, Nat.add_mod_mod]
  · rintro ⟨p, r, b₁, b₂, rfl⟩
    refine ⟨⟨(4 * t + 2 - p.val) % (4 * t + 2), Nat.mod_lt _ (by omega)⟩, r, b₁, b₂, ?_⟩
    ext i; simp only [wordShiftBack_apply, wordShift_apply]; congr 1; ext
    have hp := p.isLt
    rcases Nat.eq_zero_or_pos p.val with h0 | hpos
    · simp [val_colAddNat, h0, Nat.mod_eq_of_lt i.isLt]
    · rw [val_colAddNat, val_colAddNat,
        Nat.mod_eq_of_lt (by omega : 4 * t + 2 - p.val < 4 * t + 2),
        show 4 * t + 2 - (4 * t + 2 - p.val) = p.val by omega]

noncomputable instance instDecidablePredIsMod2FamilyIII {t : ℕ} :
    DecidablePred (@IsMod2FamilyIII t) := fun w ↦
  decidable_of_iff' _ (isMod2FamilyIII_iff w)

/-- Exact cardinality of Family III for $G_{4t+2}$ ($t \ge 1$): $(4t + 2)(4t - 2)$. -/
theorem card_isMod2FamilyIII {t : ℕ} (ht : 1 ≤ t) :
    Fintype.card {w : Fin (4 * t + 2) → ColLetter // IsMod2FamilyIII w} =
      (4 * t + 2) * (4 * t - 2) := by
  let Sig := Σ w : {w : Fin (4 * t + 2) → ColLetter // IsMod2FamilyIII w},
    {s : Fin (4 * t + 2) // IsSize2GapAt w.1 s}
  have e₁ : Sig ≃ {p : {w : Fin (4 * t + 2) → ColLetter // IsMod2FamilyIII w} ×
      Fin (4 * t + 2) // IsSize2GapAt p.1.1 p.2} :=
    { toFun := fun ⟨w, s, hs⟩ ↦ ⟨(w, s), hs⟩, invFun := fun ⟨⟨w, s⟩, hs⟩ ↦ ⟨w, ⟨s, hs⟩⟩,
      left_inv := fun ⟨_, _, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hcard_rhs : Fintype.card Sig = (4 * t + 2) * ((2 * t - 1) * 4) := by
    rw [Fintype.card_congr (e₁.trans (mod2FamilyIIIMarkedEquiv t ht)), Fintype.card_prod,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
  have hcard_lhs : Fintype.card Sig =
      2 * Fintype.card {w : Fin (4 * t + 2) → ColLetter // IsMod2FamilyIII w} := by
    simp [Sig, Fintype.card_sigma, Fintype.card_subtype,
      fun w : {w : Fin (4 * t + 2) → ColLetter // IsMod2FamilyIII w} ↦
        card_isSize2GapAt_eq_two_of_isMod2FamilyIII ht w.2, mul_comm]
  have h2 : 2 * ((4 * t + 2) * (4 * t - 2)) = (4 * t + 2) * ((2 * t - 1) * 4) := by
    rw [show 4 * t - 2 = 2 * (2 * t - 1) by omega]; ring
  omega

end FamilyIIIStructure

/-! ### 3. Section 3.4 Counterexamples ($t \ge 2$, $n = 4t + 2 \ge 10$) -/

section Section34Counterexamples

/-- **Counterexample 1 to Lemma `lem:mod2-two-gap`** (`0_Main.tex:511-514`): for every $t \ge 2$,
`mod2FamilyIIWord t false false` is a `D`-free minimum dominating word with zero size-2 gaps. -/
theorem mod2_two_gap_counterexample {t : ℕ} (ht : 2 ≤ t) :
    IsMinDomWord (mod2FamilyIIWord t false false) ∧
      (∀ i, mod2FamilyIIWord t false false i ≠ .D) ∧
      (∀ s, ¬ IsSize2GapAt (mod2FamilyIIWord t false false) s) := by
  refine ⟨isMinDomWord_mod2FamilyIIWord ht false false, mod2FamilyIIWord_ne_D t false false,
    fun s hs ↦ isMod2FamilyII_disjoint_III _ ⟨isMod2FamilyII_mod2FamilyIIWord ht false false,
      isMod2FamilyIII_of_isSize2GapAt (by omega)
        (isMinDomWord_mod2FamilyIIWord ht false false) (mod2FamilyIIWord_ne_D t false false) hs⟩⟩

private lemma mod2FamilyIIIWord_gaps {t r : ℕ} (ht : 1 ≤ t) (hr : r < 2 * t - 1)
    (b₁ b₂ : Bool) {s : Fin (4 * t + 2)} (hs : IsSize2GapAt (mod2FamilyIIIWord t r b₁ b₂) s) :
    s = ⟨0, by omega⟩ ∨ s = ⟨2 * r + 3, by omega⟩ := by
  obtain ⟨h1, h2⟩ := (isSize2GapAt_iff_colExcess_eq_one (isDomWord_mod2FamilyIIIWord ht hr b₁ b₂)
    (mod2FamilyIIIWord_ne_D t r b₁ b₂) s).mp hs
  rw [colExcess_mod2FamilyIIIWord_eq ht hr b₁ b₂] at h1 h2
  have hmem : ∀ {i : Fin (4 * t + 2)},
      (if i.val = 0 ∨ i.val = 1 ∨ i.val = 2 * r + 3 ∨ i.val = 2 * r + 4 then 1 else 0) = 1 →
      i.val = 0 ∨ i.val = 1 ∨ i.val = 2 * r + 3 ∨ i.val = 2 * r + 4 := fun h ↦ by
    split_ifs at h with hm; exact hm
  rcases hmem h1 with h0 | h1v | h3 | h4
  · exact Or.inl (Fin.ext h0)
  · have hsucc : (colSucc s).val = 2 := by
      rw [val_colSucc, h1v]; exact Nat.mod_eq_of_lt (by omega)
    rcases hmem h2 with h | h | h | h <;> omega
  · exact Or.inr (Fin.ext h3)
  · have hsucc : (colSucc s).val = 2 * r + 5 := by
      rw [val_colSucc, h4]; exact Nat.mod_eq_of_lt (by omega)
    rcases hmem h2 with h | h | h | h <;> omega

/-- **Counterexample 2 to Lemma `lem:mod2-gap-mono`** (`0_Main.tex:530-537`): for every $t \ge 2$,
`mod2FamilyIIIWord t 0 false false` is a `D`-free minimum dominating word with a mixed size-2 gap
and no monochromatic size-2 gaps. -/
theorem mod2_gap_mono_counterexample {t : ℕ} (ht : 2 ≤ t) :
    IsMinDomWord (mod2FamilyIIIWord t 0 false false) ∧
      (∀ i, mod2FamilyIIIWord t 0 false false i ≠ .D) ∧
      (∃ s, IsMixedSize2GapAt (mod2FamilyIIIWord t 0 false false) s) ∧
      (∀ s, ¬ IsMonoSize2GapAt (mod2FamilyIIIWord t 0 false false) s) := by
  have hm : (4 * t - 3) % 4 = 1 := by omega
  have hne01 : mod2FamilyIIIWord t 0 false false ⟨0, by omega⟩ ≠
      mod2FamilyIIIWord t 0 false false ⟨1, by omega⟩ := by
    rw [mod2FamilyIIIWord_zero_eq, mod2FamilyIIIWord_one_eq,
      show 4 * t + 2 - (2 * 0 + 5) = 4 * t - 3 by omega]; simp [altStep, hm]
  have hne34 : mod2FamilyIIIWord t 0 false false ⟨3, by omega⟩ ≠
      mod2FamilyIIIWord t 0 false false ⟨4, by omega⟩ := by
    rw [mod2FamilyIIIWord_mid_eq (m := 3) (by omega) (by omega) (by omega),
      mod2FamilyIIIWord_second_eq (by omega)]; simp [altStep]
  refine ⟨isMinDomWord_mod2FamilyIIIWord (by omega) (by omega) false false,
    mod2FamilyIIIWord_ne_D t 0 false false,
    ⟨⟨0, by omega⟩, (isMixedSize2GapAt_iff_ne _ _).mpr ⟨isSize2GapAt_mod2FamilyIIIWord_zero
      (by omega) (by omega) false false, by rwa [colSucc_mk_lt (m := 0) (by omega)]⟩⟩,
    fun s hs ↦ ?_⟩
  obtain ⟨hgap, heq⟩ := (isMonoSize2GapAt_iff_eq _ s).mp hs
  rcases mod2FamilyIIIWord_gaps (by omega) (by omega) false false hgap with rfl | rfl
  · rw [colSucc_mk_lt (m := 0) (by omega)] at heq; exact hne01 heq
  · rw [colSucc_mk_lt (m := 3) (by omega)] at heq; exact hne34 heq

/-- Definition `def:backbone` (`0_Main.tex:570-573`): a contiguous subword of length `4 * t`
starting at `j` equals `(C A C B)^t` up to global row-swap `A ↔ B`. -/
def IsBackboneInterval {t : ℕ} (w : Fin (4 * t + 2) → ColLetter) (j : Fin (4 * t + 2)) : Prop :=
  ∃ b : Bool, ∀ k : ℕ, k < 4 * t →
    w (colAddNat j k) =
      match k % 4 with
      | 0 => .C | 1 => if b then .B else .A | 2 => .C | _ => if b then .A else .B

lemma isBackboneInterval_iff {t : ℕ} (w : Fin (4 * t + 2) → ColLetter) (j : Fin (4 * t + 2)) :
    IsBackboneInterval w j ↔
      ∃ b : Bool, ∀ k : ℕ, k < 4 * t →
        w (colAddNat j k) =
          match k % 4 with
          | 0 => .C | 1 => if b then .B else .A | 2 => .C | _ => if b then .A else .B :=
  Iff.rfl

/-- **Counterexample 3 to Lemma `lem:mod2-backbone`** (`0_Main.tex:575-578`): for every $t \ge 2$,
`mod2FamilyIIIWord t 0 false true` has only monochromatic size-2 gaps (`C A A C` at `0` and
`C B B C` at `3`), yet cutting immediately after either gap fails to yield a backbone interval. -/
theorem mod2_backbone_counterexample {t : ℕ} (ht : 2 ≤ t) :
    IsMinDomWord (mod2FamilyIIIWord t 0 false true) ∧
      (∀ i, mod2FamilyIIIWord t 0 false true i ≠ .D) ∧
      (∃ s, IsMonoSize2GapAt (mod2FamilyIIIWord t 0 false true) s) ∧
      (∀ s, IsSize2GapAt (mod2FamilyIIIWord t 0 false true) s →
        IsMonoSize2GapAt (mod2FamilyIIIWord t 0 false true) s) ∧
      (∀ s, IsSize2GapAt (mod2FamilyIIIWord t 0 false true) s →
        ¬ IsBackboneInterval (mod2FamilyIIIWord t 0 false true) (colAddNat s 2) ∧
        ¬ IsBackboneInterval (mod2FamilyIIIWord t 0 false true) (colAddNat s 3)) := by
  let w := mod2FamilyIIIWord t 0 false true
  have hm : (4 * t - 3) % 4 = 1 := by omega
  have hmono0 : IsMonoSize2GapAt w ⟨0, by omega⟩ := by
    rw [isMonoSize2GapAt_iff_eq, colSucc_mk_lt (m := 0) (by omega)]
    refine ⟨isSize2GapAt_mod2FamilyIIIWord_zero (by omega) (by omega) false true, ?_⟩
    dsimp only [w]; rw [mod2FamilyIIIWord_zero_eq, mod2FamilyIIIWord_one_eq,
      show 4 * t + 2 - (2 * 0 + 5) = 4 * t - 3 by omega]; simp [altStep, hm]
  have hmono3 : IsMonoSize2GapAt w ⟨3, by omega⟩ := by
    rw [isMonoSize2GapAt_iff_eq, colSucc_mk_lt (m := 3) (by omega)]
    refine ⟨isSize2GapAt_mod2FamilyIIIWord_second (by omega) (by omega) false true, ?_⟩
    dsimp only [w]; rw [mod2FamilyIIIWord_mid_eq (m := 3) (by omega) (by omega) (by omega),
      mod2FamilyIIIWord_second_eq (by omega)]; simp [altStep]
  refine ⟨isMinDomWord_mod2FamilyIIIWord (by omega) (by omega) false true,
    mod2FamilyIIIWord_ne_D t 0 false true, ⟨⟨0, by omega⟩, hmono0⟩, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rcases mod2FamilyIIIWord_gaps (by omega) (by omega) false true hs with rfl | rfl
    exacts [hmono0, hmono3]
  · rcases mod2FamilyIIIWord_gaps (by omega) (by omega) false true hs with rfl | rfl
    · refine ⟨(fun ⟨b, hb⟩ ↦ by
        have h := hb 2 (by omega)
        rw [colAddNat_add, colAddNat_mk_eq (p := 4) (by omega) (by omega) rfl,
          mod2FamilyIIIWord_second_eq (by omega)] at h; cases h), (fun ⟨b, hb⟩ ↦ by
        have h := hb 0 (by omega)
        rw [colAddNat_add, colAddNat_mk_eq (p := 3) (by omega) (by omega) rfl,
          mod2FamilyIIIWord_mid_eq (m := 3) (by omega) (by omega) (by omega)] at h; cases h)⟩
    · refine ⟨(fun ⟨b, hb⟩ ↦ by
        have h := hb (4 * t - 2) (by omega)
        rw [colAddNat_add, colAddNat_mk_wrap (p := 1) (by omega) (by omega) (by omega),
          show (4 * t - 2) % 4 = 2 by omega, mod2FamilyIIIWord_one_eq] at h; cases h),
        (fun ⟨b, hb⟩ ↦ by
        have h := hb 0 (by omega)
        rw [colAddNat_add, colAddNat_mk_eq (p := 6) (by omega) (by omega) rfl,
          mod2FamilyIIIWord_tail_eq (m := 6) (by omega) (by omega)] at h; cases h)⟩

/-- The half-period symmetric Family III word `mod2FamilyIIIWord t (t - 1) false false` of
length `4 * t + 2` with nontrivial stabilizer `{0, 2 * t + 1}`. -/
def halfPeriodMod2Word (t : ℕ) : Fin (4 * t + 2) → ColLetter :=
  mod2FamilyIIIWord t (t - 1) false false

lemma halfPeriodMod2Word_def (t : ℕ) :
    halfPeriodMod2Word t = mod2FamilyIIIWord t (t - 1) false false := by rfl

@[simp]
lemma halfPeriodMod2Word_apply (t : ℕ) (i : Fin (4 * t + 2)) :
    halfPeriodMod2Word t i = mod2FamilyIIIWord t (t - 1) false false i := by rfl

private lemma halfPeriodMod2Word_shift {t : ℕ} (ht : 2 ≤ t) :
    wordShift (2 * t + 1) (halfPeriodMod2Word t) = halfPeriodMod2Word t := by
  ext i; rw [wordShift_apply, halfPeriodMod2Word_apply, halfPeriodMod2Word_apply]
  have hi := i.isLt
  have hlen : 4 * t + 2 - (2 * (t - 1) + 5) = 2 * t - 1 := by omega
  have h2t2_eq : (⟨2 * t + 2, by omega⟩ : Fin (4 * t + 2)) = ⟨2 * (t - 1) + 4, by omega⟩ :=
    Fin.ext (show 2 * t + 2 = 2 * (t - 1) + 4 by omega)
  rcases eq_or_ne i.val 0 with h0 | hne0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext h0,
      colAddNat_mk_eq (p := 2 * t + 1) (by omega) (by omega) (zero_add _),
      mod2FamilyIIIWord_zero_eq, hlen,
      mod2FamilyIIIWord_mid_eq (m := 2 * t + 1) (by omega) (by omega) (by omega),
      show 2 * t + 1 - 2 = 2 * t - 1 by omega]
  · rcases eq_or_ne i.val 1 with h1 | hne1
    · rw [show i = ⟨1, by omega⟩ from Fin.ext h1,
        colAddNat_mk_eq (p := 2 * t + 2) (by omega) (by omega) (by omega),
        mod2FamilyIIIWord_one_eq, h2t2_eq, mod2FamilyIIIWord_second_eq (by omega)]
    · rcases le_or_gt i.val (2 * t) with hmid | hge
      · rw [show i = ⟨i.val, hi⟩ from rfl,
          colAddNat_mk_eq (p := i.val + (2 * t + 1)) hi (by omega) rfl,
          mod2FamilyIIIWord_tail_eq (by omega) (by omega),
          mod2FamilyIIIWord_mid_eq (by omega) (by omega) hi,
          show i.val + (2 * t + 1) - (2 * (t - 1) + 5) = i.val - 2 by omega]
      · rcases eq_or_ne i.val (2 * t + 1) with h2t1 | hne2t1
        · rw [show i = ⟨2 * t + 1, by omega⟩ from Fin.ext h2t1,
            colAddNat_mk_wrap (n := 4 * t + 2) (m := 2 * t + 1) (k := 2 * t + 1) (p := 0)
              (by omega) (by omega) (by omega), mod2FamilyIIIWord_zero_eq, hlen,
            mod2FamilyIIIWord_mid_eq (m := 2 * t + 1) (by omega) (by omega) (by omega),
            show 2 * t + 1 - 2 = 2 * t - 1 by omega]
        · rcases eq_or_ne i.val (2 * t + 2) with h2t2 | hne2t2
          · rw [show i = ⟨2 * t + 2, by omega⟩ from Fin.ext h2t2,
              colAddNat_mk_wrap (n := 4 * t + 2) (m := 2 * t + 2) (k := 2 * t + 1) (p := 1)
                (by omega) (by omega) (by omega),
              mod2FamilyIIIWord_one_eq, h2t2_eq, mod2FamilyIIIWord_second_eq (by omega)]
          · rw [show i = ⟨i.val, hi⟩ from rfl,
              colAddNat_mk_wrap (p := i.val - (2 * t + 1)) hi (by omega) (by omega),
              mod2FamilyIIIWord_mid_eq (by omega) (by omega) (by omega),
              mod2FamilyIIIWord_tail_eq (by omega) hi,
              show i.val - (2 * t + 1) - 2 = i.val - (2 * (t - 1) + 5) by omega]

/-- **Counterexample 4 to Lemma `lem:trivial-stab`** (`0_Main.tex:614-616`): for every $t \ge 2$,
`halfPeriodMod2Word t` is a `D`-free minimum dominating word invariant under a nontrivial cyclic
shift by `2 * t + 1`. -/
theorem trivial_stab_counterexample {t : ℕ} (ht : 2 ≤ t) :
    IsMinDomWord (halfPeriodMod2Word t) ∧
      (∀ i, halfPeriodMod2Word t i ≠ .D) ∧
      wordShift (2 * t + 1) (halfPeriodMod2Word t) = halfPeriodMod2Word t ∧
      (2 * t + 1) % (4 * t + 2) ≠ 0 := by
  refine ⟨isMinDomWord_mod2FamilyIIIWord (by omega) (by omega) false false,
    mod2FamilyIIIWord_ne_D t (t - 1) false false, halfPeriodMod2Word_shift ht, ?_⟩
  rw [Nat.mod_eq_of_lt (by omega)]; omega

/-- Predicate defining the anchored monochromatic set $\mathcal{A}_n$ (`0_Main.tex:611`): `D`-free
minimum dominating words of length `4 * t + 2` with a monochromatic size-2 gap ending at `0`,
i.e., `(w_{-4}, w_{-3}, w_{-2}, w_{-1}) = (C, ε, ε, C)`. -/
def IsAnchoredMonoWord {t : ℕ} (w : Fin (4 * t + 2) → ColLetter) : Prop :=
  IsMinDomWord w ∧ (∀ i, w i ≠ .D) ∧ IsMonoSize2GapAt w ⟨4 * t - 1, by omega⟩

lemma isAnchoredMonoWord_iff {t : ℕ} (w : Fin (4 * t + 2) → ColLetter) :
    IsAnchoredMonoWord w ↔
      IsMinDomWord w ∧ (∀ i, w i ≠ .D) ∧ IsMonoSize2GapAt w ⟨4 * t - 1, by omega⟩ :=
  Iff.rfl

noncomputable instance instDecidablePredIsAnchoredMonoWord {t : ℕ} :
    DecidablePred (@IsAnchoredMonoWord t) := fun w ↦
  let _ : Decidable (IsMonoSize2GapAt w ⟨4 * t - 1, by omega⟩) :=
    decidable_of_iff' _ (isMonoSize2GapAt_iff w ⟨4 * t - 1, by omega⟩)
  decidable_of_iff' _ (isAnchoredMonoWord_iff w)

/-- The cyclic rotation orbit `{wordShift k w | k : Fin n}` of a word `w`. -/
def rotationOrbit {n : ℕ} (w : Fin n → ColLetter) : Finset (Fin n → ColLetter) :=
  Finset.univ.image fun k : Fin n ↦ wordShift k.val w

lemma rotationOrbit_def {n : ℕ} (w : Fin n → ColLetter) :
    rotationOrbit w = Finset.univ.image fun k : Fin n ↦ wordShift k.val w := by rfl

@[simp]
lemma mem_rotationOrbit {n : ℕ} (w u : Fin n → ColLetter) :
    u ∈ rotationOrbit w ↔ ∃ k : Fin n, wordShift k.val w = u := by
  simp [rotationOrbit_def]

/-- **Counterexample 5 to Lemma `lem:orbit-anchor`** (`0_Main.tex:645-651`): for every $t \ge 2$,
the rotation orbit of `halfPeriodMod2Word t` has cardinality `2 * t + 1` (not `4 * t + 2`) and
contains `if Even t then 1 else 0` ($\le 1$, never `2`) anchored monochromatic words. -/
theorem orbit_anchor_counterexample {t : ℕ} (ht : 2 ≤ t) :
    (rotationOrbit (halfPeriodMod2Word t)).card = 2 * t + 1 ∧
      (rotationOrbit (halfPeriodMod2Word t)).card ≠ 4 * t + 2 ∧
      ((rotationOrbit (halfPeriodMod2Word t)).filter fun u ↦ IsAnchoredMonoWord u).card =
        (if Even t then 1 else 0) ∧
      ((rotationOrbit (halfPeriodMod2Word t)).filter fun u ↦ IsAnchoredMonoWord u).card ≤ 1 ∧
      ((rotationOrbit (halfPeriodMod2Word t)).filter fun u ↦ IsAnchoredMonoWord u).card ≠ 2 := by
  let w := halfPeriodMod2Word t
  have hshift : wordShift (2 * t + 1) w = w := halfPeriodMod2Word_shift ht
  have himg : rotationOrbit w = (Finset.univ : Finset (Fin (2 * t + 1))).image
      fun k ↦ wordShift k.val w := by
    ext u; simp only [mem_rotationOrbit, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      rcases lt_or_ge k.val (2 * t + 1) with hlt | hge
      · exact ⟨⟨k.val, hlt⟩, rfl⟩
      · refine ⟨⟨k.val - (2 * t + 1), by omega⟩, ?_⟩
        dsimp only; conv_lhs => rw [← hshift]
        rw [wordShift_add, show 2 * t + 1 + (k.val - (2 * t + 1)) = k.val by omega]
    · rintro ⟨k, rfl⟩; exact ⟨⟨k.val, by omega⟩, rfl⟩
  have hinj : Function.Injective (fun k : Fin (2 * t + 1) ↦ wordShift k.val w) := by
    intro k₁ k₂ heq; wlog hle : k₂.val ≤ k₁.val generalizing k₁ k₂
    · exact (this heq.symm (by omega)).symm
    have hd : wordShift (k₁.val - k₂.val) w = w := by
      have h1 := congrArg (wordShift (4 * t + 2 - k₂.val)) heq
      rw [wordShift_add, wordShift_add] at h1
      have he1 : wordShift (k₁.val + (4 * t + 2 - k₂.val)) w = wordShift (k₁.val - k₂.val) w := by
        ext i; simp only [wordShift_apply]; congr 1; ext; rw [val_colAddNat, val_colAddNat]
        rw [show i.val + (k₁.val + (4 * t + 2 - k₂.val)) =
            (i.val + (k₁.val - k₂.val)) + (4 * t + 2) by omega, Nat.add_mod_right]
      have he2 : wordShift (k₂.val + (4 * t + 2 - k₂.val)) w = w := by
        ext i; simp only [wordShift_apply]; congr 1; ext; rw [val_colAddNat]
        rw [show i.val + (k₂.val + (4 * t + 2 - k₂.val)) = i.val + (4 * t + 2) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      rwa [he1, he2] at h1
    have hgap_d : IsSize2GapAt w ⟨k₁.val - k₂.val, by omega⟩ := by
      have h0 : IsSize2GapAt (wordShift (k₁.val - k₂.val) w) ⟨0, by omega⟩ := by
        rw [hd]; exact isSize2GapAt_mod2FamilyIIIWord_zero (r := t - 1) (by omega) (by omega)
          false false
      rwa [isSize2GapAt_wordShift_iff,
        colAddNat_mk_eq (p := k₁.val - k₂.val) (by omega) (by omega) (zero_add _)] at h0
    rcases mod2FamilyIIIWord_gaps (r := t - 1) (by omega) (by omega) false false hgap_d with
      h0 | hmid
    · have hv := congrArg Fin.val h0; dsimp only at hv; ext; omega
    · have hv := congrArg Fin.val hmid; dsimp only at hv; omega
  have hcard : (rotationOrbit w).card = 2 * t + 1 := by
    rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hmono_iff : IsAnchoredMonoWord (wordShift 3 w) ↔ Even t := by
    rw [isAnchoredMonoWord_iff, isMonoSize2GapAt_wordShift_iff,
      colAddNat_mk_wrap (p := 0) (by omega) (by omega) (by omega), isMonoSize2GapAt_iff_eq,
      colSucc_mk_lt (m := 0) (by omega)]
    have h01 : w ⟨0, by omega⟩ = w ⟨1, by omega⟩ ↔ Even t := by
      dsimp only [w]; rw [halfPeriodMod2Word_apply, halfPeriodMod2Word_apply,
        mod2FamilyIIIWord_zero_eq, mod2FamilyIIIWord_one_eq,
        show 4 * t + 2 - (2 * (t - 1) + 5) = 2 * t - 1 by omega]
      have hrem : (2 * t - 1) % 4 = 1 ∨ (2 * t - 1) % 4 = 3 := by omega
      rcases hrem with hm | hm <;> rw [Nat.even_iff] <;> simp [altStep, hm] <;> omega
    exact ⟨fun h ↦ h01.mp h.2.2.2, fun hev ↦ ⟨(isMinDomWord_wordShift_iff 3 w).mpr
      (isMinDomWord_mod2FamilyIIIWord (by omega) (by omega) false false),
      fun i ↦ mod2FamilyIIIWord_ne_D t (t - 1) false false _,
      isSize2GapAt_mod2FamilyIIIWord_zero (by omega) (by omega) false false, h01.mpr hev⟩⟩
  have h_only3 : ∀ k : Fin (4 * t + 2), IsAnchoredMonoWord (wordShift k.val w) →
      wordShift k.val w = wordShift 3 w := fun k hu ↦ by
    have hgap := ((isMonoSize2GapAt_iff_eq _ _).mp hu.2.2).1
    rw [isSize2GapAt_wordShift_iff] at hgap
    have hk_eq : ∀ {p : ℕ} (hp : p < 4 * t + 2),
        colAddNat (⟨4 * t - 1, by omega⟩ : Fin (4 * t + 2)) k.val = ⟨p, hp⟩ →
        k.val = p + 3 ∨ k.val + (4 * t + 2) = p + 3 := fun hp hcol ↦ by
      have hv := congrArg Fin.val hcol; rw [val_colAddNat] at hv; dsimp only at hv
      rcases lt_or_ge k.val 3 with hlt | hge
      · rw [Nat.mod_eq_of_lt (by omega)] at hv; exact Or.inr (by omega)
      · have hk_lt := k.isLt
        rw [show 4 * t - 1 + k.val = (k.val - 3) + (4 * t + 2) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv
        exact Or.inl (by omega)
    rcases mod2FamilyIIIWord_gaps (r := t - 1) (by omega) (by omega) false false hgap with
      h0 | hmid
    · rcases hk_eq (by omega) h0 with hk3 | hlt
      · rw [hk3]
      · omega
    · rcases hk_eq (by omega) hmid with hk_val | hlt
      · rw [show k.val = (2 * t + 1) + 3 by omega, ← wordShift_add, hshift]
      · omega
  have hfilt : ((rotationOrbit w).filter fun u ↦ IsAnchoredMonoWord u) =
      if Even t then {wordShift 3 w} else ∅ := by
    ext u; simp only [Finset.mem_filter, mem_rotationOrbit]
    split_ifs with hev
    · simp only [Finset.mem_singleton]
      exact ⟨by rintro ⟨⟨k, hk⟩, hu⟩; subst hk; exact h_only3 k hu,
        fun h ↦ by subst h; exact ⟨⟨⟨3, by omega⟩, rfl⟩, hmono_iff.mpr hev⟩⟩
    · simp only [Finset.notMem_empty, iff_false, not_and]
      rintro ⟨k, hk⟩ hu; subst hk; exact hev (hmono_iff.mp (h_only3 k hu ▸ hu))
  have hfc : ((rotationOrbit w).filter fun u ↦ IsAnchoredMonoWord u).card =
      if Even t then 1 else 0 := by rw [hfilt]; split_ifs <;> simp
  exact ⟨hcard, by rw [hcard]; omega, hfc,
    by rw [hfc]; split_ifs <;> omega, by rw [hfc]; split_ifs <;> omega⟩

private lemma altStep_gap0_mono_iff {t r : ℕ} (ht : 1 ≤ t) (hr : r < 2 * t - 1) (b₁ b₂ : Bool) :
    altStep (if b₂ then ColLetter.B else ColLetter.A).rowSwap (4 * t + 2 - (2 * r + 5)) =
      (if b₁ then .B else .A) ↔ b₂ = xor b₁ (decide (Even r)) := by
  rw [show 4 * t + 2 - (2 * r + 5) = 4 * t - (2 * r + 3) by omega]
  have hrem : (4 * t - (2 * r + 3)) % 4 = 1 ∨ (4 * t - (2 * r + 3)) % 4 = 3 := by omega
  rcases hrem with hm | hm
  · have hev : Even r := by rw [Nat.even_iff]; omega
    cases b₁ <;> cases b₂ <;> simp [altStep, hm, hev]
  · have hodd : ¬ Even r := by rw [Nat.even_iff]; omega
    cases b₁ <;> cases b₂ <;> simp [altStep, hm, hodd]

/-- Explicit bijection between anchored monochromatic words $\mathcal{A}_{4t+2}$ and
`Fin (2 * t - 1) × Bool` ($t \ge 1$). -/
def anchoredMonoEquiv (t : ℕ) (ht : 1 ≤ t) :
    {w : Fin (4 * t + 2) → ColLetter // IsAnchoredMonoWord w} ≃ Fin (2 * t - 1) × Bool where
  toFun w := let p := extractFamilyIIIParams t ht (wordShift (4 * t - 1) w.1); (p.1, p.2.1)
  invFun q :=
    let s₀ : Fin (4 * t + 2) := ⟨4 * t - 1, by omega⟩
    let b₂ : Bool := xor q.2 (decide (Even q.1.val))
    ⟨wordShiftBack s₀ (mod2FamilyIIIWord t q.1.val q.2 b₂), by
      rcases q with ⟨r, b₁⟩
      refine ⟨(isMinDomWord_wordShiftBack_iff s₀ _).mpr
        (isMinDomWord_mod2FamilyIIIWord ht r.isLt b₁ b₂),
        fun i ↦ mod2FamilyIIIWord_ne_D t r.val b₁ b₂ _, ?_⟩
      rw [wordShiftBack_def, isMonoSize2GapAt_wordShift_iff, colAddNat_self_sub,
        isMonoSize2GapAt_iff_eq, colSucc_mk_lt (m := 0) (by omega)]
      refine ⟨isSize2GapAt_mod2FamilyIIIWord_zero ht r.isLt b₁ b₂, ?_⟩
      rw [mod2FamilyIIIWord_zero_eq, mod2FamilyIIIWord_one_eq]
      exact (altStep_gap0_mono_iff ht r.isLt b₁ b₂).mpr rfl⟩
  left_inv w := by
    let s₀ : Fin (4 * t + 2) := ⟨4 * t - 1, by omega⟩
    obtain ⟨hw_min, hnoD, hmono⟩ := w.2
    have hgap := ((isMonoSize2GapAt_iff_eq _ _).mp hmono).1
    have hu_iii := (isMod2FamilyIII_wordShift_iff s₀.val w.1).mpr
      (isMod2FamilyIII_of_isSize2GapAt ht hw_min hnoD hgap)
    have hmk : colAddNat ⟨0, by omega⟩ s₀.val = s₀ :=
      colAddNat_mk_eq (p := 4 * t - 1) (by omega) (by omega) (zero_add _)
    have hu_gap : IsSize2GapAt (wordShift s₀.val w.1) ⟨0, by omega⟩ := by
      rw [isSize2GapAt_wordShift_iff, hmk]; exact hgap
    obtain ⟨⟨r, b₁, b₂⟩, hu_eq, _⟩ := eq_mod2FamilyIIIWord_of_gap_zero ht hu_iii hu_gap
    have hextract : extractFamilyIIIParams t ht (wordShift s₀.val w.1) = (r, b₁, b₂) := by
      rw [hu_eq]; exact extractFamilyIIIParams_spec ht r b₁ b₂
    have hu_mono : IsMonoSize2GapAt (mod2FamilyIIIWord t r.val b₁ b₂) ⟨0, by omega⟩ := by
      rw [← hu_eq, isMonoSize2GapAt_wordShift_iff, hmk]; exact hmono
    have heq01 := ((isMonoSize2GapAt_iff_eq _ _).mp hu_mono).2
    rw [colSucc_mk_lt (m := 0) (by omega), mod2FamilyIIIWord_zero_eq,
      mod2FamilyIIIWord_one_eq] at heq01
    have hb₂_eq : xor b₁ (decide (Even r.val)) = b₂ :=
      ((altStep_gap0_mono_iff ht r.isLt b₁ b₂).mp heq01).symm
    refine Subtype.ext ?_; dsimp only
    change wordShiftBack s₀ (mod2FamilyIIIWord t (extractFamilyIIIParams t ht
      (wordShift s₀.val w.1)).1 (extractFamilyIIIParams t ht (wordShift s₀.val w.1)).2.1
      (xor (extractFamilyIIIParams t ht (wordShift s₀.val w.1)).2.1
        (decide (Even (extractFamilyIIIParams t ht (wordShift s₀.val w.1)).1.val)))) = w.1
    rw [hextract, hb₂_eq, ← hu_eq]; exact (wordShiftBack_eq_iff s₀ _ w.1).mpr rfl
  right_inv q := by
    let s₀ : Fin (4 * t + 2) := ⟨4 * t - 1, by omega⟩
    have hshift : wordShift s₀.val
        (wordShiftBack s₀ (mod2FamilyIIIWord t q.1.val q.2 (xor q.2 (decide (Even q.1.val))))) =
        mod2FamilyIIIWord t q.1.val q.2 (xor q.2 (decide (Even q.1.val))) :=
      ((wordShiftBack_eq_iff s₀ _ _).mp rfl).symm
    dsimp only
    change let p := extractFamilyIIIParams t ht (wordShift s₀.val (wordShiftBack s₀
      (mod2FamilyIIIWord t q.1.val q.2 (xor q.2 (decide (Even q.1.val)))))); (p.1, p.2.1) = q
    rw [hshift, extractFamilyIIIParams_spec ht q.1 q.2 _]

/-- **Counterexample 6 to $|\mathcal{A}_n| = 2(n + 2)$** (`0_Main.tex:698`): for every $t \ge 2$,
the exact number of anchored monochromatic words is `4 * t - 2`, not `2 * ((4 * t + 2) + 2)`. -/
theorem anchor_count_counterexample {t : ℕ} (ht : 2 ≤ t) :
    Fintype.card {w : Fin (4 * t + 2) → ColLetter // IsAnchoredMonoWord w} = 4 * t - 2 ∧
      Fintype.card {w : Fin (4 * t + 2) → ColLetter // IsAnchoredMonoWord w} ≠
        2 * ((4 * t + 2) + 2) := by
  have hcard : Fintype.card {w : Fin (4 * t + 2) → ColLetter // IsAnchoredMonoWord w} =
      4 * t - 2 := by
    rw [Fintype.card_congr (anchoredMonoEquiv t (by omega)), Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]; omega
  exact ⟨hcard, by omega⟩

end Section34Counterexamples

end Papers.arxiv_2601_03488
