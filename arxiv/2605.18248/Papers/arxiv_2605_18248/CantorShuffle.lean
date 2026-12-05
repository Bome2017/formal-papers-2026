module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Rabinovich, "Decidability of MSO
   Reparameterization over Countable Chains", arXiv:2605.18248,
   https://arxiv.org/abs/2605.18248. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_18248.Defs
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Log
import Mathlib.Basic.Countable.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Cantor's Back-and-Forth Theorem and Dense Shuffles of Countable Chains

This module develops the order-theoretic foundation for Läuchli–Leonard / Shelah decidability of
MSO over countable labelled chains:

1. Cantor's back-and-forth isomorphism theorem for countable densely colored linear orders without
   endpoints (`cantor_back_and_forth`).
2. A concrete dense `m`-coloring of `ℚ` (`denseRatColor`) and the canonical shuffle chain
   `Chain.shuffle`.
3. The dense-subinterval coloring lemma (`exists_dense_subinterval`) used in the Shelah
   condensation argument.

## Main definitions

- `Papers.arxiv_2605_18248.IsDenselyColored`: a nonempty linear order without endpoints in which
  every color appears densely in every nonempty open interval.
- `Papers.arxiv_2605_18248.denseRatColor`: explicit dense `m`-coloring of `ℚ` (`m ≥ 1`).
- `Papers.arxiv_2605_18248.Chain.shuffle`: dense shuffle of `m` chains along `ℚ`.

## Main results

- `Papers.arxiv_2605_18248.cantor_back_and_forth`: any two countable densely `ι`-colored linear
  orders without endpoints are color-preservingly order-isomorphic.
- `Papers.arxiv_2605_18248.isDenselyColored_denseRatColor`: `denseRatColor` is densely colored.
- `Papers.arxiv_2605_18248.shuffle_equiv_of_denselyColored`: every densely colored generalized
  sum is chain-isomorphic to `Chain.shuffle`.
- `Papers.arxiv_2605_18248.exists_dense_subinterval`: every finite coloring of a dense linear
  order admits a nonempty open subinterval in which every appearing color is dense.

## References

- H. Läuchli and J. Leonard, *On the elementary theory of linear order*, Fundamenta Mathematicae
  59 (1966), 109–116.
- S. Shelah, *The monadic theory of order*, Annals of Mathematics 102(3) (1975), 379–419.
- A. Rabinovich, *Decidability of MSO Reparameterization over Countable Chains*,
  arXiv:2605.18248 (2026).
-/

public section

namespace Papers.arxiv_2605_18248

/-! ### Cantor's Back-and-Forth Theorem for Colored Linear Orders -/

/-- A linear order `α` with coloring `c : α → ι` is *densely colored (without endpoints)* if `α` is
nonempty, has no minimum or maximum element, and every color `i : ι` appears strictly between any
two elements `a < b`. -/
def IsDenselyColored {α ι : Type*} [LinearOrder α] (c : α → ι) : Prop :=
  Nonempty α ∧ NoMinOrder α ∧ NoMaxOrder α ∧
    ∀ i : ι, ∀ a b : α, a < b → ∃ x : α, a < x ∧ x < b ∧ c x = i

theorem isDenselyColored_iff {α ι : Type*} [LinearOrder α] {c : α → ι} :
    IsDenselyColored c ↔
      Nonempty α ∧ NoMinOrder α ∧ NoMaxOrder α ∧
        ∀ i : ι, ∀ a b : α, a < b → ∃ x : α, a < x ∧ x < b ∧ c x = i := by
  simp [IsDenselyColored]

/-- `ℚ` is countable. -/
theorem countable_rat : Countable ℚ :=
  Function.Injective.countable (f := fun q : ℚ => (q.num, q.den)) fun a b h => by
    have h1 : a.num = b.num := congrArg Prod.fst h
    have h2 : a.den = b.den := congrArg Prod.snd h
    exact Rat.ext h1 h2

private theorem isDenselyColored_exists_lt {α ι : Type*} [LinearOrder α] {c : α → ι}
    (h : IsDenselyColored c) (i : ι) (b : α) : ∃ x : α, x < b ∧ c x = i := by
  have _ : NoMinOrder α := h.2.1
  obtain ⟨a, hab⟩ := exists_lt b
  obtain ⟨x, _, hxb, hcx⟩ := h.2.2.2 i a b hab
  exact ⟨x, hxb, hcx⟩

private theorem isDenselyColored_exists_gt {α ι : Type*} [LinearOrder α] {c : α → ι}
    (h : IsDenselyColored c) (i : ι) (a : α) : ∃ x : α, a < x ∧ c x = i := by
  have _ : NoMaxOrder α := h.2.2.1
  obtain ⟨b, hab⟩ := exists_gt a
  obtain ⟨x, hax, _, hcx⟩ := h.2.2.2 i a b hab
  exact ⟨x, hax, hcx⟩

private theorem isDenselyColored_exists {α ι : Type*} [LinearOrder α] {c : α → ι}
    (h : IsDenselyColored c) (i : ι) : ∃ x : α, c x = i := by
  obtain ⟨a⟩ := h.1
  obtain ⟨x, _, hcx⟩ := isDenselyColored_exists_gt h i a
  exact ⟨x, hcx⟩

/-- A finite list of pairs `L : List (α × β)` is a finite partial color-preserving order
isomorphism. -/
private def IsPartialIso {α β ι : Type*} [LinearOrder α] [LinearOrder β]
    (cα : α → ι) (cβ : β → ι) (L : List (α × β)) : Prop :=
  (∀ p ∈ L, cβ p.2 = cα p.1) ∧
    (∀ p ∈ L, ∀ q ∈ L, (p.1 < q.1 ↔ p.2 < q.2) ∧ (p.1 = q.1 ↔ p.2 = q.2))

private theorem isPartialIso_swap {α β ι : Type*} [LinearOrder α] [LinearOrder β]
    {cα : α → ι} {cβ : β → ι} {L : List (α × β)} (hL : IsPartialIso cα cβ L) :
    IsPartialIso cβ cα (L.map Prod.swap) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rw [List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact (hL.1 q hq).symm
  · intro p hp q hq
    rw [List.mem_map] at hp hq
    obtain ⟨p', hp', rfl⟩ := hp
    obtain ⟨q', hq', rfl⟩ := hq
    have h := hL.2 p' hp' q' hq'
    exact ⟨h.1.symm, h.2.symm⟩

/-- One-step left extension of a finite partial colored order isomorphism. -/
private theorem isPartialIso_extend_left {α β ι : Type*} [LinearOrder α] [LinearOrder β]
    {cα : α → ι} {cβ : β → ι} (hβ : IsDenselyColored cβ)
    {L : List (α × β)} (hL : IsPartialIso cα cβ L) (a : α) :
    ∃ L' : List (α × β), IsPartialIso cα cβ L' ∧ (∀ p ∈ L, p ∈ L') ∧ ∃ b : β, (a, b) ∈ L' := by
  classical
  by_cases hex : ∃ p ∈ L, p.1 = a
  · obtain ⟨p, hpL, rfl⟩ := hex
    exact ⟨L, hL, fun _ h => h, p.2, hpL⟩
  · push Not at hex
    let Slt : Finset (α × β) := L.toFinset.filter (fun p => p.1 < a)
    let Sgt : Finset (α × β) := L.toFinset.filter (fun p => a < p.1)
    have hMem : ∀ p ∈ L, p ∈ Slt ∨ p ∈ Sgt := by
      intro p hp
      rcases lt_trichotomy p.1 a with hlt | heq | hgt
      · exact Or.inl (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp, hlt⟩)
      · exact (hex p hp heq).elim
      · exact Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hp, hgt⟩)
    have hbExists : ∃ b : β, cβ b = cα a ∧
        (∀ p ∈ Slt, p.2 < b) ∧ (∀ q ∈ Sgt, b < q.2) := by
      by_cases hlt : Slt.Nonempty
      · let bMax : β := (Slt.image Prod.snd).max' (hlt.image Prod.snd)
        have hbMaxMem : ∃ p ∈ Slt, p.2 = bMax := Finset.mem_image.mp (Finset.max'_mem _ _)
        obtain ⟨pMax, hpMax, hpMaxEq⟩ := hbMaxMem
        have hpMaxL : pMax ∈ L := List.mem_toFinset.mp (Finset.mem_filter.mp hpMax).1
        have hpMaxLt : pMax.1 < a := (Finset.mem_filter.mp hpMax).2
        by_cases hgt : Sgt.Nonempty
        · let bMin : β := (Sgt.image Prod.snd).min' (hgt.image Prod.snd)
          obtain ⟨qMin, hqMin, hqMinEq⟩ :=
            Finset.mem_image.mp (Finset.min'_mem (Sgt.image Prod.snd) (hgt.image Prod.snd))
          have hqMinL : qMin ∈ L := List.mem_toFinset.mp (Finset.mem_filter.mp hqMin).1
          have hqMinGt : a < qMin.1 := (Finset.mem_filter.mp hqMin).2
          have hltB : bMax < bMin := by
            rw [← hpMaxEq]
            dsimp only [bMin]
            rw [← hqMinEq]
            exact (hL.2 pMax hpMaxL qMin hqMinL).1.mp (lt_trans hpMaxLt hqMinGt)
          obtain ⟨b, hb1, hb2, hcb⟩ := hβ.2.2.2 (cα a) bMax bMin hltB
          refine ⟨b, hcb, fun p hp => ?_, fun q hq => ?_⟩
          · exact lt_of_le_of_lt (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp)) hb1
          · exact lt_of_lt_of_le hb2 (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hq))
        · rw [Finset.not_nonempty_iff_eq_empty] at hgt
          obtain ⟨b, hb1, hcb⟩ := isDenselyColored_exists_gt hβ (cα a) bMax
          refine ⟨b, hcb, fun p hp => ?_, fun q hq => by simp [hgt] at hq⟩
          exact lt_of_le_of_lt (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp)) hb1
      · rw [Finset.not_nonempty_iff_eq_empty] at hlt
        by_cases hgt : Sgt.Nonempty
        · let bMin : β := (Sgt.image Prod.snd).min' (hgt.image Prod.snd)
          obtain ⟨b, hb2, hcb⟩ := isDenselyColored_exists_lt hβ (cα a) bMin
          refine ⟨b, hcb, fun p hp => by simp [hlt] at hp, fun q hq => ?_⟩
          exact lt_of_lt_of_le hb2 (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hq))
        · rw [Finset.not_nonempty_iff_eq_empty] at hgt
          obtain ⟨b, hcb⟩ := isDenselyColored_exists hβ (cα a)
          exact ⟨b, hcb, fun p hp => by simp [hlt] at hp, fun q hq => by simp [hgt] at hq⟩
    obtain ⟨b, hcb, hbLt, hbGt⟩ := hbExists
    refine ⟨(a, b) :: L, ?_, fun p hp => List.mem_cons_of_mem _ hp, b, List.mem_cons_self⟩
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hpL
      · exact hcb
      · exact hL.1 p hpL
    · intro p hp q hq
      rcases List.mem_cons.mp hp with rfl | hpL <;> rcases List.mem_cons.mp hq with rfl | hqL
      · exact ⟨⟨fun h => (lt_irrefl a h).elim, fun h => (lt_irrefl b h).elim⟩,
          ⟨fun _ => rfl, fun _ => rfl⟩⟩
      · rcases hMem q hqL with hqSlt | hqSgt
        · have h1 : q.1 < a := (Finset.mem_filter.mp hqSlt).2
          have h2 : q.2 < b := hbLt q hqSlt
          exact ⟨⟨fun h => (not_lt_of_gt h1 h).elim, fun h => (not_lt_of_gt h2 h).elim⟩,
            ⟨fun h => (ne_of_gt h1 h).elim, fun h => (ne_of_gt h2 h).elim⟩⟩
        · have h1 : a < q.1 := (Finset.mem_filter.mp hqSgt).2
          have h2 : b < q.2 := hbGt q hqSgt
          exact ⟨⟨fun _ => h2, fun _ => h1⟩,
            ⟨fun h => (ne_of_lt h1 h).elim, fun h => (ne_of_lt h2 h).elim⟩⟩
      · rcases hMem p hpL with hpSlt | hpSgt
        · have h1 : p.1 < a := (Finset.mem_filter.mp hpSlt).2
          have h2 : p.2 < b := hbLt p hpSlt
          exact ⟨⟨fun _ => h2, fun _ => h1⟩,
            ⟨fun h => (ne_of_lt h1 h).elim, fun h => (ne_of_lt h2 h).elim⟩⟩
        · have h1 : a < p.1 := (Finset.mem_filter.mp hpSgt).2
          have h2 : b < p.2 := hbGt p hpSgt
          exact ⟨⟨fun h => (not_lt_of_gt h1 h).elim, fun h => (not_lt_of_gt h2 h).elim⟩,
            ⟨fun h => (ne_of_gt h1 h).elim, fun h => (ne_of_gt h2 h).elim⟩⟩
      · exact hL.2 p hpL q hqL

/-- One-step right extension of a finite partial colored order isomorphism. -/
private theorem isPartialIso_extend_right {α β ι : Type*} [LinearOrder α] [LinearOrder β]
    {cα : α → ι} {cβ : β → ι} (hα : IsDenselyColored cα)
    {L : List (α × β)} (hL : IsPartialIso cα cβ L) (b : β) :
    ∃ L' : List (α × β), IsPartialIso cα cβ L' ∧ (∀ p ∈ L, p ∈ L') ∧ ∃ a : α, (a, b) ∈ L' := by
  obtain ⟨L', hL', hSub, a, ha⟩ := isPartialIso_extend_left hα (isPartialIso_swap hL) b
  refine ⟨L'.map Prod.swap, ?_, ?_, a, ?_⟩
  · have hEq : (L'.map Prod.swap).map Prod.swap = L' := by
      rw [List.map_map]
      simp [Function.comp_def]
    exact isPartialIso_swap hL'
  · intro p hp
    rw [List.mem_map]
    exact ⟨p.swap, hSub p.swap (List.mem_map_of_mem hp), Prod.swap_swap p⟩
  · rw [List.mem_map]
    exact ⟨(b, a), ha, rfl⟩

/-- Cantor's back-and-forth theorem for countable densely colored linear orders without endpoints.
-/
theorem cantor_back_and_forth {α β ι : Type*} [LinearOrder α] [LinearOrder β]
    [Countable α] [Countable β] {cα : α → ι} {cβ : β → ι}
    (hα : IsDenselyColored cα) (hβ : IsDenselyColored cβ) :
    ∃ e : α ≃o β, ∀ x : α, cβ (e x) = cα x := by
  classical
  have _ : Nonempty α := hα.1
  have _ : Nonempty β := hβ.1
  obtain ⟨eα, heα⟩ := exists_surjective_nat α
  obtain ⟨eβ, heβ⟩ := exists_surjective_nat β
  let step : ℕ → { L : List (α × β) // IsPartialIso cα cβ L } :=
    Nat.rec (motive := fun _ => { L : List (α × β) // IsPartialIso cα cβ L })
      ⟨[], And.intro (fun _ h => nomatch h) (fun _ h _ _ => nomatch h)⟩
      (fun n prev =>
        let h1 := isPartialIso_extend_left hβ prev.2 (eα n)
        let h2 := isPartialIso_extend_right hα (Classical.choose_spec h1).1 (eβ n)
        ⟨Classical.choose h2, (Classical.choose_spec h2).1⟩)
  have hStepSub : ∀ n, ∀ p ∈ (step n).1, p ∈ (step (n + 1)).1 := by
    intro n p hp
    dsimp only [step]
    set h1 := isPartialIso_extend_left hβ (step n).2 (eα n)
    set h2 := isPartialIso_extend_right hα (Classical.choose_spec h1).1 (eβ n)
    exact (Classical.choose_spec h2).2.1 p ((Classical.choose_spec h1).2.1 p hp)
  have hMono : ∀ {m n}, m ≤ n → ∀ p ∈ (step m).1, p ∈ (step n).1 := by
    intro m n hmn
    induction hmn with
    | refl => intro _ hp; exact hp
    | step _ ih => intro p hp; exact hStepSub _ p (ih p hp)
  have hLeftCov : ∀ a : α, ∃ n b, (a, b) ∈ (step n).1 := by
    intro a
    obtain ⟨k, rfl⟩ := heα a
    refine ⟨k + 1, ?_⟩
    dsimp only [step]
    set h1 := isPartialIso_extend_left hβ (step k).2 (eα k)
    obtain ⟨b, hb⟩ := (Classical.choose_spec h1).2.2
    set h2 := isPartialIso_extend_right hα (Classical.choose_spec h1).1 (eβ k)
    exact ⟨b, (Classical.choose_spec h2).2.1 (eα k, b) hb⟩
  have hRightCov : ∀ b : β, ∃ n a, (a, b) ∈ (step n).1 := by
    intro b
    obtain ⟨k, rfl⟩ := heβ b
    refine ⟨k + 1, ?_⟩
    dsimp only [step]
    set h1 := isPartialIso_extend_left hβ (step k).2 (eα k)
    set h2 := isPartialIso_extend_right hα (Classical.choose_spec h1).1 (eβ k)
    exact (Classical.choose_spec h2).2.2
  have hPairIn : ∀ {n₁ n₂ p q}, p ∈ (step n₁).1 → q ∈ (step n₂).1 →
      (p.1 < q.1 ↔ p.2 < q.2) ∧ (p.1 = q.1 ↔ p.2 = q.2) := by
    intro n₁ n₂ p q hp hq
    exact (step (max n₁ n₂)).2.2 p (hMono (le_max_left _ _) p hp) q
      (hMono (le_max_right _ _) q hq)
  let toF : α → β := fun a => Classical.choose (Classical.choose_spec (hLeftCov a))
  have hToFMem : ∀ a : α, ∃ n, (a, toF a) ∈ (step n).1 := fun a =>
    ⟨Classical.choose (hLeftCov a), Classical.choose_spec (Classical.choose_spec (hLeftCov a))⟩
  let invF : β → α := fun b => Classical.choose (Classical.choose_spec (hRightCov b))
  have hInvFMem : ∀ b : β, ∃ n, (invF b, b) ∈ (step n).1 := fun b =>
    ⟨Classical.choose (hRightCov b), Classical.choose_spec (Classical.choose_spec (hRightCov b))⟩
  refine ⟨
    { toFun := toF
      invFun := invF
      left_inv := fun a => by
        obtain ⟨n₁, h₁⟩ := hToFMem a
        obtain ⟨n₂, h₂⟩ := hInvFMem (toF a)
        exact (hPairIn h₂ h₁).2.mpr rfl
      right_inv := fun b => by
        obtain ⟨n₁, h₁⟩ := hInvFMem b
        obtain ⟨n₂, h₂⟩ := hToFMem (invF b)
        exact (hPairIn h₂ h₁).2.mp rfl
      map_rel_iff' := by
        intro a₁ a₂
        obtain ⟨n₁, h₁⟩ := hToFMem a₁
        obtain ⟨n₂, h₂⟩ := hToFMem a₂
        have h := hPairIn h₁ h₂
        change toF a₁ ≤ toF a₂ ↔ a₁ ≤ a₂
        rw [le_iff_lt_or_eq, le_iff_lt_or_eq, h.1, h.2] },
    fun a => by
      obtain ⟨n, hn⟩ := hToFMem a
      exact (step n).2.1 (a, toF a) hn⟩

/-! ### Explicit Dense `m`-Coloring of `ℚ` and Canonical Shuffle Chain -/

/-- Explicit dense `m`-coloring of `ℚ` (`m ≥ 1`): color `q : ℚ` by `(Nat.log 2 q.den) % m`. -/
def denseRatColor {m : ℕ} (hm : 0 < m) (q : ℚ) : Fin m :=
  ⟨(Nat.log 2 q.den) % m, Nat.mod_lt _ hm⟩

/-- `denseRatColor hm` is densely colored without endpoints on `ℚ`. -/
theorem isDenselyColored_denseRatColor {m : ℕ} (hm : 0 < m) :
    IsDenselyColored (denseRatColor hm) := by
  refine ⟨⟨0⟩, inferInstance, inferInstance, ?_⟩
  intro i a b hab
  have hdPos : (0 : ℚ) < b - a := sub_pos.mpr hab
  have h2dPos : (0 : ℚ) < 2 / (b - a) := div_pos (by norm_num) hdPos
  let K : ℕ := (⌊2 / (b - a)⌋ + 1).toNat
  have hK : 2 / (b - a) < (K : ℚ) := by
    have hfl : (0 : ℤ) ≤ ⌊2 / (b - a)⌋ := Int.floor_nonneg.mpr (le_of_lt h2dPos)
    have hcast : (K : ℚ) = (⌊2 / (b - a)⌋ : ℚ) + 1 := by
      have hnonneg : (0 : ℤ) ≤ ⌊2 / (b - a)⌋ + 1 := by omega
      have h1 : ((K : ℕ) : ℤ) = ⌊2 / (b - a)⌋ + 1 := Int.toNat_of_nonneg hnonneg
      exact_mod_cast h1
    rw [hcast]
    exact Int.lt_floor_add_one (2 / (b - a))
  let n : ℕ := m * K + i.1
  have hKlen : K ≤ n := by
    have h1 : K ≤ m * K := Nat.le_mul_of_pos_left K hm
    omega
  have h2K : (K : ℚ) < (2 ^ n : ℚ) := by
    have hNat : K < 2 ^ n := lt_of_le_of_lt hKlen Nat.lt_two_pow_self
    exact_mod_cast hNat
  have hPowPos : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
  have hGap : (2 : ℚ) < (2 ^ n : ℚ) * (b - a) := by
    have h1 : 2 / (b - a) < (2 ^ n : ℚ) := lt_trans hK h2K
    exact (div_lt_iff₀ hdPos).mp h1
  let z₀ : ℤ := ⌊(2 ^ n : ℚ) * a⌋ + 1
  have hz₀Gt : (2 ^ n : ℚ) * a < (z₀ : ℚ) := by
    push_cast [z₀]
    exact Int.lt_floor_add_one _
  have hz₀Le : (z₀ : ℚ) ≤ (2 ^ n : ℚ) * a + 1 := by
    push_cast [z₀]
    linarith [Int.floor_le ((2 ^ n : ℚ) * a)]
  let z : ℤ := if z₀ % 2 = 0 then z₀ + 1 else z₀
  have hzGt : (2 ^ n : ℚ) * a < (z : ℚ) := by
    dsimp only [z]
    split_ifs
    · push_cast; linarith
    · exact hz₀Gt
  have hzLt : (z : ℚ) < (2 ^ n : ℚ) * b := by
    dsimp only [z]
    split_ifs
    · push_cast; linarith
    · linarith
  have hzOdd : z % 2 = 1 := by
    dsimp only [z]
    split_ifs with he
    · omega
    · omega
  have hCoprime : Nat.Coprime z.natAbs (2 ^ n) := by
    have h2Odd : Nat.Coprime z.natAbs 2 := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have h1 : Nat.gcd z.natAbs 2 ∣ 2 := Nat.gcd_dvd_right _ _
      have h2 : Nat.gcd z.natAbs 2 ∣ z.natAbs := Nat.gcd_dvd_left _ _
      have hle : Nat.gcd z.natAbs 2 ≤ 2 := Nat.le_of_dvd (by omega) h1
      have hpos : 0 < Nat.gcd z.natAbs 2 := Nat.gcd_pos_of_pos_right _ (by omega)
      have hne2 : Nat.gcd z.natAbs 2 ≠ 2 := fun h => by
        rw [h] at h2
        omega
      omega
    exact h2Odd.pow_right n
  let q : ℚ := { num := z, den := 2 ^ n, den_nz := by positivity, reduced := hCoprime }
  have hqVal : q = (z : ℚ) / (2 ^ n : ℚ) := by
    have hnd := Rat.num_div_den q
    simpa [q] using hnd.symm
  have hqDen : q.den = 2 ^ n := rfl
  refine ⟨q, ?_, ?_, ?_⟩
  · rw [hqVal, lt_div_iff₀ hPowPos]
    linarith
  · rw [hqVal, div_lt_iff₀ hPowPos]
    linarith
  · ext
    simp only [denseRatColor, hqDen, Nat.log_pow (by omega : 1 < 2) n]
    have hi : i.1 < m := i.2
    simp [n, Nat.add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt hi]

/-- Canonical dense shuffle of a nonempty family `F : Fin m → Chain.{0} k` along `ℚ`. -/
@[expose]
def Chain.shuffle {k m : ℕ} (hm : 0 < m) (F : Fin m → Chain.{0} k) : Chain.{0} k :=
  Chain.sigmaSum (fun q : ℚ => F (denseRatColor hm q))

/-- Every countable densely colored generalized sum is chain-isomorphic to `Chain.shuffle`. -/
theorem shuffle_equiv_of_denselyColored {k m : ℕ} (hm : 0 < m) (F : Fin m → Chain.{0} k)
    {ι : Type} [LinearOrder ι] [Countable ι] {c : ι → Fin m} (hc : IsDenselyColored c) :
    Nonempty (ChainEquiv (Chain.sigmaSum (fun i : ι => F (c i))) (Chain.shuffle hm F)) := by
  have _ : Countable ℚ :=
    Function.Injective.countable (f := fun q : ℚ => (q.num, q.den))
      (fun a b h => Rat.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)
  obtain ⟨e, he⟩ := cantor_back_and_forth (β := ℚ) hc (isDenselyColored_denseRatColor hm)
  refine ⟨Chain.sigmaSumCongr e fun i => ?_⟩
  rw [he i]
  exact ChainEquiv.refl _

/-! ### Dense-Subinterval Coloring Lemma -/

/-- Any finite coloring of a dense linear order admits a nonempty open subinterval
`(a', b') ⊆ (a, b)` in which every color appearing in `(a', b')` appears densely throughout
`(a', b')`. -/
theorem exists_dense_subinterval {α ι : Type*} [LinearOrder α]
    (c : α → ι) (hdense : ∀ x y : α, x < y → ∃ z : α, x < z ∧ z < y) :
    ∀ (N : ℕ) (S : Finset ι) (a b : α), a < b → S.card ≤ N →
      (∀ z : α, a < z → z < b → c z ∈ S) →
      ∃ a' b' : α, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧
        ∀ i : ι, (∃ z : α, a' < z ∧ z < b' ∧ c z = i) →
          ∀ x y : α, a' ≤ x → x < y → y ≤ b' → ∃ z : α, x < z ∧ z < y ∧ c z = i
  | 0, S, a, b, hab, hcard, hcov => by
      obtain ⟨z, haz, hzb⟩ := hdense a b hab
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨c z, hcov z haz hzb⟩
      omega
  | N + 1, S, a, b, hab, hcard, hcov => by
      classical
      by_cases hall : ∀ i : ι, (∃ z : α, a < z ∧ z < b ∧ c z = i) →
          ∀ x y : α, a ≤ x → x < y → y ≤ b → ∃ z : α, x < z ∧ z < y ∧ c z = i
      · exact ⟨a, b, le_refl a, hab, le_refl b, hall⟩
      · push Not at hall
        obtain ⟨i₀, ⟨z₀, haz₀, hz₀b, hcz₀⟩, x, y, hax, hxy, hyb, hno⟩ := hall
        have hi₀S : i₀ ∈ S := hcz₀ ▸ hcov z₀ haz₀ hz₀b
        have hCardErase : (S.erase i₀).card ≤ N := by
          rw [Finset.card_erase_of_mem hi₀S]
          omega
        have hcov' : ∀ z : α, x < z → z < y → c z ∈ S.erase i₀ := by
          intro z hxz hzy
          refine Finset.mem_erase.mpr ⟨fun hEq => hno z hxz hzy hEq, ?_⟩
          exact hcov z (lt_of_le_of_lt hax hxz) (lt_of_lt_of_le hzy hyb)
        obtain ⟨a', b', hxa', ha'b', hb'y, hd'⟩ :=
          exists_dense_subinterval c hdense N (S.erase i₀) x y hxy hCardErase hcov'
        exact ⟨a', b', le_trans hax hxa', ha'b', le_trans hb'y hyb, hd'⟩

end Papers.arxiv_2605_18248

end
