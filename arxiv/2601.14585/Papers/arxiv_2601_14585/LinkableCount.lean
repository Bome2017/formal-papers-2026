module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoki Nakamigawa, "Star Decompositions of
   a Cyclic Polygon", arXiv:2601.14585, https://arxiv.org/abs/2601.14585. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_14585.TwoStars

import Mathlib.Data.Finset.Sort

/-!
# Parity and Pairwise Crossing of Linkable Pairs Between Two Stars

Formalization of Lemma `la_linkable_pairs_of_two_stars` from Section 2 of Tomoki Nakamigawa,
*Star Decompositions of a Cyclic Polygon* (`arXiv:2601.14585`): any two mutually independent
stars `S₁` and `S₂` admit an odd number of linkable pairs `(v₁, v₂) ∈ S₁.vertices × S₂.vertices`,
and the diagonals of any two distinct linkable pairs cross each other.

## Main declarations

- `CyclicPolygon.la_linkable_pairs_of_two_stars`:
  oddness of `(linkableBetweenPairs S₁ S₂).card` and pairwise crossing of distinct linkable pairs
  for mutually independent stars `S₁` and `S₂`.

## Source correspondence

- `scr2512.tex` (`arXiv:2601.14585`, Section 2):
  - Lemma \ref{la_linkable_pairs_of_two_stars}:
    `CyclicPolygon.la_linkable_pairs_of_two_stars`.

## Formalization notes

None.
-/

@[expose] public section

open Real Set

namespace Papers.arxiv_2601_14585

namespace CyclicPolygon

section LinkablePairsOdd

private lemma angleDiff_eq_of_exp_mul' {x y : Circle} {θ : ℝ} (h₀ : 0 ≤ θ) (h₂ : θ < 2 * Real.pi)
    (hexp : Circle.exp θ * x = y) : Circle.angleDiff x y = θ := by
  have heq : Circle.exp (Circle.angleDiff x y) = Circle.exp θ :=
    mul_right_cancel ((Circle.exp_angleDiff_mul (x := x) (y := y)).trans hexp.symm)
  exact Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp)
    ⟨Circle.angleDiff_nonneg x y, Circle.angleDiff_lt_two_pi x y⟩ ⟨h₀, h₂⟩ heq

private lemma sign_prop {w d : ℤ → ℤ}
    (hstep : ∀ k : ℤ, w (k + 1) - d (k + 1) = w k + d k)
    (hd_bd : ∀ k : ℤ, d k = -1 ∨ d k = 0 ∨ d k = 1)
    (heven : ∀ k : ℤ, d k ≠ 0 → Even (w k)) :
    (∀ a b : ℤ, a < b → w a + d a ≤ -1 →
      (∀ k : ℤ, a < k → k < b → d k ≠ 0 → w k ≠ 0) → w b - d b ≤ -1) ∧
    (∀ a b : ℤ, a < b → 1 ≤ w a + d a →
      (∀ k : ℤ, a < k → k < b → d k ≠ 0 → w k ≠ 0) → 1 ≤ w b - d b) := by
  have hneg : ∀ a : ℤ, ∀ n : ℕ, w a + d a ≤ -1 →
      (∀ k : ℤ, a < k → k < a + (n + 1 : ℤ) → d k ≠ 0 → w k ≠ 0) →
      w (a + (n + 1 : ℤ)) - d (a + (n + 1 : ℤ)) ≤ -1 := by
    intro a n
    induction n with
    | zero =>
      intro ha _
      simpa [hstep a] using ha
    | succ n ih =>
      intro ha hnz
      have hpre : w (a + (n + 1 : ℤ)) - d (a + (n + 1 : ℤ)) ≤ -1 :=
        ih ha (fun k hk1 hk2 ↦ hnz k hk1 (by omega))
      set m : ℤ := a + (n + 1 : ℤ)
      have hnz_m : d m ≠ 0 → w m ≠ 0 := hnz m (by omega) (by omega)
      have hplus : w m + d m ≤ -1 := by
        rcases hd_bd m with hm | hm | hm
        · have hle : w m ≤ -2 := by linarith
          linarith
        · linarith
        · have hwle : w m ≤ 0 := by linarith
          have hne0 : w m ≠ 0 := hnz_m (by omega)
          have hev := heven m (by omega)
          obtain ⟨q, hq⟩ := hev
          have hwm_lt : w m ≤ -2 := by omega
          linarith
      have hnext : w (a + (↑(n + 1) + 1 : ℤ)) - d (a + (↑(n + 1) + 1 : ℤ)) = w m + d m := by
        have heq : a + (↑(n + 1) + 1 : ℤ) = m + 1 := by push_cast; ring
        rw [heq]
        exact hstep m
      linarith
  have hpos : ∀ a : ℤ, ∀ n : ℕ, 1 ≤ w a + d a →
      (∀ k : ℤ, a < k → k < a + (n + 1 : ℤ) → d k ≠ 0 → w k ≠ 0) →
      1 ≤ w (a + (n + 1 : ℤ)) - d (a + (n + 1 : ℤ)) := by
    intro a n ha hnz
    let w' : ℤ → ℤ := fun k ↦ -w k
    let d' : ℤ → ℤ := fun k ↦ -d k
    have hstep' : ∀ k : ℤ, w' (k + 1) - d' (k + 1) = w' k + d' k := by
      intro k; dsimp only [w', d']; linarith [hstep k]
    have hd_bd' : ∀ k : ℤ, d' k = -1 ∨ d' k = 0 ∨ d' k = 1 := by
      intro k; rcases hd_bd k with h | h | h <;> simp [d', h]
    have heven' : ∀ k : ℤ, d' k ≠ 0 → Even (w' k) := by
      intro k hk
      obtain ⟨q, hq⟩ := heven k (by simp only [d', neg_ne_zero] at hk; exact hk)
      exact ⟨-q, by dsimp only [w']; linarith⟩
    have hres : w' (a + (n + 1 : ℤ)) - d' (a + (n + 1 : ℤ)) ≤ -1 := by
      have hneg' : ∀ a' : ℤ, ∀ n' : ℕ, w' a' + d' a' ≤ -1 →
          (∀ k : ℤ, a' < k → k < a' + (n' + 1 : ℤ) → d' k ≠ 0 → w' k ≠ 0) →
          w' (a' + (n' + 1 : ℤ)) - d' (a' + (n' + 1 : ℤ)) ≤ -1 := by
        intro a' n'
        induction n' with
        | zero => intro ha' _; simpa [hstep' a'] using ha'
        | succ m' ihm' =>
          intro ha' hnz'
          have hpre' := ihm' ha' (fun k hk1 hk2 ↦ hnz' k hk1 (by omega))
          set m : ℤ := a' + (m' + 1 : ℤ)
          have hplus' : w' m + d' m ≤ -1 := by
            rcases hd_bd' m with hm | hm | hm
            · linarith
            · linarith
            · have hne0 : w' m ≠ 0 := hnz' m (by omega) (by omega) (by omega)
              obtain ⟨q, hq⟩ := heven' m (by omega)
              omega
          have heq : a' + (↑(m' + 1) + 1 : ℤ) = m + 1 := by push_cast; ring
          rw [heq, hstep' m]
          exact hplus'
      exact hneg' a n (by dsimp only [w', d']; linarith) (fun k hk1 hk2 hk ↦ by
        simp only [w', d', neg_ne_zero] at hk ⊢; exact hnz k hk1 hk2 hk)
    dsimp only [w', d'] at hres
    linarith
  refine ⟨fun a b hab ha hnz ↦ ?_, fun a b hab ha hnz ↦ ?_⟩
  · have hEq : b = a + ((b - a - 1).toNat + 1 : ℤ) := by omega
    rw [hEq]
    exact hneg a (b - a - 1).toNat ha (fun k hk1 hk2 ↦ hnz k hk1 (by omega))
  · have hEq : b = a + ((b - a - 1).toNat + 1 : ℤ) := by omega
    rw [hEq]
    exact hpos a (b - a - 1).toNat ha (fun k hk1 hk2 ↦ hnz k hk1 (by omega))

private lemma int_eq_of_sub_emod_zero {M a b : ℤ} (hM : 0 < M)
    (ha0 : 0 ≤ a) (haM : a < M) (hb0 : 0 ≤ b) (hbM : b < M) (h : (a - b) % M = 0) :
    a = b := by
  obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero h
  have hlt1 : -M < M * q := by linarith
  have hlt2 : M * q < M := by linarith
  have hq0 : q = 0 := by nlinarith
  rw [hq0, mul_zero] at hq
  linarith

private lemma odd_linkableBetweenPairs_disjoint {S₁ S₂ : CyclicPolygon}
    (hS₁ : S₁.IsStar) (hS₂ : S₂.IsStar) (hdisj : Disjoint S₁.vertices S₂.vertices) :
    Odd (linkableBetweenPairs S₁ S₂).card := by
  classical
  obtain ⟨m, hm_pos, hm_card, hm_len⟩ := hS₁
  obtain ⟨n, hn_pos, hn_card, hn_len⟩ := hS₂
  have hS₁m : S₁.IsKStar m := ⟨hm_pos, hm_card, hm_len⟩
  have hS₂n : S₂.IsKStar n := ⟨hn_pos, hn_card, hn_len⟩
  let s : ℕ := m + n + 1
  have hs_pos : 0 < s := by omega
  let W : Finset Circle := S₁.vertices ∪ S₂.vertices
  have hW_card : W.card = 2 * s := by
    rw [Finset.card_union_of_disjoint hdisj, hm_card, hn_card]
    omega
  obtain ⟨v₀, hv₀⟩ := S₁.nonempty
  let angSet : Finset ℝ := W.image (Circle.angleDiff v₀)
  have hang_inj : Set.InjOn (Circle.angleDiff v₀) W := fun a _ b _ h ↦ by
    by_contra hne
    exact Circle.angleDiff_ne_of_ne hne h
  have hang_card : angSet.card = 2 * s := by
    rw [Finset.card_image_of_injOn hang_inj, hW_card]
  let iso := angSet.orderIsoOfFin hang_card
  let θ : Fin (2 * s) → ℝ := fun i ↦ (iso i).1
  let x₀ : Fin (2 * s) → Circle := fun i ↦ Circle.exp (θ i) * v₀
  have hx₀_mem : ∀ i : Fin (2 * s), x₀ i ∈ W := by
    intro i
    obtain ⟨y, hyW, hy_eq⟩ := Finset.mem_image.mp (iso i).2
    have hxy : x₀ i = y := by
      dsimp only [x₀, θ]
      rw [← hy_eq, Circle.exp_angleDiff_mul]
    exact hxy ▸ hyW
  have hθ_lt_pi : ∀ i : Fin (2 * s), 0 ≤ θ i ∧ θ i < 2 * Real.pi := by
    intro i
    obtain ⟨y, _, hy_eq⟩ := Finset.mem_image.mp (iso i).2
    have heq : θ i = Circle.angleDiff v₀ y := hy_eq.symm
    rw [heq]
    exact ⟨Circle.angleDiff_nonneg v₀ y, Circle.angleDiff_lt_two_pi v₀ y⟩
  have hθ_eq : ∀ i : Fin (2 * s), Circle.angleDiff v₀ (x₀ i) = θ i := fun i ↦
    angleDiff_eq_of_exp_mul' (hθ_lt_pi i).1 (hθ_lt_pi i).2 rfl
  have hx₀_inj : Function.Injective x₀ := by
    intro i j hij
    have heq : θ i = θ j := by
      rw [← hθ_eq i, ← hθ_eq j, hij]
    exact iso.injective (Subtype.ext heq)
  have hx₀_surj : ∀ y ∈ W, ∃ i : Fin (2 * s), x₀ i = y := by
    intro y hy
    have hyA : Circle.angleDiff v₀ y ∈ angSet := Finset.mem_image_of_mem _ hy
    obtain ⟨i, hi⟩ := iso.surjective ⟨Circle.angleDiff v₀ y, hyA⟩
    refine ⟨i, ?_⟩
    have hθi : θ i = Circle.angleDiff v₀ y := congrArg Subtype.val hi
    dsimp only [x₀]
    rw [hθi, Circle.exp_angleDiff_mul]
  have hθ_strictMono : StrictMono θ := fun i j hij ↦ iso.strictMono hij
  have hx₀_triple : ∀ {i j k : Fin (2 * s)}, i < j → j < k →
      Circle.IsStrictCyclicTriple (x₀ i) (x₀ j) (x₀ k) := by
    intro i j k hij hjk
    have hij_θ : Circle.angleDiff v₀ (x₀ i) < Circle.angleDiff v₀ (x₀ j) := by
      rw [hθ_eq, hθ_eq]; exact hθ_strictMono hij
    have hjk_θ : Circle.angleDiff v₀ (x₀ j) < Circle.angleDiff v₀ (x₀ k) := by
      rw [hθ_eq, hθ_eq]; exact hθ_strictMono hjk
    have h1 := Circle.angleDiff_eq_sub_of_le hij_θ.le
    have h2 := Circle.angleDiff_eq_sub_of_le (hij_θ.le.trans hjk_θ.le)
    exact Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr ⟨by linarith, by linarith⟩
  let x : ℤ → Circle := fun k ↦ x₀ ⟨(k % (2 * s : ℤ)).toNat, by
    have hpos : (0 : ℤ) < 2 * s := by omega
    have hmod_nonneg : 0 ≤ k % (2 * s : ℤ) := Int.emod_nonneg k hpos.ne'
    have hmod_lt : k % (2 * s : ℤ) < 2 * s := Int.emod_lt_of_pos k hpos
    omega⟩
  have hx_period : ∀ k : ℤ, x (k + 2 * s) = x k := by
    intro k
    dsimp only [x]
    congr 2
    simp [Int.add_emod_right]
  have hx_mem : ∀ k : ℤ, x k ∈ W := fun k ↦ hx₀_mem _
  have hx_inj_Ico : ∀ a : ℤ, Set.InjOn x (Finset.Ico a (a + 2 * s)) := by
    intro a i hi j hj hij
    rw [Finset.coe_Ico, Set.mem_Ico] at hi hj
    have heq_fin := hx₀_inj hij
    rw [Fin.ext_iff] at heq_fin
    dsimp only at heq_fin
    have hpos : (0 : ℤ) < 2 * s := by omega
    have hi_nn := Int.emod_nonneg i hpos.ne'
    have hj_nn := Int.emod_nonneg j hpos.ne'
    have hmod : i % (2 * s : ℤ) = j % (2 * s : ℤ) := by omega
    have hdiv : (i - j) % (2 * s : ℤ) = 0 := by
      rw [Int.sub_emod, hmod, sub_self, Int.zero_emod]
    have hsub : ((i - a) - (j - a)) % (2 * s : ℤ) = 0 := by
      rw [show (i - a) - (j - a) = i - j by ring]
      exact hdiv
    have hdiff := int_eq_of_sub_emod_zero hpos (by omega) (by omega) (by omega) (by omega) hsub
    omega
  have hx_surj_Ico : ∀ a : ℤ, ∀ y ∈ W, ∃ k ∈ Finset.Ico a (a + 2 * s), x k = y := by
    intro a y hy
    obtain ⟨i, rfl⟩ := hx₀_surj y hy
    have hpos : (0 : ℤ) < 2 * s := by omega
    let k : ℤ := a + ((i.1 : ℤ) - a) % (2 * s : ℤ)
    have hrem : 0 ≤ ((i.1 : ℤ) - a) % (2 * s : ℤ) ∧
        ((i.1 : ℤ) - a) % (2 * s : ℤ) < 2 * s :=
      ⟨Int.emod_nonneg _ hpos.ne', Int.emod_lt_of_pos _ hpos⟩
    refine ⟨k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    have hmod_k : k % (2 * s : ℤ) = (i.1 : ℤ) := by
      dsimp only [k]
      rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, add_sub_cancel,
        Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)]
    dsimp only [x]
    congr 1
    ext
    dsimp only
    rw [hmod_k]
    rfl
  have hx_triple : ∀ {a b c : ℤ}, a < b → b < c → c < a + 2 * s →
      Circle.IsStrictCyclicTriple (x a) (x b) (x c) := by
    intro a b c hab hbc hca
    have hpos : (0 : ℤ) < 2 * s := by omega
    let ra := (a % (2 * s : ℤ)).toNat
    let d1 := (b - a).toNat
    let d2 := (c - a).toNat
    have ha_nn : 0 ≤ a % (2 * s : ℤ) := Int.emod_nonneg a hpos.ne'
    have ha_lt : a % (2 * s : ℤ) < 2 * s := Int.emod_lt_of_pos a hpos
    have hra : ra < 2 * s := by omega
    have hra_eq : (ra : ℤ) = a % (2 * s : ℤ) := Int.toNat_of_nonneg ha_nn
    have hd1_eq : (d1 : ℤ) = b - a := Int.toNat_of_nonneg (by omega)
    have hd2_eq : (d2 : ℤ) = c - a := Int.toNat_of_nonneg (by omega)
    have hd1 : 0 < d1 ∧ d1 < d2 ∧ d2 < 2 * s := by omega
    have hmod_b : (b % (2 * s : ℤ)).toNat = (ra + d1) % (2 * s) := by
      have hb_eq : b % (2 * s : ℤ) = ((ra : ℤ) + (d1 : ℤ)) % (2 * (s : ℤ)) := by
        rw [show b = a + (b - a) by ring, Int.add_emod,
          Int.emod_eq_of_lt (a := b - a) (b := 2 * (s : ℤ)) (by omega) (by omega), hra_eq, hd1_eq]
      have h1 : ((b % (2 * s : ℤ)).toNat : ℤ) = (((ra + d1) % (2 * s) : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg b hpos.ne'), hb_eq]
        push_cast
        rfl
      exact_mod_cast h1
    have hmod_c : (c % (2 * s : ℤ)).toNat = (ra + d2) % (2 * s) := by
      have hc_eq : c % (2 * s : ℤ) = ((ra : ℤ) + (d2 : ℤ)) % (2 * (s : ℤ)) := by
        rw [show c = a + (c - a) by ring, Int.add_emod,
          Int.emod_eq_of_lt (a := c - a) (b := 2 * (s : ℤ)) (by omega) (by omega), hra_eq, hd2_eq]
      have h1 : ((c % (2 * s : ℤ)).toNat : ℤ) = (((ra + d2) % (2 * s) : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg c hpos.ne'), hc_eq]
        push_cast
        rfl
      exact_mod_cast h1
    let fa : Fin (2 * s) := ⟨ra, hra⟩
    let fb : Fin (2 * s) := ⟨(b % (2 * s : ℤ)).toNat, by
      have := Int.emod_nonneg b hpos.ne'; have := Int.emod_lt_of_pos b hpos; omega⟩
    let fc : Fin (2 * s) := ⟨(c % (2 * s : ℤ)).toNat, by
      have := Int.emod_nonneg c hpos.ne'; have := Int.emod_lt_of_pos c hpos; omega⟩
    change Circle.IsStrictCyclicTriple (x₀ fa) (x₀ fb) (x₀ fc)
    by_cases hc_lt : ra + d2 < 2 * s
    · have hb_lt : ra + d1 < 2 * s := by omega
      have hfab : fa < fb := by simp [Fin.lt_def, fa, fb, hmod_b, Nat.mod_eq_of_lt hb_lt]; omega
      have hfbc : fb < fc := by
        simp [Fin.lt_def, fb, fc, hmod_b, hmod_c, Nat.mod_eq_of_lt hb_lt,
          Nat.mod_eq_of_lt hc_lt]
        omega
      exact hx₀_triple hfab hfbc
    · by_cases hb_lt : ra + d1 < 2 * s
      · have hfc_eq : fc.1 = ra + d2 - 2 * s := by
          dsimp only [fc]
          rw [hmod_c, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hfca : fc < fa := by simp [Fin.lt_def, fa, hfc_eq]; omega
        have hfab : fa < fb := by simp [Fin.lt_def, fa, fb, hmod_b, Nat.mod_eq_of_lt hb_lt]; omega
        exact (hx₀_triple hfca hfab).rotate
      · have hfb_eq : fb.1 = ra + d1 - 2 * s := by
          dsimp only [fb]
          rw [hmod_b, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hfc_eq : fc.1 = ra + d2 - 2 * s := by
          dsimp only [fc]
          rw [hmod_c, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have hfbc : fb < fc := by simp [Fin.lt_def, hfb_eq, hfc_eq]; omega
        have hfca : fc < fa := by simp [Fin.lt_def, fa, hfc_eq]; omega
        exact (hx₀_triple hfbc hfca).rotate.rotate
  have hopenArc_sub : ∀ {S : Finset Circle} (_ : S ⊆ W) {a b : ℤ},
      a < b → b < a + 2 * s →
      openArc S (x a) (x b) = ((Finset.Ioo a b).filter (fun k ↦ x k ∈ S)).image x := by
    intro S hSW a b hab hba
    ext y
    simp only [mem_openArc_iff, Finset.mem_image, Finset.mem_filter, Finset.mem_Ioo]
    constructor
    · rintro ⟨hyS, hy_tr⟩
      obtain ⟨k, hk_ico, rfl⟩ := hx_surj_Ico a y (hSW hyS)
      rw [Finset.mem_Ico] at hk_ico
      refine ⟨k, ⟨⟨?_, ?_⟩, hyS⟩, rfl⟩
      · by_contra hle
        have hka : k = a := by omega
        subst hka
        exact hy_tr.ne_one_two rfl
      · by_contra hge
        rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hbk
        · exact hy_tr.ne_two_three rfl
        · have htr_rev := hx_triple hab hbk hk_ico.2
          exact htr_rev.rotate.asymm hy_tr
    · rintro ⟨k, ⟨⟨hak, hkb⟩, hkS⟩, rfl⟩
      exact ⟨hkS, hx_triple hak hkb hba⟩
  have hcard_openArc_sub : ∀ {S : Finset Circle} (hSW : S ⊆ W) {a b : ℤ},
      a < b → b < a + 2 * s →
      (openArc S (x a) (x b)).card = ((Finset.Ioo a b).filter (fun k ↦ x k ∈ S)).card := by
    intro S hSW a b hab hba
    rw [hopenArc_sub hSW hab hba, Finset.card_image_of_injOn]
    exact (hx_inj_Ico a).mono (fun k hk ↦ by
      have := (Finset.mem_filter.mp hk).1
      rw [Finset.mem_Ioo] at this
      exact Finset.mem_Ico.mpr ⟨this.1.le, this.2.trans hba⟩)
  let c : ℤ → ℤ := fun k ↦ if x k ∈ S₁.vertices then 1 else 0
  have hc_period : ∀ k : ℤ, c (k + 2 * s) = c k := fun k ↦ by simp [c, hx_period k]
  let w : ℤ → ℤ := fun k ↦
    (∑ j ∈ Finset.Ioo k (k + s), c j) - (∑ j ∈ Finset.Ioo (k + s) (k + 2 * s), c j)
  let d : ℤ → ℤ := fun k ↦ c (k + s) - c k
  have hd_period : ∀ k : ℤ, d (k + 2 * s) = d k := fun k ↦ by
    dsimp only [d]
    rw [show k + 2 * s + s = (k + s) + 2 * s by ring, hc_period, hc_period]
  have hd_anti : ∀ k : ℤ, d (k + s) = -d k := fun k ↦ by
    dsimp only [d]
    rw [show k + s + s = k + 2 * s by ring, hc_period]
    ring
  have hd_bd : ∀ k : ℤ, d k = -1 ∨ d k = 0 ∨ d k = 1 := fun k ↦ by
    dsimp only [d, c]
    split_ifs <;> omega
  have hw_anti : ∀ k : ℤ, w (k + s) = -w k := fun k ↦ by
    dsimp only [w]
    have hsum_eq : ∑ j ∈ Finset.Ioo (k + s + s) (k + s + 2 * s), c j =
        ∑ j ∈ Finset.Ioo k (k + s), c j := by
      refine Finset.sum_nbij' (fun j ↦ j - 2 * s) (fun j ↦ j + 2 * s) ?_ ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ioo] at hj ⊢; omega
      · intro j hj; rw [Finset.mem_Ioo] at hj ⊢; omega
      · intro j _; omega
      · intro j _; omega
      · intro j _
        have hj_eq : j = (j - 2 * s) + 2 * s := by ring
        conv_lhs => rw [hj_eq, hc_period]
    rw [hsum_eq, show k + s + s = k + 2 * s by ring]
    ring
  have hw_step : ∀ k : ℤ, w (k + 1) - d (k + 1) = w k + d k := by
    intro k
    have h1 : Finset.Ioo k (k + s) = insert (k + 1) (Finset.Ioo (k + 1) (k + s)) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_Ioo]; omega
    have h2 : Finset.Ioo (k + 1) (k + 1 + s) = insert (k + s) (Finset.Ioo (k + 1) (k + s)) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_Ioo]; omega
    have h3 : Finset.Ioo (k + s) (k + 2 * s) =
        insert (k + s + 1) (Finset.Ioo (k + s + 1) (k + 2 * s)) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_Ioo]; omega
    have h4 : Finset.Ioo (k + 1 + s) (k + 1 + 2 * s) =
        insert (k + 2 * s) (Finset.Ioo (k + s + 1) (k + 2 * s)) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_Ioo]; omega
    have hn1 : k + 1 ∉ Finset.Ioo (k + 1) (k + s) := by rw [Finset.mem_Ioo]; omega
    have hn2 : k + s ∉ Finset.Ioo (k + 1) (k + s) := by rw [Finset.mem_Ioo]; omega
    have hn3 : k + s + 1 ∉ Finset.Ioo (k + s + 1) (k + 2 * s) := by rw [Finset.mem_Ioo]; omega
    have hn4 : k + 2 * s ∉ Finset.Ioo (k + s + 1) (k + 2 * s) := by rw [Finset.mem_Ioo]; omega
    dsimp only [w, d]
    rw [h1, h2, h3, h4, Finset.sum_insert hn1, Finset.sum_insert hn2,
      Finset.sum_insert hn3, Finset.sum_insert hn4, hc_period k, show k + 1 + s = k + s + 1 by ring]
    ring
  have hsum_Ioo_eq : ∀ {a b : ℤ},
      ∑ j ∈ Finset.Ioo a b, c j =
        (((Finset.Ioo a b).filter (fun k ↦ x k ∈ S₁.vertices)).card : ℤ) := by
    intro a b
    simp [c, Finset.sum_boole]
  have hsum_Ico_tot : ∀ k : ℤ, ∑ j ∈ Finset.Ico k (k + 2 * s), c j = 2 * m + 1 := by
    intro k
    have hbij : ((Finset.Ico k (k + 2 * s)).filter (fun j ↦ x j ∈ S₁.vertices)).card =
        S₁.vertices.card := by
      refine Finset.card_bij (fun j _ ↦ x j) ?_ ?_ ?_
      · exact fun j hj ↦ (Finset.mem_filter.mp hj).2
      · intro j₁ hj₁ j₂ hj₂ heq
        exact hx_inj_Ico k (Finset.mem_filter.mp hj₁).1 (Finset.mem_filter.mp hj₂).1 heq
      · intro y hy
        obtain ⟨j, hj, rfl⟩ := hx_surj_Ico k y (Finset.mem_union_left _ hy)
        exact ⟨j, Finset.mem_filter.mpr ⟨hj, hy⟩, rfl⟩
    simp only [c, Finset.sum_boole]
    rw [hbij, hm_card]
    push_cast
    ring
  have hsum_Ico_split : ∀ k : ℤ, ∑ j ∈ Finset.Ico k (k + 2 * s), c j =
      c k + (∑ j ∈ Finset.Ioo k (k + s), c j) + c (k + s) +
        (∑ j ∈ Finset.Ioo (k + s) (k + 2 * s), c j) := by
    intro k
    have hdisj_un : Disjoint (Finset.Ico k (k + s)) (Finset.Ico (k + s) (k + 2 * s)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rw [Finset.mem_Ico] at hj1 hj2
      omega
    have hun_eq : Finset.Ico k (k + 2 * s) =
        Finset.Ico k (k + s) ∪ Finset.Ico (k + s) (k + 2 * s) := by
      ext j; simp only [Finset.mem_union, Finset.mem_Ico]; omega
    have h1 : Finset.Ico k (k + s) = insert k (Finset.Ioo k (k + s)) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_Ioo]; omega
    have h2 : Finset.Ico (k + s) (k + 2 * s) = insert (k + s) (Finset.Ioo (k + s) (k + 2 * s)) := by
      ext j; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_Ioo]; omega
    have hn1 : k ∉ Finset.Ioo k (k + s) := by rw [Finset.mem_Ioo]; omega
    have hn2 : k + s ∉ Finset.Ioo (k + s) (k + 2 * s) := by rw [Finset.mem_Ioo]; omega
    rw [hun_eq, Finset.sum_union hdisj_un, h1, h2, Finset.sum_insert hn1, Finset.sum_insert hn2]
    ring
  have hw_even : ∀ k : ℤ, d k ≠ 0 → Even (w k) := by
    intro k hd_ne
    have htot := hsum_Ico_tot k
    rw [hsum_Ico_split k] at htot
    have hck : c k + c (k + s) = 1 := by
      dsimp only [d, c] at hd_ne ⊢
      split_ifs at hd_ne ⊢ <;> omega
    have heq : ∑ j ∈ Finset.Ioo k (k + s), c j - ∑ j ∈ Finset.Ioo (k + s) (k + 2 * s), c j =
        2 * (∑ j ∈ Finset.Ioo k (k + s), c j - m) := by linarith
    exact ⟨∑ j ∈ Finset.Ioo k (k + s), c j - m, by dsimp only [w]; linarith⟩
  have hd_neg_iff : ∀ k : ℤ, d k = -1 ↔ x k ∈ S₁.vertices ∧ x (k + s) ∈ S₂.vertices := by
    intro k
    have hmem2 := Finset.mem_union.mp (hx_mem (k + s))
    dsimp only [d, c]
    split_ifs with h2 h1 h1
    · exact ⟨fun h ↦ by omega, fun ⟨_, hk2⟩ ↦ (Finset.disjoint_left.mp hdisj h2 hk2).elim⟩
    · exact ⟨fun h ↦ by omega, fun ⟨hk1, _⟩ ↦ (h1 hk1).elim⟩
    · exact ⟨fun _ ↦ ⟨h1, hmem2.resolve_left h2⟩, fun _ ↦ by ring⟩
    · exact ⟨fun h ↦ by omega, fun ⟨hk1, _⟩ ↦ (h1 hk1).elim⟩
  have hlink_iff : ∀ k : ℤ,
      IsLinkableBetween S₁ S₂ (x k) (x (k + s)) ↔ d k = -1 ∧ w k = 0 := by
    intro k
    constructor
    · intro hlink
      have hd_eq : d k = -1 := (hd_neg_iff k).mpr ⟨hlink.1, hlink.2.1⟩
      obtain ⟨hc1, hc2⟩ := hS₁m.card_openArc_of_mem_wedge hlink.1 hlink.2.2.1
      rw [hcard_openArc_sub Finset.subset_union_left (by omega) (by omega)] at hc1
      rw [← hx_period k, show k + 2 * s = (k + s) + s by ring] at hc2
      rw [hcard_openArc_sub Finset.subset_union_left (by omega) (by omega)] at hc2
      rw [show k + s + s = k + 2 * s by ring] at hc2
      dsimp only [w]
      rw [hsum_Ioo_eq, hsum_Ioo_eq, hc1, hc2]
      exact ⟨hd_eq, by ring⟩
    · rintro ⟨hd_eq, hw0⟩
      obtain ⟨hx1, hx2⟩ := (hd_neg_iff k).mp hd_eq
      have htot := hsum_Ico_tot k
      rw [hsum_Ico_split k] at htot
      have hck : c k + c (k + s) = 1 := by
        dsimp only [d, c] at hd_eq ⊢
        split_ifs at hd_eq ⊢ <;> omega
      have hsum1 : ∑ j ∈ Finset.Ioo k (k + s), c j = m := by
        dsimp only [w] at hw0; linarith
      have hc1 : (openArc S₁.vertices (x k) (x (k + s))).card = m := by
        rw [hcard_openArc_sub Finset.subset_union_left (by omega) (by omega)]
        have h := hsum_Ioo_eq (a := k) (b := k + s)
        omega
      have hx2_not1 : x (k + s) ∉ S₁.vertices := Finset.disjoint_right.mp hdisj hx2
      have hx1_not2 : x k ∉ S₂.vertices := Finset.disjoint_left.mp hdisj hx1
      have hw_card : (openArc W (x k) (x (k + s))).card = s - 1 := by
        rw [hcard_openArc_sub Subset.rfl (by omega) (by omega)]
        have hfl : (Finset.Ioo k (k + s)).filter (fun j ↦ x j ∈ W) = Finset.Ioo k (k + s) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_Ioo, and_iff_left_iff_imp]
          exact fun _ ↦ hx_mem j
        rw [hfl, Int.card_Ioo]
        omega
      have hw_split : openArc W (x k) (x (k + s)) =
          openArc S₁.vertices (x k) (x (k + s)) ∪ openArc S₂.vertices (x k) (x (k + s)) := by
        ext y
        simp only [mem_openArc_iff, Finset.mem_union, W]
        tauto
      have hdisj_oa : Disjoint (openArc S₁.vertices (x k) (x (k + s)))
          (openArc S₂.vertices (x k) (x (k + s))) :=
        Finset.disjoint_of_subset_left (openArc_subset _ _ _)
          (Finset.disjoint_of_subset_right (openArc_subset _ _ _) hdisj)
      rw [hw_split, Finset.card_union_of_disjoint hdisj_oa, hc1] at hw_card
      have hc2_fwd : (openArc S₂.vertices (x k) (x (k + s))).card = n := by omega
      have hc2_rev : (openArc S₂.vertices (x (k + s)) (x k)).card = n := by
        have hdisj2 := openArc_disjoint_openArc S₂.vertices (x (k + s)) (x k)
        have hun2 : openArc S₂.vertices (x (k + s)) (x k) ∪
            openArc S₂.vertices (x k) (x (k + s)) = S₂.vertices.erase (x (k + s)) := by
          ext y
          simp only [Finset.mem_union, mem_openArc_iff, Finset.mem_erase]
          constructor
          · rintro (⟨hyS, hy⟩ | ⟨hyS, hy⟩)
            · exact ⟨hy.ne_one_two.symm, hyS⟩
            · exact ⟨hy.ne_two_three, hyS⟩
          · rintro ⟨hy2, hyS⟩
            have hy1 : y ≠ x k := fun h ↦ hx1_not2 (h ▸ hyS)
            have h12 : x k ≠ x (k + s) := fun h ↦ hx1_not2 (h ▸ hx2)
            rcases Circle.isStrictCyclicTriple_or_swap_of_ne hy2.symm hy1 h12 with h | h
            · exact Or.inl ⟨hyS, h⟩
            · exact Or.inr ⟨hyS, h.rotate⟩
        have hcu := Finset.card_union_of_disjoint hdisj2
        rw [hun2, Finset.card_erase_of_mem hx2, hn_card, hc2_fwd] at hcu
        omega
      have hk1 : Circle.IsStrictCyclicTriple (S₁.next (x k)) (x (k + s)) (S₁.prev (x k)) :=
        hS₁m.mem_wedge_of_card_openArc hx1 hx2_not1 hc1
      have hk2 : Circle.IsStrictCyclicTriple (S₂.next (x (k + s))) (x k) (S₂.prev (x (k + s))) :=
        hS₂n.mem_wedge_of_card_openArc hx2 hx1_not2 hc2_rev
      exact ⟨hx1, hx2, hk1, hk2⟩
  have hpair_eq : ∀ {v₁ v₂ : Circle}, IsLinkableBetween S₁ S₂ v₁ v₂ →
      ∃ k ∈ Finset.Ico 0 (2 * s : ℤ), x k = v₁ ∧ x (k + s) = v₂ := by
    intro v₁ v₂ hlink
    obtain ⟨k, hk_ico, rfl⟩ := hx_surj_Ico 0 v₁ (Finset.mem_union_left _ hlink.1)
    obtain ⟨j, hj_ico, rfl⟩ := hx_surj_Ico k v₂ (Finset.mem_union_right _ hlink.2.1)
    rw [Finset.mem_Ico] at hj_ico
    have hkj : k < j := by
      rcases eq_or_lt_of_le hj_ico.1 with rfl | hlt
      · exfalso; exact Finset.disjoint_left.mp hdisj hlink.1 hlink.2.1
      · exact hlt
    have hca1 : (openArc S₁.vertices (x k) (x j)).card = m :=
      (hS₁m.card_openArc_of_mem_wedge hlink.1 hlink.2.2.1).1
    have hca2 : (openArc S₂.vertices (x j) (x k)).card = n :=
      (hS₂n.card_openArc_of_mem_wedge hlink.2.1 hlink.2.2.2).1
    have hca2' : (openArc S₂.vertices (x k) (x j)).card = n := by
      have hdisj2 := openArc_disjoint_openArc S₂.vertices (x j) (x k)
      have hun2 : openArc S₂.vertices (x j) (x k) ∪ openArc S₂.vertices (x k) (x j) =
          S₂.vertices.erase (x j) := by
        ext y
        simp only [Finset.mem_union, mem_openArc_iff, Finset.mem_erase]
        constructor
        · rintro (⟨hyS, hy⟩ | ⟨hyS, hy⟩)
          · exact ⟨hy.ne_one_two.symm, hyS⟩
          · exact ⟨hy.ne_two_three, hyS⟩
        · rintro ⟨hyj, hyS⟩
          have hyk : y ≠ x k := fun h ↦ Finset.disjoint_left.mp hdisj hlink.1 (h ▸ hyS)
          have hkj' : x k ≠ x j := fun h ↦ Finset.disjoint_left.mp hdisj hlink.1 (h ▸ hlink.2.1)
          rcases Circle.isStrictCyclicTriple_or_swap_of_ne hyj.symm hyk hkj' with h | h
          · exact Or.inl ⟨hyS, h⟩
          · exact Or.inr ⟨hyS, h.rotate⟩
      have hcu := Finset.card_union_of_disjoint hdisj2
      rw [hun2, Finset.card_erase_of_mem hlink.2.1, hn_card, hca2] at hcu
      omega
    have hw_card : (openArc W (x k) (x j)).card = (Finset.Ioo k j).card := by
      rw [hcard_openArc_sub Subset.rfl hkj hj_ico.2]
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_Ioo, and_iff_left_iff_imp]
      exact fun _ ↦ hx_mem a
    have hw_split : openArc W (x k) (x j) =
        openArc S₁.vertices (x k) (x j) ∪ openArc S₂.vertices (x k) (x j) := by
      ext y; simp only [mem_openArc_iff, Finset.mem_union, W]; tauto
    have hdisj_oa : Disjoint (openArc S₁.vertices (x k) (x j))
        (openArc S₂.vertices (x k) (x j)) :=
      Finset.disjoint_of_subset_left (openArc_subset _ _ _)
        (Finset.disjoint_of_subset_right (openArc_subset _ _ _) hdisj)
    rw [hw_split, Finset.card_union_of_disjoint hdisj_oa, hca1, hca2'] at hw_card
    rw [Int.card_Ioo] at hw_card
    have hjeq : j = k + s := by omega
    rw [zero_add] at hk_ico
    exact ⟨k, hk_ico, rfl, hjeq ▸ rfl⟩
  have hα_ex : ∃ α : ℤ, 0 ≤ α ∧ α < 2 * s ∧ d α = -1 := by
    let A₁ := (Finset.Ico 0 (2 * s : ℤ)).filter fun k ↦ x k ∈ S₁.vertices
    let B₁ := A₁.filter fun k ↦ d k = -1
    let B₀ := A₁.filter fun k ↦ d k = 0
    have hA₁_card : A₁.card = 2 * m + 1 := by
      have hbij : A₁.card = S₁.vertices.card := by
        refine Finset.card_bij (fun k _ ↦ x k) ?_ ?_ ?_
        · exact fun k hk ↦ (Finset.mem_filter.mp hk).2
        · intro k₁ hk₁ k₂ hk₂ heq
          have h1 := (Finset.mem_filter.mp hk₁).1
          have h2 := (Finset.mem_filter.mp hk₂).1
          rw [← zero_add (2 * s : ℤ)] at h1 h2
          exact hx_inj_Ico 0 h1 h2 heq
        · intro y hy
          obtain ⟨k, hk, rfl⟩ := hx_surj_Ico 0 y (Finset.mem_union_left _ hy)
          rw [zero_add] at hk
          exact ⟨k, Finset.mem_filter.mpr ⟨hk, hy⟩, rfl⟩
      rw [hbij, hm_card]
    have hpart : A₁ = B₁ ∪ B₀ := by
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, A₁, B₁, B₀]
      constructor
      · rintro ⟨hk_ico, hk1⟩
        rcases hd_bd k with h | h | h
        · exact Or.inl ⟨⟨hk_ico, hk1⟩, h⟩
        · exact Or.inr ⟨⟨hk_ico, hk1⟩, h⟩
        · exfalso
          dsimp only [d, c] at h
          by_cases hks : x (k + s) ∈ S₁.vertices <;>
            simp only [hk1, hks, ↓reduceIte] at h <;> omega
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj_B : Disjoint B₁ B₀ := by
      rw [Finset.disjoint_left]
      intro k hk1 hk0
      have h1 := (Finset.mem_filter.mp hk1).2
      have h0 := (Finset.mem_filter.mp hk0).2
      omega
    let B₀_lo := B₀.filter fun k : ℤ ↦ k < s
    let B₀_hi := B₀.filter fun k : ℤ ↦ (s : ℤ) ≤ k
    have hB₀_eq : B₀.card = 2 * B₀_lo.card := by
      have hbij : B₀_lo.card = B₀_hi.card := by
        refine Finset.card_bij (fun k _ ↦ k + s) ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, B₀_lo, B₀_hi, B₀, A₁, Finset.mem_Ico] at hk ⊢
          have hk0 : d k = 0 := hk.1.2
          have hxk := hk.1.1.2
          have hks1 : x (k + s) ∈ S₁.vertices := by
            dsimp only [d, c] at hk0
            by_cases hks : x (k + s) ∈ S₁.vertices
            · exact hks
            · simp only [hxk, hks, ↓reduceIte] at hk0
              omega
          exact ⟨⟨⟨⟨by omega, by omega⟩, hks1⟩, by rw [hd_anti k, hk0]; ring⟩, by omega⟩
        · intro a _ b _ h; omega
        · intro k hk
          simp only [Finset.mem_filter, B₀_lo, B₀_hi, B₀, A₁, Finset.mem_Ico] at hk ⊢
          have hks : k - s + s = k := by ring
          have hk0 : d k = 0 := hk.1.2
          have hxk := hk.1.1.2
          have hx_prev : x (k - s) ∈ S₁.vertices := by
            have hd_prev : d (k - s) = 0 := by
              have := hd_anti (k - s)
              rw [hks] at this
              linarith
            dsimp only [d, c] at hd_prev
            rw [hks] at hd_prev
            by_cases hprev : x (k - s) ∈ S₁.vertices
            · exact hprev
            · simp only [hxk, hprev, ↓reduceIte] at hd_prev
              omega
          refine ⟨k - s, ⟨⟨⟨⟨by omega, by omega⟩, hx_prev⟩, ?_⟩, by omega⟩, hks⟩
          have := hd_anti (k - s)
          rw [hks, hk0] at this
          linarith
      have hun_B₀ : B₀ = B₀_lo ∪ B₀_hi := by
        ext k
        simp only [Finset.mem_union, Finset.mem_filter, B₀_lo, B₀_hi]
        by_cases h : k < s <;> simp [h, not_lt.mp]
      have hdisj_lh : Disjoint B₀_lo B₀_hi := by
        rw [Finset.disjoint_left]
        intro k h1 h2
        rw [Finset.mem_filter] at h1 h2
        omega
      rw [hun_B₀, Finset.card_union_of_disjoint hdisj_lh, hbij]
      ring
    have hB₁_pos : 0 < B₁.card := by
      have hsum := Finset.card_union_of_disjoint hdisj_B
      rw [← hpart, hA₁_card, hB₀_eq] at hsum
      omega
    obtain ⟨α, hα⟩ := Finset.card_pos.mp hB₁_pos
    simp only [Finset.mem_filter, A₁, B₁, Finset.mem_Ico] at hα
    exact ⟨α, hα.1.1.1, hα.1.1.2, hα.2⟩
  obtain ⟨α, _, _, hα_d⟩ := hα_ex
  have hβ_ex : ∃ β : ℤ, d β = -1 ∧ w β = 0 := by
    rcases lt_trichotomy (w α) 0 with hw_lt | hw_eq | hw_gt
    · have hw_le2 : w α ≤ -2 := by
        obtain ⟨q, hq⟩ := hw_even α (by omega)
        omega
      have ha_le : w α + d α ≤ -1 := by omega
      have hb_gt : ¬ (w (α + s) - d (α + s) ≤ -1) := by
        rw [hw_anti α, hd_anti α, hα_d]
        omega
      have hex_zero : ∃ k : ℤ, α < k ∧ k < α + s ∧ d k ≠ 0 ∧ w k = 0 := by
        by_contra hnone
        push Not at hnone
        exact hb_gt (sign_prop hw_step hd_bd hw_even |>.1 α (α + s) (by omega) ha_le hnone)
      obtain ⟨k, _, _, hdk, hwk⟩ := hex_zero
      rcases hd_bd k with hk1 | hk0 | hk1
      · exact ⟨k, hk1, hwk⟩
      · exact (hdk hk0).elim
      · exact ⟨k + s, by rw [hd_anti k, hk1], by rw [hw_anti k, hwk, neg_zero]⟩
    · exact ⟨α, hα_d, hw_eq⟩
    · have hw_ge2 : 2 ≤ w α := by
        obtain ⟨q, hq⟩ := hw_even α (by omega)
        omega
      have ha_ge : 1 ≤ w α + d α := by omega
      have hb_lt : ¬ (1 ≤ w (α + s) - d (α + s)) := by
        rw [hw_anti α, hd_anti α, hα_d]
        omega
      have hex_zero : ∃ k : ℤ, α < k ∧ k < α + s ∧ d k ≠ 0 ∧ w k = 0 := by
        by_contra hnone
        push Not at hnone
        exact hb_lt (sign_prop hw_step hd_bd hw_even |>.2 α (α + s) (by omega) ha_ge hnone)
      obtain ⟨k, _, _, hdk, hwk⟩ := hex_zero
      rcases hd_bd k with hk1 | hk0 | hk1
      · exact ⟨k, hk1, hwk⟩
      · exact (hdk hk0).elim
      · exact ⟨k + s, by rw [hd_anti k, hk1], by rw [hw_anti k, hwk, neg_zero]⟩
  obtain ⟨β, hβ_d, hβ_w⟩ := hβ_ex
  let w' : ℤ → ℤ := fun k ↦ w (β + k)
  let d' : ℤ → ℤ := fun k ↦ d (β + k)
  have hw'_step : ∀ k : ℤ, w' (k + 1) - d' (k + 1) = w' k + d' k := fun k ↦ by
    dsimp only [w', d']
    rw [show β + (k + 1) = (β + k) + 1 by ring]
    exact hw_step (β + k)
  have hd'_bd : ∀ k : ℤ, d' k = -1 ∨ d' k = 0 ∨ d' k = 1 := fun k ↦ hd_bd (β + k)
  have hw'_even : ∀ k : ℤ, d' k ≠ 0 → Even (w' k) := fun k hk ↦ hw_even (β + k) hk
  let Ufull : Finset ℤ := (Finset.Ico 0 (s + 1 : ℤ)).filter fun k ↦ d' k ≠ 0 ∧ w' k = 0
  let U : Finset ℤ := (Finset.Ico 0 (s : ℤ)).filter fun k ↦ d' k ≠ 0 ∧ w' k = 0
  have h0_in : (0 : ℤ) ∈ Ufull := by
    simp only [Finset.mem_filter, Finset.mem_Ico, Ufull]
    exact ⟨⟨le_rfl, by omega⟩, by dsimp only [d']; rw [add_zero, hβ_d]; norm_num,
      by dsimp only [w']; rw [add_zero]; exact hβ_w⟩
  have hs_in : (s : ℤ) ∈ Ufull := by
    simp only [Finset.mem_filter, Finset.mem_Ico, Ufull]
    refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
    · dsimp only [d']; rw [hd_anti β, hβ_d]; norm_num
    · dsimp only [w']; rw [hw_anti β, hβ_w, neg_zero]
  have hU_odd_aux : ∀ (n : ℕ) (b : ℤ), b = n → b ∈ Ufull →
      (Odd (Ufull.filter (· < b)).card ↔ d' b = 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro b hbn hb_in
      by_cases hb0 : b = 0
      · subst hb0
        have hemp : Ufull.filter (· < 0) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro k hk
          rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico] at hk
          omega
        rw [hemp, Finset.card_empty]
        have hd0 : d' 0 = -1 := by dsimp only [d']; rw [add_zero, hβ_d]
        rw [hd0]
        simp [Nat.not_odd_zero]
      · have hb_pos : 0 < b := by
          rw [Finset.mem_filter, Finset.mem_Ico] at hb_in
          omega
        let Ult := Ufull.filter (· < b)
        have hUlt_ne : Ult.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0_in, hb_pos⟩⟩
        let a : ℤ := Ult.max' hUlt_ne
        have ha_mem : a ∈ Ult := Finset.max'_mem Ult hUlt_ne
        have ha_in : a ∈ Ufull := (Finset.mem_filter.mp ha_mem).1
        have hab : a < b := (Finset.mem_filter.mp ha_mem).2
        have ha_nn : 0 ≤ a := (Finset.mem_Ico.mp (Finset.mem_filter.mp ha_in).1).1
        have ha_nat : a.toNat < n := by omega
        have ih_a := ih a.toNat ha_nat a (Int.toNat_of_nonneg ha_nn).symm ha_in
        have hsplit : Ufull.filter (· < b) = insert a (Ufull.filter (· < a)) := by
          ext k
          simp only [Finset.mem_insert, Finset.mem_filter]
          constructor
          · rintro ⟨hk_in, hkb⟩
            have hle : k ≤ a := Finset.le_max' Ult k (Finset.mem_filter.mpr ⟨hk_in, hkb⟩)
            rcases eq_or_lt_of_le hle with rfl | hka
            · exact Or.inl rfl
            · exact Or.inr ⟨hk_in, hka⟩
          · rintro (rfl | ⟨hk_in, hka⟩)
            · exact ⟨ha_in, hab⟩
            · exact ⟨hk_in, hka.trans hab⟩
        have ha_not : a ∉ Ufull.filter (· < a) := by simp
        have ha_w : w' a = 0 := (Finset.mem_filter.mp ha_in).2.2
        have ha_dne : d' a ≠ 0 := (Finset.mem_filter.mp ha_in).2.1
        have hb_w : w' b = 0 := (Finset.mem_filter.mp hb_in).2.2
        have hb_dne : d' b ≠ 0 := (Finset.mem_filter.mp hb_in).2.1
        have hno_between : ∀ k : ℤ, a < k → k < b → d' k ≠ 0 → w' k ≠ 0 := by
          intro k hak hkb hdk hwk
          have hk_ico : k ∈ Finset.Ico 0 (s + 1 : ℤ) := by
            have hb_lt := (Finset.mem_Ico.mp (Finset.mem_filter.mp hb_in).1).2
            exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          have hk_in : k ∈ Ufull := Finset.mem_filter.mpr ⟨hk_ico, hdk, hwk⟩
          have hle : k ≤ a := Finset.le_max' Ult k (Finset.mem_filter.mpr ⟨hk_in, hkb⟩)
          omega
        have halt : d' a = -1 ↔ d' b = 1 := by
          rcases hd'_bd a with ha_d | ha_d | ha_d
          · have hprop := sign_prop hw'_step hd'_bd hw'_even |>.1 a b hab (by omega) hno_between
            rcases hd'_bd b with hb_d | hb_d | hb_d
            · omega
            · exact (hb_dne hb_d).elim
            · simp [ha_d, hb_d]
          · exact (ha_dne ha_d).elim
          · have hprop := sign_prop hw'_step hd'_bd hw'_even |>.2 a b hab (by omega) hno_between
            rcases hd'_bd b with hb_d | hb_d | hb_d
            · simp [ha_d, hb_d]
            · exact (hb_dne hb_d).elim
            · omega
        rw [hsplit, Finset.card_insert_of_notMem ha_not, Nat.odd_add_one, ih_a, ← halt]
        rcases hd'_bd a with h | h | h
        · simp [h]
        · exact (ha_dne h).elim
        · simp [h]
  have hU_eq_filter : U = Ufull.filter (· < (s : ℤ)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ico, Ufull, U]
    omega
  have hU_odd : Odd U.card := by
    rw [hU_eq_filter, hU_odd_aux s s rfl hs_in]
    dsimp only [d']
    rw [hd_anti β, hβ_d]
    ring
  let Z₁' : Finset ℤ := (Finset.Ico 0 (2 * s : ℤ)).filter fun k ↦ d' k = -1 ∧ w' k = 0
  have hU_bij_Z₁' : U.card = Z₁'.card := by
    refine Finset.card_bij (fun k _ ↦ if d' k = -1 then k else k + s) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico, U, Z₁'] at hk ⊢
      obtain ⟨⟨hk0, hks⟩, hdk, hwk⟩ := hk
      split_ifs with hneg
      · exact ⟨⟨hk0, by omega⟩, hneg, hwk⟩
      · have hk1 : d' k = 1 := by
          rcases hd'_bd k with h | h | h
          · exact (hneg h).elim
          · exact (hdk h).elim
          · exact h
        refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
        · dsimp only [d']
          rw [show β + (k + s) = (β + k) + s by ring, hd_anti]
          dsimp only [d'] at hk1
          omega
        · dsimp only [w']
          rw [show β + (k + s) = (β + k) + s by ring, hw_anti]
          dsimp only [w'] at hwk
          omega
    · intro a ha b hb heq
      simp only [Finset.mem_filter, Finset.mem_Ico, U] at ha hb
      split_ifs at heq with ha1 hb1 hb1 <;> omega
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico, Z₁'] at hk
      obtain ⟨⟨hk0, hk2s⟩, hdk, hwk⟩ := hk
      by_cases hks : k < s
      · refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk0, hks⟩, by omega, hwk⟩, ?_⟩
        simp only [hdk, ↓reduceIte]
      · refine ⟨k - s, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_, ?_⟩, ?_⟩
        · dsimp only [d']
          have h1 := hd_anti (β + (k - s))
          rw [show β + (k - s) + s = β + k by ring] at h1
          dsimp only [d'] at hdk
          omega
        · dsimp only [w']
          have h1 := hw_anti (β + (k - s))
          rw [show β + (k - s) + s = β + k by ring] at h1
          dsimp only [w'] at hwk
          omega
        · have hnot : d' (k - s) ≠ -1 := by
            dsimp only [d']
            have h1 := hd_anti (β + (k - s))
            rw [show β + (k - s) + s = β + k by ring] at h1
            dsimp only [d'] at hdk
            omega
          split_ifs with h
          · exact (hnot h).elim
          · ring
  have hw_period : ∀ k : ℤ, w (k + 2 * s) = w k := fun k ↦ by
    rw [show k + 2 * s = (k + s) + s by ring, hw_anti, hw_anti, neg_neg]
  have hw_mod_eq : ∀ a b : ℤ, a % (2 * s : ℤ) = b % (2 * s : ℤ) → w a = w b := by
    have hshift : ∀ n : ℤ, ∀ q : ℤ, w (n + q * (2 * s : ℤ)) = w n := by
      intro n q
      induction q using Int.induction_on with
      | zero => simp
      | succ i ih =>
        rw [show n + ((i : ℤ) + 1) * (2 * s) = (n + i * (2 * s)) + 2 * s by ring,
          hw_period, ih]
      | pred i ih =>
        have h := hw_period (n + (-i - 1) * (2 * s))
        rw [show n + (-i - 1) * (2 * s) + 2 * s = n + (-i) * (2 * s) by ring] at h
        rw [show n + (-(i : ℤ) - 1) * (2 * s) = n + (-i - 1) * (2 * s) by ring]
        linarith
    intro a b hab
    have ha_eq : a = a % (2 * s : ℤ) + (a / (2 * s : ℤ)) * (2 * s : ℤ) := by
      linarith [Int.mul_ediv_add_emod a (2 * s : ℤ)]
    have hb_eq : b = b % (2 * s : ℤ) + (b / (2 * s : ℤ)) * (2 * s : ℤ) := by
      linarith [Int.mul_ediv_add_emod b (2 * s : ℤ)]
    rw [ha_eq, hshift, hab, ← hshift (b % (2 * s : ℤ)) (b / (2 * s : ℤ)), ← hb_eq]
  have hx_mod_eq : ∀ a b : ℤ, a % (2 * s : ℤ) = b % (2 * s : ℤ) → x a = x b := by
    intro a b hab
    dsimp only [x]
    congr 1
    ext
    dsimp only
    rw [hab]
  have hd_mod_eq : ∀ a b : ℤ, a % (2 * s : ℤ) = b % (2 * s : ℤ) → d a = d b := by
    intro a b hab
    dsimp only [d, c]
    have hab_s : (a + s) % (2 * s : ℤ) = (b + s) % (2 * s : ℤ) := by
      rw [Int.add_emod, hab, ← Int.add_emod]
    rw [hx_mod_eq a b hab, hx_mod_eq (a + s) (b + s) hab_s]
  let Z₁ : Finset ℤ := (Finset.Ico 0 (2 * s : ℤ)).filter fun k ↦ d k = -1 ∧ w k = 0
  have hZ₁'_bij_Z₁ : Z₁'.card = Z₁.card := by
    have hpos : (0 : ℤ) < 2 * s := by omega
    refine Finset.card_bij (fun k _ ↦ (β + k) % (2 * s : ℤ)) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico, Z₁', Z₁] at hk ⊢
      have hmod_nn : 0 ≤ (β + k) % (2 * s : ℤ) := Int.emod_nonneg _ hpos.ne'
      have hmod_lt : (β + k) % (2 * s : ℤ) < 2 * s := Int.emod_lt_of_pos _ hpos
      have hmod2 : ((β + k) % (2 * s : ℤ)) % (2 * s : ℤ) = (β + k) % (2 * s : ℤ) :=
        Int.emod_emod _ _
      exact ⟨⟨hmod_nn, hmod_lt⟩, (hd_mod_eq _ _ hmod2).trans hk.2.1,
        (hw_mod_eq _ _ hmod2).trans hk.2.2⟩
    · intro a ha b hb heq
      simp only [Finset.mem_filter, Finset.mem_Ico, Z₁'] at ha hb
      have hsub : (a - b) % (2 * s : ℤ) = 0 := by
        have h1 : ((β + a) - (β + b)) % (2 * s : ℤ) = 0 := by
          rw [Int.sub_emod, heq, sub_self, Int.zero_emod]
        simpa [add_sub_add_left_eq_sub] using h1
      exact int_eq_of_sub_emod_zero hpos ha.1.1 ha.1.2 hb.1.1 hb.1.2 hsub
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Ico, Z₁] at hm
      let k : ℤ := (m - β) % (2 * s : ℤ)
      have hk_nn : 0 ≤ k := Int.emod_nonneg _ hpos.ne'
      have hk_lt : k < 2 * s := Int.emod_lt_of_pos _ hpos
      have hbk_mod : (β + k) % (2 * s : ℤ) = m := by
        dsimp only [k]
        rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, add_sub_cancel,
          Int.emod_eq_of_lt hm.1.1 hm.1.2]
      refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk_nn, hk_lt⟩, ?_, ?_⟩, hbk_mod⟩
      · dsimp only [d']
        rw [hd_mod_eq (β + k) m (by rw [hbk_mod, Int.emod_eq_of_lt hm.1.1 hm.1.2])]
        exact hm.2.1
      · dsimp only [w']
        rw [hw_mod_eq (β + k) m (by rw [hbk_mod, Int.emod_eq_of_lt hm.1.1 hm.1.2])]
        exact hm.2.2
  have hZ₁_bij_pairs : Z₁.card = (linkableBetweenPairs S₁ S₂).card := by
    refine Finset.card_bij (fun k _ ↦ (x k, x (k + s))) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ico, Z₁] at hk
      rw [mem_linkableBetweenPairs_iff]
      exact (hlink_iff k).mpr hk.2
    · intro a ha b hb heq
      simp only [Finset.mem_filter, Finset.mem_Ico, Z₁] at ha hb
      exact hx_inj_Ico 0 (Finset.mem_Ico.mpr ⟨ha.1.1, by omega⟩)
        (Finset.mem_Ico.mpr ⟨hb.1.1, by omega⟩) (Prod.ext_iff.mp heq).1
    · rintro ⟨v₁, v₂⟩ hp
      rw [mem_linkableBetweenPairs_iff] at hp
      obtain ⟨k, hk_ico, rfl, rfl⟩ := hpair_eq hp
      exact ⟨k, Finset.mem_filter.mpr ⟨hk_ico, (hlink_iff k).mp hp⟩, rfl⟩
  rw [← hZ₁_bij_pairs, ← hZ₁'_bij_Z₁, ← hU_bij_Z₁']
  exact hU_odd

/-- **Lemma (`la_linkable_pairs_of_two_stars`)**: Two mutually independent stars `S₁` and `S₂`
have an odd number of linkable pairs `(v₁, v₂) ∈ S₁.vertices × S₂.vertices`, and any two
distinct linkable pairs yield crossing diagonals. -/
theorem la_linkable_pairs_of_two_stars {S₁ S₂ : CyclicPolygon} (hS₁ : S₁.IsStar) (hS₂ : S₂.IsStar)
    (hindep : MutuallyIndependent S₁ S₂) :
    Odd (linkableBetweenPairs S₁ S₂).card ∧
      ∀ p₁ ∈ linkableBetweenPairs S₁ S₂, ∀ p₂ ∈ linkableBetweenPairs S₁ S₂, p₁ ≠ p₂ →
        Crosses p₁ p₂ := by
  refine ⟨?_, ?_⟩
  · obtain ⟨S₁', S₂', φ₁, φ₂, hS₁', hS₂', _, hdisj', hbij₁, hbij₂, _, _, _, hlink⟩ :=
      obs_linkable_observation hS₁ hS₂ hindep
    have hcard_eq : (linkableBetweenPairs S₁ S₂).card = (linkableBetweenPairs S₁' S₂').card := by
      refine Finset.card_bij (fun p _ ↦ (φ₁ p.1, φ₂ p.2)) ?_ ?_ ?_
      · intro ⟨a, b⟩ hab
        rw [mem_linkableBetweenPairs_iff] at hab ⊢
        exact (hlink a hab.1 b hab.2.1).mp hab
      · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
        rw [mem_linkableBetweenPairs_iff] at h₁ h₂
        rcases Prod.ext_iff.mp heq with ⟨ha, hb⟩
        exact Prod.ext (hbij₁.injOn h₁.1 h₂.1 ha) (hbij₂.injOn h₁.2.1 h₂.2.1 hb)
      · rintro ⟨a', b'⟩ hab'
        rw [mem_linkableBetweenPairs_iff] at hab'
        obtain ⟨a, ha, rfl⟩ := hbij₁.surjOn hab'.1
        obtain ⟨b, hb, rfl⟩ := hbij₂.surjOn hab'.2.1
        exact ⟨(a, b), mem_linkableBetweenPairs_iff.mpr ((hlink a ha b hb).mpr hab'), rfl⟩
    rw [hcard_eq]
    exact odd_linkableBetweenPairs_disjoint hS₁' hS₂' hdisj'
  · intro p₁ hp₁ p₂ hp₂ hne
    rw [mem_linkableBetweenPairs_iff] at hp₁ hp₂
    exact (hp₁.crosses_of_ne hS₁ hS₂ hp₂ hne).2.2

end LinkablePairsOdd

end CyclicPolygon

end Papers.arxiv_2601_14585
