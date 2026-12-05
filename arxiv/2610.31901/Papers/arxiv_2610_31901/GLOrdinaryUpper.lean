module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Chau, Tai Huy Ha, Thanh Vu,
   "Associated primes and v-numbers of integral closures of powers of edge ideals",
   arXiv:2610.31901, https://arxiv.org/abs/2610.31901. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_31901.GLHall

import Mathlib.Data.Finset.Card

/-!
# Ordinary Maximal-Ideal Index Upper Bound for `G_L` (`arXiv:2610.31901`)

This module proves the upper bound `ordinaryMaximalIndex (graphGL L) ≤ L` (`lem_sGL_upper`, used in
`\label{lem:sGL}`) from Section 3 of Chau–Hà–Vu (*Associated primes and v-numbers of integral
closures of powers of edge ideals*, `arXiv:2610.31901`), by constructing the explicit colon witness
omitting `v_1, v_2` on the connecting path.

## Main declarations

- `graphGL_pow_mem_associatedPrimes`: for `L ≥ 3`, `idealOfVars (GLVert L) k ∈ Ass(S ⧸ I(G_L)^L)`.
- `lem_sGL_upper`: for `L ≥ 3`, `ordinaryMaximalIndex (graphGL L) ≤ L`.

## Source correspondence

Formalizes the upper-bound half of `\label{lem:sGL}`
(`VnumberIntegralClosures.tex:497-515`, `arXiv:2610.31901`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_31901

open MvPolynomial SimpleGraph

/-! ### Ordinary Maximal-Ideal Index Upper Bound for `G_L` -/

section OrdinaryIndexGLUpper

private def glEquivUpper (L : ℕ) : GLVert L ≃ Fin (L + 1) ⊕ Fin 2 ⊕ Fin 2 where
  toFun
    | .path i => .inl i
    | .leftOuter j => .inr (.inl j)
    | .rightOuter j => .inr (.inr j)
  invFun
    | .inl i => .path i
    | .inr (.inl j) => .leftOuter j
    | .inr (.inr j) => .rightOuter j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with i | j | j <;> rfl

private lemma mul_edge_mem_pow_succ {k : Type*} [CommRing k] {L n : ℕ}
    {c c' : GLVert L →₀ ℕ} {x y : GLVert L} (hadj : (graphGL L).Adj x y)
    (hc' : monomial c' (1 : k) ∈ (graphGL L).edgeIdeal k ^ n)
    (hle : Finsupp.single x 1 + Finsupp.single y 1 + c' ≤ c) :
    monomial c (1 : k) ∈ (graphGL L).edgeIdeal k ^ (n + 1) := by
  refine monomial_one_mem_of_le hle ?_
  rw [pow_succ', ← one_mul (1 : k), ← monomial_mul_monomial]
  exact Ideal.mul_mem_mul
    (by simpa [X, monomial_mul_monomial] using mul_X_mem_edgeIdeal_of_adj k hadj) hc'

private lemma le_add_tsub_of_le {L : ℕ} {a b : GLVert L →₀ ℕ} (h : a ≤ b) :
    a + (b - a) ≤ b := fun x ↦ by
  simp only [Finsupp.add_apply, Finsupp.tsub_apply]
  have hx := h x
  omega

private lemma tail_one_mem {k : Type*} [CommRing k] {L : ℕ} :
    ∀ d m : ℕ, (hm : m ≤ L) → L - m = d → ∀ c : GLVert L →₀ ℕ,
      1 ≤ c (.path ⟨m, by omega⟩) →
      (∀ j : ℕ, (hj : m < j ∧ j ≤ L) → 2 ≤ c (.path ⟨j, by omega⟩)) →
      1 ≤ c (.rightOuter 0) → 1 ≤ c (.rightOuter 1) →
      monomial c (1 : k) ∈ (graphGL L).edgeIdeal k ^ (d + 1) := by
  intro d
  induction d with
  | zero =>
    intro m hm hd c _ _ hr0 hr1
    have hle : Finsupp.single (GLVert.rightOuter (L := L) 0) 1 +
        Finsupp.single (.rightOuter 1) 1 + 0 ≤ c := by
      intro x; rcases x with i | j | j
      · simp
      · simp
      · fin_cases j <;> simp <;> omega
    exact mul_edge_mem_pow_succ (by simp : (graphGL L).Adj (.rightOuter 0) (.rightOuter 1))
      (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top) hle
  | succ d ih =>
    intro m hm hd c hm1 hrest hr0 hr1
    let u : GLVert L := .path ⟨m, by omega⟩
    let v : GLVert L := .path ⟨m + 1, by omega⟩
    let uv : GLVert L →₀ ℕ := Finsupp.single u 1 + Finsupp.single v 1
    let c' : GLVert L →₀ ℕ := c - uv
    have huv : u ≠ v := fun h ↦ by
      have hv := congrArg Fin.val (GLVert.path.inj h); dsimp [u, v] at hv; omega
    have huv_le : uv ≤ c := fun x ↦ by
      simp only [uv, Finsupp.add_apply]
      by_cases hxu : x = u
      · subst hxu; simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne huv]; exact hm1
      · by_cases hxv : x = v
        · subst hxv; simp only [Finsupp.single_eq_of_ne (Ne.symm huv), Finsupp.single_eq_same]
          have h2 := hrest (m + 1) ⟨by omega, by omega⟩; dsimp [v]; omega
        · simp [Finsupp.single_eq_of_ne hxu, Finsupp.single_eq_of_ne hxv]
    have hsub : monomial c' (1 : k) ∈ (graphGL L).edgeIdeal k ^ (d + 1) := by
      refine ih (m + 1) (by omega) (by omega) c' ?_ ?_ ?_ ?_
      · have h2 := hrest (m + 1) ⟨by omega, by omega⟩
        simp only [c', uv, Finsupp.tsub_apply, Finsupp.add_apply, v,
          Finsupp.single_eq_of_ne (Ne.symm huv), Finsupp.single_eq_same, zero_add]
        omega
      · intro j hj
        have hne1 : GLVert.path ⟨j, by omega⟩ ≠ u := fun h ↦ by
          have hv := congrArg Fin.val (GLVert.path.inj h); dsimp [u] at hv; omega
        have hne2 : GLVert.path ⟨j, by omega⟩ ≠ v := fun h ↦ by
          have hv := congrArg Fin.val (GLVert.path.inj h); dsimp [v] at hv; omega
        have h2 := hrest j ⟨by omega, hj.2⟩
        simp only [c', uv, Finsupp.tsub_apply, Finsupp.add_apply,
          Finsupp.single_eq_of_ne hne1, Finsupp.single_eq_of_ne hne2]
        omega
      · simp [c', uv, u, v]; omega
      · simp [c', uv, u, v]; omega
    have hadj : (graphGL L).Adj u v := (graphGL_adj_path_path L _ _).mpr (Or.inl rfl)
    exact mul_edge_mem_pow_succ hadj hsub (le_add_tsub_of_le huv_le)

private lemma tail_even_mem {k : Type*} [CommRing k] {L : ℕ} :
    ∀ d : ℕ, ∀ m : ℕ, (hm : m ≤ L) → L - m = d → ∀ c : GLVert L →₀ ℕ,
      (∀ j : ℕ, (hj : m ≤ j ∧ j ≤ L) → 2 ≤ c (.path ⟨j, by omega⟩)) →
      1 ≤ c (.rightOuter 0) → 1 ≤ c (.rightOuter 1) →
      monomial c (1 : k) ∈ (graphGL L).edgeIdeal k ^ (d + 2) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro m hm hd c hge hr0 hr1
    rcases Nat.lt_trichotomy d 1 with hd0 | hd1 | hd2
    · have hd0' : d = 0 := by omega
      have hmL : m = L := by omega
      subst hd0'
      let vL : GLVert L := .path ⟨L, Nat.lt_succ_self L⟩
      let e₁ : GLVert L →₀ ℕ := Finsupp.single vL 1 + Finsupp.single (.rightOuter 1) 1
      let c1 : GLVert L →₀ ℕ := c - e₁
      have hcL : 2 ≤ c vL := hge L ⟨by omega, le_rfl⟩
      have hneR1 : vL ≠ .rightOuter 1 := by simp [vL]
      have he1_le : e₁ ≤ c := fun x ↦ by
        simp only [e₁, Finsupp.add_apply]
        rcases x with i | j | j
        · by_cases hi : i.1 = L
          · have hxi : GLVert.path i = vL := congrArg GLVert.path (Fin.ext hi)
            rw [hxi]; simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hneR1]; omega
          · have hne : GLVert.path i ≠ vL := fun h ↦ hi (congrArg Fin.val (GLVert.path.inj h))
            simp [hne]
        · simp [vL]
        · fin_cases j
          · simp [vL]
          · simp [vL]; omega
      have hc1_step : Finsupp.single vL 1 + Finsupp.single (.rightOuter 0) 1 + 0 ≤ c1 := by
        intro x; rcases x with i | j | j
        · by_cases hi : i.1 = L
          · have hxi : GLVert.path i = vL := congrArg GLVert.path (Fin.ext hi)
            rw [hxi]; simp [c1, e₁, hneR1]; omega
          · have hne : GLVert.path i ≠ vL := fun h ↦ hi (congrArg Fin.val (GLVert.path.inj h))
            simp [c1, e₁, hne]
        · simp [c1, e₁, vL]
        · fin_cases j
          · simp [c1, e₁, vL]; omega
          · simp [c1, e₁, vL]
      have h1 : monomial c1 (1 : k) ∈ (graphGL L).edgeIdeal k ^ 1 :=
        mul_edge_mem_pow_succ (by simp [vL])
          (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top) hc1_step
      exact mul_edge_mem_pow_succ (by simp [vL]) h1 (le_add_tsub_of_le he1_le)
    · subst hd1
      let u : GLVert L := .path ⟨L - 1, by omega⟩
      let v : GLVert L := .path ⟨L, Nat.lt_succ_self L⟩
      have huv : u ≠ v := fun h ↦ by
        have hv := congrArg Fin.val (GLVert.path.inj h); dsimp [u, v] at hv; omega
      let uv : GLVert L →₀ ℕ := Finsupp.single u 1 + Finsupp.single v 1
      let c1 : GLVert L →₀ ℕ := c - uv
      let c2 : GLVert L →₀ ℕ := c1 - uv
      have hu2 : 2 ≤ c u := hge (L - 1) ⟨by omega, by omega⟩
      have hv2 : 2 ≤ c v := hge L ⟨by omega, le_rfl⟩
      have hle2 : Finsupp.single (.rightOuter 0) 1 + Finsupp.single (.rightOuter 1) 1 + 0 ≤ c2 := by
        intro x; rcases x with i | j | j
        · simp
        · simp
        · fin_cases j <;> simp [c2, c1, uv, u, v] <;> omega
      have h2 : monomial c2 (1 : k) ∈ (graphGL L).edgeIdeal k ^ 1 :=
        mul_edge_mem_pow_succ (by simp : (graphGL L).Adj (.rightOuter 0) (.rightOuter 1))
          (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top) hle2
      have huv1 : uv ≤ c1 := fun x ↦ by
        simp only [c1, uv, Finsupp.tsub_apply, Finsupp.add_apply]
        by_cases hxu : x = u
        · subst hxu
          simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne huv, add_zero]; omega
        · by_cases hxv : x = v
          · subst hxv
            simp only [Finsupp.single_eq_of_ne (Ne.symm huv), Finsupp.single_eq_same]; omega
          · simp [Finsupp.single_eq_of_ne hxu, Finsupp.single_eq_of_ne hxv]
      have huv0 : uv ≤ c := fun x ↦ by
        simp only [uv, Finsupp.add_apply]
        by_cases hxu : x = u
        · subst hxu; simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne huv]; omega
        · by_cases hxv : x = v
          · subst hxv
            simp only [Finsupp.single_eq_of_ne (Ne.symm huv), Finsupp.single_eq_same]; omega
          · simp [Finsupp.single_eq_of_ne hxu, Finsupp.single_eq_of_ne hxv]
      have hadj : (graphGL L).Adj u v :=
        (graphGL_adj_path_path L _ _).mpr (Or.inl (by dsimp; omega))
      have h1 : monomial c1 (1 : k) ∈ (graphGL L).edgeIdeal k ^ 2 :=
        mul_edge_mem_pow_succ hadj h2 (le_add_tsub_of_le huv1)
      exact mul_edge_mem_pow_succ hadj h1 (le_add_tsub_of_le huv0)
    · let u : GLVert L := .path ⟨m, by omega⟩
      let v : GLVert L := .path ⟨m + 1, by omega⟩
      have huv : u ≠ v := fun h ↦ by
        have hv := congrArg Fin.val (GLVert.path.inj h); dsimp [u, v] at hv; omega
      let uv : GLVert L →₀ ℕ := Finsupp.single u 1 + Finsupp.single v 1
      let c1 : GLVert L →₀ ℕ := c - uv
      let c2 : GLVert L →₀ ℕ := c1 - uv
      have hu2 : 2 ≤ c u := hge m ⟨le_rfl, by omega⟩
      have hv2 : 2 ≤ c v := hge (m + 1) ⟨by omega, by omega⟩
      have hsub : monomial c2 (1 : k) ∈ (graphGL L).edgeIdeal k ^ (d - 2 + 2) := by
        refine ih (d - 2) (by omega) (m + 2) (by omega) (by omega) c2 ?_ ?_ ?_
        · intro j hj
          have hne1 : GLVert.path ⟨j, by omega⟩ ≠ u := fun h ↦ by
            have hv := congrArg Fin.val (GLVert.path.inj h); dsimp [u] at hv; omega
          have hne2 : GLVert.path ⟨j, by omega⟩ ≠ v := fun h ↦ by
            have hv := congrArg Fin.val (GLVert.path.inj h); dsimp [v] at hv; omega
          have hj2 := hge j ⟨by omega, hj.2⟩
          simp only [c2, c1, uv, Finsupp.tsub_apply, Finsupp.add_apply,
            Finsupp.single_eq_of_ne hne1, Finsupp.single_eq_of_ne hne2]
          omega
        · simp [c2, c1, uv, u, v]; omega
        · simp [c2, c1, uv, u, v]; omega
      have huv1 : uv ≤ c1 := fun x ↦ by
        simp only [c1, uv, Finsupp.tsub_apply, Finsupp.add_apply]
        by_cases hxu : x = u
        · subst hxu
          simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne huv, add_zero]; omega
        · by_cases hxv : x = v
          · subst hxv; simp only [Finsupp.single_eq_of_ne (Ne.symm huv), Finsupp.single_eq_same,
              zero_add]; omega
          · simp [Finsupp.single_eq_of_ne hxu, Finsupp.single_eq_of_ne hxv]
      have huv0 : uv ≤ c := fun x ↦ by
        simp only [uv, Finsupp.add_apply]
        by_cases hxu : x = u
        · subst hxu; simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne huv]; omega
        · by_cases hxv : x = v
          · subst hxv
            simp only [Finsupp.single_eq_of_ne (Ne.symm huv), Finsupp.single_eq_same]; omega
          · simp [Finsupp.single_eq_of_ne hxu, Finsupp.single_eq_of_ne hxv]
      have hadj : (graphGL L).Adj u v := (graphGL_adj_path_path L _ _).mpr (Or.inl rfl)
      have h1 : monomial c1 (1 : k) ∈ (graphGL L).edgeIdeal k ^ (d - 2 + 3) :=
        mul_edge_mem_pow_succ hadj hsub (le_add_tsub_of_le huv1)
      have h0 := mul_edge_mem_pow_succ hadj h1 (le_add_tsub_of_le huv0)
      rwa [show d - 2 + 3 + 1 = d + 2 from by omega] at h0

private lemma prefix_to_path_even {k : Type*} [CommRing k] {L : ℕ} :
    ∀ d m j : ℕ, (hm : m ≤ j) → (hjL : j ≤ L) → j - m = d → ∀ c : GLVert L →₀ ℕ,
      (m = j → 2 ≤ c (.path ⟨j, by omega⟩)) →
      (m < j → 1 ≤ c (.path ⟨m, by omega⟩) ∧ 3 ≤ c (.path ⟨j, by omega⟩)) →
      (∀ r : ℕ, (hr : m < r ∧ r ≤ L) → 2 ≤ c (.path ⟨r, by omega⟩)) →
      1 ≤ c (.rightOuter 0) → 1 ≤ c (.rightOuter 1) →
      monomial c (1 : k) ∈ (graphGL L).edgeIdeal k ^ (L - m + 2) := by
  intro d
  induction d with
  | zero =>
    intro m j hm hjL hd c heq _ hrest hr0 hr1
    have hmj : m = j := by omega
    subst hmj
    refine tail_even_mem (L - m) m hjL rfl c (fun r hr ↦ ?_) hr0 hr1
    rcases eq_or_lt_of_le hr.1 with rfl | hlt
    · exact heq rfl
    · exact hrest r ⟨hlt, hr.2⟩
  | succ d ih =>
    intro m j hm hjL hd c _ hlt hrest hr0 hr1
    have hmj : m < j := by omega
    obtain ⟨hm1, hj3⟩ := hlt hmj
    let u : GLVert L := .path ⟨m, by omega⟩
    let v : GLVert L := .path ⟨m + 1, by omega⟩
    have huv : u ≠ v := fun h ↦ by
      have hv := congrArg Fin.val (GLVert.path.inj h); dsimp [u, v] at hv; omega
    let uv : GLVert L →₀ ℕ := Finsupp.single u 1 + Finsupp.single v 1
    let c' : GLVert L →₀ ℕ := c - uv
    have hsub : monomial c' (1 : k) ∈ (graphGL L).edgeIdeal k ^ (L - (m + 1) + 2) := by
      refine ih (m + 1) j (by omega) hjL (by omega) c' (fun heq ↦ ?_) (fun hlt' ↦ ?_)
        (fun r hr ↦ ?_) (by simp [c', uv, u, v]; omega) (by simp [c', uv, u, v]; omega)
      · have hne : GLVert.path ⟨j, by omega⟩ ≠ u := fun h ↦ by
          have hv := congrArg Fin.val (GLVert.path.inj h); dsimp [u] at hv; omega
        have heq_v : GLVert.path ⟨j, by omega⟩ = v :=
          congrArg GLVert.path (Fin.ext (by dsimp [v]; omega))
        simp only [c', uv, Finsupp.tsub_apply, Finsupp.add_apply, heq_v,
          Finsupp.single_eq_of_ne (Ne.symm huv), Finsupp.single_eq_same, zero_add]
        have h3 := heq_v ▸ hj3; omega
      · refine ⟨?_, ?_⟩
        · have hv2 := hrest (m + 1) ⟨by omega, by omega⟩
          simp only [c', uv, Finsupp.tsub_apply, Finsupp.add_apply, v,
            Finsupp.single_eq_of_ne (Ne.symm huv), Finsupp.single_eq_same, zero_add]
          omega
        · have hne1 : GLVert.path ⟨j, by omega⟩ ≠ u := fun h ↦ by
            have hv := congrArg Fin.val (GLVert.path.inj h); dsimp [u] at hv; omega
          have hne2 : GLVert.path ⟨j, by omega⟩ ≠ v := fun h ↦ by
            have hv := congrArg Fin.val (GLVert.path.inj h); dsimp [v] at hv; omega
          simp only [c', uv, Finsupp.tsub_apply, Finsupp.add_apply,
            Finsupp.single_eq_of_ne hne1, Finsupp.single_eq_of_ne hne2]
          omega
      · have hne1 : GLVert.path ⟨r, by omega⟩ ≠ u := fun h ↦ by
          have hv := congrArg Fin.val (GLVert.path.inj h); dsimp [u] at hv; omega
        have hne2 : GLVert.path ⟨r, by omega⟩ ≠ v := fun h ↦ by
          have hv := congrArg Fin.val (GLVert.path.inj h); dsimp [v] at hv; omega
        have hr2 := hrest r ⟨by omega, hr.2⟩
        simp only [c', uv, Finsupp.tsub_apply, Finsupp.add_apply,
          Finsupp.single_eq_of_ne hne1, Finsupp.single_eq_of_ne hne2]
        omega
    have huv_le : uv ≤ c := fun x ↦ by
      simp only [uv, Finsupp.add_apply]
      by_cases hxu : x = u
      · subst hxu; simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne huv]; exact hm1
      · by_cases hxv : x = v
        · subst hxv; simp only [Finsupp.single_eq_of_ne (Ne.symm huv), Finsupp.single_eq_same]
          have hv2 := hrest (m + 1) ⟨by omega, by omega⟩
          dsimp [v]; omega
        · simp [Finsupp.single_eq_of_ne hxu, Finsupp.single_eq_of_ne hxv]
    have hadj : (graphGL L).Adj u v := (graphGL_adj_path_path L _ _).mpr (Or.inl rfl)
    have hpow := mul_edge_mem_pow_succ hadj hsub (le_add_tsub_of_le huv_le)
    rwa [show L - (m + 1) + 2 + 1 = L - m + 2 from by omega] at hpow

private lemma prefix_to_rightOuter {k : Type*} [CommRing k] {L : ℕ} :
    ∀ d m : ℕ, (hm : m ≤ L) → L - m = d → ∀ (q : Fin 2) (c : GLVert L →₀ ℕ),
      1 ≤ c (.path ⟨m, by omega⟩) →
      (∀ r : ℕ, (hr : m < r ∧ r ≤ L) → 2 ≤ c (.path ⟨r, by omega⟩)) →
      2 ≤ c (.rightOuter q) → 1 ≤ c (.rightOuter (1 - q)) →
      monomial c (1 : k) ∈ (graphGL L).edgeIdeal k ^ (d + 2) := by
  intro d
  induction d with
  | zero =>
    intro m hm hd q c hm1 _ hq2 hq1
    have hmL : m = L := by omega
    let vL : GLVert L := .path ⟨m, by omega⟩
    have hne : q ≠ 1 - q := by fin_cases q <;> decide
    let e₁ : GLVert L →₀ ℕ := Finsupp.single vL 1 + Finsupp.single (.rightOuter q) 1
    let c1 : GLVert L →₀ ℕ := c - e₁
    have hle1 : Finsupp.single (.rightOuter q) 1 + Finsupp.single (.rightOuter (1 - q)) 1 + 0 ≤
        c1 := by
      intro x; rcases x with i | j | j
      · simp
      · simp
      · rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) q with rfl | rfl
        · have hq1' : 1 ≤ c (.rightOuter 1) := hq1
          rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) j with rfl | rfl
          · simp [c1, e₁, vL]; omega
          · simp [c1, e₁, vL, show (1 - 0 : Fin 2) = 1 from rfl]; omega
        · have hq1' : 1 ≤ c (.rightOuter 0) := hq1
          rcases (by decide : ∀ x : Fin 2, x = 0 ∨ x = 1) j with rfl | rfl
          · simp [c1, e₁, vL]; omega
          · simp [c1, e₁, vL]; omega
    have h1 : monomial c1 (1 : k) ∈ (graphGL L).edgeIdeal k ^ 1 :=
      mul_edge_mem_pow_succ (by simp [hne])
        (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top) hle1
    have hneR : vL ≠ .rightOuter q := by simp [vL]
    have he1_le : e₁ ≤ c := fun x ↦ by
      simp only [e₁, Finsupp.add_apply]
      by_cases hxv : x = vL
      · subst hxv; simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hneR]; exact hm1
      · by_cases hxq : x = .rightOuter q
        · subst hxq
          simp only [Finsupp.single_eq_of_ne (Ne.symm hneR), Finsupp.single_eq_same]; omega
        · simp [Finsupp.single_eq_of_ne hxv, Finsupp.single_eq_of_ne hxq]
    have hadj : (graphGL L).Adj vL (.rightOuter q) :=
      (graphGL_adj_path_rightOuter L _ q).mpr hmL
    exact mul_edge_mem_pow_succ hadj h1 (le_add_tsub_of_le he1_le)
  | succ d ih =>
    intro m hm hd q c hm1 hrest hq2 hq1
    let u : GLVert L := .path ⟨m, by omega⟩
    let v : GLVert L := .path ⟨m + 1, by omega⟩
    have huv : u ≠ v := fun h ↦ by
      have hv := congrArg Fin.val (GLVert.path.inj h); dsimp [u, v] at hv; omega
    let uv : GLVert L →₀ ℕ := Finsupp.single u 1 + Finsupp.single v 1
    let c' : GLVert L →₀ ℕ := c - uv
    have hsub : monomial c' (1 : k) ∈ (graphGL L).edgeIdeal k ^ (d + 2) := by
      refine ih (m + 1) (by omega) (by omega) q c' ?_ (fun r hr ↦ ?_) ?_ ?_
      · have hv2 := hrest (m + 1) ⟨by omega, by omega⟩
        simp only [c', uv, Finsupp.tsub_apply, Finsupp.add_apply, v,
          Finsupp.single_eq_of_ne (Ne.symm huv), Finsupp.single_eq_same, zero_add]
        omega
      · have hne1 : GLVert.path ⟨r, by omega⟩ ≠ u := fun h ↦ by
          have hv := congrArg Fin.val (GLVert.path.inj h); dsimp [u] at hv; omega
        have hne2 : GLVert.path ⟨r, by omega⟩ ≠ v := fun h ↦ by
          have hv := congrArg Fin.val (GLVert.path.inj h); dsimp [v] at hv; omega
        have hr2' := hrest r ⟨by omega, hr.2⟩
        simp only [c', uv, Finsupp.tsub_apply, Finsupp.add_apply,
          Finsupp.single_eq_of_ne hne1, Finsupp.single_eq_of_ne hne2]
        omega
      · simp [c', uv, u, v]; omega
      · simp [c', uv, u, v]; omega
    have huv_le : uv ≤ c := fun x ↦ by
      simp only [uv, Finsupp.add_apply]
      by_cases hxu : x = u
      · subst hxu; simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne huv]; exact hm1
      · by_cases hxv : x = v
        · subst hxv; simp only [Finsupp.single_eq_of_ne (Ne.symm huv), Finsupp.single_eq_same]
          have hv2 := hrest (m + 1) ⟨by omega, by omega⟩
          dsimp [v]; omega
        · simp [Finsupp.single_eq_of_ne hxu, Finsupp.single_eq_of_ne hxv]
    have hadj : (graphGL L).Adj u v := (graphGL_adj_path_path L _ _).mpr (Or.inl rfl)
    exact mul_edge_mem_pow_succ hadj hsub (le_add_tsub_of_le huv_le)

/-- Witness for `ordinaryMaximalIndex (graphGL L) ≤ L`: for `L ≥ 3`,
`idealOfVars (GLVert L) k ∈ Ass(S ⧸ I(G_L)^L)`. -/
theorem graphGL_pow_mem_associatedPrimes {k : Type*} [Field k] {L : ℕ} (hL : 3 ≤ L) :
    idealOfVars (GLVert L) k ∈
      associatedPrimes (MvPolynomial (GLVert L) k)
        (MvPolynomial (GLVert L) k ⧸ (graphGL L).edgeIdeal k ^ L) := by
  classical
  let a₀ : GLVert L →₀ ℕ := Finsupp.onFinset Finset.univ
    (fun v ↦ match v with
      | .leftOuter _ => 1
      | .rightOuter _ => 1
      | .path i => if i.1 = 0 then 1 else if i.1 = 1 ∨ i.1 = 2 then 0 else
          if i.1 = 3 then 1 else 2)
    (fun _ _ ↦ Finset.mem_univ _)
  have ha₀_val : ∀ v : GLVert L, a₀ v = match v with
      | .leftOuter _ => 1
      | .rightOuter _ => 1
      | .path i => if i.1 = 0 then 1 else if i.1 = 1 ∨ i.1 = 2 then 0 else
          if i.1 = 3 then 1 else 2 := fun _ ↦ rfl
  have ha₀_not : monomial a₀ (1 : k) ∉ (graphGL L).edgeIdeal k ^ L := by
    intro hmem
    have hmatch := (mem_edgeIdeal_pow_iff_le_matchingNumber (graphGL L) L a₀).mp hmem
    rw [le_matchingNumber_iff, cliqueUnion_two_isContained_iff] at hmatch
    obtain ⟨f, g, hf, hg, hfg, hadj⟩ := hmatch
    let T₀ : Set (GLVert L) := {GLVert.path 0, .leftOuter 0, .leftOuter 1}
    let S₀ : Finset (Fin L) := Finset.univ.filter fun i ↦ (f i).1 ∈ T₀
    let S₁ : Finset (Fin L) := Finset.univ.filter fun i ↦ (f i).1 ∉ T₀
    have hdisj_LR : ∀ x y : GLVert L, x ∈ T₀ → (graphGL L).Adj x y → a₀ y ≠ 0 → y ∈ T₀ := by
      intro x y hx hxy hy0
      rcases hx with rfl | rfl | rfl
      · rcases y with i | j | j
        · simp only [graphGL_adj_path_path, Fin.val_zero, zero_add] at hxy
          have hi1 : i.1 = 1 := by omega
          exfalso; apply hy0; simp [ha₀_val, hi1]
        · fin_cases j <;> simp [T₀]
        · simp only [graphGL_adj_path_rightOuter, Fin.val_zero] at hxy; omega
      · rcases y with i | j | j
        · simp only [graphGL_adj_leftOuter_path] at hxy
          left; exact congrArg GLVert.path (Fin.ext hxy)
        · fin_cases j <;> simp [T₀]
        · simp at hxy
      · rcases y with i | j | j
        · simp only [graphGL_adj_leftOuter_path] at hxy
          left; exact congrArg GLVert.path (Fin.ext hxy)
        · fin_cases j <;> simp [T₀]
        · simp at hxy
    have hS₀_le : 2 * S₀.card ≤ 3 := by
      let B := (Finset.univ : Finset (Σ v : GLVert L, Fin (a₀ v))).filter fun x ↦ x.1 ∈ T₀
      let ψ : S₀ ⊕ S₀ → B := fun s ↦ match s with
        | .inl i => ⟨f i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp i.2).2⟩⟩
        | .inr i => ⟨g i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have h1 : (f i.1).1 ∈ T₀ := (Finset.mem_filter.mp i.2).2
            have had := (parallelGraph_adj (graphGL L) a₀ _ _).mp (hadj i.1)
            have hne0 : a₀ (g i.1).1 ≠ 0 := by have := (g i.1).2.2; omega
            exact hdisj_LR _ _ h1 had hne0⟩⟩
      have hinj : Function.Injective ψ := by
        rintro (i | i) (j | j) hij
        · congr 1; exact Subtype.ext (hf (congrArg Subtype.val hij))
        · exact False.elim (hfg i.1 j.1 (congrArg Subtype.val hij))
        · exact False.elim (hfg j.1 i.1 (congrArg Subtype.val hij).symm)
        · congr 1; exact Subtype.ext (hg (congrArg Subtype.val hij))
      have hcard := Fintype.card_le_of_injective ψ hinj
      simp only [Fintype.card_sum, Fintype.card_coe] at hcard
      have hB_le : B.card ≤ 3 := by
        let T₀f : Finset (GLVert L) := {.path 0, .leftOuter 0, .leftOuter 1}
        have hmap : ∀ x ∈ B, x.1 ∈ T₀f := fun x hx ↦ by
          have hxT : x.1 ∈ T₀ := (Finset.mem_filter.mp hx).2
          simpa [T₀f, T₀] using hxT
        have hinj_fst : Set.InjOn Sigma.fst (B : Set (Σ v : GLVert L, Fin (a₀ v))) := by
          intro x hx y hy hxy
          have hxT : x.1 ∈ T₀ := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
          simp only [T₀, Set.mem_insert_iff, Set.mem_singleton_iff] at hxT
          have ha1 : a₀ x.1 = 1 := by
            rcases hxT with h | h | h <;> rw [h] <;> simp [ha₀_val]
          have hax : a₀ y.1 = 1 := hxy ▸ ha1
          have h2 : x.2.1 = y.2.1 := by
            have hx2 := x.2.2; have hy2 := y.2.2
            omega
          exact Sigma.ext hxy ((Fin.heq_ext_iff (congrArg a₀ hxy)).mpr h2)
        have hT₀f_le : T₀f.card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
            (by simp)))
        exact (Finset.card_le_card_of_injOn Sigma.fst hmap hinj_fst).trans hT₀f_le
      omega
    have hS₁_le : 2 * S₁.card ≤ 2 * L - 3 := by
      let B := (Finset.univ : Finset (Σ v : GLVert L, Fin (a₀ v))).filter fun x ↦ x.1 ∉ T₀
      let ψ : S₁ ⊕ S₁ → B := fun s ↦ match s with
        | .inl i => ⟨f i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp i.2).2⟩⟩
        | .inr i => ⟨g i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hgT ↦ by
            have had := (parallelGraph_adj (graphGL L) a₀ _ _).mp (hadj i.1)
            have hne0 : a₀ (f i.1).1 ≠ 0 := by have := (f i.1).2.2; omega
            exact (Finset.mem_filter.mp i.2).2 (hdisj_LR _ _ hgT had.symm hne0)⟩⟩
      have hinj : Function.Injective ψ := by
        rintro (i | i) (j | j) hij
        · congr 1; exact Subtype.ext (hf (congrArg Subtype.val hij))
        · exact False.elim (hfg i.1 j.1 (congrArg Subtype.val hij))
        · exact False.elim (hfg j.1 i.1 (congrArg Subtype.val hij).symm)
        · congr 1; exact Subtype.ext (hg (congrArg Subtype.val hij))
      have hcard := Fintype.card_le_of_injective ψ hinj
      simp only [Fintype.card_sum, Fintype.card_coe] at hcard
      have hB_eq : B.card = (∑ v ∈ Finset.univ.filter (· ∉ T₀), a₀ v) := by
        let fib : GLVert L → Finset (Σ v : GLVert L, Fin (a₀ v)) := fun v ↦
          Finset.univ.image fun i : Fin (a₀ v) ↦ ⟨v, i⟩
        have hdis : B = (Finset.univ.filter (· ∉ T₀)).biUnion fib := by
          ext ⟨v, i⟩
          simp only [B, fib, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
            Finset.mem_image]
          refine ⟨fun hv ↦ ⟨v, hv, i, rfl⟩, ?_⟩
          rintro ⟨w, hw, j, hj⟩
          have hwv : w = v := congrArg Sigma.fst hj
          exact hwv ▸ hw
        have hfib_card : ∀ v : GLVert L, (fib v).card = a₀ v := fun v ↦ by
          dsimp only [fib]
          rw [Finset.card_image_of_injective _ fun i j h ↦
            Fin.ext (Fin.val_eq_of_eq (eq_of_heq (Sigma.ext_iff.mp h).2)),
            Finset.card_univ, Fintype.card_fin]
        rw [hdis, Finset.card_biUnion]
        · exact Finset.sum_congr rfl fun v _ ↦ hfib_card v
        · intro u _ v _ huv; dsimp [Function.onFun]; rw [Finset.disjoint_left]
          rintro x hx1 hx2; simp only [fib, Finset.mem_image] at hx1 hx2
          obtain ⟨_, _, rfl⟩ := hx1; obtain ⟨_, _, h⟩ := hx2
          exact huv (congrArg Sigma.fst h).symm
      have hsumB : (∑ v ∈ Finset.univ.filter (· ∉ T₀), a₀ v) ≤ 2 * L - 3 := by
        have htot : ∑ v : GLVert L, a₀ v = 2 * L := by
          rw [Fintype.sum_equiv (glEquivUpper L) a₀ (fun y ↦ a₀ ((glEquivUpper L).symm y))
            (fun _ ↦ by simp)]
          rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
          have hP : ∑ i : Fin (L + 1), a₀ (.path i) = 2 * L - 4 := by
            have hsplit : ∑ i : Fin (L + 1), a₀ (.path i) =
                ∑ i ∈ Finset.univ.filter (fun i : Fin (L + 1) ↦ 3 ≤ i.1), a₀ (.path i) +
                  ∑ i ∈ Finset.univ.filter (fun i : Fin (L + 1) ↦ i.1 < 3), a₀ (.path i) := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
                (fun i : Fin (L + 1) ↦ 3 ≤ i.1)]
              congr 2; ext; simp
            have hlt3 : ∑ i ∈ Finset.univ.filter (fun i : Fin (L + 1) ↦ i.1 < 3), a₀ (.path i) =
                1 := by
              have hs : Finset.univ.filter (fun i : Fin (L + 1) ↦ i.1 < 3) =
                  {0, ⟨1, by omega⟩, ⟨2, by omega⟩} := by
                ext i
                have hi := i.2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
                omega
              rw [hs, Finset.sum_insert (by simp [Fin.ext_iff]),
                Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_singleton]
              simp [ha₀_val]
            have h3_in : (⟨3, by omega⟩ : Fin (L + 1)) ∈
                Finset.univ.filter (fun i : Fin (L + 1) ↦ 3 ≤ i.1) := by simp
            have hge3 : ∑ i ∈ Finset.univ.filter (fun i : Fin (L + 1) ↦ 3 ≤ i.1), a₀ (.path i) =
                1 + 2 * (L - 3) := by
              rw [← Finset.add_sum_erase _ _ h3_in]
              have hval3 : a₀ (.path ⟨3, by omega⟩) = 1 := by simp [ha₀_val]
              have hrest : ∑ i ∈ (Finset.univ.filter (fun i : Fin (L + 1) ↦ 3 ≤ i.1)).erase
                  ⟨3, by omega⟩, a₀ (.path i) =
                  ∑ _i ∈ (Finset.univ.filter (fun i : Fin (L + 1) ↦ 3 ≤ i.1)).erase
                    ⟨3, by omega⟩, 2 :=
                Finset.sum_congr rfl fun i hi ↦ by
                  have hne := (Finset.mem_erase.mp hi).1
                  have h3 := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
                  have hi3 : i.1 ≠ 3 := fun h ↦ hne (Fin.ext h)
                  have hi0 : i.1 ≠ 0 := by omega
                  have hi12 : ¬ (i.1 = 1 ∨ i.1 = 2) := by omega
                  simp [ha₀_val, hi0, hi12, hi3]
              have hcard_ge3 : (Finset.univ.filter (fun i : Fin (L + 1) ↦ 3 ≤ i.1)).card =
                  L - 2 := by
                have hbij : Finset.univ.filter (fun i : Fin (L + 1) ↦ 3 ≤ i.1) =
                    (Finset.Ico 3 (L + 1)).attach.image fun k ↦
                      ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩ := by
                  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                    Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
                  exact ⟨fun hi ↦ ⟨i.1, ⟨hi, i.2⟩, rfl⟩, fun ⟨k, hk, h⟩ ↦ by subst h; exact hk.1⟩
                rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext
                  (congrArg Fin.val h)), Finset.card_attach, Nat.card_Ico]; omega
              rw [hval3, hrest, Finset.sum_const, Finset.card_erase_of_mem h3_in, hcard_ge3,
                smul_eq_mul]
              omega
            omega
          have hL0 : ∑ j : Fin 2, a₀ (.leftOuter j) = 2 := by simp [ha₀_val]
          have hR0 : ∑ j : Fin 2, a₀ (.rightOuter j) = 2 := by simp [ha₀_val]
          change (∑ i : Fin (L + 1), a₀ (.path i)) +
            ((∑ j : Fin 2, a₀ (.leftOuter j)) + ∑ j : Fin 2, a₀ (.rightOuter j)) = 2 * L
          rw [hP, hL0, hR0]
          omega
        have hT0 : ∑ v ∈ Finset.univ.filter (· ∈ T₀), a₀ v = 3 := by
          have hs : Finset.univ.filter (· ∈ T₀) = {.path 0, .leftOuter 0, .leftOuter 1} := by
            ext x; simp [T₀]
          rw [hs, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
          simp [ha₀_val]
        have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (GLVert L))
          (· ∈ T₀) (f := a₀)
        omega
      omega
    have hcard_L : L = S₀.card + S₁.card := by
      have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin L)))
        (fun i ↦ (f i).1 ∈ T₀)
      simpa [Finset.card_univ, Fintype.card_fin] using h.symm
    omega
  have ha₀_mul : ∀ w : GLVert L,
      monomial (a₀ + Finsupp.single w 1) (1 : k) ∈ (graphGL L).edgeIdeal k ^ L := by
    intro w
    let c := a₀ + Finsupp.single w 1
    have hpow_add : ∀ {n m : ℕ} {c₁ c₂ : GLVert L →₀ ℕ},
        monomial c₁ (1 : k) ∈ (graphGL L).edgeIdeal k ^ n →
        monomial c₂ (1 : k) ∈ (graphGL L).edgeIdeal k ^ m →
        c₁ + c₂ ≤ c → monomial c (1 : k) ∈ (graphGL L).edgeIdeal k ^ (n + m) := by
      intro n m c₁ c₂ h1 h2 hle
      refine monomial_one_mem_of_le hle ?_
      rw [pow_add, ← one_mul (1 : k), ← monomial_mul_monomial]
      exact Ideal.mul_mem_mul h1 h2
    rcases w with i | j | j
    · by_cases hi0 : i.1 = 0
      · have hi_eq : GLVert.path i = GLVert.path 0 := congrArg GLVert.path (Fin.ext hi0)
        let cL : GLVert L →₀ ℕ := Finsupp.single (.path 0) 2 +
          Finsupp.single (.leftOuter 0) 1 + Finsupp.single (.leftOuter 1) 1
        let cR : GLVert L →₀ ℕ := c - cL
        have hcL : monomial cL (1 : k) ∈ (graphGL L).edgeIdeal k ^ 2 := by
          have h1 : monomial (Finsupp.single (GLVert.path (L := L) 0) 1 +
              Finsupp.single (.leftOuter 1) 1) (1 : k) ∈ (graphGL L).edgeIdeal k ^ 1 := by
            simpa [X, monomial_mul_monomial, pow_one] using
              mul_X_mem_edgeIdeal_of_adj k (by simp : (graphGL L).Adj (.path 0) (.leftOuter 1))
          refine mul_edge_mem_pow_succ (by simp : (graphGL L).Adj (.path 0) (.leftOuter 0)) h1 ?_
          intro x; rcases x with r | q | q
          · by_cases hr0 : r = 0
            · subst hr0; simp [cL]
            · simp [cL, hr0]
          · fin_cases q <;> simp [cL]
          · simp [cL]
        have hcR : monomial cR (1 : k) ∈ (graphGL L).edgeIdeal k ^ (L - 3 + 1) := by
          refine tail_one_mem (L - 3) 3 (by omega) rfl cR ?_ ?_ ?_ ?_
          · have hne0 : GLVert.path (⟨3, by omega⟩ : Fin (L + 1)) ≠ .path 0 := fun h ↦ by
              have hv := congrArg Fin.val (GLVert.path.inj h); simp at hv
            simp [cR, cL, c, ha₀_val, hne0, hi_eq]
          · intro r hr
            have hne0 : GLVert.path (⟨r, by omega⟩ : Fin (L + 1)) ≠ .path 0 := fun h ↦ by
              have hv := congrArg Fin.val (GLVert.path.inj h); simp at hv; omega
            simp [cR, cL, c, ha₀_val, hne0, hi_eq, show r ≠ 0 by omega, show r ≠ 3 by omega,
              show ¬ (r = 1 ∨ r = 2) by omega]
          · simp [cR, cL, c, ha₀_val, hi_eq]
          · simp [cR, cL, c, ha₀_val, hi_eq]
        have hcL_le : cL ≤ c := fun x ↦ by
          rcases x with r | q | q
          · by_cases hr0 : GLVert.path r = .path 0
            · rw [hr0]; simp [cL, c, ha₀_val, hi_eq]
            · simp [cL, hr0]
          · fin_cases q <;> simp [cL, c, ha₀_val]
          · simp [cL]
        have hres := hpow_add hcL hcR (le_add_tsub_of_le hcL_le)
        rw [show 2 + (L - 3 + 1) = L from by omega] at hres
        exact hres
      · by_cases hi1 : i.1 = 1
        · let cL : GLVert L →₀ ℕ := Finsupp.single (.path 0) 1 + Finsupp.single (.path i) 1 +
            Finsupp.single (.leftOuter 0) 1 + Finsupp.single (.leftOuter 1) 1
          let cR : GLVert L →₀ ℕ := c - cL
          have hcL : monomial cL (1 : k) ∈ (graphGL L).edgeIdeal k ^ 2 := by
            have h1 : monomial (Finsupp.single (GLVert.leftOuter (L := L) 0) 1 +
                Finsupp.single (.leftOuter 1) 1) (1 : k) ∈ (graphGL L).edgeIdeal k ^ 1 := by
              simpa [X, monomial_mul_monomial, pow_one] using
                mul_X_mem_edgeIdeal_of_adj k
                  (by simp : (graphGL L).Adj (.leftOuter 0) (.leftOuter 1))
            refine mul_edge_mem_pow_succ (by simp [hi1] : (graphGL L).Adj (.path i) (.path 0)) h1 ?_
            intro x; simp [cL, Finsupp.add_apply, Finsupp.single_apply]; omega
          have hne_i0 : GLVert.path i ≠ .path 0 := fun h ↦
            hi0 (congrArg Fin.val (GLVert.path.inj h))
          have hne_i3 : ∀ r, 3 ≤ r → (hrL : r ≤ L) →
              (GLVert.path ⟨r, by omega⟩ : GLVert L) ≠ .path i :=
            fun r hr _ h ↦ by
              have hv := congrArg Fin.val (GLVert.path.inj h)
              dsimp at hv; omega
          have hcR : monomial cR (1 : k) ∈ (graphGL L).edgeIdeal k ^ (L - 3 + 1) := by
            refine tail_one_mem (L - 3) 3 (by omega) rfl cR ?_ ?_ ?_ ?_
            · have hne0 : GLVert.path (⟨3, by omega⟩ : Fin (L + 1)) ≠ .path 0 := fun h ↦ by
                have hv := congrArg Fin.val (GLVert.path.inj h); simp at hv
              simp [cR, cL, c, ha₀_val, hne0, (hne_i3 3 le_rfl hL).symm]
            · intro r hr
              have hne0 : GLVert.path (⟨r, by omega⟩ : Fin (L + 1)) ≠ .path 0 := fun h ↦ by
                have hv := congrArg Fin.val (GLVert.path.inj h); simp at hv; omega
              simp [cR, cL, c, ha₀_val, hne0, (hne_i3 r (by omega) hr.2).symm,
                show r ≠ 0 by omega, show r ≠ 3 by omega, show ¬ (r = 1 ∨ r = 2) by omega]
            · simp [cR, cL, c, ha₀_val]
            · simp [cR, cL, c, ha₀_val]
          have hcL_le : cL ≤ c := fun x ↦ by
            dsimp only [c]
            by_cases hxi : x = .path i
            · subst hxi; simp [cL, ha₀_val, hi1, hne_i0]
            · by_cases hx0 : x = .path 0
              · subst hx0; simp [cL, ha₀_val]
              · rcases x with r | q | q
                · simp [cL, ha₀_val, hx0, hxi]
                · fin_cases q <;> simp [cL, ha₀_val]
                · simp [cL]
          have hres := hpow_add hcL hcR (le_add_tsub_of_le hcL_le)
          rw [show 2 + (L - 3 + 1) = L from by omega] at hres
          exact hres
        · by_cases hi2 : i.1 = 2
          · let cL : GLVert L →₀ ℕ := Finsupp.single (.leftOuter 0) 1 +
              Finsupp.single (.leftOuter 1) 1 +
              (Finsupp.single (.path i) 1 + Finsupp.single (.path ⟨3, by omega⟩) 1)
            let cR : GLVert L →₀ ℕ := c - cL
            have hcL : monomial cL (1 : k) ∈ (graphGL L).edgeIdeal k ^ 2 := by
              have h1 : monomial (Finsupp.single (GLVert.leftOuter (L := L) 0) 1 +
                  Finsupp.single (.leftOuter 1) 1) (1 : k) ∈ (graphGL L).edgeIdeal k ^ 1 := by
                simpa [X, monomial_mul_monomial, pow_one] using
                  mul_X_mem_edgeIdeal_of_adj k
                    (by simp : (graphGL L).Adj (.leftOuter 0) (.leftOuter 1))
              refine mul_edge_mem_pow_succ
                (by simp [hi2] : (graphGL L).Adj (.path i) (.path ⟨3, by omega⟩)) h1 ?_
              intro x; simp [cL, Finsupp.add_apply, Finsupp.single_apply]; omega
            have hne_i3 : GLVert.path i ≠ .path ⟨3, by omega⟩ := fun h ↦ by
              have hv := congrArg Fin.val (GLVert.path.inj h)
              dsimp at hv; omega
            have hcR : monomial cR (1 : k) ∈ (graphGL L).edgeIdeal k ^ (L - 2) := by
              rcases eq_or_lt_of_le hL with hL3 | hL4
              · have hcR1 : monomial cR (1 : k) ∈ (graphGL L).edgeIdeal k ^ 1 := by
                  refine mul_edge_mem_pow_succ (c' := (0 : GLVert L →₀ ℕ))
                    (by simp : (graphGL L).Adj (.rightOuter 0) (.rightOuter 1))
                    (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top) ?_
                  intro x; rcases x with r | q | q
                  · simp
                  · simp
                  · fin_cases q <;> simp [cR, cL, c, ha₀_val]
                rw [show L - 2 = 1 from by omega]; exact hcR1
              · have hcR2 : monomial cR (1 : k) ∈ (graphGL L).edgeIdeal k ^ (L - 4 + 2) := by
                  refine tail_even_mem (L - 4) 4 (by omega) rfl cR ?_ ?_ ?_
                  · intro r hr
                    have hne1 : (GLVert.path ⟨r, by omega⟩ : GLVert L) ≠ .path i := fun h ↦ by
                      have hv := congrArg Fin.val (GLVert.path.inj h)
                      dsimp at hv; omega
                    simp [cR, cL, c, ha₀_val, hne1, show r ≠ 0 by omega,
                      show ¬ (r = 1 ∨ r = 2) by omega, show r ≠ 3 by omega]
                  · simp [cR, cL, c, ha₀_val]
                  · simp [cR, cL, c, ha₀_val]
                rw [show L - 4 + 2 = L - 2 from by omega] at hcR2; exact hcR2
            have hcL_le : cL ≤ c := fun x ↦ by
              dsimp only [c]
              rcases x with r | q | q
              · by_cases hri : GLVert.path r = .path i
                · rw [hri]; simp [cL, ha₀_val, hi2, hne_i3]
                · by_cases hr3 : GLVert.path r = .path ⟨3, by omega⟩
                  · rw [hr3]; simp [cL, ha₀_val, Ne.symm hne_i3]
                  · simp [cL, hri, hr3]
              · fin_cases q <;> simp [cL, ha₀_val]
              · simp [cL]
            have hres := hpow_add hcL hcR (le_add_tsub_of_le hcL_le)
            rw [show 2 + (L - 2) = L from by omega] at hres
            exact hres
          · have hi3 : 3 ≤ i.1 := by omega
            let cL : GLVert L →₀ ℕ :=
              Finsupp.single (.leftOuter 0) 1 + Finsupp.single (.leftOuter 1) 1
            let cR : GLVert L →₀ ℕ := c - cL
            have hcL : monomial cL (1 : k) ∈ (graphGL L).edgeIdeal k ^ 1 := by
              simpa [X, monomial_mul_monomial, pow_one, cL] using
                mul_X_mem_edgeIdeal_of_adj k
                  (by simp : (graphGL L).Adj (.leftOuter 0) (.leftOuter 1))
            have hcR : monomial cR (1 : k) ∈ (graphGL L).edgeIdeal k ^ (L - 3 + 2) := by
              refine prefix_to_path_even (i.1 - 3) 3 i.1 hi3 (by omega) rfl cR ?_ ?_ ?_ ?_ ?_
              · intro h3
                have hi_eq : GLVert.path i = .path ⟨3, by omega⟩ :=
                  congrArg GLVert.path (Fin.ext h3.symm)
                simp [cR, cL, c, ha₀_val, hi_eq]
              · intro h3lt
                refine ⟨?_, ?_⟩
                · simp [cR, cL, c, ha₀_val]
                · have hne : (⟨i.1, by omega⟩ : Fin (L + 1)) = i := Fin.ext rfl
                  simp [cR, cL, c, ha₀_val, hne, show i.1 ≠ 0 by omega,
                    show ¬ (i.1 = 1 ∨ i.1 = 2) by omega, show i.1 ≠ 3 by omega]
              · intro r hr
                simp [cR, cL, c, ha₀_val, show r ≠ 0 by omega,
                  show ¬ (r = 1 ∨ r = 2) by omega, show r ≠ 3 by omega]
              · simp [cR, cL, c, ha₀_val]
              · simp [cR, cL, c, ha₀_val]
            have hcL_le : cL ≤ c := fun x ↦ by
              rcases x with r | q | q
              · simp [cL]
              · fin_cases q <;> simp [cL, c, ha₀_val]
              · simp [cL]
            have hres := hpow_add hcL hcR (le_add_tsub_of_le hcL_le)
            rw [show 1 + (L - 3 + 2) = L from by omega] at hres
            exact hres
    · let cL : GLVert L →₀ ℕ := Finsupp.single (.path 0) 1 + Finsupp.single (.leftOuter j) 2 +
        Finsupp.single (.leftOuter (1 - j)) 1
      let cR : GLVert L →₀ ℕ := c - cL
      have hne_j : j ≠ 1 - j := by fin_cases j <;> decide
      have hcL : monomial cL (1 : k) ∈ (graphGL L).edgeIdeal k ^ 2 := by
        have h1 : monomial (Finsupp.single (GLVert.leftOuter (L := L) j) 1 +
            Finsupp.single (.leftOuter (1 - j)) 1) (1 : k) ∈ (graphGL L).edgeIdeal k ^ 1 := by
          simpa [X, monomial_mul_monomial, pow_one] using
            mul_X_mem_edgeIdeal_of_adj k (by simp [hne_j] :
              (graphGL L).Adj (.leftOuter j) (.leftOuter (1 - j)))
        refine mul_edge_mem_pow_succ (by simp : (graphGL L).Adj (.path 0) (.leftOuter j)) h1 ?_
        intro x; rcases x with r | q | q
        · simp [cL, Finsupp.add_apply, Finsupp.single_apply]
        · fin_cases j <;> fin_cases q <;> simp [cL, Finsupp.add_apply]
        · simp [cL]
      have hcR : monomial cR (1 : k) ∈ (graphGL L).edgeIdeal k ^ (L - 3 + 1) := by
        refine tail_one_mem (L - 3) 3 (by omega) rfl cR ?_ ?_ ?_ ?_
        · simp [cR, cL, c, ha₀_val]
        · intro r hr
          simp [cR, cL, c, ha₀_val, show r ≠ 0 by omega, show ¬ (r = 1 ∨ r = 2) by omega,
            show r ≠ 3 by omega]
        · simp [cR, cL, c, ha₀_val]
        · simp [cR, cL, c, ha₀_val]
      have hcL_le : cL ≤ c := fun x ↦ by
        rcases x with r | q | q
        · by_cases hr0 : r = 0
          · have : GLVert.path r = .path 0 := congrArg GLVert.path hr0
            rw [this]; simp [cL, c, ha₀_val]
          · simp [cL, show GLVert.path r ≠ .path 0 from fun h ↦ hr0 (Fin.ext (congrArg Fin.val
              (GLVert.path.inj h)))]
        · fin_cases j <;> fin_cases q <;> simp [cL, c, ha₀_val]
        · simp [cL]
      have hres := hpow_add hcL hcR (le_add_tsub_of_le hcL_le)
      rw [show 2 + (L - 3 + 1) = L from by omega] at hres
      exact hres
    · let cL : GLVert L →₀ ℕ := Finsupp.single (.leftOuter 0) 1 + Finsupp.single (.leftOuter 1) 1
      let cR : GLVert L →₀ ℕ := c - cL
      have hcL : monomial cL (1 : k) ∈ (graphGL L).edgeIdeal k ^ 1 := by
        simpa [X, monomial_mul_monomial, pow_one, cL] using
          mul_X_mem_edgeIdeal_of_adj k
            (by simp : (graphGL L).Adj (.leftOuter 0) (.leftOuter 1))
      have hcR : monomial cR (1 : k) ∈ (graphGL L).edgeIdeal k ^ (L - 3 + 2) := by
        refine prefix_to_rightOuter (L - 3) 3 (by omega) rfl j cR ?_ ?_ ?_ ?_
        · simp [cR, cL, c, ha₀_val]
        · intro r hr
          simp [cR, cL, c, ha₀_val, show r ≠ 0 by omega, show ¬ (r = 1 ∨ r = 2) by omega,
            show r ≠ 3 by omega]
        · simp [cR, cL, c, ha₀_val]
        · have hne : 1 - j ≠ j := by fin_cases j <;> decide
          simp [cR, cL, c, ha₀_val, hne]
      have hcL_le : cL ≤ c := fun x ↦ by
        rcases x with r | q | q
        · simp [cL]
        · fin_cases q <;> simp [cL, c, ha₀_val]
        · simp [cL]
      have hres := hpow_add hcL hcR (le_add_tsub_of_le hcL_le)
      rw [show 1 + (L - 3 + 2) = L from by omega] at hres
      exact hres
  exact mem_associatedPrimes_of_colon_eq_gl
    (colon_monomial_eq_idealOfVars_gl ((isMonomialIdeal_edgeIdeal (R := k) (graphGL L)).pow L)
      ha₀_not ha₀_mul)

/-- Upper bound for `\iota_{\mathrm{ord}}(G_L)`: for `L ≥ 3`,
`ordinaryMaximalIndex (graphGL L) ≤ L`. -/
theorem lem_sGL_upper {k : Type*} [Field k] {L : ℕ} (hL : 3 ≤ L) :
    ordinaryMaximalIndex (k := k) (graphGL L) ≤ L :=
  ordinaryMaximalIndex_le (by omega) (graphGL_pow_mem_associatedPrimes hL)

end OrdinaryIndexGLUpper

end Papers.arxiv_2610_31901
