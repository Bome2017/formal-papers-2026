module

public import Papers.arxiv_2604_14061.MethodOfTypes

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Cycle Rounding of Rational-Marginal Joint Distributions

This module formalizes Lemma 5 (`\label{lem:cycle-rounding}`) of Jingbo Liu, *Two-Sided Bounds for
Entropic Optimal Transport via a Rate-Distortion Integral* (`arXiv:2604.14061v1`, `CC0 1.0`):
any joint probability distribution `P` on `𝒳 × 𝒴` whose marginals are $N$-integer distributions can
be approximated entrywise within `1 / N` by an $N$-integer joint distribution `Q` with identical
marginals.

## Main declarations

* `Papers.«arxiv-2604.14061».exists_intMultiplePMF_approx`
* `Papers.«arxiv-2604.14061».exists_intMultiplePMF_approx_le`

## Source correspondence

* `ISIT2026.tex`:
  - Lemma 5 (`\label{lem:cycle-rounding}`, lines 722–728):
    `exists_intMultiplePMF_approx`, `exists_intMultiplePMF_approx_le`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2604_14061

section CouplingMatrixRounding

variable {𝒳 𝒴 : Type*} [Fintype 𝒳] [Fintype 𝒴]

private noncomputable def fracEdges (A B : 𝒳 × 𝒴 → ℝ) : Finset (𝒳 × 𝒴) := by
  classical
  exact Finset.univ.filter fun ab ↦ (Nat.floor (A ab) : ℝ) < B ab ∧ B ab < (Nat.ceil (A ab) : ℝ)

private lemma ceil_le_floor_add_one (x : ℝ) : Nat.ceil x ≤ Nat.floor x + 1 :=
  Nat.ceil_le.mpr (by push_cast; exact (Nat.lt_floor_add_one x).le)

private lemma not_mem_fracEdges_of_eq_nat {A B : 𝒳 × 𝒴 → ℝ} {ab : 𝒳 × 𝒴} {k : ℕ}
    (hk : B ab = (k : ℝ)) : ab ∉ fracEdges A B := fun h ↦ by
  classical
  simp only [fracEdges, Finset.mem_filter, Finset.mem_univ, true_and, hk, Nat.cast_lt] at h
  have := ceil_le_floor_add_one (A ab); omega

private lemma exists_nat_of_not_mem_fracEdges {A B : 𝒳 × 𝒴 → ℝ}
    (hBox : ∀ ab, (Nat.floor (A ab) : ℝ) ≤ B ab ∧ B ab ≤ (Nat.ceil (A ab) : ℝ))
    {ab : 𝒳 × 𝒴} (hab : ab ∉ fracEdges A B) : ∃ k : ℕ, B ab = (k : ℝ) := by
  classical
  simp only [fracEdges, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hab
  rcases hab with h1 | h2
  · exact ⟨Nat.floor (A ab), le_antisymm h1 (hBox ab).1⟩
  · exact ⟨Nat.ceil (A ab), le_antisymm (hBox ab).2 h2⟩

private lemma two_le_card_row_fracEdges [DecidableEq 𝒳] {A B : 𝒳 × 𝒴 → ℝ} {r : 𝒳 → ℕ}
    (hBox : ∀ ab, (Nat.floor (A ab) : ℝ) ≤ B ab ∧ B ab ≤ (Nat.ceil (A ab) : ℝ))
    (hRow : ∀ a, ∑ b, B (a, b) = (r a : ℝ)) {a : 𝒳} {b₁ : 𝒴}
    (hab₁ : (a, b₁) ∈ fracEdges A B) :
    2 ≤ ((fracEdges A B).filter fun e ↦ e.1 = a).card := by
  classical
  by_contra! hlt
  have hmem₁ : (a, b₁) ∈ (fracEdges A B).filter fun e ↦ e.1 = a :=
    Finset.mem_filter.mpr ⟨hab₁, rfl⟩
  have hsub : ∀ b ≠ b₁, (a, b) ∉ fracEdges A B := fun b hb hmem₂ ↦ by
    have h2 : (a, b) ∈ (fracEdges A B).filter fun e ↦ e.1 = a := Finset.mem_filter.mpr ⟨hmem₂, rfl⟩
    have hne : (a, b₁) ≠ (a, b) := fun h ↦ hb (Prod.ext_iff.mp h).2.symm
    have hle := Finset.card_le_card (s := {(a, b₁), (a, b)})
      (by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption)
    rw [Finset.card_pair hne] at hle; omega
  have hex : ∀ b : 𝒴, ∃ m : ℕ, (if b = b₁ then (0 : ℝ) else B (a, b)) = (m : ℝ) := fun b ↦ by
    by_cases h : b = b₁
    · exact ⟨0, by simp [h]⟩
    · obtain ⟨m, hm⟩ := exists_nat_of_not_mem_fracEdges hBox (hsub b h); exact ⟨m, by simp [h, hm]⟩
  choose k hk using hex
  have hsum_er : ∑ b ∈ Finset.univ.erase b₁, B (a, b) =
      ((∑ b ∈ Finset.univ.erase b₁, k b : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun b hb ↦ by simpa [(Finset.mem_erase.mp hb).1] using hk b
  have hB_eq : B (a, b₁) + ((∑ b ∈ Finset.univ.erase b₁, k b : ℕ) : ℝ) = (r a : ℝ) := by
    rw [← hsum_er, Finset.add_sum_erase (f := fun b ↦ B (a, b)) _ (Finset.mem_univ b₁), hRow a]
  have hB_pos : 0 < B (a, b₁) := (Nat.cast_nonneg _).trans_lt (Finset.mem_filter.mp hab₁).2.1
  have hle_r : ∑ b ∈ Finset.univ.erase b₁, k b ≤ r a := by
    exact_mod_cast (by linarith : ((∑ b ∈ Finset.univ.erase b₁, k b : ℕ) : ℝ) ≤ (r a : ℝ))
  exact not_mem_fracEdges_of_eq_nat (k := r a - ∑ b ∈ Finset.univ.erase b₁, k b)
    (by rw [Nat.cast_sub hle_r]; linarith) hab₁

private lemma two_le_card_col_fracEdges [DecidableEq 𝒴] {A B : 𝒳 × 𝒴 → ℝ} {c : 𝒴 → ℕ}
    (hBox : ∀ ab, (Nat.floor (A ab) : ℝ) ≤ B ab ∧ B ab ≤ (Nat.ceil (A ab) : ℝ))
    (hCol : ∀ b, ∑ a, B (a, b) = (c b : ℝ)) {a₁ : 𝒳} {b : 𝒴}
    (hab₁ : (a₁, b) ∈ fracEdges A B) :
    2 ≤ ((fracEdges A B).filter fun e ↦ e.2 = b).card := by
  classical
  have hswap_mem : (b, a₁) ∈ fracEdges (A ∘ Prod.swap) (B ∘ Prod.swap) := by
    simpa [fracEdges] using hab₁
  have hrow := two_le_card_row_fracEdges (fun ba ↦ hBox ba.swap) hCol hswap_mem
  have hcard : ((fracEdges (A ∘ Prod.swap) (B ∘ Prod.swap)).filter fun e ↦ e.1 = b).card =
      ((fracEdges A B).filter fun e ↦ e.2 = b).card :=
    Finset.card_bij (fun e _ ↦ e.swap) (fun ⟨b', a'⟩ h ↦ by simpa [fracEdges] using h)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun ⟨a', b'⟩ h ↦ ⟨(b', a'), by simpa [fracEdges] using h, rfl⟩)
  rwa [← hcard]

private lemma two_mul_card_image_le {α β : Type*} [DecidableEq β] (E : Finset α)
    (p : α → β) (h2 : ∀ e ∈ E, 2 ≤ (E.filter fun e' ↦ p e' = p e).card) :
    2 * (E.image p).card ≤ E.card := by
  classical
  have hE : E.card = ∑ a ∈ E.image p, (E.filter fun e ↦ p e = a).card := by
    rw [← Finset.card_biUnion (fun a₁ _ a₂ _ h12 ↦ Finset.disjoint_left.mpr fun e he1 he2 ↦
      h12 ((Finset.mem_filter.mp he1).2.symm.trans (Finset.mem_filter.mp he2).2))]
    refine congrArg Finset.card (Finset.ext fun e ↦ ?_)
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image]
    exact ⟨fun he ↦ ⟨p e, ⟨e, he, rfl⟩, he, rfl⟩, fun ⟨_, _, he, _⟩ ↦ he⟩
  calc 2 * (E.image p).card = ∑ _a ∈ E.image p, 2 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ a ∈ E.image p, (E.filter fun e ↦ p e = a).card := Finset.sum_le_sum fun a ha ↦ by
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ha; exact h2 e he
    _ = E.card := hE.symm

private def projLinearMap {α β : Type*} [DecidableEq β] (E : Finset α) (S : Finset β) (p : α → β) :
    (E → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun w s := ∑ e : E, if p e.1 = s.1 then w e else 0
  map_add' _ _ := funext fun _ ↦ by
    dsimp; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  map_smul' _ _ := funext fun _ ↦ by
    dsimp; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

private lemma exists_zero_sum_perturbation {A B : 𝒳 × 𝒴 → ℝ} {r : 𝒳 → ℕ} {c : 𝒴 → ℕ}
    (hBox : ∀ ab, (Nat.floor (A ab) : ℝ) ≤ B ab ∧ B ab ≤ (Nat.ceil (A ab) : ℝ))
    (hRow : ∀ a, ∑ b, B (a, b) = (r a : ℝ)) (hCol : ∀ b, ∑ a, B (a, b) = (c b : ℝ))
    (hne : (fracEdges A B).Nonempty) :
    ∃ δ : 𝒳 × 𝒴 → ℝ, (∀ ab ∉ fracEdges A B, δ ab = 0) ∧ (∃ ab ∈ fracEdges A B, δ ab ≠ 0) ∧
      (∀ a, ∑ b, δ (a, b) = 0) ∧ (∀ b, ∑ a, δ (a, b) = 0) := by
  classical
  set E := fracEdges A B; obtain ⟨e₀, he₀⟩ := hne
  let R := E.image Prod.fst; let C := E.image Prod.snd
  have he₀C : e₀.2 ∈ C := Finset.mem_image_of_mem Prod.snd he₀
  have h2R : 2 * R.card ≤ E.card :=
    two_mul_card_image_le E Prod.fst fun _ he ↦ two_le_card_row_fracEdges hBox hRow he
  have h2C : 2 * C.card ≤ E.card :=
    two_mul_card_image_le E Prod.snd fun _ he ↦ two_le_card_col_fracEdges hBox hCol he
  have hC_er : (C.erase e₀.2).card + 1 = C.card := Finset.card_erase_add_one he₀C
  have hfinrank : Module.finrank ℝ ((R → ℝ) × (C.erase e₀.2 → ℝ)) <
      Module.finrank ℝ (E → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe, Fintype.card_coe, Fintype.card_coe]; omega
  obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt
      (f := LinearMap.prod (projLinearMap E R Prod.fst) (projLinearMap E (C.erase e₀.2) Prod.snd))
      hfinrank)
  rw [LinearMap.mem_ker, LinearMap.prod_apply, Prod.mk_eq_zero] at hw_ker
  let δ : 𝒳 × 𝒴 → ℝ := fun ab ↦ if h : ab ∈ E then w ⟨ab, h⟩ else 0
  obtain ⟨e₁, he₁⟩ := Function.ne_iff.mp hw_ne
  have hδ_sum (P : 𝒳 × 𝒴 → Prop) :
      (∑ e : E, if P e.1 then w e else 0) = ∑ ab : 𝒳 × 𝒴, if P ab then δ ab else 0 := by
    rw [show (∑ e : E, if P e.1 then w e else 0) = ∑ ab ∈ E, if P ab then δ ab else 0 by
      rw [← Finset.sum_attach E (fun ab ↦ if P ab then δ ab else 0)]
      exact Finset.sum_congr rfl fun e _ ↦ by simp [δ, e.2]]
    exact Finset.sum_subset (Finset.subset_univ E) fun ab _ hnot ↦ by simp [δ, hnot]
  have hδ_row (a : 𝒳) : ∑ b : 𝒴, δ (a, b) = 0 := by
    rw [show ∑ b : 𝒴, δ (a, b) = ∑ e : E, if e.1.1 = a then w e else 0 by
      rw [hδ_sum (fun ab ↦ ab.1 = a), Fintype.sum_prod_type, Finset.sum_comm]; simp]
    by_cases ha : a ∈ R
    · exact congrFun hw_ker.1 ⟨a, ha⟩
    · exact Finset.sum_eq_zero fun e _ ↦ by
        simp [show e.1.1 ≠ a from fun h ↦ ha (h ▸ Finset.mem_image_of_mem Prod.fst e.2)]
  have hδ_col_ne (b : 𝒴) (hb_ne : b ≠ e₀.2) : ∑ a : 𝒳, δ (a, b) = 0 := by
    rw [show ∑ a : 𝒳, δ (a, b) = ∑ e : E, if e.1.2 = b then w e else 0 by
      rw [hδ_sum (fun ab ↦ ab.2 = b), Fintype.sum_prod_type_right, Finset.sum_comm]; simp]
    by_cases hb : b ∈ C
    · exact congrFun hw_ker.2 ⟨b, Finset.mem_erase.mpr ⟨hb_ne, hb⟩⟩
    · exact Finset.sum_eq_zero fun e _ ↦ by
        simp [show e.1.2 ≠ b from fun h ↦ hb (h ▸ Finset.mem_image_of_mem Prod.snd e.2)]
  refine ⟨δ, fun ab hab ↦ by simp [δ, hab], ⟨e₁.1, e₁.2, by simpa [δ, e₁.2] using he₁⟩, hδ_row,
    fun b ↦ ?_⟩
  by_cases hb : b = e₀.2
  · subst hb
    have htot : ∑ b' : 𝒴, ∑ a : 𝒳, δ (a, b') = 0 := by rw [Finset.sum_comm]; simp [hδ_row]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e₀.2),
      Finset.sum_eq_zero (fun b' hb' ↦ hδ_col_ne b' (Finset.mem_erase.mp hb').1), add_zero] at htot
    exact htot
  · exact hδ_col_ne b hb

private lemma exists_nat_matrix_of_card_fracEdges {A : 𝒳 × 𝒴 → ℝ} {r : 𝒳 → ℕ} {c : 𝒴 → ℕ}
    (n : ℕ) {B : 𝒳 × 𝒴 → ℝ} (hcard : (fracEdges A B).card = n)
    (hBox : ∀ ab, (Nat.floor (A ab) : ℝ) ≤ B ab ∧ B ab ≤ (Nat.ceil (A ab) : ℝ))
    (hRow : ∀ a, ∑ b, B (a, b) = (r a : ℝ)) (hCol : ∀ b, ∑ a, B (a, b) = (c b : ℝ)) :
    ∃ M : 𝒳 × 𝒴 → ℕ,
      (∀ ab, (Nat.floor (A ab) : ℝ) ≤ (M ab : ℝ) ∧ (M ab : ℝ) ≤ (Nat.ceil (A ab) : ℝ)) ∧
      (∀ a, ∑ b, M (a, b) = r a) ∧ (∀ b, ∑ a, M (a, b) = c b) := by
  classical
  induction n using Nat.strong_induction_on generalizing B with
  | ind n ih =>
    by_cases hne : (fracEdges A B).Nonempty
    · obtain ⟨δ, hδ_out, ⟨ab₀, hab₀, hδ_ne⟩, hδ_row, hδ_col⟩ :=
        exists_zero_sum_perturbation hBox hRow hCol hne
      let S := (fracEdges A B).filter fun ab ↦ δ ab ≠ 0
      let stepBound (ab : 𝒳 × 𝒴) : ℝ :=
        if 0 < δ ab then ((Nat.ceil (A ab) : ℝ) - B ab) / δ ab
        else (B ab - (Nat.floor (A ab) : ℝ)) / (-δ ab)
      obtain ⟨ab_star, hab_star_S, hmin⟩ :=
        Finset.exists_min_image S stepBound ⟨ab₀, Finset.mem_filter.mpr ⟨hab₀, hδ_ne⟩⟩
      set t := stepBound ab_star
      have ht_pos : 0 < t := by
        have hbounds := (Finset.mem_filter.mp (Finset.mem_filter.mp hab_star_S).1).2
        dsimp only [t, stepBound]; split_ifs with hpos
        · exact div_pos (sub_pos.mpr hbounds.2) hpos
        · exact div_pos (sub_pos.mpr hbounds.1)
            (neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) (Finset.mem_filter.mp hab_star_S).2))
      let B' (ab : 𝒳 × 𝒴) : ℝ := B ab + t * δ ab
      have hBox' (ab : 𝒳 × 𝒴) :
          (Nat.floor (A ab) : ℝ) ≤ B' ab ∧ B' ab ≤ (Nat.ceil (A ab) : ℝ) := by
        by_cases hδ0 : δ ab = 0
        · simp [B', hδ0, hBox ab]
        · have habE : ab ∈ fracEdges A B := by_contra fun h ↦ hδ0 (hδ_out ab h)
          have hle := hmin ab (Finset.mem_filter.mpr ⟨habE, hδ0⟩)
          dsimp only [stepBound] at hle; split_ifs at hle with hpos
          · have h1 := (le_div_iff₀ hpos).mp hle
            exact ⟨by linarith [(hBox ab).1, mul_pos ht_pos hpos], by dsimp [B']; linarith⟩
          · have hneg : 0 < -δ ab := neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hδ0)
            have h1 := (le_div_iff₀ hneg).mp hle
            exact ⟨by dsimp [B']; linarith, by linarith [(hBox ab).2, mul_pos ht_pos hneg]⟩
      have hsub_E : fracEdges A B' ⊆ fracEdges A B := fun ab hab' ↦ by
        by_contra hab_not
        have hB' : B' ab = B ab := by simp [B', hδ_out ab hab_not]
        rw [fracEdges, Finset.mem_filter, hB'] at hab'
        exact hab_not (Finset.mem_filter.mpr hab')
      have hnot_star : ab_star ∉ fracEdges A B' := by
        have hne_star := (Finset.mem_filter.mp hab_star_S).2
        by_cases hpos : 0 < δ ab_star
        · exact not_mem_fracEdges_of_eq_nat (k := Nat.ceil (A ab_star)) (by
            simp only [B', t, stepBound, hpos, ↓reduceIte, div_mul_cancel₀ _ hpos.ne']; ring)
        · exact not_mem_fracEdges_of_eq_nat (k := Nat.floor (A ab_star)) (by
            simp only [B', t, stepBound, hpos, ↓reduceIte, div_neg, neg_mul,
              div_mul_cancel₀ _ hne_star]; ring)
      have hcard_lt : (fracEdges A B').card < n := hcard ▸
        Finset.card_lt_card (Finset.ssubset_iff_of_subset hsub_E |>.mpr
          ⟨ab_star, (Finset.mem_filter.mp hab_star_S).1, hnot_star⟩)
      exact ih (fracEdges A B').card hcard_lt rfl hBox'
        (fun a ↦ by simp [B', Finset.sum_add_distrib, ← Finset.mul_sum, hδ_row a, hRow a])
        (fun b ↦ by simp [B', Finset.sum_add_distrib, ← Finset.mul_sum, hδ_col b, hCol b])
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      choose M hM using fun ab ↦
        exists_nat_of_not_mem_fracEdges hBox (by rw [hne]; exact Finset.notMem_empty ab)
      refine ⟨M, fun ab ↦ by rw [← hM ab]; exact hBox ab, fun a ↦ ?_, fun b ↦ ?_⟩
      · exact Nat.cast_injective (R := ℝ) (by
          rw [Nat.cast_sum, ← hRow a]; exact Finset.sum_congr rfl fun b _ ↦ (hM (a, b)).symm)
      · exact Nat.cast_injective (R := ℝ) (by
          rw [Nat.cast_sum, ← hCol b]; exact Finset.sum_congr rfl fun a _ ↦ (hM (a, b)).symm)

/-- **Lemma 5 (`\label{lem:cycle-rounding}`, strict `< 1 / N` form)**: for any joint probability
weight vector `P : 𝒳 × 𝒴 → ℝ` whose marginals `marginalFst P` and `marginalSnd P` are $N$-integer
distributions (`IsIntMultiplePMF N`), there exists an $N$-integer joint distribution
`P' : 𝒳 × 𝒴 → ℝ` with the exact same marginals such that
`|P' (a, b) - P (a, b)| < (N : ℝ)⁻¹` for all `(a, b) ∈ 𝒳 × 𝒴`. -/
theorem exists_intMultiplePMF_approx {N : ℕ} {P : 𝒳 × 𝒴 → ℝ}
    (hP : MeasureTheory.IsWeightVec P) (hP_fst : IsIntMultiplePMF N (marginalFst P))
    (hP_snd : IsIntMultiplePMF N (marginalSnd P)) :
    ∃ P' : 𝒳 × 𝒴 → ℝ, IsIntMultiplePMF N P' ∧ marginalFst P' = marginalFst P ∧
      marginalSnd P' = marginalSnd P ∧ ∀ ab : 𝒳 × 𝒴, |P' ab - P ab| < (N : ℝ)⁻¹ := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hP_fst.pos
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  obtain ⟨r, _, hr_eq⟩ := hP_fst.exists_count_vec
  obtain ⟨c, _, hc_eq⟩ := hP_snd.exists_count_vec
  let A : 𝒳 × 𝒴 → ℝ := fun ab ↦ (N : ℝ) * P ab
  have hA_nonneg (ab : 𝒳 × 𝒴) : 0 ≤ A ab := mul_nonneg hN_pos.le (hP.nonneg ab)
  have hA_box (ab : 𝒳 × 𝒴) : (Nat.floor (A ab) : ℝ) ≤ A ab ∧ A ab ≤ (Nat.ceil (A ab) : ℝ) :=
    ⟨Nat.floor_le (hA_nonneg ab), Nat.le_ceil (A ab)⟩
  have hA_row (a : 𝒳) : ∑ b, A (a, b) = (r a : ℝ) := by
    simp only [A, ← Finset.mul_sum, ← marginalFst_apply, hr_eq a, mul_div_cancel₀ _ hN_ne]
  have hA_col (b : 𝒴) : ∑ a, A (a, b) = (c b : ℝ) := by
    simp only [A, ← Finset.mul_sum, ← marginalSnd_apply, hc_eq b, mul_div_cancel₀ _ hN_ne]
  obtain ⟨M, hM_box, hM_row, hM_col⟩ :=
    exists_nat_matrix_of_card_fracEdges (fracEdges A A).card rfl hA_box hA_row hA_col
  let P' : 𝒳 × 𝒴 → ℝ := fun ab ↦ (M ab : ℝ) / (N : ℝ)
  have hP'_fst : marginalFst P' = marginalFst P := funext fun a ↦ by
    rw [marginalFst_apply, ← Finset.sum_div, ← Nat.cast_sum, hM_row a, ← hr_eq a]
  have hP'_snd : marginalSnd P' = marginalSnd P := funext fun b ↦ by
    rw [marginalSnd_apply, ← Finset.sum_div, ← Nat.cast_sum, hM_col b, ← hc_eq b]
  have hP'_wv : MeasureTheory.IsWeightVec P' :=
    ⟨fun ab ↦ by dsimp [P']; positivity, by
      rw [Fintype.sum_prod_type]; simp_rw [← marginalFst_apply, hP'_fst]
      exact (IsWeightVec.marginalFst hP).sum_eq_one⟩
  refine ⟨P', isIntMultiplePMF_iff.mpr ⟨hP_fst.pos, hP'_wv, fun ab ↦ ⟨M ab, rfl⟩⟩,
    hP'_fst, hP'_snd, fun ab ↦ ?_⟩
  have h_lt1 : |(M ab : ℝ) - A ab| < 1 := abs_sub_lt_iff.mpr
    ⟨by linarith [(hM_box ab).2, Nat.ceil_lt_add_one (hA_nonneg ab)],
     by linarith [(hM_box ab).1, Nat.lt_floor_add_one (A ab)]⟩
  rw [show P' ab - P ab = ((M ab : ℝ) - A ab) / (N : ℝ) by
    dsimp [P', A]; rw [sub_div, mul_div_cancel_left₀ _ hN_ne],
    abs_div, abs_of_pos hN_pos, ← one_div]
  exact div_lt_div_of_pos_right h_lt1 hN_pos

/-- **Lemma 5 (`\label{lem:cycle-rounding}`, non-strict `≤ 1 / N` form)**: direct corollary of
`exists_intMultiplePMF_approx` matching line 726 (`max_{x, y} |Q(x, y) - P(x, y)| ≤ 1 / N`). -/
theorem exists_intMultiplePMF_approx_le {N : ℕ} {P : 𝒳 × 𝒴 → ℝ}
    (hP : MeasureTheory.IsWeightVec P) (hP_fst : IsIntMultiplePMF N (marginalFst P))
    (hP_snd : IsIntMultiplePMF N (marginalSnd P)) :
    ∃ Q : 𝒳 × 𝒴 → ℝ, IsIntMultiplePMF N Q ∧ marginalFst Q = marginalFst P ∧
      marginalSnd Q = marginalSnd P ∧ ∀ ab : 𝒳 × 𝒴, |Q ab - P ab| ≤ 1 / (N : ℝ) := by
  obtain ⟨Q, hQ, hfst, hsnd, hlt⟩ := exists_intMultiplePMF_approx hP hP_fst hP_snd
  exact ⟨Q, hQ, hfst, hsnd, fun ab ↦ by rw [one_div]; exact (hlt ab).le⟩

end CouplingMatrixRounding

end Papers.arxiv_2604_14061

end
