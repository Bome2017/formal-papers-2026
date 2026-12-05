module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azem Adibelli and István Tomon, "Ramsey
   theory of low-degree semialgebraic relations", arXiv:2602.18316 (v1),
   https://arxiv.org/abs/2602.18316v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18316.Defs
public import Papers.arxiv_2602_18316.ExponentialSeq

import Papers.arxiv_2602_18316.ExtremalCombinatorics

/-!
# Bounded-Arity Subtuples, Close-Ratio Ramsey Bounds, and Dominant-Term Sign Extraction

This module formalizes `LeqTuple r D`, the Ramsey cardinality bound excluding close subtuple
ratios among exponentially separated components, and the dominant-term constant-sign and
homogeneity extraction theorems for Azem Adibelli and István Tomon, *Ramsey theory of low-degree
semialgebraic relations* (`arXiv:2602.18316v1`), under standard Lean axioms.

## Main declarations

- `LeqTuple`: bounded-arity subtuple index type `Σ l : Fin (D + 1), Fin l.1 ↪o Fin r`.
- `exists_card_bound_of_close_subtuple_ratios`, `exists_card_bound_color_zero_paper`: uniform
  cardinality bounds excluding close subtuple magnitude ratios among exponentially separated maps.
- `exists_constant_sign_of_expSeparated_decomp`, `exists_isHomogeneous_of_expSeparated_decomp`:
  dominant-term constant-sign and quasi-algebraic hypergraph homogeneity extraction.
- `exists_close_ratio_color_zero_witness_fin2`,
  `exists_mixed_sign_expSeparated_decomp_witness_fin4`: non-vacuity and separation benchmarks.

## Source correspondence

- `semialgebraic.tex`:
  - Section 4 (lines 320–328): `(d, 2, 1)` signature coloring of `S^{(4)}`, exclusion of bad
    `4`-tuples, and dominant-term sign determination (`LeqTuple`,
    `exists_constant_sign_of_expSeparated_decomp`).
  - Section 5.3 (lines 610–619, Claim 5.6): color-`0` clique size bound via Ramsey reduction to
    `[2Du]` and single-coordinate perturbation (`exists_card_bound_of_close_subtuple_ratios`,
    `exists_card_bound_color_zero_paper`).
  - Section 5.3 (lines 621–628): monochromatic ordering on `S^{(2D)}`, `x`-independent dominant
    index `I₀`, constant sign of `f(x)`, and induced homogeneous subset
    (`exists_constant_sign_of_expSeparated_decomp`,
    `exists_isHomogeneous_of_expSeparated_decomp`).
-/

public section

namespace Papers.arxiv_2602_18316

/-! ### Bounded-arity subtuple index type -/

/-- Index type for ordered subtuples of `Fin r` of arity at most `D`, pairing an arity
`l : Fin (D + 1)` with a strictly increasing embedding `Fin l.1 ↪o Fin r`. -/
abbrev LeqTuple (r D : ℕ) : Type := Σ l : Fin (D + 1), Fin l.1 ↪o Fin r

private lemma subTuple_trans {A B : Type*} [LinearOrder A] [LinearOrder B] {k d : ℕ}
    (a : Fin k ↪o A) (ι : A ↪o B) (J : Fin d ↪o Fin k) :
    (subTuple a J).trans ι = subTuple (a.trans ι) J :=
  DFunLike.ext _ _ fun _ ↦ by simp [subTuple_apply]

private lemma leqTuple_eq_iff_range_eq {k D : ℕ} {p₁ p₂ : LeqTuple k D} :
    p₁ = p₂ ↔ Set.range p₁.2 = Set.range p₂.2 := by
  refine ⟨fun h ↦ congrArg (fun p : LeqTuple k D ↦ Set.range p.2) h, fun hrange ↦ ?_⟩
  rcases p₁ with ⟨⟨l₁, hl₁⟩, J₁⟩; rcases p₂ with ⟨⟨l₂, hl₂⟩, J₂⟩
  let s₁ : Finset (Fin k) := Finset.univ.map J₁.toEmbedding
  let s₂ : Finset (Fin k) := Finset.univ.map J₂.toEmbedding
  have hcoe₁ : (s₁ : Set (Fin k)) = Set.range J₁ := by ext x; simp [s₁]
  have hcoe₂ : (s₂ : Set (Fin k)) = Set.range J₂ := by ext x; simp [s₂]
  have hs : s₁ = s₂ := Finset.coe_inj.mp (hcoe₁.trans (hrange.trans hcoe₂.symm))
  have hl : l₁ = l₂ := by
    have hc₁ : s₁.card = l₁ := by simp [s₁]
    have hc₂ : s₂.card = l₂ := by simp [s₂]
    rw [← hc₁, ← hc₂, hs]
  subst hl
  have hJ : J₁ = J₂ := (finsetCardEquivOrderEmb (Fin k) l₁).symm.injective <| by
    rw [finsetCardEquivOrderEmb_symm_apply, finsetCardEquivOrderEmb_symm_apply]
    exact Subtype.ext hs
  subst hJ; rfl

/-! ### Close-ratio subtuple Ramsey cardinality bounds -/

private def perturbCoordVal {m u : ℕ} (k₀ : Fin m) (p : Fin u) (k : Fin m) : ℕ :=
  if k = k₀ then k₀.1 * u + p.1 else k.1 * u + (u - 1)

private lemma le_perturbCoordVal {m u : ℕ} (k₀ : Fin m) (p : Fin u) (k : Fin m) :
    k.1 * u ≤ perturbCoordVal k₀ p k := by
  dsimp only [perturbCoordVal]; split_ifs with h <;> subst_vars <;> omega

private lemma perturbCoordVal_lt {m u : ℕ} (hu : 1 ≤ u) (k₀ : Fin m) (p : Fin u) (k : Fin m) :
    perturbCoordVal k₀ p k < (k.1 + 1) * u := by
  dsimp only [perturbCoordVal]; split_ifs with h
  · subst h; linarith [p.2, Nat.add_one_mul k.1 u]
  · have : u - 1 < u := by omega
    linarith [Nat.add_one_mul k.1 u]

private def perturbCoordEmb {m u : ℕ} (hu : 1 ≤ u) (k₀ : Fin m) (p : Fin u) :
    Fin m ↪o Fin (m * u) :=
  OrderEmbedding.ofStrictMono
    (fun k ↦ ⟨perturbCoordVal k₀ p k,
      (perturbCoordVal_lt hu k₀ p k).trans_le (Nat.mul_le_mul_right u k.2)⟩)
    fun k₁ k₂ hk ↦ (perturbCoordVal_lt hu k₀ p k₁).trans_le
      ((Nat.mul_le_mul_right u hk).trans (le_perturbCoordVal k₀ p k₂))

private lemma false_of_close_ratios_on_fin {D u l l' : ℕ} (hu : 1 ≤ u) {α β : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hβ_le : β ≤ α * (2 : ℝ) ^ (u - 1))
    (φ : (Fin l ↪o Fin (2 * D * u)) → ℝ) (hφ : IsExpSeparated φ)
    (ψ : (Fin l' ↪o Fin (2 * D * u)) → ℝ)
    (J : Fin l ↪o Fin (2 * D)) (J' : Fin l' ↪o Fin (2 * D))
    (k₀ : Fin (2 * D)) (hk₀J : k₀ ∈ Set.range J) (hk₀J' : k₀ ∉ Set.range J')
    (hclose : ∀ b : Fin (2 * D) ↪o Fin (2 * D * u),
      α * |φ (subTuple b J)| < |ψ (subTuple b J')| ∧
        |ψ (subTuple b J')| < β * |φ (subTuple b J)|) : False := by
  let b : Fin u → (Fin (2 * D) ↪o Fin (2 * D * u)) := perturbCoordEmb hu k₀
  let p₀ : Fin u := ⟨0, hu⟩
  have hconst_J' : ∀ p : Fin u, subTuple (b p) J' = subTuple (b p₀) J' := fun p ↦
    DFunLike.ext _ _ fun i ↦ Fin.ext <| by
      rw [subTuple_apply, subTuple_apply]
      have hne : J' i ≠ k₀ := fun hEq ↦ hk₀J' ⟨i, hEq⟩
      change perturbCoordVal k₀ p (J' i) = perturbCoordVal k₀ p₀ (J' i)
      simp [perturbCoordVal, hne]
  rcases hk₀J with ⟨i₀, hi₀⟩
  let emb : Fin u ↪ (Fin l ↪o Fin (2 * D * u)) :=
    { toFun := fun p ↦ subTuple (b p) J
      inj' := fun p₁ p₂ hEq ↦ by
        have hval := congrArg (fun g : Fin l ↪o Fin (2 * D * u) ↦ (g i₀).1) hEq
        rw [subTuple_apply, subTuple_apply, hi₀] at hval
        change perturbCoordVal k₀ p₁ k₀ = perturbCoordVal k₀ p₂ k₀ at hval
        simp only [perturbCoordVal, ↓reduceIte] at hval; exact Fin.ext (by omega) }
  obtain ⟨p₁, p₂, hsep⟩ := hφ.exists_two_pow_mul_abs_le hu emb
  change (2 : ℝ) ^ (u - 1) * |φ (subTuple (b p₁) J)| ≤ |φ (subTuple (b p₂) J)| at hsep
  have hc₁ : |ψ (subTuple (b p₀) J')| < β * |φ (subTuple (b p₁) J)| := by
    have h := (hclose (b p₁)).2; rwa [hconst_J' p₁] at h
  have hc₂ : α * |φ (subTuple (b p₂) J)| < |ψ (subTuple (b p₀) J')| := by
    have h := (hclose (b p₂)).1; rwa [hconst_J' p₂] at h
  have hc_nonneg : 0 ≤ α * |φ (subTuple (b p₂) J)| := mul_nonneg hα.le (abs_nonneg _)
  have hv₁_pos : 0 < |φ (subTuple (b p₁) J)| := by
    by_contra! hv₁_le; linarith [mul_nonpos_of_nonneg_of_nonpos hβ.le hv₁_le]
  linarith [mul_le_mul_of_nonneg_left hsep hα.le, mul_le_mul_of_nonneg_right hβ_le hv₁_pos.le]

private abbrev SubPair (r D : ℕ) : Type := Σ I : LeqTuple r D, Fin I.1.1 ↪o Fin (2 * D)

private instance instFiniteSubPair (r D : ℕ) : Finite (SubPair r D) := Finite.instSigma

private abbrev BadWitness (r D m : ℕ) : Type :=
  { w : Fin m × SubPair r D × SubPair r D //
      (⟨w.2.1.1.1, w.2.1.2⟩ : LeqTuple (2 * D) D) ≠ ⟨w.2.2.1.1, w.2.2.2⟩ }

/-- Uniform cardinality bound excluding close subtuple magnitude ratios: for every `1 ≤ D`,
`r, m : ℕ`, and positive real thresholds `0 < α` and `0 < β`, there exists `B : ℕ` such that for
every finite linear order `T` and family `σ` of exponentially separated bounded-arity tuple
functions on `T`, if every ordered `(2 * D)`-tuple `a` in `T` admits distinct `(2 * D)`-subtuple
projections `(I.1, J) ≠ (I'.1, J')` satisfying
`α * |σ j I (subTuple a J)| < |σ j I' (subTuple a J')| < β * |σ j I (subTuple a J)|` for some
`j : Fin m`, then `Fintype.card T ≤ B`. -/
theorem exists_card_bound_of_close_subtuple_ratios {D : ℕ} (hD : 1 ≤ D) (r m : ℕ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ B : ℕ,
      ∀ (T : Type*) [Fintype T] [LinearOrder T]
        (σ : Fin m → (I : LeqTuple r D) → (Fin I.1.1 ↪o T) → ℝ),
        (∀ (j : Fin m) (I : LeqTuple r D), IsExpSeparated (σ j I)) →
        (∀ a : Fin (2 * D) ↪o T,
          ∃ (j : Fin m) (I I' : LeqTuple r D)
            (J : Fin I.1.1 ↪o Fin (2 * D)) (J' : Fin I'.1.1 ↪o Fin (2 * D)),
            (⟨I.1, J⟩ : LeqTuple (2 * D) D) ≠ ⟨I'.1, J'⟩ ∧
            α * |σ j I (subTuple a J)| < |σ j I' (subTuple a J')| ∧
            |σ j I' (subTuple a J')| < β * |σ j I (subTuple a J)|) →
        Fintype.card T ≤ B := by
  classical
  let K : ℕ := ⌈β / α⌉₊
  let u : ℕ := K + 1
  have hu : 1 ≤ u := Nat.succ_pos K
  have hβ_le : β ≤ α * (2 : ℝ) ^ (u - 1) := by
    have hpow : (K : ℝ) ≤ (2 : ℝ) ^ K := by exact_mod_cast K.lt_two_pow_self.le
    have hmul := mul_le_mul_of_nonneg_left ((Nat.le_ceil (β / α)).trans hpow) hα.le
    rwa [mul_div_cancel₀ β hα.ne'] at hmul
  by_cases hneW : Nonempty (BadWitness r D m)
  · obtain ⟨C_R, _, hRamsey⟩ :=
      exists_orderedRamsey_finite_le_towerNat (BadWitness r D m) (r := 2 * D) (by omega)
    refine ⟨towerNat (2 * D) (C_R * (2 * D * u)), fun T _ _ σ hσ hall ↦ ?_⟩
    have hexW : ∀ a : Fin (2 * D) ↪o T, ∃ w : BadWitness r D m,
        α * |σ w.1.1 w.1.2.1.1 (subTuple a w.1.2.1.2)| <
          |σ w.1.1 w.1.2.2.1 (subTuple a w.1.2.2.2)| ∧
        |σ w.1.1 w.1.2.2.1 (subTuple a w.1.2.2.2)| <
          β * |σ w.1.1 w.1.2.1.1 (subTuple a w.1.2.1.2)| := fun a ↦ by
      obtain ⟨j, I, I', J, J', hne, h1, h2⟩ := hall a
      exact ⟨⟨(j, ⟨I, J⟩, ⟨I', J'⟩), hne⟩, h1, h2⟩
    let χ : (Fin (2 * D) ↪o T) → BadWitness r D m := fun a ↦ (hexW a).choose
    obtain ⟨S₀, ⟨⟨j, ⟨I, J⟩, ⟨I', J'⟩⟩, hne_pair⟩, hmono, hcardT, _⟩ := hRamsey T χ
    by_cases hS₀ : S₀.card ≤ 2 * D * u
    · exact hcardT.trans (towerNat_mono_right (Nat.mul_le_mul_left C_R hS₀))
    · push Not at hS₀
      obtain ⟨T₀, hT₀S₀, hT₀_card⟩ := Finset.exists_subset_card_eq hS₀.le
      let e₀ : Fin (2 * D * u) ↪o T := T₀.orderEmbOfFin hT₀_card
      have hclose_fin : ∀ b : Fin (2 * D) ↪o Fin (2 * D * u),
          α * |σ j I ((subTuple b J).trans e₀)| < |σ j I' ((subTuple b J').trans e₀)| ∧
          |σ j I' ((subTuple b J').trans e₀)| < β * |σ j I ((subTuple b J).trans e₀)| := fun b ↦ by
        let a' : Fin (2 * D) ↪o S₀ := OrderEmbedding.ofStrictMono
          (fun i ↦ ⟨e₀ (b i), hT₀S₀ (T₀.orderEmbOfFin_mem hT₀_card (b i))⟩)
          fun _ _ hij ↦ e₀.strictMono (b.strictMono hij)
        have ha'_eq : a'.trans (finsetSubtypeEmb S₀) = b.trans e₀ :=
          DFunLike.ext _ _ fun i ↦ by rw [RelEmbedding.trans_apply, finsetSubtypeEmb_apply]; rfl
        have hχ : (hexW (b.trans e₀)).choose = ⟨(j, ⟨I, J⟩, ⟨I', J'⟩), hne_pair⟩ := by
          change χ (b.trans e₀) = _; rw [← ha'_eq]; exact isOrderedMono_iff.mp hmono a'
        have hspec := (hexW (b.trans e₀)).choose_spec
        rw [hχ] at hspec; rwa [subTuple_trans, subTuple_trans]
      let liftEmb (l : ℕ) : (Fin l ↪o Fin (2 * D * u)) ↪ (Fin l ↪o T) :=
        ⟨fun c ↦ c.trans e₀, fun _ _ hEq ↦ DFunLike.ext _ _ fun i ↦
          e₀.injective (congrArg (fun g : Fin l ↪o T ↦ g i) hEq)⟩
      have hφ_sep := (hσ j I).comp_embedding (liftEmb I.1.1)
      have hψ_sep := (hσ j I').comp_embedding (liftEmb I'.1.1)
      have hrange_ne : Set.range J ≠ Set.range J' := fun hEq ↦
        hne_pair (leqTuple_eq_iff_range_eq.mpr hEq)
      have hex_k₀ : ∃ k₀ : Fin (2 * D),
          (k₀ ∈ Set.range J ∧ k₀ ∉ Set.range J') ∨ (k₀ ∈ Set.range J' ∧ k₀ ∉ Set.range J) := by
        by_contra hall_not
        exact hrange_ne (Set.ext fun k ↦
          ⟨fun h1 ↦ by_contra fun h2 ↦ hall_not ⟨k, Or.inl ⟨h1, h2⟩⟩,
           fun h2 ↦ by_contra fun h1 ↦ hall_not ⟨k, Or.inr ⟨h2, h1⟩⟩⟩)
      rcases hex_k₀ with ⟨k₀, ⟨hk₀J, hk₀J'⟩ | ⟨hk₀J', hk₀J⟩⟩
      · exact False.elim (false_of_close_ratios_on_fin hu hα hβ hβ_le
          (fun c ↦ σ j I (c.trans e₀)) hφ_sep (fun c ↦ σ j I' (c.trans e₀))
          J J' k₀ hk₀J hk₀J' hclose_fin)
      · have hα_inv : 0 < α⁻¹ := inv_pos.mpr hα
        have hβ_inv : 0 < β⁻¹ := inv_pos.mpr hβ
        have hinv_le : α⁻¹ ≤ β⁻¹ * (2 : ℝ) ^ (u - 1) := by
          have hm := mul_le_mul_of_nonneg_left hβ_le (mul_pos hα_inv hβ_inv).le
          have hL : α⁻¹ * β⁻¹ * β = α⁻¹ := by rw [mul_assoc, inv_mul_cancel₀ hβ.ne', mul_one]
          have hR : α⁻¹ * β⁻¹ * (α * (2 : ℝ) ^ (u - 1)) = β⁻¹ * (2 : ℝ) ^ (u - 1) := by
            rw [show α⁻¹ * β⁻¹ * (α * (2 : ℝ) ^ (u - 1)) =
              (α⁻¹ * α) * (β⁻¹ * (2 : ℝ) ^ (u - 1)) by ring, inv_mul_cancel₀ hα.ne', one_mul]
          linarith
        have hclose_swap : ∀ b : Fin (2 * D) ↪o Fin (2 * D * u),
            β⁻¹ * |σ j I' ((subTuple b J').trans e₀)| < |σ j I ((subTuple b J).trans e₀)| ∧
            |σ j I ((subTuple b J).trans e₀)| < α⁻¹ * |σ j I' ((subTuple b J').trans e₀)| :=
          fun b ↦ ⟨by have hm := mul_lt_mul_of_pos_left (hclose_fin b).2 hβ_inv
                      rwa [inv_mul_cancel_left₀ hβ.ne'] at hm,
                   by have hm := mul_lt_mul_of_pos_left (hclose_fin b).1 hα_inv
                      rwa [inv_mul_cancel_left₀ hα.ne'] at hm⟩
        exact False.elim (false_of_close_ratios_on_fin hu hβ_inv hα_inv hinv_le
          (fun c ↦ σ j I' (c.trans e₀)) hψ_sep (fun c ↦ σ j I (c.trans e₀))
          J' J k₀ hk₀J' hk₀J hclose_swap)
  · refine ⟨2 * D, fun T _ _ _ _ hall ↦ ?_⟩
    by_contra! hgt
    obtain ⟨s, _, hs_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset T))
      (n := 2 * D) (by rw [Finset.card_univ]; omega)
    obtain ⟨j, I, I', J, J', hne, _, _⟩ := hall (s.orderEmbOfFin hs_card)
    exact hneW ⟨⟨(j, ⟨I, J⟩, ⟨I', J'⟩), hne⟩⟩

/-- Specialization of `exists_card_bound_of_close_subtuple_ratios` to the thresholds
`2 * (r : ℝ) ^ (-(D : ℤ))` and `2 * (r : ℝ) ^ D` for `2 ≤ r` and `1 ≤ D`. -/
theorem exists_card_bound_color_zero_paper {D : ℕ} (hD : 1 ≤ D) {r : ℕ} (hr : 2 ≤ r) (m : ℕ) :
    ∃ B : ℕ,
      ∀ (T : Type*) [Fintype T] [LinearOrder T]
        (σ : Fin m → (I : LeqTuple r D) → (Fin I.1.1 ↪o T) → ℝ),
        (∀ (j : Fin m) (I : LeqTuple r D), IsExpSeparated (σ j I)) →
        (∀ a : Fin (2 * D) ↪o T,
          ∃ (j : Fin m) (I I' : LeqTuple r D)
            (J : Fin I.1.1 ↪o Fin (2 * D)) (J' : Fin I'.1.1 ↪o Fin (2 * D)),
            (⟨I.1, J⟩ : LeqTuple (2 * D) D) ≠ ⟨I'.1, J'⟩ ∧
            2 * (r : ℝ) ^ (-(D : ℤ)) * |σ j I (subTuple a J)| <
              |σ j I' (subTuple a J')| ∧
            |σ j I' (subTuple a J')| <
              2 * (r : ℝ) ^ D * |σ j I (subTuple a J)|) →
        Fintype.card T ≤ B := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  exact exists_card_bound_of_close_subtuple_ratios hD r m
    (mul_pos two_pos (zpow_pos hr_pos _)) (mul_pos two_pos (pow_pos hr_pos D))

/-! ### Dominant-term constant-sign and homogeneity extraction -/

private abbrev GoodProfile (r D m : ℕ) : Type :=
  (Fin m → SubPair r D → Bool × Bool) × (Fin m → SubPair r D → SubPair r D → Bool)

private instance instFiniteGoodProfile (r D m : ℕ) : Finite (GoodProfile r D m) :=
  Finite.instProd

private def isBadTuple {S : Type*} [LinearOrder S] {r D m : ℕ} (M : ℝ)
    (σ : Fin m → (I : LeqTuple r D) → (Fin I.1.1 ↪o S) → ℝ)
    (a : Fin (2 * D) ↪o S) : Prop :=
  ∃ (j : Fin m) (p p' : SubPair r D),
    (⟨p.1.1, p.2⟩ : LeqTuple (2 * D) D) ≠ ⟨p'.1.1, p'.2⟩ ∧
    M⁻¹ * |σ j p.1 (subTuple a p.2)| < |σ j p'.1 (subTuple a p'.2)| ∧
    |σ j p'.1 (subTuple a p'.2)| < M * |σ j p.1 (subTuple a p.2)|

private noncomputable def tupleProfile {S : Type*} [LinearOrder S] {r D m : ℕ}
    (σ : Fin m → (I : LeqTuple r D) → (Fin I.1.1 ↪o S) → ℝ)
    (a : Fin (2 * D) ↪o S) : GoodProfile r D m := by
  classical
  exact (fun j p ↦ (decide (σ j p.1 (subTuple a p.2) < 0), decide (σ j p.1 (subTuple a p.2) = 0)),
    fun j p p' ↦ decide (|σ j p.1 (subTuple a p.2)| ≤ |σ j p'.1 (subTuple a p'.2)|))

private noncomputable def factorThroughSuperset {r l : ℕ} (J : Fin l ↪o Fin r) (U : Finset (Fin r))
    (hJU : Finset.univ.map J.toEmbedding ⊆ U) : Fin l ↪o Fin U.card :=
  let K : Fin U.card ↪o Fin r := U.orderEmbOfFin rfl
  have hmem : ∀ t : Fin l, ∃ s : Fin U.card, K s = J t := fun t ↦ by
    have hin : J t ∈ (U : Set (Fin r)) := hJU (Finset.mem_map.mpr ⟨t, Finset.mem_univ t, rfl⟩)
    rwa [← Finset.range_orderEmbOfFin U rfl] at hin
  OrderEmbedding.ofStrictMono (fun t ↦ (hmem t).choose) fun t₁ t₂ ht ↦
    K.lt_iff_lt.mp (by rw [(hmem t₁).choose_spec, (hmem t₂).choose_spec]; exact J.strictMono ht)

private lemma factorThroughSuperset_trans {r l : ℕ} (J : Fin l ↪o Fin r) (U : Finset (Fin r))
    (hJU : Finset.univ.map J.toEmbedding ⊆ U) :
    (factorThroughSuperset J U hJU).trans (U.orderEmbOfFin rfl) = J :=
  DFunLike.ext _ _ fun t ↦ by
    change U.orderEmbOfFin rfl (Exists.choose _) = J t
    generalize_proofs _ hex; exact hex.choose_spec

private def finCastLEOrderEmb {a b : ℕ} (hab : a ≤ b) : Fin a ↪o Fin b :=
  OrderEmbedding.ofStrictMono (Fin.castLE hab) fun _ _ h ↦ h

private lemma exists_padded_tuple_of_split {S : Type*} [LinearOrder S] {n₁ D r : ℕ}
    {T₀ : Finset S} (hsplit : T₀.card = n₁ + 2 * D) (y : Fin r ↪o S)
    (hy : ∀ i : Fin r, y i ∈ Finset.univ.map (takeOrderEmb (T₀.orderEmbOfFin hsplit)).toEmbedding)
    {u_len : ℕ} (hu : u_len ≤ 2 * D) (K : Fin u_len ↪o Fin r) :
    ∃ a₀ : Fin (2 * D) ↪o T₀,
      subTuple (a₀.trans (finsetSubtypeEmb T₀)) (finCastLEOrderEmb hu) = subTuple y K := by
  let eT₀ : Fin (n₁ + 2 * D) ↪o S := T₀.orderEmbOfFin hsplit
  let padEmb : Fin (2 * D - u_len) ↪o S :=
    (finCastLEOrderEmb (by omega : 2 * D - u_len ≤ 2 * D)).trans (dropOrderEmb eT₀)
  have hlt : ∀ (t : Fin u_len) (q : Fin (2 * D - u_len)), subTuple y K t < padEmb q := fun t q ↦ by
    rcases Finset.mem_map.mp (hy (K t)) with ⟨i, _, hi⟩
    rw [subTuple_apply, ← hi]
    change takeOrderEmb eT₀ i < dropOrderEmb eT₀ (finCastLEOrderEmb _ q)
    rw [takeOrderEmb_apply, dropOrderEmb_apply]
    exact eT₀.strictMono (by
      rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
      exact lt_of_lt_of_le i.2 (Nat.le_add_right n₁ _))
  have hlen : u_len + (2 * D - u_len) = 2 * D := by omega
  let a_raw : Fin (2 * D) ↪o S :=
    (Fin.castOrderIso hlen.symm).toOrderEmbedding.trans (appendOrderEmb (subTuple y K) padEmb hlt)
  have ha_mem : ∀ k : Fin (2 * D), a_raw k ∈ T₀ := fun k ↦ by
    let k' : Fin (u_len + (2 * D - u_len)) := Fin.cast hlen.symm k
    change appendOrderEmb (subTuple y K) padEmb hlt k' ∈ T₀
    induction k' using Fin.addCases with
    | left t =>
      rw [appendOrderEmb_castAdd]
      rcases Finset.mem_map.mp (hy (K t)) with ⟨i, _, hi⟩
      rw [subTuple_apply, ← hi]
      change takeOrderEmb eT₀ i ∈ T₀; rw [takeOrderEmb_apply]
      exact T₀.orderEmbOfFin_mem hsplit (Fin.castAdd (2 * D) i)
    | right q =>
      rw [appendOrderEmb_natAdd]
      change dropOrderEmb eT₀ _ ∈ T₀; rw [dropOrderEmb_apply]
      exact T₀.orderEmbOfFin_mem hsplit (Fin.natAdd n₁ _)
  refine ⟨OrderEmbedding.ofStrictMono (fun k ↦ ⟨a_raw k, ha_mem k⟩) fun _ _ h ↦ a_raw.strictMono h,
    DFunLike.ext _ _ fun t ↦ ?_⟩
  rw [subTuple_apply, RelEmbedding.trans_apply, finsetSubtypeEmb_apply]
  change appendOrderEmb (subTuple y K) padEmb hlt
      (Fin.cast hlen.symm (finCastLEOrderEmb hu t)) = subTuple y K t
  rw [show Fin.cast hlen.symm (finCastLEOrderEmb hu t) = Fin.castAdd (2 * D - u_len) t
    from Fin.ext rfl, appendOrderEmb_castAdd]

private lemma exists_union_subPair {r D : ℕ} {I I' : LeqTuple r D} (hII' : I ≠ I') :
    ∃ (u_len : ℕ) (hu : u_len ≤ 2 * D) (K : Fin u_len ↪o Fin r)
      (J : Fin I.1.1 ↪o Fin (2 * D)) (J' : Fin I'.1.1 ↪o Fin (2 * D)),
      (⟨I.1, J⟩ : LeqTuple (2 * D) D) ≠ ⟨I'.1, J'⟩ ∧
      (∀ {S : Type*} [LinearOrder S] (a : Fin (2 * D) ↪o S) (y : Fin r ↪o S),
        subTuple a (finCastLEOrderEmb hu) = subTuple y K →
        subTuple a J = subTuple y I.2 ∧ subTuple a J' = subTuple y I'.2) := by
  let U : Finset (Fin r) := (Finset.univ.map I.2.toEmbedding) ∪ (Finset.univ.map I'.2.toEmbedding)
  have huU : U.card ≤ 2 * D := by
    have := Nat.lt_succ_iff.mp I.1.2; have := Nat.lt_succ_iff.mp I'.1.2
    exact (Finset.card_union_le _ _).trans (by simp; omega)
  let K : Fin U.card ↪o Fin r := U.orderEmbOfFin rfl
  let L : Fin I.1.1 ↪o Fin U.card := factorThroughSuperset I.2 U Finset.subset_union_left
  let L' : Fin I'.1.1 ↪o Fin U.card := factorThroughSuperset I'.2 U Finset.subset_union_right
  have hLK : L.trans K = I.2 := factorThroughSuperset_trans I.2 U _
  have hL'K : L'.trans K = I'.2 := factorThroughSuperset_trans I'.2 U _
  let J : Fin I.1.1 ↪o Fin (2 * D) := L.trans (finCastLEOrderEmb huU)
  let J' : Fin I'.1.1 ↪o Fin (2 * D) := L'.trans (finCastLEOrderEmb huU)
  refine ⟨U.card, huU, K, J, J', fun hEq ↦ hII' ?_, fun {S} _ a y hsub ↦ ?_⟩
  · rcases I with ⟨l, I₂⟩; rcases I' with ⟨l', I'₂⟩
    have hl : l = l' := congrArg Sigma.fst hEq; subst hl; dsimp only at hLK hL'K
    have hJJ' : J = J' := eq_of_heq (Sigma.mk.inj hEq).2
    have hLL' : L = L' := DFunLike.ext _ _ fun t ↦
      (finCastLEOrderEmb huU).injective (congrArg (fun g : Fin l.1 ↪o Fin (2 * D) ↦ g t) hJJ')
    rw [← hLK, ← hL'K, hLL']
  · have hproj_one : ∀ {l : ℕ} (M₀ : Fin l ↪o Fin U.card) (I₂ : Fin l ↪o Fin r),
        M₀.trans K = I₂ → subTuple a (M₀.trans (finCastLEOrderEmb huU)) = subTuple y I₂ :=
      fun M₀ I₂ hMK ↦ DFunLike.ext _ _ fun t ↦ by
        have h1 := congrArg (fun g : Fin U.card ↪o S ↦ g (M₀ t)) hsub
        rw [subTuple_apply, subTuple_apply] at h1
        rw [subTuple_apply, RelEmbedding.trans_apply, h1, subTuple_apply, ← hMK,
          RelEmbedding.trans_apply]
    exact ⟨hproj_one L I.2 hLK, hproj_one L' I'.2 hL'K⟩

private lemma decide_sum_le_zero_eq_of_gap {r D : ℕ} {v : LeqTuple r D → ℝ} {M : ℝ}
    (hM_pos : 0 < M) (hK_lt : (Fintype.card (LeqTuple r D) : ℝ) < M)
    {I₀ : LeqTuple r D} (hv₀ : v I₀ ≠ 0)
    (hgap : ∀ I : LeqTuple r D, I ≠ I₀ → M * |v I| ≤ |v I₀|) :
    decide ((∑ I : LeqTuple r D, v I) ≤ 0) = decide (v I₀ < 0) := by
  have hw_pos : 0 < |v I₀| := abs_pos.mpr hv₀
  let tail := ∑ I ∈ Finset.univ.erase I₀, v I
  have hsum_split : (∑ I : LeqTuple r D, v I) = v I₀ + tail :=
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ I₀)).symm
  have hM_tail : M * |tail| < M * |v I₀| := by
    have h1 : M * |tail| ≤ ∑ I ∈ Finset.univ.erase I₀, M * |v I| := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hM_pos.le
    have h2 : (∑ I ∈ Finset.univ.erase I₀, M * |v I|) ≤
        ((Finset.univ.erase I₀).card : ℝ) * |v I₀| :=
      (Finset.sum_le_sum fun I hI ↦ hgap I (Finset.ne_of_mem_erase hI)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul])
    have hcard_le : ((Finset.univ.erase I₀).card : ℝ) ≤ (Fintype.card (LeqTuple r D) : ℝ) := by
      exact_mod_cast Finset.card_le_univ (Finset.univ.erase I₀)
    exact (h1.trans h2).trans_lt ((mul_le_mul_of_nonneg_right hcard_le hw_pos.le).trans_lt
      (mul_lt_mul_of_pos_right hK_lt hw_pos))
  obtain ⟨htail_lo, htail_hi⟩ := abs_lt.mp (lt_of_mul_lt_mul_left hM_tail hM_pos.le)
  rw [hsum_split]
  rcases lt_trichotomy (v I₀) 0 with hneg | hzero | hpos
  · rw [abs_of_neg hneg] at htail_hi; rw [decide_eq_true (by linarith), decide_eq_true hneg]
  · exact absurd hzero hv₀
  · rw [abs_of_pos hpos] at htail_lo
    rw [decide_eq_false (by linarith), decide_eq_false (by linarith)]

/-- **Dominant-term constant-sign extraction**: for every `1 ≤ D` and `r, m : ℕ`, there exists a
constant `C ≥ 1` such that for every finite linear order `S` and every family
`σ : Fin m → (I : LeqTuple r D) → (Fin I.1.1 ↪o S) → ℝ` of exponentially separated bounded-arity
tuple functions, there exist a subset `T : Finset S` and a Boolean sign vector
`signVec : Fin m → Bool` satisfying `Fintype.card S ≤ towerNat (2 * D) (C * T.card)`,
`1 ≤ Fintype.card S → 1 ≤ T.card`, and constant `≤ 0` truth value `signVec j` of the sum
`∑ I : LeqTuple r D, σ j I (subTuple (x.trans (finsetSubtypeEmb T)) I.2)` across all
`x : Fin r ↪o T` and `j : Fin m`. -/
theorem exists_constant_sign_of_expSeparated_decomp {D : ℕ} (hD : 1 ≤ D) (r m : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (S : Type*) [Fintype S] [LinearOrder S]
        (σ : Fin m → (I : LeqTuple r D) → (Fin I.1.1 ↪o S) → ℝ),
        (∀ (j : Fin m) (I : LeqTuple r D), IsExpSeparated (σ j I)) →
        ∃ (T : Finset S) (signVec : Fin m → Bool),
          Fintype.card S ≤ towerNat (2 * D) (C * T.card) ∧
          (1 ≤ Fintype.card S → 1 ≤ T.card) ∧
          ∀ (x : Fin r ↪o T) (j : Fin m),
            decide ((∑ I : LeqTuple r D,
              σ j I (subTuple (x.trans (finsetSubtypeEmb T)) I.2)) ≤ 0) = signVec j := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · refine ⟨1, le_rfl, fun S _ _ σ _ ↦ ?_⟩
    let y₀ : Fin 0 ↪o S := OrderEmbedding.ofStrictMono Fin.elim0 fun i ↦ Fin.elim0 i
    refine ⟨Finset.univ,
      fun j ↦ decide ((∑ I : LeqTuple 0 D, σ j I (subTuple y₀ I.2)) ≤ 0), ?_, ?_, fun x _ ↦ ?_⟩
    · rw [Finset.card_univ, one_mul]; exact le_towerNat_self (2 * D) _
    · rw [Finset.card_univ]; exact id
    · rw [show x.trans (finsetSubtypeEmb Finset.univ) = y₀ from
        DFunLike.ext _ _ fun i ↦ Fin.elim0 i]
  · let K_terms : ℕ := Fintype.card (LeqTuple r D)
    let M : ℝ := 2 * (K_terms : ℝ) + 2
    have hM_pos : 0 < M := by dsimp only [M]; linarith [Nat.cast_nonneg (α := ℝ) K_terms]
    have hK_lt_M : (K_terms : ℝ) < M := by
      dsimp only [M]; linarith [Nat.cast_nonneg (α := ℝ) K_terms]
    obtain ⟨B, hB⟩ := exists_card_bound_of_close_subtuple_ratios hD r m
      (inv_pos.mpr hM_pos) hM_pos
    obtain ⟨C_R, hC_R, hRamsey⟩ :=
      exists_orderedRamsey_finite_le_towerNat (Option (GoodProfile r D m)) (r := 2 * D) (by omega)
    let B₀ : ℕ := max (B + 1) (r + 2 * D)
    let C : ℕ := C_R * max B₀ (2 * D + 1)
    have hC_pos : 1 ≤ C := Nat.mul_pos hC_R (lt_of_lt_of_le (by omega : 0 < 2 * D + 1)
      (le_max_right _ _))
    refine ⟨C, hC_pos, fun S _ _ σ hσ ↦ ?_⟩
    let χ : (Fin (2 * D) ↪o S) → Option (GoodProfile r D m) := fun a ↦
      if isBadTuple M σ a then none else some (tupleProfile σ a)
    obtain ⟨T₀, c, hmono, hcardS, hT₀_pos⟩ := hRamsey S χ
    by_cases hsmall : T₀.card < B₀
    · by_cases hS_pos : 1 ≤ Fintype.card S
      · obtain ⟨s₀, _⟩ := Finset.card_pos.mp (hT₀_pos hS_pos)
        let T : Finset S := {s₀}
        have hsub : Subsingleton (Fin r ↪o T) :=
          ⟨fun x₁ x₂ ↦ DFunLike.ext _ _ fun i ↦ Subtype.ext
            ((Finset.mem_singleton.mp (x₁ i).2).trans (Finset.mem_singleton.mp (x₂ i).2).symm)⟩
        let signVec : Fin m → Bool :=
          if hne : Nonempty (Fin r ↪o T) then
            fun j ↦ decide ((∑ I : LeqTuple r D,
              σ j I (subTuple (hne.some.trans (finsetSubtypeEmb T)) I.2)) ≤ 0)
          else fun _ ↦ true
        refine ⟨T, signVec, ?_, fun _ ↦ by simp [T], fun x _ ↦ ?_⟩
        · have hmul : C_R * T₀.card ≤ C * T.card := by
            rw [show T.card = 1 from Finset.card_singleton s₀, mul_one]
            exact Nat.mul_le_mul_left C_R (hsmall.le.trans (le_max_left B₀ (2 * D + 1)))
          exact hcardS.trans (towerNat_mono_right hmul)
        · have hne : Nonempty (Fin r ↪o T) := ⟨x⟩
          dsimp only [signVec]; simp only [hne, ↓reduceDIte]; rw [Subsingleton.elim x hne.some]
      · exact ⟨∅, fun _ ↦ true, by omega, by omega,
          fun x _ ↦ False.elim (Finset.notMem_empty _ (x ⟨0, hr⟩).2)⟩
    · push Not at hsmall
      have hB_lt : B < T₀.card := lt_of_lt_of_le (Nat.lt_succ_self B)
        ((le_max_left _ _).trans hsmall)
      have hr_add_le : r + 2 * D ≤ T₀.card := (le_max_right _ _).trans hsmall
      rcases c with _ | prof₀
      · exfalso
        let σ' : Fin m → (I : LeqTuple r D) → (Fin I.1.1 ↪o T₀) → ℝ :=
          fun j I ↦ restrictTupleFun (σ j I) T₀
        have hall_bad : ∀ a : Fin (2 * D) ↪o T₀,
            ∃ (j : Fin m) (I I' : LeqTuple r D)
              (J : Fin I.1.1 ↪o Fin (2 * D)) (J' : Fin I'.1.1 ↪o Fin (2 * D)),
              (⟨I.1, J⟩ : LeqTuple (2 * D) D) ≠ ⟨I'.1, J'⟩ ∧
              M⁻¹ * |σ' j I (subTuple a J)| < |σ' j I' (subTuple a J')| ∧
              |σ' j I' (subTuple a J')| < M * |σ' j I (subTuple a J)| := fun a ↦ by
          have hχ_none : χ (a.trans (finsetSubtypeEmb T₀)) = none := isOrderedMono_iff.mp hmono a
          dsimp only [χ] at hχ_none
          have hbad : isBadTuple M σ (a.trans (finsetSubtypeEmb T₀)) := by
            by_contra hnb; simp only [hnb, ↓reduceIte, reduceCtorEq] at hχ_none
          rcases hbad with ⟨j, ⟨I, J⟩, ⟨I', J'⟩, hne, h1, h2⟩
          refine ⟨j, I, I', J, J', hne, ?_, ?_⟩ <;> dsimp only [σ'] <;>
            rw [restrictTupleFun_apply, restrictTupleFun_apply, subTuple_trans, subTuple_trans]
          · exact h1
          · exact h2
        have hle_B := hB T₀ σ' (fun j I ↦ (hσ j I).restrictTupleFun T₀) hall_bad
        rw [Fintype.card_coe] at hle_B; omega
      · set n₁ := T₀.card - 2 * D
        have hsplit : T₀.card = n₁ + 2 * D := by omega
        let T : Finset S := Finset.univ.map (takeOrderEmb (T₀.orderEmbOfFin hsplit)).toEmbedding
        have hT_card : T.card = n₁ := by simp [T]
        have ha₀_good : ∀ a₀ : Fin (2 * D) ↪o T₀,
            ¬ isBadTuple M σ (a₀.trans (finsetSubtypeEmb T₀)) ∧
              tupleProfile σ (a₀.trans (finsetSubtypeEmb T₀)) = prof₀ := fun a₀ ↦ by
          have hχ_eq : χ (a₀.trans (finsetSubtypeEmb T₀)) = some prof₀ :=
            isOrderedMono_iff.mp hmono a₀
          dsimp only [χ] at hχ_eq; split_ifs at hχ_eq with hbad
          exact ⟨hbad, Option.some.inj hχ_eq⟩
        have hy_mem : ∀ (x : Fin r ↪o T) (i : Fin r),
            (x.trans (finsetSubtypeEmb T)) i ∈
              Finset.univ.map (takeOrderEmb (T₀.orderEmbOfFin hsplit)).toEmbedding := fun x i ↦ by
          rw [RelEmbedding.trans_apply, finsetSubtypeEmb_apply]; exact (x i).2
        have hsign_const : ∀ (j : Fin m) (I : LeqTuple r D) (x : Fin r ↪o T),
            let y := x.trans (finsetSubtypeEmb T)
            let huI : I.1.1 ≤ 2 * D := by have := Nat.lt_succ_iff.mp I.1.2; omega
            (decide (σ j I (subTuple y I.2) < 0), decide (σ j I (subTuple y I.2) = 0)) =
              prof₀.1 j ⟨I, finCastLEOrderEmb huI⟩ := by
          intro j I x y huI
          obtain ⟨a₀, ha₀_sub⟩ := exists_padded_tuple_of_split hsplit y (hy_mem x) huI I.2
          have hfst := congrArg (fun g : GoodProfile r D m ↦ g.1 j ⟨I, finCastLEOrderEmb huI⟩)
            (ha₀_good a₀).2
          dsimp only [tupleProfile] at hfst; rw [ha₀_sub] at hfst; convert hfst
        have hpair_rel : ∀ (j : Fin m) {I I' : LeqTuple r D} (hII' : I ≠ I'),
            ∃ c_ord : Bool, ∀ x : Fin r ↪o T,
              let y := x.trans (finsetSubtypeEmb T)
              decide (|σ j I (subTuple y I.2)| ≤ |σ j I' (subTuple y I'.2)|) = c_ord ∧
              ¬ (M⁻¹ * |σ j I (subTuple y I.2)| < |σ j I' (subTuple y I'.2)| ∧
                |σ j I' (subTuple y I'.2)| < M * |σ j I (subTuple y I.2)|) := by
          intro j I I' hII'
          obtain ⟨u_len, huU, K, J, J', hne_J, hproj⟩ := exists_union_subPair hII'
          refine ⟨prof₀.2 j ⟨I, J⟩ ⟨I', J'⟩, fun x ↦ ?_⟩; intro y
          obtain ⟨a₀, ha₀_sub⟩ := exists_padded_tuple_of_split hsplit y (hy_mem x) huU K
          obtain ⟨hnot_bad, hprof⟩ := ha₀_good a₀
          obtain ⟨haJ, haJ'⟩ := hproj (a₀.trans (finsetSubtypeEmb T₀)) y ha₀_sub
          have hsnd := congrArg (fun g : GoodProfile r D m ↦ g.2 j ⟨I, J⟩ ⟨I', J'⟩) hprof
          dsimp only [tupleProfile] at hsnd; rw [haJ, haJ'] at hsnd
          refine ⟨by convert hsnd, fun ⟨hc₁, hc₂⟩ ↦ hnot_bad ⟨j, ⟨I, J⟩, ⟨I', J'⟩, hne_J, ?_, ?_⟩⟩
          · dsimp only; rwa [haJ, haJ']
          · dsimp only; rwa [haJ, haJ']
        obtain ⟨s_init, _, hs_init_card⟩ :=
          Finset.exists_subset_card_eq (s := (Finset.univ : Finset T)) (n := r)
            (by rw [Finset.card_univ, Fintype.card_coe, hT_card]; omega)
        let x₀ : Fin r ↪o T := s_init.orderEmbOfFin hs_init_card
        let y₀ : Fin r ↪o S := x₀.trans (finsetSubtypeEmb T)
        let signVec : Fin m → Bool := fun j ↦
          decide ((∑ I : LeqTuple r D, σ j I (subTuple y₀ I.2)) ≤ 0)
        refine ⟨T, signVec, ?_, fun _ ↦ by omega, fun x j ↦ ?_⟩
        · have hT₀_le : T₀.card ≤ (2 * D + 1) * T.card := by rw [hsplit, hT_card]; nlinarith
          have hmul : C_R * T₀.card ≤ C * T.card :=
            (Nat.mul_le_mul_left C_R hT₀_le).trans
              ((mul_assoc C_R (2 * D + 1) T.card).symm.le.trans
                (Nat.mul_le_mul_right T.card
                  (Nat.mul_le_mul_left C_R (le_max_right B₀ (2 * D + 1)))))
          exact hcardS.trans (towerNat_mono_right hmul)
        · set y := x.trans (finsetSubtypeEmb T)
          by_cases hall_zero : ∀ I : LeqTuple r D, σ j I (subTuple y₀ I.2) = 0
          · have hy_zero : ∀ I : LeqTuple r D, σ j I (subTuple y I.2) = 0 := fun I ↦
              of_decide_eq_true ((congrArg Prod.snd ((hsign_const j I x).trans
                (hsign_const j I x₀).symm)).trans (decide_eq_true (hall_zero I)))
            dsimp only [signVec]
            rw [Finset.sum_eq_zero fun I _ ↦ hy_zero I, Finset.sum_eq_zero fun I _ ↦ hall_zero I]
          · push Not at hall_zero; rcases hall_zero with ⟨I_wit, hI_wit⟩
            obtain ⟨I₀, _, hI₀_max⟩ := Finset.exists_max_image Finset.univ
              (fun I : LeqTuple r D ↦ |σ j I (subTuple y₀ I.2)|) ⟨I_wit, Finset.mem_univ _⟩
            have hv₀_y₀_pos : 0 < |σ j I₀ (subTuple y₀ I₀.2)| :=
              lt_of_lt_of_le (abs_pos.mpr hI_wit) (hI₀_max I_wit (Finset.mem_univ _))
            have hv₀_y₀_ne : σ j I₀ (subTuple y₀ I₀.2) ≠ 0 := abs_pos.mp hv₀_y₀_pos
            have hsign_eq_I₀ := (hsign_const j I₀ x).trans (hsign_const j I₀ x₀).symm
            have hv₀_y_ne : σ j I₀ (subTuple y I₀.2) ≠ 0 := fun h0 ↦ hv₀_y₀_ne
              (of_decide_eq_true ((congrArg Prod.snd hsign_eq_I₀).symm.trans (decide_eq_true h0)))
            have hgap_at : ∀ z : Fin r ↪o T, let w := z.trans (finsetSubtypeEmb T)
                0 < |σ j I₀ (subTuple w I₀.2)| → ∀ I : LeqTuple r D, I ≠ I₀ →
                  M * |σ j I (subTuple w I.2)| ≤ |σ j I₀ (subTuple w I₀.2)| := by
              intro z w hw_pos I hI_ne
              obtain ⟨c_ord, hrel⟩ := hpair_rel j hI_ne
              have hc_true : c_ord = true :=
                (hrel x₀).1.symm.trans (decide_eq_true (hI₀_max I (Finset.mem_univ I)))
              have hle_w : |σ j I (subTuple w I.2)| ≤ |σ j I₀ (subTuple w I₀.2)| :=
                of_decide_eq_true ((hrel z).1.trans hc_true)
              by_contra! hlt_M
              refine (hrel z).2 ⟨lt_of_mul_lt_mul_left ?_ hM_pos.le, hlt_M⟩
              rw [mul_inv_cancel_left₀ hM_pos.ne']; nlinarith
            dsimp only [signVec]
            rw [decide_sum_le_zero_eq_of_gap hM_pos hK_lt_M hv₀_y_ne
                (hgap_at x (abs_pos.mpr hv₀_y_ne)),
              decide_sum_le_zero_eq_of_gap hM_pos hK_lt_M hv₀_y₀_ne (hgap_at x₀ hv₀_y₀_pos)]
            exact congrArg Prod.fst hsign_eq_I₀

/-- **Quasi-algebraic hypergraph homogeneity from exponentially separated decompositions**: for
every `1 ≤ D` and `r, m : ℕ`, there exists `C ≥ 1` such that for every finite linear order `S`,
every family `f : Fin m → (Fin r ↪o S) → ℝ`, every Boolean formula `Γ : (Fin m → Bool) → Bool`,
and every family `σ : Fin m → (I : LeqTuple r D) → (Fin I.1.1 ↪o S) → ℝ` of exponentially
separated bounded-arity tuple functions decomposing `f j x = ∑ I, σ j I (subTuple x I.2)`, there
exists a homogeneous subset `T : Finset S` of `quasiAlgebraicHypergraph S f Γ` satisfying
`Fintype.card S ≤ towerNat (2 * D) (C * T.card)` and `1 ≤ Fintype.card S → 1 ≤ T.card`. -/
theorem exists_isHomogeneous_of_expSeparated_decomp {D : ℕ} (hD : 1 ≤ D) (r m : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (S : Type*) [Fintype S] [LinearOrder S]
        (f : Fin m → (Fin r ↪o S) → ℝ) (Γ : (Fin m → Bool) → Bool)
        (σ : Fin m → (I : LeqTuple r D) → (Fin I.1.1 ↪o S) → ℝ),
        (∀ (j : Fin m) (x : Fin r ↪o S),
          f j x = ∑ I : LeqTuple r D, σ j I (subTuple x I.2)) →
        (∀ (j : Fin m) (I : LeqTuple r D), IsExpSeparated (σ j I)) →
        ∃ T : Finset S,
          IsHomogeneous (quasiAlgebraicHypergraph S f Γ) T ∧
          Fintype.card S ≤ towerNat (2 * D) (C * T.card) ∧
          (1 ≤ Fintype.card S → 1 ≤ T.card) := by
  obtain ⟨C, hC, hSign⟩ := exists_constant_sign_of_expSeparated_decomp hD r m
  refine ⟨C, hC, fun S _ _ f Γ σ hf hσ ↦ ?_⟩
  obtain ⟨T, signVec, hcard, hpos, hconst⟩ := hSign S σ hσ
  have hedge_eval : ∀ (e : Finset S) (he : e.card = r), e ⊆ T →
      (fun j : Fin m ↦ decide (f j (e.orderEmbOfFin he) ≤ 0)) = signVec := fun e he heT ↦ by
    let x : Fin r ↪o T := OrderEmbedding.ofStrictMono
      (fun i ↦ ⟨e.orderEmbOfFin he i, heT (e.orderEmbOfFin_mem he i)⟩)
      fun _ _ h ↦ (e.orderEmbOfFin he).strictMono h
    have hx : x.trans (finsetSubtypeEmb T) = e.orderEmbOfFin he :=
      DFunLike.ext _ _ fun i ↦ by rw [RelEmbedding.trans_apply, finsetSubtypeEmb_apply]; rfl
    ext j; rw [hf j (e.orderEmbOfFin he), ← hx]; exact hconst x j
  refine ⟨T, isHomogeneous_iff.mpr ?_, hcard, hpos⟩
  by_cases hΓ : Γ signVec = true
  · exact Or.inl (isClique_iff.mpr fun e he heT ↦
      mem_edges_quasiAlgebraicHypergraph_iff.mpr ⟨he, by rwa [hedge_eval e he heT]⟩)
  · refine Or.inr (TauCeti.UniformHypergraph.isStrongIndep_iff.mpr fun e he_mem heT ↦ ?_)
    obtain ⟨he, hΓe⟩ := mem_edges_quasiAlgebraicHypergraph_iff.mp he_mem
    rw [hedge_eval e he heT] at hΓe; exact hΓ hΓe

/-! ### Non-vacuity and separation benchmarks -/

private def fin0Emb (A : Type*) [LinearOrder A] : Fin 0 ↪o A :=
  OrderEmbedding.ofStrictMono Fin.elim0 fun i ↦ i.elim0

private def fin1ConstEmb {A : Type*} [LinearOrder A] (a : A) : Fin 1 ↪o A :=
  OrderEmbedding.ofStrictMono (fun _ ↦ a) fun i j hij ↦ by
    fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _)

private lemma isExpSeparated_two_pow_fin1 {n : ℕ} :
    IsExpSeparated (fun b : Fin 1 ↪o Fin n ↦ (2 : ℝ) ^ ((b 0 : Fin n) : ℕ)) := by
  let emb : (Fin 1 ↪o Fin n) ↪ Fin n :=
    ⟨fun b ↦ b 0, fun b₁ b₂ h ↦ DFunLike.ext b₁ b₂ fun i ↦ by fin_cases i; exact h⟩
  have hexp : IsExponentialSeq (fun k : Fin n ↦ (2 : ℝ) ^ (k : ℕ)) :=
    isExponentialSeq_fin_iff.mpr
      ⟨fun _ ↦ by positivity, fun _ _ ↦ by dsimp only; rw [pow_succ']⟩
  exact (isWeaklyExponentialSeq_T1_iff.mpr hexp).isExpSeparated.comp_embedding emb

/-- Non-vacuity witness on `T = Fin 2` (`D = 1, r = 2, m = 1`) showing that all hypotheses of
`exists_card_bound_color_zero_paper` are jointly satisfiable on a nonempty `2`-element linear
order, hence forcing `2 ≤ B` for every valid bound `B`. -/
theorem exists_close_ratio_color_zero_witness_fin2 :
    ∃ σ : Fin 1 → (I : LeqTuple 2 1) → (Fin I.1.1 ↪o Fin 2) → ℝ,
      (∀ (j : Fin 1) (I : LeqTuple 2 1), IsExpSeparated (σ j I)) ∧
      ∀ a : Fin (2 * 1) ↪o Fin 2,
        ∃ (j : Fin 1) (I I' : LeqTuple 2 1)
          (J : Fin I.1.1 ↪o Fin (2 * 1)) (J' : Fin I'.1.1 ↪o Fin (2 * 1)),
          (⟨I.1, J⟩ : LeqTuple (2 * 1) 1) ≠ ⟨I'.1, J'⟩ ∧
          2 * (2 : ℝ) ^ (-(1 : ℤ)) * |σ j I (subTuple a J)| <
            |σ j I' (subTuple a J')| ∧
          |σ j I' (subTuple a J')| <
            2 * (2 : ℝ) ^ 1 * |σ j I (subTuple a J)| := by
  let σ : Fin 1 → (I : LeqTuple 2 1) → (Fin I.1.1 ↪o Fin 2) → ℝ := fun _ I b ↦
    if h : I.1.1 = 1 then (2 : ℝ) ^ ((b ⟨0, by omega⟩ : Fin 2) : ℕ) else 1
  have hsep : ∀ (j : Fin 1) (I : LeqTuple 2 1), IsExpSeparated (σ j I) := fun _ ⟨⟨l, hl⟩, _⟩ ↦ by
    rcases l with _ | l
    · have : Subsingleton (Fin 0 ↪o Fin 2) := ⟨fun f g ↦ DFunLike.ext f g fun i ↦ i.elim0⟩
      exact isExpSeparated_of_subsingleton _
    · obtain rfl : l = 0 := by omega
      exact isExpSeparated_two_pow_fin1
  refine ⟨σ, hsep, fun a ↦ ?_⟩
  have ha1 : a 1 = 1 := Fin.ext (by
    have hlt : (a 0).1 < (a 1).1 := a.strictMono (by decide)
    have := (a 0).2; have := (a 1).2; omega)
  let I : LeqTuple 2 1 := ⟨⟨0, by decide⟩, fin0Emb (Fin 2)⟩
  let I' : LeqTuple 2 1 := ⟨⟨1, by decide⟩, fin1ConstEmb 1⟩
  have hne : (⟨I.1, fin0Emb (Fin 2)⟩ : LeqTuple (2 * 1) 1) ≠ ⟨I'.1, fin1ConstEmb 1⟩ := fun hEq ↦ by
    have hf := congrArg (fun p : LeqTuple 2 1 ↦ p.1.1) hEq; simp [I, I'] at hf
  have hvI : σ 0 I (subTuple a (fin0Emb (Fin 2))) = 1 := rfl
  have hvI' : σ 0 I' (subTuple a (fin1ConstEmb 1)) = 2 := by
    change (2 : ℝ) ^ ((subTuple a (fin1ConstEmb 1) 0 : Fin 2) : ℕ) = 2
    rw [subTuple_apply, show fin1ConstEmb (1 : Fin 2) 0 = 1 from rfl, ha1]; norm_num
  exact ⟨0, I, I', fin0Emb (Fin 2), fin1ConstEmb 1, hne,
    by rw [hvI, hvI']; norm_num, by rw [hvI, hvI']; norm_num⟩

/-- Non-vacuity witness on `S = Fin 4` (`D = 1, r = 2, m = 1`) for
`exists_constant_sign_of_expSeparated_decomp` and `exists_isHomogeneous_of_expSeparated_decomp`:
`f 0 x = 2 ^ (x 1) - 3` decomposes into exponentially separated bounded-arity components while
`quasiAlgebraicHypergraph (Fin 4) f (fun v ↦ v 0)` is neither a clique nor independent on
`Finset.univ`. -/
theorem exists_mixed_sign_expSeparated_decomp_witness_fin4 :
    let f : Fin 1 → (Fin 2 ↪o Fin 4) → ℝ := fun _ x ↦ (2 : ℝ) ^ ((x 1 : Fin 4) : ℕ) - 3
    (∃ σ : Fin 1 → (I : LeqTuple 2 1) → (Fin I.1.1 ↪o Fin 4) → ℝ,
      (∀ (j : Fin 1) (x : Fin 2 ↪o Fin 4),
        f j x = ∑ I : LeqTuple 2 1, σ j I (subTuple x I.2)) ∧
      (∀ (j : Fin 1) (I : LeqTuple 2 1), IsExpSeparated (σ j I))) ∧
    ¬ IsHomogeneous (quasiAlgebraicHypergraph (Fin 4) f (fun v ↦ v 0)) Finset.univ := by
  intro f
  let I₀ : LeqTuple 2 1 := ⟨⟨0, by decide⟩, fin0Emb (Fin 2)⟩
  let I₁ : LeqTuple 2 1 := ⟨⟨1, by decide⟩, fin1ConstEmb 0⟩
  let I₂ : LeqTuple 2 1 := ⟨⟨1, by decide⟩, fin1ConstEmb 1⟩
  let σ : Fin 1 → (I : LeqTuple 2 1) → (Fin I.1.1 ↪o Fin 4) → ℝ := fun _ I b ↦
    if h : I.1.1 = 1 then
      if I.2 ⟨0, by omega⟩ = 1 then (2 : ℝ) ^ ((b ⟨0, by omega⟩ : Fin 4) : ℕ) else 0
    else -3
  refine ⟨⟨σ, fun j x ↦ ?_, fun _ ⟨⟨l, hl⟩, J⟩ ↦ ?_⟩, ?_⟩
  · fin_cases j
    have huniv : (Finset.univ : Finset (LeqTuple 2 1)) = {I₀, I₁, I₂} := by
      ext ⟨⟨l, hl⟩, J⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases l with _ | l
      · left; exact Sigma.ext rfl (heq_of_eq (DFunLike.ext _ _ fun i ↦ i.elim0))
      · obtain rfl : l = 0 := by omega
        rcases Fin.eq_zero_or_eq_succ (J 0) with hJ0 | ⟨t, ht⟩
        · right; left
          exact Sigma.ext rfl (heq_of_eq (DFunLike.ext _ _ fun i ↦ by fin_cases i; exact hJ0))
        · right; right; refine Sigma.ext rfl (heq_of_eq (DFunLike.ext _ _ fun i ↦ ?_))
          fin_cases i; fin_cases t; exact ht
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have h2 : σ 0 I₂ (subTuple x I₂.2) = (2 : ℝ) ^ ((x 1 : Fin 4) : ℕ) := by
      change (2 : ℝ) ^ ((subTuple x (fin1ConstEmb 1) 0 : Fin 4) : ℕ) = _; rw [subTuple_apply]; rfl
    rw [show σ 0 I₀ (subTuple x I₀.2) = -3 from rfl, show σ 0 I₁ (subTuple x I₁.2) = 0 from rfl,
      h2]; dsimp only [f]; ring
  · rcases l with _ | l
    · have : Subsingleton (Fin 0 ↪o Fin 4) := ⟨fun f g ↦ DFunLike.ext f g fun i ↦ i.elim0⟩
      exact isExpSeparated_of_subsingleton _
    · obtain rfl : l = 0 := by omega
      by_cases hJ : J 0 = 1
      · have hEq : σ 0 ⟨⟨1, hl⟩, J⟩ = fun b ↦ (2 : ℝ) ^ ((b 0 : Fin 4) : ℕ) := by
          ext b; change (if J 0 = 1 then _ else _) = _; simp [hJ]
        rw [hEq]; exact isExpSeparated_two_pow_fin1
      · have hEq : σ 0 ⟨⟨1, hl⟩, J⟩ = fun _ ↦ (0 : ℝ) := by
          ext b; change (if J 0 = 1 then _ else _) = _; simp [hJ]
        rw [hEq]; exact isExpSeparated_const_zero
  · rw [isHomogeneous_iff]; rintro (hcl | hind)
    · let a02 : Fin 2 ↪o Fin 4 := OrderEmbedding.ofStrictMono (fun i ↦ if i = 0 then 0 else 2)
        fun i k hik ↦ by fin_cases i <;> fin_cases k <;> simp_all
      have hmem := isClique_iff.mp hcl (e := Finset.univ.map a02.toEmbedding) (by simp)
        (Finset.subset_univ _)
      rw [map_mem_edges_quasiAlgebraicHypergraph_iff] at hmem
      have hf02 : f 0 a02 = 1 := by dsimp only [f]; rw [show a02 1 = 2 from rfl]; norm_num
      simp only [hf02] at hmem; norm_num at hmem
    · let a01 : Fin 2 ↪o Fin 4 := OrderEmbedding.ofStrictMono (fun i ↦ if i = 0 then 0 else 1)
        fun i k hik ↦ by fin_cases i <;> fin_cases k <;> simp_all
      have hf01 : f 0 a01 = -1 := by dsimp only [f]; rw [show a01 1 = 1 from rfl]; norm_num
      have hedge : Finset.univ.map a01.toEmbedding ∈
          (quasiAlgebraicHypergraph (Fin 4) f (fun v ↦ v 0)).edges := by
        rw [map_mem_edges_quasiAlgebraicHypergraph_iff]; simp only [hf01]; norm_num
      exact TauCeti.UniformHypergraph.isStrongIndep_iff.mp hind _ hedge (Finset.subset_univ _)

end Papers.arxiv_2602_18316
