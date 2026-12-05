module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajay Kumar, Rajiv Kumar, Paramhans
   Kushwaha, "The Waldschmidt constant of square-free principal Borel ideals", arXiv:2609.32524,
   https://arxiv.org/abs/2609.32524. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32524.Defs

/-!
# Upper Bound on the Waldschmidt Constant of Square-Free Principal Borel Ideals

This module formalizes the `i_1 = 1` variable-shift reduction (together with the concrete ambient
polynomial-ring counterexample when Borel moves into `x_1` remain allowed), the conditional upper
bound and equality criterion for the Waldschmidt constant of a square-free principal Borel ideal,
and the infinite family witnessing equality. All results use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_32524

open MvPolynomial

/-! ### 1. First-variable reduction and ambient-ring counterexample -/

section ShiftPredReduction

/-- Shift a subset `σ : Finset (Fin n)` down by `1` after deleting index `0`. -/
def shiftPredFinset {n : ℕ} (σ : Finset (Fin n)) : Finset (Fin (n - 1)) :=
  (Finset.univ : Finset (Fin (n - 1))).filter fun x ↦
    (⟨x.1 + 1, Nat.add_lt_of_lt_sub x.2⟩ : Fin n) ∈ σ

/-- Definitional unfolding of `shiftPredFinset`. -/
lemma shiftPredFinset_def {n : ℕ} (σ : Finset (Fin n)) :
    shiftPredFinset σ =
      (Finset.univ : Finset (Fin (n - 1))).filter fun x ↦
        (⟨x.1 + 1, Nat.add_lt_of_lt_sub x.2⟩ : Fin n) ∈ σ := by rfl

/-- Membership characterization for `shiftPredFinset`. -/
@[simp] theorem mem_shiftPredFinset_iff {n : ℕ} (σ : Finset (Fin n)) (x : Fin (n - 1)) :
    x ∈ shiftPredFinset σ ↔ (⟨x.1 + 1, Nat.add_lt_of_lt_sub x.2⟩ : Fin n) ∈ σ := by
  rw [shiftPredFinset_def, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ x)

private def liftSucc {n : ℕ} (x : Fin (n - 1)) : Fin n :=
  ⟨x.1 + 1, Nat.add_lt_of_lt_sub x.2⟩

private lemma liftSucc_strictMono {n : ℕ} : StrictMono (@liftSucc n) :=
  fun _ _ h ↦ Fin.lt_def.mpr (Nat.add_lt_add_right (Fin.lt_def.mp h) 1)

private lemma liftSucc_injective {n : ℕ} : Function.Injective (@liftSucc n) :=
  liftSucc_strictMono.injective

private lemma liftSucc_ne_zero {n : ℕ} [NeZero n] (x : Fin (n - 1)) : liftSucc x ≠ 0 := by
  intro h; have := congrArg Fin.val h; simp [liftSucc] at this

private def liftSuccFinset {n : ℕ} (C' : Finset (Fin (n - 1))) : Finset (Fin n) :=
  C'.image liftSucc

private lemma mem_liftSuccFinset_iff {n : ℕ} {C' : Finset (Fin (n - 1))} {v : Fin n} :
    v ∈ liftSuccFinset C' ↔ ∃ x ∈ C', liftSucc x = v :=
  Finset.mem_image

private lemma zero_notMem_liftSuccFinset {n : ℕ} [NeZero n] (C' : Finset (Fin (n - 1))) :
    (0 : Fin n) ∉ liftSuccFinset C' := by
  intro h; obtain ⟨x, _, hx⟩ := mem_liftSuccFinset_iff.mp h; exact liftSucc_ne_zero x hx

private lemma shiftPredFinset_liftSuccFinset {n : ℕ} (C' : Finset (Fin (n - 1))) :
    shiftPredFinset (liftSuccFinset C') = C' := by
  ext x; simp only [mem_shiftPredFinset_iff, mem_liftSuccFinset_iff]
  refine ⟨?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rintro ⟨y, hy, hyx⟩
  have : y = x := liftSucc_injective (Fin.ext (congrArg Fin.val hyx))
  exact this ▸ hy

private lemma liftSuccFinset_shiftPredFinset {n : ℕ} [NeZero n] {C : Finset (Fin n)}
    (h0 : (0 : Fin n) ∉ C) :
    liftSuccFinset (shiftPredFinset C) = C := by
  ext v; simp only [mem_liftSuccFinset_iff, mem_shiftPredFinset_iff]
  refine ⟨?_, fun hv ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩; exact hx
  · have hv0 : v.1 ≠ 0 := fun h ↦ h0 ((Fin.ext (by simpa using h) : v = 0) ▸ hv)
    have hlt : v.1 - 1 < n - 1 := by have := v.2; omega
    have hveq : (⟨(v.1 - 1) + 1, Nat.add_lt_of_lt_sub hlt⟩ : Fin n) = v :=
      Fin.ext (by dsimp; omega)
    exact ⟨⟨v.1 - 1, hlt⟩, hveq.symm ▸ hv, Fin.ext (by simp [liftSucc]; omega)⟩

private lemma shiftPredFinset_mono {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    shiftPredFinset A ⊆ shiftPredFinset B := fun x hx ↦
  (mem_shiftPredFinset_iff B x).mpr (hAB ((mem_shiftPredFinset_iff A x).mp hx))

private lemma liftSuccFinset_mono {n : ℕ} {A B : Finset (Fin (n - 1))} (hAB : A ⊆ B) :
    liftSuccFinset A ⊆ liftSuccFinset B :=
  Finset.image_subset_image hAB

private lemma card_filter_liftSuccFinset_le {n : ℕ} (S : Finset (Fin (n - 1)))
    (k : Fin (n - 1)) :
    ((liftSuccFinset S).filter (· ≤ liftSucc k)).card = (S.filter (· ≤ k)).card := by
  rw [show (liftSuccFinset S).filter (· ≤ liftSucc k) = liftSuccFinset (S.filter (· ≤ k)) by
    ext v; simp only [Finset.mem_filter, mem_liftSuccFinset_iff]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hxk⟩
      exact ⟨x, ⟨hx, liftSucc_strictMono.le_iff_le.mp hxk⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxk⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, liftSucc_strictMono.monotone hxk⟩]
  exact Finset.card_image_of_injective _ liftSucc_injective

private lemma isSquarefreeBorelMove_liftSuccFinset_iff {n : ℕ}
    (τ' σ' : Finset (Fin (n - 1))) :
    IsSquarefreeBorelMove (liftSuccFinset τ') (liftSuccFinset σ') ↔
      IsSquarefreeBorelMove τ' σ' := by
  classical
  rw [isSquarefreeBorelMove_iff_filter_card, isSquarefreeBorelMove_iff_filter_card]
  have hcard : (liftSuccFinset τ').card = (liftSuccFinset σ').card ↔ τ'.card = σ'.card := by
    simp only [liftSuccFinset, Finset.card_image_of_injective _ liftSucc_injective]
  refine and_congr hcard ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
  · simpa only [card_filter_liftSuccFinset_le] using h (liftSucc k)
  · by_cases hk0 : k.1 = 0
    · have hem : ∀ S : Finset (Fin (n - 1)), (liftSuccFinset S).filter (· ≤ k) = ∅ := fun S ↦ by
        rw [Finset.filter_eq_empty_iff]; rintro v hv hvk
        obtain ⟨x, _, rfl⟩ := mem_liftSuccFinset_iff.mp hv
        have : (liftSucc x).1 ≤ k.1 := hvk; dsimp [liftSucc] at this; omega
      simp [hem]
    · let k' : Fin (n - 1) := ⟨k.1 - 1, by have := k.2; omega⟩
      have hk_eq : k = liftSucc k' := Fin.ext (by dsimp [liftSucc, k']; omega)
      rw [hk_eq, card_filter_liftSuccFinset_le, card_filter_liftSuccFinset_le]
      exact h k'

private lemma coordVarIdeal_inj_finset {n : ℕ} {K : Type*} [Field K]
    {C₁ C₂ : Finset (Fin n)}
    (h : coordVarIdeal K (C₁ : Set (Fin n)) = coordVarIdeal K (C₂ : Set (Fin n))) :
    C₁ = C₂ := by
  ext v; rw [← Finset.mem_coe, ← Finset.mem_coe]
  have hmem : ∀ C : Finset (Fin n),
      (X v : MvPolynomial (Fin n) K) ∈ coordVarIdeal K (C : Set (Fin n)) ↔
        v ∈ (C : Set (Fin n)) := fun C ↦ by
    classical
    rw [mem_coordVarIdeal_iff]
    refine ⟨fun h1 ↦ ?_, fun hv m hm ↦ ?_⟩
    · obtain ⟨w, hw, hw0⟩ := h1 (Finsupp.single v 1)
        (by rw [X, support_monomial, ite_eq_right one_ne_zero]; simp)
      exact (em (w = v)).elim (· ▸ hw) fun hne ↦ False.elim (hw0 (Finsupp.single_eq_of_ne hne))
    · have hm' : m = Finsupp.single v 1 := Finset.mem_singleton.mp (support_monomial_subset hm)
      subst hm'; exact ⟨v, hv, by simp⟩
  rw [← hmem C₁, h, hmem C₂]

private lemma orderEmb_cast {n k₁ k₂ : ℕ} (σ : Finset (Fin n)) (h₁ : σ.card = k₁)
    (h₂ : σ.card = k₂) {i₁ : Fin k₁} {i₂ : Fin k₂} (hi : i₁.1 = i₂.1) :
    σ.orderEmbOfFin h₁ i₁ = σ.orderEmbOfFin h₂ i₂ := by
  subst h₁ h₂; exact congrArg (σ.orderEmbOfFin rfl) (Fin.ext hi)

private lemma sfPrincipalBorelIdeal_empty_eq_top {K : Type*} [Field K] {m : ℕ} :
    sfPrincipalBorelIdeal K (∅ : Finset (Fin m)) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  have hmem := squarefreeMonomial_mem_sfPrincipalBorelIdeal (R := K)
    (IsSquarefreeBorelMove.refl (∅ : Finset (Fin m)))
  rwa [squarefreeMonomial_def, Finset.prod_empty] at hmem

private lemma singleton_zero_mem_minimalPrimeFinsets {K : Type*} [Field K] {n : ℕ} [NeZero n]
    {σ : Finset (Fin n)} (h0 : (0 : Fin n) ∈ σ) :
    ({0} : Finset (Fin n)) ∈ minimalPrimeFinsets (sfPrincipalBorelIdeal K σ) := by
  have hs : σ.Nonempty := ⟨0, h0⟩
  have h0_emb : σ.orderEmbOfFin rfl ⟨0, hs.card_pos⟩ = 0 := by
    rw [Finset.orderEmbOfFin_zero rfl hs.card_pos]
    exact le_antisymm (Finset.min'_le σ 0 h0) (Fin.zero_le _)
  have htail0 : tailInterval σ ⟨0, hs.card_pos⟩ = ({0} : Finset (Fin n)) := by
    ext v; simp [mem_tailInterval, h0_emb]
  rw [mem_minimalPrimeFinsets_iff, mem_minimalPrimes_sfPrincipalBorelIdeal_iff]
  refine ⟨{0}, rfl, ⟨⟨0, hs.card_pos⟩, {0}, htail0 ▸ IsSquarefreeBorelMove.refl _,
    Finset.Subset.rfl⟩, ?_⟩
  rintro D ⟨q, τ, hmove, hτD⟩ hD0
  have hτ_ne : τ.Nonempty := Finset.card_pos.mp (by
    rw [hmove.card_eq, card_tailInterval]; exact Nat.succ_pos _)
  obtain ⟨v, hvτ⟩ := hτ_ne
  have hv0 : v = 0 := Finset.mem_singleton.mp (hD0 (hτD hvτ))
  exact Finset.singleton_subset_iff.mpr (hv0 ▸ hτD hvτ)

private lemma minimalPrimeFinsets_zero_mem_eq {K : Type*} [Field K] {n : ℕ} [NeZero n]
    {σ : Finset (Fin n)} (h0 : (0 : Fin n) ∈ σ) (he : (σ.erase 0).Nonempty) :
    minimalPrimeFinsets (sfPrincipalBorelIdeal K σ) =
      insert ({0} : Finset (Fin n))
        ((minimalPrimeFinsets (sfPrincipalBorelIdeal K (shiftPredFinset σ))).image
          liftSuccFinset) := by
  classical
  have hs : σ.Nonempty := ⟨0, h0⟩
  let σ' := shiftPredFinset σ
  have hσ_eq : σ = insert (0 : Fin n) (liftSuccFinset σ') := by
    ext v; simp only [Finset.mem_insert, mem_liftSuccFinset_iff]
    by_cases hv0 : v = 0
    · subst hv0; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ h0⟩
    · have hv_ne : v.1 ≠ 0 := fun h ↦ hv0 (Fin.ext (by simpa using h))
      have hlt : v.1 - 1 < n - 1 := by have := v.2; omega
      have hveq : (⟨(v.1 - 1) + 1, Nat.add_lt_of_lt_sub hlt⟩ : Fin n) = v :=
        Fin.ext (by dsimp; omega)
      refine ⟨fun hv ↦ Or.inr ⟨⟨v.1 - 1, hlt⟩,
        (mem_shiftPredFinset_iff σ _).mpr (hveq.symm ▸ hv),
        Fin.ext (by simp [liftSucc]; omega)⟩, ?_⟩
      rintro (rfl | ⟨x, hx, rfl⟩)
      · exact h0
      · exact (mem_shiftPredFinset_iff σ x).mp hx
  have hcard_σ : σ.card = σ'.card + 1 := by
    rw [hσ_eq, Finset.card_insert_of_notMem (zero_notMem_liftSuccFinset σ'),
      liftSuccFinset, Finset.card_image_of_injective _ liftSucc_injective]
  have hs' : σ'.Nonempty := by
    obtain ⟨v, hv⟩ := he; rw [Finset.mem_erase] at hv
    have hv_ne : v.1 ≠ 0 := fun h ↦ hv.1 (Fin.ext (by simpa using h))
    have hlt : v.1 - 1 < n - 1 := by have := v.2; omega
    have hv_eq : (⟨(v.1 - 1) + 1, Nat.add_lt_of_lt_sub hlt⟩ : Fin n) = v :=
      Fin.ext (by dsimp; omega)
    exact ⟨⟨v.1 - 1, hlt⟩, (mem_shiftPredFinset_iff σ _).mpr (hv_eq.symm ▸ hv.2)⟩
  let g : Fin (σ'.card + 1) → Fin n := fun j ↦
    if hj : j.1 = 0 then 0
    else liftSucc (σ'.orderEmbOfFin rfl ⟨j.1 - 1, by have := j.2; omega⟩)
  have hg_mem : ∀ j, g j ∈ σ := fun j ↦ by
    dsimp [g]; split_ifs with hj
    · exact h0
    · exact (mem_shiftPredFinset_iff σ _).mp
        (Finset.orderEmbOfFin_mem σ' rfl ⟨j.1 - 1, by have := j.2; omega⟩)
  have hg_mono : StrictMono g := fun j₁ j₂ hj ↦ by
    have hj_lt : j₁.1 < j₂.1 := hj; have hj₂ : j₂.1 ≠ 0 := by omega
    dsimp [g]; rw [dite_eq_right hj₂]; split_ifs with hj₁
    · exact Fin.pos_iff_ne_zero.mpr (liftSucc_ne_zero _)
    · exact liftSucc_strictMono
        ((σ'.orderEmbOfFin rfl).strictMono (Fin.lt_def.mpr (by dsimp; omega)))
  have hg_eq := Finset.orderEmbOfFin_unique hcard_σ hg_mem hg_mono
  have hemb_zero : σ.orderEmbOfFin rfl ⟨0, hs.card_pos⟩ = 0 := by
    rw [← orderEmb_cast σ hcard_σ rfl (i₁ := ⟨0, by omega⟩) (i₂ := ⟨0, hs.card_pos⟩) rfl,
      ← congrFun hg_eq ⟨0, by omega⟩]
    simp [g]
  have hemb_succ : ∀ j : Fin σ'.card,
      σ.orderEmbOfFin rfl ⟨j.1 + 1, by omega⟩ = liftSucc (σ'.orderEmbOfFin rfl j) := fun j ↦ by
    rw [← orderEmb_cast σ hcard_σ rfl
        (i₁ := ⟨j.1 + 1, by omega⟩) (i₂ := ⟨j.1 + 1, by omega⟩) rfl,
      ← congrFun hg_eq ⟨j.1 + 1, by omega⟩]
    simp [g]
  have htail0 : tailInterval σ ⟨0, hs.card_pos⟩ = ({0} : Finset (Fin n)) := by
    ext v; simp [mem_tailInterval, hemb_zero]
  have htail_succ : ∀ j : Fin σ'.card,
      tailInterval σ ⟨j.1 + 1, by omega⟩ = liftSuccFinset (tailInterval σ' j) := fun j ↦ by
    ext v; rw [mem_tailInterval, hemb_succ j, mem_liftSuccFinset_iff]
    constructor
    · rintro ⟨hjv, hvb⟩
      dsimp at hjv
      have hlt : v.1 - 1 < n - 1 := by have := v.2; omega
      let x : Fin (n - 1) := ⟨v.1 - 1, hlt⟩
      refine ⟨x, (mem_tailInterval σ' j x).mpr ⟨by dsimp [x]; omega, Fin.le_def.mpr ?_⟩,
        Fin.ext (by dsimp [liftSucc, x]; omega)⟩
      have : v.1 ≤ (liftSucc (σ'.orderEmbOfFin rfl j)).1 := hvb
      dsimp [liftSucc, x] at this ⊢; omega
    · rintro ⟨x, hx, rfl⟩; rw [mem_tailInterval] at hx
      exact ⟨by dsimp [liftSucc]; omega, liftSucc_strictMono.monotone hx.2⟩
  have hmove_iff : ∀ {C : Finset (Fin n)}, (0 : Fin n) ∉ C →
      ((∃ r : Fin σ.card, ∃ τ : Finset (Fin n),
          IsSquarefreeBorelMove τ (tailInterval σ r) ∧ τ ⊆ C) ↔
       (∃ j : Fin σ'.card, ∃ τ' : Finset (Fin (n - 1)),
          IsSquarefreeBorelMove τ' (tailInterval σ' j) ∧ τ' ⊆ shiftPredFinset C)) := by
    intro C h0C; constructor
    · rintro ⟨r, τ, hmove, hτC⟩
      have h0τ : (0 : Fin n) ∉ τ := fun hm ↦ h0C (hτC hm)
      have hr0 : r.1 ≠ 0 := fun hr0' ↦ by
        obtain rfl : r = ⟨0, hs.card_pos⟩ := Fin.ext hr0'
        rw [htail0] at hmove
        have hτ_card : τ.card = 1 := hmove.card_eq
        have hτ_le : ∀ x ∈ τ, x ≤ 0 := fun x hx ↦
          ((isSquarefreeBorelMove_Icc_iff (le_rfl : (0 : Fin n) ≤ 0) τ).mp hmove).2 x hx
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < τ.card)
        have hv0 : v = 0 := Fin.ext (by have := hτ_le v hv; simp at this ⊢; omega)
        exact h0τ (hv0 ▸ hv)
      let j : Fin σ'.card := ⟨r.1 - 1, by have := r.2; omega⟩
      have hr_eq : r = ⟨j.1 + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
      rw [hr_eq, htail_succ j] at hmove
      refine ⟨j, shiftPredFinset τ, ?_, shiftPredFinset_mono hτC⟩
      rwa [← isSquarefreeBorelMove_liftSuccFinset_iff, liftSuccFinset_shiftPredFinset h0τ]
    · rintro ⟨j, τ', hmove, hτC⟩
      refine ⟨⟨j.1 + 1, by omega⟩, liftSuccFinset τ', ?_, ?_⟩
      · rwa [htail_succ j, isSquarefreeBorelMove_liftSuccFinset_iff]
      · simpa [liftSuccFinset_shiftPredFinset h0C] using liftSuccFinset_mono hτC
  ext C; rw [Finset.mem_insert, Finset.mem_image]
  by_cases h0C : (0 : Fin n) ∈ C
  · constructor
    · intro hC
      have h0_mem := singleton_zero_mem_minimalPrimeFinsets (K := K) h0
      rw [mem_minimalPrimeFinsets_iff, mem_minimalPrimes_sfPrincipalBorelIdeal_iff] at hC h0_mem
      obtain ⟨C₁, hC₁_eq, _, hC₁_min⟩ := hC
      obtain ⟨C₀, hC₀_eq, hC₀_mem, _⟩ := h0_mem
      obtain rfl := coordVarIdeal_inj_finset (K := K) hC₁_eq
      obtain rfl := coordVarIdeal_inj_finset (K := K) hC₀_eq
      exact Or.inl (Finset.Subset.antisymm (hC₁_min hC₀_mem (Finset.singleton_subset_iff.mpr h0C))
        (Finset.singleton_subset_iff.mpr h0C))
    · rintro (rfl | ⟨C', _, rfl⟩)
      · exact singleton_zero_mem_minimalPrimeFinsets h0
      · exact absurd h0C (zero_notMem_liftSuccFinset C')
  · have hneq : C ≠ ({0} : Finset (Fin n)) := fun heq ↦ h0C (heq ▸ Finset.mem_singleton_self 0)
    simp only [hneq, false_or]
    rw [mem_minimalPrimeFinsets_iff, mem_minimalPrimes_sfPrincipalBorelIdeal_iff]
    constructor
    · rintro ⟨C₁, hC₁_eq, hC₁_mem, hC₁_min⟩
      obtain rfl := coordVarIdeal_inj_finset (K := K) hC₁_eq
      refine ⟨shiftPredFinset C, ?_, liftSuccFinset_shiftPredFinset h0C⟩
      rw [mem_minimalPrimeFinsets_iff, mem_minimalPrimes_sfPrincipalBorelIdeal_iff]
      refine ⟨shiftPredFinset C, rfl, (hmove_iff h0C).mp hC₁_mem, fun D' hD' hDC' ↦ ?_⟩
      have h0D : (0 : Fin n) ∉ liftSuccFinset D' := zero_notMem_liftSuccFinset D'
      have hD_mem := (hmove_iff h0D).mpr (by rwa [shiftPredFinset_liftSuccFinset])
      have hD_sub : liftSuccFinset D' ⊆ C := by
        simpa [liftSuccFinset_shiftPredFinset h0C] using liftSuccFinset_mono hDC'
      simpa [shiftPredFinset_liftSuccFinset] using shiftPredFinset_mono (hC₁_min hD_mem hD_sub)
    · rintro ⟨C', hC', rfl⟩
      have h0C' : (0 : Fin n) ∉ liftSuccFinset C' := zero_notMem_liftSuccFinset C'
      rw [mem_minimalPrimeFinsets_iff, mem_minimalPrimes_sfPrincipalBorelIdeal_iff] at hC'
      obtain ⟨C'₁, hC'₁_eq, hC'₁_mem, hC'₁_min⟩ := hC'
      obtain rfl := coordVarIdeal_inj_finset (K := K) hC'₁_eq
      refine ⟨liftSuccFinset C', rfl, (hmove_iff h0C').mpr (by
        rwa [shiftPredFinset_liftSuccFinset]), fun D hD hDC ↦ ?_⟩
      have h0D : (0 : Fin n) ∉ D := fun hm ↦ h0C' (hDC hm)
      have hD' := hC'₁_min ((hmove_iff h0D).mp hD)
        (by simpa [shiftPredFinset_liftSuccFinset] using shiftPredFinset_mono hDC)
      simpa [shiftPredFinset_liftSuccFinset, liftSuccFinset_shiftPredFinset h0D] using
        liftSuccFinset_mono hD'

private lemma waldschmidtConstant_singleton_zero {K : Type*} [Field K] {n : ℕ} [NeZero n] :
    waldschmidtConstant (sfPrincipalBorelIdeal K ({0} : Finset (Fin n))) = 1 := by
  let σ : Finset (Fin n) := {0}
  have hs : σ.Nonempty := ⟨0, Finset.mem_singleton_self 0⟩
  have hle : waldschmidtConstant (sfPrincipalBorelIdeal K σ) ≤ 1 := by
    let y : Fin n → ℝ := fun v ↦ if v = 0 then 1 else 0
    have hy0 : ∀ v, 0 ≤ y v := fun v ↦ by dsimp [y]; split_ifs <;> norm_num
    have h0_emb : σ.orderEmbOfFin rfl ⟨0, hs.card_pos⟩ = 0 := by
      rw [Finset.orderEmbOfFin_zero rfl hs.card_pos]; simp [σ]
    have h1 : ∀ r : Fin σ.card, 1 ≤ ∑ v ∈ tailInterval σ r, y v := fun r ↦ by
      have hcard1 : σ.card = 1 := Finset.card_singleton 0
      obtain rfl : r = ⟨0, hs.card_pos⟩ := Fin.ext (by have := r.2; omega)
      have htail : tailInterval σ ⟨0, hs.card_pos⟩ = ({0} : Finset (Fin n)) := by
        ext v; simp [mem_tailInterval, h0_emb]
      rw [htail, Finset.sum_singleton]; simp [y]
    have h2 : ∀ a b : Fin n, a ≤ b → b.1 < σ.card → y b ≤ y a := fun a b hab hb ↦ by
      have hcard1 : σ.card = 1 := Finset.card_singleton 0
      have hba : a = b := Fin.ext (by have : a.1 ≤ b.1 := hab; omega)
      rw [hba]
    have h3 : ∀ v : Fin n, σ.card ≤ v.1 → v ≤ σ.max' hs →
        y v ≤ y ⟨σ.card - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hs.card_pos one_pos)
          (by simpa using Finset.card_le_univ σ)⟩ := fun v hv hvmax ↦ by
      have hcard1 : σ.card = 1 := Finset.card_singleton 0
      have hmax0 : σ.max' hs = 0 :=
        le_antisymm (Finset.max'_le σ hs 0 fun u hu ↦ (Finset.mem_singleton.mp hu).le)
          (Fin.zero_le _)
      have hv_le : v.1 ≤ (0 : Fin n).1 := hmax0 ▸ hvmax
      rw [Fin.val_zero] at hv_le; omega
    have hsum : ∑ v : Fin n, y v = 1 := by simp [y]
    exact (waldschmidtConstant_le_of_submatrix_primal hs y hy0 h1 h2 h3).trans_eq hsum
  exact le_antisymm hle (one_le_waldschmidtConstant_sfPrincipalBorelIdeal hs)

/-- Reduction when `0 ∈ σ`: deleting `0` and shifting all remaining variable indices down by `1`
decreases the Waldschmidt constant by exactly `1`. -/
theorem waldschmidtConstant_sfPrincipalBorelIdeal_zero_mem {K : Type*} [Field K] {n : ℕ}
    [NeZero n] {σ : Finset (Fin n)} (h0 : (0 : Fin n) ∈ σ) :
    waldschmidtConstant (sfPrincipalBorelIdeal K σ) =
      1 + waldschmidtConstant (sfPrincipalBorelIdeal K (shiftPredFinset σ)) := by
  by_cases he : (σ.erase 0).Nonempty
  · let σ' := shiftPredFinset σ
    have hs : σ.Nonempty := ⟨0, h0⟩
    have hs' : σ'.Nonempty := by
      obtain ⟨v, hv⟩ := he; rw [Finset.mem_erase] at hv
      have hv0 : v.1 ≠ 0 := fun h ↦ hv.1 (Fin.ext (by simpa using h))
      have hlt : v.1 - 1 < n - 1 := by have := v.2; omega
      have hveq : (⟨(v.1 - 1) + 1, Nat.add_lt_of_lt_sub hlt⟩ : Fin n) = v :=
        Fin.ext (by dsimp; omega)
      exact ⟨⟨v.1 - 1, hlt⟩, (mem_shiftPredFinset_iff σ _).mpr (hveq.symm ▸ hv.2)⟩
    have hM := minimalPrimeFinsets_zero_mem_eq (K := K) h0 he
    rw [waldschmidtConstant_eq_sInf_primal (isSquarefreeMonomialIdeal_sfPrincipalBorelIdeal K σ)
      (sfPrincipalBorelIdeal_ne_bot K σ) (sfPrincipalBorelIdeal_ne_top K hs),
      waldschmidtConstant_eq_sInf_primal (isSquarefreeMonomialIdeal_sfPrincipalBorelIdeal K σ')
        (sfPrincipalBorelIdeal_ne_bot K σ') (sfPrincipalBorelIdeal_ne_top K hs')]
    let S := { ∑ v : Fin n, y v | (y : Fin n → ℝ)
      (_ : (∀ v, 0 ≤ y v) ∧ ∀ C ∈ minimalPrimeFinsets (sfPrincipalBorelIdeal K σ),
        1 ≤ ∑ v ∈ C, y v) }
    let S' := { ∑ x : Fin (n - 1), y' x | (y' : Fin (n - 1) → ℝ)
      (_ : (∀ x, 0 ≤ y' x) ∧ ∀ C' ∈ minimalPrimeFinsets (sfPrincipalBorelIdeal K σ'),
        1 ≤ ∑ x ∈ C', y' x) }
    have hsum_split : ∀ y : Fin n → ℝ,
        ∑ v : Fin n, y v = y 0 + ∑ x : Fin (n - 1), y (liftSucc x) := fun y ↦ by
      rw [← Finset.add_sum_erase Finset.univ y (Finset.mem_univ (0 : Fin n))]
      congr 1; symm
      refine Finset.sum_bij (fun x _ ↦ liftSucc x)
        (fun x _ ↦ Finset.mem_erase.mpr ⟨liftSucc_ne_zero x, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ liftSucc_injective h) (fun v hv ↦ ?_) (fun _ _ ↦ rfl)
      have hv0 : v.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hv).1 (Fin.ext (by simpa using h))
      exact ⟨⟨v.1 - 1, by have := v.2; omega⟩, Finset.mem_univ _,
        Fin.ext (by simp [liftSucc]; omega)⟩
    have hS'_ne : S'.Nonempty := by
      refine ⟨∑ _ : Fin (n - 1), (1 : ℝ), fun _ ↦ 1, ⟨fun _ ↦ zero_le_one, fun C' hC' ↦ ?_⟩, rfl⟩
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hC'ne : C'.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
        have hP := mem_minimalPrimeFinsets_iff.mp hC'
        rw [Finset.coe_empty, coordVarIdeal_empty] at hP
        exact sfPrincipalBorelIdeal_ne_bot K σ' (le_bot_iff.mp hP.le)
      exact Nat.one_le_cast.mpr hC'ne.card_pos
    have hS_ne : S.Nonempty := by
      refine ⟨∑ _ : Fin n, (1 : ℝ), fun _ ↦ 1, ⟨fun _ ↦ zero_le_one, fun C hC ↦ ?_⟩, rfl⟩
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hCne : C.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp; subst hemp
        have hP := mem_minimalPrimeFinsets_iff.mp hC
        rw [Finset.coe_empty, coordVarIdeal_empty] at hP
        exact sfPrincipalBorelIdeal_ne_bot K σ (le_bot_iff.mp hP.le)
      exact Nat.one_le_cast.mpr hCne.card_pos
    have hS_bdd : BddBelow S :=
      ⟨0, by rintro _ ⟨y, ⟨hy0, _⟩, rfl⟩; exact Finset.sum_nonneg fun v _ ↦ hy0 v⟩
    have hS'_bdd : BddBelow S' :=
      ⟨0, by rintro _ ⟨y', ⟨hy0, _⟩, rfl⟩; exact Finset.sum_nonneg fun x _ ↦ hy0 x⟩
    have h_ub : sInf S - 1 ≤ sInf S' := by
      refine le_csInf hS'_ne ?_
      rintro _ ⟨y', ⟨hy'0, hy'1⟩, rfl⟩
      have hle : sInf S ≤ 1 + ∑ x : Fin (n - 1), y' x := by
        let y : Fin n → ℝ :=
          fun v ↦ if hv : v.1 = 0 then 1 else y' ⟨v.1 - 1, by have := v.2; omega⟩
        have hy0 : ∀ v, 0 ≤ y v := fun v ↦ by dsimp [y]; split_ifs; exacts [zero_le_one, hy'0 _]
        have hy1 : ∀ C ∈ minimalPrimeFinsets (sfPrincipalBorelIdeal K σ), 1 ≤ ∑ v ∈ C, y v := by
          intro C hC; rw [hM, Finset.mem_insert, Finset.mem_image] at hC
          rcases hC with rfl | ⟨C', hC', rfl⟩
          · simp [y]
          · have hsumC : ∑ v ∈ liftSuccFinset C', y v = ∑ x ∈ C', y' x := by
              rw [liftSuccFinset, Finset.sum_image (fun _ _ _ _ h ↦ liftSucc_injective h)]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              simp [y, liftSucc]
            exact hsumC ▸ hy'1 C' hC'
        have hy_sum : ∑ v : Fin n, y v = 1 + ∑ x : Fin (n - 1), y' x := by
          rw [hsum_split y]; simp [y, liftSucc]
        exact hy_sum ▸ csInf_le hS_bdd ⟨y, ⟨hy0, hy1⟩, rfl⟩
      linarith
    have h_lb : 1 + sInf S' ≤ sInf S := by
      refine le_csInf hS_ne ?_
      rintro _ ⟨y, ⟨hy0, hy1⟩, rfl⟩
      have hy_zero : 1 ≤ y 0 := by
        simpa using hy1 ({0} : Finset (Fin n)) (singleton_zero_mem_minimalPrimeFinsets h0)
      let y' : Fin (n - 1) → ℝ := fun x ↦ y (liftSucc x)
      have hy'0 : ∀ x, 0 ≤ y' x := fun x ↦ hy0 (liftSucc x)
      have hy'1 : ∀ C' ∈ minimalPrimeFinsets (sfPrincipalBorelIdeal K σ'),
          1 ≤ ∑ x ∈ C', y' x := fun C' hC' ↦ by
        have hC_mem : liftSuccFinset C' ∈ minimalPrimeFinsets (sfPrincipalBorelIdeal K σ) := by
          rw [hM]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem liftSuccFinset hC')
        have hsum_eq : ∑ x ∈ C', y' x = ∑ v ∈ liftSuccFinset C', y v := by
          rw [liftSuccFinset, Finset.sum_image (fun _ _ _ _ h ↦ liftSucc_injective h)]
        exact hsum_eq ▸ hy1 _ hC_mem
      have hs'_le : sInf S' ≤ ∑ x : Fin (n - 1), y' x :=
        csInf_le hS'_bdd ⟨y', ⟨hy'0, hy'1⟩, rfl⟩
      rw [hsum_split y]; change 1 + sInf S' ≤ y 0 + ∑ x : Fin (n - 1), y' x
      linarith
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at he
    have hσ_eq : σ = ({0} : Finset (Fin n)) := by
      rw [← Finset.insert_erase h0, he]; simp
    have hσ'_eq : shiftPredFinset σ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx; rw [mem_shiftPredFinset_iff] at hx
      have hne : (⟨x.1 + 1, Nat.add_lt_of_lt_sub x.2⟩ : Fin n) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this
      have hmem : (⟨x.1 + 1, Nat.add_lt_of_lt_sub x.2⟩ : Fin n) ∈ σ.erase 0 :=
        Finset.mem_erase.mpr ⟨hne, hx⟩
      rw [he] at hmem; simp at hmem
    rw [hσ_eq, waldschmidtConstant_singleton_zero, ← hσ_eq, hσ'_eq,
      sfPrincipalBorelIdeal_empty_eq_top, waldschmidtConstant_top, add_zero]

/-- Ambient-ring counterexample for the `i_1 = 1` reduction note: in `ℚ[x_1, x_2, x_3, x_4]`,
`m = x_1 x_2 x_4` (`σ = {0, 1, 3}`) has Waldschmidt constant `3`, whereas `m / x_1 = x_2 x_4`
(`σ' = {1, 3}`) in the same ambient ring has Waldschmidt constant `3 / 2`. -/
theorem sfBorel_div_x1_ambient_counterexample :
    let σ : Finset (Fin 4) := {0, 1, 3}
    let σ' : Finset (Fin 4) := {1, 3}
    waldschmidtConstant (sfPrincipalBorelIdeal ℚ σ) = 3 ∧
      waldschmidtConstant (sfPrincipalBorelIdeal ℚ σ') = 3 / 2 := by
  intro σ σ'
  refine ⟨?_, ?_⟩
  · have h1 := waldschmidtConstant_sfPrincipalBorelIdeal_zero_mem (K := ℚ)
      (by decide : (0 : Fin 4) ∈ σ)
    have hs1 : shiftPredFinset σ = ({0, 2} : Finset (Fin 3)) := by decide
    have h2 := waldschmidtConstant_sfPrincipalBorelIdeal_zero_mem (K := ℚ)
      (by decide : (0 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)))
    have hs2 : shiftPredFinset ({0, 2} : Finset (Fin 3)) = ({1} : Finset (Fin 2)) := by decide
    have h3 : waldschmidtConstant (sfPrincipalBorelIdeal ℚ ({1} : Finset (Fin 2))) = 1 := by
      let τ : Finset (Fin 2) := {1}
      have hτ : τ.Nonempty := ⟨1, by decide⟩
      have hle : waldschmidtConstant (sfPrincipalBorelIdeal ℚ τ) ≤ 1 := by
        let y : Fin 2 → ℝ := ![1, 0]
        have hy0 : ∀ v, 0 ≤ y v := fun v ↦ by fin_cases v <;> norm_num [y]
        have h1' : ∀ r : Fin τ.card, 1 ≤ ∑ v ∈ tailInterval τ r, y v := fun r ↦ by
          have hcard1 : τ.card = 1 := by decide
          obtain rfl : r = ⟨0, by decide⟩ := Fin.ext (by have := r.2; omega)
          have htail : tailInterval τ ⟨0, by decide⟩ = ({0, 1} : Finset (Fin 2)) := by
            have hemb : τ.orderEmbOfFin rfl ⟨0, by decide⟩ = (1 : Fin 2) := by
              rw [Finset.orderEmbOfFin_zero rfl (by decide)]; decide
            ext v; rw [mem_tailInterval, hemb]; fin_cases v <;> decide
          rw [htail]; norm_num [y]
        have h2' : ∀ a b : Fin 2, a ≤ b → b.1 < τ.card → y b ≤ y a := fun a b hab hb ↦ by
          have hcard1 : τ.card = 1 := by decide
          fin_cases a <;> fin_cases b <;> simp_all [y]
        have h3' : ∀ v : Fin 2, τ.card ≤ v.1 → v ≤ τ.max' hτ →
            y v ≤ y ⟨τ.card - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hτ.card_pos one_pos)
              (by simpa using Finset.card_le_univ τ)⟩ := fun v hv _ ↦ by
          have hcard1 : τ.card = 1 := by decide
          have h01 : (⟨τ.card - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hτ.card_pos one_pos)
              (by simpa using Finset.card_le_univ τ)⟩ : Fin 2) = 0 :=
            Fin.ext (by simp [hcard1])
          rw [h01]; fin_cases v <;> simp [y] at hv ⊢
        have hsum : ∑ v : Fin 2, y v = 1 := by norm_num [y]
        exact (waldschmidtConstant_le_of_submatrix_primal hτ y hy0 h1' h2' h3').trans_eq hsum
      exact le_antisymm hle (one_le_waldschmidtConstant_sfPrincipalBorelIdeal hτ)
    rw [h1, hs1, h2, hs2, h3]; norm_num
  · have hσ' : σ'.Nonempty := ⟨1, by decide⟩
    have hbot := sfPrincipalBorelIdeal_ne_bot ℚ σ'
    have htop := sfPrincipalBorelIdeal_ne_top ℚ hσ'
    have hI := isSquarefreeMonomialIdeal_sfPrincipalBorelIdeal ℚ σ'
    have hle : waldschmidtConstant (sfPrincipalBorelIdeal ℚ σ') ≤ 3 / 2 := by
      let y : Fin 4 → ℝ := ![1 / 2, 1 / 2, 1 / 4, 1 / 4]
      have hy0 : ∀ v, 0 ≤ y v := fun v ↦ by fin_cases v <;> norm_num [y]
      have hy1 : ∀ C ∈ minimalPrimeFinsets (sfPrincipalBorelIdeal ℚ σ'), 1 ≤ ∑ v ∈ C, y v :=
        fun C hC ↦ sfPrincipalBorelWitness_submatrix_sum C (mem_minimalPrimeFinsets_iff.mp hC)
      have hsum : ∑ v : Fin 4, y v = 3 / 2 := by
        rw [Fin.sum_univ_four]; norm_num [y]
      exact (waldschmidtConstant_le_of_primal hI hbot htop hy0 hy1).trans_eq hsum
    have hge : 3 / 2 ≤ waldschmidtConstant (sfPrincipalBorelIdeal ℚ σ') := by
      let p01 : Finset (Fin 4) := {0, 1}
      let p123 : Finset (Fin 4) := {1, 2, 3}
      let p023 : Finset (Fin 4) := {0, 2, 3}
      let F : Finset (Finset (Fin 4)) := {p01, p123, p023}
      have hF_sub : F ⊆ minimalPrimeFinsets (sfPrincipalBorelIdeal ℚ σ') := by
        obtain ⟨_, hp01, hp123, hp023⟩ := sfPrincipalBorelWitness_minimalPrimes
        intro C hC; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hC
        rcases hC with rfl | rfl | rfl <;> rw [mem_minimalPrimeFinsets_iff]
        exacts [hp01, hp123, hp023]
      let z : Finset (Fin 4) → ℝ := fun C ↦ if C ∈ F then 1 / 2 else 0
      have hz0 : ∀ C, 0 ≤ z C := fun C ↦ by dsimp [z]; split_ifs <;> norm_num
      have hz_supp : ∀ C, z C ≠ 0 → C ∈ minimalPrimeFinsets (sfPrincipalBorelIdeal ℚ σ') :=
        fun C hne ↦ by
          dsimp [z] at hne; split_ifs at hne with hC
          · exact hF_sub hC
          · exact False.elim (hne rfl)
      have hz1 : ∀ v : Fin 4,
          (∑ C ∈ minimalPrimeFinsets (sfPrincipalBorelIdeal ℚ σ') with v ∈ C, z C) ≤ 1 :=
        fun v ↦ by
          rw [Finset.sum_filter]
          have hsub_eq :
              (∑ C ∈ minimalPrimeFinsets (sfPrincipalBorelIdeal ℚ σ'),
                if v ∈ C then z C else 0) =
              ∑ C ∈ F, if v ∈ C then (1 / 2 : ℝ) else 0 := by
            rw [← Finset.sum_subset hF_sub]
            · refine Finset.sum_congr rfl fun C hC ↦ ?_; simp [z, hC]
            · intro C _ hCF; simp [z, hCF]
          rw [hsub_eq]
          have h12 : p01 ∉ ({p123, p023} : Finset (Finset (Fin 4))) := by decide
          have h23 : p123 ∉ ({p023} : Finset (Finset (Fin 4))) := by decide
          dsimp only [F]; rw [Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton]
          fin_cases v <;> norm_num [p01, p123, p023]
      have hz_sum : ∑ C ∈ minimalPrimeFinsets (sfPrincipalBorelIdeal ℚ σ'), z C = 3 / 2 := by
        have hsub_eq :
            ∑ C ∈ minimalPrimeFinsets (sfPrincipalBorelIdeal ℚ σ'), z C =
              ∑ C ∈ F, (1 / 2 : ℝ) := by
          rw [← Finset.sum_subset hF_sub]
          · refine Finset.sum_congr rfl fun C hC ↦ by simp [z, hC]
          · intro C _ hCF; simp [z, hCF]
        rw [hsub_eq, Finset.sum_const, show F.card = 3 by decide]; norm_num
      exact hz_sum.symm.trans_le (le_waldschmidtConstant_of_dual hI hbot htop hz0 hz_supp hz1)
    exact le_antisymm hle hge

end ShiftPredReduction

/-! ### 2. Upper bound and equality theorem -/

section UpperBoundTheorem

private lemma card_filter_lt_eq {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun v : Fin n ↦ v.1 < k).card = k := by
  let f : Fin k → Fin n := fun i ↦ ⟨i.1, lt_of_lt_of_le i.2 hk⟩
  have hf : Function.Injective f := fun i j h ↦
    Fin.ext (by simpa [f] using congrArg Fin.val h)
  have himg : Finset.univ.image f = Finset.univ.filter fun v : Fin n ↦ v.1 < k := by
    ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    refine ⟨?_, fun hv ↦ ⟨⟨v.1, hv⟩, rfl⟩⟩
    rintro ⟨i, rfl⟩; exact i.2
  rw [← himg, Finset.card_image_of_injective _ hf, Finset.card_fin]

private lemma card_filter_Ico_eq {n a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n) :
    (Finset.univ.filter fun v : Fin n ↦ a ≤ v.1 ∧ v.1 < b).card = b - a := by
  have heq : (Finset.univ.filter fun v : Fin n ↦ a ≤ v.1 ∧ v.1 < b) =
      (Finset.univ.filter fun v : Fin n ↦ v.1 < b) \
        (Finset.univ.filter fun v : Fin n ↦ v.1 < a) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]; omega
  have hsub : (Finset.univ.filter fun v : Fin n ↦ v.1 < a) ⊆
      (Finset.univ.filter fun v : Fin n ↦ v.1 < b) := fun _ hv ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hv).2 hab⟩
  rw [heq, Finset.card_sdiff_of_subset hsub, card_filter_lt_eq hbn,
    card_filter_lt_eq (hab.trans hbn)]

private lemma tailInterval_eq_filter {n : ℕ} (σ : Finset (Fin n)) (r : Fin σ.card) :
    tailInterval σ r = Finset.univ.filter fun v : Fin n ↦ r.1 ≤ v.1 ∧ v.1 < oneIdx σ r := by
  ext v; rw [Finset.mem_filter, mem_tailInterval_iff_oneIdx]
  simp only [Finset.mem_univ, true_and]; omega

/-- Upper bound on the Waldschmidt constant of `sfPrincipalBorelIdeal K σ` under the first-index
gap growth condition. -/
theorem upperBound_waldschmidtConstant {K : Type*} [Field K] {n : ℕ} (σ : Finset (Fin n))
    (hs : σ.Nonempty) (h2 : 2 ≤ oneIdx σ ⟨0, hs.card_pos⟩)
    (hlt : oneIdx σ ⟨0, hs.card_pos⟩ ≤ σ.card - 1)
    (hgap : ∀ j : Fin σ.card, 2 ≤ j.1 → j.1 ≤ oneIdx σ ⟨0, hs.card_pos⟩ →
      oneIdx σ j - oneIdx σ ⟨0, hs.card_pos⟩ ≥
        j.1 * (oneIdx σ ⟨1, by omega⟩ - oneIdx σ ⟨0, hs.card_pos⟩)) :
    waldschmidtConstant (sfPrincipalBorelIdeal K σ) ≤
      2 + ((σ.card : ℝ) - oneIdx σ ⟨0, hs.card_pos⟩ - 1) /
        ((oneIdx σ ⟨0, hs.card_pos⟩ : ℝ) *
          (oneIdx σ ⟨1, by omega⟩ - oneIdx σ ⟨0, hs.card_pos⟩)) := by
  let s := σ.card
  let i₁ := oneIdx σ ⟨0, hs.card_pos⟩
  let i₂ := oneIdx σ ⟨1, by omega⟩
  let d := i₂ - i₁
  have hi12 : i₁ < i₂ := strictMono_oneIdx σ (Fin.lt_def.mpr Nat.zero_lt_one)
  have hd_pos : 1 ≤ d := by dsimp [d]; omega
  let r₁ : Fin s := ⟨i₁, by omega⟩
  have hr1_gap : i₁ * d ≤ oneIdx σ r₁ - i₁ := hgap r₁ h2 le_rfl
  let M := (s - 1) + i₁ * d
  have hM_le_is : M ≤ oneIdx σ (maxGap σ hs) := by
    have hadd := oneIdx_add_sub_le σ (le_maxGap σ hs r₁)
    rw [maxGap_val] at hadd
    have hpos1 := pos_le_oneIdx σ r₁
    have hr1_val : r₁.1 = i₁ := rfl
    dsimp [M, s] at *; rw [hr1_val] at hadd hpos1; omega
  have hM_le_n : M ≤ n := hM_le_is.trans (oneIdx_le σ (maxGap σ hs))
  have hi1_le_M : i₁ ≤ M := by dsimp [M]; omega
  let y : Fin n → ℝ := fun v ↦
    if v.1 < i₁ then 1 / (i₁ : ℝ)
    else if v.1 < M then 1 / ((i₁ : ℝ) * (d : ℝ))
    else 0
  have hi1_pos_r : (0 : ℝ) < (i₁ : ℝ) := by exact_mod_cast (by omega : 0 < i₁)
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hmono_val : 1 / ((i₁ : ℝ) * (d : ℝ)) ≤ 1 / (i₁ : ℝ) := by
    rw [div_le_div_iff₀ (mul_pos hi1_pos_r hd_pos_r) hi1_pos_r, one_mul, one_mul]
    exact le_mul_of_one_le_right hi1_pos_r.le (by exact_mod_cast hd_pos)
  have hy0 : ∀ v, 0 ≤ y v := fun v ↦ by dsimp [y]; split_ifs <;> positivity
  have hy_anti : ∀ a b : Fin n, a ≤ b → y b ≤ y a := fun a b hab ↦ by
    have hab' : a.1 ≤ b.1 := hab
    rcases lt_or_ge a.1 i₁ with ha | ha <;> rcases lt_or_ge b.1 i₁ with hb | hb
    · simp [y, ha, hb]
    · simp only [y, ite_eq_left ha, ite_eq_right (not_lt.mpr hb)]
      split_ifs; exacts [hmono_val, by positivity]
    · omega
    · simp only [y, ite_eq_right (not_lt.mpr ha), ite_eq_right (not_lt.mpr hb)]
      split_ifs with hbM haM
      · exact le_rfl
      · omega
      · positivity
      · exact le_rfl
  have h1 : ∀ r : Fin σ.card, 1 ≤ ∑ v ∈ tailInterval σ r, y v := fun r ↦ by
    let b_r := oneIdx σ r
    have hbr_le : b_r ≤ n := oneIdx_le σ r
    have hr_lt_br : r.1 < b_r := pos_le_oneIdx σ r
    rw [tailInterval_eq_filter]
    by_cases hr0 : r.1 = 0
    · have hbr0 : b_r = i₁ := congrArg (oneIdx σ) (Fin.ext hr0)
      have hsum_eq :
          (∑ v ∈ Finset.univ.filter fun v : Fin n ↦ r.1 ≤ v.1 ∧ v.1 < b_r, y v) =
            ∑ _ ∈ Finset.univ.filter fun v : Fin n ↦ r.1 ≤ v.1 ∧ v.1 < b_r,
              (1 / (i₁ : ℝ)) := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hv' := (Finset.mem_filter.mp hv).2
        have hvi : v.1 < i₁ := hbr0 ▸ hv'.2
        simp [y, hvi]
      rw [hsum_eq, Finset.sum_const, card_filter_Ico_eq hr_lt_br.le hbr_le, hr0, hbr0,
        Nat.sub_zero, nsmul_eq_mul, mul_one_div, div_self hi1_pos_r.ne']
    · by_cases hM_lt : M < b_r
      · have hr_le_M : r.1 ≤ M := by have := r.2; dsimp [M, s]; omega
        let S : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ r.1 ≤ v.1 ∧ v.1 < M
        have hS_sub : S ⊆ Finset.univ.filter fun v : Fin n ↦ r.1 ≤ v.1 ∧ v.1 < b_r := fun _ hv ↦
          let h := (Finset.mem_filter.mp hv).2
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.trans hM_lt⟩
        have hS_lb : ∑ _ ∈ S, (1 / ((i₁ : ℝ) * (d : ℝ))) ≤ ∑ v ∈ S, y v := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have hvM : v.1 < M := (Finset.mem_filter.mp hv).2.2
          dsimp [y]; split_ifs with hvi
          · exact hmono_val
          · exact le_rfl
        have hS_sum :
            ∑ _ ∈ S, (1 / ((i₁ : ℝ) * (d : ℝ))) = ((M - r.1 : ℕ) : ℝ) / ((i₁ : ℝ) * d) := by
          rw [Finset.sum_const, card_filter_Ico_eq hr_le_M hM_le_n, nsmul_eq_mul, mul_one_div]
        have hM_sub : i₁ * d ≤ M - r.1 := by have := r.2; dsimp [M, s]; omega
        have hge1 : 1 ≤ ((M - r.1 : ℕ) : ℝ) / ((i₁ : ℝ) * d) := by
          rw [le_div_iff₀ (mul_pos hi1_pos_r hd_pos_r), one_mul]
          exact_mod_cast hM_sub
        exact (hge1.trans hS_sum.symm.le).trans
          (hS_lb.trans (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun v _ _ ↦ hy0 v))
      · have hbr_le_M : b_r ≤ M := not_lt.mp hM_lt
        by_cases hri : r.1 < i₁
        · have hi1_lt_br : i₁ < b_r :=
            strictMono_oneIdx σ (Fin.lt_def.mpr (by dsimp; omega))
          let S₁ : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ r.1 ≤ v.1 ∧ v.1 < i₁
          let S₂ : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ i₁ ≤ v.1 ∧ v.1 < b_r
          have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
            have := (Finset.mem_filter.mp hv₁).2.2
            have := (Finset.mem_filter.mp hv₂).2.1
            omega
          have hunion :
              (Finset.univ.filter fun v : Fin n ↦ r.1 ≤ v.1 ∧ v.1 < b_r) = S₁ ∪ S₂ := by
            ext v; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and]; omega
          rw [hunion, Finset.sum_union hdisj]
          have hS₁ : ∑ v ∈ S₁, y v = ((i₁ - r.1 : ℕ) : ℝ) / (i₁ : ℝ) := by
            have hcon : ∑ v ∈ S₁, y v = ∑ _ ∈ S₁, (1 / (i₁ : ℝ)) :=
              Finset.sum_congr rfl fun v hv ↦ by simp [y, (Finset.mem_filter.mp hv).2.2]
            rw [hcon, Finset.sum_const, card_filter_Ico_eq hri.le (hi1_le_M.trans hM_le_n),
              nsmul_eq_mul, mul_one_div]
          have hS₂ : ∑ v ∈ S₂, y v = ((b_r - i₁ : ℕ) : ℝ) / ((i₁ : ℝ) * d) := by
            have hcon : ∑ v ∈ S₂, y v = ∑ _ ∈ S₂, (1 / ((i₁ : ℝ) * d)) :=
              Finset.sum_congr rfl fun v hv ↦ by
                have hv' := (Finset.mem_filter.mp hv).2
                have hnot : ¬ v.1 < i₁ := by omega
                have hvM : v.1 < M := hv'.2.trans_le hbr_le_M
                simp [y, hnot, hvM]
            rw [hcon, Finset.sum_const, card_filter_Ico_eq hi1_lt_br.le hbr_le,
              nsmul_eq_mul, mul_one_div]
          have hgap_r : r.1 * d ≤ b_r - i₁ := by
            rcases (by omega : r.1 = 1 ∨ 2 ≤ r.1) with hr1 | hr2
            · have heq : b_r = i₂ := congrArg (oneIdx σ) (Fin.ext hr1)
              rw [hr1, heq, one_mul]
            · exact hgap r hr2 hri.le
          have h1_le : 1 ≤ ((i₁ - r.1 : ℕ) : ℝ) / (i₁ : ℝ) +
              ((b_r - i₁ : ℕ) : ℝ) / ((i₁ : ℝ) * d) := by
            have hle_num : (r.1 : ℝ) * d ≤ ((b_r - i₁ : ℕ) : ℝ) := by exact_mod_cast hgap_r
            have hsub_cast : ((i₁ - r.1 : ℕ) : ℝ) = (i₁ : ℝ) - r.1 := Nat.cast_sub hri.le
            have hdiv : ((i₁ - r.1 : ℕ) : ℝ) / (i₁ : ℝ) +
                (r.1 : ℝ) * d / ((i₁ : ℝ) * d) = 1 := by
              rw [hsub_cast]; field_simp [hi1_pos_r.ne', hd_pos_r.ne']; ring
            linarith [div_le_div_of_nonneg_right hle_num (mul_pos hi1_pos_r hd_pos_r).le]
          linarith
        · have hi1_le_r : i₁ ≤ r.1 := not_lt.mp hri
          have hcon :
              (∑ v ∈ Finset.univ.filter fun v : Fin n ↦ r.1 ≤ v.1 ∧ v.1 < b_r, y v) =
                ∑ _ ∈ Finset.univ.filter fun v : Fin n ↦ r.1 ≤ v.1 ∧ v.1 < b_r,
                  (1 / ((i₁ : ℝ) * d)) := by
            refine Finset.sum_congr rfl fun v hv ↦ ?_
            have hv' := (Finset.mem_filter.mp hv).2
            have hnot : ¬ v.1 < i₁ := by omega
            have hvM : v.1 < M := hv'.2.trans_le hbr_le_M
            simp [y, hnot, hvM]
          rw [hcon, Finset.sum_const, card_filter_Ico_eq hr_lt_br.le hbr_le, nsmul_eq_mul,
            mul_one_div]
          have hadd := oneIdx_add_sub_le σ (show r₁ ≤ r from Fin.le_def.mpr hi1_le_r)
          have hsub : i₁ * d ≤ b_r - r.1 := by
            have hr1_val : r₁.1 = i₁ := rfl
            rw [hr1_val] at hadd
            change oneIdx σ r₁ + (r.1 - i₁) ≤ b_r at hadd; omega
          rw [le_div_iff₀ (mul_pos hi1_pos_r hd_pos_r), one_mul]
          exact_mod_cast hsub
  have hsum_y : ∑ v : Fin n, y v =
      2 + ((σ.card : ℝ) - (i₁ : ℝ) - 1) / ((i₁ : ℝ) * ((i₂ : ℝ) - (i₁ : ℝ))) := by
    have hsplit : ∀ v : Fin n, y v =
        (if v.1 < i₁ then 1 / (i₁ : ℝ) else 0) +
          (if i₁ ≤ v.1 ∧ v.1 < M then 1 / ((i₁ : ℝ) * (d : ℝ)) else 0) := fun v ↦ by
      by_cases hv1 : v.1 < i₁ <;> by_cases hvM : v.1 < M <;> simp [y, hv1, hvM]
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul]
    have hcard1 : (Finset.univ.filter fun v : Fin n ↦ v.1 < i₁).card = i₁ :=
      card_filter_lt_eq (hi1_le_M.trans hM_le_n)
    have hcard2 : (Finset.univ.filter fun v : Fin n ↦ i₁ ≤ v.1 ∧ v.1 < M).card = M - i₁ :=
      card_filter_Ico_eq hi1_le_M hM_le_n
    rw [hcard1, hcard2]
    have hd_cast : (d : ℝ) = (i₂ : ℝ) - (i₁ : ℝ) := Nat.cast_sub hi12.le
    have hM_sub : ((M - i₁ : ℕ) : ℝ) = ((s : ℝ) - (i₁ : ℝ) - 1) + (i₁ : ℝ) * (d : ℝ) := by
      have hnat : M - i₁ = (s - 1 - i₁) + i₁ * d := by dsimp [M]; omega
      rw [hnat]; push_cast
      rw [Nat.cast_sub (by omega : i₁ ≤ s - 1), Nat.cast_sub (by omega : 1 ≤ s)]
      push_cast; ring
    rw [hM_sub, ← hd_cast]
    field_simp [hi1_pos_r.ne', hd_pos_r.ne']; ring
  have hprimal := waldschmidtConstant_le_of_submatrix_primal (K := K) hs y hy0 h1
    (fun a b hab _ ↦ hy_anti a b hab)
    (fun v _ _ ↦ hy_anti _ _ (Fin.le_def.mpr (by dsimp; omega)))
  rw [hsum_y] at hprimal
  simpa [i₁, i₂, d] using hprimal

private lemma first_tailInterval_mem_minimalPrimeFinsets {K : Type*} [Field K] {n : ℕ}
    (σ : Finset (Fin n)) (hs : σ.Nonempty) (h2 : 2 ≤ oneIdx σ ⟨0, hs.card_pos⟩)
    (hlt : oneIdx σ ⟨0, hs.card_pos⟩ ≤ σ.card - 1)
    (hgap : ∀ j : Fin σ.card, 2 ≤ j.1 → j.1 ≤ oneIdx σ ⟨0, hs.card_pos⟩ →
      oneIdx σ j - oneIdx σ ⟨0, hs.card_pos⟩ ≥
        j.1 * (oneIdx σ ⟨1, by omega⟩ - oneIdx σ ⟨0, hs.card_pos⟩)) :
    tailInterval σ ⟨0, hs.card_pos⟩ ∈ minimalPrimeFinsets (sfPrincipalBorelIdeal K σ) := by
  let i₁ := oneIdx σ ⟨0, hs.card_pos⟩
  let i₂ := oneIdx σ ⟨1, by omega⟩
  have hi12 : i₁ < i₂ := strictMono_oneIdx σ (Fin.lt_def.mpr Nat.zero_lt_one)
  let r₁ : Fin σ.card := ⟨i₁, by omega⟩
  rw [mem_minimalPrimeFinsets_iff, mem_minimalPrimes_sfPrincipalBorelIdeal_iff]
  refine ⟨tailInterval σ ⟨0, hs.card_pos⟩, rfl,
    ⟨⟨0, hs.card_pos⟩, tailInterval σ ⟨0, hs.card_pos⟩, IsSquarefreeBorelMove.refl _,
      Finset.Subset.rfl⟩, ?_⟩
  rintro D ⟨q, τ, hmove, hτD⟩ hDC
  have hτC : τ ⊆ tailInterval σ ⟨0, hs.card_pos⟩ := hτD.trans hDC
  have hcard_le : (tailInterval σ ⟨0, hs.card_pos⟩).card ≤ (tailInterval σ q).card := by
    rw [card_tailInterval_eq_oneIdx, card_tailInterval_eq_oneIdx]; dsimp
    change i₁ - 1 + 1 ≤ oneIdx σ q - (q.1 + 1) + 1
    by_cases hq0 : q.1 = 0
    · rw [hq0, congrArg (oneIdx σ) (Fin.ext hq0 : q = ⟨0, hs.card_pos⟩)]
    · by_cases hqi : q.1 ≤ i₁
      · have hqgap : q.1 * (i₂ - i₁) ≤ oneIdx σ q - i₁ := by
          rcases (by omega : q.1 = 1 ∨ 2 ≤ q.1) with hq1 | hq2
          · rw [hq1, one_mul, congrArg (oneIdx σ) (Fin.ext hq1 : q = ⟨1, by omega⟩)]
          · exact hgap q hq2 hqi
        have : q.1 ≤ q.1 * (i₂ - i₁) := Nat.le_mul_of_pos_right q.1 (by omega)
        have hpos := pos_le_oneIdx σ q; omega
      · have hrq : r₁ ≤ q := Fin.le_def.mpr (by dsimp [r₁]; omega)
        have hadd := oneIdx_add_sub_le σ hrq
        have hr1_gap := hgap r₁ h2 le_rfl
        have hmul : i₁ ≤ i₁ * (i₂ - i₁) := Nat.le_mul_of_pos_right i₁ (by omega)
        have hpos := pos_le_oneIdx σ q
        have hpos1 := pos_le_oneIdx σ r₁
        have hr1_val : r₁.1 = i₁ := rfl
        dsimp [i₁, i₂] at *; rw [hr1_val] at hadd hpos1 hr1_gap; omega
  exact (Finset.eq_of_subset_of_card_le hτC (by rw [hmove.card_eq]; exact hcard_le)) ▸ hτD

private lemma cutoff_tailInterval_mem_minimalPrimeFinsets {K : Type*} [Field K] {n : ℕ}
    (σ : Finset (Fin n)) (hs : σ.Nonempty) (h2 : 2 ≤ oneIdx σ ⟨0, hs.card_pos⟩)
    (hlt : oneIdx σ ⟨0, hs.card_pos⟩ ≤ σ.card - 1) :
    tailInterval σ ⟨oneIdx σ ⟨0, hs.card_pos⟩, by omega⟩ ∈
      minimalPrimeFinsets (sfPrincipalBorelIdeal K σ) := by
  let i₁ := oneIdx σ ⟨0, hs.card_pos⟩
  let r₁ : Fin σ.card := ⟨i₁, by omega⟩
  let C := tailInterval σ r₁
  rw [mem_minimalPrimeFinsets_iff, mem_minimalPrimes_sfPrincipalBorelIdeal_iff]
  refine ⟨C, rfl, ⟨r₁, C, IsSquarefreeBorelMove.refl _, Finset.Subset.rfl⟩, ?_⟩
  rintro D ⟨q, τ, hmove, hτD⟩ hDC
  have hτC : τ ⊆ C := hτD.trans hDC
  by_cases hqr : q < r₁
  · exfalso
    have hτ_sub : τ ⊆ Finset.univ.filter fun v : Fin n ↦ i₁ ≤ v.1 ∧ v.1 < oneIdx σ q := by
      intro v hv
      have hv1 := ((mem_tailInterval_iff_oneIdx σ r₁ v).mp (hτC hv)).1
      have hv2 := mem_borelMove_tailInterval_le hmove hv
      rw [Fin.le_def] at hv2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_, ?_⟩
      · have hr1_val : r₁.1 = i₁ := rfl; rw [hr1_val] at hv1; omega
      · rw [oneIdx_def]; exact Nat.lt_succ_of_le hv2
    have hq_le : oneIdx σ q ≤ n := oneIdx_le σ q
    have hi1_le : i₁ ≤ oneIdx σ q :=
      (strictMono_oneIdx σ).monotone (Fin.le_def.mpr (Nat.zero_le q.1))
    have hcard_le := (Finset.card_le_card hτ_sub).trans
      (card_filter_Ico_eq hi1_le hq_le).le
    rw [hmove.card_eq, card_tailInterval_eq_oneIdx] at hcard_le
    have hq_val : q.1 < i₁ := hqr
    have hpos := pos_le_oneIdx σ q
    omega
  · have hrq : r₁ ≤ q := not_lt.mp hqr
    have hcard_le : C.card ≤ τ.card := by
      rw [hmove.card_eq, card_tailInterval_eq_oneIdx, card_tailInterval_eq_oneIdx]
      have hadd := oneIdx_add_sub_le σ hrq
      have hpos_r := pos_le_oneIdx σ r₁; have hpos_q := pos_le_oneIdx σ q
      have hr1_val : r₁.1 = i₁ := rfl
      omega
    exact (Finset.eq_of_subset_of_card_le hτC hcard_le) ▸ hτD

private lemma family_maxGap_mem_minimalPrimeFinsets {K : Type*} [Field K] {n : ℕ}
    (σ : Finset (Fin n)) (hs : σ.Nonempty) (h2 : 2 ≤ oneIdx σ ⟨0, hs.card_pos⟩)
    (hlt : oneIdx σ ⟨0, hs.card_pos⟩ ≤ σ.card - 1)
    (h_ge : oneIdx σ ⟨oneIdx σ ⟨0, hs.card_pos⟩, by omega⟩ ≥ σ.card - 1)
    {C : Finset (Fin n)}
    (hmove : IsSquarefreeBorelMove C (tailInterval σ (maxGap σ hs)))
    (hdisj : Disjoint (Finset.Iio ⟨oneIdx σ ⟨0, hs.card_pos⟩, by
      have hcard_n : σ.card ≤ n := by simpa using σ.card_le_univ
      have := hs.card_pos; omega⟩) C)
    (hIoc : Finset.Ioc (σ.orderEmbOfFin rfl ⟨oneIdx σ ⟨0, hs.card_pos⟩, by omega⟩)
      (σ.orderEmbOfFin rfl (maxGap σ hs)) ⊆ C) :
    C ∈ minimalPrimeFinsets (sfPrincipalBorelIdeal K σ) := by
  let i₁ := oneIdx σ ⟨0, hs.card_pos⟩
  let r₁ : Fin σ.card := ⟨i₁, by omega⟩
  let r_max := maxGap σ hs
  have hcard_n : σ.card ≤ n := by simpa using σ.card_le_univ
  refine mem_minimalPrimeFinsets_sfPrincipalBorelIdeal_of_lt_card σ
    ((mem_gapIndices_iff σ r_max).mp (maxGap_mem_gapIndices σ hs)) hmove ?_
  intro q _ hq_lt
  have hq_val_lt : q.1 < σ.card - 1 := by
    have : q.1 < r_max.1 := hq_lt; dsimp [r_max] at this; rwa [maxGap_val] at this
  by_cases hqi : q.1 < i₁
  · have hsub : C ∩ Finset.Iic (σ.orderEmbOfFin rfl q) ⊆
        Finset.univ.filter fun v : Fin n ↦ i₁ ≤ v.1 ∧ v.1 < oneIdx σ q := by
      intro v hv; rw [Finset.mem_inter, Finset.mem_Iic] at hv
      have h1 : i₁ < n := by have := hs.card_pos; dsimp [i₁]; omega
      have hv_not : v ∉ Finset.Iio ⟨i₁, h1⟩ := Finset.disjoint_right.mp hdisj hv.1
      rw [Finset.mem_Iio, Fin.lt_def] at hv_not
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ v, not_lt.mp hv_not, ?_⟩
      have hvle : v.1 ≤ (σ.orderEmbOfFin rfl q).1 := hv.2
      rw [oneIdx_def]; exact Nat.lt_succ_of_le hvle
    have hi1_le_bq : i₁ ≤ oneIdx σ q :=
      (strictMono_oneIdx σ).monotone (Fin.le_def.mpr (Nat.zero_le q.1))
    have hle := (Finset.card_le_card hsub).trans
      (card_filter_Ico_eq hi1_le_bq (oneIdx_le σ q)).le
    rw [card_tailInterval_eq_oneIdx]; omega
  · have hr1_le_q : r₁ ≤ q := Fin.le_def.mpr (by dsimp [r₁]; exact not_lt.mp hqi)
    let tail_q := Finset.Ioc (σ.orderEmbOfFin rfl q) (σ.orderEmbOfFin rfl r_max)
    have htail_sub : tail_q ⊆ C := fun v hv ↦ hIoc <| by
      rw [Finset.mem_Ioc] at hv ⊢
      exact ⟨((σ.orderEmbOfFin rfl).monotone hr1_le_q).trans_lt hv.1, hv.2⟩
    have hdisj_I : Disjoint (C ∩ Finset.Iic (σ.orderEmbOfFin rfl q)) tail_q :=
      Finset.disjoint_left.mpr fun v hv1 hv2 ↦
        (Finset.mem_Iic.mp (Finset.mem_inter.mp hv1).2).not_gt (Finset.mem_Ioc.mp hv2).1
    have hunion_sub : (C ∩ Finset.Iic (σ.orderEmbOfFin rfl q)) ∪ tail_q ⊆ C :=
      Finset.union_subset Finset.inter_subset_left htail_sub
    have hcard_sum :
        (C ∩ Finset.Iic (σ.orderEmbOfFin rfl q)).card + tail_q.card ≤ C.card := by
      rw [← Finset.card_union_of_disjoint hdisj_I]; exact Finset.card_le_card hunion_sub
    have hlt_emb : (σ.orderEmbOfFin rfl q).1 < (σ.orderEmbOfFin rfl r_max).1 :=
      (σ.orderEmbOfFin rfl).strictMono hq_lt
    have htail_card : tail_q.card = oneIdx σ r_max - oneIdx σ q := by
      rw [Fin.card_Ioc, oneIdx_def, oneIdx_def]; omega
    have hC_card : C.card = oneIdx σ r_max - (σ.card - 1) := by
      have hpos_m := pos_le_oneIdx σ r_max
      rw [hmove.card_eq, card_tailInterval_eq_oneIdx]
      dsimp [r_max] at hpos_m ⊢; rw [maxGap_val] at hpos_m ⊢; omega
    have hbq_ge_a : σ.card - 1 ≤ oneIdx σ q :=
      h_ge.trans ((strictMono_oneIdx σ).monotone hr1_le_q)
    have hbq_le_is : oneIdx σ q ≤ oneIdx σ r_max :=
      (strictMono_oneIdx σ).monotone (le_maxGap σ hs q)
    rw [htail_card, hC_card] at hcard_sum
    rw [card_tailInterval_eq_oneIdx]
    have hpos := pos_le_oneIdx σ q; omega

/-- Equality holds in `upperBound_waldschmidtConstant` when `i_{i_1 + 1} ≥ s - 1` and
`i_1 (i_2 - i_1) = i_{i_1 + 1} - i_1`. -/
theorem waldschmidtConstant_eq_upperBound {K : Type*} [Field K] {n : ℕ} (σ : Finset (Fin n))
    (hs : σ.Nonempty) (h2 : 2 ≤ oneIdx σ ⟨0, hs.card_pos⟩)
    (hlt : oneIdx σ ⟨0, hs.card_pos⟩ ≤ σ.card - 1)
    (hgap : ∀ j : Fin σ.card, 2 ≤ j.1 → j.1 ≤ oneIdx σ ⟨0, hs.card_pos⟩ →
      oneIdx σ j - oneIdx σ ⟨0, hs.card_pos⟩ ≥
        j.1 * (oneIdx σ ⟨1, by omega⟩ - oneIdx σ ⟨0, hs.card_pos⟩))
    (h_ge : oneIdx σ ⟨oneIdx σ ⟨0, hs.card_pos⟩, by omega⟩ ≥ σ.card - 1)
    (h_eq : oneIdx σ ⟨0, hs.card_pos⟩ *
        (oneIdx σ ⟨1, by omega⟩ - oneIdx σ ⟨0, hs.card_pos⟩) =
      oneIdx σ ⟨oneIdx σ ⟨0, hs.card_pos⟩, by omega⟩ - oneIdx σ ⟨0, hs.card_pos⟩) :
    waldschmidtConstant (sfPrincipalBorelIdeal K σ) =
      2 + ((σ.card : ℝ) - oneIdx σ ⟨0, hs.card_pos⟩ - 1) /
        ((oneIdx σ ⟨0, hs.card_pos⟩ : ℝ) *
          (oneIdx σ ⟨1, by omega⟩ - oneIdx σ ⟨0, hs.card_pos⟩)) := by
  have hub := upperBound_waldschmidtConstant (K := K) σ hs h2 hlt hgap
  let s := σ.card
  let i₁ := oneIdx σ ⟨0, hs.card_pos⟩
  let i₂ := oneIdx σ ⟨1, by omega⟩
  let r₁ : Fin s := ⟨i₁, by omega⟩
  let r_max := maxGap σ hs
  let a := oneIdx σ r₁
  let i_s := oneIdx σ r_max
  have hi12 : i₁ < i₂ := strictMono_oneIdx σ (Fin.lt_def.mpr Nat.zero_lt_one)
  have ha_ge_i1 : i₁ + 2 ≤ a := by
    have hpos : 1 ≤ i₂ - i₁ := by omega
    have hmul : 2 ≤ i₁ * (i₂ - i₁) := h2.trans (Nat.le_mul_of_pos_right i₁ hpos)
    have hle : i₁ ≤ a := (strictMono_oneIdx σ).monotone (Fin.le_def.mpr (Nat.zero_le _))
    have heq' : i₁ * (i₂ - i₁) = a - i₁ := h_eq
    omega
  have ha_le_is : a ≤ i_s := (strictMono_oneIdx σ).monotone (le_maxGap σ hs r₁)
  have his_le_n : i_s ≤ n := oneIdx_le σ r_max
  have hcard_n : σ.card ≤ n := by simpa using σ.card_le_univ
  let c : Fin n := ⟨i₁, by have := hs.card_pos; dsimp [i₁]; omega⟩
  let d : Fin n := σ.orderEmbOfFin rfl r₁
  have hd_val : d.1 + 1 = a := by dsimp [d, a]; rw [oneIdx_def]
  have hcd : c ≤ d := Fin.le_def.mpr (by dsimp [c]; omega)
  have hdb : d ≤ σ.orderEmbOfFin rfl r_max := (σ.orderEmbOfFin rfl).monotone (le_maxGap σ hs r₁)
  have hrd : r_max.1 ≤ d.1 + 1 := by rw [maxGap_val, hd_val]; exact h_ge
  let C₁ := tailInterval σ ⟨0, hs.card_pos⟩
  let C₂ := tailInterval σ r₁
  let F₃ : Finset (Finset (Fin n)) := Finset.univ.filter fun C : Finset (Fin n) ↦
    IsSquarefreeBorelMove C (tailInterval σ r_max) ∧ Disjoint (Finset.Iio c) C ∧
      Finset.Ioc d (σ.orderEmbOfFin rfl r_max) ⊆ C
  have hF₃_card : F₃.card = Nat.choose (a - i₁) (a - (s - 1)) := by
    have hcnt := card_filter_borelMove_tailInterval σ r_max hcd hdb hrd
    have hd1 : d.1 + 1 - c.1 = a - i₁ := by rw [hd_val]
    have hd2 : d.1 + 1 - r_max.1 = a - (s - 1) := by rw [hd_val, maxGap_val]
    dsimp [F₃]; rw [hcnt, hd1, hd2]
  have hchoose_le : a - (s - 1) ≤ a - i₁ := by omega
  have hF₃_pos : 0 < F₃.card := by rw [hF₃_card]; exact Nat.choose_pos hchoose_le
  have ha_sub_i1_pos : (0 : ℝ) < (a : ℝ) - i₁ := by
    have : (i₁ : ℝ) + 2 ≤ a := by exact_mod_cast ha_ge_i1
    linarith
  have hF₃_pos_r : (0 : ℝ) < (F₃.card : ℝ) := by exact_mod_cast hF₃_pos
  let w₂ : ℝ := ((s : ℝ) - i₁ - 1) / ((a : ℝ) - i₁)
  let w₃ : ℝ := 1 / (F₃.card : ℝ)
  let z₁ : Finset (Fin n) → ℝ := fun C ↦ if C = C₁ then 1 else 0
  let z₂ : Finset (Fin n) → ℝ := fun C ↦ if C = C₂ then w₂ else 0
  let z₃ : Finset (Fin n) → ℝ := fun C ↦ if C ∈ F₃ then w₃ else 0
  let z : Finset (Fin n) → ℝ := fun C ↦ z₁ C + z₂ C + z₃ C
  have hw2_nonneg : 0 ≤ w₂ := by
    have : (i₁ : ℝ) + 1 ≤ s := by exact_mod_cast (by omega : i₁ + 1 ≤ s)
    exact div_nonneg (by linarith) ha_sub_i1_pos.le
  have hz0 : ∀ C, 0 ≤ z C := fun C ↦ by
    have hz1_nn : 0 ≤ z₁ C := by dsimp [z₁]; split_ifs <;> norm_num
    have hz2_nn : 0 ≤ z₂ C := by dsimp [z₂]; split_ifs <;> [exact hw2_nonneg; exact le_rfl]
    have hz3_nn : 0 ≤ z₃ C := by dsimp [z₃]; split_ifs <;> positivity
    exact add_nonneg (add_nonneg hz1_nn hz2_nn) hz3_nn
  let M := minimalPrimeFinsets (sfPrincipalBorelIdeal K σ)
  have hC₁M : C₁ ∈ M := first_tailInterval_mem_minimalPrimeFinsets σ hs h2 hlt hgap
  have hC₂M : C₂ ∈ M := cutoff_tailInterval_mem_minimalPrimeFinsets σ hs h2 hlt
  have hF₃M : F₃ ⊆ M := fun C hC ↦ by
    obtain ⟨hm, hd', hioc⟩ := (Finset.mem_filter.mp hC).2
    exact family_maxGap_mem_minimalPrimeFinsets σ hs h2 hlt h_ge hm hd' hioc
  have hz_supp : ∀ C, z C ≠ 0 → C ∈ M := fun C hne ↦ by
    by_contra hnot
    have h1 : z₁ C = 0 := by
      dsimp [z₁]; exact ite_eq_right fun (h : C = C₁) ↦ hnot (h.symm ▸ hC₁M)
    have h2' : z₂ C = 0 := by
      dsimp [z₂]; exact ite_eq_right fun (h : C = C₂) ↦ hnot (h.symm ▸ hC₂M)
    have h3' : z₃ C = 0 := by dsimp [z₃]; exact ite_eq_right fun h ↦ hnot (hF₃M h)
    exact hne (by simp [z, h1, h2', h3'])
  have hz1 : ∀ v : Fin n, (∑ C ∈ M with v ∈ C, z C) ≤ 1 := fun v ↦ by
    rw [Finset.sum_filter]
    have hite_add : ∀ (p : Prop) [Decidable p] (a b c : ℝ),
        (if p then a + b + c else 0) =
          (if p then a else 0) + (if p then b else 0) + (if p then c else 0) := by
      intro p _ a b c; by_cases hp : p <;> simp [hp]
    have h1_swap : ∀ C : Finset (Fin n),
        (if v ∈ C then z₁ C else 0) =
          (if C = C₁ then (if v ∈ C₁ then (1 : ℝ) else 0) else 0) := fun C ↦ by
      by_cases h1 : C = C₁
      · rw [h1]; by_cases hv : v ∈ C₁ <;> simp [z₁, hv]
      · simp [z₁, h1]
    have h2_swap : ∀ C : Finset (Fin n),
        (if v ∈ C then z₂ C else 0) =
          (if C = C₂ then (if v ∈ C₂ then w₂ else 0) else 0) := fun C ↦ by
      by_cases h2' : C = C₂
      · rw [h2']; by_cases hv : v ∈ C₂ <;> simp [z₂, hv]
      · simp [z₂, h2']
    have h3_swap : ∀ C : Finset (Fin n),
        (if v ∈ C then z₃ C else 0) =
          (if C ∈ F₃ then (if v ∈ C then w₃ else 0) else 0) := fun C ↦ by
      by_cases hv : v ∈ C <;> by_cases h3' : C ∈ F₃ <;> simp [z₃, hv, h3']
    have hsum_split :
        (∑ C ∈ M, if v ∈ C then z C else 0) =
          (∑ C ∈ M, if C = C₁ then (if v ∈ C₁ then (1 : ℝ) else 0) else 0) +
          (∑ C ∈ M, if C = C₂ then (if v ∈ C₂ then w₂ else 0) else 0) +
          (∑ C ∈ M, if C ∈ F₃ then (if v ∈ C then w₃ else 0) else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      dsimp only [z]
      rw [hite_add, h1_swap C, h2_swap C, h3_swap C]
    rw [hsum_split, Finset.sum_ite_eq' M C₁ _, Finset.sum_ite_eq' M C₂ _,
      ite_eq_left hC₁M, ite_eq_left hC₂M]
    have hterm3 :
        (∑ C ∈ M, if C ∈ F₃ then (if v ∈ C then w₃ else 0) else 0) =
          ((F₃.filter (fun C ↦ v ∈ C)).card : ℝ) * w₃ := by
      calc (∑ C ∈ M, if C ∈ F₃ then (if v ∈ C then w₃ else 0) else 0)
          = ∑ C ∈ M.filter (· ∈ F₃), (if v ∈ C then w₃ else 0) :=
            (Finset.sum_filter _ _).symm
        _ = ∑ C ∈ F₃, (if v ∈ C then w₃ else 0) := by
            rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hF₃M]
        _ = ∑ _C ∈ F₃.filter (fun C ↦ v ∈ C), w₃ := (Finset.sum_filter _ _).symm
        _ = ((F₃.filter (fun C ↦ v ∈ C)).card : ℝ) * w₃ := by
            rw [Finset.sum_const, nsmul_eq_mul]
    rw [hterm3]
    have hvC₁ : v ∈ C₁ ↔ v.1 < i₁ := by
      dsimp [C₁]; rw [mem_tailInterval_iff_oneIdx]
      change 0 + 1 ≤ v.1 + 1 ∧ v.1 + 1 ≤ i₁ ↔ _; omega
    have hvC₂ : v ∈ C₂ ↔ i₁ ≤ v.1 ∧ v.1 < a := by
      dsimp [C₂]; rw [mem_tailInterval_iff_oneIdx]; dsimp [a, r₁]; omega
    by_cases hv1 : v.1 < i₁
    · have hv_C1 : v ∈ C₁ := hvC₁.mpr hv1
      have hv_C2 : v ∉ C₂ := fun h ↦ by have := (hvC₂.mp h).1; omega
      have hfilt3 : F₃.filter (fun C ↦ v ∈ C) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro C hC hmem
        have hd_C := (Finset.mem_filter.mp hC).2.2.1
        exact Finset.disjoint_left.mp hd_C (Finset.mem_Iio.mpr (Fin.lt_def.mpr hv1)) hmem
      simp [hv_C1, hv_C2, hfilt3]
    · by_cases hva : v.1 < a
      · have hv_C1 : v ∉ C₁ := fun h ↦ hv1 (hvC₁.mp h)
        have hv_C2 : v ∈ C₂ := hvC₂.mpr ⟨not_lt.mp hv1, hva⟩
        simp only [hv_C1, ↓reduceIte, hv_C2, zero_add]
        have hce : c ≤ v := Fin.le_def.mpr (by dsimp [c]; omega)
        have hed : v ≤ d := Fin.le_def.mpr (by omega)
        by_cases hsa : s ≤ a
        · have hrd' : r_max.1 ≤ d.1 := by rw [maxGap_val]; omega
          have hmem_card :
              (F₃.filter (fun C ↦ v ∈ C)).card = Nat.choose (a - i₁ - 1) (a - s) := by
            have heq : F₃.filter (fun C ↦ v ∈ C) =
                Finset.univ.filter fun τ : Finset (Fin n) ↦
                  IsSquarefreeBorelMove τ (tailInterval σ r_max) ∧ Disjoint (Finset.Iio c) τ ∧
                    Finset.Ioc d (σ.orderEmbOfFin rfl r_max) ⊆ τ ∧ v ∈ τ := by
              ext τ; simp only [F₃, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
            rw [heq, card_filter_borelMove_tailInterval_mem σ r_max hce hed hdb hrd']
            have h1 : d.1 - c.1 = a - i₁ - 1 := by dsimp [c]; omega
            have h2' : d.1 - r_max.1 = a - s := by rw [maxGap_val]; omega
            rw [h1, h2']
          rw [hmem_card, show w₃ = 1 / (Nat.choose (a - i₁) (a - (s - 1)) : ℝ) by
              simp [w₃, hF₃_card],
            mul_one_div, show a - s = (a - (s - 1)) - 1 by omega,
            show a - i₁ - 1 = (a - i₁) - 1 by rfl,
            choose_pred_div_choose_eq (by omega : 1 ≤ a - (s - 1)) hchoose_le]
          have hs_cast : ((a - (s - 1) : ℕ) : ℝ) = (a : ℝ) - (s : ℝ) + 1 := by
            rw [Nat.cast_sub (by omega : s - 1 ≤ a), Nat.cast_sub (by omega : 1 ≤ s)]; ring
          have ha_cast : ((a - i₁ : ℕ) : ℝ) = (a : ℝ) - (i₁ : ℝ) :=
            Nat.cast_sub (by omega : i₁ ≤ a)
          rw [hs_cast, ha_cast, show w₂ = ((s : ℝ) - i₁ - 1) / ((a : ℝ) - i₁) from rfl,
            ← add_div, show ((s : ℝ) - i₁ - 1) + ((a : ℝ) - (s : ℝ) + 1) = (a : ℝ) - i₁ by ring,
            div_self ha_sub_i1_pos.ne']
        · have hge_a : s - 1 ≤ a := by rw [← hd_val, ← maxGap_val]; exact hrd
          have hsa_eq : a = s - 1 := by omega
          have hrd_lt : d.1 < r_max.1 := by rw [maxGap_val]; omega
          have hmem_card : (F₃.filter (fun C ↦ v ∈ C)).card = 0 := by
            have heq : F₃.filter (fun C ↦ v ∈ C) =
                Finset.univ.filter fun τ : Finset (Fin n) ↦
                  IsSquarefreeBorelMove τ (tailInterval σ r_max) ∧ Disjoint (Finset.Iio c) τ ∧
                    Finset.Ioc d (σ.orderEmbOfFin rfl r_max) ⊆ τ ∧ v ∈ τ := by
              ext τ; simp only [F₃, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
            rw [heq, card_filter_borelMove_tailInterval_mem_eq_zero_of_lt σ r_max hed hdb hrd_lt]
          have hne : (s : ℝ) - 1 - (i₁ : ℝ) ≠ 0 := by
            have : (i₁ : ℝ) + 3 ≤ s := by exact_mod_cast (by omega : i₁ + 3 ≤ s)
            linarith
          have hw2_one : w₂ = 1 := by
            dsimp [w₂]; rw [hsa_eq, Nat.cast_sub (by omega : 1 ≤ s)]; push_cast
            rw [show (s : ℝ) - (i₁ : ℝ) - 1 = (s : ℝ) - 1 - (i₁ : ℝ) by ring, div_self hne]
          simp [hmem_card, hw2_one]
      · have hv_C1 : v ∉ C₁ := fun h ↦ hv1 (hvC₁.mp h)
        have hv_C2 : v ∉ C₂ := fun h ↦ hva (hvC₂.mp h).2
        simp only [hv_C1, ↓reduceIte, hv_C2, zero_add]
        by_cases hvis : v.1 < i_s
        · have hvIoc : v ∈ Finset.Ioc d (σ.orderEmbOfFin rfl r_max) := by
            refine Finset.mem_Ioc.mpr ⟨Fin.lt_def.mpr (by omega), Fin.le_def.mpr ?_⟩
            dsimp [i_s] at hvis; rw [oneIdx_def] at hvis; omega
          have hfilt_eq : F₃.filter (fun C ↦ v ∈ C) = F₃ :=
            Finset.filter_true_of_mem fun C hC ↦ (Finset.mem_filter.mp hC).2.2.2 hvIoc
          rw [hfilt_eq]; dsimp [w₃]; rw [mul_one_div, div_self hF₃_pos_r.ne']
        · have hfilt_empty : F₃.filter (fun C ↦ v ∈ C) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro C hC hvC
            have hle : v.1 ≤ (σ.orderEmbOfFin rfl r_max).1 :=
              mem_borelMove_tailInterval_le (Finset.mem_filter.mp hC).2.1 hvC
            dsimp [i_s] at hvis; rw [oneIdx_def] at hvis; omega
          simp [hfilt_empty]
  have hsum_z : ∑ C ∈ M, z C =
      2 + ((σ.card : ℝ) - (i₁ : ℝ) - 1) / ((i₁ : ℝ) * ((i₂ : ℝ) - (i₁ : ℝ))) := by
    have hsplit : ∑ C ∈ M, z C =
        (∑ C ∈ M, z₁ C) + (∑ C ∈ M, z₂ C) + (∑ C ∈ M, z₃ C) := by
      simp_rw [z, Finset.sum_add_distrib]
    have ht1 : ∑ C ∈ M, z₁ C = 1 := by
      dsimp [z₁]; rw [Finset.sum_ite_eq' M C₁ _, ite_eq_left hC₁M]
    have ht2 : ∑ C ∈ M, z₂ C = w₂ := by
      dsimp [z₂]; rw [Finset.sum_ite_eq' M C₂ _, ite_eq_left hC₂M]
    have ht3 : ∑ C ∈ M, z₃ C = 1 := by
      dsimp [z₃]; rw [Finset.sum_ite_mem M F₃ _, Finset.inter_eq_right.mpr hF₃M,
        Finset.sum_const, nsmul_eq_mul]
      dsimp [w₃]; rw [mul_one_div, div_self hF₃_pos_r.ne']
    rw [hsplit, ht1, ht2, ht3]
    have heq_r : (i₁ : ℝ) * ((i₂ : ℝ) - (i₁ : ℝ)) = (a : ℝ) - (i₁ : ℝ) := by
      have h1 : ((i₁ * (i₂ - i₁) : ℕ) : ℝ) = ((a - i₁ : ℕ) : ℝ) := by exact_mod_cast h_eq
      push_cast [Nat.cast_sub hi12.le, Nat.cast_sub (by omega : i₁ ≤ a)] at h1
      exact h1
    dsimp [w₂]; rw [heq_r]; ring
  have hlb := le_waldschmidtConstant_of_dual (isSquarefreeMonomialIdeal_sfPrincipalBorelIdeal K σ)
    (sfPrincipalBorelIdeal_ne_bot K σ) (sfPrincipalBorelIdeal_ne_top K hs) hz0 hz_supp hz1
  rw [hsum_z] at hlb
  dsimp [i₁, i₂] at hlb
  exact le_antisymm hub hlb

end UpperBoundTheorem

/-! ### 3. Infinite equality family example -/

section UpperBoundExample

/-- Infinite family witnessing equality in the conditional upper bound: for `m = x_2 x_5 x_8 x_{i_4}
\cdots x_{i_8}` with `i_4 ≥ 10`, `waldschmidtConstant (sfPrincipalBorelIdeal K σ) = 17 / 6`. -/
theorem example_upperBound_equality_family {K : Type*} [Field K] {n : ℕ}
    (a₃ a₄ a₅ a₆ a₇ : Fin n) (ha₃ : 9 ≤ a₃.1)
    (h34 : a₃ < a₄) (h45 : a₄ < a₅) (h56 : a₅ < a₆) (h67 : a₆ < a₇) :
    let σ : Finset (Fin n) :=
      {⟨1, by omega⟩, ⟨4, by omega⟩, ⟨7, by omega⟩, a₃, a₄, a₅, a₆, a₇}
    waldschmidtConstant (sfPrincipalBorelIdeal K σ) = 17 / 6 := by
  intro σ
  let b₀ : Fin n := ⟨1, by omega⟩
  let b₁ : Fin n := ⟨4, by omega⟩
  let b₂ : Fin n := ⟨7, by omega⟩
  have hb01 : b₀ < b₁ := Fin.lt_def.mpr (by dsimp [b₀, b₁]; omega)
  have hb12 : b₁ < b₂ := Fin.lt_def.mpr (by dsimp [b₁, b₂]; omega)
  have hb2a3 : b₂ < a₃ := Fin.lt_def.mpr (by dsimp [b₂]; omega)
  let f : Fin 8 → Fin n := ![b₀, b₁, b₂, a₃, a₄, a₅, a₆, a₇]
  have hf_mono : StrictMono f := Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
    fin_cases k <;>
      first | exact hb01 | exact hb12 | exact hb2a3 | exact h34 | exact h45 | exact h56 | exact h67
  have hσ_eq : σ = Finset.univ.image f := by
    ext v; simp only [σ, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩, ⟨7, rfl⟩]
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp [f, b₀, b₁, b₂]
  have hcard : σ.card = 8 := by
    rw [hσ_eq, Finset.card_image_of_injective _ hf_mono.injective, Finset.card_fin]
  have hf_mem : ∀ i : Fin 8, f i ∈ σ := fun i ↦ by
    rw [hσ_eq]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)
  have hf_emb := Finset.orderEmbOfFin_unique hcard hf_mem hf_mono
  have hs : σ.Nonempty := ⟨b₀, by simp [σ, b₀]⟩
  have hone : ∀ (k : Fin 8) (hk : k.1 < σ.card),
      oneIdx σ ⟨k.1, hk⟩ = (f k).1 + 1 := fun k hk ↦ by
    rw [oneIdx_def, ← orderEmb_cast σ hcard rfl rfl, ← congrFun hf_emb k]
  have h1_lt : 1 < σ.card := by rw [hcard]; omega
  have h2_lt : 2 < σ.card := by rw [hcard]; omega
  have hi1 : oneIdx σ ⟨0, hs.card_pos⟩ = 2 := by
    rw [hone ⟨0, by decide⟩ hs.card_pos]; simp [f, b₀]
  have hi2 : oneIdx σ ⟨1, h1_lt⟩ = 5 := by
    rw [hone ⟨1, by decide⟩ h1_lt]; simp [f, b₁]
  have hi3 : oneIdx σ ⟨oneIdx σ ⟨0, hs.card_pos⟩, by rw [hi1]; exact h2_lt⟩ = 8 := by
    have hidx :
        (⟨oneIdx σ ⟨0, hs.card_pos⟩, by rw [hi1]; exact h2_lt⟩ : Fin σ.card) = ⟨2, h2_lt⟩ :=
      Fin.ext hi1
    rw [hidx, hone ⟨2, by decide⟩ h2_lt]; simp [f, b₂]
  have hweq := waldschmidtConstant_eq_upperBound (K := K) σ hs
    (by rw [hi1]) (by rw [hi1, hcard]; omega)
    (fun j hj1 hj2 ↦ by
      rw [hi1] at hj2
      let j₂ : Fin σ.card := ⟨2, h2_lt⟩
      have hj_val : j.1 = 2 := by omega
      have hj_idx : j = j₂ := Fin.ext hj_val
      rw [hj_idx]
      have h3' : oneIdx σ ⟨2, h2_lt⟩ = 8 := by
        rw [hone ⟨2, by decide⟩ h2_lt]; simp [f, b₂]
      dsimp only [j₂]; rw [h3', hi2, hi1])
    (by rw [hi3, hcard]; omega)
    (by rw [hi3, hi2, hi1])
  have hcard_r : (σ.card : ℝ) = 8 := by exact_mod_cast hcard
  have hnum : (σ.card : ℝ) - (oneIdx σ ⟨0, hs.card_pos⟩ : ℝ) - 1 = 5 := by
    rw [hi1, hcard_r]; norm_num
  have hden : (oneIdx σ ⟨0, hs.card_pos⟩ : ℝ) *
      ((oneIdx σ ⟨1, h1_lt⟩ : ℝ) - (oneIdx σ ⟨0, hs.card_pos⟩ : ℝ)) = 6 := by
    rw [hi2, hi1]; norm_num
  rw [hweq, hnum, hden]; norm_num

end UpperBoundExample

end Papers.arxiv_2609_32524
end
