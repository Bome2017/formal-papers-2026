module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bertuzzo, Alberto Ravagnani, Eitan
   Yaakobi, "The DNA Coverage Depth Problem: Duality, Weight Distributions, and Applications",
   arXiv:2603.06489, https://arxiv.org/abs/2603.06489, DOI:
   https://doi.org/10.1109/tit.2026.3744572. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2603_06489.Defs
public import Papers.arxiv_2603_06489.InfoSets

import Mathlib.Basic.Real.ENatENNReal

/-!
# General Coverage Depth Formula

This module formalizes **Proposition (`E_k[C]_general_formula`)** of Section 4 of
Bertuzzo–Ravagnani–Yaakobi (`arXiv:2603.06489`):
$$\mathbb{E}[\mathcal{C}] = n H_n - \sum_{s=k}^{n-1}
\frac{\alpha(\mathcal{C}, s)}{\binom{n-1}{s}},$$
proved via the one-step recurrence for surjective draw counts and layer-cake integration,
together with explicit finiteness `lintegral_matrixCoverageTime_ne_top`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Matrix
open Finset MeasureTheory ProbabilityTheory TauCeti

namespace Papers.arxiv_2603_06489

/-! ### Surjective draw counts and general expectation formula -/

section GeneralFormula

/-- Number of sequences `f : Fin t → ι` whose image equals `S`. -/
private def surjectiveMapCount {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℕ)
    (S : Finset ι) : ℕ :=
  #{f : Fin t → ι | Finset.univ.image f = S}

private lemma surjectiveMapCount_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    surjectiveMapCount 0 S = if S = ∅ then 1 else 0 := by
  have heq : Finset.univ.filter (fun f : Fin 0 → ι ↦ Finset.univ.image f = S) =
      if S = ∅ then Finset.univ else ∅ := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have himg : (Finset.univ.image f : Finset ι) = ∅ := by simp
    rw [himg]
    constructor
    · intro h
      have hS : S = ∅ := h.symm
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hS hn)]
      exact Finset.mem_univ f
    · intro h
      by_cases hS : S = ∅
      · exact hS.symm
      · simp [hS] at h
  rw [surjectiveMapCount, heq]
  split_ifs <;> simp

private lemma insert_eq_iff_mem_and {ι : Type*} [DecidableEq ι] (x : ι) (T S : Finset ι) :
    insert x T = S ↔ x ∈ S ∧ (T = S ∨ T = S.erase x) := by
  constructor
  · intro h
    refine ⟨h ▸ Finset.mem_insert_self x T, ?_⟩
    by_cases hx : x ∈ T
    · left; rw [← h, Finset.insert_eq_of_mem hx]
    · right; rw [← h, Finset.erase_insert hx]
  · rintro ⟨hx, rfl | rfl⟩
    · exact Finset.insert_eq_of_mem hx
    · exact Finset.insert_erase hx

private lemma surjectiveMapCount_succ {ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℕ)
    (S : Finset ι) :
    surjectiveMapCount (t + 1) S =
      S.card * surjectiveMapCount t S + ∑ x ∈ S, surjectiveMapCount t (S.erase x) := by
  let e : (Fin (t + 1) → ι) ≃ ι × (Fin t → ι) :=
    { toFun := fun f ↦ (f (Fin.last t), f ∘ Fin.castSucc)
      invFun := fun p ↦ Fin.snoc p.2 p.1
      left_inv := fun f ↦ by
        ext i
        rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl <;> simp
      right_inv := fun p ↦ by ext <;> simp }
  have himg_eq : ∀ f : Fin (t + 1) → ι,
      Finset.univ.image f = insert (f (Fin.last t)) (Finset.univ.image (f ∘ Fin.castSucc)) := by
    intro f
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Function.comp_apply]
    constructor
    · rintro ⟨i, rfl⟩
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · exact Or.inr ⟨j, rfl⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨Fin.last t, rfl⟩
      · exact ⟨j.castSucc, rfl⟩
  let A : Finset (Fin (t + 1) → ι) :=
    Finset.univ.filter fun f ↦ Finset.univ.image f = S
  let B : Finset (ι × (Fin t → ι)) :=
    Finset.univ.filter fun p ↦ insert p.1 (Finset.univ.image p.2) = S
  have hcardAB : A.card = B.card := by
    refine Finset.card_bij (fun f _ ↦ e f) (fun f hf ↦ ?_)
      (fun _ _ _ _ h ↦ e.injective h) (fun p hp ↦ ?_)
    · rw [Finset.mem_filter] at hf ⊢
      exact ⟨Finset.mem_univ _, by simpa [e, himg_eq f] using hf.2⟩
    · refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      rw [Finset.mem_filter] at hp ⊢
      have hpe : e (e.symm p) = p := e.apply_symm_apply p
      have h1 : (e.symm p) (Fin.last t) = p.1 := congrArg Prod.fst hpe
      have h2 : (e.symm p) ∘ Fin.castSucc = p.2 := congrArg Prod.snd hpe
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [himg_eq, h1, h2]
      exact hp.2
  let fiber : ι → Finset (ι × (Fin t → ι)) := fun x ↦
    (Finset.univ.filter fun g : Fin t → ι ↦ Finset.univ.image g = S ∨
        Finset.univ.image g = S.erase x).map
      ⟨fun g ↦ (x, g), fun _ _ h ↦ congrArg Prod.snd h⟩
  have hB_eq : B = S.biUnion fiber := by
    ext ⟨x, g⟩
    simp only [B, fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_map, insert_eq_iff_mem_and]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨x, hx, g, h, rfl⟩
    · rintro ⟨x', hx', g', hg', hpg⟩
      change (x', g') = (x, g) at hpg
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpg
      exact ⟨hx', hg'⟩
  have hdisj : Set.PairwiseDisjoint (S : Set ι) fiber := fun x₁ _ x₂ _ hne ↦ by
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    rintro ⟨y, g⟩ hy₁ hy₂
    simp only [fiber, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
    obtain ⟨g₁, _, h₁⟩ := hy₁
    obtain ⟨g₂, _, h₂⟩ := hy₂
    change (x₁, g₁) = (y, g) at h₁
    change (x₂, g₂) = (y, g) at h₂
    exact hne (congrArg Prod.fst (h₁.trans h₂.symm))
  have hfiber_card : ∀ x ∈ S,
      (fiber x).card = surjectiveMapCount t S + surjectiveMapCount t (S.erase x) := by
    intro x hx
    rw [Finset.card_map]
    let f₁ := Finset.univ.filter fun g : Fin t → ι ↦ Finset.univ.image g = S
    let f₂ := Finset.univ.filter fun g : Fin t → ι ↦ Finset.univ.image g = S.erase x
    have huf : (Finset.univ.filter fun g : Fin t → ι ↦
        Finset.univ.image g = S ∨ Finset.univ.image g = S.erase x) = f₁ ∪ f₂ := by
      ext g; simp [f₁, f₂]
    have hf_disj : Disjoint f₁ f₂ := by
      rw [Finset.disjoint_left]
      intro g hg₁ hg₂
      simp only [f₁, f₂, Finset.mem_filter, Finset.mem_univ, true_and] at hg₁ hg₂
      exact Finset.notMem_erase x S (by rw [← hg₂, hg₁]; exact hx)
    rw [huf, Finset.card_union_of_disjoint hf_disj]
    rfl
  rw [surjectiveMapCount, hcardAB, hB_eq, Finset.card_biUnion hdisj]
  calc ∑ x ∈ S, (fiber x).card
      = ∑ x ∈ S, (surjectiveMapCount t S + surjectiveMapCount t (S.erase x)) :=
          Finset.sum_congr rfl hfiber_card
    _ = S.card * surjectiveMapCount t S + ∑ x ∈ S, surjectiveMapCount t (S.erase x) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]

private lemma surjectiveMapCount_le_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℕ) (S : Finset ι) :
    surjectiveMapCount t S ≤ S.card ^ t := by
  have hsub : (Finset.univ.filter fun f : Fin t → ι ↦ Finset.univ.image f = S) ⊆
      Fintype.piFinset fun _ : Fin t ↦ S := by
    intro f hf
    rw [Finset.mem_filter] at hf
    rw [Fintype.mem_piFinset]
    intro i
    rw [← hf.2]
    exact Finset.mem_image_of_mem f (Finset.mem_univ i)
  calc surjectiveMapCount t S
      ≤ (Fintype.piFinset fun _ : Fin t ↦ S).card := Finset.card_le_card hsub
    _ = S.card ^ t := Fintype.card_piFinset_const S t

private lemma tsum_surjectiveMapCount_div_pow {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (m : ℕ) :
    ∀ S : Finset ι, S.card ≤ m → m < Fintype.card ι →
      ∑' t : ℕ, (surjectiveMapCount t S : ℝ≥0∞) * ((Fintype.card ι : ℝ≥0∞) ^ t)⁻¹ =
        (((Fintype.card ι - 1).choose S.card : ℕ) : ℝ≥0∞)⁻¹ := by
  let n : ℕ := Fintype.card ι
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hntop : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hSm hmn
    have hSn : S.card < n := lt_of_le_of_lt hSm hmn
    let W : Finset ι → ℝ≥0∞ := fun T ↦
      ∑' t : ℕ, (surjectiveMapCount t T : ℝ≥0∞) * ((n : ℝ≥0∞) ^ t)⁻¹
    have hW_lt_top : W S < ∞ := by
      have hterm : ∀ t : ℕ,
          (surjectiveMapCount t S : ℝ≥0∞) * ((n : ℝ≥0∞) ^ t)⁻¹ ≤
            ((S.card : ℝ≥0∞) / n) ^ t := fun t ↦ by
        rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow]
        gcongr
        exact_mod_cast surjectiveMapCount_le_pow t S
      have hr : (S.card : ℝ≥0∞) / n < 1 := by
        rw [ENNReal.div_lt_iff (Or.inl hn0) (Or.inl hntop), one_mul]
        exact_mod_cast hSn
      calc W S ≤ ∑' t : ℕ, ((S.card : ℝ≥0∞) / n) ^ t := tsum_le_tsum hterm
        _ = (1 - (S.card : ℝ≥0∞) / n)⁻¹ := ENNReal.tsum_geometric _
        _ < ∞ := ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hr)
    have hrec : (n : ℝ≥0∞) * W S =
        (n : ℝ≥0∞) * (if S = ∅ then 1 else 0) +
          (S.card : ℝ≥0∞) * W S + ∑ x ∈ S, W (S.erase x) := by
      have hsplit : W S = (surjectiveMapCount 0 S : ℝ≥0∞) +
          ∑' t : ℕ, (surjectiveMapCount (t + 1) S : ℝ≥0∞) * ((n : ℝ≥0∞) ^ (t + 1))⁻¹ := by
        simpa [W, pow_zero, inv_one, mul_one] using
          (CompleteLattice.summable.sum_add_tsum_nat_add'
            (f := fun t : ℕ ↦ (surjectiveMapCount t S : ℝ≥0∞) * ((n : ℝ≥0∞) ^ t)⁻¹)
            (k := 1)).symm
      have hmul : (n : ℝ≥0∞) * W S =
          (n : ℝ≥0∞) * (surjectiveMapCount 0 S : ℝ≥0∞) +
            ∑' t : ℕ, (surjectiveMapCount (t + 1) S : ℝ≥0∞) * ((n : ℝ≥0∞) ^ t)⁻¹ := by
        rw [hsplit, mul_add, ← ENNReal.tsum_mul_left]
        congr 1
        refine tsum_congr fun t ↦ ?_
        rw [pow_succ', ENNReal.mul_inv (Or.inl hn0) (Or.inl hntop)]
        calc (n : ℝ≥0∞) * ((surjectiveMapCount (t + 1) S : ℝ≥0∞) *
              ((n : ℝ≥0∞)⁻¹ * ((n : ℝ≥0∞) ^ t)⁻¹))
            = (surjectiveMapCount (t + 1) S : ℝ≥0∞) *
                ((n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) * ((n : ℝ≥0∞) ^ t)⁻¹ := by ring
          _ = (surjectiveMapCount (t + 1) S : ℝ≥0∞) * ((n : ℝ≥0∞) ^ t)⁻¹ := by
              rw [ENNReal.mul_inv_cancel hn0 hntop, mul_one]
      rw [hmul, surjectiveMapCount_zero S]
      have hsucc : ∑' t : ℕ, (surjectiveMapCount (t + 1) S : ℝ≥0∞) * ((n : ℝ≥0∞) ^ t)⁻¹ =
          (S.card : ℝ≥0∞) * W S + ∑ x ∈ S, W (S.erase x) := by
        have hstep : ∀ t : ℕ,
            (surjectiveMapCount (t + 1) S : ℝ≥0∞) * ((n : ℝ≥0∞) ^ t)⁻¹ =
              (S.card : ℝ≥0∞) * ((surjectiveMapCount t S : ℝ≥0∞) * ((n : ℝ≥0∞) ^ t)⁻¹) +
                ∑ x ∈ S, (surjectiveMapCount t (S.erase x) : ℝ≥0∞) * ((n : ℝ≥0∞) ^ t)⁻¹ := by
          intro t
          rw [surjectiveMapCount_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, add_mul,
            mul_assoc, Finset.sum_mul]
        simp_rw [hstep]
        rw [tsum_add, ENNReal.tsum_mul_left,
          Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
      rw [hsucc, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ← add_assoc]
    have hsplit_n : (n : ℝ≥0∞) * W S =
        ((n - S.card : ℕ) : ℝ≥0∞) * W S + (S.card : ℝ≥0∞) * W S := by
      rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hSn.le]
    have hSW_ne_top : (S.card : ℝ≥0∞) * W S ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hW_lt_top.ne
    have hdiff : ((n - S.card : ℕ) : ℝ≥0∞) * W S =
        (n : ℝ≥0∞) * (if S = ∅ then 1 else 0) + ∑ x ∈ S, W (S.erase x) := by
      refine (ENNReal.add_right_inj hSW_ne_top).mp ?_
      calc (S.card : ℝ≥0∞) * W S + ((n - S.card : ℕ) : ℝ≥0∞) * W S
          = (n : ℝ≥0∞) * W S := by rw [add_comm, ← hsplit_n]
        _ = (n : ℝ≥0∞) * (if S = ∅ then 1 else 0) + (S.card : ℝ≥0∞) * W S +
              ∑ x ∈ S, W (S.erase x) := hrec
        _ = (S.card : ℝ≥0∞) * W S +
              ((n : ℝ≥0∞) * (if S = ∅ then 1 else 0) + ∑ x ∈ S, W (S.erase x)) := by ring
    by_cases hSempty : S = ∅
    · subst hSempty
      simp only [Finset.card_empty, tsub_zero, ↓reduceIte, mul_one, Finset.sum_empty, add_zero,
        Nat.choose_zero_right, Nat.cast_one, inv_one] at hdiff ⊢
      exact (ENNReal.mul_right_inj hn0 hntop).mp (by simpa [W] using hdiff)
    · have hSpos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSempty)
      have hih_sum : ∑ x ∈ S, W (S.erase x) =
          (S.card : ℝ≥0∞) * (((n - 1).choose (S.card - 1) : ℕ) : ℝ≥0∞)⁻¹ := by
        have hterm : ∀ x ∈ S, W (S.erase x) =
            (((n - 1).choose (S.card - 1) : ℕ) : ℝ≥0∞)⁻¹ := fun x hx ↦ by
          have hex : (S.erase x).card = S.card - 1 := Finset.card_erase_of_mem hx
          simpa [W, n, hex] using ih (S.card - 1) (by omega) (S.erase x) hex.le (by omega)
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hSempty), mul_zero, zero_add, hih_sum] at hdiff
      have hchoose_id : (n - 1).choose S.card * S.card =
          (n - 1).choose (S.card - 1) * (n - S.card) := by
        have h := Nat.choose_succ_right_eq (n - 1) (S.card - 1)
        have hm1 : S.card - 1 + 1 = S.card := Nat.sub_add_cancel hSpos
        have hnm : n - 1 - (S.card - 1) = n - S.card := by omega
        simpa [hm1, hnm] using h
      have hnm0 : ((n - S.card : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hc1_0 : (((n - 1).choose S.card : ℕ) : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hc2_0 : (((n - 1).choose (S.card - 1) : ℕ) : ℝ≥0∞) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      have hrhs : (S.card : ℝ≥0∞) * (((n - 1).choose (S.card - 1) : ℕ) : ℝ≥0∞)⁻¹ =
          ((n - S.card : ℕ) : ℝ≥0∞) * (((n - 1).choose S.card : ℕ) : ℝ≥0∞)⁻¹ := by
        have hc1_t := ENNReal.natCast_ne_top ((n - 1).choose S.card)
        have hc2_t := ENNReal.natCast_ne_top ((n - 1).choose (S.card - 1))
        have hcast : (((n - 1).choose S.card : ℕ) : ℝ≥0∞) * (S.card : ℝ≥0∞) =
            (((n - 1).choose (S.card - 1) : ℕ) : ℝ≥0∞) * ((n - S.card : ℕ) : ℝ≥0∞) := by
          exact_mod_cast hchoose_id
        rw [← ENNReal.mul_right_inj hc2_0 hc2_t, ← ENNReal.mul_right_inj hc1_0 hc1_t]
        calc (((n - 1).choose S.card : ℕ) : ℝ≥0∞) *
              ((((n - 1).choose (S.card - 1) : ℕ) : ℝ≥0∞) *
                ((S.card : ℝ≥0∞) * (((n - 1).choose (S.card - 1) : ℕ) : ℝ≥0∞)⁻¹))
            = (((n - 1).choose S.card : ℕ) : ℝ≥0∞) * (S.card : ℝ≥0∞) *
                ((((n - 1).choose (S.card - 1) : ℕ) : ℝ≥0∞) *
                  (((n - 1).choose (S.card - 1) : ℕ) : ℝ≥0∞)⁻¹) := by ring
          _ = (((n - 1).choose (S.card - 1) : ℕ) : ℝ≥0∞) * ((n - S.card : ℕ) : ℝ≥0∞) * 1 := by
                rw [ENNReal.mul_inv_cancel hc2_0 hc2_t, hcast]
          _ = (((n - 1).choose S.card : ℕ) : ℝ≥0∞) *
                ((((n - 1).choose (S.card - 1) : ℕ) : ℝ≥0∞) *
                  (((n - S.card : ℕ) : ℝ≥0∞) * (((n - 1).choose S.card : ℕ) : ℝ≥0∞)⁻¹)) := by
                rw [mul_one, ← mul_one ((((n - 1).choose (S.card - 1) : ℕ) : ℝ≥0∞) *
                  ((n - S.card : ℕ) : ℝ≥0∞)),
                  ← ENNReal.mul_inv_cancel hc1_0 hc1_t]
                ring
      rw [hrhs] at hdiff
      exact (ENNReal.mul_right_inj hnm0 (ENNReal.natCast_ne_top _)).mp hdiff

private lemma measurableSet_image_range_eq {ι : Type*} [Finite ι] [DecidableEq ι]
    (t : ℕ) (S : Finset ι) :
    @MeasurableSet (ℕ → ι) (@MeasurableSpace.pi ℕ (fun _ ↦ ι) (fun _ ↦ ⊤))
      {ω : ℕ → ι | (Finset.range t).image ω = S} := by
  let _ : MeasurableSpace ι := ⊤
  let _ : Fintype ι := Fintype.ofFinite ι
  let φ : (ℕ → ι) → (Fin t → ι) := fun ω i ↦ ω i.1
  let A : Set (Fin t → ι) := {v : Fin t → ι | Finset.univ.image v = S}
  have hmeas_φ : Measurable φ := Measurable.of_eval fun i ↦ measurable_pi_apply i.1
  have hmeas_A : MeasurableSet A := by
    let _ : MeasurableSpace (Fin t → ι) := MeasurableSpace.pi
    have hpt : ∀ v : Fin t → ι, MeasurableSet ({v} : Set (Fin t → ι)) := fun v ↦ by
      rw [← Set.univ_pi_singleton]
      exact MeasurableSet.univ_pi fun _ ↦ trivial
    have _ : MeasurableSingletonClass (Fin t → ι) := ⟨hpt⟩
    exact (Set.to_countable A).measurableSet
  have heq : {ω : ℕ → ι | (Finset.range t).image ω = S} = φ ⁻¹' A := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, A, φ]
    have himg : (Finset.range t).image ω = Finset.univ.image (fun i : Fin t ↦ ω i.1) := by
      ext j
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨⟨i, hi⟩, h⟩, fun ⟨i, h⟩ ↦ ⟨i.1, i.2, h⟩⟩
    rw [himg]
  rw [heq]
  exact hmeas_A.preimage hmeas_φ

private lemma drawMeasure_image_range_eq {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (t : ℕ) (S : Finset ι) :
    drawMeasure ι {ω : ℕ → ι | (Finset.range t).image ω = S} =
      (surjectiveMapCount t S : ℝ≥0∞) * ((Fintype.card ι : ℝ≥0∞) ^ t)⁻¹ := by
  let _ : MeasurableSpace ι := ⊤
  let Fset : Finset (Fin t → ι) := Finset.univ.filter fun f : Fin t → ι ↦ Finset.univ.image f = S
  let cyl : (Fin t → ι) → Set (ℕ → ι) := fun f ↦ {ω : ℕ → ι | ∀ i : Fin t, ω i.1 = f i}
  have heq_set : {ω : ℕ → ι | (Finset.range t).image ω = S} = ⋃ f ∈ Fset, cyl f := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      cyl, Fset]
    constructor
    · intro h
      refine ⟨fun i : Fin t ↦ ω i.1, ?_, fun _ ↦ rfl⟩
      rw [← h]
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨i, hi, hix⟩ ↦ ⟨⟨i, hi⟩, hix⟩⟩
    · rintro ⟨f, hf, hω⟩
      rw [← hf]
      ext x
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi, hix⟩ ↦ ⟨⟨i, hi⟩, by rw [← hω ⟨i, hi⟩, hix]⟩,
        fun ⟨i, hix⟩ ↦ ⟨i.1, i.2, by rw [hω i, hix]⟩⟩
  have hdisj : (Fset : Set (Fin t → ι)).PairwiseDisjoint cyl := fun f₁ _ f₂ _ hne ↦ by
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    apply hne
    ext i
    exact (h₁ i).symm.trans (h₂ i)
  have hcyl_pi : ∀ f : Fin t → ι, cyl f = (Finset.range t : Set ℕ).pi
      (fun i ↦ if hi : i < t then {f ⟨i, hi⟩} else Set.univ) := fun f ↦ by
    ext ω
    simp only [cyl, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    exact ⟨fun h i hi ↦ by simp [hi, h ⟨i, hi⟩], fun h i ↦ by simpa [i.2] using h i.1 i.2⟩
  have hmeas : ∀ f ∈ Fset,
      @MeasurableSet (ℕ → ι) (@MeasurableSpace.pi ℕ (fun _ ↦ ι) (fun _ ↦ ⊤)) (cyl f) :=
    fun f _ ↦ (hcyl_pi f) ▸ MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ trivial
  have hterm : ∀ f ∈ Fset, drawMeasure ι (cyl f) = ((Fintype.card ι : ℝ≥0∞) ^ t)⁻¹ := by
    intro f _
    rw [hcyl_pi f, drawMeasure_def]
    have hm : ∀ i ∈ Finset.range t,
        @MeasurableSet ι ⊤ (if hi : i < t then {f ⟨i, hi⟩} else Set.univ) := fun _ _ ↦ trivial
    have : ∀ _ : ℕ, IsProbabilityMeasure (@PMF.toMeasure ι ⊤ (PMF.uniformFintype ι)) :=
      fun _ ↦ PMF.toMeasure.isProbabilityMeasure _
    rw [@Measure.infinitePi_pi ℕ (fun _ ↦ ι) (fun _ ↦ ⊤)
      (fun _ ↦ @PMF.toMeasure ι ⊤ (PMF.uniformFintype ι)) _ (Finset.range t) _ hm]
    have hprod : ∏ i ∈ Finset.range t,
        (@PMF.toMeasure ι ⊤ (PMF.uniformFintype ι))
          (if hi : i < t then {f ⟨i, hi⟩} else Set.univ) =
        ∏ _ ∈ Finset.range t, (Fintype.card ι : ℝ≥0∞)⁻¹ := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hit : i < t := Finset.mem_range.mp hi
      simp only [hit, ↓reduceDIte]
      rw [@PMF.toMeasure_apply_singleton ι ⊤ (PMF.uniformFintype ι) _ trivial,
        PMF.uniformFintype_apply]
    rw [hprod, Finset.prod_const, Finset.card_range, ENNReal.inv_pow]
  rw [heq_set, MeasureTheory.measure_biUnion_finset hdisj hmeas,
    Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rfl

private lemma harmonic_eq_sum_range_inv (n : ℕ) :
    (harmonic n : ℝ) = ∑ i ∈ Finset.range n, ((i + 1 : ℕ) : ℝ)⁻¹ := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, ih,
      Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]

private lemma sum_range_card_div_choose (n : ℕ) :
    ∑ s ∈ Finset.range n, ((n.choose s : ℕ) : ℝ) / (((n - 1).choose s : ℕ) : ℝ) =
      (n : ℝ) * (harmonic n : ℝ) := by
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hterm : ∀ s ∈ Finset.range (m + 1),
        (((m + 1).choose s : ℕ) : ℝ) / ((m.choose s : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (((m + 1 - s : ℕ) : ℝ)⁻¹) := fun s hs ↦ by
      have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hpos : (m.choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hsm).ne'
      have hsub_pos : ((m + 1 - s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 := Nat.add_one_mul_choose_eq m (m - s)
      rw [Nat.choose_symm hsm] at h1
      have hm : m - s + 1 = m + 1 - s := by omega
      rw [hm, Nat.choose_symm (by omega : s ≤ m + 1), mul_comm (m + 1 : ℕ)] at h1
      have hidR : ((m + 1).choose s : ℝ) * ((m + 1 - s : ℕ) : ℝ) =
          (m.choose s : ℝ) * ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast h1.symm
      rw [div_eq_iff hpos]
      calc (((m + 1).choose s : ℕ) : ℝ)
          = (((m + 1).choose s : ℕ) : ℝ) * ((m + 1 - s : ℕ) : ℝ) *
              (((m + 1 - s : ℕ) : ℝ)⁻¹) := by
            rw [mul_assoc, mul_inv_cancel₀ hsub_pos, mul_one]
        _ = (m.choose s : ℝ) * ((m + 1 : ℕ) : ℝ) * (((m + 1 - s : ℕ) : ℝ)⁻¹) := by rw [hidR]
        _ = ((m + 1 : ℕ) : ℝ) * (((m + 1 - s : ℕ) : ℝ)⁻¹) * (m.choose s : ℝ) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    have href : ∑ s ∈ Finset.range (m + 1), (((m + 1 - s : ℕ) : ℝ)⁻¹) =
        ∑ i ∈ Finset.range (m + 1), ((i + 1 : ℕ) : ℝ)⁻¹ := by
      refine Eq.trans ?_ (Finset.sum_range_reflect (fun i : ℕ ↦ ((i + 1 : ℕ) : ℝ)⁻¹) (m + 1))
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have : m + 1 - 1 - s + 1 = m + 1 - s := by omega
      rw [this]
    rw [href, harmonic_eq_sum_range_inv]

/-- Binomial-ratio partial harmonic sum: for `0 < n` and `a ≤ n`,
$$\sum_{s=a}^{n-1} \frac{\binom{n}{s}}{\binom{n-1}{s}} = n H_{n-a}.$$ -/
theorem sum_Icc_choose_div_choose {n a : ℕ} (hn : 0 < n) (ha : a ≤ n) :
    ∑ s ∈ Finset.Icc a (n - 1), ((n.choose s : ℕ) : ℝ) / (((n - 1).choose s : ℕ) : ℝ) =
      (n : ℝ) * (harmonic (n - a) : ℝ) := by
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hterm : ∀ s ∈ Finset.Icc a m,
        (((m + 1).choose s : ℕ) : ℝ) / ((m.choose s : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * (((m + 1 - s : ℕ) : ℝ)⁻¹) := fun s hs ↦ by
      have hsm : s ≤ m := (Finset.mem_Icc.mp hs).2
      have hpos : (m.choose s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hsm).ne'
      have hsub_pos : ((m + 1 - s : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h1 := Nat.add_one_mul_choose_eq m (m - s)
      rw [Nat.choose_symm hsm] at h1
      have hm : m - s + 1 = m + 1 - s := by omega
      rw [hm, Nat.choose_symm (by omega : s ≤ m + 1), mul_comm (m + 1 : ℕ)] at h1
      have hidR : ((m + 1).choose s : ℝ) * ((m + 1 - s : ℕ) : ℝ) =
          (m.choose s : ℝ) * ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast h1.symm
      rw [div_eq_iff hpos]
      calc (((m + 1).choose s : ℕ) : ℝ)
          = (((m + 1).choose s : ℕ) : ℝ) * ((m + 1 - s : ℕ) : ℝ) *
              (((m + 1 - s : ℕ) : ℝ)⁻¹) := by
            rw [mul_assoc, mul_inv_cancel₀ hsub_pos, mul_one]
        _ = (m.choose s : ℝ) * ((m + 1 : ℕ) : ℝ) * (((m + 1 - s : ℕ) : ℝ)⁻¹) := by rw [hidR]
        _ = ((m + 1 : ℕ) : ℝ) * (((m + 1 - s : ℕ) : ℝ)⁻¹) * (m.choose s : ℝ) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    have hbij : ∑ s ∈ Finset.Icc a m, (((m + 1 - s : ℕ) : ℝ)⁻¹) =
        ∑ j ∈ Finset.range (m + 1 - a), ((j + 1 : ℕ) : ℝ)⁻¹ := by
      refine Finset.sum_bij (fun s _ ↦ m - s) (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ h ↦ ?_)
        (fun j hj ↦ ?_) (fun s hs ↦ ?_)
      · rw [Finset.mem_Icc] at hs
        rw [Finset.mem_range]
        omega
      · rw [Finset.mem_Icc] at hs₁ hs₂
        omega
      · rw [Finset.mem_range] at hj
        refine ⟨m - j, Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le m j⟩, ?_⟩
        omega
      · rw [Finset.mem_Icc] at hs
        have hsub : m - s + 1 = m + 1 - s := by omega
        rw [hsub]
    rw [hbij, harmonic_eq_sum_range_inv]

private lemma lintegral_matrixCoverageTime_eq_sum_bad {F ι ρ : Type*} [Field F] [Fintype ι]
    [Nonempty ι] [Finite ρ] {G : Matrix ρ ι F} (hli : LinearIndependent F G.row) :
    (@MeasureTheory.lintegral (ℕ → ι) (@MeasurableSpace.pi ℕ (fun _ ↦ ι) (fun _ ↦ ⊤))
        (drawMeasure ι) fun ω ↦ ENat.toENNReal (matrixCoverageTime G ω)) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ Submodule.span F (G.col '' (S : Set ι)) ≠ ⊤),
        (((Fintype.card ι - 1).choose S.card : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  let n : ℕ := Fintype.card ι
  let _ : MeasurableSpace ι := ⊤
  let bad : Finset (Finset ι) :=
    Finset.univ.filter fun S : Finset ι ↦ Submodule.span F (G.col '' (S : Set ι)) ≠ ⊤
  have hbad_lt : ∀ S ∈ bad, S.card < n := fun S hS ↦ by
    have hne : S ≠ Finset.univ := by
      rintro rfl
      have htop : Submodule.span F (G.col '' ((Finset.univ : Finset ι) : Set ι)) = ⊤ := by
        simpa using span_range_col_eq_top_of_linearIndependent_row G hli
      exact (Finset.mem_filter.mp hS).2 htop
    exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
  have hlt_eq : ∀ t : ℕ,
      {ω : ℕ → ι | (t : ℕ∞) < matrixCoverageTime G ω} =
        ⋃ S ∈ bad, {ω : ℕ → ι | (Finset.range t).image ω = S} := fun t ↦ by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, bad, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rw [natCast_lt_matrixCoverageTime_iff]
    have himg : ω '' {i : ℕ | i < t} = ((Finset.range t).image ω : Set ι) := by
      ext j
      simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image,
        Finset.mem_range]
    rw [himg]
    exact ⟨fun hne ↦ ⟨(Finset.range t).image ω, hne, rfl⟩,
      fun ⟨S, hS, heq⟩ ↦ heq ▸ hS⟩
  have hmeas_lt : ∀ t : ℕ,
      @MeasurableSet (ℕ → ι) (@MeasurableSpace.pi ℕ (fun _ ↦ ι) (fun _ ↦ ⊤))
        {ω : ℕ → ι | (t : ℕ∞) < matrixCoverageTime G ω} := fun t ↦ by
    have heq_s : {ω : ℕ → ι | (t : ℕ∞) < matrixCoverageTime G ω} =
        {ω : ℕ → ι | Submodule.span F (G.col '' (ω '' {i : ℕ | i < t})) = ⊤}ᶜ := by
      ext ω
      exact natCast_lt_matrixCoverageTime_iff G ω t
    rw [heq_s]
    exact (measurableSet_span_col_drawn_eq_top G t).compl
  have hmeas_ind : ∀ t : ℕ,
      AEMeasurable ({ω' : ℕ → ι | (t : ℕ∞) < matrixCoverageTime G ω'}.indicator
        (fun _ ↦ (1 : ℝ≥0∞))) (drawMeasure ι) := fun t ↦
    (measurable_const.indicator (hmeas_lt t)).aemeasurable
  calc (@MeasureTheory.lintegral (ℕ → ι) (@MeasurableSpace.pi ℕ (fun _ ↦ ι) (fun _ ↦ ⊤))
        (drawMeasure ι) fun ω ↦ ENat.toENNReal (matrixCoverageTime G ω))
      = @MeasureTheory.lintegral (ℕ → ι) (@MeasurableSpace.pi ℕ (fun _ ↦ ι) (fun _ ↦ ⊤))
          (drawMeasure ι) fun ω ↦
            ∑' t : ℕ, {ω' : ℕ → ι | (t : ℕ∞) < matrixCoverageTime G ω'}.indicator
              (fun _ ↦ (1 : ℝ≥0∞)) ω := by
          congr 1; ext ω; exact toENNReal_matrixCoverageTime_eq_tsum G ω
    _ = ∑' t : ℕ, drawMeasure ι {ω : ℕ → ι | (t : ℕ∞) < matrixCoverageTime G ω} := by
          rw [MeasureTheory.lintegral_tsum hmeas_ind]
          refine tsum_congr fun t ↦ MeasureTheory.lintegral_indicator_one (hmeas_lt t)
    _ = ∑' t : ℕ, ∑ S ∈ bad, (surjectiveMapCount t S : ℝ≥0∞) * ((n : ℝ≥0∞) ^ t)⁻¹ := by
          refine tsum_congr fun t ↦ ?_
          have hdisj : (bad : Set (Finset ι)).PairwiseDisjoint
              fun S ↦ {ω : ℕ → ι | (Finset.range t).image ω = S} := fun S₁ _ S₂ _ hne ↦ by
            dsimp only [Function.onFun]
            rw [Set.disjoint_left]
            intro ω h₁ h₂
            exact hne (h₁.symm.trans h₂)
          rw [hlt_eq t, MeasureTheory.measure_biUnion_finset hdisj
            (fun S _ ↦ measurableSet_image_range_eq t S)]
          exact Finset.sum_congr rfl fun S _ ↦ drawMeasure_image_range_eq t S
    _ = ∑ S ∈ bad, ∑' t : ℕ, (surjectiveMapCount t S : ℝ≥0∞) * ((n : ℝ≥0∞) ^ t)⁻¹ :=
          Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)
    _ = ∑ S ∈ bad, (((n - 1).choose S.card : ℕ) : ℝ≥0∞)⁻¹ := by
          refine Finset.sum_congr rfl fun S hS ↦ ?_
          exact tsum_surjectiveMapCount_div_pow S.card S le_rfl (hbad_lt S hS)

/-- For any generator matrix `G` with linearly independent rows, the `ℝ≥0∞`-valued expectation of
`matrixCoverageTime G` is finite (so `.toReal` in `matrixExpectedCoverageDepth G` never hits
`⊤ = 0`). -/
theorem lintegral_matrixCoverageTime_ne_top {F ι ρ : Type*} [Field F] [Fintype ι] [Nonempty ι]
    [Finite ρ] {G : Matrix ρ ι F} (hli : LinearIndependent F G.row) :
    (@MeasureTheory.lintegral (ℕ → ι) (@MeasurableSpace.pi ℕ (fun _ ↦ ι) (fun _ ↦ ⊤))
        (drawMeasure ι) fun ω ↦ ENat.toENNReal (matrixCoverageTime G ω)) ≠ ⊤ := by
  classical
  let n : ℕ := Fintype.card ι
  rw [lintegral_matrixCoverageTime_eq_sum_bad hli, ENNReal.sum_ne_top]
  intro S hS
  have hne : S ≠ Finset.univ := by
    rintro rfl
    have htop : Submodule.span F (G.col '' ((Finset.univ : Finset ι) : Set ι)) = ⊤ := by
      simpa using span_range_col_eq_top_of_linearIndependent_row G hli
    exact (Finset.mem_filter.mp hS).2 htop
  have hlt : S.card < n := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
  have hpos : (n - 1).choose S.card ≠ 0 := (Nat.choose_pos (by omega)).ne'
  exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hpos)

/-- **Proposition (`E_k[C]_general_formula`)**: general formula for the expected coverage depth
of a linear code `C ≤ ι → F` of dimension `k = Module.finrank F C` and length `n = Fintype.card ι`
in terms of `alpha C s`:
$$\mathbb{E}[\mathcal{C}] = n H_n -
  \sum_{s=k}^{n-1} \frac{\alpha(\mathcal{C}, s)}{\binom{n-1}{s}}.$$ -/
theorem expectedCoverageDepth_eq_harmonic_sub_sum_alpha {F ι : Type*} [Field F] [Fintype ι]
    [Nonempty ι] (C : LinearCode F ι) :
    expectedCoverageDepth C =
      (Fintype.card ι : ℝ) * (harmonic (Fintype.card ι) : ℝ) -
        ∑ s ∈ Finset.Icc (Module.finrank F C) (Fintype.card ι - 1),
          (alpha C s : ℝ) / (((Fintype.card ι - 1).choose s : ℕ) : ℝ) := by
  classical
  let n : ℕ := Fintype.card ι
  let k : ℕ := Module.finrank F C
  have hn_pos : 0 < n := Fintype.card_pos
  have hkn : k ≤ n := by
    calc k ≤ Module.finrank F (ι → F) := Submodule.finrank_le _
      _ = n := Module.finrank_fintype_fun_eq_card F
  obtain ⟨G, hG, hli⟩ := TauCeti.LinearCode.exists_isGeneratorMatrix C
  rw [expectedCoverageDepth_eq_matrixExpectedCoverageDepth hG hli, matrixExpectedCoverageDepth_def]
  let bad : Finset (Finset ι) :=
    Finset.univ.filter fun S : Finset ι ↦ Submodule.span F (G.col '' (S : Set ι)) ≠ ⊤
  have hbad_lt : ∀ S ∈ bad, S.card < n := fun S hS ↦ by
    have hne : S ≠ Finset.univ := by
      rintro rfl
      have htop : Submodule.span F (G.col '' ((Finset.univ : Finset ι) : Set ι)) = ⊤ := by
        simpa using span_range_col_eq_top_of_linearIndependent_row G hli
      exact (Finset.mem_filter.mp hS).2 htop
    exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
  have hl_enn : (@MeasureTheory.lintegral (ℕ → ι) (@MeasurableSpace.pi ℕ (fun _ ↦ ι) (fun _ ↦ ⊤))
        (drawMeasure ι) fun ω ↦ ENat.toENNReal (matrixCoverageTime G ω)) =
      ∑ S ∈ bad, (((n - 1).choose S.card : ℕ) : ℝ≥0∞)⁻¹ :=
    lintegral_matrixCoverageTime_eq_sum_bad hli
  have htoReal : (∑ S ∈ bad, (((n - 1).choose S.card : ℕ) : ℝ≥0∞)⁻¹).toReal =
      ∑ S ∈ bad, (((n - 1).choose S.card : ℕ) : ℝ)⁻¹ := by
    rw [ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun S _ ↦ by rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
    · intro S hS
      have hpos : (n - 1).choose S.card ≠ 0 := (Nat.choose_pos (by have := hbad_lt S hS; omega)).ne'
      exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hpos)
  rw [hl_enn, htoReal]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := bad) (t := Finset.range n) (g := Finset.card)
    (fun S hS ↦ Finset.mem_range.mpr (hbad_lt S hS))
    (fun S ↦ (((n - 1).choose S.card : ℕ) : ℝ)⁻¹)
  have his := isSpanningInfoSet_iff_span_col hG hli
  have hcount : ∀ s ∈ Finset.range n,
      #(bad.filter fun S ↦ S.card = s) + alpha C s = n.choose s := fun s _ ↦ by
    have hpow_eq : (Finset.univ : Finset ι).powersetCard s =
        (bad.filter fun S ↦ S.card = s) ∪
          (Finset.univ.filter fun S : Finset ι ↦ S.card = s ∧ IsSpanningInfoSet C S) := by
      ext S
      simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_union,
        Finset.mem_filter, Finset.mem_univ, bad]
      rw [his S]
      by_cases hsp : Submodule.span F (G.col '' (S : Set ι)) = ⊤ <;> tauto
    have hdisj_fg : Disjoint (bad.filter fun S ↦ S.card = s)
        (Finset.univ.filter fun S : Finset ι ↦ S.card = s ∧ IsSpanningInfoSet C S) := by
      rw [Finset.disjoint_left]
      intro S h₁ h₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad] at h₁ h₂
      rw [his S] at h₂
      exact h₁.1 h₂.2
    have hcard_pow : ((Finset.univ : Finset ι).powersetCard s).card = n.choose s := by
      rw [Finset.card_powersetCard, Finset.card_univ]
    rw [← hcard_pow, hpow_eq, Finset.card_union_of_disjoint hdisj_fg, alpha_eq_finset_card]
  have hsum_bad : ∑ S ∈ bad, (((n - 1).choose S.card : ℕ) : ℝ)⁻¹ =
      ∑ s ∈ Finset.range n, ((n.choose s : ℝ) - (alpha C s : ℝ)) /
        (((n - 1).choose s : ℕ) : ℝ) := by
    rw [← hfib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hterm : ∀ S ∈ bad.filter (fun S ↦ S.card = s),
        (((n - 1).choose S.card : ℕ) : ℝ)⁻¹ = (((n - 1).choose s : ℕ) : ℝ)⁻¹ :=
      fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    congr 1
    have hc : #(bad.filter fun S ↦ S.card = s) = n.choose s - alpha C s := by
      have := hcount s hs
      omega
    rw [hc, Nat.cast_sub (alpha_le_choose C s)]
  rw [hsum_bad]
  have hsplit_sum : ∑ s ∈ Finset.range n, ((n.choose s : ℝ) - (alpha C s : ℝ)) /
        (((n - 1).choose s : ℕ) : ℝ) =
      (∑ s ∈ Finset.range n, (n.choose s : ℝ) / (((n - 1).choose s : ℕ) : ℝ)) -
        ∑ s ∈ Finset.range n, (alpha C s : ℝ) / (((n - 1).choose s : ℕ) : ℝ) := by
    simp_rw [sub_div, Finset.sum_sub_distrib]
  rw [hsplit_sum, sum_range_card_div_choose n]
  congr 1
  symm
  refine Finset.sum_subset (fun s hs ↦ ?_) (fun s hs hnot ↦ ?_)
  · rw [Finset.mem_Icc] at hs
    rw [Finset.mem_range]
    omega
  · rw [Finset.mem_range] at hs
    rw [Finset.mem_Icc] at hnot
    have hlt : s < k := by omega
    rw [alpha_eq_zero_of_lt C hlt, Nat.cast_zero, zero_div]

/-- Generator-matrix version of **Proposition (`E_k[C]_general_formula`)** for any matrix `G`
with linearly independent rows. -/
theorem matrixExpectedCoverageDepth_eq_harmonic_sub_sum_alpha {F ι ρ : Type*} [Field F]
    [Fintype ι] [Nonempty ι] [Fintype ρ] {G : Matrix ρ ι F} (hli : LinearIndependent F G.row) :
    matrixExpectedCoverageDepth G =
      (Fintype.card ι : ℝ) * (harmonic (Fintype.card ι) : ℝ) -
        ∑ s ∈ Finset.Icc (Fintype.card ρ) (Fintype.card ι - 1),
          (alpha G.generatedBy s : ℝ) / (((Fintype.card ι - 1).choose s : ℕ) : ℝ) := by
  have hG : G.generatedBy.IsGeneratorMatrix G :=
    (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mpr rfl
  have hdim : Module.finrank F G.generatedBy = Fintype.card ρ :=
    (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent hG hli).symm
  rw [← expectedCoverageDepth_eq_matrixExpectedCoverageDepth hG hli,
    expectedCoverageDepth_eq_harmonic_sub_sum_alpha, hdim]

end GeneralFormula

end Papers.arxiv_2603_06489
