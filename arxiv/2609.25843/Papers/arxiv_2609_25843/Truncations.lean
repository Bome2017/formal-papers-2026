module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolei Shao, Mengya Yue, "The unique limit
   subvariety of the max-plus variety and finite basis properties", arXiv:2609.25843,
   https://arxiv.org/abs/2609.25843. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25843.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Cast.Order

/-!
# Finite Truncations and Proper Subvarieties of the Max-Plus Variety

This module formalizes the Rees ideal-filters `tailFilter k` and complete congruence classification
of `MaxPlusNat`, its subdirect embedding into finite truncations and residual finiteness, the
strictly increasing chain `aiVarietyOf (Truncation k)` whose join is `varM`, the arithmetic
criterion for embeddings between finite truncations, positive failure valuations and the variety
generation theorem for tail subsemirings `MaxPlusTail h`, the convex-closure model
`FreeMaxPlusSemiring n` of the `n`-generated relatively free max-plus algebra, and the power
stabilization and local finiteness of all proper subvarieties of `varM` (showing in particular that
`varM` is neither locally finite nor finitely generated as a variety), proved in Lean with
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_25843.tailFilter`, `Papers.arxiv_2609_25843.isIdealFilter_tailFilter`,
  `Papers.arxiv_2609_25843.idealQuotientTailEquiv`,
  `Papers.arxiv_2609_25843.congruence_maxPlusNat_ne_bot_iff`,
  `Papers.arxiv_2609_25843.maxPlusNatTruncationsEmbedding`,
  `Papers.arxiv_2609_25843.maxPlusNat_residuallyFinite`,
  `Papers.arxiv_2609_25843.aiVarietyOf_truncation_zero`,
  `Papers.arxiv_2609_25843.Truncation.projHom`,
  `Papers.arxiv_2609_25843.Truncation.projHom_surjective`,
  `Papers.arxiv_2609_25843.strictMono_aiVarietyOf_truncation`,
  `Papers.arxiv_2609_25843.iSup_aiVarietyOf_truncation_pos`,
  `Papers.arxiv_2609_25843.iSup_aiVarietyOf_truncation`.
- `Papers.arxiv_2609_25843.nonempty_truncation_embedding_iff`,
  `Papers.arxiv_2609_25843.isEmpty_truncation_embedding_succ`,
  `Papers.arxiv_2609_25843.exists_gt_eval_not_satisfies_maxPlusNat`,
  `Papers.arxiv_2609_25843.MaxPlusTail`, `Papers.arxiv_2609_25843.aiVarietyOf_maxPlusTail`.
- `Papers.arxiv_2609_25843.convexWordClosure`, `Papers.arxiv_2609_25843.FreeMaxPlusSemiring`,
  `Papers.arxiv_2609_25843.freeMaxPlusSemiringEquiv`,
  `Papers.arxiv_2609_25843.exists_powerStabEq_of_lt_varM`,
  `Papers.arxiv_2609_25843.le_varP_of_lt_varM`,
  `Papers.arxiv_2609_25843.isLocallyFiniteClass_of_lt_varM`,
  `Papers.arxiv_2609_25843.not_isLocallyFiniteClass_varM`,
  `Papers.arxiv_2609_25843.not_exists_finite_generator_varM`.

## Source correspondence

- Source file: `SY.tex` (Section 6, lines 560–669):
  - Lines 561–565 (`\eqref{truncations}`): `tailFilter`, `isIdealFilter_tailFilter`,
    `idealQuotientTailEquiv`.
  - Proposition 6.1 (, lines 567–582): `congruence_maxPlusNat_ne_bot_iff`,
    `maxPlusNatTruncationsEmbedding`, `maxPlusNat_residuallyFinite`,
    `aiVarietyOf_truncation_zero`, `Truncation.projHom`, `Truncation.projHom_surjective`,
    `strictMono_aiVarietyOf_truncation`, `iSup_aiVarietyOf_truncation_pos`,
    `iSup_aiVarietyOf_truncation`.
  - Proposition 6.2 (, lines 584–605): `nonempty_truncation_embedding_iff`,
    `isEmpty_truncation_embedding_succ`.
  - Lemma 6.3 (, lines 607–618) and Corollary 6.4 (,
    lines 619–624): `exists_gt_eval_not_satisfies_maxPlusNat`, `MaxPlusTail`,
    `aiVarietyOf_maxPlusTail`.
  - Lines 626–645 (`\eqref{convex}`): `convexWordClosure`, `FreeMaxPlusSemiring`,
    `freeMaxPlusSemiringEquiv`.
  - Theorem 6.5 (, lines 647–662) and Corollary 6.6 (,
    lines 663–668): `exists_powerStabEq_of_lt_varM`, `le_varP_of_lt_varM`,
    `isLocallyFiniteClass_of_lt_varM`, `not_isLocallyFiniteClass_varM`,
    `not_exists_finite_generator_varM`.

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language CategoryTheory

namespace Papers.arxiv_2609_25843

/-! ### Rees Ideal-Filters, Congruences, and Finite Truncations -/

section TruncationsAndCongruences

private lemma aiVarietyOf_le_iff_bundled_mem {S : Type} [AddIdempSemiring S] {V : AiVariety} :
    aiVarietyOf S ≤ V ↔ AddIdempSemiring.bundled S ∈ V := by
  rw [AiVariety.le_iff, coe_aiVarietyOf, AddIdempSemiring.variety_def]
  have hcl := isEquationalVariety_iff_closed.mp V.isEquationalVariety
  rw [classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2, Set.singleton_subset_iff]
  rfl

/-- Upper tail subset `I_k = {x : MaxPlusNat | k ≤ x.val}` of `MaxPlusNat`. -/
def tailFilter (k : ℕ) : Set MaxPlusNat := {x | k ≤ x.val}

/-- Definitional equality for `tailFilter`. -/
theorem tailFilter_def (k : ℕ) : tailFilter k = {x | k ≤ x.val} := rfl

/-- Membership in `tailFilter k` holds iff `k ≤ x.val`. -/
@[simp, grind =] theorem mem_tailFilter_iff {k : ℕ} {x : MaxPlusNat} :
    x ∈ tailFilter k ↔ k ≤ x.val := Iff.rfl

/-- Every upper tail `tailFilter k` is an additive order filter and multiplicative ideal of
`MaxPlusNat`. -/
theorem isIdealFilter_tailFilter (k : ℕ) : AddIdempSemiring.IsIdealFilter (tailFilter k) where
  nonempty := ⟨⟨k⟩, mem_tailFilter_iff.mpr le_rfl⟩
  mul_mem_left a b hb := by
    rw [mem_tailFilter_iff, MaxPlusNat.val_mul]
    rw [mem_tailFilter_iff] at hb
    omega
  mul_mem_right a ha b := by
    rw [mem_tailFilter_iff, MaxPlusNat.val_mul]
    rw [mem_tailFilter_iff] at ha
    omega
  add_mem_right a ha b := by
    rw [mem_tailFilter_iff, MaxPlusNat.val_add]
    rw [mem_tailFilter_iff] at ha
    omega

/-- Canonical `addIdempSemiring`-isomorphism from the Rees quotient `MaxPlusNat / tailFilter k` to
`Truncation k`. -/
def idealQuotientTailEquiv (k : ℕ) :
    AddIdempSemiring.IdealQuotient (isIdealFilter_tailFilter k) ≃[addIdempSemiring]
      Truncation k :=
  let c := AddIdempSemiring.idealCongruence (isIdealFilter_tailFilter k)
  have hle : c ≤ Congruence.ker (Truncation.ofMaxPlusHom k) := fun a b hab ↦ by
    rcases hab with rfl | ⟨ha, hb⟩
    · rfl
    · rw [Congruence.ker_rel]
      apply Truncation.ext; apply Fin.ext
      change min a.val k = min b.val k
      rw [mem_tailFilter_iff] at ha hb
      omega
  let φ := c.lift (Truncation.ofMaxPlusHom k) hle
  let ψ : Truncation k → AddIdempSemiring.IdealQuotient (isIdealFilter_tailFilter k) :=
    fun a ↦ c.toQuotient ⟨a.val.1⟩
  have hleft : Function.LeftInverse ψ φ := fun q ↦ by
    induction q using Congruence.induction_on with
    | h x =>
      change c.toQuotient ⟨min x.val k⟩ = c.toQuotient x
      rw [Congruence.toQuotient_eq_iff, AddIdempSemiring.idealCongruence_rel,
        AddIdempSemiring.idealRel_iff]
      by_cases hxk : x.val < k
      · left; exact MaxPlusNat.ext (Nat.min_eq_left hxk.le)
      · right
        exact ⟨mem_tailFilter_iff.mpr (by simp [Nat.min_eq_right (Nat.le_of_not_lt hxk)]),
          mem_tailFilter_iff.mpr (Nat.le_of_not_lt hxk)⟩
  have hright : Function.RightInverse ψ φ := fun a ↦
    Truncation.ext (Fin.ext (by change min a.val.1 k = a.val.1; have := a.val.2; omega))
  ⟨⟨φ, ψ, hleft, hright⟩, φ.map_fun', fun r _ ↦ r.elim⟩

/-- Evaluating `idealQuotientTailEquiv k` on a quotient class agrees with `ofMaxPlusHom k`. -/
@[simp, grind =] theorem idealQuotientTailEquiv_toQuotient (k : ℕ) (x : MaxPlusNat) :
    idealQuotientTailEquiv k
      ((AddIdempSemiring.idealCongruence (isIdealFilter_tailFilter k)).toQuotient x) =
      Truncation.ofMaxPlusHom k x := rfl

private lemma idealCongruence_tailFilter_injective :
    Function.Injective (fun k : ℕ ↦
      AddIdempSemiring.idealCongruence (isIdealFilter_tailFilter k)) := by
  intro k₁ k₂ hEq
  dsimp only at hEq
  by_contra hne
  wlog hlt : k₁ < k₂ generalizing k₁ k₂
  · exact this hEq.symm (Ne.symm hne) (by omega)
  have hrel : AddIdempSemiring.idealCongruence (isIdealFilter_tailFilter k₁) ⟨k₁⟩ ⟨k₂⟩ :=
    Or.inr ⟨mem_tailFilter_iff.mpr le_rfl, mem_tailFilter_iff.mpr hlt.le⟩
  rw [hEq, AddIdempSemiring.idealCongruence_rel, AddIdempSemiring.idealRel_iff] at hrel
  rcases hrel with h | ⟨hk, _⟩
  · have h' : k₁ = k₂ := congrArg MaxPlusNat.val h
    omega
  · rw [mem_tailFilter_iff] at hk
    change k₂ ≤ k₁ at hk
    omega

/-- Every non-identity congruence on `MaxPlusNat` is the Rees congruence of `tailFilter k` for a
unique `k : ℕ`. -/
theorem congruence_maxPlusNat_ne_bot_iff (ρ : addIdempSemiring.Congruence MaxPlusNat) :
    ρ ≠ ⊥ ↔ ∃! k : ℕ, ρ = AddIdempSemiring.idealCongruence (isIdealFilter_tailFilter k) := by
  classical
  refine ⟨fun hne ↦ ?_, fun ⟨k, hρ, _⟩ hbot ↦ ?_⟩
  · have hex : ∃ m : ℕ, ∃ l : ℕ, m < l ∧ ρ ⟨m⟩ ⟨l⟩ := by
      by_contra hall
      push Not at hall
      apply hne
      ext a b
      rw [Congruence.bot_rel]
      refine ⟨fun hab ↦ ?_, fun h ↦ h ▸ ρ.refl a⟩
      rcases lt_trichotomy a.val b.val with hlt | heq | hgt
      · exact (hall a.val b.val hlt hab).elim
      · exact MaxPlusNat.ext heq
      · exact (hall b.val a.val hgt (ρ.symm hab)).elim
    let k : ℕ := Nat.find hex
    obtain ⟨l, hkl, hρkl⟩ := Nat.find_spec hex
    have hstep0 : ρ ⟨k⟩ ⟨k + 1⟩ := by
      have hadd := ρ.fun_equiv addIdempAddFunc (x := ![⟨k⟩, ⟨k + 1⟩]) (y := ![⟨l⟩, ⟨k + 1⟩])
        fun i ↦ by fin_cases i <;> [exact hρkl; exact ρ.refl _]
      change ρ (⟨k⟩ + ⟨k + 1⟩) (⟨l⟩ + ⟨k + 1⟩) at hadd
      rw [show (⟨k⟩ + ⟨k + 1⟩ : MaxPlusNat) = ⟨k + 1⟩ from MaxPlusNat.ext (by simp),
        show (⟨l⟩ + ⟨k + 1⟩ : MaxPlusNat) = ⟨l⟩ from MaxPlusNat.ext (by simp; omega)] at hadd
      exact ρ.trans hρkl (ρ.symm hadd)
    have hstep : ∀ j : ℕ, ρ ⟨k + j⟩ ⟨k + j + 1⟩ := fun j ↦ by
      have hmul := ρ.fun_equiv addIdempMulFunc (x := ![⟨k⟩, ⟨j⟩]) (y := ![⟨k + 1⟩, ⟨j⟩])
        fun i ↦ by fin_cases i <;> [exact hstep0; exact ρ.refl _]
      change ρ (⟨k⟩ * ⟨j⟩) (⟨k + 1⟩ * ⟨j⟩) at hmul
      rwa [show (⟨k⟩ * ⟨j⟩ : MaxPlusNat) = ⟨k + j⟩ from rfl,
        show (⟨k + 1⟩ * ⟨j⟩ : MaxPlusNat) = ⟨k + j + 1⟩ from MaxPlusNat.ext (by simp; omega)]
        at hmul
    have htail : ∀ d : ℕ, ρ ⟨k⟩ ⟨k + d⟩ := fun d ↦ by
      induction d with
      | zero => exact ρ.refl _
      | succ d ih => exact ρ.trans ih (hstep d)
    have hρ_eq : ρ = AddIdempSemiring.idealCongruence (isIdealFilter_tailFilter k) := by
      ext a b
      rw [AddIdempSemiring.idealCongruence_rel, AddIdempSemiring.idealRel_iff]
      refine ⟨fun hab ↦ ?_, ?_⟩
      · rcases lt_trichotomy a.val b.val with hlt | heq | hgt
        · have hka : k ≤ a.val := Nat.find_min' hex ⟨b.val, hlt, hab⟩
          exact Or.inr ⟨mem_tailFilter_iff.mpr hka, mem_tailFilter_iff.mpr (by omega)⟩
        · exact Or.inl (MaxPlusNat.ext heq)
        · have hkb : k ≤ b.val := Nat.find_min' hex ⟨a.val, hgt, ρ.symm hab⟩
          exact Or.inr ⟨mem_tailFilter_iff.mpr (by omega), mem_tailFilter_iff.mpr hkb⟩
      · rintro (rfl | ⟨ha, hb⟩)
        · exact ρ.refl a
        · rw [mem_tailFilter_iff] at ha hb
          rw [show a = ⟨k + (a.val - k)⟩ from MaxPlusNat.ext (Nat.add_sub_of_le ha).symm,
            show b = ⟨k + (b.val - k)⟩ from MaxPlusNat.ext (Nat.add_sub_of_le hb).symm]
          exact ρ.trans (ρ.symm (htail _)) (htail _)
    exact ⟨k, hρ_eq, fun m hm ↦ idealCongruence_tailFilter_injective (hm.symm.trans hρ_eq)⟩
  · subst hρ
    have hrel : AddIdempSemiring.idealCongruence (isIdealFilter_tailFilter k) ⟨k⟩ ⟨k + 1⟩ :=
      Or.inr ⟨mem_tailFilter_iff.mpr le_rfl, mem_tailFilter_iff.mpr (Nat.le_succ k)⟩
    rw [hbot, Congruence.bot_rel] at hrel
    exact Nat.ne_of_lt (Nat.lt_succ_self k) (congrArg MaxPlusNat.val hrel)

/-- Subdirect `addIdempSemiring`-embedding of `MaxPlusNat` into `∏_{k ≥ 1} Truncation k`. -/
def maxPlusNatTruncationsEmbedding :
    MaxPlusNat ↪[addIdempSemiring] (∀ k : {k : ℕ // 1 ≤ k}, Truncation k.1) where
  toFun a k := Truncation.ofMaxPlusHom k.1 a
  inj' a b hab := by
    let k0 : {k : ℕ // 1 ≤ k} := ⟨max a.val b.val + 1, Nat.succ_pos _⟩
    have h := congrArg (fun t : Truncation k0.1 ↦ t.val.1) (congrFun hab k0)
    change min a.val (max a.val b.val + 1) = min b.val (max a.val b.val + 1) at h
    exact MaxPlusNat.ext (by omega)
  map_fun' f x := funext fun k ↦ (Truncation.ofMaxPlusHom k.1).map_fun f x
  map_rel' r := r.elim

/-- Coordinate evaluation of `maxPlusNatTruncationsEmbedding`. -/
@[simp, grind =] theorem maxPlusNatTruncationsEmbedding_apply (a : MaxPlusNat)
    (k : {k : ℕ // 1 ≤ k}) :
    maxPlusNatTruncationsEmbedding a k = Truncation.ofMaxPlusHom k.1 a := rfl

/-- Residual finiteness of `MaxPlusNat`: distinct elements are separated by a homomorphism into a
finite `AddIdempSemiring`. -/
theorem maxPlusNat_residuallyFinite :
    ∀ a b : MaxPlusNat, a ≠ b → ∃ (Q : Type) (_ : AddIdempSemiring Q) (_ : Fintype Q)
      (f : MaxPlusNat →[addIdempSemiring] Q), f a ≠ f b := fun a b hab ↦
  ⟨Truncation (max a.val b.val + 1), inferInstance, inferInstance,
    Truncation.ofMaxPlusHom (max a.val b.val + 1), fun hEq ↦ hab <| by
      have h := congrArg (fun t : Truncation (max a.val b.val + 1) ↦ t.val.1) hEq
      change min a.val (max a.val b.val + 1) = min b.val (max a.val b.val + 1) at h
      exact MaxPlusNat.ext (by omega)⟩

/-- `Truncation 0` generates the trivial variety `trivialAiVariety`. -/
theorem aiVarietyOf_truncation_zero : aiVarietyOf (Truncation 0) = trivialAiVariety := by
  have _ : Subsingleton (Truncation 0) :=
    ⟨fun a b ↦ Truncation.ext (Fin.ext (by have := a.val.2; have := b.val.2; omega))⟩
  apply AiVariety.ext
  rw [coe_aiVarietyOf, coe_trivialAiVariety]
  ext B
  rw [AddIdempSemiring.mem_variety_iff, mem_modelsFinEquations_iff]
  exact ⟨fun h e _ ↦ h e fun _ ↦ Subsingleton.elim _ _, fun h e _ ↦ h e (Set.mem_univ _)⟩

namespace Truncation

/-- Numerical value of `powPos a m` (`1 ≤ m`) in `Truncation k` is `min (m * a.val.1) k`. -/
@[simp, grind =] theorem val_powPos {k : ℕ} (a : Truncation k) {m : ℕ} (hm : 1 ≤ m) :
    (powPos a m).val.1 = min (m * a.val.1) k := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm) with ⟨d, rfl⟩
  induction d with
  | zero =>
    change a.val.1 = min ((0 + 1) * a.val.1) k
    simp only [Nat.zero_add, one_mul]
    have := a.val.2; omega
  | succ d ih =>
    rw [powPos_succ a (Nat.succ_pos d), val_mul, ih (Nat.succ_pos d)]
    simp only [Nat.succ_eq_add_one]
    have hmul : (d + 1 + 1) * a.val.1 = (d + 1) * a.val.1 + a.val.1 := by ring
    omega

/-- Surjective truncation homomorphism `Truncation l →[addIdempSemiring] Truncation k` for
`k ≤ l`. -/
def projHom {k l : ℕ} (hkl : k ≤ l) : Truncation l →[addIdempSemiring] Truncation k :=
  AddIdempSemiring.mkHom
    (fun a ↦ ⟨⟨min a.val.1 k, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩⟩)
    (fun a b ↦ Truncation.ext (Fin.ext (by
      change min (max a.val.1 b.val.1) k = max (min a.val.1 k) (min b.val.1 k); omega)))
    (fun a b ↦ Truncation.ext (Fin.ext (by
      change min (min (a.val.1 + b.val.1) l) k = min (min a.val.1 k + min b.val.1 k) k; omega)))

/-- Numerical value of `projHom hkl a` is `min a.val.1 k`. -/
@[simp, grind =] theorem val_projHom {k l : ℕ} (hkl : k ≤ l) (a : Truncation l) :
    (projHom hkl a).val.1 = min a.val.1 k := rfl

/-- `Truncation.projHom hkl` is surjective when `k ≤ l`. -/
theorem projHom_surjective {k l : ℕ} (hkl : k ≤ l) : Function.Surjective (projHom hkl) :=
  fun b ↦ ⟨⟨⟨b.val.1, by have := b.val.2; omega⟩⟩,
    Truncation.ext (Fin.ext (by change min b.val.1 k = b.val.1; have := b.val.2; omega))⟩

end Truncation

/-- The varieties `aiVarietyOf (Truncation k)` form a strictly increasing chain in `AiVariety`. -/
theorem strictMono_aiVarietyOf_truncation :
    StrictMono (fun k : ℕ ↦ aiVarietyOf (Truncation k)) := by
  refine strictMono_nat_of_lt_succ fun k ↦ lt_of_le_not_ge ?_ ?_
  · rw [aiVarietyOf_le_iff_bundled_mem]
    exact (isEquationalVariety_iff_closed.mp
      (aiVarietyOf (Truncation (k + 1))).isEquationalVariety).1
      ⟨AddIdempSemiring.bundled (Truncation (k + 1)),
        bundled_mem_aiVarietyOf (Truncation (k + 1)),
        Truncation.projHom (Nat.le_succ k), Truncation.projHom_surjective (Nat.le_succ k)⟩
  · rw [aiVarietyOf_le_iff_bundled_mem, AiVariety.mem_iff, coe_aiVarietyOf,
      AddIdempSemiring.mem_variety_iff]
    intro hall
    have hall' : ∀ e : addIdempSemiring.FinEquation, SatisfiesEquation (Truncation k) e.2.1 e.2.2 →
        SatisfiesEquation (Truncation (k + 1)) e.2.1 e.2.2 := hall
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 :
          SatisfiesEquation (Truncation 0) (.var 0 : addIdempSemiring.Term (Fin 2)) (.var 1) :=
        fun _ ↦ Truncation.ext (Fin.ext (by omega))
      exact (by decide : (0 : ℕ) ≠ 1) (congrArg (fun t : Truncation 1 ↦ t.val.1)
        (hall' ⟨2, .var 0, .var 1⟩ h0 ![Truncation.zero 1, Truncation.top 1]))
    · have hsat_k : SatisfiesEquation (Truncation k) (powerStabEq k).2.1 (powerStabEq k).2.2 := by
        rw [satisfiesEquation_powerStabEq_iff]
        intro a; apply Truncation.ext; apply Fin.ext
        rw [Truncation.val_powPos a hk, Truncation.val_powPos a (by omega)]
        rcases Nat.eq_zero_or_pos a.val.1 with ha0 | hapos
        · simp [ha0]
        · have h1 : k ≤ k * a.val.1 := Nat.le_mul_of_pos_right k hapos
          have h2 : k ≤ (k + 1) * a.val.1 :=
            h1.trans (Nat.mul_le_mul_right a.val.1 (Nat.le_succ k))
          rw [Nat.min_eq_right h1, Nat.min_eq_right h2]
      let one1 : Truncation (k + 1) := ⟨⟨1, by omega⟩⟩
      have hval := congrArg (fun t : Truncation (k + 1) ↦ t.val.1)
        ((satisfiesEquation_powerStabEq_iff k).mp (hall' (powerStabEq k) hsat_k) one1)
      rw [Truncation.val_powPos one1 hk, Truncation.val_powPos one1 (by omega)] at hval
      change min (k * 1) (k + 1) = min ((k + 1) * 1) (k + 1) at hval
      omega

/-- The join `⨆_{k ≥ 1} aiVarietyOf (Truncation k)` in `AiVariety` equals `varM`. -/
theorem iSup_aiVarietyOf_truncation_pos :
    (⨆ (k : ℕ) (_ : 1 ≤ k), aiVarietyOf (Truncation k)) = varM := by
  refine le_antisymm (iSup₂_le fun k _ ↦ aiVarietyOf_le_iff_bundled_mem.mpr
    (bundled_truncation_mem_varM k)) ?_
  let U : AiVariety := ⨆ (k : ℕ) (_ : 1 ≤ k), aiVarietyOf (Truncation k)
  change varM ≤ U
  rw [varM_def, aiVarietyOf_le_iff_bundled_mem, AiVariety.mem_iff,
    isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp U.isEquationalVariety,
    mem_modelsFinEquations_iff]
  exact fun e he ↦ maxPlusNatTruncationsEmbedding.satisfiesEquation (SatisfiesEquation.pi fun k ↦
    he _ (aiVarietyOf_le_iff_bundled_mem.mp
      (le_iSup₂ (f := fun m _ ↦ aiVarietyOf (Truncation m)) k.1 k.2)))

/-- The join `⨆_{k : ℕ} aiVarietyOf (Truncation k)` in `AiVariety` equals `varM`. -/
theorem iSup_aiVarietyOf_truncation : (⨆ k : ℕ, aiVarietyOf (Truncation k)) = varM :=
  le_antisymm (iSup_le fun k ↦ aiVarietyOf_le_iff_bundled_mem.mpr (bundled_truncation_mem_varM k))
    (iSup_aiVarietyOf_truncation_pos ▸
      iSup₂_le fun k _ ↦ le_iSup (fun m ↦ aiVarietyOf (Truncation m)) k)

/-! ### Embeddings Between Finite Truncations -/

private lemma map_add_embedding {S T : Type*} [AddIdempSemiring S] [AddIdempSemiring T]
    (f : S ↪[addIdempSemiring] T) (a b : S) : f (a + b) = f a + f b :=
  f.map_fun addIdempAddFunc ![a, b]

private lemma map_mul_embedding {S T : Type*} [AddIdempSemiring S] [AddIdempSemiring T]
    (f : S ↪[addIdempSemiring] T) (a b : S) : f (a * b) = f a * f b :=
  f.map_fun addIdempMulFunc ![a, b]

private lemma map_powPos_embedding {S T : Type*} [AddIdempSemiring S] [AddIdempSemiring T]
    (f : S ↪[addIdempSemiring] T) (a : S) {m : ℕ} (hm : 1 ≤ m) :
    f (powPos a m) = powPos (f a) m := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm) with ⟨d, rfl⟩
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [powPos_succ a (Nat.succ_pos d), powPos_succ (f a) (Nat.succ_pos d),
      map_mul_embedding, ih (Nat.succ_pos d)]

private lemma truncation_mul_self_iff {l : ℕ} (x : Truncation l) :
    x * x = x ↔ x.val.1 = 0 ∨ x.val.1 = l := by
  rw [Truncation.ext_iff, Fin.ext_iff, Truncation.val_mul]
  have := x.val.2
  omega

/-- For `2 ≤ k ≤ l`, `Truncation k` embeds into `Truncation l` if and only if some integer
`r ≥ 1` satisfies `(k - 1) * r < l ≤ k * r`. -/
theorem nonempty_truncation_embedding_iff {k l : ℕ} (hk : 2 ≤ k) (hkl : k ≤ l) :
    Nonempty (Truncation k ↪[addIdempSemiring] Truncation l) ↔
      ∃ r : ℕ, 1 ≤ r ∧ (k - 1) * r < l ∧ l ≤ k * r := by
  refine ⟨fun ⟨f⟩ ↦ ?_, fun ⟨r, hr1, hlt, hle⟩ ↦ ?_⟩
  · have hf0_idem : f (Truncation.zero k) * f (Truncation.zero k) = f (Truncation.zero k) := by
      rw [← map_mul_embedding, Truncation.zero_mul]
    have hf0 : (f (Truncation.zero k)).val.1 = 0 := by
      rcases (truncation_mul_self_iff _).mp hf0_idem with h0 | hl
      · exact h0
      · have hftop : f (Truncation.zero k) = Truncation.top l :=
          Truncation.ext (Fin.ext (hl.trans (Truncation.val_top l).symm))
        have hconst : f (Truncation.top k) = Truncation.top l := by
          rw [← Truncation.zero_mul k (Truncation.top k), map_mul_embedding, hftop,
            (Truncation.isAbsorbingTop_top l).top_mul]
        have h0k : 0 = k := by
          have hinj := congrArg (fun t : Truncation k ↦ t.val.1)
            (f.injective (hftop.trans hconst.symm))
          rwa [Truncation.val_zero, Truncation.val_top] at hinj
        omega
    let oneK : Truncation k := ⟨⟨1, by omega⟩⟩
    let r : ℕ := (f oneK).val.1
    have hr1 : 1 ≤ r := by
      by_contra hr0
      have hf1_0 : (f oneK).val.1 = 0 := by dsimp [r] at hr0; omega
      have heq : f oneK = f (Truncation.zero k) :=
        Truncation.ext (Fin.ext (hf1_0.trans hf0.symm))
      have hinj := congrArg (fun t : Truncation k ↦ t.val.1) (f.injective heq)
      simp [oneK, Truncation.val_zero] at hinj
    have hfj : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k),
        (f ⟨⟨j, by omega⟩⟩).val.1 = min (j * r) l := fun j hj1 hjk ↦ by
      have hpow : powPos oneK j = ⟨⟨j, by omega⟩⟩ := Truncation.ext (Fin.ext
        (by rw [Truncation.val_powPos oneK hj1]; change min (j * 1) k = j; omega))
      rw [← hpow, map_powPos_embedding f oneK hj1, Truncation.val_powPos (f oneK) hj1]
    have hftop_idem : f (Truncation.top k) * f (Truncation.top k) = f (Truncation.top k) := by
      rw [← map_mul_embedding, (Truncation.isAbsorbingTop_top k).top_mul]
    have hftop_l : (f (Truncation.top k)).val.1 = l := by
      rcases (truncation_mul_self_iff _).mp hftop_idem with h0 | hl
      · have hinj := congrArg (fun t : Truncation k ↦ t.val.1)
          (f.injective (Truncation.ext (Fin.ext (h0.trans hf0.symm))))
        rw [Truncation.val_top, Truncation.val_zero] at hinj
        omega
      · exact hl
    have htop_eq : (⟨⟨k, by omega⟩⟩ : Truncation k) = Truncation.top k :=
      (Truncation.top_def k).symm
    have hfk_eq : min (k * r) l = l := by
      rw [← hfj k (by omega) le_rfl, htop_eq, hftop_l]
    let prevK : Truncation k := ⟨⟨k - 1, by omega⟩⟩
    have hprev_val : (f prevK).val.1 = min ((k - 1) * r) l := hfj (k - 1) (by omega) (by omega)
    have hprev_ne : (f prevK).val.1 ≠ l := fun hEq ↦ by
      have hinj := congrArg (fun t : Truncation k ↦ t.val.1)
        (f.injective (Truncation.ext (Fin.ext (hEq.trans hftop_l.symm))))
      rw [Truncation.val_top] at hinj
      change k - 1 = k at hinj
      omega
    exact ⟨r, hr1, by omega, by omega⟩
  · let g : Truncation k → Truncation l :=
      fun a ↦ ⟨⟨min (a.val.1 * r) l, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩⟩
    have hstrict : ∀ {a b : Truncation k}, a.val.1 < b.val.1 → (g a).val.1 < (g b).val.1 := by
      intro a b hab
      have ha_k1 : a.val.1 ≤ k - 1 := by have := b.val.2; omega
      have har_lt : a.val.1 * r < l := lt_of_le_of_lt (Nat.mul_le_mul_right r ha_k1) hlt
      have h1 : (a.val.1 + 1) * r ≤ b.val.1 * r := Nat.mul_le_mul_right r hab
      rw [Nat.succ_mul] at h1
      dsimp [g]
      omega
    have hinj : Function.Injective g := fun a b hab ↦ by
      rcases lt_trichotomy a.val.1 b.val.1 with h1 | h2 | h3
      · exact absurd (congrArg (fun t : Truncation l ↦ t.val.1) hab) (ne_of_lt (hstrict h1))
      · exact Truncation.ext (Fin.ext h2)
      · exact absurd (congrArg (fun t : Truncation l ↦ t.val.1) hab) (ne_of_gt (hstrict h3))
    let hhom := AddIdempSemiring.mkHom g
      (fun a b ↦ Truncation.ext (Fin.ext (by
        change min (max a.val.1 b.val.1 * r) l = max (min (a.val.1 * r) l) (min (b.val.1 * r) l)
        rcases le_total a.val.1 b.val.1 with hab | hba
        · have := Nat.mul_le_mul_right r hab; rw [max_eq_right hab]; omega
        · have := Nat.mul_le_mul_right r hba; rw [max_eq_left hba]; omega)))
      (fun a b ↦ Truncation.ext (Fin.ext (by
        change min (min (a.val.1 + b.val.1) k * r) l =
          min (min (a.val.1 * r) l + min (b.val.1 * r) l) l
        have h1 : min (min (a.val.1 + b.val.1) k * r) l = min ((a.val.1 + b.val.1) * r) l := by
          by_cases hsum : a.val.1 + b.val.1 ≤ k
          · rw [Nat.min_eq_left hsum]
          · have hmin1 : min (a.val.1 + b.val.1) k = k := Nat.min_eq_right (by omega)
            have hkr : k * r ≤ (a.val.1 + b.val.1) * r := Nat.mul_le_mul_right r (by omega)
            rw [hmin1, Nat.min_eq_right hle, Nat.min_eq_right (hle.trans hkr)]
        rw [h1, Nat.add_mul]
        omega)))
    exact ⟨⟨⟨hhom.toFun, hinj⟩, hhom.map_fun', fun rel _ ↦ rel.elim⟩⟩

/-- For `k ≥ 3`, `Truncation k` does not embed into `Truncation (k + 1)`. -/
theorem isEmpty_truncation_embedding_succ {k : ℕ} (hk : 3 ≤ k) :
    IsEmpty (Truncation k ↪[addIdempSemiring] Truncation (k + 1)) := by
  rw [← not_nonempty_iff, nonempty_truncation_embedding_iff (by omega) (Nat.le_succ k)]
  rintro ⟨r, hr1, hlt, hle⟩
  have hr2 : 2 ≤ r := by
    by_contra h
    have hr_eq : r = 1 := by omega
    subst hr_eq
    simp only [mul_one, Nat.succ_eq_add_one] at hle
    omega
  have hmul : (k - 1) * 2 ≤ (k - 1) * r := Nat.mul_le_mul_left (k - 1) hr2
  omega

/-! ### Positive Failure Valuations and Tail Subsemirings -/

/-- If `u ≈ u + q` fails in `MaxPlusNat`, then for every `h : ℕ` it fails under a valuation
assigning every variable a value strictly greater than `h`. -/
theorem exists_gt_eval_not_satisfies_maxPlusNat {n : ℕ} {u : addIdempSemiring.Term (Fin n)}
    {q : CommWord (Fin n)}
    (hfail : ¬ SatisfiesEquation MaxPlusNat u (AddIdempSemiring.addTerm u q.toTerm)) (h : ℕ) :
    ∃ v : Fin n → MaxPlusNat, (∀ i : Fin n, h < (v i).val) ∧
      (u.realize v).val < (q.eval v).val := by
  rw [satisfiesEquation_iff] at hfail
  push Not at hfail
  obtain ⟨a, ha⟩ := hfail
  have hlt_a : (u.realize a).val < (q.eval a).val := by
    by_contra hge
    apply ha
    rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, eq_comm, add_comm,
      ← AddIdempSemiring.natLE_iff, MaxPlusNat.natLE_iff]
    omega
  have hw_lt : ∀ w ∈ commWordSupport u, (w.eval a).val + 1 ≤ (q.eval a).val := fun w hw ↦ by
    have hle : (w.eval a).val ≤ (u.realize a).val := by
      rw [realize_eq_finsetSum_commWordSupport, MaxPlusNat.val_finsetSum]
      exact Finset.le_sup' (fun w' ↦ (w'.eval a).val) hw
    omega
  let L : ℕ := (commWordSupport u).sup' (commWordSupport_nonempty u) CommWord.length
  let N : ℕ := (h + 1) * L + 1
  let v : Fin n → MaxPlusNat := fun j ↦ ⟨N * (a j).val + (h + 1)⟩
  have heval : ∀ w : CommWord (Fin n),
      (w.eval v).val = N * (w.eval a).val + (h + 1) * w.length := fun w ↦ by
    rw [MaxPlusNat.val_eval_commWord, MaxPlusNat.val_eval_commWord, ← CommWord.sum_count_eq_length,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [v]; ring
  refine ⟨v, fun i ↦ by dsimp [v]; omega, ?_⟩
  rw [realize_eq_finsetSum_commWordSupport, MaxPlusNat.val_finsetSum, Finset.sup'_lt_iff]
  intro w hw
  have hwL : (h + 1) * w.length ≤ (h + 1) * L :=
    Nat.mul_le_mul_left (h + 1) (Finset.le_sup' CommWord.length hw)
  have hNdiff : N * (w.eval a).val + ((h + 1) * L + 1) ≤ N * (q.eval a).val := by
    have hmul := Nat.mul_le_mul_left N (hw_lt w hw)
    rw [Nat.mul_add, mul_one] at hmul
    exact hmul
  rw [heval w, heval q]
  omega

/-- Subsemiring `{h + 1, h + 2, ...}` of `MaxPlusNat` as an `addIdempSemiring.Substructure`. -/
def MaxPlusTail (h : ℕ) : addIdempSemiring.Substructure MaxPlusNat where
  carrier := {x : MaxPlusNat | h + 1 ≤ x.val}
  fun_mem f xs hxs := by
    cases f
    · have h0 : h + 1 ≤ (xs 0).val := hxs 0
      change h + 1 ≤ max (xs 0).val (xs 1).val; omega
    · have h0 : h + 1 ≤ (xs 0).val := hxs 0
      change h + 1 ≤ (xs 0).val + (xs 1).val; omega

/-- Underlying carrier of `MaxPlusTail h`. -/
theorem coe_maxPlusTail (h : ℕ) :
    (MaxPlusTail h : Set MaxPlusNat) = {x : MaxPlusNat | h + 1 ≤ x.val} := rfl

/-- Membership in `MaxPlusTail h` holds iff `h + 1 ≤ x.val`. -/
@[simp, grind =] theorem mem_maxPlusTail_iff {h : ℕ} {x : MaxPlusNat} :
    x ∈ MaxPlusTail h ↔ h + 1 ≤ x.val := Iff.rfl

/-- `IsCommMul` instance on `MaxPlusTail h`. -/
instance instIsCommMulMaxPlusTail (h : ℕ) : IsCommMul (MaxPlusTail h) :=
  ⟨fun a b ↦ Subtype.ext (mul_comm a.1 b.1)⟩

private lemma coe_realize_maxPlusTail {α : Type*} (h : ℕ)
    (t : addIdempSemiring.Term α) (vT : α → MaxPlusTail h) :
    ((@Term.realize _ (MaxPlusTail h) (@AddIdempSemiring.toStructure _ _) _ vT t :
      MaxPlusTail h) : MaxPlusNat) = t.realize (fun i ↦ (vT i).1) := by
  induction t using AddIdempSemiring.term_ind with
  | var _ => rfl
  | add _ _ ih₁ ih₂ =>
    rw [@AddIdempSemiring.realize_addTerm _ (MaxPlusTail h) _ _ (@AddIdempSemiring.toStructure _ _)
      (@AddIdempSemiring.instCompatibleToStructure _ _), AddIdempSemiring.realize_addTerm,
      AddIdempSemiring.coe_substructure_add, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ =>
    rw [@AddIdempSemiring.realize_mulTerm _ (MaxPlusTail h) _ _ (@AddIdempSemiring.toStructure _ _)
      (@AddIdempSemiring.instCompatibleToStructure _ _), AddIdempSemiring.realize_mulTerm,
      AddIdempSemiring.coe_substructure_mul, ih₁, ih₂]

/-- Every tail subsemiring `MaxPlusTail h` generates the full max-plus variety `varM`. -/
theorem aiVarietyOf_maxPlusTail (h : ℕ) : aiVarietyOf (MaxPlusTail h) = varM := by
  refine le_antisymm ?_ ?_
  · rw [aiVarietyOf_le_iff_bundled_mem, AddIdempSemiring.bundled_substructure_eq]
    exact (isEquationalVariety_iff_closed.mp varM.isEquationalVariety).2.1
      ⟨AddIdempSemiring.bundled MaxPlusNat, bundled_maxPlusNat_mem_varM, ⟨(MaxPlusTail h).subtype⟩⟩
  · rw [varM_def, aiVarietyOf_le_iff_bundled_mem, AiVariety.mem_iff, coe_aiVarietyOf,
      AddIdempSemiring.mem_variety_iff]
    rintro ⟨n, t₁, t₂⟩ htail
    change SatisfiesEquation MaxPlusNat t₁ t₂
    have htail' : @SatisfiesEquation _ (MaxPlusTail h) (@AddIdempSemiring.toStructure _ _) _
        t₁ t₂ :=
      (@AddIdempSemiring.satisfiesEquation_iff_of_compatible _ (MaxPlusTail h) _ _
        Substructure.inducedStructure (@AddIdempSemiring.toStructure _ _)
        (AddIdempSemiring.instCompatibleSubstructure _)
        (@AddIdempSemiring.instCompatibleToStructure _ _) t₁ t₂).mp
        (AddIdempSemiring.toStructure_substructure_eq (MaxPlusTail h) ▸ htail)
    rw [satisfiesEquation_iff_forall_commWordSupport_absorb]
    have hstep : ∀ (u : addIdempSemiring.Term (Fin n)) (q : CommWord (Fin n)),
        @SatisfiesEquation _ (MaxPlusTail h) (@AddIdempSemiring.toStructure _ _) _
          u (AddIdempSemiring.addTerm u q.toTerm) →
        SatisfiesEquation MaxPlusNat u (AddIdempSemiring.addTerm u q.toTerm) := fun u q hu ↦ by
      by_contra hfail
      obtain ⟨v, hv_gt, hv_lt⟩ := exists_gt_eval_not_satisfies_maxPlusNat hfail h
      have heq := congrArg (Subtype.val : MaxPlusTail h → MaxPlusNat)
        (hu (fun i ↦ ⟨v i, hv_gt i⟩))
      rw [coe_realize_maxPlusTail, coe_realize_maxPlusTail] at heq
      change u.realize v = (AddIdempSemiring.addTerm u q.toTerm).realize v at heq
      rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm] at heq
      have hval := congrArg MaxPlusNat.val heq
      rw [MaxPlusNat.val_add] at hval
      omega
    have htail_abs := (@satisfiesEquation_iff_forall_commWordSupport_absorb (MaxPlusTail h) _ _ _
      (@AddIdempSemiring.toStructure _ _) (@AddIdempSemiring.instCompatibleToStructure _ _) _
      t₁ t₂).mp htail'
    exact ⟨fun w hw ↦ hstep t₁ w (htail_abs.1 w hw), fun w hw ↦ hstep t₂ w (htail_abs.2 w hw)⟩

end TruncationsAndCongruences

/-! ### Convex-Closure Free Algebra of `varM` and Local Finiteness of Proper Subvarieties -/

section FreeMaxPlusAndLocalFiniteness

/-- Downward rational convex-hull closure `C(U)` of a finite set `U` of commutative words on
`Fin n`. -/
def convexWordClosure {n : ℕ} (U : Finset (CommWord (Fin n))) : Set (CommWord (Fin n)) :=
  {q : CommWord (Fin n) | ∃ lam : CommWord (Fin n) → ℚ, (∀ w ∈ U, 0 ≤ lam w) ∧
    (∑ w ∈ U, lam w = 1) ∧ ∀ j : Fin n, (q.count j : ℚ) ≤ ∑ w ∈ U, lam w * (w.count j : ℚ)}

/-- Definitional equality for `convexWordClosure`. -/
theorem convexWordClosure_def {n : ℕ} (U : Finset (CommWord (Fin n))) :
    convexWordClosure U = {q : CommWord (Fin n) | ∃ lam : CommWord (Fin n) → ℚ,
      (∀ w ∈ U, 0 ≤ lam w) ∧ (∑ w ∈ U, lam w = 1) ∧
      ∀ j : Fin n, (q.count j : ℚ) ≤ ∑ w ∈ U, lam w * (w.count j : ℚ)} := rfl

/-- Membership characterization for `convexWordClosure`. -/
@[simp, grind =] theorem mem_convexWordClosure_iff {n : ℕ} {U : Finset (CommWord (Fin n))}
    {q : CommWord (Fin n)} : q ∈ convexWordClosure U ↔ ∃ lam : CommWord (Fin n) → ℚ,
      (∀ w ∈ U, 0 ≤ lam w) ∧ (∑ w ∈ U, lam w = 1) ∧
      ∀ j : Fin n, (q.count j : ℚ) ≤ ∑ w ∈ U, lam w * (w.count j : ℚ) := Iff.rfl

/-- Every word in `U` belongs to `convexWordClosure U`. -/
theorem subset_convexWordClosure {n : ℕ} (U : Finset (CommWord (Fin n))) :
    (U : Set (CommWord (Fin n))) ⊆ convexWordClosure U := fun w hw ↦ by
  have hwU : w ∈ U := Finset.mem_coe.mp hw
  exact ⟨fun u ↦ if u = w then 1 else 0, fun u _ ↦ by dsimp only; split_ifs <;> norm_num,
    by simp [hwU], fun j ↦ by simp [hwU]⟩

/-- `q ∈ convexWordClosure (commWordSupport u)` iff `MaxPlusNat` satisfies `u ≈ u + q`. -/
theorem mem_convexWordClosure_commWordSupport_iff {n : ℕ} (u : addIdempSemiring.Term (Fin n))
    (q : CommWord (Fin n)) : q ∈ convexWordClosure (commWordSupport u) ↔
      SatisfiesEquation MaxPlusNat u (AddIdempSemiring.addTerm u q.toTerm) :=
  (satisfies_maxPlusNat_absorb_iff_convex u q).symm

private noncomputable def commWordFinsetToTerm {α : Type*} [LinearOrder α]
    (U : Finset (CommWord α)) (hU : U.Nonempty) : addIdempSemiring.Term α :=
  AddIdempSemiring.termListSum (U.toList.map CommWord.toTerm)
    (by simp [Finset.toList_eq_nil, hU.ne_empty])

private lemma commWordSupport_termListSum_map_toTerm {α : Type*} [LinearOrder α]
    (l : List (CommWord α)) (hl : l ≠ []) :
    commWordSupport (AddIdempSemiring.termListSum (l.map CommWord.toTerm) (by simp [hl])) =
      l.toFinset := by
  induction l with
  | nil => exact (hl rfl).elim
  | cons w ts ih =>
    cases ts with
    | nil => simp
    | cons w₂ ts' =>
      have hmap : ((w :: w₂ :: ts').map (CommWord.toTerm : CommWord α → _)) =
          w.toTerm :: w₂.toTerm :: ts'.map CommWord.toTerm := rfl
      simp_rw [hmap]
      rw [AddIdempSemiring.termListSum_cons_cons, commWordSupport_addTerm,
        CommWord.commWordSupport_toTerm]
      have ih' : commWordSupport (AddIdempSemiring.termListSum
          (w₂.toTerm :: ts'.map CommWord.toTerm) (List.cons_ne_nil _ _)) =
          (w₂ :: ts').toFinset := ih (List.cons_ne_nil _ _)
      rw [ih', List.toFinset_cons, Finset.singleton_union]
      simp

private lemma commWordSupport_commWordFinsetToTerm {α : Type*} [LinearOrder α]
    (U : Finset (CommWord α)) (hU : U.Nonempty) :
    commWordSupport (commWordFinsetToTerm U hU) = U := by
  rw [commWordFinsetToTerm, commWordSupport_termListSum_map_toTerm U.toList
    (by simp [Finset.toList_eq_nil, hU.ne_empty])]
  ext x; simp

/-- Two terms satisfy `t₁ ≈ t₂` in `MaxPlusNat` iff their supports have the same
`convexWordClosure`. -/
theorem satisfies_maxPlusNat_iff_convexWordClosure_eq {n : ℕ}
    (t₁ t₂ : addIdempSemiring.Term (Fin n)) : SatisfiesEquation MaxPlusNat t₁ t₂ ↔
      convexWordClosure (commWordSupport t₁) = convexWordClosure (commWordSupport t₂) := by
  rw [satisfiesEquation_iff_forall_commWordSupport_absorb]
  refine ⟨fun ⟨h12, h21⟩ ↦ ?_, fun hcl ↦ ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩⟩
  · have hEq := (satisfiesEquation_iff_forall_commWordSupport_absorb t₁ t₂).mpr ⟨h12, h21⟩
    ext q
    simp only [mem_convexWordClosure_commWordSupport_iff, satisfiesEquation_iff,
      AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm]
    exact forall_congr' fun v ↦ by rw [hEq v]
  · rw [← mem_convexWordClosure_commWordSupport_iff, hcl]
    exact subset_convexWordClosure _ hw
  · rw [← mem_convexWordClosure_commWordSupport_iff, ← hcl]
    exact subset_convexWordClosure _ hw

private lemma convexWordClosure_eq_iff_finsetToTerm {n : ℕ}
    {U V : Finset (CommWord (Fin n))} (hU : U.Nonempty) (hV : V.Nonempty) :
    convexWordClosure U = convexWordClosure V ↔
      SatisfiesEquation MaxPlusNat (commWordFinsetToTerm U hU) (commWordFinsetToTerm V hV) := by
  rw [satisfies_maxPlusNat_iff_convexWordClosure_eq,
    commWordSupport_commWordFinsetToTerm, commWordSupport_commWordFinsetToTerm]

private lemma convexWordClosure_union_congr {n : ℕ} {U₁ U₂ V₁ V₂ : Finset (CommWord (Fin n))}
    (hU₁ : U₁.Nonempty) (hU₂ : U₂.Nonempty) (hV₁ : V₁.Nonempty) (hV₂ : V₂.Nonempty)
    (hU : convexWordClosure U₁ = convexWordClosure U₂)
    (hV : convexWordClosure V₁ = convexWordClosure V₂) :
    convexWordClosure (U₁ ∪ V₁) = convexWordClosure (U₂ ∪ V₂) := by
  have hsU := (convexWordClosure_eq_iff_finsetToTerm hU₁ hU₂).mp hU
  have hsV := (convexWordClosure_eq_iff_finsetToTerm hV₁ hV₂).mp hV
  have hadd : SatisfiesEquation MaxPlusNat
      (AddIdempSemiring.addTerm (commWordFinsetToTerm U₁ hU₁) (commWordFinsetToTerm V₁ hV₁))
      (AddIdempSemiring.addTerm (commWordFinsetToTerm U₂ hU₂) (commWordFinsetToTerm V₂ hV₂)) :=
    fun v ↦ by simp [hsU v, hsV v]
  simpa only [satisfies_maxPlusNat_iff_convexWordClosure_eq, commWordSupport_addTerm,
    commWordSupport_commWordFinsetToTerm] using hadd

private lemma commWordSupport_mulTerm_eq_mulCommFinset {α : Type*} [DecidableEq α]
    (t₁ t₂ : addIdempSemiring.Term α) : commWordSupport (AddIdempSemiring.mulTerm t₁ t₂) =
      mulCommFinset (commWordSupport t₁) (commWordSupport t₂) := by
  rw [commWordSupport_mulTerm, mulCommFinset_def]

private lemma convexWordClosure_mul_congr {n : ℕ} {U₁ U₂ V₁ V₂ : Finset (CommWord (Fin n))}
    (hU₁ : U₁.Nonempty) (hU₂ : U₂.Nonempty) (hV₁ : V₁.Nonempty) (hV₂ : V₂.Nonempty)
    (hU : convexWordClosure U₁ = convexWordClosure U₂)
    (hV : convexWordClosure V₁ = convexWordClosure V₂) :
    convexWordClosure (mulCommFinset U₁ V₁) = convexWordClosure (mulCommFinset U₂ V₂) := by
  have hsU := (convexWordClosure_eq_iff_finsetToTerm hU₁ hU₂).mp hU
  have hsV := (convexWordClosure_eq_iff_finsetToTerm hV₁ hV₂).mp hV
  have hmul : SatisfiesEquation MaxPlusNat
      (AddIdempSemiring.mulTerm (commWordFinsetToTerm U₁ hU₁) (commWordFinsetToTerm V₁ hV₁))
      (AddIdempSemiring.mulTerm (commWordFinsetToTerm U₂ hU₂) (commWordFinsetToTerm V₂ hV₂)) :=
    fun v ↦ by simp [hsU v, hsV v]
  simpa only [satisfies_maxPlusNat_iff_convexWordClosure_eq,
    commWordSupport_mulTerm_eq_mulCommFinset, commWordSupport_commWordFinsetToTerm] using hmul

/-- Concrete model of the `n`-generated relatively free algebra of `varM`, whose carrier consists
of the convex closures `convexWordClosure U` of nonempty finite subsets `U` of
`CommWord (Fin n)`. -/
def FreeMaxPlusSemiring (n : ℕ) : Type :=
  {S : Set (CommWord (Fin n)) //
    ∃ U : Finset (CommWord (Fin n)), U.Nonempty ∧ S = convexWordClosure U}

namespace FreeMaxPlusSemiring

/-- Extensionality for `FreeMaxPlusSemiring n`. -/
@[ext] theorem ext {n : ℕ} {A B : FreeMaxPlusSemiring n} (h : A.1 = B.1) : A = B := Subtype.ext h

/-- Element `C(U)` of `FreeMaxPlusSemiring n` associated with a nonempty `U`. -/
def ofFinset {n : ℕ} (U : Finset (CommWord (Fin n))) (hU : U.Nonempty) : FreeMaxPlusSemiring n :=
  ⟨convexWordClosure U, ⟨U, hU, rfl⟩⟩

/-- Underlying set of `ofFinset U hU` is `convexWordClosure U`. -/
@[simp, grind =] theorem coe_ofFinset {n : ℕ} (U : Finset (CommWord (Fin n))) (hU : U.Nonempty) :
    (ofFinset U hU).1 = convexWordClosure U := rfl

/-- Coordinate generator `C({x_i})` in `FreeMaxPlusSemiring n`. -/
def gen {n : ℕ} (i : Fin n) : FreeMaxPlusSemiring n :=
  ofFinset {CommWord.of i} (Finset.singleton_nonempty _)

/-- Underlying set of `gen i` is `convexWordClosure {CommWord.of i}`. -/
@[simp, grind =] theorem coe_gen {n : ℕ} (i : Fin n) :
    (gen i).1 = convexWordClosure {CommWord.of i} := rfl

/-- Addition on `FreeMaxPlusSemiring n`: `C(U) ⊕ C(V) = C(U ∪ V)`. -/
noncomputable def addOp {n : ℕ} (A B : FreeMaxPlusSemiring n) : FreeMaxPlusSemiring n :=
  ofFinset (A.2.choose ∪ B.2.choose) (A.2.choose_spec.1.mono Finset.subset_union_left)

/-- Multiplication on `FreeMaxPlusSemiring n`: `C(U) ⊙ C(V) = C(U * V)`. -/
noncomputable def mulOp {n : ℕ} (A B : FreeMaxPlusSemiring n) : FreeMaxPlusSemiring n :=
  ofFinset (mulCommFinset A.2.choose B.2.choose)
    (mulCommFinset_nonempty A.2.choose_spec.1 B.2.choose_spec.1)

private lemma addOp_ofFinset {n : ℕ} (U V : Finset (CommWord (Fin n)))
    (hU : U.Nonempty) (hV : V.Nonempty) :
    addOp (ofFinset U hU) (ofFinset V hV) =
      ofFinset (U ∪ V) (hU.mono Finset.subset_union_left) :=
  let A := ofFinset U hU
  let B := ofFinset V hV
  ext (convexWordClosure_union_congr A.2.choose_spec.1 hU B.2.choose_spec.1 hV
    A.2.choose_spec.2.symm B.2.choose_spec.2.symm)

private lemma mulOp_ofFinset {n : ℕ} (U V : Finset (CommWord (Fin n)))
    (hU : U.Nonempty) (hV : V.Nonempty) :
    mulOp (ofFinset U hU) (ofFinset V hV) =
      ofFinset (mulCommFinset U V) (mulCommFinset_nonempty hU hV) :=
  let A := ofFinset U hU
  let B := ofFinset V hV
  ext (convexWordClosure_mul_congr A.2.choose_spec.1 hU B.2.choose_spec.1 hV
    A.2.choose_spec.2.symm B.2.choose_spec.2.symm)

/-- `AddIdempSemiring` instance on `FreeMaxPlusSemiring n`. -/
noncomputable instance instAddIdempSemiring (n : ℕ) :
    AddIdempSemiring (FreeMaxPlusSemiring n) where
  add := addOp
  mul := mulOp
  add_assoc := fun ⟨_, U, hU, rfl⟩ ⟨_, V, hV, rfl⟩ ⟨_, W, hW, rfl⟩ ↦ by
    change addOp (addOp (ofFinset U hU) (ofFinset V hV)) (ofFinset W hW) =
      addOp (ofFinset U hU) (addOp (ofFinset V hV) (ofFinset W hW))
    rw [addOp_ofFinset, addOp_ofFinset, addOp_ofFinset, addOp_ofFinset]
    exact ext (by simp [Finset.union_assoc])
  add_comm := fun ⟨_, U, hU, rfl⟩ ⟨_, V, hV, rfl⟩ ↦ by
    change addOp (ofFinset U hU) (ofFinset V hV) = addOp (ofFinset V hV) (ofFinset U hU)
    rw [addOp_ofFinset, addOp_ofFinset]
    exact ext (by simp [Finset.union_comm])
  add_self := fun ⟨_, U, hU, rfl⟩ ↦ by
    change addOp (ofFinset U hU) (ofFinset U hU) = ofFinset U hU
    rw [addOp_ofFinset]
    exact ext (by simp)
  mul_assoc := fun ⟨_, U, hU, rfl⟩ ⟨_, V, hV, rfl⟩ ⟨_, W, hW, rfl⟩ ↦ by
    change mulOp (mulOp (ofFinset U hU) (ofFinset V hV)) (ofFinset W hW) =
      mulOp (ofFinset U hU) (mulOp (ofFinset V hV) (ofFinset W hW))
    rw [mulOp_ofFinset, mulOp_ofFinset, mulOp_ofFinset, mulOp_ofFinset]
    exact ext (by simp [mulCommFinset_assoc])
  left_distrib := fun ⟨_, U, hU, rfl⟩ ⟨_, V, hV, rfl⟩ ⟨_, W, hW, rfl⟩ ↦ by
    change mulOp (ofFinset U hU) (addOp (ofFinset V hV) (ofFinset W hW)) =
      addOp (mulOp (ofFinset U hU) (ofFinset V hV)) (mulOp (ofFinset U hU) (ofFinset W hW))
    rw [addOp_ofFinset, mulOp_ofFinset, mulOp_ofFinset, mulOp_ofFinset, addOp_ofFinset]
    exact ext (by simp [mulCommFinset_union_right])
  right_distrib := fun ⟨_, U, hU, rfl⟩ ⟨_, V, hV, rfl⟩ ⟨_, W, hW, rfl⟩ ↦ by
    change mulOp (addOp (ofFinset U hU) (ofFinset V hV)) (ofFinset W hW) =
      addOp (mulOp (ofFinset U hU) (ofFinset W hW)) (mulOp (ofFinset V hV) (ofFinset W hW))
    rw [addOp_ofFinset, mulOp_ofFinset, mulOp_ofFinset, mulOp_ofFinset, addOp_ofFinset]
    exact ext (by simp [mulCommFinset_union_left])

/-- `CommSemigroup` instance on `FreeMaxPlusSemiring n`. -/
noncomputable instance instCommSemigroup (n : ℕ) : CommSemigroup (FreeMaxPlusSemiring n) where
  toSemigroup := (instAddIdempSemiring n).toSemigroup
  mul_comm := fun ⟨_, U, hU, rfl⟩ ⟨_, V, hV, rfl⟩ ↦ by
    change mulOp (ofFinset U hU) (ofFinset V hV) = mulOp (ofFinset V hV) (ofFinset U hU)
    rw [mulOp_ofFinset, mulOp_ofFinset]
    exact ext (by simp [mulCommFinset_comm])

/-- Addition of `ofFinset` elements in `FreeMaxPlusSemiring n` takes the union of generating
sets. -/
@[simp, grind =] theorem ofFinset_add {n : ℕ} (U V : Finset (CommWord (Fin n)))
    (hU : U.Nonempty) (hV : V.Nonempty) :
    ofFinset U hU + ofFinset V hV = ofFinset (U ∪ V) (hU.mono Finset.subset_union_left) :=
  addOp_ofFinset U V hU hV

/-- Multiplication of `ofFinset` elements in `FreeMaxPlusSemiring n` takes the setwise product of
generating sets. -/
@[simp, grind =] theorem ofFinset_mul {n : ℕ} (U V : Finset (CommWord (Fin n)))
    (hU : U.Nonempty) (hV : V.Nonempty) :
    ofFinset U hU * ofFinset V hV =
      ofFinset (mulCommFinset U V) (mulCommFinset_nonempty hU hV) :=
  mulOp_ofFinset U V hU hV

end FreeMaxPlusSemiring

private lemma equationalCongruence_varM_iff {n : ℕ} (t₁ t₂ : addIdempSemiring.Term (Fin n)) :
    equationalCongruence (varM : AiClass) (Fin n) t₁ t₂ ↔
      SatisfiesEquation MaxPlusNat t₁ t₂ := by
  rw [equationalCongruence_rel]
  refine ⟨fun h ↦ h (AddIdempSemiring.bundled MaxPlusNat) bundled_maxPlusNat_mem_varM,
    fun h A hA ↦ ?_⟩
  rw [varM_def, coe_aiVarietyOf, AddIdempSemiring.mem_variety_iff] at hA
  exact hA ⟨n, t₁, t₂⟩ h

/-- Canonical `addIdempSemiring`-isomorphism between `FreeMaxPlusSemiring n` and the `n`-generated
relatively free algebra `FreeAlgebra (varM : AiClass) (Fin n)`. -/
noncomputable def freeMaxPlusSemiringEquiv (n : ℕ) :
    FreeMaxPlusSemiring n ≃[addIdempSemiring] FreeAlgebra (varM : AiClass) (Fin n) :=
  let c := equationalCongruence (varM : AiClass) (Fin n)
  let toFreeMax : addIdempSemiring.Term (Fin n) → FreeMaxPlusSemiring n :=
    fun t ↦ FreeMaxPlusSemiring.ofFinset (commWordSupport t) (commWordSupport_nonempty t)
  have hiff : ∀ t₁ t₂ : addIdempSemiring.Term (Fin n),
      c t₁ t₂ ↔ toFreeMax t₁ = toFreeMax t₂ := by
    intro t₁ t₂
    rw [equationalCongruence_varM_iff, satisfies_maxPlusNat_iff_convexWordClosure_eq]
    exact ⟨fun h ↦ FreeMaxPlusSemiring.ext h, fun h ↦ congrArg Subtype.val h⟩
  let toHom : addIdempSemiring.Term (Fin n) →[addIdempSemiring] FreeMaxPlusSemiring n :=
    { toFun := toFreeMax
      map_fun' := by
        intro _ f ts; cases f
        · change toFreeMax (AddIdempSemiring.addTerm (ts 0) (ts 1)) =
            toFreeMax (ts 0) + toFreeMax (ts 1)
          rw [FreeMaxPlusSemiring.ofFinset_add]
          exact FreeMaxPlusSemiring.ext (by simp [toFreeMax])
        · change toFreeMax (AddIdempSemiring.mulTerm (ts 0) (ts 1)) =
            toFreeMax (ts 0) * toFreeMax (ts 1)
          rw [FreeMaxPlusSemiring.ofFinset_mul]
          apply FreeMaxPlusSemiring.ext
          dsimp only [toFreeMax, FreeMaxPlusSemiring.coe_ofFinset]
          rw [commWordSupport_mulTerm_eq_mulCommFinset]
      map_rel' := by intro _ r _; exact r.elim }
  have hle : c ≤ Congruence.ker toHom := by intro t₁ t₂ ht; exact (hiff t₁ t₂).mp ht
  let ψ : FreeAlgebra (varM : AiClass) (Fin n) →[addIdempSemiring] FreeMaxPlusSemiring n :=
    c.lift toHom hle
  have hbij : Function.Bijective ψ := by
    refine ⟨(c.injective_lift_iff hle).mpr (Congruence.ext hiff), ?_⟩
    rintro ⟨_, U, hU, rfl⟩
    refine ⟨FreeAlgebra.quotMk (varM : AiClass) (Fin n) (commWordFinsetToTerm U hU), ?_⟩
    change toFreeMax (commWordFinsetToTerm U hU) = FreeMaxPlusSemiring.ofFinset U hU
    apply FreeMaxPlusSemiring.ext
    dsimp only [toFreeMax, FreeMaxPlusSemiring.coe_ofFinset]
    rw [commWordSupport_commWordFinsetToTerm]
  (⟨_root_.Equiv.ofBijective ψ hbij, ψ.map_fun', fun r _ ↦ r.elim⟩ :
    FreeAlgebra (varM : AiClass) (Fin n) ≃[addIdempSemiring] FreeMaxPlusSemiring n).symm

/-- Inverse of `freeMaxPlusSemiringEquiv n` sends `quotMk _ _ t` to
`ofFinset (commWordSupport t) _`. -/
@[simp, grind =] theorem freeMaxPlusSemiringEquiv_symm_quotMk (n : ℕ)
    (t : addIdempSemiring.Term (Fin n)) :
    (freeMaxPlusSemiringEquiv n).symm (FreeAlgebra.quotMk (varM : AiClass) (Fin n) t) =
      FreeMaxPlusSemiring.ofFinset (commWordSupport t) (commWordSupport_nonempty t) := rfl

/-- `freeMaxPlusSemiringEquiv n` sends `gen i` to the `i`-th free generator `FreeAlgebra.iot`. -/
@[simp, grind =] theorem freeMaxPlusSemiringEquiv_gen (n : ℕ) (i : Fin n) :
    freeMaxPlusSemiringEquiv n (FreeMaxPlusSemiring.gen i) =
      FreeAlgebra.iot (varM : AiClass) (Fin n) i := by
  have h : FreeMaxPlusSemiring.gen i =
      (freeMaxPlusSemiringEquiv n).symm (FreeAlgebra.iot (varM : AiClass) (Fin n) i) := by
    change FreeMaxPlusSemiring.gen i = (freeMaxPlusSemiringEquiv n).symm
      (FreeAlgebra.quotMk (varM : AiClass) (Fin n) (.var i))
    rw [freeMaxPlusSemiringEquiv_symm_quotMk]
    exact FreeMaxPlusSemiring.ext (by simp)
  rw [h]
  exact (freeMaxPlusSemiringEquiv n).toEquiv.apply_symm_apply _

private lemma powPos_add {M : Type*} [Semigroup M] (x : M) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    powPos x (a + b) = powPos x a * powPos x b := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hb) with ⟨d, rfl⟩
  induction d with
  | zero => simp [powPos_succ x ha]
  | succ d ih =>
    have hd1 : 1 ≤ d + 1 := Nat.succ_pos d
    rw [show a + (d + 1 + 1) = (a + (d + 1)) + 1 by omega, powPos_succ x (by omega), ih hd1,
      powPos_succ x hd1, mul_assoc]

private lemma eval_powPos_val {S : Type*} [Semigroup S] [IsCommMul S] (x : S)
    {n : ℕ} {v : Fin n → MaxPlusNat} (hv : ∀ i : Fin n, 1 ≤ (v i).val)
    (w : CommWord (Fin n)) :
    1 ≤ (w.eval v).val ∧ w.eval (fun j ↦ powPos x (v j).val) = powPos x (w.eval v).val := by
  induction w using CommWord.recOnMul with
  | of j => simp [hv j]
  | mul w₁ w₂ ih₁ ih₂ =>
    refine ⟨by rw [CommWord.eval_mul, MaxPlusNat.val_mul]; omega, ?_⟩
    rw [CommWord.eval_mul, CommWord.eval_mul, MaxPlusNat.val_mul, ih₁.2, ih₂.2,
      powPos_add x ih₁.1 ih₂.1]

private lemma powPos_natLE_of_le {S : Type*} [AddIdempSemiring S]
    (hA : ∀ a b : S, a * b + a = a * b) (x : S) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    AddIdempSemiring.natLE (powPos x a) (powPos x b) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact AddIdempSemiring.natLE_refl _
  · rw [show b = a + (b - a) from (Nat.add_sub_of_le hab).symm, powPos_add x ha (by omega),
      AddIdempSemiring.natLE_iff, add_comm]
    exact hA _ _

private lemma mem_commAiAxioms_of_mem_varA {B : Bundled.{0} addIdempSemiring.Structure}
    (hBA : B ∈ varA) :
    B ∈ modelsFinEquations.{0, 0, 0} (commAiAxioms : Set addIdempSemiring.FinEquation) := by
  rw [AiVariety.mem_iff, varA_def, coe_aiVarietyModels, sigmaA_def, mem_modelsFinEquations_iff]
    at hBA
  rw [mem_modelsFinEquations_iff]
  exact fun e he ↦ hBA e (Finset.mem_coe.mpr
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_coe.mp he))))

private lemma satisfies_absorb_of_mem_varA {B : Bundled.{0} addIdempSemiring.Structure}
    (hBA : B ∈ varA) {n : ℕ} {t₁ t₂ : addIdempSemiring.Term (Fin n)}
    (heq : SatisfiesEquation B t₁ t₂) :
    (∀ w ∈ commWordSupport t₂, SatisfiesEquation B t₁ (AddIdempSemiring.addTerm t₁ w.toTerm)) ∧
    (∀ w ∈ commWordSupport t₁, SatisfiesEquation B t₂ (AddIdempSemiring.addTerm t₂ w.toTerm)) := by
  rcases models_commAiAxioms_iff.mp (mem_commAiAxioms_of_mem_varA hBA) with
    ⟨inst1, inst2, hstr, hsemi⟩
  rcases B with ⟨β, str⟩
  dsimp only at inst1 inst2 hstr hsemi; subst hstr
  let _ := inst1
  let _ := isCommMul_of_toSemigroup_eq inst1 inst2 hsemi
  let _ := AddIdempSemiring.toStructure (S := β)
  let _ := AddIdempSemiring.instCompatibleToStructure (S := β)
  exact (satisfiesEquation_iff_forall_commWordSupport_absorb t₁ t₂).mp heq

/-- Every proper subvariety `V < varM` satisfies `x^s ≈ x^(s + 1)` for some `s ≥ 1`. -/
theorem exists_powerStabEq_of_lt_varM {V : AiVariety} (hV : V < varM) :
    ∃ s : ℕ, 1 ≤ s ∧ V ≤ aiVarietyModels {powerStabEq s} := by
  have hnot : ¬ (varM ≤ V) := not_le_of_gt hV
  rw [varM_def, aiVarietyOf_le_iff_bundled_mem, AiVariety.mem_iff,
    isEquationalVariety_iff_eq_modelsFinEquations_finEquationalTheory.mp V.isEquationalVariety,
    mem_modelsFinEquations_iff] at hnot
  push Not at hnot
  obtain ⟨⟨n, t₁, t₂⟩, heV, hnotN⟩ := hnot
  change ¬ SatisfiesEquation MaxPlusNat t₁ t₂ at hnotN
  rw [satisfiesEquation_iff_forall_commWordSupport_absorb] at hnotN
  have hex_abs : ∃ (u : addIdempSemiring.Term (Fin n)) (q : CommWord (Fin n)),
      (∀ B ∈ V, SatisfiesEquation B u (AddIdempSemiring.addTerm u q.toTerm)) ∧
      ¬ SatisfiesEquation MaxPlusNat u (AddIdempSemiring.addTerm u q.toTerm) := by
    by_cases h1 : ∀ w ∈ commWordSupport t₂,
        SatisfiesEquation MaxPlusNat t₁ (AddIdempSemiring.addTerm t₁ w.toTerm)
    · have h2 : ¬ ∀ w ∈ commWordSupport t₁,
          SatisfiesEquation MaxPlusNat t₂ (AddIdempSemiring.addTerm t₂ w.toTerm) :=
        fun h2 ↦ hnotN ⟨h1, h2⟩
      push Not at h2
      obtain ⟨q, hq, hqnot⟩ := h2
      exact ⟨t₂, q, fun B hBV ↦
        (satisfies_absorb_of_mem_varA (varM_le_varA (hV.le hBV)) (heV B hBV)).2 q hq, hqnot⟩
    · push Not at h1
      obtain ⟨q, hq, hqnot⟩ := h1
      exact ⟨t₁, q, fun B hBV ↦
        (satisfies_absorb_of_mem_varA (varM_le_varA (hV.le hBV)) (heV B hBV)).1 q hq, hqnot⟩
  obtain ⟨u, q, huV, huNotN⟩ := hex_abs
  obtain ⟨v, hv_pos, hv_lt⟩ := exists_gt_eval_not_satisfies_maxPlusNat huNotN 0
  have hv1 : ∀ i : Fin n, 1 ≤ (v i).val := fun i ↦ hv_pos i
  let s : ℕ := (u.realize v).val
  let t : ℕ := (q.eval v).val
  obtain ⟨w_max, hw_max, hsup_eq⟩ := Finset.exists_mem_eq_sup' (commWordSupport_nonempty u)
    (fun w ↦ (w.eval v).val)
  have hs_eq_max : s = (w_max.eval v).val := by
    dsimp [s]
    rw [realize_eq_finsetSum_commWordSupport, MaxPlusNat.val_finsetSum, hsup_eq]
  have hs1 : 1 ≤ s := hs_eq_max ▸ (eval_powPos_val (⟨1⟩ : MaxPlusNat) hv1 w_max).1
  refine ⟨s, hs1, fun B hBV ↦ ?_⟩
  rw [coe_aiVarietyModels, mem_modelsFinEquations_iff]
  rintro _ rfl
  have hBA : B ∈ varA := varM_le_varA (hV.le hBV)
  have hA_eq : SatisfiesEquation B eqA.2.1 eqA.2.2 := by
    rw [AiVariety.mem_iff, varA_def, coe_aiVarietyModels, mem_modelsFinEquations_iff] at hBA
    exact hBA eqA (by simp [sigmaA_def])
  rcases models_commAiAxioms_iff.mp (mem_commAiAxioms_of_mem_varA hBA) with
    ⟨inst1, inst2, hstr, hsemi⟩
  rcases B with ⟨β, str⟩
  dsimp only at inst1 inst2 hstr hsemi hA_eq; subst hstr
  let _ := inst1
  let _ := isCommMul_of_toSemigroup_eq inst1 inst2 hsemi
  let _ := AddIdempSemiring.toStructure (S := β)
  let _ := AddIdempSemiring.instCompatibleToStructure (S := β)
  have hA' : ∀ a b : β, a * b + a = a * b := (satisfiesEquation_eqA_iff (S := β)).mp hA_eq
  change SatisfiesEquation β (powerStabEq s).2.1 (powerStabEq s).2.2
  rw [satisfiesEquation_powerStabEq_iff]
  intro x
  let vB : Fin n → β := fun j ↦ powPos x (v j).val
  have hu_val : u.realize vB = powPos x s := by
    rw [realize_eq_finsetSum_commWordSupport]
    refine AddIdempSemiring.natLE_antisymm
      ((AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun w hw ↦ ?_) ?_
    · obtain ⟨hw1, hweq⟩ := eval_powPos_val x hv1 w
      rw [hweq]
      refine powPos_natLE_of_le hA' x hw1 ?_
      dsimp [s]
      rw [realize_eq_finsetSum_commWordSupport, MaxPlusNat.val_finsetSum]
      exact Finset.le_sup' (fun w' ↦ (w'.eval v).val) hw
    · have hmax_eq : w_max.eval vB = powPos x s := by
        rw [(eval_powPos_val x hv1 w_max).2, ← hs_eq_max]
      rw [← hmax_eq]
      exact AddIdempSemiring.natLE_finsetSum (commWordSupport_nonempty u) (CommWord.eval vB) hw_max
  have hq_val : q.eval vB = powPos x t := (eval_powPos_val x hv1 q).2
  have hsat_x := huV _ hBV vB
  change u.realize vB = (AddIdempSemiring.addTerm u q.toTerm).realize vB at hsat_x
  rw [AddIdempSemiring.realize_addTerm, CommWord.realize_toTerm, hu_val, hq_val] at hsat_x
  have hts : AddIdempSemiring.natLE (powPos x t) (powPos x s) :=
    AddIdempSemiring.natLE_iff.mpr (by rw [add_comm]; exact hsat_x.symm)
  have hs_s1 : AddIdempSemiring.natLE (powPos x s) (powPos x (s + 1)) :=
    powPos_natLE_of_le hA' x hs1 (Nat.le_succ s)
  have hs1_t : AddIdempSemiring.natLE (powPos x (s + 1)) (powPos x t) :=
    powPos_natLE_of_le hA' x (by omega) hv_lt
  exact AddIdempSemiring.natLE_antisymm hs_s1 (AddIdempSemiring.natLE_trans hs1_t hts)

/-- Every proper subvariety `V < varM` is contained in `varP s` for some `s ≥ 1`. -/
theorem le_varP_of_lt_varM {V : AiVariety} (hV : V < varM) :
    ∃ s : ℕ, 1 ≤ s ∧ V ≤ varP s := by
  obtain ⟨s, hs1, hVs⟩ := exists_powerStabEq_of_lt_varM hV
  exact ⟨s, hs1, le_inf hV.le hVs⟩

private lemma powPos_eq_of_stab {S : Type*} [Semigroup S] {s : ℕ} (hs : 1 ≤ s)
    (hstab : ∀ x : S, powPos x s = powPos x (s + 1)) (x : S) (m : ℕ) :
    powPos x m = powPos x (min m s) := by
  by_cases hms : m ≤ s
  · rw [Nat.min_eq_left hms]
  · rw [Nat.min_eq_right (by omega)]
    have hge : ∀ d : ℕ, powPos x (s + d) = powPos x s := fun d ↦ by
      induction d with
      | zero => simp
      | succ d ih =>
        rw [show s + (d + 1) = (s + d) + 1 by omega, powPos_succ x (by omega), ih,
          ← powPos_succ x hs, ← hstab x]
    rw [show m = s + (m - s) from (Nat.add_sub_of_le (by omega)).symm, hge]

private lemma coe_pow_withOne_eq_powPos {S : Type*} [CommSemigroup S] (x : S) {m : ℕ}
    (hm : 1 ≤ m) :
    (x : WithOne S) ^ m = ((powPos x m : S) : WithOne S) := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm) with ⟨d, rfl⟩
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [Nat.succ_eq_add_one] at ih ⊢
    rw [pow_succ, powPos_succ x (Nat.succ_pos d), WithOne.coe_mul, ih (Nat.succ_pos d)]

private lemma multiset_prod_map_eq_fintype_prod {α M : Type*} [Fintype α] [DecidableEq α]
    [CommMonoid M] (m : Multiset α) (f : α → M) :
    (m.map f).prod = ∏ a : α, f a ^ m.count a := by
  induction m using Multiset.induction with
  | empty => simp
  | @cons x s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x),
      ← mul_assoc, ← pow_succ', mul_comm (f x ^ _)]
    have h1 : (x ::ₘ s).count x = s.count x + 1 := Multiset.count_cons_self x s
    rw [← Finset.mul_prod_erase Finset.univ (fun a ↦ f a ^ (x ::ₘ s).count a) (Finset.mem_univ x),
      h1, mul_comm (f x ^ _)]
    refine congrArg (· * f x ^ (s.count x + 1)) (Finset.prod_congr rfl fun a ha ↦ ?_)
    rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase ha)]

private lemma count_sum_replicate {d s : ℕ} (c : Fin d → Fin (s + 1)) (j : Fin d) :
    ((Finset.univ : Finset (Fin d)).sum (fun i ↦ Multiset.replicate (c i).1 i)).count j =
      (c j).1 := by
  simp [Multiset.count_sum', Multiset.count_replicate]

private def wordOfCounts {d s : ℕ} (c : Fin d → Fin (s + 1)) (hc : ∃ j, 0 < (c j).1) :
    CommWord (Fin d) :=
  ⟨(Finset.univ : Finset (Fin d)).sum (fun i ↦ Multiset.replicate (c i).1 i), by
    obtain ⟨j, hj⟩ := hc
    intro h0
    have hcj := count_sum_replicate c j
    rw [h0] at hcj
    change 0 = (c j).1 at hcj
    omega⟩

private def capCommWord {n : ℕ} (s : ℕ) (hs : 1 ≤ s) (w : CommWord (Fin n)) : CommWord (Fin n) :=
  wordOfCounts (fun j ↦ ⟨min (w.count j) s, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩)
    (by
      obtain ⟨j, hj⟩ := w.content_nonempty
      have := CommWord.mem_content_iff_count_pos.mp hj
      exact ⟨j, by dsimp; omega⟩)

private lemma eval_capCommWord_eq {n s : ℕ} (hs : 1 ≤ s) {R : Type*} [Semigroup R] [IsCommMul R]
    (hstab : ∀ x : R, powPos x s = powPos x (s + 1)) (w : CommWord (Fin n)) (v : Fin n → R) :
    (capCommWord s hs w).eval v = w.eval v := by
  let _ : CommSemigroup R := CommWord.commSemigroupOfIsCommMul
  apply WithOne.coe_injective
  rw [CommWord.eval_def, CommWord.eval_def, WithOne.coe_unone, WithOne.coe_unone,
    multiset_prod_map_eq_fintype_prod, multiset_prod_map_eq_fintype_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hcnt : (capCommWord s hs w).count j = min (w.count j) s := count_sum_replicate _ j
  change (v j : WithOne R) ^ (capCommWord s hs w).count j = (v j : WithOne R) ^ w.count j
  rw [hcnt]
  rcases Nat.eq_zero_or_pos (w.count j) with h0 | hpos
  · simp [h0]
  · rw [coe_pow_withOne_eq_powPos (v j) (by omega), coe_pow_withOne_eq_powPos (v j) hpos,
      ← powPos_eq_of_stab hs hstab (v j) (w.count j)]

private lemma realize_commWordFinsetToTerm {α S : Type*} [LinearOrder α] [AddIdempSemiring S]
    [IsCommMul S] (U : Finset (CommWord α)) (hU : U.Nonempty) (v : α → S) :
    (commWordFinsetToTerm U hU).realize v =
      AddIdempSemiring.finsetSum U hU (CommWord.eval v) := by
  rw [realize_eq_finsetSum_commWordSupport]
  exact AddIdempSemiring.finsetSum_congr _ _ (commWordSupport_commWordFinsetToTerm U hU)
    fun _ _ ↦ rfl

private lemma realize_capCommWord_finset {n s : ℕ} (hs : 1 ≤ s) {R : Type*} [AddIdempSemiring R]
    [IsCommMul R] (hstab : ∀ x : R, powPos x s = powPos x (s + 1))
    (u : addIdempSemiring.Term (Fin n)) (v : Fin n → R) :
    u.realize v = (commWordFinsetToTerm ((commWordSupport u).image (capCommWord s hs))
      ((commWordSupport_nonempty u).image _)).realize v := by
  rw [realize_eq_finsetSum_commWordSupport, realize_commWordFinsetToTerm]
  refine AddIdempSemiring.natLE_antisymm
    ((AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun w hw ↦ ?_)
    ((AddIdempSemiring.finsetSum_natLE_iff _ _).mpr fun w' hw' ↦ ?_)
  · rw [← eval_capCommWord_eq hs hstab w v]
    exact AddIdempSemiring.natLE_finsetSum _ _ (Finset.mem_image_of_mem _ hw)
  · rcases Finset.mem_image.mp hw' with ⟨w, hw, rfl⟩
    rw [eval_capCommWord_eq hs hstab w v]
    exact AddIdempSemiring.natLE_finsetSum _ _ hw

private def cappedWordsFinset (n s : ℕ) : Finset (CommWord (Fin n)) :=
  (Finset.univ.filter fun c : Fin n → Fin (s + 1) ↦ ∃ j : Fin n, 0 < (c j).1).attach.image
    fun c ↦ wordOfCounts c.1 (by have h := c.2; rw [Finset.mem_filter] at h; exact h.2)

private lemma capCommWord_mem_cappedWordsFinset {n s : ℕ} (hs : 1 ≤ s) (w : CommWord (Fin n)) :
    capCommWord s hs w ∈ cappedWordsFinset n s := by
  let c : Fin n → Fin (s + 1) :=
    fun j ↦ ⟨min (w.count j) s, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
  have hc : c ∈ Finset.univ.filter fun c : Fin n → Fin (s + 1) ↦ ∃ j : Fin n, 0 < (c j).1 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      obtain ⟨j, hj⟩ := w.content_nonempty
      have := CommWord.mem_content_iff_count_pos.mp hj
      exact ⟨j, by dsimp [c]; omega⟩⟩
  exact Finset.mem_image.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _, rfl⟩

private lemma closure_empty_addIdempSemiring {A : Type*} [addIdempSemiring.Structure A] :
    Substructure.closure addIdempSemiring (∅ : Set A) =
      ⟨∅, fun f xs hxs ↦ by cases f <;> exact (hxs 0).elim⟩ :=
  le_antisymm (Substructure.closure_le.mpr (Set.empty_subset _)) fun _ hx ↦ hx.elim

/-- Every proper subvariety `V < varM` is locally finite. -/
theorem isLocallyFiniteClass_of_lt_varM {V : AiVariety} (hV : V < varM) :
    IsLocallyFiniteClass (V : AiClass) := by
  obtain ⟨s, hs1, hVs⟩ := exists_powerStabEq_of_lt_varM hV
  intro A hAV S₀ hS₀fin
  rcases S₀.eq_empty_or_nonempty with rfl | hS₀ne
  · rw [closure_empty_addIdempSemiring]; exact Set.finite_empty
  · classical
    have hcomm := mem_commAiAxioms_of_mem_varA (varM_le_varA (hV.le hAV))
    have hstab_eq : SatisfiesEquation A (powerStabEq s).2.1 (powerStabEq s).2.2 :=
      (mem_modelsFinEquations_iff.mp (hVs hAV)) _ (Set.mem_singleton _)
    rcases models_commAiAxioms_iff.mp hcomm with ⟨inst1, inst2, hstr, hsemi⟩
    rcases A with ⟨α, str⟩
    dsimp only at inst1 inst2 hstr hsemi hstab_eq S₀ hS₀fin hS₀ne ⊢; subst hstr
    let _ := inst1
    let _ := isCommMul_of_toSemigroup_eq inst1 inst2 hsemi
    let _ := AddIdempSemiring.toStructure (S := α)
    let _ := AddIdempSemiring.instCompatibleToStructure (S := α)
    have hstab : ∀ x : α, powPos x s = powPos x (s + 1) :=
      (satisfiesEquation_powerStabEq_iff s).mp hstab_eq
    let F₀ : Finset α := hS₀fin.toFinset
    let n : ℕ := F₀.card
    let eF : Fin n ≃ F₀ := F₀.equivFin.symm
    let g : Fin n → α := fun i ↦ (eF i).1
    have hrange_g : Set.range g = S₀ := by
      ext x
      simp only [g, Set.mem_range]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ hS₀fin.mem_toFinset.mp (eF i).2,
        fun hx ↦ ⟨eF.symm ⟨x, hS₀fin.mem_toFinset.mpr hx⟩, by simp⟩⟩
    rw [← hrange_g]
    let CS : Finset (Finset (CommWord (Fin n))) :=
      (cappedWordsFinset n s).powerset.filter Finset.Nonempty
    refine (Set.finite_range (fun U : CS ↦
        (commWordFinsetToTerm U.1 (Finset.mem_filter.mp U.2).2).realize g)).subset fun x hx ↦ ?_
    obtain ⟨t, rfl⟩ := (Substructure.mem_closure_range_iff_exists_term_realize g).mp hx
    let U := (commWordSupport t).image (capCommWord s hs1)
    have hU : U ∈ CS := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun w hw ↦ by
      rcases Finset.mem_image.mp hw with ⟨w₀, _, rfl⟩
      exact capCommWord_mem_cappedWordsFinset hs1 w₀, (commWordSupport_nonempty t).image _⟩
    exact ⟨⟨U, hU⟩, (realize_capCommWord_finset hs1 hstab t g).symm⟩

/-- The max-plus variety `varM` is not locally finite. -/
theorem not_isLocallyFiniteClass_varM : ¬ IsLocallyFiniteClass (varM : AiClass) := by
  intro hlf
  have hfin := hlf (AddIdempSemiring.bundled MaxPlusNat) bundled_maxPlusNat_mem_varM
    {(⟨1⟩ : MaxPlusNat)} (Set.finite_singleton _)
  let C : addIdempSemiring.Substructure MaxPlusNat :=
    Substructure.closure addIdempSemiring ({(⟨1⟩ : MaxPlusNat)} : Set MaxPlusNat)
  have hmem : ∀ m : ℕ, (⟨m + 1⟩ : MaxPlusNat) ∈ C := by
    intro m
    induction m with
    | zero => exact Substructure.subset_closure (Set.mem_singleton _)
    | succ m ih =>
      exact C.fun_mem addIdempMulFunc ![⟨m + 1⟩, ⟨1⟩] fun i ↦ by
        fin_cases i <;> [exact ih; exact Substructure.subset_closure (Set.mem_singleton _)]
  have hinj : Function.Injective (fun m : ℕ ↦ (⟨m + 1⟩ : MaxPlusNat)) := fun a b h ↦ by
    have h' : a + 1 = b + 1 := congrArg MaxPlusNat.val h
    omega
  exact Set.infinite_range_of_injective hinj
    (hfin.subset (by rintro _ ⟨m, rfl⟩; exact hmem m))

private lemma isLocallyFiniteClass_aiVarietyOf_finite (S : Type) [AddIdempSemiring S] [Finite S] :
    IsLocallyFiniteClass (aiVarietyOf S : AiClass) := by
  intro A hAS S₀ hS₀fin
  rcases S₀.eq_empty_or_nonempty with rfl | hS₀ne
  · rw [closure_empty_addIdempSemiring]; exact Set.finite_empty
  · classical
    let F₀ : Finset A := hS₀fin.toFinset
    let n : ℕ := F₀.card
    let eF : Fin n ≃ F₀ := F₀.equivFin.symm
    let g : Fin n → A := fun i ↦ (eF i).1
    have hrange_g : Set.range g = S₀ := by
      ext x
      simp only [g, Set.mem_range]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ hS₀fin.mem_toFinset.mp (eF i).2,
        fun hx ↦ ⟨eF.symm ⟨x, hS₀fin.mem_toFinset.mpr hx⟩, by simp⟩⟩
    rw [← hrange_g]
    let evalInS : addIdempSemiring.Term (Fin n) → ((Fin n → S) → S) := fun t v ↦ t.realize v
    have _ : Finite (Set.range evalInS) := Subtype.finite
    choose rep hrep using fun F : Set.range evalInS ↦ F.2
    refine (Set.finite_range (fun F : Set.range evalInS ↦ (rep F).realize g)).subset fun x hx ↦ ?_
    obtain ⟨t, rfl⟩ := (Substructure.mem_closure_range_iff_exists_term_realize g).mp hx
    let Ft : Set.range evalInS := ⟨evalInS t, ⟨t, rfl⟩⟩
    exact ⟨Ft, (mem_aiVarietyOf_iff.mp hAS) ⟨n, rep Ft, t⟩ (fun v ↦ congrFun (hrep Ft) v) g⟩

/-- The max-plus variety `varM` is not generated by any finite `AddIdempSemiring`. -/
theorem not_exists_finite_generator_varM :
    ¬ ∃ (S : Type) (_ : AddIdempSemiring S) (_ : Finite S), aiVarietyOf S = varM := by
  rintro ⟨S, _, _, hEq⟩
  exact not_isLocallyFiniteClass_varM (hEq ▸ isLocallyFiniteClass_aiVarietyOf_finite S)

end FreeMaxPlusAndLocalFiniteness

end Papers.arxiv_2609_25843
