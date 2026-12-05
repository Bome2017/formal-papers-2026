module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Alvarez Cruz, E. A. Alvarez Gutierrez,
   "A generalized monoid of infinite words: asymptotic prefix-suffix quotients and algebraic
   structure", arXiv:2608.20444v1, https://arxiv.org/abs/2608.20444. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Papers.arxiv_2608_20444.AlgebraicStructure

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Unary Submonoid, Idempotents, and Cancellation (`arXiv:2608.20444v1`)

This module develops the structure of the unary submonoid of `GeneralizedWordMonoid α` over an
alphabet `α` (`arXiv:2608.20444v1`) under standard Lean axioms: moderate natural-number length
nets and their asymptotic congruence quotient, the isomorphism between the unary submonoid and
the multiplicative quotient of moderate length nets, Green's relations in the unary submonoid and
the unique superlogarithmic absorbing class, the complete characterization of unary idempotents,
and failure of left and right cancellation in `GeneralizedWordMonoid α`.

## Main declarations

* `Papers.«arxiv-2608.20444».IsModerateNatNet`, `Papers.«arxiv-2608.20444».ModerateNatNet`,
  `Papers.«arxiv-2608.20444».AsymptoticNatEquiv`,
  `Papers.«arxiv-2608.20444».ModerateNatQuotient`: moderate natural-number length nets, their
  asymptotic equivalence relation, and the resulting additive quotient monoid.
* `Papers.«arxiv-2608.20444».unaryModerateNet`, `Papers.«arxiv-2608.20444».unarySubmonoid`,
  `Papers.«arxiv-2608.20444».unarySubmonoid_eq_top`,
  `Papers.«arxiv-2608.20444».unarySubmonoidMulEquiv`: unary moderate word nets, the commutative
  unary submonoid `U_a ⊆ GeneralizedWordMonoid α`, equality with `⊤` over one-letter alphabets,
  and multiplicative isomorphism with `Multiplicative ModerateNatQuotient`.
* `Papers.«arxiv-2608.20444».greenL_eq_greenR_unarySubmonoid`,
  `Papers.«arxiv-2608.20444».greenL_eq_greenJ_unarySubmonoid`,
  `Papers.«arxiv-2608.20444».greenL_unaryModerateNet_iff_of_eventually_eq`,
  `Papers.«arxiv-2608.20444».superlogUnaryElem`,
  `Papers.«arxiv-2608.20444».unaryModerateNet_eq_superlogUnaryElem_of_tendsto`,
  `Papers.«arxiv-2608.20444».greenL_superlogUnaryElem_iff`: coincidence of Green's `ℒ`, `ℛ`, and
  `𝒥` relations in `U_a`, singleton classes of eventually constant powers, and the absorbing
  superlogarithmic class `[a^{⌊ε⁻¹⌋₊}]`.
* `Papers.«arxiv-2608.20444».mkGeneralizedWord_unaryModerateNet_eq_one_of_eventually_zero`,
  `Papers.«arxiv-2608.20444».isIdempotentElem_unaryModerateNet_iff_forall_mul_logb_le`,
  `Papers.«arxiv-2608.20444».isIdempotentElem_unaryModerateNet_iff_tendsto`,
  `Papers.«arxiv-2608.20444».isIdempotentElem_unaryModerateNet_of_rpow_le`,
  `Papers.«arxiv-2608.20444».not_isIdempotentElem_unaryModerateNet_of_isBigO_logb`,
  `Papers.«arxiv-2608.20444».not_isIdempotentElem_unaryModerateNet_of_eventually_le`: complete
  characterization of unary idempotents by superlogarithmic length growth.
* `Papers.«arxiv-2608.20444».exists_mul_left_eq_and_ne`,
  `Papers.«arxiv-2608.20444».exists_mul_right_eq_and_ne`: failure of left and right cancellation
  in `GeneralizedWordMonoid α` over any nonempty alphabet.

## Source correspondence

* `\label{prop:unary_submonoid}` — `IsModerateNatNet`, `ModerateNatNet`, `AsymptoticNatEquiv`,
  `ModerateNatQuotient`, `unaryModerateNet`, `unarySubmonoid`, `unarySubmonoid_eq_top`,
  `unarySubmonoidMulEquiv`.
* `\label{prop:green_unary}` — `greenL_eq_greenR_unarySubmonoid`,
  `greenL_eq_greenJ_unarySubmonoid`, `greenL_one_iff_unarySubmonoid`,
  `mkGeneralizedWord_unaryModerateNet_eq_iota_of_eventually_eq`,
  `greenL_unaryModerateNet_iff_of_eventually_eq`, `superlogUnaryElem`,
  `unaryModerateNet_eq_superlogUnaryElem_of_tendsto`, `superlogUnaryElem_mul`,
  `mul_superlogUnaryElem`, `greenL_superlogUnaryElem_iff`.
* `\label{prop:unary_idempotents}` — `mkGeneralizedWord_unaryModerateNet_eq_one_of_eventually_zero`,
  `isIdempotentElem_unaryModerateNet_iff_forall_mul_logb_le`,
  `isIdempotentElem_unaryModerateNet_iff_tendsto`,
  `isIdempotentElem_unaryModerateNet_of_rpow_le`,
  `not_isIdempotentElem_unaryModerateNet_of_isBigO_logb`,
  `not_isIdempotentElem_unaryModerateNet_of_eventually_le`.
* `\label{sec:alg_prop}` (failure of cancellation) — `exists_mul_left_eq_and_ne`,
  `exists_mul_right_eq_and_ne`.
-/

public section

namespace Papers.arxiv_2608_20444

open Filter Topology

private theorem ereal_coe_le_enat_natCast_iff {r : ℝ} {k : ℕ} :
    (r : EReal) ≤ (((k : ℕ) : ℕ∞) : EReal) ↔ r ≤ (k : ℝ) := by
  have hk : (((k : ℕ) : ℕ∞) : EReal) = ((k : ℝ) : EReal) := by simp
  rw [hk, EReal.coe_le_coe_iff]

private theorem toList_of_pow_eq_replicate {α : Type*} (a : α) (n : ℕ) :
    (FreeMonoid.of a ^ n).toList = List.replicate n a := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ', ih, List.replicate_succ]

private theorem length_toList_of_pow {α : Type*} (a : α) (n : ℕ) :
    (FreeMonoid.of a ^ n).toList.length = n := by
  simp [toList_of_pow_eq_replicate]

/-! ### 1. Moderate natural-number length nets and unary submonoid -/

/-- A natural-number net `ℓ : Ioc01 → ℕ` is moderate if it grows at most polynomially in `ε⁻¹`
as `ε → 0⁺`. -/
def IsModerateNatNet (ℓ : Ioc01 → ℕ) : Prop :=
  ∃ N : ℕ, ∃ C > 0, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ →
    (ℓ ε : ℝ) ≤ C * (ε : ℝ) ^ (-(N : ℤ))

theorem isModerateNatNet_def (ℓ : Ioc01 → ℕ) :
    IsModerateNatNet ℓ =
      (∃ N : ℕ, ∃ C > 0, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ →
        (ℓ ε : ℝ) ≤ C * (ε : ℝ) ^ (-(N : ℤ))) := by rfl

@[grind =]
theorem isModerateNatNet_iff {ℓ : Ioc01 → ℕ} :
    IsModerateNatNet ℓ ↔
      ∃ N : ℕ, ∃ C > 0, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ →
        (ℓ ε : ℝ) ≤ C * (ε : ℝ) ^ (-(N : ℤ)) := by rfl

@[simp]
theorem isModerateNatNet_zero : IsModerateNatNet (0 : Ioc01 → ℕ) :=
  ⟨0, 1, zero_lt_one, 1, zero_lt_one, fun _ _ ↦ by simp⟩

@[simp]
theorem isModerateNatNet_const (p : ℕ) : IsModerateNatNet (fun _ : Ioc01 ↦ p) :=
  ⟨0, (p : ℝ) + 1, by positivity, 1, zero_lt_one, fun _ _ ↦ by simp⟩

/-- Moderate natural-number nets are closed under pointwise addition. -/
theorem IsModerateNatNet.add {p q : Ioc01 → ℕ} (hp : IsModerateNatNet p)
    (hq : IsModerateNatNet q) : IsModerateNatNet (p + q) := by
  obtain ⟨N₁, C₁, hC₁, ε₁, hε₁, h₁⟩ := hp
  obtain ⟨N₂, C₂, hC₂, ε₂, hε₂, h₂⟩ := hq
  refine ⟨max N₁ N₂, C₁ + C₂, add_pos hC₁ hC₂, min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε ↦ ?_⟩
  have hp' := h₁ ε (hε.trans_le (min_le_left _ _))
  have hq' := h₂ ε (hε.trans_le (min_le_right _ _))
  have hm1 : (ε : ℝ) ^ (-(N₁ : ℤ)) ≤ (ε : ℝ) ^ (-((max N₁ N₂ : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
    exact pow_le_pow_right₀ (inv_ge_one ε) (le_max_left N₁ N₂)
  have hm2 : (ε : ℝ) ^ (-(N₂ : ℤ)) ≤ (ε : ℝ) ^ (-((max N₁ N₂ : ℕ) : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
    exact pow_le_pow_right₀ (inv_ge_one ε) (le_max_right N₁ N₂)
  simp only [Pi.add_apply, Nat.cast_add]
  calc
    (p ε : ℝ) + (q ε : ℝ)
      ≤ C₁ * (ε : ℝ) ^ (-(N₁ : ℤ)) + C₂ * (ε : ℝ) ^ (-(N₂ : ℤ)) := add_le_add hp' hq'
    _ ≤ C₁ * (ε : ℝ) ^ (-((max N₁ N₂ : ℕ) : ℤ)) + C₂ * (ε : ℝ) ^ (-((max N₁ N₂ : ℕ) : ℤ)) :=
      add_le_add (mul_le_mul_of_nonneg_left hm1 hC₁.le) (mul_le_mul_of_nonneg_left hm2 hC₂.le)
    _ = (C₁ + C₂) * (ε : ℝ) ^ (-((max N₁ N₂ : ℕ) : ℤ)) := (add_mul _ _ _).symm

/-- Additive submonoid of moderate natural-number nets inside `Ioc01 → ℕ`. -/
def moderateNatSubmonoid : AddSubmonoid (Ioc01 → ℕ) where
  carrier := {ℓ | IsModerateNatNet ℓ}
  zero_mem' := isModerateNatNet_zero
  add_mem' := IsModerateNatNet.add

@[simp, grind =]
theorem mem_moderateNatSubmonoid_iff {ℓ : Ioc01 → ℕ} :
    ℓ ∈ moderateNatSubmonoid ↔ IsModerateNatNet ℓ := by rfl

/-- Type of moderate natural-number length nets. -/
abbrev ModerateNatNet : Type := ↥moderateNatSubmonoid

@[simp]
theorem ModerateNatNet.zero_apply (ε : Ioc01) : (0 : ModerateNatNet).1 ε = 0 := by rfl

@[simp, grind =]
theorem ModerateNatNet.add_apply (p q : ModerateNatNet) (ε : Ioc01) :
    (p + q).1 ε = p.1 ε + q.1 ε := by rfl

/-- Constant moderate natural-number net `ε ↦ p`. -/
def constModerateNatNet (p : ℕ) : ModerateNatNet :=
  ⟨fun _ ↦ p, isModerateNatNet_const p⟩

@[simp, grind =]
theorem constModerateNatNet_apply (p : ℕ) (ε : Ioc01) :
    (constModerateNatNet p).1 ε = p := by rfl

/-- Moderate natural-number net `ε ↦ invWindow ε = ⌊ε⁻¹⌋₊`. -/
noncomputable def invWindowNatNet : ModerateNatNet :=
  ⟨invWindow, 1, 1, zero_lt_one, 1, zero_lt_one, fun ε _ ↦ by
    simpa only [Nat.cast_one, zpow_neg_one, one_mul] using invWindow_le_inv ε⟩

@[simp, grind =]
theorem invWindowNatNet_apply (ε : Ioc01) : invWindowNatNet.1 ε = invWindow ε := by rfl

/-- Moderate natural-number net `ε ↦ logWindow ε = ⌊log₂(1 / ε)⌋₊`. -/
noncomputable def logWindowNatNet : ModerateNatNet :=
  ⟨logWindow, by
    obtain ⟨ε₀, hε₀, h⟩ := exists_mul_logb_le_invWindow 1
    refine ⟨1, 1, zero_lt_one, ε₀, hε₀, fun ε hε ↦ ?_⟩
    simp only [Nat.cast_one, zpow_neg_one, one_mul]
    exact ((logWindow_le_logb ε).trans (by simpa using h ε hε)).trans (invWindow_le_inv ε)⟩

@[simp, grind =]
theorem logWindowNatNet_apply (ε : Ioc01) : logWindowNatNet.1 ε = logWindow ε := by rfl

/-- Asymptotic equivalence of moderate natural-number nets: for every `m : ℕ`, eventually either
`p ε = q ε` or `min (p ε) (q ε) ≥ m * log₂(1 / ε)`. -/
def AsymptoticNatEquiv (p q : ModerateNatNet) : Prop :=
  ∀ m : ℕ, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ →
    p.1 ε = q.1 ε ∨ (m : ℝ) * Real.logb 2 (1 / (ε : ℝ)) ≤ (min (p.1 ε) (q.1 ε) : ℝ)

theorem asymptoticNatEquiv_def (p q : ModerateNatNet) :
    AsymptoticNatEquiv p q =
      (∀ m : ℕ, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ →
        p.1 ε = q.1 ε ∨ (m : ℝ) * Real.logb 2 (1 / (ε : ℝ)) ≤ (min (p.1 ε) (q.1 ε) : ℝ)) := by
  rfl

@[grind =]
theorem asymptoticNatEquiv_iff {p q : ModerateNatNet} :
    AsymptoticNatEquiv p q ↔
      ∀ m : ℕ, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ →
        p.1 ε = q.1 ε ∨ (m : ℝ) * Real.logb 2 (1 / (ε : ℝ)) ≤ (min (p.1 ε) (q.1 ε) : ℝ) := by
  rfl

/-- Reflexivity of `AsymptoticNatEquiv`. -/
theorem AsymptoticNatEquiv.refl (p : ModerateNatNet) : AsymptoticNatEquiv p p := by
  exact fun _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ Or.inl rfl⟩

/-- Symmetry of `AsymptoticNatEquiv`. -/
theorem AsymptoticNatEquiv.symm {p q : ModerateNatNet} (h : AsymptoticNatEquiv p q) :
    AsymptoticNatEquiv q p := by
  intro m
  obtain ⟨ε₀, hε₀, hm⟩ := h m
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  rcases hm ε hε with heq | hmin
  · exact Or.inl heq.symm
  · exact Or.inr (by rwa [min_comm])

/-- Transitivity of `AsymptoticNatEquiv`. -/
theorem AsymptoticNatEquiv.trans {p q r : ModerateNatNet} (hpq : AsymptoticNatEquiv p q)
    (hqr : AsymptoticNatEquiv q r) : AsymptoticNatEquiv p r := by
  intro m
  obtain ⟨ε₁, hε₁, h₁⟩ := hpq m
  obtain ⟨ε₂, hε₂, h₂⟩ := hqr m
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε ↦ ?_⟩
  rcases h₁ ε (hε.trans_le (min_le_left _ _)) with hpq' | hpq_min
  · rcases h₂ ε (hε.trans_le (min_le_right _ _)) with hqr' | hqr_min
    · exact Or.inl (hpq'.trans hqr')
    · exact Or.inr (by rwa [hpq'])
  · rcases h₂ ε (hε.trans_le (min_le_right _ _)) with hqr' | hqr_min
    · exact Or.inr (by rwa [← hqr'])
    · exact Or.inr (le_min (hpq_min.trans (min_le_left _ _)) (hqr_min.trans (min_le_right _ _)))

/-- `AsymptoticNatEquiv` is an equivalence relation on `ModerateNatNet`. -/
theorem asymptoticNatEquiv_equivalence : Equivalence AsymptoticNatEquiv :=
  ⟨AsymptoticNatEquiv.refl, AsymptoticNatEquiv.symm, AsymptoticNatEquiv.trans⟩

/-- Compatibility of `AsymptoticNatEquiv` with pointwise addition. -/
theorem AsymptoticNatEquiv.add {p₁ p₂ q₁ q₂ : ModerateNatNet}
    (hp : AsymptoticNatEquiv p₁ p₂) (hq : AsymptoticNatEquiv q₁ q₂) :
    AsymptoticNatEquiv (p₁ + q₁) (p₂ + q₂) := by
  intro m
  obtain ⟨ε₁, hε₁, h₁⟩ := hp m
  obtain ⟨ε₂, hε₂, h₂⟩ := hq m
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε ↦ ?_⟩
  simp only [ModerateNatNet.add_apply]
  rcases h₁ ε (hε.trans_le (min_le_left _ _)) with hp' | hp_min
  · rcases h₂ ε (hε.trans_le (min_le_right _ _)) with hq' | hq_min
    · exact Or.inl (by rw [hp', hq'])
    · exact Or.inr (hq_min.trans
        (by exact_mod_cast min_le_min (Nat.le_add_left _ _) (Nat.le_add_left _ _)))
  · exact Or.inr (hp_min.trans
      (by exact_mod_cast min_le_min (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

/-- Additive congruence on `ModerateNatNet` induced by `AsymptoticNatEquiv`. -/
def asymptoticNatAddCon : AddCon ModerateNatNet where
  r := AsymptoticNatEquiv
  iseqv := asymptoticNatEquiv_equivalence
  add' := AsymptoticNatEquiv.add

@[simp, grind =]
theorem asymptoticNatAddCon_rel {p q : ModerateNatNet} :
    asymptoticNatAddCon p q ↔ AsymptoticNatEquiv p q := by rfl

/-- Quotient commutative additive monoid of moderate natural-number length nets by
`AsymptoticNatEquiv`. -/
def ModerateNatQuotient : Type := asymptoticNatAddCon.Quotient

/-- Commutative additive monoid instance on `ModerateNatQuotient`. -/
instance instAddCommMonoidModerateNatQuotient : AddCommMonoid ModerateNatQuotient :=
  inferInstanceAs (AddCommMonoid asymptoticNatAddCon.Quotient)

/-- Canonical additive quotient projection `ModerateNatNet →+ ModerateNatQuotient`. -/
def mkModerateNatQuotient : ModerateNatNet →+ ModerateNatQuotient :=
  asymptoticNatAddCon.mk'

theorem mkModerateNatQuotient_surjective : Function.Surjective mkModerateNatQuotient := by
  exact AddCon.mk'_surjective

@[simp, grind =]
theorem mkModerateNatQuotient_eq_iff {p q : ModerateNatNet} :
    mkModerateNatQuotient p = mkModerateNatQuotient q ↔ AsymptoticNatEquiv p q := by
  exact asymptoticNatAddCon.eq

/-- Unary moderate word net `ε ↦ (of a)^{ℓ(ε)}` associated to a letter `a : α` and a moderate
length net `ℓ : ModerateNatNet`. -/
def unaryModerateNet {α : Type*} (a : α) (ℓ : ModerateNatNet) : ModerateWordNet α :=
  ⟨fun ε ↦ FreeMonoid.of a ^ ℓ.1 ε, by
    rw [mem_moderateWordSubmonoid_iff, isModerateWordNet_iff]
    simpa only [length_toList_of_pow] using isModerateNatNet_iff.mp ℓ.2⟩

theorem unaryModerateNet_def {α : Type*} (a : α) (ℓ : ModerateNatNet) :
    (unaryModerateNet a ℓ).1 = fun ε ↦ FreeMonoid.of a ^ ℓ.1 ε := by rfl

@[simp, grind =]
theorem unaryModerateNet_apply {α : Type*} (a : α) (ℓ : ModerateNatNet) (ε : Ioc01) :
    (unaryModerateNet a ℓ).1 ε = FreeMonoid.of a ^ ℓ.1 ε := by rfl

@[simp]
theorem unaryModerateNet_zero {α : Type*} (a : α) :
    unaryModerateNet a 0 = 1 := by ext ε : 2; simp

@[simp]
theorem unaryModerateNet_add {α : Type*} (a : α) (p q : ModerateNatNet) :
    unaryModerateNet a (p + q) = unaryModerateNet a p * unaryModerateNet a q := by
  ext ε : 2; simp [pow_add]

/-- Two unary moderate word nets `a^{p(ε)}` and `a^{q(ε)}` are asymptotically equivalent as word
nets if and only if their length nets `p` and `q` satisfy `AsymptoticNatEquiv p q`. -/
@[grind =]
theorem asymptoticWordEquiv_unaryModerateNet_iff {α : Type*} {a : α} {p q : ModerateNatNet} :
    AsymptoticWordEquiv (unaryModerateNet a p) (unaryModerateNet a q) ↔
      AsymptoticNatEquiv p q := by
  rw [asymptoticWordEquiv_iff, asymptoticNatEquiv_iff]
  refine forall_congr' fun m ↦ exists_congr fun ε₀ ↦ and_congr_right fun _ ↦
    forall_congr' fun ε ↦ imp_congr_right fun _ ↦ ?_
  simp only [unaryModerateNet_apply]
  by_cases hpq : p.1 ε = q.1 ε
  · simp [hpq]
  · simp only [hpq, false_or, lcp_pow_single hpq, lcs_pow_single hpq, min_self]
    let r : ℝ := (m : ℝ) * Real.logb 2 (1 / (ε : ℝ))
    have hlhs : ((m : ℝ) * Real.logb 2 (1 / (ε : ℝ)) : EReal) = (r : EReal) := by simp [r]
    rw [hlhs, ereal_coe_le_enat_natCast_iff, Nat.cast_min]

/-- Unary submonoid `U_a ⊆ GeneralizedWordMonoid α` consisting of classes represented by unary
moderate nets `a^{ℓ(ε)}`. -/
def unarySubmonoid {α : Type*} (a : α) : Submonoid (GeneralizedWordMonoid α) where
  carrier := {x | ∃ ℓ : ModerateNatNet, x = mkGeneralizedWord (unaryModerateNet a ℓ)}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨p + q, by rw [unaryModerateNet_add, map_mul]⟩

theorem unarySubmonoid_def {α : Type*} (a : α) :
    (unarySubmonoid a).carrier =
      {x | ∃ ℓ : ModerateNatNet, x = mkGeneralizedWord (unaryModerateNet a ℓ)} := by rfl

@[grind =]
theorem mem_unarySubmonoid_iff {α : Type*} {a : α} {x : GeneralizedWordMonoid α} :
    x ∈ unarySubmonoid a ↔
      ∃ ℓ : ModerateNatNet, x = mkGeneralizedWord (unaryModerateNet a ℓ) := by rfl

@[simp]
theorem mkGeneralizedWord_unaryModerateNet_mem {α : Type*} (a : α) (ℓ : ModerateNatNet) :
    mkGeneralizedWord (unaryModerateNet a ℓ) ∈ unarySubmonoid a := by
  exact ⟨ℓ, rfl⟩

/-- The unary submonoid `↥(unarySubmonoid a)` is commutative because concatenation of powers of a
single letter adds their exponents. -/
instance instCommMonoidUnarySubmonoid {α : Type*} (a : α) :
    CommMonoid ↥(unarySubmonoid a) where
  __ := (unarySubmonoid a).toMonoid
  mul_comm := by
    rintro ⟨_, p, rfl⟩ ⟨_, q, rfl⟩
    apply Subtype.ext
    change mkGeneralizedWord (unaryModerateNet a p) * mkGeneralizedWord (unaryModerateNet a q) =
      mkGeneralizedWord (unaryModerateNet a q) * mkGeneralizedWord (unaryModerateNet a p)
    rw [← map_mul, ← map_mul, ← unaryModerateNet_add, ← unaryModerateNet_add, add_comm]

/-- Over a one-letter alphabet `[Unique α]`, the unary submonoid `unarySubmonoid a` equals the
entire generalized word monoid `⊤`. -/
theorem unarySubmonoid_eq_top {α : Type*} [Unique α] (a : α) : unarySubmonoid a = ⊤ := by
  have hrep : ∀ l : List α, l = List.replicate l.length a := fun l ↦ by
    induction l with
    | nil => rfl
    | cons c cs ih => rw [Subsingleton.elim c a, List.length_cons, List.replicate_succ, ← ih]
  rw [eq_top_iff]
  intro x _
  induction x using GeneralizedWordMonoid.ind with | mk u =>
  let ℓ : ModerateNatNet := ⟨fun ε ↦ (u.1 ε).toList.length, by
    rw [mem_moderateNatSubmonoid_iff, isModerateNatNet_iff]
    exact isModerateWordNet_iff.mp u.2⟩
  refine ⟨ℓ, congrArg mkGeneralizedWord ?_⟩
  ext ε : 2; ext1
  rw [unaryModerateNet_apply, toList_of_pow_eq_replicate]
  exact hrep (u.1 ε).toList

private def unaryQuotientToSubmonoidAddHom {α : Type*} (a : α) :
    ModerateNatQuotient →+ Additive ↥(unarySubmonoid a) :=
  asymptoticNatAddCon.lift
    { toFun := fun ℓ ↦ Additive.ofMul
        (⟨mkGeneralizedWord (unaryModerateNet a ℓ),
          mkGeneralizedWord_unaryModerateNet_mem a ℓ⟩ : ↥(unarySubmonoid a))
      map_zero' := by rw [← ofMul_one]; exact congrArg Additive.ofMul (Subtype.ext (by simp))
      map_add' := fun p q ↦ by
        rw [← ofMul_mul]; exact congrArg Additive.ofMul (Subtype.ext (by
          change mkGeneralizedWord (unaryModerateNet a (p + q)) =
            mkGeneralizedWord (unaryModerateNet a p) * mkGeneralizedWord (unaryModerateNet a q)
          rw [unaryModerateNet_add, map_mul])) }
    fun p q hpq ↦ congrArg Additive.ofMul (Subtype.ext
      (mkGeneralizedWord_eq_iff.mpr (asymptoticWordEquiv_unaryModerateNet_iff.mpr hpq)))

private def unaryQuotientToSubmonoidHom {α : Type*} (a : α) :
    Multiplicative ModerateNatQuotient →* ↥(unarySubmonoid a) where
  toFun x := Additive.toMul (unaryQuotientToSubmonoidAddHom a (Multiplicative.toAdd x))
  map_one' := by change Additive.toMul (unaryQuotientToSubmonoidAddHom a 0) = 1; rw [map_zero]; rfl
  map_mul' x y := by
    change Additive.toMul (unaryQuotientToSubmonoidAddHom a
      (Multiplicative.toAdd x + Multiplicative.toAdd y)) = _
    rw [map_add]; rfl

private noncomputable def submonoidToUnaryQuotientFun {α : Type*} (a : α)
    (x : ↥(unarySubmonoid a)) : Multiplicative ModerateNatQuotient :=
  Multiplicative.ofAdd (mkModerateNatQuotient x.2.choose)

private theorem submonoidToUnaryQuotientFun_eq {α : Type*} (a : α) (x : ↥(unarySubmonoid a))
    (ℓ : ModerateNatNet) (hℓ : x.1 = mkGeneralizedWord (unaryModerateNet a ℓ)) :
    submonoidToUnaryQuotientFun a x = Multiplicative.ofAdd (mkModerateNatQuotient ℓ) := by
  have heq : mkGeneralizedWord (unaryModerateNet a x.2.choose) =
      mkGeneralizedWord (unaryModerateNet a ℓ) := x.2.choose_spec.symm.trans hℓ
  exact congrArg Multiplicative.ofAdd (mkModerateNatQuotient_eq_iff.mpr
    (asymptoticWordEquiv_unaryModerateNet_iff.mp (mkGeneralizedWord_eq_iff.mp heq)))

/-- Multiplicative isomorphism between the unary submonoid `↥(unarySubmonoid a)` and
`Multiplicative ModerateNatQuotient`. -/
noncomputable def unarySubmonoidMulEquiv {α : Type*} (a : α) :
    ↥(unarySubmonoid a) ≃* Multiplicative ModerateNatQuotient where
  toFun := submonoidToUnaryQuotientFun a
  invFun := unaryQuotientToSubmonoidHom a
  left_inv x := Subtype.ext x.2.choose_spec.symm
  right_inv y := by
    obtain ⟨ℓ, hℓ⟩ := mkModerateNatQuotient_surjective (Multiplicative.toAdd y)
    have hy : y = Multiplicative.ofAdd (mkModerateNatQuotient ℓ) := by rw [hℓ, ofAdd_toAdd]
    rw [hy]
    exact submonoidToUnaryQuotientFun_eq a _ ℓ rfl
  map_mul' x y := by
    obtain ⟨p, hp⟩ := x.2
    obtain ⟨q, hq⟩ := y.2
    have hxy : (x * y).1 = mkGeneralizedWord (unaryModerateNet a (p + q)) := by
      change x.1 * y.1 = _; rw [hp, hq, unaryModerateNet_add, map_mul]
    rw [submonoidToUnaryQuotientFun_eq a x p hp, submonoidToUnaryQuotientFun_eq a y q hq,
      submonoidToUnaryQuotientFun_eq a (x * y) (p + q) hxy, map_add, ofAdd_add]

@[simp, grind =]
theorem unarySubmonoidMulEquiv_symm_apply {α : Type*} (a : α) (ℓ : ModerateNatNet) :
    (unarySubmonoidMulEquiv a).symm (Multiplicative.ofAdd (mkModerateNatQuotient ℓ)) =
      ⟨mkGeneralizedWord (unaryModerateNet a ℓ), mkGeneralizedWord_unaryModerateNet_mem a ℓ⟩ := by
  rfl

@[simp, grind =]
theorem unarySubmonoidMulEquiv_apply {α : Type*} (a : α) (ℓ : ModerateNatNet)
    (h : mkGeneralizedWord (unaryModerateNet a ℓ) ∈ unarySubmonoid a) :
    unarySubmonoidMulEquiv a ⟨mkGeneralizedWord (unaryModerateNet a ℓ), h⟩ =
      Multiplicative.ofAdd (mkModerateNatQuotient ℓ) := by
  exact submonoidToUnaryQuotientFun_eq a _ ℓ rfl

/-! ### 2. Green's relations and superlogarithmic class in the unary submonoid -/

/-- Inside the commutative unary submonoid `↥(unarySubmonoid a)`, Green's `ℒ` and `ℛ` relations
coincide. -/
theorem greenL_eq_greenR_unarySubmonoid {α : Type*} (a : α) :
    (Semigroup.GreenL : ↥(unarySubmonoid a) → ↥(unarySubmonoid a) → Prop) = Semigroup.GreenR := by
  ext x y
  simp only [Semigroup.greenL_monoid_iff, Semigroup.greenR_monoid_iff, mul_comm]

/-- Inside the commutative unary submonoid `↥(unarySubmonoid a)`, Green's `ℒ` and `𝒥` relations
coincide. -/
theorem greenL_eq_greenJ_unarySubmonoid {α : Type*} (a : α) :
    (Semigroup.GreenL : ↥(unarySubmonoid a) → ↥(unarySubmonoid a) → Prop) = Semigroup.GreenJ := by
  have hdiv : ∀ b c : ↥(unarySubmonoid a),
      (∃ u : ↥(unarySubmonoid a), u * c = b) ↔ ∃ u v : ↥(unarySubmonoid a), u * c * v = b :=
    fun b c ↦ ⟨fun ⟨u, hu⟩ ↦ ⟨u, 1, by rw [mul_one, hu]⟩,
      fun ⟨u, v, huv⟩ ↦ ⟨u * v, by rw [mul_assoc, mul_comm v c, ← mul_assoc, huv]⟩⟩
  ext x y
  rw [Semigroup.greenL_monoid_iff, Semigroup.greenJ_monoid_iff, hdiv, hdiv]

/-- Inside `↥(unarySubmonoid a)`, the `ℒ`-class of `1` is the singleton `{1}`. -/
@[grind =]
theorem greenL_one_iff_unarySubmonoid {α : Type*} {a : α} {x : ↥(unarySubmonoid a)} :
    Semigroup.GreenL x 1 ↔ x = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨_, v, hv⟩ := Semigroup.greenL_monoid_iff.mp h
    exact Subtype.ext (eq_one_of_mul_eq_one (congrArg Subtype.val hv)).2
  · rintro rfl; exact Semigroup.GreenL.refl _

/-- A unary moderate net whose length is eventually equal to `p` represents the embedded finite
power `iota (FreeMonoid.of a ^ p)`. -/
theorem mkGeneralizedWord_unaryModerateNet_eq_iota_of_eventually_eq {α : Type*} (a : α)
    {ℓ : ModerateNatNet} {p : ℕ}
    (hℓ : ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → ℓ.1 ε = p) :
    mkGeneralizedWord (unaryModerateNet a ℓ) = iota (FreeMonoid.of a ^ p) := by
  obtain ⟨ε₀, hε₀, hev⟩ := hℓ
  exact mkGeneralizedWord_eq_iota_iff.mpr ⟨ε₀, hε₀, fun ε hε ↦ by simp [hev ε hε]⟩

/-- Inside `↥(unarySubmonoid a)`, the class of any unary net eventually of constant length `p` has
a singleton `ℒ`-class. -/
theorem greenL_unaryModerateNet_iff_of_eventually_eq {α : Type*} (a : α)
    {ℓ : ModerateNatNet} {p : ℕ}
    (hℓ : ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → ℓ.1 ε = p) (y : ↥(unarySubmonoid a)) :
    Semigroup.GreenL
      ⟨mkGeneralizedWord (unaryModerateNet a ℓ), mkGeneralizedWord_unaryModerateNet_mem a ℓ⟩ y ↔
      y = ⟨mkGeneralizedWord (unaryModerateNet a ℓ),
        mkGeneralizedWord_unaryModerateNet_mem a ℓ⟩ := by
  refine ⟨fun hL ↦ ?_, fun hy ↦ hy ▸ Semigroup.GreenL.refl _⟩
  obtain ⟨ε₀, hε₀, hev_ℓ⟩ := hℓ; obtain ⟨k, hyk⟩ := y.2
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := Semigroup.greenL_monoid_iff.mp hL
  obtain ⟨r, hur⟩ := u.2; obtain ⟨s, hvs⟩ := v.2
  have hx_iota : mkGeneralizedWord (unaryModerateNet a ℓ) = iota (FreeMonoid.of a ^ p) :=
    mkGeneralizedWord_unaryModerateNet_eq_iota_of_eventually_eq a ⟨ε₀, hε₀, hev_ℓ⟩
  have hrk : mkGeneralizedWord (unaryModerateNet a (r + k)) = iota (FreeMonoid.of a ^ p) := by
    have hu_val : u.1 * y.1 = mkGeneralizedWord (unaryModerateNet a ℓ) := congrArg Subtype.val hu
    rw [unaryModerateNet_add, map_mul, ← hur, ← hyk, hu_val, hx_iota]
  obtain ⟨ε₁, hε₁, hev_rk⟩ := mkGeneralizedWord_eq_iota_iff.mp hrk
  have hsl : AsymptoticNatEquiv (s + ℓ) k := by
    have hv_val : v.1 * mkGeneralizedWord (unaryModerateNet a ℓ) = y.1 := congrArg Subtype.val hv
    have heq : mkGeneralizedWord (unaryModerateNet a (s + ℓ)) =
        mkGeneralizedWord (unaryModerateNet a k) := by
      rw [unaryModerateNet_add, map_mul, ← hvs, hv_val, hyk]
    exact asymptoticWordEquiv_unaryModerateNet_iff.mp (mkGeneralizedWord_eq_iff.mp heq)
  obtain ⟨ε₂, hε₂, hev_sl⟩ := hsl (p + 1)
  let δ : ℝ := min (min ε₀ ε₁) (min ε₂ (1 / 4))
  have hk_ev : ∃ δ > 0, ∀ ε : Ioc01, (ε : ℝ) < δ → k.1 ε = p := by
    refine ⟨δ, lt_min (lt_min hε₀ hε₁) (lt_min hε₂ (by norm_num)), fun ε hε ↦ ?_⟩
    have hε0 : (ε : ℝ) < ε₀ := hε.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hε1 : (ε : ℝ) < ε₁ := hε.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hε2 : (ε : ℝ) < ε₂ := hε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hε4 : (ε : ℝ) < 1 / 4 := hε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hl_eq : ℓ.1 ε = p := hev_ℓ ε hε0
    have hrk_eq : r.1 ε + k.1 ε = p := by
      simpa only [unaryModerateNet_apply, ModerateNatNet.add_apply, length_toList_of_pow] using
        congrArg (fun w : FreeMonoid α ↦ w.toList.length) (hev_rk ε hε1)
    rcases hev_sl ε hε2 with hsl_eq | hsl_min
    · simp only [ModerateNatNet.add_apply, hl_eq] at hsl_eq; omega
    · exfalso
      have hgt4 : (4 : ℝ) < 1 / (ε : ℝ) := (lt_div_iff₀ (Ioc01.coe_pos ε)).mpr (by linarith)
      have hlog : 1 < Real.logb 2 (1 / (ε : ℝ)) := by
        have := Real.logb_lt_logb one_lt_two (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) < _)
        rwa [Real.logb_self_eq_one one_lt_two] at this
      have hmin_le : min (((s + ℓ).1 ε : ℝ)) (k.1 ε : ℝ) ≤ (p : ℝ) :=
        (min_le_right _ _).trans (Nat.cast_le.mpr (by omega))
      have hle : ((p + 1 : ℕ) : ℝ) * Real.logb 2 (1 / (ε : ℝ)) ≤ (p : ℝ) := hsl_min.trans hmin_le
      push_cast at hle; nlinarith [Nat.cast_nonneg (α := ℝ) p]
  apply Subtype.ext
  rw [hyk, mkGeneralizedWord_unaryModerateNet_eq_iota_of_eventually_eq a hk_ev, ← hx_iota]

private theorem tendsto_div_logb_atTop_iff {ℓ : Ioc01 → ℕ} :
    Filter.Tendsto (fun ε : Ioc01 ↦ (ℓ ε : ℝ) / Real.logb 2 (1 / (ε : ℝ)))
      atZeroIoc Filter.atTop ↔
      ∀ m : ℕ, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ →
        (m : ℝ) * Real.logb 2 (1 / (ε : ℝ)) ≤ (ℓ ε : ℝ) := by
  constructor
  · intro h m
    obtain ⟨ε₁, hε₁, hm⟩ := eventually_atZeroIoc_iff.mp (h.eventually_ge_atTop (m : ℝ))
    refine ⟨min ε₁ 1, lt_min hε₁ zero_lt_one, fun ε hε ↦ ?_⟩
    exact (le_div_iff₀ (logb_two_one_div_pos_of_lt_one (hε.trans_le (min_le_right _ _)))).mp
      (hm ε (hε.trans_le (min_le_left _ _)))
  · intro h
    rw [Filter.tendsto_atTop]; intro B
    obtain ⟨ε₀, hε₀, hm⟩ := h ⌈max B 0⌉₊
    refine eventually_atZeroIoc_iff.mpr ⟨min ε₀ 1, lt_min hε₀ zero_lt_one, fun ε hε ↦ ?_⟩
    have hlog := logb_two_one_div_pos_of_lt_one (hε.trans_le (min_le_right _ _))
    exact ((le_max_left B 0).trans (Nat.le_ceil _)).trans
      ((le_div_iff₀ hlog).mpr (hm ε (hε.trans_le (min_le_left _ _))))

/-- Unique superlogarithmic unary class `[a^{⌊ε⁻¹⌋₊}]` inside `↥(unarySubmonoid a)`. -/
noncomputable def superlogUnaryElem {α : Type*} (a : α) : ↥(unarySubmonoid a) :=
  ⟨mkGeneralizedWord (unaryModerateNet a invWindowNatNet),
    mkGeneralizedWord_unaryModerateNet_mem a invWindowNatNet⟩

theorem superlogUnaryElem_def {α : Type*} (a : α) :
    superlogUnaryElem a =
      ⟨mkGeneralizedWord (unaryModerateNet a invWindowNatNet),
        mkGeneralizedWord_unaryModerateNet_mem a invWindowNatNet⟩ := by rfl

@[simp]
theorem coe_superlogUnaryElem {α : Type*} (a : α) :
    (superlogUnaryElem a : GeneralizedWordMonoid α) = unaryIdempotent a := by
  rw [superlogUnaryElem_def, unaryIdempotent_def]
  change mkGeneralizedWord _ = mkGeneralizedWord _; congr 1; ext ε : 2; simp

/-- Every moderate length net `ℓ` with `ℓ(ε) / log₂(1 / ε) → +∞` represents the same unique
superlogarithmic element `superlogUnaryElem a` in `↥(unarySubmonoid a)`. -/
theorem unaryModerateNet_eq_superlogUnaryElem_of_tendsto {α : Type*} (a : α)
    {ℓ : ModerateNatNet}
    (hℓ : Filter.Tendsto (fun ε : Ioc01 ↦ (ℓ.1 ε : ℝ) / Real.logb 2 (1 / (ε : ℝ)))
      atZeroIoc Filter.atTop) :
    (⟨mkGeneralizedWord (unaryModerateNet a ℓ),
      mkGeneralizedWord_unaryModerateNet_mem a ℓ⟩ : ↥(unarySubmonoid a)) =
      superlogUnaryElem a := by
  apply Subtype.ext
  rw [superlogUnaryElem_def, mkGeneralizedWord_eq_iff, asymptoticWordEquiv_unaryModerateNet_iff,
    asymptoticNatEquiv_iff]
  intro m
  obtain ⟨ε₁, hε₁, hm₁⟩ := tendsto_div_logb_atTop_iff.mp hℓ m
  obtain ⟨ε₂, hε₂, hm₂⟩ := exists_mul_logb_le_invWindow m
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε ↦ Or.inr ?_⟩
  rw [invWindowNatNet_apply]
  exact le_min (hm₁ ε (hε.trans_le (min_le_left _ _))) (hm₂ ε (hε.trans_le (min_le_right _ _)))

/-- The superlogarithmic class `superlogUnaryElem a` absorbs every element of `↥(unarySubmonoid a)`
on the left. -/
@[simp]
theorem superlogUnaryElem_mul {α : Type*} (a : α) (y : ↥(unarySubmonoid a)) :
    superlogUnaryElem a * y = superlogUnaryElem a := by
  obtain ⟨k, hy⟩ := y.2; apply Subtype.ext
  change (superlogUnaryElem a : GeneralizedWordMonoid α) * y.1 =
    (superlogUnaryElem a : GeneralizedWordMonoid α)
  rw [superlogUnaryElem_def, hy, ← map_mul, ← unaryModerateNet_add, mkGeneralizedWord_eq_iff,
    asymptoticWordEquiv_unaryModerateNet_iff, asymptoticNatEquiv_iff]
  intro m
  obtain ⟨ε₀, hε₀, hm⟩ := exists_mul_logb_le_invWindow m
  refine ⟨ε₀, hε₀, fun ε hε ↦ Or.inr ?_⟩
  simp only [ModerateNatNet.add_apply, invWindowNatNet_apply, Nat.cast_add]
  exact le_min ((hm ε hε).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))) (hm ε hε)

/-- The superlogarithmic class `superlogUnaryElem a` absorbs every element of `↥(unarySubmonoid a)`
on the right. -/
@[simp]
theorem mul_superlogUnaryElem {α : Type*} (a : α) (y : ↥(unarySubmonoid a)) :
    y * superlogUnaryElem a = superlogUnaryElem a := by rw [mul_comm, superlogUnaryElem_mul]

/-- Inside `↥(unarySubmonoid a)`, the `ℒ`-class of `superlogUnaryElem a` is a singleton. -/
@[grind =]
theorem greenL_superlogUnaryElem_iff {α : Type*} (a : α) (y : ↥(unarySubmonoid a)) :
    Semigroup.GreenL y (superlogUnaryElem a) ↔ y = superlogUnaryElem a := by
  refine ⟨fun h ↦ ?_, fun hy ↦ hy ▸ Semigroup.GreenL.refl _⟩
  obtain ⟨⟨u, hu⟩, _⟩ := Semigroup.greenL_monoid_iff.mp h; rw [← hu, mul_superlogUnaryElem]

/-! ### 3. Unary idempotents and failure of cancellation -/

/-- A unary moderate net whose length is eventually `0` represents the identity `1`. -/
theorem mkGeneralizedWord_unaryModerateNet_eq_one_of_eventually_zero {α : Type*} (a : α)
    {ℓ : ModerateNatNet} (hℓ : ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → ℓ.1 ε = 0) :
    mkGeneralizedWord (unaryModerateNet a ℓ) = 1 := by
  obtain ⟨ε₀, hε₀, hev⟩ := hℓ
  exact mkGeneralizedWord_eq_one_iff_eventually_one.mpr ⟨ε₀, hε₀, fun ε hε ↦ by simp [hev ε hε]⟩

/-- For an eventually positive moderate length net `ℓ`, the unary class `[a^{ℓ(ε)}]` is idempotent
if and only if `ℓ(ε)` eventually dominates `m * log₂(1 / ε)` for every `m : ℕ`. -/
theorem isIdempotentElem_unaryModerateNet_iff_forall_mul_logb_le {α : Type*} (a : α)
    {ℓ : ModerateNatNet} (hpos : ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → 0 < ℓ.1 ε) :
    IsIdempotentElem (mkGeneralizedWord (unaryModerateNet a ℓ)) ↔
      ∀ m : ℕ, ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ →
        (m : ℝ) * Real.logb 2 (1 / (ε : ℝ)) ≤ (ℓ.1 ε : ℝ) := by
  obtain ⟨ε_pos, hε_pos, hℓ_pos⟩ := hpos
  change mkGeneralizedWord (unaryModerateNet a ℓ) * mkGeneralizedWord (unaryModerateNet a ℓ) =
    mkGeneralizedWord (unaryModerateNet a ℓ) ↔ _
  rw [← map_mul, ← unaryModerateNet_add, mkGeneralizedWord_eq_iff,
    asymptoticWordEquiv_unaryModerateNet_iff, asymptoticNatEquiv_iff]
  constructor
  · intro h m
    obtain ⟨ε₁, hε₁, hm⟩ := h m
    refine ⟨min ε_pos ε₁, lt_min hε_pos hε₁, fun ε hε ↦ ?_⟩
    have hp : 0 < ℓ.1 ε := hℓ_pos ε (hε.trans_le (min_le_left _ _))
    rcases hm ε (hε.trans_le (min_le_right _ _)) with heq | hmin
    · simp only [ModerateNatNet.add_apply] at heq; omega
    · exact hmin.trans (min_le_right _ _)
  · intro h m
    obtain ⟨ε₀, hε₀, hm⟩ := h m
    refine ⟨ε₀, hε₀, fun ε hε ↦ Or.inr ?_⟩
    simp only [ModerateNatNet.add_apply, Nat.cast_add]
    exact le_min ((hm ε hε).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))) (hm ε hε)

/-- For an eventually positive moderate length net `ℓ`, the unary class `[a^{ℓ(ε)}]` is idempotent
if and only if `ℓ(ε) / log₂(1 / ε) → +∞` as `ε → 0⁺`. -/
theorem isIdempotentElem_unaryModerateNet_iff_tendsto {α : Type*} (a : α)
    {ℓ : ModerateNatNet} (hpos : ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → 0 < ℓ.1 ε) :
    IsIdempotentElem (mkGeneralizedWord (unaryModerateNet a ℓ)) ↔
      Filter.Tendsto (fun ε : Ioc01 ↦ (ℓ.1 ε : ℝ) / Real.logb 2 (1 / (ε : ℝ)))
        atZeroIoc Filter.atTop :=
  (isIdempotentElem_unaryModerateNet_iff_forall_mul_logb_le a hpos).trans
    tendsto_div_logb_atTop_iff.symm

/-- Any moderate unary length net growing at least like `c * ε^{-α_exp}` with `α_exp > 0` and
`c > 0` represents an idempotent in `GeneralizedWordMonoid α`. -/
theorem isIdempotentElem_unaryModerateNet_of_rpow_le {α : Type*} (a : α)
    {ℓ : ModerateNatNet} {α_exp c ε₀ : ℝ} (hα : 0 < α_exp) (hc : 0 < c) (hε₀ : 0 < ε₀)
    (hbound : ∀ ε : Ioc01, (ε : ℝ) < ε₀ → c * (ε : ℝ) ^ (-α_exp) ≤ (ℓ.1 ε : ℝ)) :
    IsIdempotentElem (mkGeneralizedWord (unaryModerateNet a ℓ)) := by
  have hpos : ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → 0 < ℓ.1 ε :=
    ⟨ε₀, hε₀, fun ε hε ↦ by
      exact_mod_cast (mul_pos hc (Real.rpow_pos_of_pos (Ioc01.coe_pos ε) (-α_exp))).trans_le
        (hbound ε hε)⟩
  rw [isIdempotentElem_unaryModerateNet_iff_forall_mul_logb_le a hpos]; intro m
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let κ : ℝ := c * Real.log 2 / ((m : ℝ) + 1)
  have hlittle := (isLittleO_log_rpow_atTop hα).comp_tendsto tendsto_inv_atZeroIoc_atTop
  obtain ⟨ε₁, hε₁, h_o⟩ :=
    eventually_atZeroIoc_iff.mp (Asymptotics.isLittleO_iff.mp hlittle (by positivity : 0 < κ))
  refine ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun ε hε ↦ ?_⟩
  have hlog_nn : 0 ≤ Real.log (ε : ℝ)⁻¹ := Real.log_nonneg (inv_ge_one ε)
  have hrpow_nn : 0 ≤ ((ε : ℝ)⁻¹) ^ α_exp :=
    Real.rpow_nonneg (inv_nonneg.mpr (Ioc01.coe_nonneg ε)) α_exp
  have h_raw : ‖Real.log (ε : ℝ)⁻¹‖ ≤ κ * ‖((ε : ℝ)⁻¹) ^ α_exp‖ :=
    h_o ε (hε.trans_le (min_le_right _ _))
  rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg hrpow_nn,
    Real.inv_rpow (Ioc01.coe_nonneg ε), ← Real.rpow_neg (Ioc01.coe_nonneg ε)] at h_raw
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hstep : (m : ℝ) * Real.logb 2 (1 / (ε : ℝ)) ≤ c * (ε : ℝ) ^ (-α_exp) := by
    calc
      (m : ℝ) * Real.logb 2 (1 / (ε : ℝ))
        ≤ ((m : ℝ) + 1) * (Real.log (ε : ℝ)⁻¹ / Real.log 2) := by
          rw [one_div, Real.logb]
          exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hlog_nn hlog2.le)
      _ ≤ ((m : ℝ) + 1) * ((κ * (ε : ℝ) ^ (-α_exp)) / Real.log 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h_raw hlog2.le) hm_pos.le
      _ = c * (ε : ℝ) ^ (-α_exp) := by dsimp [κ]; field_simp [hlog2.ne', hm_pos.ne']
  exact hstep.trans (hbound ε (hε.trans_le (min_le_left _ _)))

/-- Any eventually positive moderate unary length net of order `O(log₂(1 / ε))` does not represent
an idempotent in `GeneralizedWordMonoid α`. -/
theorem not_isIdempotentElem_unaryModerateNet_of_isBigO_logb {α : Type*} (a : α)
    {ℓ : ModerateNatNet} (hpos : ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → 0 < ℓ.1 ε)
    (hO : Asymptotics.IsBigO atZeroIoc (fun ε : Ioc01 ↦ (ℓ.1 ε : ℝ))
      (fun ε : Ioc01 ↦ Real.logb 2 (1 / (ε : ℝ)))) :
    ¬ IsIdempotentElem (mkGeneralizedWord (unaryModerateNet a ℓ)) := by
  rw [isIdempotentElem_unaryModerateNet_iff_forall_mul_logb_le a hpos]; intro hforall
  obtain ⟨C, hC_ev⟩ := Asymptotics.isBigO_iff.mp hO
  let m : ℕ := ⌈max C 0⌉₊ + 1
  obtain ⟨ε₀, hε₀, hm⟩ := hforall m
  have hev_m : ∀ᶠ ε : Ioc01 in atZeroIoc, (m : ℝ) * Real.logb 2 (1 / (ε : ℝ)) ≤ (ℓ.1 ε : ℝ) :=
    eventually_atZeroIoc_iff.mpr ⟨ε₀, hε₀, hm⟩
  have hev_lt1 : ∀ᶠ ε : Ioc01 in atZeroIoc, (ε : ℝ) < 1 :=
    eventually_atZeroIoc_iff.mpr ⟨1 / 2, by norm_num, fun _ hε ↦ hε.trans (by norm_num)⟩
  obtain ⟨ε, ⟨hC_bound, hm_bound⟩, hlt1⟩ := ((hC_ev.and hev_m).and hev_lt1).exists
  have hlog : 0 < Real.logb 2 (1 / (ε : ℝ)) := logb_two_one_div_pos_of_lt_one hlt1
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog.le] at hC_bound
  have hCm : C < (m : ℝ) := by
    have h1 : C ≤ (⌈max C 0⌉₊ : ℝ) := (le_max_left C 0).trans (Nat.le_ceil _)
    dsimp [m]; push_cast; linarith
  nlinarith

/-- Any eventually positive and eventually bounded moderate unary length net does not represent an
idempotent in `GeneralizedWordMonoid α`. -/
theorem not_isIdempotentElem_unaryModerateNet_of_eventually_le {α : Type*} (a : α)
    {ℓ : ModerateNatNet} {B : ℕ} (hpos : ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → 0 < ℓ.1 ε)
    (hB : ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → ℓ.1 ε ≤ B) :
    ¬ IsIdempotentElem (mkGeneralizedWord (unaryModerateNet a ℓ)) := by
  refine not_isIdempotentElem_unaryModerateNet_of_isBigO_logb a hpos ?_
  rw [Asymptotics.isBigO_iff]; obtain ⟨ε₀, hε₀, hev⟩ := hB
  refine ⟨(B : ℝ), eventually_atZeroIoc_iff.mpr ⟨min ε₀ (1 / 2), lt_min hε₀ (by norm_num),
    fun ε hε ↦ ?_⟩⟩
  have hle2 : (ε : ℝ) ≤ 1 / 2 := (hε.trans_le (min_le_right _ _)).le
  have hdiv2 : (2 : ℝ) ≤ 1 / (ε : ℝ) := (le_div_iff₀ (Ioc01.coe_pos ε)).mpr (by linarith)
  have hlog1 : 1 ≤ Real.logb 2 (1 / (ε : ℝ)) := by
    have hmono := Real.logb_le_logb_of_le one_lt_two zero_lt_two hdiv2
    rwa [Real.logb_self_eq_one one_lt_two] at hmono
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (logb_two_one_div_nonneg ε)]
  calc
    (ℓ.1 ε : ℝ) ≤ (B : ℝ) * 1 := by
      rw [mul_one]; exact Nat.cast_le.mpr (hev ε (hε.trans_le (min_le_left _ _)))
    _ ≤ (B : ℝ) * Real.logb 2 (1 / (ε : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog1 (Nat.cast_nonneg B)

private theorem unaryModerateNet_logWindowNatNet_ne_one {α : Type*} (a : α) :
    mkGeneralizedWord (unaryModerateNet a logWindowNatNet) ≠ 1 := by
  rw [ne_eq, mkGeneralizedWord_eq_one_iff_eventually_one]
  rintro ⟨ε₀, hε₀, hev⟩
  have hev_pos : ∀ᶠ ε : Ioc01 in atZeroIoc, 1 ≤ logWindow ε :=
    tendsto_logWindow_atZeroIoc.eventually_ge_atTop 1
  have hev_zero : ∀ᶠ ε : Ioc01 in atZeroIoc, logWindow ε = 0 :=
    eventually_atZeroIoc_iff.mpr ⟨ε₀, hε₀, fun ε hε ↦ by
      simpa only [unaryModerateNet_apply, logWindowNatNet_apply, length_toList_of_pow,
        FreeMonoid.toList_one, List.length_nil] using
        congrArg (fun w : FreeMonoid α ↦ w.toList.length) (hev ε hε)⟩
  obtain ⟨_, h1, h0⟩ := (hev_pos.and hev_zero).exists
  omega

/-- Over any nonempty alphabet `α`, left cancellation fails in `GeneralizedWordMonoid α`:
`U = [a^{⌊ε⁻¹⌋₊}]` and `P = [a^{⌊log₂(1 / ε)⌋₊}]` satisfy `U * P = U * 1` while `P ≠ 1`. -/
theorem exists_mul_left_eq_and_ne {α : Type*} [Nonempty α] :
    ∃ u p q : GeneralizedWordMonoid α, u * p = u * q ∧ p ≠ q := by
  obtain ⟨a⟩ := ‹Nonempty α›
  let pElem : ↥(unarySubmonoid a) :=
    ⟨mkGeneralizedWord (unaryModerateNet a logWindowNatNet),
      mkGeneralizedWord_unaryModerateNet_mem a logWindowNatNet⟩
  exact ⟨(superlogUnaryElem a : GeneralizedWordMonoid α), (pElem : GeneralizedWordMonoid α), 1,
    by rw [mul_one]; exact congrArg Subtype.val (superlogUnaryElem_mul a pElem),
    unaryModerateNet_logWindowNatNet_ne_one a⟩

/-- Over any nonempty alphabet `α`, right cancellation fails in `GeneralizedWordMonoid α`. -/
theorem exists_mul_right_eq_and_ne {α : Type*} [Nonempty α] :
    ∃ u p q : GeneralizedWordMonoid α, p * u = q * u ∧ p ≠ q := by
  obtain ⟨a⟩ := ‹Nonempty α›
  let pElem : ↥(unarySubmonoid a) :=
    ⟨mkGeneralizedWord (unaryModerateNet a logWindowNatNet),
      mkGeneralizedWord_unaryModerateNet_mem a logWindowNatNet⟩
  exact ⟨(superlogUnaryElem a : GeneralizedWordMonoid α), (pElem : GeneralizedWordMonoid α), 1,
    by rw [one_mul]; exact congrArg Subtype.val (mul_superlogUnaryElem a pElem),
    unaryModerateNet_logWindowNatNet_ne_one a⟩

end Papers.arxiv_2608_20444
