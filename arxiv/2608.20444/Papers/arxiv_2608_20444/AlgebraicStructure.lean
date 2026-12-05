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

public import PaperLib.GroupTheory.Semigroup.GreenRelations
public import Papers.arxiv_2608_20444.Defs

/-!
# Algebraic Structure of the Generalized Word Monoid (`arXiv:2608.20444v1`)

This module develops the foundational algebraic structure of the generalized word monoid
`GeneralizedWordMonoid α` over an alphabet `α` (`arXiv:2608.20444v1`) under standard Lean axioms:
the canonical embedding of the free monoid, the left-compatible asymptotic divisibility preorder
and its failure of antisymmetry and right compatibility, triviality of the group of units,
nontrivial unary and oscillating idempotents, Green's relations and von Neumann regularity, and
the reversal involution.

## Main declarations

* `Papers.«arxiv-2608.20444».iota`, `Papers.«arxiv-2608.20444».iota_injective`,
  `Papers.«arxiv-2608.20444».instCancelMonoidMrangeIota`: canonical injective monoid homomorphism
  `FreeMonoid α →* GeneralizedWordMonoid α` and cancellative monoid structure on its image.
* `Papers.«arxiv-2608.20444».instPreorderGeneralizedWordMonoid`,
  `Papers.«arxiv-2608.20444».exists_le_and_le_and_ne`,
  `Papers.«arxiv-2608.20444».iota_le_iota_iff`,
  `Papers.«arxiv-2608.20444».eq_of_le_of_le_mem_mrange_iota`,
  `Papers.«arxiv-2608.20444».exists_le_and_not_mul_le_mul_right`: left-divisibility preorder on
  `GeneralizedWordMonoid α`, failure of antisymmetry and right compatibility over alphabets with
  at least two letters, and coincidence with the prefix partial order on `iota(α^*)`.
* `Papers.«arxiv-2608.20444».eq_one_of_mul_eq_one`,
  `Papers.«arxiv-2608.20444».instUniqueUnitsGeneralizedWordMonoid`,
  `Papers.«arxiv-2608.20444».unaryIdempotent`: triviality of units and the canonical polynomial
  unary idempotent `[a^{⌊ε⁻¹⌋₊}]`.
* `Papers.«arxiv-2608.20444».greenL_iff_principalLeftIdeal_eq`,
  `Papers.«arxiv-2608.20444».greenR_iff_principalRightIdeal_eq`,
  `Papers.«arxiv-2608.20444».greenJ_iff_principalTwoSidedIdeal_eq`,
  `Papers.«arxiv-2608.20444».greenH_iff_greenL_and_greenR`,
  `Papers.«arxiv-2608.20444».greenD_eq_relComp`,
  `Papers.«arxiv-2608.20444».eq_mul_of_isIdempotentElem_of_greenR`,
  `Papers.«arxiv-2608.20444».eq_mul_of_isIdempotentElem_of_greenL`,
  `Papers.«arxiv-2608.20444».not_greenL_and_not_greenR_iota_of_length_tendsto`,
  `Papers.«arxiv-2608.20444».oscillatingRawNet`, `Papers.«arxiv-2608.20444».oscillatingNet`,
  `Papers.«arxiv-2608.20444».oscillatingClass`: principal-ideal characterizations of Green's
  relations, separation of finite words from unbounded-length idempotents, and the dyadically
  oscillating idempotent.
* `Papers.«arxiv-2608.20444».instStarMulGeneralizedWordMonoid`,
  `Papers.«arxiv-2608.20444».star_mkGeneralizedWord`,
  `Papers.«arxiv-2608.20444».star_iota`,
  `Papers.«arxiv-2608.20444».reversalMulEquiv`,
  `Papers.«arxiv-2608.20444».greenL_iff_greenR_star`,
  `Papers.«arxiv-2608.20444».greenR_iff_greenL_star`: involutive word-reversal anti-automorphism
  exchanging Green's `ℒ` and `ℛ` relations.

## Source correspondence

* `\label{def:iota}`, `\label{prop:iota_injective}` — `iota`, `mkGeneralizedWord_eq_iota_iff`,
  `iota_injective`, `instCancelMonoidMrangeIota`.
* `\label{sec:alg_prop}` (divisibility preorder, antisymmetry, right compatibility, units,
  nontrivial idempotent) — `instPreorderGeneralizedWordMonoid`, `le_iff_greenRLE`,
  `mul_le_mul_left'`, `exists_le_and_le_and_ne`, `exists_le_and_not_mul_le_mul_right`,
  `eq_one_of_mul_eq_one`, `instUniqueUnitsGeneralizedWordMonoid`, `unaryIdempotent`,
  `isIdempotentElem_unaryIdempotent`, `unaryIdempotent_ne_one`.
* `\label{rem:preorder_finite}` — `iota_le_iota_iff`, `eq_of_le_of_le_mem_mrange_iota`,
  `instPartialOrderMrangeIota`.
* `\label{def:regular}`, `\label{rem:idempotents_regular}` — `isVonNeumannRegularElem_iff_exists`,
  `isVonNeumannRegularElem_of_isIdempotentElem`.
* `\label{lem:green_idempotents}` — `eq_mul_of_isIdempotentElem_of_greenR`,
  `eq_mul_of_isIdempotentElem_of_greenL`.
* `\label{prop:green_finite}` — `not_greenL_and_not_greenR_iota_of_length_tendsto`,
  `not_greenL_and_not_greenR_iota_unaryIdempotent`.
* `\label{eq:osc_net}`, `\label{rem:osc_idempotent}` — `oscillatingRawNet`, `oscillatingNet`,
  `oscillatingClass`, `isIdempotentElem_oscillatingClass`,
  `isVonNeumannRegularElem_oscillatingClass`, `oscillatingClass_ne_one`,
  `not_greenL_and_not_greenR_iota_oscillatingClass`.
* `\label{rem:green_interpretation}`, `\label{sec:alg_prop}` (reversal involution) —
  `instStarMulGeneralizedWordMonoid`, `star_mkGeneralizedWord`, `star_iota`,
  `reversalMulEquiv`, `greenL_iff_greenR_star`, `greenR_iff_greenL_star`.
-/

public section

namespace Papers.arxiv_2608_20444

open Filter Topology

/-! ### Private helper lemmas on `Ioc01`, `EReal`, and `FreeMonoid` -/

private noncomputable def mkSmallParam {ε₀ : ℝ} (hε₀ : 0 < ε₀) (c : ℝ) (hc0 : 0 < c)
    (hc1 : c ≤ 1) : Ioc01 :=
  ⟨min (ε₀ / 2) c, lt_min (half_pos hε₀) hc0, (min_le_right _ _).trans hc1⟩

private theorem mkSmallParam_lt {ε₀ : ℝ} (hε₀ : 0 < ε₀) {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ((mkSmallParam hε₀ c hc0 hc1 : Ioc01) : ℝ) < ε₀ :=
  (min_le_left _ _).trans_lt (half_lt_self hε₀)

private theorem mkSmallParam_le_const {ε₀ : ℝ} (hε₀ : 0 < ε₀) {c : ℝ} (hc0 : 0 < c)
    (hc1 : c ≤ 1) : ((mkSmallParam hε₀ c hc0 hc1 : Ioc01) : ℝ) ≤ c :=
  min_le_right _ _

private theorem enat_ereal_le_iff {a b : ℕ∞} :
    ((a : ℕ∞) : EReal) ≤ ((b : ℕ∞) : EReal) ↔ a ≤ b :=
  EReal.coe_ennreal_le_coe_ennreal_iff.trans ENat.toENNReal_le

private theorem ereal_coe_le_enat_natCast_iff {r : ℝ} {k : ℕ} :
    (r : EReal) ≤ (((k : ℕ) : ℕ∞) : EReal) ↔ r ≤ (k : ℝ) := by
  have hk : (((k : ℕ) : ℕ∞) : EReal) = ((k : ℝ) : EReal) := by simp
  rw [hk, EReal.coe_le_coe_iff]

private theorem toList_pow_length {α : Type*} (w : FreeMonoid α) (n : ℕ) :
    (w ^ n).toList.length = n * w.toList.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, FreeMonoid.toList_mul, List.length_append, ih, Nat.succ_mul]

private theorem toList_of_pow_eq_replicate {α : Type*} (a : α) (n : ℕ) :
    (FreeMonoid.of a ^ n).toList = List.replicate n a := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ', ih, List.replicate_succ]

private theorem length_toList_of_pow {α : Type*} (a : α) (n : ℕ) :
    (FreeMonoid.of a ^ n).toList.length = n := by
  simp [toList_of_pow_eq_replicate]

private theorem freeMonoid_mul_left_cancel {α : Type*} {u v w : FreeMonoid α}
    (h : u * v = u * w) : v = w := by
  ext1
  have hlist : u.toList ++ v.toList = u.toList ++ w.toList := by
    simpa only [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList h
  exact List.append_cancel_left hlist

private theorem freeMonoid_mul_right_cancel {α : Type*} {u v w : FreeMonoid α}
    (h : u * w = v * w) : u = v := by
  ext1
  have hlist : u.toList ++ w.toList = v.toList ++ w.toList := by
    simpa only [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList h
  exact List.append_cancel_right hlist

/-! ### 1. Canonical injection of the free monoid -/

/-- Canonical monoid homomorphism `ι : FreeMonoid α →* GeneralizedWordMonoid α` sending each
finite word `w` to the equivalence class of its constant moderate net `(w)_ε`. -/
def iota {α : Type*} : FreeMonoid α →* GeneralizedWordMonoid α :=
  mkGeneralizedWord.comp constModerateNetHom

theorem iota_def {α : Type*} :
    (iota (α := α)) = mkGeneralizedWord.comp constModerateNetHom := by rfl

@[simp, grind =]
theorem iota_apply {α : Type*} (w : FreeMonoid α) :
    iota w = mkGeneralizedWord (constModerateNet w) := by rfl

/-- A moderate word net represents `iota w` if and only if it is eventually equal to `w` as
`ε → 0⁺`. -/
@[grind =]
theorem mkGeneralizedWord_eq_iota_iff {α : Type*} {u : ModerateWordNet α} {w : FreeMonoid α} :
    mkGeneralizedWord u = iota w ↔
      ∃ ε₀ > 0, ∀ ε : Ioc01, (ε : ℝ) < ε₀ → u.1 ε = w := by
  rw [iota_apply, mkGeneralizedWord_eq_constModerateNet_iff]

/-- The canonical monoid homomorphism `iota : FreeMonoid α →* GeneralizedWordMonoid α` is
injective. -/
theorem iota_injective {α : Type*} : Function.Injective (iota (α := α)) := by
  intro u v huv
  rw [iota_apply, mkGeneralizedWord_eq_iota_iff] at huv
  obtain ⟨ε₀, hε₀, hev⟩ := huv
  exact hev (mkSmallParam hε₀ 1 zero_lt_one le_rfl) (mkSmallParam_lt hε₀ zero_lt_one le_rfl)

@[grind =]
theorem iota_inj {α : Type*} {u v : FreeMonoid α} : iota u = iota v ↔ u = v :=
  iota_injective.eq_iff

/-- The embedded image `MonoidHom.mrange (iota (α := α))` of the free monoid inside
`GeneralizedWordMonoid α` is a cancellative monoid. -/
instance instCancelMonoidMrangeIota (α : Type*) :
    CancelMonoid ↥(MonoidHom.mrange (iota (α := α))) where
  __ := (MonoidHom.mrange (iota (α := α))).toMonoid
  mul_left_cancel x y z h := by
    obtain ⟨u, hx⟩ := x.2; obtain ⟨v, hy⟩ := y.2; obtain ⟨w, hz⟩ := z.2
    have hval : iota (u * v) = iota (u * w) := by
      rw [map_mul, map_mul, hx, hy, hz]; exact congrArg Subtype.val h
    exact Subtype.ext (by rw [← hy, ← hz, freeMonoid_mul_left_cancel (iota_injective hval)])
  mul_right_cancel x y z h := by
    obtain ⟨u, hx⟩ := x.2; obtain ⟨v, hy⟩ := y.2; obtain ⟨w, hz⟩ := z.2
    have hval : iota (v * u) = iota (w * u) := by
      rw [map_mul, map_mul, hx, hy, hz]; exact congrArg Subtype.val h
    exact Subtype.ext (by rw [← hy, ← hz, freeMonoid_mul_right_cancel (iota_injective hval)])

/-! ### 2. Asymptotic divisibility preorder -/

/-- Left-divisibility preorder `x ≤ y ↔ ∃ p, y = x * p` on `GeneralizedWordMonoid α`. -/
instance instPreorderGeneralizedWordMonoid (α : Type*) :
    Preorder (GeneralizedWordMonoid α) where
  le x y := ∃ p : GeneralizedWordMonoid α, y = x * p
  le_refl x := ⟨1, (mul_one x).symm⟩
  le_trans x y z := by
    rintro ⟨p, rfl⟩ ⟨q, rfl⟩
    exact ⟨p * q, mul_assoc x p q⟩

theorem le_def {α : Type*} (x y : GeneralizedWordMonoid α) :
    (x ≤ y) = (∃ p : GeneralizedWordMonoid α, y = x * p) := rfl

@[grind =]
theorem le_iff_exists_mul {α : Type*} {x y : GeneralizedWordMonoid α} :
    x ≤ y ↔ ∃ p : GeneralizedWordMonoid α, y = x * p := Iff.rfl

/-- The asymptotic left-divisibility preorder `x ≤ y` coincides with the reverse of Green's right
quasi-order `Semigroup.GreenRLE y x`. -/
theorem le_iff_greenRLE {α : Type*} {x y : GeneralizedWordMonoid α} :
    x ≤ y ↔ Semigroup.GreenRLE y x := by
  rw [le_iff_exists_mul, Semigroup.greenRLE_monoid_iff]
  exact exists_congr fun _ ↦ eq_comm

/-- Left concatenation preserves the asymptotic divisibility preorder on
`GeneralizedWordMonoid α`. -/
theorem mul_le_mul_left' {α : Type*} (x y z : GeneralizedWordMonoid α) :
    x ≤ y → z * x ≤ z * y := by
  rintro ⟨p, rfl⟩
  exact ⟨p, (mul_assoc z x p).symm⟩

/-- Typeclass witness for left-multiplication monotonicity on `GeneralizedWordMonoid α`. -/
instance instMulLeftMonoGeneralizedWordMonoid (α : Type*) :
    MulLeftMono (GeneralizedWordMonoid α) :=
  ⟨fun z _ _ h ↦ mul_le_mul_left' _ _ z h⟩

/-- The identity `1` is the minimum element of `GeneralizedWordMonoid α` under `≤`. -/
theorem one_le_generalizedWord {α : Type*} (x : GeneralizedWordMonoid α) : 1 ≤ x :=
  ⟨x, (one_mul x).symm⟩

/-- Over any alphabet with at least two distinct letters, the asymptotic divisibility preorder on
`GeneralizedWordMonoid α` fails to be antisymmetric: `u = [a^{L(ε)} b]` and
`v = [a^{L(ε)} b a^{L(ε)}]` satisfy `u ≤ v`, `v ≤ u`, and `u ≠ v`. -/
theorem exists_le_and_le_and_ne {α : Type*} [Nontrivial α] :
    ∃ u v : GeneralizedWordMonoid α, u ≤ v ∧ v ≤ u ∧ u ≠ v := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let A : ModerateWordNet α := invWindowPowNet a 1
  let B : ModerateWordNet α := constModerateNet (FreeMonoid.of b)
  let uNet : ModerateWordNet α := A * B
  let vNet : ModerateWordNet α := uNet * A
  refine ⟨mkGeneralizedWord uNet, mkGeneralizedWord vNet, ?_, ?_, ?_⟩
  · exact ⟨mkGeneralizedWord A, by rw [← map_mul]⟩
  · refine ⟨mkGeneralizedWord uNet, ?_⟩
    rw [← map_mul, mkGeneralizedWord_eq_iff, asymptoticWordEquiv_iff]
    intro m
    obtain ⟨ε₀, hε₀, hm⟩ := exists_mul_logb_le_invWindow m
    refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
    have hlen : invWindow ε ≤ (uNet.1 ε).toList.length := by
      simp [uNet, A, B, length_toList_of_pow]
    have hpref : (invWindow ε : ℕ∞) ≤ lcp (uNet.1 ε) ((vNet * uNet).1 ε) := by
      have h1 := length_le_lcp_mul_right (uNet.1 ε) 1 (A.1 ε * uNet.1 ε)
      rw [mul_one] at h1
      have hmul : (vNet * uNet).1 ε = uNet.1 ε * (A.1 ε * uNet.1 ε) := by
        simp [vNet, mul_assoc]
      rw [hmul]
      exact (Nat.cast_le.mpr hlen).trans h1
    have hsuf : (invWindow ε : ℕ∞) ≤ lcs (uNet.1 ε) ((vNet * uNet).1 ε) := by
      have h1 := length_le_lcs_mul_left 1 (vNet.1 ε) (uNet.1 ε)
      rw [one_mul] at h1
      exact (Nat.cast_le.mpr hlen).trans h1
    have hm' : ((m : ℝ) * Real.logb 2 (1 / (ε : ℝ)) : EReal) ≤
        (((invWindow ε : ℕ) : ℕ∞) : EReal) :=
      ereal_coe_le_enat_natCast_iff.mpr (hm ε hε)
    exact hm'.trans (enat_ereal_le_iff.mpr (le_min hpref hsuf))
  · intro heq
    rw [mkGeneralizedWord_eq_iff, asymptoticWordEquiv_iff] at heq
    obtain ⟨ε₀, hε₀, h1⟩ := heq 1
    let ε : Ioc01 := mkSmallParam hε₀ (1 / 2) (by norm_num) (by norm_num)
    have hlt1 : (ε : ℝ) < 1 :=
      (mkSmallParam_le_const hε₀ (by norm_num) (by norm_num)).trans_lt (by norm_num)
    have hlcs : lcs (uNet.1 ε) (vNet.1 ε) = 0 := by
      have hL : invWindow ε = (invWindow ε - 1) + 1 :=
        (Nat.sub_add_cancel (one_le_invWindow ε)).symm
      have hv : vNet.1 ε = (uNet.1 ε * FreeMonoid.of a ^ (invWindow ε - 1)) * FreeMonoid.of a := by
        simp only [vNet, A, ModerateWordNet.mul_apply, invWindowPowNet_apply, one_mul]
        conv_lhs => rw [hL, pow_succ]
        rw [mul_assoc]
      have hu : uNet.1 ε = FreeMonoid.of a ^ invWindow ε * FreeMonoid.of b := by
        simp [uNet, A, B]
      rw [hu, hv]
      exact lcs_mul_of_eq_zero_of_ne hab.symm _ _
    have hbound := h1 ε (mkSmallParam_lt hε₀ (by norm_num) (by norm_num))
    rw [hlcs, min_zero] at hbound
    have h0 : (((0 : ℕ∞) : EReal)) = (((0 : ℕ) : ℕ∞) : EReal) := rfl
    rw [h0] at hbound
    have hbound' : ((1 : ℕ) : ℝ) * Real.logb 2 (1 / (ε : ℝ)) ≤ ((0 : ℕ) : ℝ) :=
      ereal_coe_le_enat_natCast_iff.mp hbound
    push_cast at hbound'
    linarith [logb_two_one_div_pos_of_lt_one hlt1]

/-- Restricted to finite words via `iota`, the asymptotic divisibility preorder coincides with the
classical prefix order on lists. -/
@[grind =]
theorem iota_le_iota_iff {α : Type*} {u v : FreeMonoid α} :
    iota u ≤ iota v ↔ u.toList <+: v.toList := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨r, rfl⟩ := mkGeneralizedWord_surjective p
    have heq : mkGeneralizedWord (constModerateNet u * r) = iota v := by
      rw [map_mul, ← iota_apply, hp.symm]
    obtain ⟨ε₀, hε₀, hev⟩ := mkGeneralizedWord_eq_iota_iff.mp heq
    let ε : Ioc01 := mkSmallParam hε₀ 1 zero_lt_one le_rfl
    have hmul : u * r.1 ε = v := hev ε (mkSmallParam_lt hε₀ zero_lt_one le_rfl)
    exact ⟨(r.1 ε).toList,
      by simpa only [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList hmul⟩
  · rintro ⟨t, ht⟩
    refine ⟨iota (FreeMonoid.ofList t), ?_⟩
    rw [← map_mul]
    congr 1
    ext1
    simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_ofList] using ht.symm

/-- On the embedded free monoid `MonoidHom.mrange (iota (α := α))`, the asymptotic divisibility
preorder is antisymmetric. -/
theorem eq_of_le_of_le_mem_mrange_iota {α : Type*} {x y : GeneralizedWordMonoid α}
    (hx : x ∈ MonoidHom.mrange (iota (α := α))) (hy : y ∈ MonoidHom.mrange (iota (α := α)))
    (hxy : x ≤ y) (hyx : y ≤ x) : x = y := by
  obtain ⟨u, rfl⟩ := hx; obtain ⟨v, rfl⟩ := hy
  have h1 : u.toList <+: v.toList := iota_le_iota_iff.mp hxy
  have h2 : v.toList <+: u.toList := iota_le_iota_iff.mp hyx
  have hlen : u.toList.length = v.toList.length := le_antisymm h1.length_le h2.length_le
  rcases h1 with ⟨t, ht⟩
  have ht_len : t.length = 0 := by
    have := congrArg List.length ht; rw [List.length_append] at this; omega
  rw [List.eq_nil_of_length_eq_zero ht_len, List.append_nil] at ht
  rw [FreeMonoid.ext ht]

/-- Induced partial order on the embedded free monoid `↥(MonoidHom.mrange (iota (α := α)))`. -/
instance instPartialOrderMrangeIota (α : Type*) :
    PartialOrder ↥(MonoidHom.mrange (iota (α := α))) where
  __ := (inferInstance : Preorder ↥(MonoidHom.mrange (iota (α := α))))
  le_antisymm x y hxy hyx := Subtype.ext (eq_of_le_of_le_mem_mrange_iota x.2 y.2 hxy hyx)

/-- For distinct letters `a ≠ b`, `iota (of a * of a)` does not left-divide
`iota (of a * of b * of a)` in `GeneralizedWordMonoid α`. -/
theorem not_iota_mul_self_le_iota_aba {α : Type*} {a b : α} (hab : a ≠ b) :
    ¬ (iota (FreeMonoid.of a * FreeMonoid.of a) ≤
        iota (FreeMonoid.of a * FreeMonoid.of b * FreeMonoid.of a)) := by
  rw [iota_le_iota_iff]
  rintro ⟨t, ht⟩
  have hlist : [a, a] ++ t = [a, b, a] := ht
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hlist
  exact hab hlist.2.1

/-- Over any alphabet with at least two distinct letters, the asymptotic divisibility preorder on
`GeneralizedWordMonoid α` is not compatible with right multiplication. -/
theorem exists_le_and_not_mul_le_mul_right {α : Type*} [Nontrivial α] :
    ∃ u v q : GeneralizedWordMonoid α, u ≤ v ∧ ¬ (u * q ≤ v * q) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  refine ⟨iota (FreeMonoid.of a), iota (FreeMonoid.of a * FreeMonoid.of b),
    iota (FreeMonoid.of a), ⟨iota (FreeMonoid.of b), by rw [← map_mul]⟩, ?_⟩
  rw [← map_mul, ← map_mul]
  exact not_iota_mul_self_le_iota_aba hab

/-! ### 3. Units and nontrivial idempotents -/

/-- The generalized word monoid has no nontrivial invertible factorizations of `1`: if
`x * y = 1`, then `x = 1` and `y = 1`. -/
theorem eq_one_of_mul_eq_one {α : Type*} {x y : GeneralizedWordMonoid α} (h : x * y = 1) :
    x = 1 ∧ y = 1 := by
  induction x using GeneralizedWordMonoid.ind with | mk u =>
  induction y using GeneralizedWordMonoid.ind with | mk v =>
  rw [← map_mul, mkGeneralizedWord_eq_one_iff_eventually_one] at h
  obtain ⟨ε₀, hε₀, hev⟩ := h
  have hnil : ∀ ε : Ioc01, (ε : ℝ) < ε₀ → (u.1 ε).toList ++ (v.1 ε).toList = [] := fun ε hε ↦ by
    simpa only [ModerateWordNet.mul_apply, FreeMonoid.toList_mul, FreeMonoid.toList_one] using
      congrArg FreeMonoid.toList (hev ε hε)
  exact ⟨mkGeneralizedWord_eq_one_iff_eventually_one.mpr ⟨ε₀, hε₀, fun ε hε ↦
      FreeMonoid.ext (List.append_eq_nil_iff.mp (hnil ε hε)).1⟩,
    mkGeneralizedWord_eq_one_iff_eventually_one.mpr ⟨ε₀, hε₀, fun ε hε ↦
      FreeMonoid.ext (List.append_eq_nil_iff.mp (hnil ε hε)).2⟩⟩

/-- The identity `1` is the unique unit of `GeneralizedWordMonoid α`. -/
instance instUniqueUnitsGeneralizedWordMonoid (α : Type*) :
    Unique (GeneralizedWordMonoid α)ˣ where
  default := 1
  uniq u := Units.ext (eq_one_of_mul_eq_one u.val_inv).1

/-- Canonical polynomial-growth unary idempotent `E = [a^{⌊ε⁻¹⌋₊}]` in
`GeneralizedWordMonoid α`. -/
noncomputable def unaryIdempotent {α : Type*} (a : α) : GeneralizedWordMonoid α :=
  mkGeneralizedWord (invWindowPowNet a 1)

theorem unaryIdempotent_def {α : Type*} (a : α) :
    unaryIdempotent a = mkGeneralizedWord (invWindowPowNet a 1) := by rfl

/-- The generalized word `unaryIdempotent a = [a^{⌊ε⁻¹⌋₊}]` is idempotent. -/
theorem isIdempotentElem_unaryIdempotent {α : Type*} (a : α) :
    IsIdempotentElem (unaryIdempotent a) := by
  change unaryIdempotent a * unaryIdempotent a = unaryIdempotent a
  rw [unaryIdempotent_def, ← map_mul]
  have hsq : invWindowPowNet a 1 * invWindowPowNet a 1 = invWindowPowNet a 2 := by
    ext ε : 2
    simp only [ModerateWordNet.mul_apply, invWindowPowNet_apply, one_mul, two_mul, pow_add]
  rw [hsq, mkGeneralizedWord_eq_iff]
  exact (asymptoticWordEquiv_invWindow_double a).symm

/-- For every letter `a : α`, `unaryIdempotent a` is distinct from the identity `1`. -/
theorem unaryIdempotent_ne_one {α : Type*} (a : α) : unaryIdempotent a ≠ 1 := by
  rw [unaryIdempotent_def, ne_eq, mkGeneralizedWord_eq_one_iff_eventually_one]
  rintro ⟨ε₀, hε₀, hev⟩
  let ε : Ioc01 := mkSmallParam hε₀ 1 zero_lt_one le_rfl
  have hlen := congrArg (fun w : FreeMonoid α ↦ w.toList.length)
    (hev ε (mkSmallParam_lt hε₀ zero_lt_one le_rfl))
  simp only [invWindowPowNet_apply, one_mul, length_toList_of_pow, FreeMonoid.toList_one,
    List.length_nil] at hlen
  exact (invWindow_pos ε).ne' hlen

/-! ### 4. Green's relations, regularity, finite words, and oscillating idempotent -/

/-- Principal left ideal characterization of Green's `ℒ`-relation on
`GeneralizedWordMonoid α`. -/
theorem greenL_iff_principalLeftIdeal_eq {α : Type*} {x y : GeneralizedWordMonoid α} :
    Semigroup.GreenL x y ↔
      {z : GeneralizedWordMonoid α | ∃ u, z = u * x} = {z | ∃ u, z = u * y} := by
  rw [Semigroup.greenL_monoid_iff]
  constructor
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    ext z
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨w * u, by rw [hw, ← hu, mul_assoc]⟩,
      fun ⟨w, hw⟩ ↦ ⟨w * v, by rw [hw, ← hv, mul_assoc]⟩⟩
  · intro h
    obtain ⟨u, hu⟩ : x ∈ {z : GeneralizedWordMonoid α | ∃ u, z = u * y} :=
      h ▸ ⟨1, (one_mul x).symm⟩
    obtain ⟨v, hv⟩ : y ∈ {z : GeneralizedWordMonoid α | ∃ u, z = u * x} :=
      h.symm ▸ ⟨1, (one_mul y).symm⟩
    exact ⟨⟨u, hu.symm⟩, ⟨v, hv.symm⟩⟩

/-- Principal right ideal characterization of Green's `ℛ`-relation on
`GeneralizedWordMonoid α`. -/
theorem greenR_iff_principalRightIdeal_eq {α : Type*} {x y : GeneralizedWordMonoid α} :
    Semigroup.GreenR x y ↔
      {z : GeneralizedWordMonoid α | ∃ u, z = x * u} = {z | ∃ u, z = y * u} := by
  rw [Semigroup.greenR_monoid_iff]
  constructor
  · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    ext z
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨u * w, by rw [hw, ← hu, mul_assoc]⟩,
      fun ⟨w, hw⟩ ↦ ⟨v * w, by rw [hw, ← hv, mul_assoc]⟩⟩
  · intro h
    obtain ⟨u, hu⟩ : x ∈ {z : GeneralizedWordMonoid α | ∃ u, z = y * u} :=
      h ▸ ⟨1, (mul_one x).symm⟩
    obtain ⟨v, hv⟩ : y ∈ {z : GeneralizedWordMonoid α | ∃ u, z = x * u} :=
      h.symm ▸ ⟨1, (mul_one y).symm⟩
    exact ⟨⟨u, hu.symm⟩, ⟨v, hv.symm⟩⟩

/-- Principal two-sided ideal characterization of Green's `𝒥`-relation on
`GeneralizedWordMonoid α`. -/
theorem greenJ_iff_principalTwoSidedIdeal_eq {α : Type*} {x y : GeneralizedWordMonoid α} :
    Semigroup.GreenJ x y ↔
      {z : GeneralizedWordMonoid α | ∃ u v, z = u * x * v} = {z | ∃ u v, z = u * y * v} := by
  rw [Semigroup.greenJ_monoid_iff]
  constructor
  · rintro ⟨⟨u₁, v₁, h₁⟩, ⟨u₂, v₂, h₂⟩⟩
    ext z
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨a, b, hz⟩ ↦ ⟨a * u₁, v₁ * b, by rw [hz, ← h₁]; simp only [mul_assoc]⟩,
      fun ⟨a, b, hz⟩ ↦ ⟨a * u₂, v₂ * b, by rw [hz, ← h₂]; simp only [mul_assoc]⟩⟩
  · intro h
    obtain ⟨u₁, v₁, h₁⟩ : x ∈ {z : GeneralizedWordMonoid α | ∃ u v, z = u * y * v} :=
      h ▸ ⟨1, 1, by simp⟩
    obtain ⟨u₂, v₂, h₂⟩ : y ∈ {z : GeneralizedWordMonoid α | ∃ u v, z = u * x * v} :=
      h.symm ▸ ⟨1, 1, by simp⟩
    exact ⟨⟨u₁, v₁, h₁.symm⟩, ⟨u₂, v₂, h₂.symm⟩⟩

/-- Green's `ℋ`-relation on `GeneralizedWordMonoid α` is the intersection of `ℒ` and `ℛ`. -/
@[grind =]
theorem greenH_iff_greenL_and_greenR {α : Type*} {x y : GeneralizedWordMonoid α} :
    Semigroup.GreenH x y ↔ Semigroup.GreenL x y ∧ Semigroup.GreenR x y :=
  Semigroup.greenH_iff

/-- Green's `𝒟`-relation on `GeneralizedWordMonoid α` equals both relational compositions
`ℒ ∘ ℛ` and `ℛ ∘ ℒ`. -/
theorem greenD_eq_relComp (α : Type*) :
    (Semigroup.GreenD : GeneralizedWordMonoid α → GeneralizedWordMonoid α → Prop) =
      Relation.Comp Semigroup.GreenL Semigroup.GreenR ∧
      (Semigroup.GreenD : GeneralizedWordMonoid α → GeneralizedWordMonoid α → Prop) =
        Relation.Comp Semigroup.GreenR Semigroup.GreenL :=
  ⟨funext₂ fun _ _ ↦ propext Semigroup.greenD_iff,
    funext₂ fun _ _ ↦ propext (Semigroup.greenD_iff.trans Semigroup.exists_greenL_and_greenR_iff)⟩

/-- The `ℒ`-class of `1` in `GeneralizedWordMonoid α` is `{1}`. -/
@[grind =]
theorem greenL_one_iff_eq_one {α : Type*} {x : GeneralizedWordMonoid α} :
    Semigroup.GreenL x 1 ↔ x = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨_, v, hv⟩ := Semigroup.greenL_monoid_iff.mp h
    exact (eq_one_of_mul_eq_one hv).2
  · rintro rfl; exact Semigroup.GreenL.refl _

/-- The `ℛ`-class of `1` in `GeneralizedWordMonoid α` is `{1}`. -/
@[grind =]
theorem greenR_one_iff_eq_one {α : Type*} {x : GeneralizedWordMonoid α} :
    Semigroup.GreenR x 1 ↔ x = 1 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨_, v, hv⟩ := Semigroup.greenR_monoid_iff.mp h
    exact (eq_one_of_mul_eq_one hv).1
  · rintro rfl; exact Semigroup.GreenR.refl _

/-- For every letter `a : α`, `unaryIdempotent a` is not `ℒ`-related to `1`. -/
theorem not_greenL_unaryIdempotent_one {α : Type*} (a : α) :
    ¬ Semigroup.GreenL (unaryIdempotent a) 1 := by
  rw [greenL_one_iff_eq_one]
  exact unaryIdempotent_ne_one a

/-- For every letter `a : α`, `unaryIdempotent a` is not `ℛ`-related to `1`. -/
theorem not_greenR_unaryIdempotent_one {α : Type*} (a : α) :
    ¬ Semigroup.GreenR (unaryIdempotent a) 1 := by
  rw [greenR_one_iff_eq_one]
  exact unaryIdempotent_ne_one a

/-- Explicit equation characterization of von Neumann regular elements `∃ y, x * y * x = x` in
`GeneralizedWordMonoid α`. -/
theorem isVonNeumannRegularElem_iff_exists {α : Type*} {x : GeneralizedWordMonoid α} :
    IsVonNeumannRegularElem x ↔ ∃ y : GeneralizedWordMonoid α, x * y * x = x := by
  simp only [isVonNeumannRegularElem_iff, isInnerInverse_iff]

/-- Every idempotent in `GeneralizedWordMonoid α` is von Neumann regular. -/
theorem isVonNeumannRegularElem_of_isIdempotentElem {α : Type*} {e : GeneralizedWordMonoid α}
    (he : IsIdempotentElem e) : IsVonNeumannRegularElem e :=
  he.isVonNeumannRegularElem

/-- For every letter `a : α`, `unaryIdempotent a` is von Neumann regular. -/
theorem isVonNeumannRegularElem_unaryIdempotent {α : Type*} (a : α) :
    IsVonNeumannRegularElem (unaryIdempotent a) :=
  (isIdempotentElem_unaryIdempotent a).isVonNeumannRegularElem

/-- An idempotent `e ∈ GeneralizedWordMonoid α` acts as a left identity on every element `x` in
its `ℛ`-class. -/
theorem eq_mul_of_isIdempotentElem_of_greenR {α : Type*} {e x : GeneralizedWordMonoid α}
    (he : IsIdempotentElem e) (h : Semigroup.GreenR e x) : x = e * x :=
  (he.mul_eq_right_of_greenRLE (Semigroup.greenR_iff.mp h).2).symm

/-- An idempotent `e ∈ GeneralizedWordMonoid α` acts as a right identity on every element `x` in
its `ℒ`-class. -/
theorem eq_mul_of_isIdempotentElem_of_greenL {α : Type*} {e x : GeneralizedWordMonoid α}
    (he : IsIdempotentElem e) (h : Semigroup.GreenL e x) : x = x * e :=
  (he.mul_eq_left_of_greenLLE (Semigroup.greenL_iff.mp h).2).symm

/-- No embedded finite word `iota w` is `ℒ`- or `ℛ`-related to an idempotent represented by a
moderate net whose word length tends to `+∞` as `ε → 0⁺`. -/
theorem not_greenL_and_not_greenR_iota_of_length_tendsto {α : Type*} (w : FreeMonoid α)
    {u : ModerateWordNet α} (he : IsIdempotentElem (mkGeneralizedWord u))
    (hlen : Filter.Tendsto (fun ε : Ioc01 ↦ (u.1 ε).toList.length) atZeroIoc Filter.atTop) :
    ¬ Semigroup.GreenL (iota w) (mkGeneralizedWord u) ∧
      ¬ Semigroup.GreenR (iota w) (mkGeneralizedWord u) := by
  have hev_pos : ∀ᶠ ε : Ioc01 in atZeroIoc, 1 ≤ (u.1 ε).toList.length :=
    hlen.eventually_ge_atTop 1
  constructor
  · intro hL
    have hmul : iota w = iota w * mkGeneralizedWord u :=
      eq_mul_of_isIdempotentElem_of_greenL he hL.symm
    have hmul' : mkGeneralizedWord (constModerateNet w * u) = iota w := by
      rw [map_mul, ← iota_apply, ← hmul]
    obtain ⟨ε₀, hε₀, heq⟩ := mkGeneralizedWord_eq_iota_iff.mp hmul'
    have hev_zero : ∀ᶠ ε : Ioc01 in atZeroIoc, (u.1 ε).toList.length = 0 := by
      refine eventually_atZeroIoc_iff.mpr ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
      have hlen_eq := congrArg (fun z : FreeMonoid α ↦ z.toList.length) (heq ε hε)
      simp only [ModerateWordNet.mul_apply, constModerateNet_apply, FreeMonoid.toList_mul,
        List.length_append] at hlen_eq
      omega
    obtain ⟨ε, h1, h0⟩ := (hev_pos.and hev_zero).exists
    omega
  · intro hR
    have hmul : iota w = mkGeneralizedWord u * iota w :=
      eq_mul_of_isIdempotentElem_of_greenR he hR.symm
    have hmul' : mkGeneralizedWord (u * constModerateNet w) = iota w := by
      rw [map_mul, ← iota_apply, ← hmul]
    obtain ⟨ε₀, hε₀, heq⟩ := mkGeneralizedWord_eq_iota_iff.mp hmul'
    have hev_zero : ∀ᶠ ε : Ioc01 in atZeroIoc, (u.1 ε).toList.length = 0 := by
      refine eventually_atZeroIoc_iff.mpr ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
      have hlen_eq := congrArg (fun z : FreeMonoid α ↦ z.toList.length) (heq ε hε)
      simp only [ModerateWordNet.mul_apply, constModerateNet_apply, FreeMonoid.toList_mul,
        List.length_append] at hlen_eq
      omega
    obtain ⟨ε, h1, h0⟩ := (hev_pos.and hev_zero).exists
    omega

/-- No embedded finite word `iota w` is `ℒ`- or `ℛ`-related to `unaryIdempotent a`. -/
theorem not_greenL_and_not_greenR_iota_unaryIdempotent {α : Type*} (w : FreeMonoid α) (a : α) :
    ¬ Semigroup.GreenL (iota w) (unaryIdempotent a) ∧
      ¬ Semigroup.GreenR (iota w) (unaryIdempotent a) := by
  rw [unaryIdempotent_def]
  refine not_greenL_and_not_greenR_iota_of_length_tendsto w
    (isIdempotentElem_unaryIdempotent a) ?_
  simpa only [invWindowPowNet_apply, one_mul, length_toList_of_pow] using
    tendsto_invWindow_atZeroIoc

/-- Raw dyadically oscillating word net alternating between `(a b)^{⌊ε⁻¹⌋₊}` when
`⌊log₂(1 / ε)⌋₊` is even and `(b a)^{⌊ε⁻¹⌋₊}` when `⌊log₂(1 / ε)⌋₊` is odd. -/
noncomputable def oscillatingRawNet {α : Type*} (a b : α) (ε : Ioc01) : FreeMonoid α :=
  if Even (logWindow ε) then
    (FreeMonoid.of a * FreeMonoid.of b) ^ invWindow ε
  else
    (FreeMonoid.of b * FreeMonoid.of a) ^ invWindow ε

theorem oscillatingRawNet_def {α : Type*} (a b : α) (ε : Ioc01) :
    oscillatingRawNet a b ε =
      if Even (logWindow ε) then
        (FreeMonoid.of a * FreeMonoid.of b) ^ invWindow ε
      else
        (FreeMonoid.of b * FreeMonoid.of a) ^ invWindow ε := by rfl

/-- Value of `oscillatingRawNet a b ε` on even logarithmic windows. -/
theorem oscillatingRawNet_of_even {α : Type*} (a b : α) {ε : Ioc01} (h : Even (logWindow ε)) :
    oscillatingRawNet a b ε = (FreeMonoid.of a * FreeMonoid.of b) ^ invWindow ε := by
  simp [oscillatingRawNet_def, h]

/-- Value of `oscillatingRawNet a b ε` on odd logarithmic windows. -/
theorem oscillatingRawNet_of_odd {α : Type*} (a b : α) {ε : Ioc01} (h : Odd (logWindow ε)) :
    oscillatingRawNet a b ε = (FreeMonoid.of b * FreeMonoid.of a) ^ invWindow ε := by
  simp [oscillatingRawNet_def, Nat.not_even_iff_odd.mpr h]

/-- Every word `oscillatingRawNet a b ε` has exact length `2 * invWindow ε`. -/
@[simp, grind =]
theorem length_toList_oscillatingRawNet {α : Type*} (a b : α) (ε : Ioc01) :
    (oscillatingRawNet a b ε).toList.length = 2 * invWindow ε := by
  rw [oscillatingRawNet_def]
  split_ifs <;> simp [toList_pow_length, Nat.mul_comm]

/-- The dyadically oscillating net `oscillatingRawNet a b` has linear length growth in `ε⁻¹` and
is therefore moderate. -/
theorem isModerateWordNet_oscillatingRawNet {α : Type*} (a b : α) :
    IsModerateWordNet (oscillatingRawNet a b) :=
  isModerateWordNet_of_length_le_invWindow 2 0 fun ε ↦ by simp

/-- Bundled moderate word net `(w_ε)` of the dyadically oscillating word. -/
noncomputable def oscillatingNet {α : Type*} (a b : α) : ModerateWordNet α :=
  ⟨oscillatingRawNet a b, isModerateWordNet_oscillatingRawNet a b⟩

theorem oscillatingNet_def {α : Type*} (a b : α) :
    oscillatingNet a b = ⟨oscillatingRawNet a b, isModerateWordNet_oscillatingRawNet a b⟩ := by rfl

@[simp, grind =]
theorem oscillatingNet_apply {α : Type*} (a b : α) (ε : Ioc01) :
    (oscillatingNet a b).1 ε = oscillatingRawNet a b ε := by rfl

/-- Generalized word `W = [(w_ε)]` represented by the dyadically oscillating net. -/
noncomputable def oscillatingClass {α : Type*} (a b : α) : GeneralizedWordMonoid α :=
  mkGeneralizedWord (oscillatingNet a b)

theorem oscillatingClass_def {α : Type*} (a b : α) :
    oscillatingClass a b = mkGeneralizedWord (oscillatingNet a b) := by rfl

/-- The dyadically oscillating generalized word `oscillatingClass a b` is idempotent. -/
theorem isIdempotentElem_oscillatingClass {α : Type*} (a b : α) :
    IsIdempotentElem (oscillatingClass a b) := by
  change oscillatingClass a b * oscillatingClass a b = oscillatingClass a b
  rw [oscillatingClass_def, ← map_mul, mkGeneralizedWord_eq_iff, asymptoticWordEquiv_iff]
  intro m
  obtain ⟨ε₀, hε₀, hm⟩ := exists_mul_logb_le_invWindow m
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  let w : FreeMonoid α := oscillatingRawNet a b ε
  have hwlen : invWindow ε ≤ w.toList.length := by simp [w]; omega
  have hpref : (invWindow ε : ℕ∞) ≤ lcp (w * w) w := by
    have h1 := length_le_lcp_mul_right w w 1; rw [mul_one] at h1
    exact (Nat.cast_le.mpr hwlen).trans h1
  have hsuf : (invWindow ε : ℕ∞) ≤ lcs (w * w) w := by
    have h1 := length_le_lcs_mul_left w 1 w; rw [one_mul] at h1
    exact (Nat.cast_le.mpr hwlen).trans h1
  have hm' : ((m : ℝ) * Real.logb 2 (1 / (ε : ℝ)) : EReal) ≤
      (((invWindow ε : ℕ) : ℕ∞) : EReal) := ereal_coe_le_enat_natCast_iff.mpr (hm ε hε)
  simpa only [ModerateWordNet.mul_apply, oscillatingNet_apply, w] using
    hm'.trans (enat_ereal_le_iff.mpr (le_min hpref hsuf))

/-- The oscillating generalized word `oscillatingClass a b` is von Neumann regular. -/
theorem isVonNeumannRegularElem_oscillatingClass {α : Type*} (a b : α) :
    IsVonNeumannRegularElem (oscillatingClass a b) :=
  (isIdempotentElem_oscillatingClass a b).isVonNeumannRegularElem

/-- The oscillating generalized word `oscillatingClass a b` is distinct from `1`. -/
theorem oscillatingClass_ne_one {α : Type*} (a b : α) : oscillatingClass a b ≠ 1 := by
  rw [oscillatingClass_def, ne_eq, mkGeneralizedWord_eq_one_iff_eventually_one]
  rintro ⟨ε₀, hε₀, hev⟩
  let ε : Ioc01 := mkSmallParam hε₀ 1 zero_lt_one le_rfl
  have hlen := congrArg (fun w : FreeMonoid α ↦ w.toList.length)
    (hev ε (mkSmallParam_lt hε₀ zero_lt_one le_rfl))
  simp only [oscillatingNet_apply, length_toList_oscillatingRawNet, FreeMonoid.toList_one,
    List.length_nil] at hlen
  exact (Nat.mul_pos zero_lt_two (invWindow_pos ε)).ne' hlen

/-- No embedded finite word `iota w` is `ℒ`- or `ℛ`-related to `oscillatingClass a b`. -/
theorem not_greenL_and_not_greenR_iota_oscillatingClass {α : Type*} (w : FreeMonoid α)
    (a b : α) :
    ¬ Semigroup.GreenL (iota w) (oscillatingClass a b) ∧
      ¬ Semigroup.GreenR (iota w) (oscillatingClass a b) := by
  rw [oscillatingClass_def]
  refine not_greenL_and_not_greenR_iota_of_length_tendsto w
    (isIdempotentElem_oscillatingClass a b) ?_
  simp only [oscillatingNet_apply, length_toList_oscillatingRawNet]
  exact Filter.tendsto_atTop_mono (fun ε ↦ Nat.le_mul_of_pos_left _ zero_lt_two)
    tendsto_invWindow_atZeroIoc

/-! ### 5. Reversal involution -/

/-- Word reversal descends to an involutive anti-automorphism (`StarMul`) on
`GeneralizedWordMonoid α`. -/
instance instStarMulGeneralizedWordMonoid (α : Type*) :
    StarMul (GeneralizedWordMonoid α) where
  star := GeneralizedWordMonoid.lift (fun u ↦ mkGeneralizedWord (star u)) fun _ _ h ↦
    mkGeneralizedWord_eq_iff.mpr h.star
  star_involutive x := by
    induction x using GeneralizedWordMonoid.ind with | mk u =>
    change mkGeneralizedWord (star (star u)) = mkGeneralizedWord u; rw [star_star]
  star_mul x y := by
    induction x using GeneralizedWordMonoid.ind with | mk u =>
    induction y using GeneralizedWordMonoid.ind with | mk v =>
    rw [← map_mul]
    change mkGeneralizedWord (star (u * v)) =
      mkGeneralizedWord (star v) * mkGeneralizedWord (star u)
    rw [star_mul, map_mul]

@[simp, grind =]
theorem star_mkGeneralizedWord {α : Type*} (u : ModerateWordNet α) :
    star (mkGeneralizedWord u) = mkGeneralizedWord (star u) := by rfl

/-- The canonical injection `iota` intertwines word reversal on `FreeMonoid α` and
`GeneralizedWordMonoid α`. -/
@[grind =]
theorem star_iota {α : Type*} (w : FreeMonoid α) : star (iota w) = iota (star w) := by simp

/-- Multiplicative equivalence between `GeneralizedWordMonoid α` and its opposite monoid
`(GeneralizedWordMonoid α)ᵐᵒᵖ` induced by word reversal. -/
def reversalMulEquiv (α : Type*) :
    GeneralizedWordMonoid α ≃* (GeneralizedWordMonoid α)ᵐᵒᵖ := starMulEquiv

theorem reversalMulEquiv_def (α : Type*) : reversalMulEquiv α = starMulEquiv := by rfl

@[simp, grind =]
theorem reversalMulEquiv_apply {α : Type*} (x : GeneralizedWordMonoid α) :
    reversalMulEquiv α x = MulOpposite.op (star x) := by rfl

@[simp, grind =]
theorem reversalMulEquiv_symm_apply {α : Type*} (x : (GeneralizedWordMonoid α)ᵐᵒᵖ) :
    (reversalMulEquiv α).symm x = star x.unop := by
  apply (reversalMulEquiv α).injective
  rw [MulEquiv.apply_symm_apply, reversalMulEquiv_apply, star_star, MulOpposite.op_unop]

/-- Word reversal exchanges Green's `ℒ` and `ℛ` relations on `GeneralizedWordMonoid α`. -/
@[grind =]
theorem greenL_iff_greenR_star {α : Type*} {u v : GeneralizedWordMonoid α} :
    Semigroup.GreenL u v ↔ Semigroup.GreenR (star u) (star v) := by
  rw [← (reversalMulEquiv α).greenL_iff, reversalMulEquiv_apply, reversalMulEquiv_apply,
    Semigroup.greenL_op_iff_greenR]

/-- Word reversal exchanges Green's `ℛ` and `ℒ` relations on `GeneralizedWordMonoid α`. -/
@[grind =]
theorem greenR_iff_greenL_star {α : Type*} {u v : GeneralizedWordMonoid α} :
    Semigroup.GreenR u v ↔ Semigroup.GreenL (star u) (star v) := by
  rw [← (reversalMulEquiv α).greenR_iff, reversalMulEquiv_apply, reversalMulEquiv_apply,
    Semigroup.greenR_op_iff_greenL]

end Papers.arxiv_2608_20444
