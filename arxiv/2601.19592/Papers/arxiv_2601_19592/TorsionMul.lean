module

/- Source paper attribution (adapted work):
   Adapted from: Salvatore Tringali and Weihao Yan, "Torsion groups and the
   Bienvenu--Geroldinger conjecture", arXiv:2601.19592,
   https://arxiv.org/abs/2601.19592 (published in Bull. Lond. Math. Soc. 58 (2026),
   No. 7, e70439, DOI: 10.1112/blms.70439). Copyright (c) 2026 Salvatore Tringali
   and Weihao Yan, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2601_19592.Order
public import Papers.arxiv_2601_19592.PairPow
public import Papers.arxiv_2601_19592.Pullback
public import Papers.arxiv_2601_19592.PullbackPowers

/-!
# Multiplicativity Alternative for the Pullback on Torsion Elements

This module formalizes Lemma 4.5 from Section 4
(`04_properties_of_pullback.tex`) of Salvatore Tringali and Weihao Yan, "Torsion groups and the
Bienvenu--Geroldinger conjecture" (`arXiv:2601.19592`), proving under standard Lean axioms that
for any isomorphism $f : \mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^* \mathcal{P}_{\mathrm{fin}, 1}(K)$
between reduced finitary power monoids of cancellative monoids and any torsion elements
$x, y \in H$, either $\mathrm{pullback}(f)(xy) = \mathrm{pullback}(f)(x)\,\mathrm{pullback}(f)(y)$
or $x^2 y^2 = 1_H$.

## Main declarations

- `Papers.arxiv_2601_19592.pullback_mul_eq_or_sq_mul_sq_eq_one`: if $H$ and $K$ are cancellative
  monoids, $f : \mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^* \mathcal{P}_{\mathrm{fin}, 1}(K)$, and
  $x, y \in H$ are torsion elements, then either
  $\mathrm{pullback}(f)(xy) = \mathrm{pullback}(f)(x)\,\mathrm{pullback}(f)(y)$ or
  $x^2 y^2 = 1_H$.

## Source correspondence

- `04_properties_of_pullback.tex` (`arXiv:2601.19592`, Section 4):
  - Lemma 4.5, including Claims A--E
    ( through ):
    `Papers.arxiv_2601_19592.pullback_mul_eq_or_sq_mul_sq_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_19592

open ReducedFinPowerMonoid

section TorsionMultiplicativity

private def opEquiv (M : Type*) [Monoid M] :
    ReducedFinPowerMonoid Mᵐᵒᵖ ≃* (ReducedFinPowerMonoid M)ᵐᵒᵖ where
  toFun X := MulOpposite.op
    ⟨MulOpposite.unop '' (X : Set Mᵐᵒᵖ), X.coe_finite.image _, ⟨1, X.one_mem, rfl⟩⟩
  invFun Y :=
    ⟨MulOpposite.op '' ((MulOpposite.unop Y : ReducedFinPowerMonoid M) : Set M),
      (MulOpposite.unop Y).coe_finite.image _, ⟨1, (MulOpposite.unop Y).one_mem, rfl⟩⟩
  left_inv X := SetLike.coe_injective (by
    change MulOpposite.op '' (MulOpposite.unop '' (X : Set Mᵐᵒᵖ)) = (X : Set Mᵐᵒᵖ)
    ext a
    simp only [Set.mem_image]
    exact ⟨by rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩; simpa using hc,
      fun ha ↦ ⟨MulOpposite.unop a, ⟨a, ha, rfl⟩, MulOpposite.op_unop a⟩⟩)
  right_inv Y := MulOpposite.unop_injective (SetLike.coe_injective (by
    change MulOpposite.unop '' (MulOpposite.op '' ((MulOpposite.unop Y : ReducedFinPowerMonoid M) :
      Set M)) = ((MulOpposite.unop Y : ReducedFinPowerMonoid M) : Set M)
    ext a
    simp))
  map_mul' X₁ X₂ := MulOpposite.unop_injective (SetLike.coe_injective (by
    ext z
    change z ∈ MulOpposite.unop '' ((X₁ * X₂ : ReducedFinPowerMonoid Mᵐᵒᵖ) : Set Mᵐᵒᵖ) ↔
      z ∈ (⟨MulOpposite.unop '' (X₂ : Set Mᵐᵒᵖ), X₂.coe_finite.image _, ⟨1, X₂.one_mem, rfl⟩⟩ *
        ⟨MulOpposite.unop '' (X₁ : Set Mᵐᵒᵖ), X₁.coe_finite.image _, ⟨1, X₁.one_mem, rfl⟩⟩ :
          ReducedFinPowerMonoid M)
    simp only [Set.mem_image, SetLike.mem_coe, mem_mul]
    constructor
    · rintro ⟨w, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨MulOpposite.unop b, ⟨b, hb, rfl⟩, MulOpposite.unop a, ⟨a, ha, rfl⟩, rfl⟩
    · rintro ⟨b', ⟨b, hb, rfl⟩, a', ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, rfl⟩))

private lemma opEquiv_pair {M : Type*} [Monoid M] (x : M) :
    opEquiv M (pair (MulOpposite.op x)) = MulOpposite.op (pair x) :=
  MulOpposite.unop_injective (SetLike.coe_injective (by
    ext z
    change z ∈ MulOpposite.unop '' ((pair (MulOpposite.op x) : ReducedFinPowerMonoid Mᵐᵒᵖ) :
      Set Mᵐᵒᵖ) ↔ z ∈ (pair x : ReducedFinPowerMonoid M)
    simp only [Set.mem_image, SetLike.mem_coe, mem_pair_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rcases hw with hw | hw <;> rw [hw]
      exacts [Or.inl rfl, Or.inr rfl]
    · rintro (hz | hz)
      · exact ⟨1, Or.inl rfl, hz.symm⟩
      · exact ⟨MulOpposite.op x, Or.inr rfl, hz.symm⟩))

private def mulEquivOp {H K : Type*} [Monoid H] [Monoid K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) :
    ReducedFinPowerMonoid Hᵐᵒᵖ ≃* ReducedFinPowerMonoid Kᵐᵒᵖ :=
  (opEquiv H).trans (f.op.trans (opEquiv K).symm)

private lemma pullback_mulEquivOp {H K : Type*} [Monoid H] [Monoid K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K) (x : H) :
    pullback (mulEquivOp f) (MulOpposite.op x) = MulOpposite.op (pullback f x) := by
  apply pair_inj.mp
  rw [← map_pair_eq_pair_pullback]
  apply (opEquiv K).injective
  simp only [mulEquivOp, MulEquiv.trans_apply, MulEquiv.apply_symm_apply, opEquiv_pair]
  change MulOpposite.op (f (pair x)) = MulOpposite.op (pair (pullback f x))
  rw [map_pair_eq_pair_pullback]

private lemma elemOrder_op {M : Type*} [Monoid M] (x : M) :
    elemOrder (MulOpposite.op x) = elemOrder x := by
  have hpow : ∀ k : ℕ, opEquiv M (pair (MulOpposite.op x) ^ k) =
      MulOpposite.op (pair x ^ k) := fun k ↦ by
    rw [map_pow, opEquiv_pair, MulOpposite.op_pow]
  have hset : {k : ℕ | 1 ≤ k ∧ pair (MulOpposite.op x) ^ k = pair (MulOpposite.op x) ^ (k - 1)} =
      {k : ℕ | 1 ≤ k ∧ pair x ^ k = pair x ^ (k - 1)} := by
    ext k
    simp only [Set.mem_ofPred_eq]
    constructor <;> rintro ⟨hk, heq⟩
    · refine ⟨hk, MulOpposite.op_injective ?_⟩
      simpa only [hpow] using congrArg (opEquiv M) heq
    · refine ⟨hk, (opEquiv M).injective ?_⟩
      rw [hpow, hpow, heq]
  cases h : elemOrder x with
  | coe n =>
    rw [elemOrder_eq_coe_iff_isLeast_pair_pow_eq] at h ⊢
    rwa [hset]
  | top =>
    rw [elemOrder_eq_top_iff, isTorsionElem_iff_exists_pair_pow_eq]
    rintro ⟨k, hk, hkeq⟩
    have hkx : pair x ^ k = pair x ^ (k - 1) := MulOpposite.op_injective (by
      simpa only [hpow] using congrArg (opEquiv M) hkeq)
    exact elemOrder_eq_top_iff.mp h
      (isTorsionElem_iff_exists_pair_pow_eq.mpr ⟨k, hk, hkx⟩)

private def unitOp {M : Type*} [Monoid M] (u : Mˣ) : Mᵐᵒᵖˣ where
  val := MulOpposite.op u.1
  inv := MulOpposite.op u.2
  val_inv := by rw [← MulOpposite.op_mul, u.inv_val, MulOpposite.op_one]
  inv_val := by rw [← MulOpposite.op_mul, u.val_inv, MulOpposite.op_one]

private lemma unitOp_zpow_val {M : Type*} [Monoid M] (u : Mˣ) (c : ℤ) :
    ((unitOp u ^ c : Mᵐᵒᵖˣ) : Mᵐᵒᵖ) = MulOpposite.op ((u ^ c : Mˣ) : M) := by
  have hnat : ∀ k : ℕ, unitOp u ^ k = unitOp (u ^ k) := fun k ↦ by
    induction k with
    | zero =>
      ext
      simp [unitOp]
    | succ k ih =>
      ext
      rw [pow_succ', ih, Units.val_mul]
      change MulOpposite.op (u : M) * MulOpposite.op ((u ^ k : Mˣ) : M) =
        MulOpposite.op ((u ^ (k + 1) : Mˣ) : M)
      rw [← MulOpposite.op_mul, ← Units.val_mul, ← pow_succ]
  cases c with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, hnat]
    rfl
  | negSucc k =>
    rw [zpow_negSucc, zpow_negSucc, hnat]
    rfl

private lemma unit_zpow_eq_pow_mod {M : Type*} [Monoid M] {u : Mˣ} {x : M} {n : ℕ}
    (hu : (u : M) = x) (hn : 0 < n) (hxn : x ^ n = 1) (c : ℤ) :
    ((u ^ c : Mˣ) : M) = x ^ (c % (n : ℤ)).toNat := by
  have hun : u ^ (n : ℤ) = 1 := Units.ext (by
    rw [zpow_natCast, Units.val_pow_eq_pow_val, hu, hxn, Units.val_one])
  have hmod_nonneg : 0 ≤ c % (n : ℤ) := Int.emod_nonneg c (Int.natCast_ne_zero.mpr hn.ne')
  set k : ℕ := (c % (n : ℤ)).toNat
  have hk_cast : (k : ℤ) = c % (n : ℤ) := Int.toNat_of_nonneg hmod_nonneg
  have hdiv : (n : ℤ) * (c / (n : ℤ)) + (k : ℤ) = c := by
    rw [hk_cast, Int.mul_ediv_add_emod]
  have huc : u ^ c = u ^ (k : ℤ) := by
    rw [← hdiv, zpow_add, zpow_mul, hun, one_zpow, one_mul]
  rw [huc, zpow_natCast, Units.val_pow_eq_pow_val, hu]

private lemma pair_mul_pair_pow_eq_of_pow_eq_one {M : Type*} [Monoid M] {a b : M} {n : ℕ}
    (hn : 0 < n) (hbn : b ^ n = 1) (j : ℕ) :
    pair (a * b ^ j) * (pair b) ^ n = pair a * (pair b) ^ n := by
  ext z
  simp only [mem_mul, mem_pair_iff, mem_pair_pow_iff]
  constructor
  · rintro ⟨u, hu, v, ⟨t, ht, rfl⟩, rfl⟩
    rcases hu with hu | hu <;> rw [hu]
    · exact ⟨1, Or.inl rfl, b ^ t, ⟨t, ht, rfl⟩, rfl⟩
    · refine ⟨a, Or.inr rfl, b ^ ((j + t) % n), ⟨(j + t) % n, (Nat.mod_lt _ hn).le, rfl⟩, ?_⟩
      rw [mul_assoc, ← pow_add]
      conv_rhs => rw [← Nat.div_add_mod (j + t) n, pow_add, pow_mul, hbn, one_pow, one_mul]
  · rintro ⟨u, hu, v, ⟨t, ht, rfl⟩, rfl⟩
    rcases hu with hu | hu <;> rw [hu]
    · exact ⟨1, Or.inl rfl, b ^ t, ⟨t, ht, rfl⟩, rfl⟩
    · let q : ℕ := (n - j % n + t) % n
      refine ⟨a * b ^ j, Or.inr rfl, b ^ q, ⟨q, (Nat.mod_lt _ hn).le, rfl⟩, ?_⟩
      rw [mul_assoc, ← pow_add]
      congr 1
      have hj_le : j % n ≤ n := (Nat.mod_lt j hn).le
      have hmod : (j + q) % n = t % n := by
        dsimp only [q]
        calc (j + (n - j % n + t) % n) % n
            = (j % n + (n - j % n + t) % n % n) % n := Nat.add_mod _ _ _
          _ = (j % n + (n - j % n + t) % n) % n := by rw [Nat.mod_mod]
          _ = (j % n % n + (n - j % n + t) % n) % n := by rw [Nat.mod_mod]
          _ = (j % n + (n - j % n + t)) % n := (Nat.add_mod _ _ _).symm
          _ = (n + t) % n := by rw [← add_assoc, Nat.add_sub_cancel' hj_le]
          _ = t % n := Nat.add_mod_left n t
      have h1 : b ^ (j + q) = b ^ ((j + q) % n) := by
        conv_lhs => rw [← Nat.div_add_mod (j + q) n, pow_add, pow_mul, hbn, one_pow, one_mul]
      have h2 : b ^ t = b ^ (t % n) := by
        conv_lhs => rw [← Nat.div_add_mod t n, pow_add, pow_mul, hbn, one_pow, one_mul]
      rw [h1, h2, hmod]

private lemma pullback_mul_eq_mul_pow_right {H K : Type*} [Monoid H] [Monoid K]
    [IsCancelMul H] [IsCancelMul K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K)
    {x y : H} {ux uy : Hˣ} {n r s : ℕ}
    (hux : (ux : H) = x) (huy : (uy : H) = y)
    (hn_pos : 0 < n) (hyn : y ^ n = 1)
    (hr_ge : 2 ≤ r) (hxrs : x ^ r = y ^ s)
    (hdiv_r : ∀ c d : ℤ, ((ux ^ c : Hˣ) : H) = ((uy ^ d : Hˣ) : H) → (r : ℤ) ∣ c)
    (hnot_y : ∀ c : ℤ, y ≠ ((ux ^ c : Hˣ) : H))
    (hnot_x : ∀ d : ℤ, x ≠ ((uy ^ d : Hˣ) : H))
    (hne : pullback f (x * y) ≠ pullback f x * pullback f y) :
    ∃ j : ℕ, 2 ≤ j ∧ j < n ∧ pullback f (x * y) = pullback f x * (pullback f y) ^ j := by
  set a : K := pullback f x
  set b : K := pullback f y
  have hbn : b ^ n = 1 := by rw [← pullback_pow, hyn, pullback_one]
  have hpair_eq := pair_pow_mul_pair_mul_pair_pow_eq_left (by omega : 1 ≤ r) hxrs
  have hpair_eqK : (pair a) ^ (r - 1) * pair (pullback f (x * y)) * (pair b) ^ s =
      (pair a) ^ r * (pair b) ^ (s + 1) := by
    simpa only [map_mul, map_pair_pow, map_pair_eq_pair_pullback] using congrArg f hpair_eq
  have hmem : pullback f (x * y) ∈ (pair a) ^ r * (pair b) ^ (s + 1) := by
    rw [← hpair_eqK]
    refine mem_mul.mpr ⟨1 * pullback f (x * y),
      mem_mul.mpr ⟨1, ((pair a) ^ (r - 1)).one_mem, pullback f (x * y),
        mem_pair_iff.mpr (Or.inr rfl), rfl⟩,
      1, ((pair b) ^ s).one_mem, by rw [one_mul, mul_one]⟩
  obtain ⟨u, hu, v, hv, hmul⟩ := mem_mul.mp hmem
  obtain ⟨i, hi_le, rfl⟩ := mem_pair_pow_iff.mp hu
  obtain ⟨j₀, _, rfl⟩ := mem_pair_pow_iff.mp hv
  have hnot_i0 : i ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul, ← pullback_pow] at hmul
    have hxy : x * y = y ^ j₀ := (pullback f).injective hmul.symm
    have hx_eq : x = ((uy ^ ((j₀ : ℤ) - 1) : Hˣ) : H) := by
      have h1 : ux * uy = uy ^ (j₀ : ℤ) := Units.ext (by
        rw [Units.val_mul, hux, huy, hxy, zpow_natCast, Units.val_pow_eq_pow_val, huy])
      have h2 : ux = uy ^ ((j₀ : ℤ) - 1) := by
        rw [sub_eq_add_neg, zpow_add, zpow_neg, zpow_one, ← h1, mul_inv_cancel_right]
      exact hux.symm.trans (congrArg Units.val h2)
    exact hnot_x ((j₀ : ℤ) - 1) hx_eq
  have hK_eq : pair (pullback f (x * y)) * (pair b) ^ n = pair (a ^ i) * (pair b) ^ n := by
    rw [← hmul]
    exact pair_mul_pair_pow_eq_of_pow_eq_one hn_pos hbn j₀
  have hH_eq : pair (x * y) * (pair y) ^ n = pair (x ^ i) * (pair y) ^ n := by
    apply f.injective
    simpa only [map_mul, map_pair_eq_pair_pullback, map_pair_pow, pullback_pow] using hK_eq
  have hxi_mem : x ^ i ∈ pair (x * y) * (pair y) ^ n := by
    rw [hH_eq]
    exact mem_mul.mpr ⟨x ^ i, mem_pair_iff.mpr (Or.inr rfl), 1, ((pair y) ^ n).one_mem, mul_one _⟩
  obtain ⟨w, hw, z, hz, hwz⟩ := mem_mul.mp hxi_mem
  obtain ⟨k, _, rfl⟩ := mem_pair_pow_iff.mp hz
  have hi_eq1 : i = 1 := by
    rcases mem_pair_iff.mp hw with hw1 | hwxy
    · rw [hw1, one_mul] at hwz
      have hdvd : (r : ℤ) ∣ (i : ℤ) := by
        apply hdiv_r (i : ℤ) (k : ℤ)
        rw [zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
          hux, huy, hwz]
      have hdvd_nat : r ∣ i := Int.ofNat_dvd.mp hdvd
      have hir : i = r := by
        have hle : r ≤ i := Nat.le_of_dvd (Nat.pos_of_ne_zero hnot_i0) hdvd_nat
        omega
      subst hir
      have hg_eq : pullback f (x * y) = pullback f (y ^ (s + j₀)) := by
        rw [← hmul, ← pullback_pow, hxrs, pullback_pow, ← pow_add, pullback_pow]
      have hxy : x * y = y ^ (s + j₀) := (pullback f).injective hg_eq
      have hx_eq : x = ((uy ^ (((s + j₀ : ℕ) : ℤ) - 1) : Hˣ) : H) := by
        have h1 : ux * uy = uy ^ ((s + j₀ : ℕ) : ℤ) := Units.ext (by
          rw [Units.val_mul, hux, huy, hxy, zpow_natCast, Units.val_pow_eq_pow_val, huy])
        have h2 : ux = uy ^ (((s + j₀ : ℕ) : ℤ) - 1) := by
          rw [sub_eq_add_neg, zpow_add, zpow_neg, zpow_one, ← h1, mul_inv_cancel_right]
        exact hux.symm.trans (congrArg Units.val h2)
      exact False.elim (hnot_x _ hx_eq)
    · rw [hwxy] at hwz
      have hi_pos : 1 ≤ i := Nat.pos_of_ne_zero hnot_i0
      have hxi : x * x ^ (i - 1) = x * y ^ (k + 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hi_pos, ← hwz, mul_assoc, pow_succ']
      have hxi' : x ^ (i - 1) = y ^ (k + 1) := mul_left_cancel hxi
      have hdvd : (r : ℤ) ∣ ((i - 1 : ℕ) : ℤ) := by
        apply hdiv_r ((i - 1 : ℕ) : ℤ) ((k + 1 : ℕ) : ℤ)
        rw [zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
          hux, huy, hxi']
      have hdvd_nat : r ∣ i - 1 := Int.ofNat_dvd.mp hdvd
      by_cases hi1 : i - 1 = 0
      · omega
      · have hle : r ≤ i - 1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hi1) hdvd_nat
        omega
  subst hi_eq1
  rw [pow_one] at hmul
  let j : ℕ := j₀ % n
  have hj_lt : j < n := Nat.mod_lt j₀ hn_pos
  have hbj : b ^ j₀ = b ^ j := by
    conv_lhs => rw [← Nat.div_add_mod j₀ n, pow_add, pow_mul, hbn, one_pow, one_mul]
  rw [hbj] at hmul
  have hj_ne0 : j ≠ 0 := by
    intro hj0
    rw [hj0, pow_zero, mul_one] at hmul
    have hxy : x * y = x := (pullback f).injective hmul.symm
    have hy1 : y = 1 := mul_left_cancel (hxy.trans (mul_one x).symm)
    have hnot1 : y ≠ ((ux ^ (0 : ℤ) : Hˣ) : H) := hnot_y 0
    rw [zpow_zero, Units.val_one] at hnot1
    exact hnot1 hy1
  have hj_ne1 : j ≠ 1 := by
    intro hj1
    rw [hj1, pow_one] at hmul
    exact hne hmul.symm
  exact ⟨j, by omega, hj_lt, hmul.symm⟩

private lemma eq_sub_two_right {H K : Type*} [Monoid H] [Monoid K]
    [IsCancelMul H] [IsCancelMul K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K)
    {x y : H} {ux uy : Hˣ} {m n r s j ℓ : ℕ}
    (hux : (ux : H) = x) (huy : (uy : H) = y)
    (hm_pos : 0 < m) (hn_pos : 0 < n) (hxm : x ^ m = 1) (hyn : y ^ n = 1)
    (hordx : elemOrder x = (m : ℕ∞)) (hordy : elemOrder y = (n : ℕ∞))
    (hr_ge : 2 ≤ r) (hs_le : s ≤ n) (hxrs : x ^ r = y ^ s)
    (hdiv_r : ∀ c d : ℤ, ((ux ^ c : Hˣ) : H) = ((uy ^ d : Hˣ) : H) → (r : ℤ) ∣ c)
    (hnot_y : ∀ c : ℤ, y ≠ ((ux ^ c : Hˣ) : H))
    (hj_ge : 2 ≤ j) (hj_lt : j < n) (hℓ_ge : 2 ≤ ℓ) (hℓ_lt : ℓ < m)
    (hg_j : pullback f (x * y) = pullback f x * (pullback f y) ^ j)
    (hg_ℓ : pullback f (x * y) = (pullback f x) ^ ℓ * pullback f y) :
    s = n - 2 := by
  set a : K := pullback f x
  set b : K := pullback f y
  have ham : a ^ m = 1 := by rw [← pullback_pow, hxm, pullback_one]
  have hbn : b ^ n = 1 := by rw [← pullback_pow, hyn, pullback_one]
  have hordb : elemOrder b = (n : ℕ∞) := (elemOrder_pullback f y).trans hordy
  -- Claim D: s ≤ n - 2
  have haℓb : a ^ (ℓ - 1) = b ^ (j - 1) := by
    have heq : a * (a ^ (ℓ - 1) * b) = a * (b ^ (j - 1) * b) := by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ ℓ), ← hg_ℓ, hg_j,
        ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ j)]
    exact mul_right_cancel (mul_left_cancel heq)
  have hxℓy : x ^ (ℓ - 1) = y ^ (j - 1) := by
    apply (pullback f).injective
    rw [pullback_pow, pullback_pow]
    exact haℓb
  have hr_dvd_ℓ : r ∣ ℓ - 1 := Int.ofNat_dvd.mp <| hdiv_r ((ℓ - 1 : ℕ) : ℤ) ((j - 1 : ℕ) : ℤ) (by
    rw [zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
      hux, huy, hxℓy])
  have hr_le_m2 : r ≤ m - 2 := (Nat.le_of_dvd (by omega) hr_dvd_ℓ).trans (by omega)
  have hs_ne_n : s ≠ n := by
    rintro rfl
    rw [hyn] at hxrs
    have hm_dvd_r : m ∣ r :=
      (pow_eq_one_iff_dvd_of_isRegular (IsRegular.all x) hordx).mp hxrs
    have hm_le_r : m ≤ r := Nat.le_of_dvd (by omega) hm_dvd_r
    omega
  have hs_ne_n1 : s ≠ n - 1 := by
    rintro rfl
    have hy_eq : y = ((ux ^ (-(r : ℤ)) : Hˣ) : H) := by
      have h1 : uy ^ (n - 1) * uy = 1 := Units.ext (by
        rw [Units.val_mul, Units.val_pow_eq_pow_val, huy, ← pow_succ,
          Nat.sub_add_cancel hn_pos, hyn, Units.val_one])
      have h2 : ux ^ r * uy = 1 := by
        have hxru : ux ^ r = uy ^ (n - 1) := Units.ext (by
          rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hux, huy, hxrs])
        rwa [hxru]
      have h3 : uy = ux ^ (-(r : ℤ)) := by
        rw [zpow_neg, zpow_natCast]
        exact eq_inv_of_mul_eq_one_right h2
      exact huy.symm.trans (congrArg Units.val h3)
    exact hnot_y (-(r : ℤ)) hy_eq
  have hs_le_n2 : s ≤ n - 2 := by omega
  -- Claim E: s = n - 2
  have hpair_eq := pair_pow_mul_pair_mul_pair_pow_eq_left (by omega : 1 ≤ r) hxrs
  have hpair_eqK : (pair a) ^ (r - 1) * pair (a * b ^ j) * (pair b) ^ s =
      (pair a) ^ r * (pair b) ^ (s + 1) := by
    simpa only [map_mul, map_pair_pow, map_pair_eq_pair_pullback, hg_j] using congrArg f hpair_eq
  have hbj_sub : ∀ d ≤ s, ∃ t ≤ s + 1, b ^ (j + d) = b ^ t := by
    intro d hd
    have hmem : a * b ^ (j + d) ∈ (pair a) ^ r * (pair b) ^ (s + 1) := by
      rw [← hpair_eqK]
      refine mem_mul.mpr ⟨1 * (a * b ^ j),
        mem_mul.mpr ⟨1, ((pair a) ^ (r - 1)).one_mem, a * b ^ j,
          mem_pair_iff.mpr (Or.inr rfl), rfl⟩,
        b ^ d, mem_pair_pow_iff.mpr ⟨d, hd, rfl⟩, by rw [one_mul, mul_assoc, ← pow_add]⟩
    obtain ⟨w, hw, z, hz, hwz⟩ := mem_mul.mp hmem
    obtain ⟨k, hk_le, rfl⟩ := mem_pair_pow_iff.mp hw
    obtain ⟨t, ht_le, rfl⟩ := mem_pair_pow_iff.mp hz
    have hk_eq1 : k = 1 := by
      have ha_tor : IsTorsionElem a :=
        elemOrder_ne_top_iff.mp (by
          rw [elemOrder_pullback, hordx]; exact ENat.natCast_ne_top m)
      have hb_tor : IsTorsionElem b :=
        elemOrder_ne_top_iff.mp (by rw [hordb]; exact ENat.natCast_ne_top n)
      obtain ⟨ua, hua⟩ := ha_tor.isUnit_of_isRegular (IsRegular.all a)
      obtain ⟨ub, hub⟩ := hb_tor.isUnit_of_isRegular (IsRegular.all b)
      have hu_eq : ua ^ ((k : ℤ) - 1) = ub ^ (((j + d : ℕ) : ℤ) - (t : ℤ)) := by
        have h1 : ua ^ (k : ℤ) * ub ^ (t : ℤ) = ua * ub ^ ((j + d : ℕ) : ℤ) := Units.ext (by
          rw [Units.val_mul, Units.val_mul, zpow_natCast, zpow_natCast, zpow_natCast,
            Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
            hua, hub, hwz])
        have h2 : ua ^ ((k : ℤ) - 1) * ub ^ (t : ℤ) = ub ^ ((j + d : ℕ) : ℤ) := by
          rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg, zpow_one, mul_assoc, h1,
            inv_mul_cancel_left]
        calc ua ^ ((k : ℤ) - 1)
            = ua ^ ((k : ℤ) - 1) * ub ^ (t : ℤ) * (ub ^ (t : ℤ))⁻¹ :=
              (mul_inv_cancel_right _ _).symm
          _ = ub ^ ((j + d : ℕ) : ℤ) * (ub ^ (t : ℤ))⁻¹ := by rw [h2]
          _ = ub ^ (((j + d : ℕ) : ℤ) - (t : ℤ)) := by rw [sub_eq_add_neg, zpow_add, zpow_neg]
      have hmod_x : ((ua ^ ((k : ℤ) - 1) : Kˣ) : K) =
          a ^ (((k : ℤ) - 1) % (m : ℤ)).toNat :=
        unit_zpow_eq_pow_mod hua hm_pos ham ((k : ℤ) - 1)
      have hmod_y : ((ub ^ (((j + d : ℕ) : ℤ) - (t : ℤ)) : Kˣ) : K) =
          b ^ ((((j + d : ℕ) : ℤ) - (t : ℤ)) % (n : ℤ)).toNat :=
        unit_zpow_eq_pow_mod hub hn_pos hbn (((j + d : ℕ) : ℤ) - (t : ℤ))
      have hpow_H : x ^ (((k : ℤ) - 1) % (m : ℤ)).toNat =
          y ^ ((((j + d : ℕ) : ℤ) - (t : ℤ)) % (n : ℤ)).toNat := by
        apply (pullback f).injective
        rw [pullback_pow, pullback_pow, ← hmod_x, ← hmod_y, hu_eq]
      have hux_eq : ((ux ^ ((k : ℤ) - 1) : Hˣ) : H) =
          ((uy ^ (((j + d : ℕ) : ℤ) - (t : ℤ)) : Hˣ) : H) := by
        rw [unit_zpow_eq_pow_mod hux hm_pos hxm, unit_zpow_eq_pow_mod huy hn_pos hyn, hpow_H]
      have hdvd : (r : ℤ) ∣ (k : ℤ) - 1 := hdiv_r _ _ hux_eq
      obtain ⟨q, hq⟩ := hdvd
      have hq0 : q = 0 := by
        by_contra hne0
        rcases lt_or_gt_of_ne hne0 with hlt | hgt
        · have h1 : (r : ℤ) * q ≤ (r : ℤ) * (-1) :=
            Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
        · have h1 : (r : ℤ) * 1 ≤ (r : ℤ) * q :=
            Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
          omega
      subst hq0
      omega
    subst hk_eq1
    rw [pow_one] at hwz
    exact ⟨t, ht_le, (mul_left_cancel hwz).symm⟩
  have hjs_ge : n ≤ j + s := by
    by_contra hlt
    obtain ⟨t, ht_le, hbt⟩ := hbj_sub s le_rfl
    have hne := pow_injective_on_Iio_elemOrder (a := b) (i := t) (j := j + s)
      (by omega) (by rw [hordb]; exact Nat.cast_lt.mpr (by omega))
    exact hne hbt.symm
  obtain ⟨t, ht_le, hbt⟩ := hbj_sub (n - 1 - j) (by omega)
  have hj_add : j + (n - 1 - j) = n - 1 := by omega
  rw [hj_add] at hbt
  have hteq : t = n - 1 := by
    by_contra hne
    have hlt : t < n - 1 := by omega
    have hne' := pow_injective_on_Iio_elemOrder (a := b) (i := t) (j := n - 1)
      hlt (by rw [hordb]; exact Nat.cast_lt.mpr (by omega))
    exact hne' hbt.symm
  omega

/-- If $H$ and $K$ are cancellative monoids, $f : \mathcal{P}_{\mathrm{fin}, 1}(H) \simeq^*
\mathcal{P}_{\mathrm{fin}, 1}(K)$, and $x, y \in H$ are torsion elements, then either
$\mathrm{pullback}(f)(xy) = \mathrm{pullback}(f)(x)\,\mathrm{pullback}(f)(y)$ or
$x^2 y^2 = 1_H$. -/
theorem pullback_mul_eq_or_sq_mul_sq_eq_one {H K : Type*} [Monoid H] [Monoid K]
    [IsCancelMul H] [IsCancelMul K]
    (f : ReducedFinPowerMonoid H ≃* ReducedFinPowerMonoid K)
    {x y : H} (hx : IsTorsionElem x) (hy : IsTorsionElem y) :
    pullback f (x * y) = pullback f x * pullback f y ∨ x ^ 2 * y ^ 2 = 1 := by
  by_cases hmul : pullback f (x * y) = pullback f x * pullback f y
  · exact Or.inl hmul
  · right
    set m : ℕ := orderOf x
    set n : ℕ := orderOf y
    have hx_fin : IsOfFinOrder x := hx.isOfFinOrder_of_isRegular (IsRegular.all x)
    have hy_fin : IsOfFinOrder y := hy.isOfFinOrder_of_isRegular (IsRegular.all y)
    have hm_pos : 0 < m := hx_fin.orderOf_pos
    have hn_pos : 0 < n := hy_fin.orderOf_pos
    have hxm : x ^ m = 1 := pow_orderOf_eq_one x
    have hyn : y ^ n = 1 := pow_orderOf_eq_one y
    have hordx : elemOrder x = (m : ℕ∞) :=
      elemOrder_eq_orderOf_of_isRegular (IsRegular.all x) hx
    have hordy : elemOrder y = (n : ℕ∞) :=
      elemOrder_eq_orderOf_of_isRegular (IsRegular.all y) hy
    obtain ⟨ux, uy, r, u, s, v, hux, huy, hr_pos, hr_le, hu_pos, hu_le, hs_pos, hs_le,
      hv_pos, hv_le, hxrs, hxuv, hdiv⟩ :=
      exists_minimal_pow_eq_of_isRegular_isTorsionElem
        (IsRegular.all x) (IsRegular.all y) hx hy
    rw [hordx, Nat.cast_le] at hr_le hu_le
    rw [hordy, Nat.cast_le] at hs_le hv_le
    -- Claim A: y ≠ x^c and x ≠ y^d for all c, d ∈ ℤ
    have hnot_y : ∀ c : ℤ, y ≠ ((ux ^ c : Hˣ) : H) := by
      intro c hyc
      rw [unit_zpow_eq_pow_mod hux hm_pos hxm c] at hyc
      apply hmul
      rw [hyc, ← pow_succ', pullback_pow, pow_succ', pullback_pow]
    have hnot_x : ∀ d : ℤ, x ≠ ((uy ^ d : Hˣ) : H) := by
      intro d hxd
      rw [unit_zpow_eq_pow_mod huy hn_pos hyn d] at hxd
      apply hmul
      rw [hxd, ← pow_succ, pullback_pow, pow_succ, pullback_pow]
    -- Claim B: r ≥ 2 and v ≥ 2
    have hr_ge : 2 ≤ r := by
      by_contra hlt
      have hr1 : r = 1 := by omega
      subst hr1
      rw [pow_one] at hxrs
      exact hnot_x (s : ℤ) (by
        rw [zpow_natCast, Units.val_pow_eq_pow_val, huy]; exact hxrs)
    have hv_ge : 2 ≤ v := by
      by_contra hlt
      have hv1 : v = 1 := by omega
      subst hv1
      rw [pow_one] at hxuv
      exact hnot_y (u : ℤ) (by
        rw [zpow_natCast, Units.val_pow_eq_pow_val, hux]; exact hxuv.symm)
    -- Claim C (right, and left via MulOpposite)
    obtain ⟨j, hj_ge, hj_lt, hg_j⟩ :=
      pullback_mul_eq_mul_pow_right f hux huy hn_pos hyn hr_ge hxrs
        (fun c d hcd ↦ (hdiv c d hcd).1) hnot_y hnot_x hmul
    have hux_op : ((unitOp ux : Hᵐᵒᵖˣ) : Hᵐᵒᵖ) = MulOpposite.op x := by
      change MulOpposite.op (ux : H) = MulOpposite.op x
      rw [hux]
    have huy_op : ((unitOp uy : Hᵐᵒᵖˣ) : Hᵐᵒᵖ) = MulOpposite.op y := by
      change MulOpposite.op (uy : H) = MulOpposite.op y
      rw [huy]
    have hxm_op : (MulOpposite.op x) ^ m = 1 := by
      rw [← MulOpposite.op_pow, hxm, MulOpposite.op_one]
    have hyn_op : (MulOpposite.op y) ^ n = 1 := by
      rw [← MulOpposite.op_pow, hyn, MulOpposite.op_one]
    have hxuv_op : (MulOpposite.op y) ^ v = (MulOpposite.op x) ^ u := by
      rw [← MulOpposite.op_pow, ← MulOpposite.op_pow, hxuv]
    have hdiv_op : ∀ c d : ℤ, ((unitOp uy ^ c : Hᵐᵒᵖˣ) : Hᵐᵒᵖ) =
        ((unitOp ux ^ d : Hᵐᵒᵖˣ) : Hᵐᵒᵖ) → (v : ℤ) ∣ c := by
      intro c d hcd
      rw [unitOp_zpow_val, unitOp_zpow_val] at hcd
      exact (hdiv d c (MulOpposite.op_injective hcd).symm).2
    have hnot_x_op : ∀ c : ℤ, MulOpposite.op x ≠ ((unitOp uy ^ c : Hᵐᵒᵖˣ) : Hᵐᵒᵖ) := by
      intro c hc
      rw [unitOp_zpow_val] at hc
      exact hnot_x c (MulOpposite.op_injective hc)
    have hnot_y_op : ∀ d : ℤ, MulOpposite.op y ≠ ((unitOp ux ^ d : Hᵐᵒᵖˣ) : Hᵐᵒᵖ) := by
      intro d hd
      rw [unitOp_zpow_val] at hd
      exact hnot_y d (MulOpposite.op_injective hd)
    have hne_op : pullback (mulEquivOp f) (MulOpposite.op y * MulOpposite.op x) ≠
        pullback (mulEquivOp f) (MulOpposite.op y) *
          pullback (mulEquivOp f) (MulOpposite.op x) := by
      rw [← MulOpposite.op_mul, pullback_mulEquivOp, pullback_mulEquivOp, pullback_mulEquivOp,
        ← MulOpposite.op_mul]
      exact fun h ↦ hmul (MulOpposite.op_injective h)
    obtain ⟨ℓ, hℓ_ge, hℓ_lt, hg_ℓ_op⟩ :=
      pullback_mul_eq_mul_pow_right (mulEquivOp f) huy_op hux_op hm_pos hxm_op hv_ge hxuv_op
        hdiv_op hnot_x_op hnot_y_op hne_op
    have hg_ℓ : pullback f (x * y) = (pullback f x) ^ ℓ * pullback f y := by
      rw [← MulOpposite.op_mul, pullback_mulEquivOp, pullback_mulEquivOp, pullback_mulEquivOp,
        ← MulOpposite.op_pow, ← MulOpposite.op_mul] at hg_ℓ_op
      exact MulOpposite.op_injective hg_ℓ_op
    -- Claims D and E (right, and left via MulOpposite)
    have hs_eq : s = n - 2 :=
      eq_sub_two_right f hux huy hm_pos hn_pos hxm hyn hordx hordy hr_ge hs_le hxrs
        (fun c d hcd ↦ (hdiv c d hcd).1) hnot_y hj_ge hj_lt hℓ_ge hℓ_lt hg_j hg_ℓ
    have hg_j_op : pullback (mulEquivOp f) (MulOpposite.op y * MulOpposite.op x) =
        (pullback (mulEquivOp f) (MulOpposite.op y)) ^ j *
          pullback (mulEquivOp f) (MulOpposite.op x) := by
      rw [← MulOpposite.op_mul, pullback_mulEquivOp, pullback_mulEquivOp, pullback_mulEquivOp,
        ← MulOpposite.op_pow, ← MulOpposite.op_mul, hg_j]
    have hu_eq : u = m - 2 :=
      eq_sub_two_right (mulEquivOp f) huy_op hux_op hn_pos hm_pos hyn_op hxm_op
        ((elemOrder_op y).trans hordy) ((elemOrder_op x).trans hordx) hv_ge hu_le hxuv_op
        hdiv_op hnot_x_op hℓ_ge hℓ_lt hj_ge hj_lt hg_ℓ_op hg_j_op
    have hm_ge2 : 2 ≤ m := by omega
    have hn_ge2 : 2 ≤ n := by omega
    have hyv_inv : ((ux ^ (-2 : ℤ) : Hˣ) : H) = ((uy ^ (v : ℤ) : Hˣ) : H) := by
      have h1 : ux ^ (m - 2) * ux ^ (2 : ℕ) = 1 := Units.ext (by
        rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hux, ← pow_add,
          Nat.sub_add_cancel hm_ge2, hxm, Units.val_one])
      have h2 : ux ^ (m - 2) = ux ^ (-2 : ℤ) := by
        rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
        exact eq_inv_of_mul_eq_one_left h1
      rw [← h2, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hux, huy, ← hu_eq,
        hxuv]
    have hr_dvd2 : r ∣ 2 := by
      have hd := (hdiv (-2) (v : ℤ) hyv_inv).1
      exact Int.ofNat_dvd.mp (dvd_neg.mp hd)
    have hr2 : r = 2 := by
      have hle : r ≤ 2 := Nat.le_of_dvd (by omega) hr_dvd2
      omega
    subst hr2
    rw [hs_eq] at hxrs
    calc x ^ 2 * y ^ 2 = y ^ (n - 2) * y ^ 2 := by rw [hxrs]
      _ = y ^ n := by rw [← pow_add, Nat.sub_add_cancel hn_ge2]
      _ = 1 := hyn

end TorsionMultiplicativity

end Papers.arxiv_2601_19592
