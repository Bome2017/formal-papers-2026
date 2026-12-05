module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah MacAulay, "Group Theory of the
   Kolakoski Sequence", arXiv:2605.14234, https://arxiv.org/abs/2605.14234. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14234.Automaton
public import PaperLib.GroupTheory.SpecificGroups.GeneralizedDihedral

/-!
# Dihedral Structure, Recursive Maps `ψ_n` and `Δ_n`, and the Group `J_n^{p,q}`

This module formalizes Section 3.2 (after `[p]_n`, `[q]_n`) and the modulo-2 specialization from
Section 4 of Noah MacAulay's preprint *"Group Theory of the Kolakoski Sequence"*
(`arXiv:2605.14234`):

1. **Dihedral target `Dih m`**:
   - Realized canonically on `GeneralizedDihedral (Multiplicative (ZMod m))` (`Dih m`), with
     tuple constructor `mkDih`, projections `dihF` and `dihX`, multiplication/inversion laws,
     and involutive automorphisms `phiDih` / `phiDihEquiv`
     (`Φ((f, x)) = (f, δ(f=1)(p+q)(p-q)-x)`).
2. **Dyadic modular arithmetic (`twiceCast`, `isUnit_sum_pow_two`)**:
   - Doubling embedding `twiceCast : ZMod (2 ^ k) →+ ZMod (2 ^ (k + 1))` and unit invertibility
     of `p + q` modulo `2 ^ k` whenever `Odd (p + q)`.
3. **Recursive invariants and subgroup `J_n^{p,q}`**:
   - `psiVal p q n : AutOp n → ZMod (2 ^ (n / 2))`,
     `deltaVal p q n : AutOp n → Dih (2 ^ (n / 2))`, and membership predicate `IsInJ p q n`.
   - Equation (4) (`\label{defin}`): `isInJ_even_iff`.
   - Theorem 1: `JGroup p q hpq n` is a subgroup of `AutOp n`, and `psiHom` and `deltaHom` are
     group homomorphisms on `JGroup p q hpq n`.
   - Lemma 2 (`\label{mod}`) and its modulo-2 specialization (`psiVal_mod_half`, `psiModTwo`,
     `psiModTwo_eq_add`).

## Main declarations

- `Papers.arxiv_2605_14234.Dih`, `Papers.arxiv_2605_14234.mkDih`,
  `Papers.arxiv_2605_14234.dihF`, `Papers.arxiv_2605_14234.dihX`,
  `Papers.arxiv_2605_14234.phiDih`, `Papers.arxiv_2605_14234.phiDihEquiv`
- `Papers.arxiv_2605_14234.twiceCast`, `Papers.arxiv_2605_14234.isUnit_sum_pow_two`
- `Papers.arxiv_2605_14234.psiVal`, `Papers.arxiv_2605_14234.deltaVal`,
  `Papers.arxiv_2605_14234.IsInJ`, `Papers.arxiv_2605_14234.isInJ_even_iff`
- `Papers.arxiv_2605_14234.JGroup`, `Papers.arxiv_2605_14234.leftSub_mem_JGroup`,
  `Papers.arxiv_2605_14234.rightSub_mem_JGroup`, `Papers.arxiv_2605_14234.psiHom`,
  `Papers.arxiv_2605_14234.deltaHom`, `Papers.arxiv_2605_14234.psiVal_mod_half`,
  `Papers.arxiv_2605_14234.psiModTwo`, `Papers.arxiv_2605_14234.psiModTwo_eq_add`

## Source correspondence

- `kolakoski.tex` (`arXiv:2605.14234`):
  - Section 3.2 Definitions 6–11, `\label{group}`, Equation (4) (`\label{defin}`), Theorem 1,
    and Lemma 2 (`\label{mod}`).
  - Section 4 modulo-2 lemma (`kolakoski.tex` line 752).
-/

@[expose] public section

namespace Papers.arxiv_2605_14234

/-! ### 1. Dihedral Group `Dih m` and Involution `Φ` -/

section DihedralTarget

/-- Dihedral group `D_{2m}` of order `2m`, realized canonically on
`GeneralizedDihedral (Multiplicative (ZMod m))` with elements `(f, x)` for `f : ZMod 2` and
`x : ZMod m` satisfying `(f₁, x₁)(f₂, x₂) = (f₁ + f₂, x₁ + (-1)^{f₁} x₂)`. -/
abbrev Dih (m : ℕ) : Type :=
  GeneralizedDihedral (Multiplicative (ZMod m))

/-- Construct an element `(f, x) : Dih m` from `f : ZMod 2` and `x : ZMod m`. -/
def mkDih {m : ℕ} (f : ZMod 2) (x : ZMod m) : Dih m :=
  ⟨Multiplicative.ofAdd x, Multiplicative.ofAdd f⟩

/-- Reflection-parity coordinate `d_f : ZMod 2` of `d : Dih m`. -/
def dihF {m : ℕ} (d : Dih m) : ZMod 2 :=
  Multiplicative.toAdd d.right

/-- Rotation coordinate `d_x : ZMod m` of `d : Dih m`. -/
def dihX {m : ℕ} (d : Dih m) : ZMod m :=
  Multiplicative.toAdd d.left

@[simp, grind =] theorem dihF_mkDih {m : ℕ} (f : ZMod 2) (x : ZMod m) :
    dihF (mkDih f x) = f := rfl

@[simp, grind =] theorem dihX_mkDih {m : ℕ} (f : ZMod 2) (x : ZMod m) :
    dihX (mkDih f x) = x := rfl

@[simp, grind =] theorem mkDih_eta {m : ℕ} (d : Dih m) : mkDih (dihF d) (dihX d) = d :=
  SemidirectProduct.ext rfl rfl

/-- Extensionality for `Dih m` via `dihF` and `dihX`. -/
theorem ext_dih {m : ℕ} {d₁ d₂ : Dih m} (hf : dihF d₁ = dihF d₂) (hx : dihX d₁ = dihX d₂) :
    d₁ = d₂ :=
  SemidirectProduct.ext hx hf

@[simp, grind =] theorem mkDih_one (m : ℕ) : mkDih (m := m) 0 0 = 1 := rfl
@[simp, grind =] theorem dihF_one (m : ℕ) : dihF (1 : Dih m) = 0 := rfl
@[simp, grind =] theorem dihX_one (m : ℕ) : dihX (1 : Dih m) = 0 := rfl

private lemma zmod2_cases (f : ZMod 2) : f = 0 ∨ f = 1 := by
  fin_cases f
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Exact multiplication rule `(f₁, x₁)(f₂, x₂) = (f₁ + f₂, x₁ + (-1)^{f₁} x₂)` in `Dih m`. -/
@[simp, grind =]
theorem mkDih_mul {m : ℕ} (f₁ f₂ : ZMod 2) (x₁ x₂ : ZMod m) :
    mkDih f₁ x₁ * mkDih f₂ x₂ =
      mkDih (f₁ + f₂) (if f₁ = 0 then x₁ + x₂ else x₁ - x₂) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_cases f₁ with rfl | rfl
  · refine ext_dih ?_ ?_
    · change Multiplicative.toAdd (1 * Multiplicative.ofAdd f₂) = 0 + f₂
      simp
    · change Multiplicative.toAdd (Multiplicative.ofAdd x₁ *
        GeneralizedDihedral.action (Multiplicative (ZMod m)) 1 (Multiplicative.ofAdd x₂)) =
        if (0 : ZMod 2) = 0 then x₁ + x₂ else x₁ - x₂
      simp
  · refine ext_dih ?_ ?_
    · change Multiplicative.toAdd (Multiplicative.ofAdd 1 * Multiplicative.ofAdd f₂) = 1 + f₂
      simp
    · change Multiplicative.toAdd (Multiplicative.ofAdd x₁ *
        GeneralizedDihedral.action (Multiplicative (ZMod m)) (Multiplicative.ofAdd 1)
          (Multiplicative.ofAdd x₂)) =
        if (1 : ZMod 2) = 0 then x₁ + x₂ else x₁ - x₂
      rw [GeneralizedDihedral.action_ofAdd_one, GeneralizedDihedral.invAut_apply,
        toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd, ite_eq_right h10, sub_eq_add_neg]

@[simp, grind =]
theorem dihF_mul {m : ℕ} (d₁ d₂ : Dih m) : dihF (d₁ * d₂) = dihF d₁ + dihF d₂ := by
  conv_lhs => rw [← mkDih_eta d₁, ← mkDih_eta d₂, mkDih_mul, dihF_mkDih]

@[simp, grind =]
theorem dihX_mul {m : ℕ} (d₁ d₂ : Dih m) :
    dihX (d₁ * d₂) = if dihF d₁ = 0 then dihX d₁ + dihX d₂ else dihX d₁ - dihX d₂ := by
  conv_lhs => rw [← mkDih_eta d₁, ← mkDih_eta d₂, mkDih_mul, dihX_mkDih]

@[simp, grind =]
theorem mkDih_inv {m : ℕ} (f : ZMod 2) (x : ZMod m) :
    (mkDih f x)⁻¹ = mkDih f (if f = 0 then -x else x) := by
  apply inv_eq_of_mul_eq_one_right
  rcases zmod2_cases f with rfl | rfl
  · simp
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [ite_eq_right h10, mkDih_mul, ite_eq_right h10, h11, sub_self, mkDih_one]

@[simp, grind =]
theorem dihF_inv {m : ℕ} (d : Dih m) : dihF d⁻¹ = dihF d := by
  conv_lhs => rw [← mkDih_eta d, mkDih_inv, dihF_mkDih]

@[simp, grind =]
theorem dihX_inv {m : ℕ} (d : Dih m) :
    dihX d⁻¹ = if dihF d = 0 then -dihX d else dihX d := by
  conv_lhs => rw [← mkDih_eta d, mkDih_inv, dihX_mkDih]

theorem mkDih_zero_pow {m : ℕ} (x : ZMod m) (k : ℕ) :
    mkDih 0 x ^ k = mkDih 0 ((k : ZMod m) * x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, mkDih_mul, ite_eq_left rfl, add_zero, Nat.cast_succ, add_mul, one_mul]

/-- Cardinality of `Dih m` equals `2 * m` for nonzero `m`. -/
theorem card_dih (m : ℕ) [NeZero m] : Fintype.card (Dih m) = 2 * m := by
  rw [GeneralizedDihedral.card_eq_two_mul, Fintype.card_congr Multiplicative.toAdd, ZMod.card]

/-- Involution `Φ : D_{2m} → D_{2m}` defined by
`Φ((f, x)) = (f, δ(f = 1)(p + q)(p - q) - x)`. -/
def phiDih (p q m : ℕ) (d : Dih m) : Dih m :=
  mkDih (dihF d)
    ((if dihF d = 1 then ((p + q : ℕ) : ZMod m) * ((p : ZMod m) - (q : ZMod m)) else 0) - dihX d)

/-- Definitional unfolding of `phiDih`. -/
theorem phiDih_def (p q m : ℕ) (d : Dih m) :
    phiDih p q m d = mkDih (dihF d)
      ((if dihF d = 1 then ((p + q : ℕ) : ZMod m) * ((p : ZMod m) - (q : ZMod m)) else 0) -
        dihX d) := rfl

@[simp, grind =]
theorem dihF_phiDih (p q m : ℕ) (d : Dih m) : dihF (phiDih p q m d) = dihF d := rfl

@[simp, grind =]
theorem dihX_phiDih (p q m : ℕ) (d : Dih m) :
    dihX (phiDih p q m d) =
      (if dihF d = 1 then ((p + q : ℕ) : ZMod m) * ((p : ZMod m) - (q : ZMod m)) else 0) -
        dihX d := rfl

@[simp, grind =]
theorem phiDih_involutive (p q m : ℕ) : Function.Involutive (phiDih p q m) := by
  intro d
  refine ext_dih rfl ?_
  simp

theorem phiDih_phiDih (p q m : ℕ) (d : Dih m) : phiDih p q m (phiDih p q m d) = d :=
  phiDih_involutive p q m d

theorem phiDih_mul (p q m : ℕ) (d₁ d₂ : Dih m) :
    phiDih p q m (d₁ * d₂) = phiDih p q m d₁ * phiDih p q m d₂ := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases zmod2_cases (dihF d₁) with hf₁ | hf₁ <;>
    rcases zmod2_cases (dihF d₂) with hf₂ | hf₂
  · refine ext_dih (by simp) ?_
    simp [hf₁, hf₂]
    ring
  · refine ext_dih (by simp) ?_
    simp [hf₁, hf₂]
    ring
  · refine ext_dih (by simp) ?_
    simp [hf₁, hf₂, h10]
    ring
  · refine ext_dih (by simp) ?_
    simp [hf₁, hf₂, h10, h11]

/-- `phiDih` bundled as an involutive group automorphism `Dih m ≃* Dih m`. -/
def phiDihEquiv (p q m : ℕ) : Dih m ≃* Dih m where
  toFun := phiDih p q m
  invFun := phiDih p q m
  left_inv := phiDih_involutive p q m
  right_inv := phiDih_involutive p q m
  map_mul' := phiDih_mul p q m

@[simp, grind =]
theorem phiDihEquiv_apply (p q m : ℕ) (d : Dih m) : phiDihEquiv p q m d = phiDih p q m d := rfl

theorem phiDih_one (p q m : ℕ) : phiDih p q m 1 = 1 :=
  (phiDihEquiv p q m).map_one

theorem phiDih_inv (p q m : ℕ) (d : Dih m) : phiDih p q m d⁻¹ = (phiDih p q m d)⁻¹ :=
  (phiDihEquiv p q m).map_inv d

end DihedralTarget

/-! ### 2. Dyadic Modular Arithmetic and `twiceCast` -/

section DyadicModular

/-- Equivalence of `ZMod (2 ^ a)` and `ZMod (2 ^ b)` along an exponent equality `a = b`. -/
def zmodPowEq {a b : ℕ} (h : a = b) : ZMod (2 ^ a) ≃+* ZMod (2 ^ b) := by
  subst h
  exact RingEquiv.refl _

@[simp]
theorem zmodPowEq_refl (a : ℕ) (x : ZMod (2 ^ a)) : zmodPowEq rfl x = x := rfl

@[simp]
theorem zmodPowEq_inv {a b : ℕ} (h : a = b) (x : ZMod (2 ^ a)) :
    zmodPowEq h x⁻¹ = (zmodPowEq h x)⁻¹ := by
  subst h; rfl

@[simp]
theorem zmodPowEq_trans {a b c : ℕ} (h₁ : a = b) (h₂ : b = c) (x : ZMod (2 ^ a)) :
    zmodPowEq h₂ (zmodPowEq h₁ x) = zmodPowEq (h₁.trans h₂) x := by
  subst h₁ h₂; rfl

@[simp]
theorem zmodPowEq_symm {a b : ℕ} (h : a = b) :
    (zmodPowEq h).symm = zmodPowEq h.symm := by
  subst h; rfl

theorem zmodPowEq_castHom {a b c : ℕ} (h : a = b) (hca : c ≤ a) (hcb : c ≤ b)
    (x : ZMod (2 ^ a)) :
    ZMod.castHom (pow_dvd_pow 2 hcb) (ZMod (2 ^ c)) (zmodPowEq h x) =
      ZMod.castHom (pow_dvd_pow 2 hca) (ZMod (2 ^ c)) x := by
  subst h; rfl

theorem castHom_eq_zmodPowEq {a b : ℕ} (h : a = b) (hdvd : 2 ^ a ∣ 2 ^ b) (x : ZMod (2 ^ b)) :
    ZMod.castHom hdvd (ZMod (2 ^ a)) x = zmodPowEq h.symm x := by
  subst h
  simp

/-- Doubling additive homomorphism `ZMod (2 ^ k) →+ ZMod (2 ^ (k + 1))` sending `x ↦ 2 * x`. -/
def twiceCast {k : ℕ} : ZMod (2 ^ k) →+ ZMod (2 ^ (k + 1)) where
  toFun x := ((2 * x.val : ℕ) : ZMod (2 ^ (k + 1)))
  map_zero' := by simp
  map_add' x y := by
    have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
    rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff, Nat.ModEq, ZMod.val_add, ← Nat.mul_add,
      pow_succ', ← Nat.mul_mod_mul_left 2 (x.val + y.val) (2 ^ k), Nat.mod_mod]

@[simp, grind =]
theorem twiceCast_natCast (k m : ℕ) :
    twiceCast (k := k) (m : ZMod (2 ^ k)) = ((2 * m : ℕ) : ZMod (2 ^ (k + 1))) := by
  have : NeZero (2 ^ k) := ⟨pow_ne_zero k (by decide)⟩
  rw [twiceCast, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ZMod.natCast_eq_natCast_iff, Nat.ModEq,
    ZMod.val_natCast, pow_succ', ← Nat.mul_mod_mul_left 2 m (2 ^ k), Nat.mod_mod]

@[simp, grind =]
theorem twiceCast_intCast (k : ℕ) (m : ℤ) :
    twiceCast (k := k) (m : ZMod (2 ^ k)) = ((2 * m : ℤ) : ZMod (2 ^ (k + 1))) := by
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · simp
  · rw [Int.cast_neg, Int.cast_natCast, map_neg, twiceCast_natCast, Int.cast_mul, Int.cast_neg,
      Int.cast_natCast, Int.cast_ofNat, mul_neg, Nat.cast_mul, Nat.cast_ofNat]

theorem twiceCast_mul_natCast {k : ℕ} (m : ℕ) (x : ZMod (2 ^ k)) :
    twiceCast (k := k) ((m : ZMod (2 ^ k)) * x) = (m : ZMod (2 ^ (k + 1))) * twiceCast x := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

theorem twiceCast_zmodPowEq {a b : ℕ} (h : a = b) (x : ZMod (2 ^ a)) :
    twiceCast (zmodPowEq h x) = zmodPowEq (congrArg (· + 1) h) (twiceCast x) := by
  subst h; rfl

theorem twiceCast_castHom {k : ℕ} (x : ZMod (2 ^ (k + 1))) :
    twiceCast (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2 ^ k)) x) = 2 * x := by
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, twiceCast_intCast, Int.cast_mul, Int.cast_ofNat]

theorem castHom_twiceCast {k : ℕ} (x : ZMod (2 ^ k)) :
    ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2 ^ k)) (twiceCast x) = 2 * x := by
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective x
  rw [twiceCast_intCast, map_intCast, Int.cast_mul, Int.cast_ofNat]

private lemma zmodPowEq_intCast {a b : ℕ} (h : a = b) (m : ℤ) :
    zmodPowEq h (m : ZMod (2 ^ a)) = (m : ZMod (2 ^ b)) := by
  subst h; rfl

private lemma castHom_zmodPowEq {a b c : ℕ} (hab : a = b) (hca : 2 ^ c ∣ 2 ^ a)
    (hcb : 2 ^ c ∣ 2 ^ b) (x : ZMod (2 ^ a)) :
    ZMod.castHom hcb (ZMod (2 ^ c)) (zmodPowEq hab x) = ZMod.castHom hca (ZMod (2 ^ c)) x := by
  subst hab; rfl

/-- Whenever `p + q` is odd, `(p + q : ZMod (2 ^ k))` is a unit for every `k : ℕ`. -/
theorem isUnit_sum_pow_two {p q : ℕ} (hpq : Odd (p + q)) (k : ℕ) :
    IsUnit ((p + q : ℕ) : ZMod (2 ^ k)) := by
  cases k with
  | zero =>
    rw [pow_zero]
    exact Subsingleton.elim ((p + q : ℕ) : ZMod 1) 1 ▸ isUnit_one
  | succ k =>
    refine (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (Nat.succ_pos k)).mpr ?_
    rintro ⟨t, ht⟩
    obtain ⟨m, hm⟩ := hpq
    omega

private lemma mul_sum_inv_pow_two {p q : ℕ} (hpq : Odd (p + q)) (k : ℕ) :
    ((p + q : ℕ) : ZMod (2 ^ k)) * ((p + q : ℕ) : ZMod (2 ^ k))⁻¹ = 1 :=
  ZMod.mul_inv_of_unit _ (isUnit_sum_pow_two hpq k)

private lemma sum_inv_mul_pow_two {p q : ℕ} (hpq : Odd (p + q)) (k : ℕ) :
    ((p + q : ℕ) : ZMod (2 ^ k))⁻¹ * ((p + q : ℕ) : ZMod (2 ^ k)) = 1 :=
  ZMod.inv_mul_of_unit _ (isUnit_sum_pow_two hpq k)

private lemma mul_sum_sq_inv_pow_two {p q : ℕ} (hpq : Odd (p + q)) (k : ℕ) :
    ((p + q : ℕ) : ZMod (2 ^ k)) ^ 2 * (((p + q : ℕ) : ZMod (2 ^ k)) ^ 2)⁻¹ = 1 :=
  ZMod.mul_inv_of_unit _ ((isUnit_sum_pow_two hpq k).pow 2)

theorem eq_mul_sum_inv_iff {p q k : ℕ} (hpq : Odd (p + q)) (a b : ZMod (2 ^ k)) :
    a = b * ((p + q : ℕ) : ZMod (2 ^ k))⁻¹ ↔ ((p + q : ℕ) : ZMod (2 ^ k)) * a = b := by
  constructor
  · intro ha
    rw [ha, mul_comm, mul_assoc, sum_inv_mul_pow_two hpq k, mul_one]
  · intro ha
    calc
      a = (((p + q : ℕ) : ZMod (2 ^ k)) * a) * ((p + q : ℕ) : ZMod (2 ^ k))⁻¹ := by
        rw [mul_comm, ← mul_assoc, sum_inv_mul_pow_two hpq k, one_mul]
      _ = b * ((p + q : ℕ) : ZMod (2 ^ k))⁻¹ := by rw [ha]

theorem eq_mul_sum_sq_inv_iff {p q k : ℕ} (hpq : Odd (p + q)) (a b : ZMod (2 ^ k)) :
    a = b * (((p + q : ℕ) : ZMod (2 ^ k)) ^ 2)⁻¹ ↔
      ((p + q : ℕ) : ZMod (2 ^ k)) ^ 2 * a = b := by
  constructor
  · intro ha
    rw [ha, mul_comm, mul_assoc, mul_comm (((p + q : ℕ) : ZMod (2 ^ k)) ^ 2)⁻¹ _,
      mul_sum_sq_inv_pow_two hpq k, mul_one]
  · intro ha
    calc
      a = (((p + q : ℕ) : ZMod (2 ^ k)) ^ 2 * a) *
          (((p + q : ℕ) : ZMod (2 ^ k)) ^ 2)⁻¹ := by
        rw [mul_assoc, mul_comm a _, ← mul_assoc, mul_sum_sq_inv_pow_two hpq k, one_mul]
      _ = b * (((p + q : ℕ) : ZMod (2 ^ k)) ^ 2)⁻¹ := by rw [ha]

end DyadicModular

/-! ### 3. Recursive Maps `ψ_n`, `Δ_n`, and `J_n^{p,q}` (Theorem 1 & Lemma 2) -/

section JGroupAndMaps

/-- Recursive invariant `ψ_n : AutOp n → ZMod (2 ^ (n / 2))` defined by `ψ_1(g) = 0`,
`ψ_2(g) = δ(g_{Lf} = 1)`, and for `n ≥ 3`:
- odd `n`: `(ψ_{n-1}(g_L) + ψ_{n-1}(g_R)) / (p + q)`;
- even `n`: `(2 (ψ_{n-2}(g_{LL}) + ψ_{n-2}(g_{RL})) - δ(g_{Lf} = 1)(p+q)(p-q)) / (p + q)^2`. -/
def psiVal (p q : ℕ) : (n : ℕ) → AutOp n → ZMod (2 ^ (n / 2))
  | 0, _ => 0
  | 1, _ => 0
  | 2, g => if rootFlip (leftSub g) = 1 then 1 else 0
  | m + 3, g =>
    if h : (m + 3) % 2 = 1 then
      zmodPowEq (by omega : (m + 2) / 2 = (m + 3) / 2)
          (psiVal p q (m + 2) (leftSub g) + psiVal p q (m + 2) (rightSub g)) *
        ((p + q : ℕ) : ZMod (2 ^ ((m + 3) / 2)))⁻¹
    else
      (zmodPowEq (by omega : (m + 1) / 2 + 1 = (m + 3) / 2)
          (twiceCast (psiVal p q (m + 1) (leftSub (leftSub g)) +
            psiVal p q (m + 1) (leftSub (rightSub g)))) -
        if rootFlip (leftSub g) = 1 then
          ((p + q : ℕ) : ZMod (2 ^ ((m + 3) / 2))) *
            ((p : ZMod (2 ^ ((m + 3) / 2))) - (q : ZMod (2 ^ ((m + 3) / 2))))
        else 0) *
        (((p + q : ℕ) : ZMod (2 ^ ((m + 3) / 2))) ^ 2)⁻¹

@[simp] theorem psiVal_zero (p q : ℕ) (g : AutOp 0) : psiVal p q 0 g = 0 := rfl
@[simp] theorem psiVal_one (p q : ℕ) (g : AutOp 1) : psiVal p q 1 g = 0 := rfl

theorem psiVal_two (p q : ℕ) (g : AutOp 2) :
    psiVal p q 2 g = if rootFlip (leftSub g) = 1 then 1 else 0 := rfl

theorem psiVal_two_eq_rootFlip (p q : ℕ) (g : AutOp 2) :
    psiVal p q 2 g = zmodPowEq (by decide : 1 = 2 / 2) (rootFlip (leftSub g)) := by
  rw [psiVal_two]
  rcases zmod2_cases (rootFlip (leftSub g)) with h | h <;> rw [h] <;> decide

theorem psiVal_odd {p q m : ℕ} (hodd : Odd (m + 3)) (g : AutOp (m + 3)) :
    psiVal p q (m + 3) g =
      zmodPowEq (by have := Nat.odd_iff.mp hodd; omega : (m + 2) / 2 = (m + 3) / 2)
          (psiVal p q (m + 2) (leftSub g) + psiVal p q (m + 2) (rightSub g)) *
        ((p + q : ℕ) : ZMod (2 ^ ((m + 3) / 2)))⁻¹ := by
  have hm : (m + 3) % 2 = 1 := Nat.odd_iff.mp hodd
  change (if h : (m + 3) % 2 = 1 then _ else _) = _
  rw [dite_eq_left hm]

theorem psiVal_even {p q m : ℕ} (heven : Even (m + 4)) (g : AutOp (m + 4)) :
    psiVal p q (m + 4) g =
      (zmodPowEq (by have := Nat.even_iff.mp heven; omega : (m + 2) / 2 + 1 = (m + 4) / 2)
          (twiceCast (psiVal p q (m + 2) (leftSub (leftSub g)) +
            psiVal p q (m + 2) (leftSub (rightSub g)))) -
        if rootFlip (leftSub g) = 1 then
          ((p + q : ℕ) : ZMod (2 ^ ((m + 4) / 2))) *
            ((p : ZMod (2 ^ ((m + 4) / 2))) - (q : ZMod (2 ^ ((m + 4) / 2))))
        else 0) *
        (((p + q : ℕ) : ZMod (2 ^ ((m + 4) / 2))) ^ 2)⁻¹ := by
  have hm : (m + 4) % 2 ≠ 1 := by
    have := Nat.even_iff.mp heven
    omega
  change (if h : (m + 4) % 2 = 1 then _ else _) = _
  rw [dite_eq_right hm]

/-- Dihedral invariant `Δ_n : AutOp n → Dih (2 ^ (n / 2))` defined by `Δ_1(g) = (g_f, 0)`,
`Δ_2(g) = (g_f, ψ_2(g))`, and for `n ≥ 3`:
- odd `n`: `(g_f, ψ_{n-1}(g_L) - ψ_{n-1}(g_R))`;
- even `n`: `(g_f, (p + q) ψ_n(g) - 2 ψ_{n-1}(g_R))`. -/
def deltaVal (p q : ℕ) : (n : ℕ) → AutOp n → Dih (2 ^ (n / 2))
  | 0, _ => 1
  | 1, g => mkDih (rootFlip g) 0
  | 2, g => mkDih (rootFlip g) (psiVal p q 2 g)
  | m + 3, g =>
    if h : (m + 3) % 2 = 1 then
      mkDih (rootFlip g)
        (zmodPowEq (by omega : (m + 2) / 2 = (m + 3) / 2)
          (psiVal p q (m + 2) (leftSub g) - psiVal p q (m + 2) (rightSub g)))
    else
      mkDih (rootFlip g)
        (((p + q : ℕ) : ZMod (2 ^ ((m + 3) / 2))) * psiVal p q (m + 3) g -
          zmodPowEq (by omega : (m + 2) / 2 + 1 = (m + 3) / 2)
            (twiceCast (psiVal p q (m + 2) (rightSub g))))

@[simp] theorem deltaVal_zero (p q : ℕ) (g : AutOp 0) : deltaVal p q 0 g = 1 := rfl
@[simp] theorem deltaVal_one (p q : ℕ) (g : AutOp 1) :
    deltaVal p q 1 g = mkDih (rootFlip g) 0 := rfl
@[simp] theorem deltaVal_two (p q : ℕ) (g : AutOp 2) :
    deltaVal p q 2 g = mkDih (rootFlip g) (psiVal p q 2 g) := rfl

@[simp]
theorem rootFlip_eq_dihF_deltaVal (p q : ℕ) :
    ∀ (n : ℕ) (g : AutOp (n + 1)), dihF (deltaVal p q (n + 1) g) = rootFlip g
  | 0, _ => rfl
  | 1, _ => rfl
  | m + 2, g => by
    change dihF (if _ : (m + 3) % 2 = 1 then _ else _) = _
    split_ifs <;> rfl

theorem deltaVal_odd {p q m : ℕ} (hodd : Odd (m + 3)) (g : AutOp (m + 3)) :
    deltaVal p q (m + 3) g =
      mkDih (rootFlip g)
        (zmodPowEq (by have := Nat.odd_iff.mp hodd; omega : (m + 2) / 2 = (m + 3) / 2)
          (psiVal p q (m + 2) (leftSub g) - psiVal p q (m + 2) (rightSub g))) := by
  have hm : (m + 3) % 2 = 1 := Nat.odd_iff.mp hodd
  change (if _ : (m + 3) % 2 = 1 then _ else _) = _
  rw [dite_eq_left hm]

theorem deltaVal_even {p q m : ℕ} (heven : Even (m + 4)) (g : AutOp (m + 4)) :
    deltaVal p q (m + 4) g =
      mkDih (rootFlip g)
        (((p + q : ℕ) : ZMod (2 ^ ((m + 4) / 2))) * psiVal p q (m + 4) g -
          zmodPowEq (by have := Nat.even_iff.mp heven; omega : (m + 3) / 2 + 1 = (m + 4) / 2)
            (twiceCast (psiVal p q (m + 3) (rightSub g)))) := by
  have hm : (m + 4) % 2 ≠ 1 := by
    have := Nat.even_iff.mp heven
    omega
  change (if _ : (m + 4) % 2 = 1 then _ else _) = _
  rw [dite_eq_right hm]

@[simp]
theorem psiVal_one_elem (p q : ℕ) : ∀ n : ℕ, psiVal p q n (1 : AutOp n) = 0
  | 0 => rfl
  | 1 => rfl
  | 2 => by simp [psiVal_two]
  | 3 => by
    rw [psiVal_odd (m := 0) (by decide), leftSub_one, rightSub_one, psiVal_one_elem p q 2,
      add_zero, map_zero, zero_mul]
  | k + 4 => by
    by_cases hodd : Odd (k + 4)
    · rw [psiVal_odd hodd, leftSub_one, rightSub_one, psiVal_one_elem p q (k + 3),
        add_zero, map_zero, zero_mul]
    · have heven : Even (k + 4) := Nat.not_odd_iff_even.mp hodd
      rw [psiVal_even heven, leftSub_one, rightSub_one, leftSub_one, rootFlip_one,
        psiVal_one_elem p q (k + 2)]
      simp

@[simp]
theorem deltaVal_one_elem (p q : ℕ) : ∀ n : ℕ, deltaVal p q n (1 : AutOp n) = 1
  | 0 => rfl
  | 1 => by simp
  | 2 => by simp
  | 3 => by
    rw [deltaVal_odd (m := 0) (by decide), rootFlip_one, leftSub_one, rightSub_one,
      psiVal_one_elem, sub_self, map_zero, mkDih_one]
  | k + 4 => by
    by_cases hodd : Odd (k + 4)
    · rw [deltaVal_odd hodd, rootFlip_one, leftSub_one, rightSub_one, psiVal_one_elem,
        sub_self, map_zero, mkDih_one]
    · have heven : Even (k + 4) := Nat.not_odd_iff_even.mp hodd
      rw [deltaVal_even heven, rootFlip_one, rightSub_one, psiVal_one_elem, psiVal_one_elem,
        mul_zero, map_zero, map_zero, sub_self, mkDih_one]

/-- Inductive membership predicate for `J_n^{p,q} ≤ AutOp n`:
`J_1 = AutOp 1`, `J_2 = {g | g_L = g_R}`, and for `n ≥ 3`,
`g ∈ J_n ↔ g_L ∈ J_{n-1} ∧ g_R ∈ J_{n-1} ∧ Δ_{n-1}(g_L) = Φ(Δ_{n-1}(g_R))`. -/
def IsInJ (p q : ℕ) : (n : ℕ) → AutOp n → Prop
  | 0, _ => True
  | 1, _ => True
  | 2, g => leftSub g = rightSub g
  | n + 3, g =>
    IsInJ p q (n + 2) (leftSub g) ∧ IsInJ p q (n + 2) (rightSub g) ∧
      deltaVal p q (n + 2) (leftSub g) =
        phiDih p q (2 ^ ((n + 2) / 2)) (deltaVal p q (n + 2) (rightSub g))

@[simp] theorem isInJ_zero (p q : ℕ) (g : AutOp 0) : IsInJ p q 0 g ↔ True := Iff.rfl
@[simp] theorem isInJ_one (p q : ℕ) (g : AutOp 1) : IsInJ p q 1 g ↔ True := Iff.rfl
theorem isInJ_two (p q : ℕ) (g : AutOp 2) :
    IsInJ p q 2 g ↔ leftSub g = rightSub g := Iff.rfl

theorem isInJ_succ_three {p q m : ℕ} (g : AutOp (m + 3)) :
    IsInJ p q (m + 3) g ↔
      IsInJ p q (m + 2) (leftSub g) ∧ IsInJ p q (m + 2) (rightSub g) ∧
        deltaVal p q (m + 2) (leftSub g) =
          phiDih p q (2 ^ ((m + 2) / 2)) (deltaVal p q (m + 2) (rightSub g)) :=
  Iff.rfl

/-- For `n ≥ 3` and `g ∈ J_n^{p,q}`, the left and right sub-automorphisms have equal root flips:
`g_{Lf} = g_{Rf}`. -/
theorem rootFlip_leftSub_eq_rightSub {p q m : ℕ} {g : AutOp (m + 3)}
    (hg : IsInJ p q (m + 3) g) : rootFlip (leftSub g) = rootFlip (rightSub g) := by
  have hF := congrArg dihF hg.2.2
  rw [dihF_phiDih] at hF
  simpa [rootFlip_eq_dihF_deltaVal] using hF

private lemma zmodPowEq_delta_mul (p q : ℕ) {a b : ℕ} (h : a = b) (f : ZMod 2) :
    zmodPowEq h
        (if f = 1 then
          ((p + q : ℕ) : ZMod (2 ^ a)) * ((p : ZMod (2 ^ a)) - (q : ZMod (2 ^ a)))
        else 0) =
      if f = 1 then
        ((p + q : ℕ) : ZMod (2 ^ b)) * ((p : ZMod (2 ^ b)) - (q : ZMod (2 ^ b)))
      else 0 := by
  subst h; rfl

private lemma zmodPowEq_two_delta_mul (p q : ℕ) {a b : ℕ} (h : a = b) (f : ZMod 2) :
    zmodPowEq h
        (2 * (if f = 1 then
          ((p + q : ℕ) : ZMod (2 ^ a)) * ((p : ZMod (2 ^ a)) - (q : ZMod (2 ^ a)))
        else 0)) =
      2 * (if f = 1 then
        ((p + q : ℕ) : ZMod (2 ^ b)) * ((p : ZMod (2 ^ b)) - (q : ZMod (2 ^ b)))
      else 0) := by
  subst h; rfl

/-- Equation (4) (`\label{defin}`): for even `n = m + 4 ≥ 4`, `IsInJ p q (m + 4) g` holds iff
`g_L, g_R ∈ J_{m+3}`, `g_{Lf} = g_{Rf}`, and
`ψ_{m+2}(g_{LL}) - ψ_{m+2}(g_{LR}) = ψ_{m+2}(g_{RR}) - ψ_{m+2}(g_{RL}) + δ(g_{Lf}=1)(p+q)(p-q)`.
-/
theorem isInJ_even_iff (p q : ℕ) {m : ℕ} (heven : Even (m + 4)) (g : AutOp (m + 4)) :
    IsInJ p q (m + 4) g ↔
      IsInJ p q (m + 3) (leftSub g) ∧ IsInJ p q (m + 3) (rightSub g) ∧
        rootFlip (leftSub g) = rootFlip (rightSub g) ∧
        psiVal p q (m + 2) (leftSub (leftSub g)) - psiVal p q (m + 2) (rightSub (leftSub g)) =
          psiVal p q (m + 2) (rightSub (rightSub g)) -
            psiVal p q (m + 2) (leftSub (rightSub g)) +
            if rootFlip (leftSub g) = 1 then
              ((p + q : ℕ) : ZMod (2 ^ ((m + 2) / 2))) *
                ((p : ZMod (2 ^ ((m + 2) / 2))) - (q : ZMod (2 ^ ((m + 2) / 2))))
            else 0 := by
  have hodd : Odd (m + 3) := by
    obtain ⟨k, hk⟩ := heven
    refine ⟨k - 1, ?_⟩
    omega
  rw [isInJ_succ_three]
  have hΔL := deltaVal_odd (p := p) (q := q) hodd (leftSub g)
  have hΔR := deltaVal_odd (p := p) (q := q) hodd (rightSub g)
  have heq : (m + 2) / 2 = (m + 3) / 2 := by
    have := Nat.odd_iff.mp hodd
    omega
  have hcast : ∀ a b : ZMod (2 ^ ((m + 2) / 2)),
      zmodPowEq heq a = zmodPowEq heq b ↔ a = b := fun a b ↦ (zmodPowEq heq).injective.eq_iff
  constructor
  · rintro ⟨hJL, hJR, hΔ⟩
    have hF : rootFlip (leftSub g) = rootFlip (rightSub g) :=
      rootFlip_leftSub_eq_rightSub ⟨hJL, hJR, hΔ⟩
    refine ⟨hJL, hJR, hF, ?_⟩
    have hX := congrArg dihX hΔ
    rw [hΔL, hΔR, dihX_mkDih, dihX_phiDih, dihF_mkDih, dihX_mkDih, ← hF] at hX
    have hX' : zmodPowEq heq (psiVal p q (m + 2) (leftSub (leftSub g)) -
          psiVal p q (m + 2) (rightSub (leftSub g))) =
        zmodPowEq heq (psiVal p q (m + 2) (rightSub (rightSub g)) -
          psiVal p q (m + 2) (leftSub (rightSub g)) +
          if rootFlip (leftSub g) = 1 then
            ((p + q : ℕ) : ZMod (2 ^ ((m + 2) / 2))) *
              ((p : ZMod (2 ^ ((m + 2) / 2))) - (q : ZMod (2 ^ ((m + 2) / 2))))
          else 0) := by
      rw [map_sub, map_add, map_sub, zmodPowEq_delta_mul p q heq]
      rw [map_sub, map_sub] at hX
      rw [hX]
      ring
    exact (hcast _ _).mp hX'
  · rintro ⟨hJL, hJR, hF, hψ⟩
    refine ⟨hJL, hJR, ?_⟩
    rw [hΔL, hΔR, phiDih]
    refine ext_dih ?_ ?_
    · simpa using hF
    · simp only [dihX_mkDih, dihF_mkDih, ← hF]
      have hψ' := congrArg (zmodPowEq heq) hψ
      rw [map_sub, map_add, map_sub, zmodPowEq_delta_mul p q heq] at hψ'
      rw [map_sub, map_sub, hψ']
      ring

private lemma isInJ_one_mem_all (p q : ℕ) : ∀ n : ℕ, IsInJ p q n (1 : AutOp n)
  | 0 => trivial
  | 1 => trivial
  | 2 => by simp [isInJ_two]
  | n + 3 => by
    rw [isInJ_succ_three, leftSub_one, rightSub_one, deltaVal_one_elem, phiDih_one]
    exact ⟨isInJ_one_mem_all p q (n + 2), isInJ_one_mem_all p q (n + 2), rfl⟩

private lemma twiceCast_delta_mul (p q k : ℕ) (f : ZMod 2) :
    twiceCast (k := k)
        (if f = 1 then
          ((p + q : ℕ) : ZMod (2 ^ k)) * ((p : ZMod (2 ^ k)) - (q : ZMod (2 ^ k)))
        else 0) =
      2 * (if f = 1 then
          ((p + q : ℕ) : ZMod (2 ^ (k + 1))) *
            ((p : ZMod (2 ^ (k + 1))) - (q : ZMod (2 ^ (k + 1))))
        else 0) := by
  by_cases hf : f = 1
  · simp only [hf, ↓reduceIte]
    have hc1 : ((p + q : ℕ) : ZMod (2 ^ k)) * ((p : ZMod (2 ^ k)) - (q : ZMod (2 ^ k))) =
        (((p + q : ℕ) * ((p : ℤ) - (q : ℤ)) : ℤ) : ZMod (2 ^ k)) := by
      push_cast; ring
    have hc2 : ((p + q : ℕ) : ZMod (2 ^ (k + 1))) *
          ((p : ZMod (2 ^ (k + 1))) - (q : ZMod (2 ^ (k + 1)))) =
        (((p + q : ℕ) * ((p : ℤ) - (q : ℤ)) : ℤ) : ZMod (2 ^ (k + 1))) := by
      push_cast; ring
    rw [hc1, hc2, twiceCast_intCast, Int.cast_mul, Int.cast_ofNat]
  · simp [hf]

private lemma mul_sq_psiVal_even {p q m : ℕ} (hpq : Odd (p + q)) (heven : Even (m + 4))
    (g : AutOp (m + 4)) :
    ((p + q : ℕ) : ZMod (2 ^ ((m + 4) / 2))) ^ 2 * psiVal p q (m + 4) g =
      zmodPowEq (by have := Nat.even_iff.mp heven; omega : (m + 2) / 2 + 1 = (m + 4) / 2)
        (twiceCast (psiVal p q (m + 2) (leftSub (leftSub g)) +
          psiVal p q (m + 2) (leftSub (rightSub g)))) -
        if rootFlip (leftSub g) = 1 then
          ((p + q : ℕ) : ZMod (2 ^ ((m + 4) / 2))) *
            ((p : ZMod (2 ^ ((m + 4) / 2))) - (q : ZMod (2 ^ ((m + 4) / 2))))
        else 0 :=
  (eq_mul_sum_sq_inv_iff hpq _ _).mp (psiVal_even heven g)

private lemma psiVal_even_twice_sum_eq {p q m : ℕ} (hpq : Odd (p + q)) (heven : Even (m + 4))
    {h : AutOp (m + 4)} (hh : IsInJ p q (m + 4) h) :
    2 * (((p + q : ℕ) : ZMod (2 ^ ((m + 4) / 2))) * psiVal p q (m + 4) h) =
      zmodPowEq (by have := Nat.even_iff.mp heven; omega : (m + 3) / 2 + 1 = (m + 4) / 2)
        (twiceCast (psiVal p q (m + 3) (leftSub h) + psiVal p q (m + 3) (rightSub h))) := by
  have hodd : Odd (m + 3) := by
    obtain ⟨k, hk⟩ := heven
    refine ⟨k - 1, ?_⟩
    omega
  have hdef := (isInJ_even_iff p q heven h).mp hh
  have hk_eq : (m + 2) / 2 + 1 = (m + 4) / 2 := by
    have := Nat.even_iff.mp heven
    omega
  have hk_odd : (m + 2) / 2 = (m + 3) / 2 := by
    have := Nat.odd_iff.mp hodd
    omega
  have hk_cast : (m + 3) / 2 + 1 = (m + 4) / 2 := by
    have := Nat.even_iff.mp heven
    omega
  set c_sub : ZMod (2 ^ ((m + 2) / 2)) :=
    if rootFlip (leftSub h) = 1 then
      ((p + q : ℕ) : ZMod (2 ^ ((m + 2) / 2))) *
        ((p : ZMod (2 ^ ((m + 2) / 2))) - (q : ZMod (2 ^ ((m + 2) / 2))))
    else 0
  set c_big : ZMod (2 ^ ((m + 4) / 2)) :=
    if rootFlip (leftSub h) = 1 then
      ((p + q : ℕ) : ZMod (2 ^ ((m + 4) / 2))) *
        ((p : ZMod (2 ^ ((m + 4) / 2))) - (q : ZMod (2 ^ ((m + 4) / 2))))
    else 0
  have hc_twice : zmodPowEq hk_eq (twiceCast c_sub) = 2 * c_big := by
    have ht := congrArg (zmodPowEq hk_eq) (twiceCast_delta_mul p q ((m + 2) / 2)
      (rootFlip (leftSub h)))
    exact ht.trans (zmodPowEq_two_delta_mul p q hk_eq (rootFlip (leftSub h)))
  have hrel : (psiVal p q (m + 2) (leftSub (leftSub h)) +
        psiVal p q (m + 2) (leftSub (rightSub h))) +
      (psiVal p q (m + 2) (leftSub (leftSub h)) +
        psiVal p q (m + 2) (leftSub (rightSub h))) - c_sub =
      (psiVal p q (m + 2) (leftSub (leftSub h)) +
        psiVal p q (m + 2) (rightSub (leftSub h))) +
        (psiVal p q (m + 2) (leftSub (rightSub h)) +
          psiVal p q (m + 2) (rightSub (rightSub h))) := by
    rw [show (psiVal p q (m + 2) (leftSub (leftSub h)) +
            psiVal p q (m + 2) (leftSub (rightSub h))) +
          (psiVal p q (m + 2) (leftSub (leftSub h)) +
            psiVal p q (m + 2) (leftSub (rightSub h))) - c_sub =
          ((psiVal p q (m + 2) (leftSub (leftSub h)) -
            psiVal p q (m + 2) (rightSub (leftSub h))) - c_sub) +
            psiVal p q (m + 2) (leftSub (leftSub h)) +
            psiVal p q (m + 2) (rightSub (leftSub h)) +
            2 * psiVal p q (m + 2) (leftSub (rightSub h)) by ring,
      hdef.2.2.2]
    ring
  have hrel_cast := congrArg (fun z ↦ zmodPowEq hk_eq (twiceCast z)) hrel
  rw [map_sub, map_sub, hc_twice] at hrel_cast
  conv_lhs at hrel_cast => rw [map_add, map_add]
  conv_rhs at hrel_cast => rw [map_add, map_add]
  have hLHS : zmodPowEq hk_eq (twiceCast (psiVal p q (m + 2) (leftSub (leftSub h)) +
          psiVal p q (m + 2) (leftSub (rightSub h)))) +
        zmodPowEq hk_eq (twiceCast (psiVal p q (m + 2) (leftSub (leftSub h)) +
          psiVal p q (m + 2) (leftSub (rightSub h)))) - 2 * c_big =
      ((p + q : ℕ) : ZMod (2 ^ ((m + 4) / 2))) *
        (2 * (((p + q : ℕ) : ZMod (2 ^ ((m + 4) / 2))) * psiVal p q (m + 4) h)) := by
    have hsq := mul_sq_psiVal_even hpq heven h
    calc zmodPowEq hk_eq (twiceCast (psiVal p q (m + 2) (leftSub (leftSub h)) +
            psiVal p q (m + 2) (leftSub (rightSub h)))) +
          zmodPowEq hk_eq (twiceCast (psiVal p q (m + 2) (leftSub (leftSub h)) +
            psiVal p q (m + 2) (leftSub (rightSub h)))) - 2 * c_big
        = 2 * (zmodPowEq hk_eq (twiceCast (psiVal p q (m + 2) (leftSub (leftSub h)) +
            psiVal p q (m + 2) (leftSub (rightSub h)))) - c_big) := by ring
      _ = 2 * (((p + q : ℕ) : ZMod (2 ^ ((m + 4) / 2))) ^ 2 * psiVal p q (m + 4) h) := by
          rw [← hsq]
      _ = _ := by ring
  have hψL := (eq_mul_sum_inv_iff hpq _ _).mp (psiVal_odd hodd (leftSub h))
  have hψR := (eq_mul_sum_inv_iff hpq _ _).mp (psiVal_odd hodd (rightSub h))
  have hsum_odd : ((p + q : ℕ) : ZMod (2 ^ ((m + 3) / 2))) *
        (psiVal p q (m + 3) (leftSub h) + psiVal p q (m + 3) (rightSub h)) =
      zmodPowEq hk_odd ((psiVal p q (m + 2) (leftSub (leftSub h)) +
          psiVal p q (m + 2) (rightSub (leftSub h))) +
        (psiVal p q (m + 2) (leftSub (rightSub h)) +
          psiVal p q (m + 2) (rightSub (rightSub h)))) := by
    rw [mul_add, hψL, hψR, ← map_add]
  have hRHS_big := congrArg (fun z ↦ zmodPowEq hk_cast (twiceCast z)) hsum_odd
  rw [twiceCast_mul_natCast, map_mul, map_natCast, twiceCast_zmodPowEq hk_odd,
    zmodPowEq_trans] at hRHS_big
  conv_rhs at hRHS_big => rw [map_add, map_add]
  have hRHS : zmodPowEq hk_eq (twiceCast (psiVal p q (m + 2) (leftSub (leftSub h)) +
          psiVal p q (m + 2) (rightSub (leftSub h)))) +
        zmodPowEq hk_eq (twiceCast (psiVal p q (m + 2) (leftSub (rightSub h)) +
          psiVal p q (m + 2) (rightSub (rightSub h)))) =
      ((p + q : ℕ) : ZMod (2 ^ ((m + 4) / 2))) *
        zmodPowEq hk_cast (twiceCast (psiVal p q (m + 3) (leftSub h) +
          psiVal p q (m + 3) (rightSub h))) := by
    simpa only [zmodPowEq_refl] using hRHS_big.symm
  have hprod : ((p + q : ℕ) : ZMod (2 ^ ((m + 4) / 2))) *
        (2 * (((p + q : ℕ) : ZMod (2 ^ ((m + 4) / 2))) * psiVal p q (m + 4) h)) =
      ((p + q : ℕ) : ZMod (2 ^ ((m + 4) / 2))) *
        zmodPowEq hk_cast (twiceCast (psiVal p q (m + 3) (leftSub h) +
          psiVal p q (m + 3) (rightSub h))) := by
    rw [← hLHS, ← hRHS, hrel_cast]
  have hprod' := congrArg (((p + q : ℕ) : ZMod (2 ^ ((m + 4) / 2)))⁻¹ * ·) hprod
  simpa only [← mul_assoc, sum_inv_mul_pow_two hpq ((m + 4) / 2), one_mul] using hprod'

private lemma theorem1_aux {p q : ℕ} (hpq : Odd (p + q)) :
    ∀ n : ℕ,
      ((∀ g h : AutOp n, IsInJ p q n g → IsInJ p q n h → IsInJ p q n (g * h)) ∧
        (∀ g : AutOp n, IsInJ p q n g → IsInJ p q n g⁻¹)) ∧
      (∀ g h : AutOp n, IsInJ p q n g → IsInJ p q n h →
        psiVal p q n (g * h) = psiVal p q n g + psiVal p q n h) ∧
      (∀ g h : AutOp n, IsInJ p q n g → IsInJ p q n h →
        deltaVal p q n (g * h) = deltaVal p q n g * deltaVal p q n h) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | m
    · exact ⟨⟨fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial⟩,
        fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩
    · exact ⟨⟨fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial⟩,
        fun _ _ _ _ ↦ by simp, fun g h _ _ ↦ by simp [mkDih_mul]⟩
    · have hJmul : ∀ g h : AutOp 2, IsInJ p q 2 g → IsInJ p q 2 h → IsInJ p q 2 (g * h) := by
        intro g h hg hh
        rw [isInJ_two] at hg hh ⊢
        by_cases hgf : rootFlip g = 0
        · rw [leftSub_mul_of_zero hgf, rightSub_mul_of_zero hgf, hg, hh]
        · have h1 : rootFlip g = 1 := (zmod2_cases (rootFlip g)).resolve_left hgf
          rw [leftSub_mul_of_one h1, rightSub_mul_of_one h1, hg, hh]
      have hJinv : ∀ g : AutOp 2, IsInJ p q 2 g → IsInJ p q 2 g⁻¹ := by
        intro g hg
        rw [isInJ_two] at hg ⊢
        rw [leftSub_inv, rightSub_inv, hg]
      have hψmul : ∀ g h : AutOp 2, IsInJ p q 2 g → IsInJ p q 2 h →
          psiVal p q 2 (g * h) = psiVal p q 2 g + psiVal p q 2 h := by
        intro g h _ hh
        rw [isInJ_two] at hh
        have hLf : rootFlip (leftSub (g * h)) = rootFlip (leftSub g) + rootFlip (leftSub h) := by
          by_cases hgf : rootFlip g = 0
          · rw [leftSub_mul_of_zero hgf, rootFlip_mul]
          · have h1 : rootFlip g = 1 := (zmod2_cases (rootFlip g)).resolve_left hgf
            rw [leftSub_mul_of_one h1, rootFlip_mul, hh]
        rw [psiVal_two_eq_rootFlip, psiVal_two_eq_rootFlip, psiVal_two_eq_rootFlip, hLf, map_add]
      have hΔmul : ∀ g h : AutOp 2, IsInJ p q 2 g → IsInJ p q 2 h →
          deltaVal p q 2 (g * h) = deltaVal p q 2 g * deltaVal p q 2 h := by
        intro g h hg hh
        have hadd : ∀ a b : ZMod 2, a + b = a - b := by decide
        simp only [deltaVal_two, rootFlip_mul, hψmul g h hg hh, mkDih_mul]
        refine ext_dih rfl ?_
        simp only [dihX_mkDih]
        split_ifs
        · rfl
        · exact hadd _ _
      exact ⟨⟨hJmul, hJinv⟩, hψmul, hΔmul⟩
    · have ih1 := ih (m + 2) (by omega)
      have hJmul : ∀ g h : AutOp (m + 3), IsInJ p q (m + 3) g → IsInJ p q (m + 3) h →
          IsInJ p q (m + 3) (g * h) := by
        intro g h hg hh
        rw [isInJ_succ_three] at hg hh ⊢
        rcases hg with ⟨hgL, hgR, hgΔ⟩
        rcases hh with ⟨hhL, hhR, hhΔ⟩
        rcases zmod2_cases (rootFlip g) with hgf | hgf
        · rw [leftSub_mul_of_zero hgf, rightSub_mul_of_zero hgf]
          refine ⟨ih1.1.1 _ _ hgL hhL, ih1.1.1 _ _ hgR hhR, ?_⟩
          rw [ih1.2.2 _ _ hgL hhL, ih1.2.2 _ _ hgR hhR, hgΔ, hhΔ, phiDih_mul]
        · rw [leftSub_mul_of_one hgf, rightSub_mul_of_one hgf]
          refine ⟨ih1.1.1 _ _ hgL hhR, ih1.1.1 _ _ hgR hhL, ?_⟩
          rw [ih1.2.2 _ _ hgL hhR, ih1.2.2 _ _ hgR hhL, hgΔ, hhΔ, phiDih_mul, phiDih_phiDih]
      have hJinv : ∀ g : AutOp (m + 3), IsInJ p q (m + 3) g → IsInJ p q (m + 3) g⁻¹ := by
        intro g hg
        rw [isInJ_succ_three] at hg ⊢
        rcases hg with ⟨hgL, hgR, hgΔ⟩
        have hΔinv : ∀ x : AutOp (m + 2), IsInJ p q (m + 2) x →
            deltaVal p q (m + 2) x⁻¹ = (deltaVal p q (m + 2) x)⁻¹ := fun x hx ↦ by
          apply eq_inv_of_mul_eq_one_left
          rw [← ih1.2.2 _ _ (ih1.1.2 x hx) hx, inv_mul_cancel, deltaVal_one_elem]
        rcases zmod2_cases (rootFlip g) with hgf | hgf
        · simp only [leftSub_inv, rightSub_inv, hgf, ↓reduceIte]
          refine ⟨ih1.1.2 _ hgL, ih1.1.2 _ hgR, ?_⟩
          rw [hΔinv _ hgL, hΔinv _ hgR, hgΔ, phiDih_inv]
        · have h10 : (1 : ZMod 2) ≠ 0 := by decide
          simp only [leftSub_inv, rightSub_inv, hgf, h10, ↓reduceIte]
          refine ⟨ih1.1.2 _ hgR, ih1.1.2 _ hgL, ?_⟩
          rw [hΔinv _ hgR, hΔinv _ hgL, hgΔ, phiDih_inv, phiDih_phiDih]
      have hψmul : ∀ g h : AutOp (m + 3), IsInJ p q (m + 3) g → IsInJ p q (m + 3) h →
          psiVal p q (m + 3) (g * h) = psiVal p q (m + 3) g + psiVal p q (m + 3) h := by
        intro g h hg hh
        by_cases hodd : Odd (m + 3)
        · rw [isInJ_succ_three] at hg hh
          rcases hg with ⟨hgL, hgR, _⟩
          rcases hh with ⟨hhL, hhR, _⟩
          rw [psiVal_odd hodd, psiVal_odd hodd, psiVal_odd hodd]
          have hsum : psiVal p q (m + 2) (leftSub (g * h)) +
                psiVal p q (m + 2) (rightSub (g * h)) =
              (psiVal p q (m + 2) (leftSub g) + psiVal p q (m + 2) (rightSub g)) +
                (psiVal p q (m + 2) (leftSub h) + psiVal p q (m + 2) (rightSub h)) := by
            rcases zmod2_cases (rootFlip g) with hgf | hgf
            · rw [leftSub_mul_of_zero hgf, rightSub_mul_of_zero hgf, ih1.2.1 _ _ hgL hhL,
                ih1.2.1 _ _ hgR hhR]
              ring
            · rw [leftSub_mul_of_one hgf, rightSub_mul_of_one hgf, ih1.2.1 _ _ hgL hhR,
                ih1.2.1 _ _ hgR hhL]
              ring
          rw [hsum, map_add, add_mul]
        · have heven : Even (m + 3) := Nat.not_odd_iff_even.mp hodd
          rcases m with _ | k
          · exact absurd heven (by decide)
          · have ih2 := ih (k + 2) (by omega)
            have hdef_g := (isInJ_even_iff p q heven g).mp hg
            have hdef_h := (isInJ_even_iff p q heven h).mp hh
            have hgL := hdef_g.1
            have hgR := hdef_g.2.1
            have hhL := hdef_h.1
            have hhR := hdef_h.2.1
            rw [isInJ_succ_three] at hgL hgR hhL hhR
            have hLf_mul : rootFlip (leftSub (g * h)) =
                rootFlip (leftSub g) + rootFlip (leftSub h) := by
              rcases zmod2_cases (rootFlip g) with hgf | hgf
              · rw [leftSub_mul_of_zero hgf, rootFlip_mul]
              · rw [leftSub_mul_of_one hgf, rootFlip_mul, hdef_h.2.2.1]
            have hsq : ((p + q : ℕ) : ZMod (2 ^ ((k + 4) / 2))) ^ 2 *
                  psiVal p q (k + 4) (g * h) =
                ((p + q : ℕ) : ZMod (2 ^ ((k + 4) / 2))) ^ 2 *
                  (psiVal p q (k + 4) g + psiVal p q (k + 4) h) := by
              rw [mul_add, mul_sq_psiVal_even hpq heven (g * h),
                mul_sq_psiVal_even hpq heven g, mul_sq_psiVal_even hpq heven h]
              have hk : (k + 2) / 2 + 1 = (k + 4) / 2 := by
                have := Nat.even_iff.mp heven
                omega
              set c_big : ZMod 2 → ZMod (2 ^ ((k + 4) / 2)) := fun f ↦
                if f = 1 then
                  ((p + q : ℕ) : ZMod (2 ^ ((k + 4) / 2))) *
                    ((p : ZMod (2 ^ ((k + 4) / 2))) - (q : ZMod (2 ^ ((k + 4) / 2))))
                else 0
              have hadd_sub : zmodPowEq hk (twiceCast
                    (psiVal p q (k + 2) (leftSub (leftSub (g * h))) +
                      psiVal p q (k + 2) (leftSub (rightSub (g * h))))) =
                  zmodPowEq hk (twiceCast (psiVal p q (k + 2) (leftSub (leftSub g)) +
                    psiVal p q (k + 2) (leftSub (rightSub g)))) +
                  zmodPowEq hk (twiceCast (psiVal p q (k + 2) (leftSub (leftSub h)) +
                    psiVal p q (k + 2) (leftSub (rightSub h)))) -
                  if rootFlip (leftSub g) = 1 then 2 * c_big (rootFlip (leftSub h)) else 0 := by
                rcases zmod2_cases (rootFlip (leftSub g)) with hLf | hLf
                · have hRf : rootFlip (rightSub g) = 0 := hdef_g.2.2.1.symm.trans hLf
                  have hzero : (if rootFlip (leftSub g) = 1 then
                        2 * c_big (rootFlip (leftSub h)) else 0) = 0 := by
                    simp [hLf]
                  rw [hzero, sub_zero, ← map_add, ← map_add]
                  congr 2
                  rcases zmod2_cases (rootFlip g) with hgf | hgf
                  · rw [leftSub_mul_of_zero hgf, rightSub_mul_of_zero hgf,
                      leftSub_mul_of_zero hLf, leftSub_mul_of_zero hRf,
                      ih2.2.1 _ _ hgL.1 hhL.1, ih2.2.1 _ _ hgR.1 hhR.1]
                    ring
                  · rw [leftSub_mul_of_one hgf, rightSub_mul_of_one hgf,
                      leftSub_mul_of_zero hLf, leftSub_mul_of_zero hRf,
                      ih2.2.1 _ _ hgL.1 hhR.1, ih2.2.1 _ _ hgR.1 hhL.1]
                    ring
                · have hRf : rootFlip (rightSub g) = 1 := hdef_g.2.2.1.symm.trans hLf
                  have h4h_eq : psiVal p q (k + 2) (rightSub (leftSub h)) +
                        psiVal p q (k + 2) (rightSub (rightSub h)) =
                      (psiVal p q (k + 2) (leftSub (leftSub h)) +
                        psiVal p q (k + 2) (leftSub (rightSub h))) -
                        if rootFlip (leftSub h) = 1 then
                          ((p + q : ℕ) : ZMod (2 ^ ((k + 2) / 2))) *
                            ((p : ZMod (2 ^ ((k + 2) / 2))) - (q : ZMod (2 ^ ((k + 2) / 2))))
                        else 0 := by
                    rw [show psiVal p q (k + 2) (rightSub (leftSub h)) +
                          psiVal p q (k + 2) (rightSub (rightSub h)) =
                        (psiVal p q (k + 2) (leftSub (leftSub h)) +
                          psiVal p q (k + 2) (leftSub (rightSub h))) -
                        ((psiVal p q (k + 2) (leftSub (leftSub h)) -
                          psiVal p q (k + 2) (rightSub (leftSub h))) -
                          (psiVal p q (k + 2) (rightSub (rightSub h)) -
                            psiVal p q (k + 2) (leftSub (rightSub h)))) by ring,
                      hdef_h.2.2.2]
                    ring
                  have hcomb : psiVal p q (k + 2) (leftSub (leftSub (g * h))) +
                        psiVal p q (k + 2) (leftSub (rightSub (g * h))) =
                      (psiVal p q (k + 2) (leftSub (leftSub g)) +
                        psiVal p q (k + 2) (leftSub (rightSub g))) +
                      (psiVal p q (k + 2) (leftSub (leftSub h)) +
                        psiVal p q (k + 2) (leftSub (rightSub h))) -
                      if rootFlip (leftSub h) = 1 then
                        ((p + q : ℕ) : ZMod (2 ^ ((k + 2) / 2))) *
                          ((p : ZMod (2 ^ ((k + 2) / 2))) - (q : ZMod (2 ^ ((k + 2) / 2))))
                      else 0 := by
                    rcases zmod2_cases (rootFlip g) with hgf | hgf
                    · rw [leftSub_mul_of_zero hgf, rightSub_mul_of_zero hgf,
                        leftSub_mul_of_one hLf, leftSub_mul_of_one hRf,
                        ih2.2.1 _ _ hgL.1 hhL.2.1, ih2.2.1 _ _ hgR.1 hhR.2.1]
                      calc psiVal p q (k + 2) (leftSub (leftSub g)) +
                            psiVal p q (k + 2) (rightSub (leftSub h)) +
                            (psiVal p q (k + 2) (leftSub (rightSub g)) +
                              psiVal p q (k + 2) (rightSub (rightSub h)))
                          = (psiVal p q (k + 2) (leftSub (leftSub g)) +
                              psiVal p q (k + 2) (leftSub (rightSub g))) +
                            (psiVal p q (k + 2) (rightSub (leftSub h)) +
                              psiVal p q (k + 2) (rightSub (rightSub h))) := by ring
                        _ = _ := by rw [h4h_eq]; ring
                    · rw [leftSub_mul_of_one hgf, rightSub_mul_of_one hgf,
                        leftSub_mul_of_one hLf, leftSub_mul_of_one hRf,
                        ih2.2.1 _ _ hgL.1 hhR.2.1, ih2.2.1 _ _ hgR.1 hhL.2.1]
                      calc psiVal p q (k + 2) (leftSub (leftSub g)) +
                            psiVal p q (k + 2) (rightSub (rightSub h)) +
                            (psiVal p q (k + 2) (leftSub (rightSub g)) +
                              psiVal p q (k + 2) (rightSub (leftSub h)))
                          = (psiVal p q (k + 2) (leftSub (leftSub g)) +
                              psiVal p q (k + 2) (leftSub (rightSub g))) +
                            (psiVal p q (k + 2) (rightSub (leftSub h)) +
                              psiVal p q (k + 2) (rightSub (rightSub h))) := by ring
                        _ = _ := by rw [h4h_eq]; ring
                  rw [hcomb, map_sub, map_add, map_sub, map_add, hLf, ite_eq_left rfl]
                  congr 1
                  have htc := congrArg (zmodPowEq hk)
                    (twiceCast_delta_mul p q ((k + 2) / 2) (rootFlip (leftSub h)))
                  exact htc.trans (zmodPowEq_two_delta_mul p q hk (rootFlip (leftSub h)))
              change zmodPowEq hk (twiceCast (psiVal p q (k + 2) (leftSub (leftSub (g * h))) +
                    psiVal p q (k + 2) (leftSub (rightSub (g * h))))) -
                  c_big (rootFlip (leftSub (g * h))) =
                (zmodPowEq hk (twiceCast (psiVal p q (k + 2) (leftSub (leftSub g)) +
                    psiVal p q (k + 2) (leftSub (rightSub g)))) -
                  c_big (rootFlip (leftSub g))) +
                (zmodPowEq hk (twiceCast (psiVal p q (k + 2) (leftSub (leftSub h)) +
                    psiVal p q (k + 2) (leftSub (rightSub h)))) -
                  c_big (rootFlip (leftSub h)))
              rw [hadd_sub, hLf_mul]
              rcases zmod2_cases (rootFlip (leftSub g)) with hLf | hLf <;>
                rcases zmod2_cases (rootFlip (leftSub h)) with hRf | hRf
              · simp [c_big, hLf, hRf]
              · simp [c_big, hLf, hRf]; ring
              · simp [c_big, hLf, hRf]; ring
              · have h11 : (1 + 1 : ZMod 2) = 0 := by decide
                simp [c_big, hLf, hRf, h11]
                ring
            have hinv : (((p + q : ℕ) : ZMod (2 ^ ((k + 4) / 2))) ^ 2)⁻¹ *
                ((p + q : ℕ) : ZMod (2 ^ ((k + 4) / 2))) ^ 2 = 1 :=
              ZMod.inv_mul_of_unit _ ((isUnit_sum_pow_two hpq ((k + 4) / 2)).pow 2)
            have hfin := congrArg
              ((((p + q : ℕ) : ZMod (2 ^ ((k + 4) / 2))) ^ 2)⁻¹ * ·) hsq
            simpa only [← mul_assoc, hinv, one_mul] using hfin
      have hΔmul : ∀ g h : AutOp (m + 3), IsInJ p q (m + 3) g → IsInJ p q (m + 3) h →
          deltaVal p q (m + 3) (g * h) = deltaVal p q (m + 3) g * deltaVal p q (m + 3) h := by
        intro g h hg hh
        by_cases hodd : Odd (m + 3)
        · rw [isInJ_succ_three] at hg hh
          rcases hg with ⟨hgL, hgR, _⟩
          rcases hh with ⟨hhL, hhR, _⟩
          rw [deltaVal_odd hodd, deltaVal_odd hodd, deltaVal_odd hodd, mkDih_mul, rootFlip_mul]
          refine ext_dih rfl ?_
          simp only [dihX_mkDih]
          rcases zmod2_cases (rootFlip g) with hgf | hgf
          · rw [hgf, ite_eq_left rfl, leftSub_mul_of_zero hgf, rightSub_mul_of_zero hgf,
              ih1.2.1 _ _ hgL hhL, ih1.2.1 _ _ hgR hhR, ← map_add]
            congr 1
            ring
          · have h10 : (1 : ZMod 2) ≠ 0 := by decide
            rw [hgf, ite_eq_right h10, leftSub_mul_of_one hgf, rightSub_mul_of_one hgf,
              ih1.2.1 _ _ hgL hhR, ih1.2.1 _ _ hgR hhL, ← map_sub]
            congr 1
            ring
        · have heven : Even (m + 3) := Nat.not_odd_iff_even.mp hodd
          rcases m with _ | k
          · exact absurd heven (by decide)
          · have hdef_g := (isInJ_even_iff p q heven g).mp hg
            have hdef_h := (isInJ_even_iff p q heven h).mp hh
            rw [deltaVal_even heven, deltaVal_even heven, deltaVal_even heven,
              mkDih_mul, rootFlip_mul, hψmul g h hg hh]
            refine ext_dih rfl ?_
            simp only [dihX_mkDih]
            rcases zmod2_cases (rootFlip g) with hgf | hgf
            · rw [hgf, ite_eq_left rfl, rightSub_mul_of_zero hgf,
                ih1.2.1 _ _ hdef_g.2.1 hdef_h.2.1, map_add, map_add]
              ring
            · have h10 : (1 : ZMod 2) ≠ 0 := by decide
              rw [hgf, ite_eq_right h10, rightSub_mul_of_one hgf,
                ih1.2.1 _ _ hdef_g.2.1 hdef_h.1, map_add, map_add]
              have htwice := psiVal_even_twice_sum_eq hpq heven hh
              rw [map_add, map_add] at htwice
              calc ((p + q : ℕ) : ZMod (2 ^ ((k + 4) / 2))) *
                      (psiVal p q (k + 4) g + psiVal p q (k + 4) h) -
                    (zmodPowEq _ (twiceCast (psiVal p q (k + 3) (rightSub g))) +
                      zmodPowEq _ (twiceCast (psiVal p q (k + 3) (leftSub h))))
                  = ((p + q : ℕ) : ZMod (2 ^ ((k + 4) / 2))) * psiVal p q (k + 4) g -
                      zmodPowEq _ (twiceCast (psiVal p q (k + 3) (rightSub g))) -
                    ((p + q : ℕ) : ZMod (2 ^ ((k + 4) / 2))) * psiVal p q (k + 4) h +
                    (2 * (((p + q : ℕ) : ZMod (2 ^ ((k + 4) / 2))) * psiVal p q (k + 4) h) -
                      zmodPowEq _ (twiceCast (psiVal p q (k + 3) (leftSub h)))) := by ring
                _ = ((p + q : ℕ) : ZMod (2 ^ ((k + 4) / 2))) * psiVal p q (k + 4) g -
                      zmodPowEq _ (twiceCast (psiVal p q (k + 3) (rightSub g))) -
                    (((p + q : ℕ) : ZMod (2 ^ ((k + 4) / 2))) * psiVal p q (k + 4) h -
                      zmodPowEq _ (twiceCast (psiVal p q (k + 3) (rightSub h)))) := by
                    rw [htwice]; ring
      exact ⟨⟨hJmul, hJinv⟩, hψmul, hΔmul⟩

/-- Theorem 1(a): for `p + q` odd, `J_n^{p,q}` is a subgroup of `AutOp n`. -/
def JGroup (p q : ℕ) (hpq : Odd (p + q)) (n : ℕ) : Subgroup (AutOp n) where
  carrier := {g | IsInJ p q n g}
  one_mem' := by exact isInJ_one_mem_all p q n
  mul_mem' := by exact (theorem1_aux hpq n).1.1 _ _
  inv_mem' := by exact (theorem1_aux hpq n).1.2 _

@[simp, grind =]
theorem mem_JGroup_iff {p q : ℕ} {hpq : Odd (p + q)} {n : ℕ} {g : AutOp n} :
    g ∈ JGroup p q hpq n ↔ IsInJ p q n g := Iff.rfl

/-- If `g ∈ J_{n+1}^{p,q}`, then `leftSub g ∈ J_n^{p,q}`. -/
theorem leftSub_mem_JGroup {p q n : ℕ} {hpq : Odd (p + q)} {g : AutOp (n + 1)}
    (hg : g ∈ JGroup p q hpq (n + 1)) : leftSub g ∈ JGroup p q hpq n := by
  rcases n with _ | _ | m
  · trivial
  · trivial
  · exact hg.1

/-- If `g ∈ J_{n+1}^{p,q}`, then `rightSub g ∈ J_n^{p,q}`. -/
theorem rightSub_mem_JGroup {p q n : ℕ} {hpq : Odd (p + q)} {g : AutOp (n + 1)}
    (hg : g ∈ JGroup p q hpq (n + 1)) : rightSub g ∈ JGroup p q hpq n := by
  rcases n with _ | _ | m
  · trivial
  · trivial
  · exact hg.2.1

/-- Theorem 1(b): `ψ_n` as a group homomorphism `J_n^{p,q} →* Multiplicative (ZMod (2 ^ (n / 2)))`.
-/
def psiHom (p q : ℕ) (hpq : Odd (p + q)) (n : ℕ) :
    JGroup p q hpq n →* Multiplicative (ZMod (2 ^ (n / 2))) where
  toFun g := Multiplicative.ofAdd (psiVal p q n g.1)
  map_one' := by simp
  map_mul' g h := by
    change Multiplicative.ofAdd (psiVal p q n (g.1 * h.1)) =
      Multiplicative.ofAdd (psiVal p q n g.1) * Multiplicative.ofAdd (psiVal p q n h.1)
    rw [← ofAdd_add, (theorem1_aux hpq n).2.1 g.1 h.1 g.2 h.2]

@[simp, grind =]
theorem psiHom_apply {p q : ℕ} {hpq : Odd (p + q)} {n : ℕ} (g : JGroup p q hpq n) :
    psiHom p q hpq n g = Multiplicative.ofAdd (psiVal p q n g.1) := rfl

theorem psiVal_mul {p q : ℕ} {hpq : Odd (p + q)} {n : ℕ} {g h : AutOp n}
    (hg : g ∈ JGroup p q hpq n) (hh : h ∈ JGroup p q hpq n) :
    psiVal p q n (g * h) = psiVal p q n g + psiVal p q n h :=
  (theorem1_aux hpq n).2.1 g h hg hh

theorem psiVal_pow {p q : ℕ} {hpq : Odd (p + q)} {n : ℕ} {g : AutOp n}
    (hg : g ∈ JGroup p q hpq n) (k : ℕ) :
    psiVal p q n (g ^ k) = (k : ZMod (2 ^ (n / 2))) * psiVal p q n g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, psiVal_mul ((JGroup p q hpq n).pow_mem hg k) hg, ih, Nat.cast_succ,
      add_mul, one_mul]

/-- Theorem 1(c): `Δ_n` as a group homomorphism `J_n^{p,q} →* Dih (2 ^ (n / 2))`. -/
def deltaHom (p q : ℕ) (hpq : Odd (p + q)) (n : ℕ) :
    JGroup p q hpq n →* Dih (2 ^ (n / 2)) where
  toFun g := deltaVal p q n g.1
  map_one' := deltaVal_one_elem p q n
  map_mul' g h := by exact (theorem1_aux hpq n).2.2 g.1 h.1 g.2 h.2

@[simp, grind =]
theorem deltaHom_apply {p q : ℕ} {hpq : Odd (p + q)} {n : ℕ} (g : JGroup p q hpq n) :
    deltaHom p q hpq n g = deltaVal p q n g.1 := rfl

theorem deltaVal_mul {p q : ℕ} {hpq : Odd (p + q)} {n : ℕ} {g h : AutOp n}
    (hg : g ∈ JGroup p q hpq n) (hh : h ∈ JGroup p q hpq n) :
    deltaVal p q n (g * h) = deltaVal p q n g * deltaVal p q n h :=
  (theorem1_aux hpq n).2.2 g h hg hh

private lemma castHom_zmodPowEq_twiceCast {a b c : ℕ} (hca : c = a) (hba : a + 1 = b)
    (hdvd : 2 ^ c ∣ 2 ^ b) (z : ZMod (2 ^ a)) :
    ZMod.castHom hdvd (ZMod (2 ^ c)) (zmodPowEq hba (twiceCast z)) =
      2 * zmodPowEq hca.symm z := by
  subst hca; subst hba; exact castHom_twiceCast z

private lemma castHom_delta_mul (p q : ℕ) {a b c : ℕ} (hdvd : 2 ^ c ∣ 2 ^ b) (hca : c = a)
    (f : ZMod 2) :
    ZMod.castHom hdvd (ZMod (2 ^ c))
        (if f = 1 then
          ((p + q : ℕ) : ZMod (2 ^ b)) * ((p : ZMod (2 ^ b)) - (q : ZMod (2 ^ b)))
        else 0) =
      zmodPowEq hca.symm
        (if f = 1 then
          ((p + q : ℕ) : ZMod (2 ^ a)) * ((p : ZMod (2 ^ a)) - (q : ZMod (2 ^ a)))
        else 0) := by
  subst hca
  split_ifs
  · simp only [map_mul, map_sub, map_natCast]
  · simp

/-- Lemma 2 (`\label{mod}`): for `n = m + 3 ≥ 3` and `g ∈ J_{m+3}^{p,q}`,
`ψ_{m+3}(g) ≡ (ψ_{m+2}(g_L) + ψ_{m+2}(g_R)) / (p + q) (mod 2 ^ ⌊(m + 2) / 2⌋)`. -/
theorem psiVal_mod_half {p q m : ℕ} (hpq : Odd (p + q)) {g : AutOp (m + 3)}
    (hg : g ∈ JGroup p q hpq (m + 3)) :
    ZMod.castHom (pow_dvd_pow 2 (Nat.div_le_div_right (Nat.le_succ (m + 2))))
        (ZMod (2 ^ ((m + 2) / 2))) (psiVal p q (m + 3) g) =
      (psiVal p q (m + 2) (leftSub g) + psiVal p q (m + 2) (rightSub g)) *
        ((p + q : ℕ) : ZMod (2 ^ ((m + 2) / 2)))⁻¹ := by
  by_cases hodd : Odd (m + 3)
  · have heq : (m + 2) / 2 = (m + 3) / 2 := by
      have := Nat.odd_iff.mp hodd
      omega
    rw [psiVal_odd hodd,
      castHom_eq_zmodPowEq heq (pow_dvd_pow 2 (Nat.div_le_div_right (Nat.le_succ (m + 2)))),
      map_mul, zmodPowEq_trans, zmodPowEq_refl, zmodPowEq_inv, map_natCast]
  · have heven : Even (m + 3) := Nat.not_odd_iff_even.mp hodd
    rcases m with _ | k
    · exact absurd heven (by decide)
    · have hodd' : Odd (k + 3) := by
        obtain ⟨t, ht⟩ := heven
        refine ⟨t - 1, ?_⟩
        omega
      have hdef := (isInJ_even_iff p q heven g).mp hg
      have heq_sub : (k + 2) / 2 = (k + 3) / 2 := by
        have := Nat.odd_iff.mp hodd'
        omega
      have heq_div : (k + 2) / 2 + 1 = (k + 4) / 2 := by
        have := Nat.even_iff.mp heven
        omega
      have hsq := congrArg
        (ZMod.castHom (pow_dvd_pow 2 (Nat.div_le_div_right (Nat.le_succ (k + 3))))
          (ZMod (2 ^ ((k + 3) / 2))))
        (mul_sq_psiVal_even hpq heven g)
      rw [map_mul, map_pow, map_natCast, map_sub,
        castHom_zmodPowEq_twiceCast heq_sub.symm heq_div,
        castHom_delta_mul p q _ heq_sub.symm (rootFlip (leftSub g))] at hsq
      have h4 := congrArg (zmodPowEq heq_sub) hdef.2.2.2
      rw [map_sub, map_add, map_sub] at h4
      have hcomb : 2 * zmodPowEq heq_sub (psiVal p q (k + 2) (leftSub (leftSub g)) +
              psiVal p q (k + 2) (leftSub (rightSub g))) -
            zmodPowEq heq_sub
              (if rootFlip (leftSub g) = 1 then
                ((p + q : ℕ) : ZMod (2 ^ ((k + 2) / 2))) *
                  ((p : ZMod (2 ^ ((k + 2) / 2))) - (q : ZMod (2 ^ ((k + 2) / 2))))
              else 0) =
          zmodPowEq heq_sub (psiVal p q (k + 2) (leftSub (leftSub g)) +
              psiVal p q (k + 2) (rightSub (leftSub g))) +
            zmodPowEq heq_sub (psiVal p q (k + 2) (leftSub (rightSub g)) +
              psiVal p q (k + 2) (rightSub (rightSub g))) := by
        rw [map_add, map_add, map_add]
        rw [show 2 * (zmodPowEq heq_sub (psiVal p q (k + 2) (leftSub (leftSub g))) +
                zmodPowEq heq_sub (psiVal p q (k + 2) (leftSub (rightSub g)))) -
              zmodPowEq heq_sub
                (if rootFlip (leftSub g) = 1 then
                  ((p + q : ℕ) : ZMod (2 ^ ((k + 2) / 2))) *
                    ((p : ZMod (2 ^ ((k + 2) / 2))) - (q : ZMod (2 ^ ((k + 2) / 2))))
                else 0) =
              ((zmodPowEq heq_sub (psiVal p q (k + 2) (leftSub (leftSub g))) -
                  zmodPowEq heq_sub (psiVal p q (k + 2) (rightSub (leftSub g)))) -
                zmodPowEq heq_sub
                  (if rootFlip (leftSub g) = 1 then
                    ((p + q : ℕ) : ZMod (2 ^ ((k + 2) / 2))) *
                      ((p : ZMod (2 ^ ((k + 2) / 2))) - (q : ZMod (2 ^ ((k + 2) / 2))))
                  else 0)) +
                zmodPowEq heq_sub (psiVal p q (k + 2) (leftSub (leftSub g))) +
                zmodPowEq heq_sub (psiVal p q (k + 2) (rightSub (leftSub g))) +
                2 * zmodPowEq heq_sub (psiVal p q (k + 2) (leftSub (rightSub g))) by ring,
          h4]
        ring
      have hψL := (eq_mul_sum_inv_iff hpq _ _).mp (psiVal_odd hodd' (leftSub g))
      have hψR := (eq_mul_sum_inv_iff hpq _ _).mp (psiVal_odd hodd' (rightSub g))
      rw [hcomb, ← hψL, ← hψR, ← mul_add, pow_two, mul_assoc] at hsq
      have h1 := congrArg (((p + q : ℕ) : ZMod (2 ^ ((k + 3) / 2)))⁻¹ * ·) hsq
      simp only [← mul_assoc, sum_inv_mul_pow_two hpq ((k + 3) / 2), one_mul] at h1
      exact (eq_mul_sum_inv_iff hpq _ _).mpr h1

/-- Modulo-2 reduction of `ψ_n(g)` for `n ≥ 2`. -/
def psiModTwo {n : ℕ} (hn : 2 ≤ n) (p q : ℕ) (g : AutOp n) : ZMod 2 :=
  ZMod.castHom (pow_dvd_pow 2 (by omega : 1 ≤ n / 2)) (ZMod 2) (psiVal p q n g)

@[simp]
theorem psiModTwo_two (p q : ℕ) (g : AutOp 2) :
    psiModTwo (le_refl 2) p q g = rootFlip (leftSub g) := by
  rw [psiModTwo, psiVal_two_eq_rootFlip]
  change ZMod.cast (zmodPowEq (by decide : 1 = 2 / 2) (rootFlip (leftSub g))) = _
  rcases zmod2_cases (rootFlip (leftSub g)) with h | h <;> rw [h] <;> decide

theorem psiModTwo_mul {p q n : ℕ} (hpq : Odd (p + q)) (hn : 2 ≤ n) {g h : AutOp n}
    (hg : g ∈ JGroup p q hpq n) (hh : h ∈ JGroup p q hpq n) :
    psiModTwo hn p q (g * h) = psiModTwo hn p q g + psiModTwo hn p q h := by
  simp only [psiModTwo, psiVal_mul hg hh, map_add]

/-- Modulo-2 lemma (`kolakoski.tex` line 752): for `n = m + 3 ≥ 3` and `g ∈ J_{m+3}^{p,q}`,
`ψ_{m+3}(g) ≡ ψ_{m+2}(g_L) + ψ_{m+2}(g_R) (mod 2)`. -/
theorem psiModTwo_eq_add {p q m : ℕ} (hpq : Odd (p + q)) {g : AutOp (m + 3)}
    (hg : g ∈ JGroup p q hpq (m + 3)) :
    psiModTwo (by omega : 2 ≤ m + 3) p q g =
      psiModTwo (by omega : 2 ≤ m + 2) p q (leftSub g) +
        psiModTwo (by omega : 2 ≤ m + 2) p q (rightSub g) := by
  have hmod := psiVal_mod_half hpq hg
  have h2_div : 2 ∣ 2 ^ ((m + 2) / 2) := by
    simpa only [pow_one] using pow_dvd_pow 2 (by omega : 1 ≤ (m + 2) / 2)
  have hcast := congrArg (ZMod.castHom h2_div (ZMod 2)) hmod
  have hL : ZMod.castHom h2_div (ZMod 2) (ZMod.castHom
      (pow_dvd_pow 2 (Nat.div_le_div_right (Nat.le_succ (m + 2))))
      (ZMod (2 ^ ((m + 2) / 2))) (psiVal p q (m + 3) g)) =
      psiModTwo (by omega : 2 ≤ m + 3) p q g := by
    obtain ⟨z, hz⟩ := ZMod.intCast_surjective (psiVal p q (m + 3) g)
    rw [psiModTwo, ← hz, map_intCast, map_intCast, map_intCast]
  rw [hL, map_mul, map_add] at hcast
  have hpq2 : ((p + q : ℕ) : ZMod 2) = 1 := by
    obtain ⟨k, hk⟩ := hpq
    rw [hk, Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul,
      zero_add, Nat.cast_one]
  have hinv2 : ZMod.castHom h2_div (ZMod 2) ((p + q : ℕ) : ZMod (2 ^ ((m + 2) / 2)))⁻¹ = 1 := by
    have hu := congrArg (ZMod.castHom h2_div (ZMod 2)) (sum_inv_mul_pow_two hpq ((m + 2) / 2))
    rw [map_mul, map_natCast, hpq2, mul_one, map_one] at hu
    exact hu
  rw [hinv2, mul_one] at hcast
  exact hcast

end JGroupAndMaps

end Papers.arxiv_2605_14234

end
