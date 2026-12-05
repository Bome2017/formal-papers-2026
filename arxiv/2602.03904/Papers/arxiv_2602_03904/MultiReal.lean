module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debjyoti Chatterjee, Shashi Bajaj
   Mukherjee, "Frequency Sensitive Duplicate Detection Using Multi-Metric Spaces",
   arXiv:2602.03904 (v1), https://arxiv.org/abs/2602.03904. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic

/-!
# Multi Real Numbers

Formalizes the multi-real number system $m(\mathbb{R})$, its lexicographic total order, its
commutative semiring operations $\oplus$ and $\otimes$, and the non-negative multi-real cone
$m(\mathbb{R}^+)$ from Section 4 of Chatterjee and Mukherjee, *Frequency Sensitive Duplicate
Detection Using Multi-Metric Spaces* (`arXiv:2602.03904v1`).

## Main declarations

- `MultiReal`: multi-real number $R_a^k$ consisting of a real value `val : ℝ` and a multiplicity
  `mult : ℕ`.
- `MultiReal.instLinearOrder`: lexicographic total order on `MultiReal`.
- `MultiReal.instCommSemiring`: commutative semiring structure $(m(\mathbb{R}), \oplus, \otimes)$
  with additive identity $0_m = R_0^0$ and multiplicative identity $1_m = R_1^1$.
- `MultiReal.instAddLeftMono` and `MultiReal.instAddRightMono`: compatibility of $\le$ with
  addition $\oplus$.
- `counterexample_mul_order_compat`, `counterexample_mul_order_compat_nonneg`,
  `not_mul_le_mul_right`, and `not_mul_le_mul_right_of_nonneg`: explicit counterexamples and
  direct disproofs showing that multiplication by $R_c^m$ does not preserve $\le$ in general,
  even when $R_c^m \ge R_0^0$ (specifically for $R_0^3 \le R_1^0$ and $R_0^2 \ge R_0^0$).
- `mul_le_mul_right_of_pos_val`, `mul_le_mul_left_of_pos_val`, and
  `mul_le_mul_right_of_nonneg_iff`: exact conditions under which multiplication by $R_c^m$
  preserves $\le$.
- `NonnegMultiReal` and `NonnegMultiReal.pos_of_pos_val`: subtype `{x : MultiReal // 0 ≤ x}` of
  non-negative multi-real numbers $m(\mathbb{R}^+)$ and strict positivity for $a > 0$.

## Source correspondence

- Section 4, Definition 1 (`main.tex:183-185`): `MultiReal`, `NonnegMultiReal`,
  `NonnegMultiReal.pos_of_pos_val`.
- Section 4, Definition 3 (`main.tex:196-215`): `MultiReal.ext`, `MultiReal.instLinearOrder`.
- Section 4, Definition 4 (`main.tex:217-222`): `MultiReal.instAdd`, `MultiReal.instMul`.
- Section 4.1, Theorem (`main.tex:224-320`): `MultiReal.instCommSemiring`,
  `MultiReal.instAddLeftMono`, `MultiReal.instAddRightMono`, `mul_le_mul_right_of_pos_val`,
  `mul_le_mul_left_of_pos_val`, `mul_le_mul_right_of_nonneg_iff`.

## Formalization notes

1. In Definition 1 (`main.tex:184`), $m(\mathbb{R}^+)$ is written with $a > 0$, whereas
   Sections 5–7 use $d(P_x^i, P_x^i) = R_0^0 \in m(\mathbb{R}^+)$ and
   $R_0^{f(k,\ell)} \in m(\mathbb{R}^+)$. Here `NonnegMultiReal` formalizes $m(\mathbb{R}^+)$
   as `0 ≤ x` (`0 ≤ a`), while `NonnegMultiReal.pos_of_pos_val` records that $a > 0$ gives
   strict positivity $0_m < R_a^k$.
2. In Section 4.1 (`main.tex:224-225, 313-316`), multiplicative order-compatibility of $\le$ is
   stated without excluding $c = 0$: when $c = 0$ and $m > 0$, $R_0^3 \le R_1^0$ and
   $R_0^0 \le R_0^2$, whereas $R_0^3 \otimes R_0^2 = R_0^6 > R_0^0 = R_1^0 \otimes R_0^2$. We
   include explicit counterexamples and direct disproofs (`not_mul_le_mul_right`,
   `not_mul_le_mul_right_of_nonneg`) alongside the sharp monotonicity characterization (`0 < c`,
   or `m = 0` when `0 ≤ c`).
-/

public section

namespace Papers.arxiv_2602_03904

/-- Multi-real number $R_a^k \in m(\mathbb{R})$ with real value $a \in \mathbb{R}$ and
multiplicity $k \in \mathbb{N}_0$. -/
@[ext]
structure MultiReal where
  /-- Numerical real value $a \in \mathbb{R}$. -/
  val : ℝ
  /-- Multiplicity or frequency count $k \in \mathbb{N}_0$. -/
  mult : ℕ

namespace MultiReal

/-- Constructor $R_a^k$ for a multi-real number with value $a$ and multiplicity $k$. -/
@[expose]
def mk' (a : ℝ) (k : ℕ) : MultiReal := ⟨a, k⟩

@[simp]
theorem mk'_val (a : ℝ) (k : ℕ) : (mk' a k).val = a := rfl

@[simp]
theorem mk'_mult (a : ℝ) (k : ℕ) : (mk' a k).mult = k := rfl

/-- Strict lexicographic order $R_a^i < R_b^j \iff a < b \lor (a = b \land i < j)$. -/
instance instLT : LT MultiReal where
  lt x y := x.val < y.val ∨ (x.val = y.val ∧ x.mult < y.mult)

/-- Lexicographic order $R_a^i \le R_b^j \iff R_a^i = R_b^j \lor R_a^i < R_b^j$. -/
instance instLE : LE MultiReal where
  le x y := x = y ∨ x < y

theorem lt_iff {x y : MultiReal} :
    x < y ↔ x.val < y.val ∨ (x.val = y.val ∧ x.mult < y.mult) := Iff.rfl

theorem le_iff_eq_or_lt {x y : MultiReal} : x ≤ y ↔ x = y ∨ x < y := Iff.rfl

theorem le_iff {x y : MultiReal} :
    x ≤ y ↔ x.val < y.val ∨ (x.val = y.val ∧ x.mult ≤ y.mult) := by
  constructor
  · rintro (rfl | hlt)
    · exact Or.inr ⟨rfl, le_rfl⟩
    · rcases hlt with hval | ⟨hval, hmult⟩
      · exact Or.inl hval
      · exact Or.inr ⟨hval, le_of_lt hmult⟩
  · rintro (hval | ⟨hval, hmult⟩)
    · exact Or.inr (Or.inl hval)
    · rcases eq_or_lt_of_le hmult with hmult_eq | hmult_lt
      · left
        exact MultiReal.ext hval hmult_eq
      · exact Or.inr (Or.inr ⟨hval, hmult_lt⟩)

theorem val_le_of_le {x y : MultiReal} (h : x ≤ y) : x.val ≤ y.val := by
  rcases le_iff.mp h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

theorem le_of_val_le_of_mult_le {x y : MultiReal} (hv : x.val ≤ y.val) (hm : x.mult ≤ y.mult) :
    x ≤ y := by
  rcases lt_or_eq_of_le hv with hlt | heq
  · exact le_iff.mpr (Or.inl hlt)
  · exact le_iff.mpr (Or.inr ⟨heq, hm⟩)

private theorem multiReal_le_refl (x : MultiReal) : x ≤ x := Or.inl rfl

private theorem multiReal_le_trans {x y z : MultiReal} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  rw [le_iff] at hxy hyz ⊢
  rcases hxy with hxy_v | ⟨hxy_v, hxy_m⟩ <;> rcases hyz with hyz_v | ⟨hyz_v, hyz_m⟩
  · exact Or.inl (lt_trans hxy_v hyz_v)
  · exact Or.inl (hyz_v ▸ hxy_v)
  · exact Or.inl (hxy_v.symm ▸ hyz_v)
  · exact Or.inr ⟨hxy_v.trans hyz_v, le_trans hxy_m hyz_m⟩

private theorem multiReal_lt_iff_le_not_ge (x y : MultiReal) : x < y ↔ x ≤ y ∧ ¬ y ≤ x := by
  constructor
  · intro hlt
    refine ⟨Or.inr hlt, fun hyx ↦ ?_⟩
    rcases le_iff.mp hyx with hyx_v | ⟨hyx_v, hyx_m⟩
    · rcases hlt with hxy_v | ⟨hxy_v, _⟩
      · exact lt_asymm hxy_v hyx_v
      · rw [hxy_v] at hyx_v
        exact lt_irrefl _ hyx_v
    · rcases hlt with hxy_v | ⟨_, hxy_m⟩
      · rw [hyx_v] at hxy_v
        exact lt_irrefl _ hxy_v
      · exact not_lt_of_ge hyx_m hxy_m
  · rintro ⟨(rfl | hlt), hnot⟩
    · exact False.elim (hnot (Or.inl rfl))
    · exact hlt

private theorem multiReal_le_antisymm {x y : MultiReal} (hxy : x ≤ y) (hyx : y ≤ x) : x = y := by
  rcases hxy with rfl | hlt
  · rfl
  · exact False.elim (((multiReal_lt_iff_le_not_ge x y).mp hlt).2 hyx)

private theorem multiReal_le_total (x y : MultiReal) : x ≤ y ∨ y ≤ x := by
  rcases lt_trichotomy x.val y.val with hlt | heq | hgt
  · exact Or.inl (le_iff.mpr (Or.inl hlt))
  · rcases le_total x.mult y.mult with hm | hm
    · exact Or.inl (le_iff.mpr (Or.inr ⟨heq, hm⟩))
    · exact Or.inr (le_iff.mpr (Or.inr ⟨heq.symm, hm⟩))
  · exact Or.inr (le_iff.mpr (Or.inl hgt))

/-- Lexicographic total order on `MultiReal`. -/
noncomputable instance instLinearOrder : LinearOrder MultiReal where
  le_refl x := by exact multiReal_le_refl x
  le_trans _ _ _ hxy hyz := by exact multiReal_le_trans hxy hyz
  lt_iff_le_not_ge x y := by exact multiReal_lt_iff_le_not_ge x y
  le_antisymm _ _ hxy hyx := by exact multiReal_le_antisymm hxy hyx
  le_total x y := by exact multiReal_le_total x y
  toDecidableLE := Classical.decRel _

/-- Multi-zero $0_m = R_0^0$. -/
instance instZero : Zero MultiReal where
  zero := ⟨0, 0⟩

@[simp]
theorem zero_val : (0 : MultiReal).val = 0 := rfl

@[simp]
theorem zero_mult : (0 : MultiReal).mult = 0 := rfl

/-- Multi-one $1_m = R_1^1$. -/
instance instOne : One MultiReal where
  one := ⟨1, 1⟩

@[simp]
theorem one_val : (1 : MultiReal).val = 1 := rfl

@[simp]
theorem one_mult : (1 : MultiReal).mult = 1 := rfl

/-- Multi-real addition $R_a^k \oplus R_b^\ell = R_{a+b}^{k+\ell}$. -/
instance instAdd : Add MultiReal where
  add x y := ⟨x.val + y.val, x.mult + y.mult⟩

@[simp]
theorem add_val (x y : MultiReal) : (x + y).val = x.val + y.val := rfl

@[simp]
theorem add_mult (x y : MultiReal) : (x + y).mult = x.mult + y.mult := rfl

/-- Multi-real multiplication $R_a^k \otimes R_b^\ell = R_{ab}^{k\ell}$. -/
instance instMul : Mul MultiReal where
  mul x y := ⟨x.val * y.val, x.mult * y.mult⟩

@[simp]
theorem mul_val (x y : MultiReal) : (x * y).val = x.val * y.val := rfl

@[simp]
theorem mul_mult (x y : MultiReal) : (x * y).mult = x.mult * y.mult := rfl

/-- Commutative semiring structure on $(m(\mathbb{R}), \oplus, \otimes)$ with identities
$0_m = R_0^0$ and $1_m = R_1^1$. -/
instance instCommSemiring : CommSemiring MultiReal where
  add_assoc a b c := MultiReal.ext (add_assoc _ _ _) (Nat.add_assoc _ _ _)
  zero_add a := MultiReal.ext (zero_add _) (Nat.zero_add _)
  add_zero a := MultiReal.ext (add_zero _) (Nat.add_zero _)
  add_comm a b := MultiReal.ext (add_comm _ _) (Nat.add_comm _ _)
  nsmul n a := ⟨n • a.val, n * a.mult⟩
  nsmul_zero a := MultiReal.ext (zero_nsmul _) (Nat.zero_mul _)
  nsmul_succ n a := MultiReal.ext (succ_nsmul _ _) (Nat.succ_mul n a.mult)
  mul_assoc a b c := MultiReal.ext (mul_assoc _ _ _) (Nat.mul_assoc _ _ _)
  one_mul a := MultiReal.ext (one_mul _) (Nat.one_mul _)
  mul_one a := MultiReal.ext (mul_one _) (Nat.mul_one _)
  mul_comm a b := MultiReal.ext (mul_comm _ _) (Nat.mul_comm _ _)
  zero_mul a := MultiReal.ext (zero_mul _) (Nat.zero_mul _)
  mul_zero a := MultiReal.ext (mul_zero _) (Nat.mul_zero _)
  left_distrib a b c := MultiReal.ext (left_distrib _ _ _) (Nat.left_distrib _ _ _)
  right_distrib a b c := MultiReal.ext (right_distrib _ _ _) (Nat.right_distrib _ _ _)
  npow n a := ⟨a.val ^ n, a.mult ^ n⟩
  npow_zero a := MultiReal.ext (pow_zero _) (Nat.pow_zero _)
  npow_succ n a := MultiReal.ext (pow_succ _ _) (Nat.pow_succ _ _)

/-- Compatibility of the lexicographic order on `MultiReal` with left addition. -/
instance instAddLeftMono : AddLeftMono MultiReal where
  elim c a b hab := by
    change a ≤ b at hab
    change c + a ≤ c + b
    rw [le_iff] at hab ⊢
    rcases hab with hlt | ⟨heq, hm⟩
    · exact Or.inl (add_lt_add_right hlt c.val)
    · exact Or.inr ⟨congrArg (c.val + ·) heq, Nat.add_le_add_left hm c.mult⟩

/-- Compatibility of the lexicographic order on `MultiReal` with right addition. -/
instance instAddRightMono : AddRightMono MultiReal where
  elim c a b hab := by
    change a ≤ b at hab
    change a + c ≤ b + c
    rw [le_iff] at hab ⊢
    rcases hab with hlt | ⟨heq, hm⟩
    · exact Or.inl (add_lt_add_left hlt c.val)
    · exact Or.inr ⟨congrArg (· + c.val) heq, Nat.add_le_add_right hm c.mult⟩

/-- Counterexample showing that unrestricted multiplication on `MultiReal` does not preserve
$\le$ (even when multiplying by $R_0^2 \ge R_0^0$): $R_0^3 \le R_1^0$ and $R_0^0 \le R_0^2$,
yet $\neg (R_0^3 \otimes R_0^2 \le R_1^0 \otimes R_0^2)$. -/
theorem counterexample_mul_order_compat_nonneg :
    let x : MultiReal := ⟨0, 3⟩
    let y : MultiReal := ⟨1, 0⟩
    let z : MultiReal := ⟨0, 2⟩
    x ≤ y ∧ (0 : MultiReal) ≤ z ∧ ¬ (x * z ≤ y * z) := by
  dsimp only
  refine ⟨le_iff.mpr (Or.inl zero_lt_one), le_iff.mpr (Or.inr ⟨rfl, Nat.zero_le 2⟩), fun h ↦ ?_⟩
  rcases le_iff.mp h with hlt | ⟨_, hm⟩
  · simp at hlt
  · simp at hm

/-- Counterexample showing that multiplication by negative-value multi-reals reverses $\le$:
$R_0^0 \le R_1^0$, yet $\neg (R_0^0 \otimes R_{-1}^0 \le R_1^0 \otimes R_{-1}^0)$. -/
theorem counterexample_mul_order_compat :
    let x : MultiReal := ⟨0, 0⟩
    let y : MultiReal := ⟨1, 0⟩
    let z : MultiReal := ⟨-1, 0⟩
    x ≤ y ∧ ¬ (x * z ≤ y * z) := by
  dsimp only
  refine ⟨le_iff.mpr (Or.inl zero_lt_one), fun h ↦ ?_⟩
  rcases le_iff.mp h with hlt | ⟨heq, _⟩
  · simp only [mul_val, zero_mul, one_mul] at hlt
    exact lt_asymm zero_lt_one (neg_pos.mp hlt)
  · simp at heq

/-- Direct disproof of unrestricted multiplicative order-compatibility on `MultiReal`
(`main.tex:224-225`). -/
theorem not_mul_le_mul_right :
    ¬ ∀ x y z : MultiReal, x ≤ y → x * z ≤ y * z := by
  intro h
  obtain ⟨hxy, hnot⟩ := counterexample_mul_order_compat
  exact hnot (h _ _ _ hxy)

/-- Direct disproof of multiplicative order-compatibility for non-negative multipliers
$z \ge 0_m$ (`main.tex:224-225, 313-316`). -/
theorem not_mul_le_mul_right_of_nonneg :
    ¬ ∀ x y z : MultiReal, x ≤ y → (0 : MultiReal) ≤ z → x * z ≤ y * z := by
  intro h
  obtain ⟨hxy, hz, hnot⟩ := counterexample_mul_order_compat_nonneg
  exact hnot (h _ _ _ hxy hz)

/-- Repaired multiplicative order-compatibility: multiplying on the right by $R_c^m$ with
strictly positive real component $c > 0$ preserves $\le$ on `MultiReal`. -/
theorem mul_le_mul_right_of_pos_val {x y z : MultiReal} (hxy : x ≤ y) (hz : 0 < z.val) :
    x * z ≤ y * z := by
  rw [le_iff] at hxy ⊢
  rcases hxy with hlt | ⟨heq, hm⟩
  · exact Or.inl (mul_lt_mul_of_pos_right hlt hz)
  · exact Or.inr ⟨congrArg (· * z.val) heq, Nat.mul_le_mul_right z.mult hm⟩

/-- Repaired left multiplicative order-compatibility: multiplying on the left by $R_c^m$ with
strictly positive real component $c > 0$ preserves $\le$ on `MultiReal`. -/
theorem mul_le_mul_left_of_pos_val {x y z : MultiReal} (hxy : x ≤ y) (hz : 0 < z.val) :
    z * x ≤ z * y := by
  rw [mul_comm z x, mul_comm z y]
  exact mul_le_mul_right_of_pos_val hxy hz

/-- Exact characterization of multiplicative order-compatibility for non-negative $z \ge 0_m$:
right multiplication by $z$ is monotone on `MultiReal` if and only if $z.\mathrm{val} > 0$ or
$z.\mathrm{mult} = 0$ (i.e., $z = 0_m$). -/
theorem mul_le_mul_right_of_nonneg_iff {z : MultiReal} (hz : (0 : MultiReal) ≤ z) :
    (∀ x y : MultiReal, x ≤ y → x * z ≤ y * z) ↔ 0 < z.val ∨ z.mult = 0 := by
  have hz_val : 0 ≤ z.val := val_le_of_le hz
  constructor
  · intro hmono
    rcases lt_or_eq_of_le hz_val with hpos | hzero
    · exact Or.inl hpos
    · right
      have h := hmono ⟨0, 1⟩ ⟨1, 0⟩ (le_iff.mpr (Or.inl zero_lt_one))
      rcases le_iff.mp h with hlt | ⟨_, hm⟩
      · simp [← hzero] at hlt
      · dsimp [mul_mult] at hm
        omega
  · rintro (hpos | hmult0) x y hxy
    · exact mul_le_mul_right_of_pos_val hxy hpos
    · rcases lt_or_eq_of_le hz_val with hpos | hzero
      · exact mul_le_mul_right_of_pos_val hxy hpos
      · have hz0 : z = 0 := MultiReal.ext hzero.symm hmult0
        simp [hz0]

end MultiReal

/-- Non-negative multi-real numbers
$m(\mathbb{R}^+) = \{R_a^k \in m(\mathbb{R}) : R_0^0 \le R_a^k\}$ (equivalently $0 \le a$,
correcting the strict $a > 0$ typo at `main.tex:184` so that $0_m = R_0^0 \in m(\mathbb{R}^+)$ as
required throughout Sections 5–7). -/
abbrev NonnegMultiReal := {x : MultiReal // (0 : MultiReal) ≤ x}

namespace NonnegMultiReal

/-- Characterization of non-negative multi-reals: $0_m \le R_a^k \iff 0 \le a$. -/
theorem nonneg_iff {x : MultiReal} : (0 : MultiReal) ≤ x ↔ 0 ≤ x.val := by
  rw [MultiReal.le_iff]
  simp only [MultiReal.zero_val, MultiReal.zero_mult, Nat.zero_le, and_true]
  constructor
  · rintro (hlt | heq)
    · exact le_of_lt hlt
    · exact le_of_eq heq
  · intro h
    rcases lt_or_eq_of_le h with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr heq

/-- Every multi-real with strictly positive real component ($a > 0$, as in `main.tex:184`) is
strictly positive in $m(\mathbb{R}^+)$. -/
theorem pos_of_pos_val {x : NonnegMultiReal} (hx : 0 < x.1.val) :
    (0 : NonnegMultiReal) < x := by
  exact MultiReal.lt_iff.mpr (Or.inl hx)

/-- Witness that $R_0^0 \notin \{R_a^k \mid 0 < a\}$ whereas $R_0^0 \in m(\mathbb{R}^+)$. -/
theorem zero_not_strict_pos_val_and_nonneg :
    ¬ (0 < (0 : MultiReal).val) ∧ (0 : MultiReal) ≤ 0 :=
  ⟨lt_irrefl 0, le_rfl⟩

/-- Construct a non-negative multi-real $R_a^k \in m(\mathbb{R}^+)$ from `0 ≤ a`. -/
@[expose]
def mkOfNonneg {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : NonnegMultiReal :=
  ⟨⟨a, k⟩, nonneg_iff.mpr ha⟩

@[simp]
theorem mkOfNonneg_val {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : (mkOfNonneg ha k).1.val = a := rfl

@[simp]
theorem mkOfNonneg_mult {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : (mkOfNonneg ha k).1.mult = k := rfl

/-- Construct the zero-value multi-real $R_0^k \in m(\mathbb{R}^+)$ with multiplicity $k$. -/
@[expose]
def ofNatMult (k : ℕ) : NonnegMultiReal :=
  mkOfNonneg le_rfl k

@[simp]
theorem ofNatMult_val (k : ℕ) : (ofNatMult k).1.val = 0 := rfl

@[simp]
theorem ofNatMult_mult (k : ℕ) : (ofNatMult k).1.mult = k := rfl

@[simp]
theorem coe_zero : ((0 : NonnegMultiReal) : MultiReal) = 0 := rfl

@[simp]
theorem ofNatMult_zero : ofNatMult 0 = 0 := Subtype.ext rfl

@[simp]
theorem coe_add (x y : NonnegMultiReal) : ((x + y : NonnegMultiReal) : MultiReal) = x.1 + y.1 :=
  rfl

@[simp]
theorem ofNatMult_add (k ℓ : ℕ) : ofNatMult k + ofNatMult ℓ = ofNatMult (k + ℓ) := by
  ext <;> simp

theorem self_le_add_right (x y : NonnegMultiReal) : x ≤ x + y := by
  have h : x + 0 ≤ x + y := add_le_add_right y.2 x
  simpa using h

theorem self_le_add_left (x y : NonnegMultiReal) : y ≤ x + y := by
  have h : 0 + y ≤ x + y := add_le_add_left x.2 y
  simpa using h

@[simp]
theorem ofNatMult_lt_ofNatMult_iff {k ℓ : ℕ} : ofNatMult k < ofNatMult ℓ ↔ k < ℓ := by
  change (⟨0, k⟩ : MultiReal) < ⟨0, ℓ⟩ ↔ k < ℓ
  simp [MultiReal.lt_iff]

@[simp]
theorem ofNatMult_le_ofNatMult_iff {k ℓ : ℕ} : ofNatMult k ≤ ofNatMult ℓ ↔ k ≤ ℓ := by
  change (⟨0, k⟩ : MultiReal) ≤ ⟨0, ℓ⟩ ↔ k ≤ ℓ
  simp [MultiReal.le_iff]

end NonnegMultiReal

end Papers.arxiv_2602_03904
