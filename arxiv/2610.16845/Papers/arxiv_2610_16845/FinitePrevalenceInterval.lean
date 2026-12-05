module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Larsson, "Feature Normalization under
   Finite Training Budgets", arXiv:2610.16845 (v1), https://arxiv.org/abs/2610.16845. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16845.FinitePrevalenceBounds
import Mathlib.Analysis.Complex.Exponential

/-!
# Certified Fixed-Point Interval Arithmetic and Branch-and-Bound Checker

Exact `Int` fixed-point interval arithmetic at scale `S = 10^16`, certified enclosure of
`exp(-x)` on `[0, 16]` via Horner series and iterated squaring, parameter-box enclosures for
`rareVar` and `rareWeight`, and a generic binary branch-and-bound tree verifier. All computable
evaluators run inside Lean's kernel via `decide` with standard Lean axioms.

## Main declarations

* `Papers.arxiv_2610_16845.IVal` / `OMem`: fixed-point `Int` intervals scaled by `10^16`.
* `Papers.arxiv_2610_16845.oExp` / `IVal.expNeg?`: certified lower/upper enclosure of `exp(-x)`
  on `[0, 16]`.
* `Papers.arxiv_2610_16845.CertTree` / `verifyTree`: binary subdivision trees over `[0, 1]`,
  `q`, and `τ`, together with soundness theorem `verifyTree_sound`.

## Source correspondence

* Supports Appendix A.5 (`main.tex` lines 1043–1120) and Table 1 of `arXiv:2610.16845v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16845

/-! ### Exact `Int` Fixed-Point Interval Arithmetic (`S = 10^16`) -/

/-- Fixed-point scale `S = 10^16`. -/
abbrev S : ℤ := 10000000000000000

/-- Real-valued fixed-point scale `Sr = 10^16`. -/
noncomputable abbrev Sr : ℝ := (S : ℝ)

lemma S_pos : (0 : ℤ) < S := by norm_num

lemma Sr_pos : 0 < Sr := by norm_num

/-- Ceiling integer division `⌈a / b⌉` for positive `b`. -/
@[expose] def ceilDiv (a b : ℤ) : ℤ := -((-a).ediv b)

private lemma ediv_le_div_real {a b : ℤ} (hb : 0 < b) :
    ((a.ediv b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) :=
  (le_div_iff₀' (by exact_mod_cast hb : (0 : ℝ) < b)).mpr (by
    exact_mod_cast show b * a.ediv b ≤ a by
      have := Int.emod_nonneg a hb.ne'; have := Int.mul_ediv_add_emod a b
      rw [show a.ediv b = a / b from rfl]; linarith)

private lemma div_real_le_ceilDiv {a b : ℤ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) :=
  (div_le_iff₀' (by exact_mod_cast hb : (0 : ℝ) < b)).mpr (by
    exact_mod_cast show a ≤ b * ceilDiv a b by
      have := Int.emod_nonneg (-a) hb.ne'; have := Int.mul_ediv_add_emod (-a) b
      rw [ceilDiv, show (-a).ediv b = (-a) / b from rfl]; linarith)

/-- Fixed-point `Int` interval `[lo / 10^16, hi / 10^16]`. -/
structure IVal where
  /-- Scaled lower endpoint. -/
  lo : ℤ
  /-- Scaled upper endpoint. -/
  hi : ℤ
  deriving DecidableEq

/-- Membership predicate `v.lo / 10^16 ≤ x ≤ v.hi / 10^16`. -/
@[expose] def IVal.mem (v : IVal) (x : ℝ) : Prop := (v.lo : ℝ) / Sr ≤ x ∧ x ≤ (v.hi : ℝ) / Sr

/-- Point interval `[n / 10^16, n / 10^16]`. -/
@[expose] def IVal.pt (n : ℤ) : IVal := ⟨n, n⟩

lemma IVal.pt_mem (n : ℤ) : (IVal.pt n).mem ((n : ℝ) / Sr) := ⟨le_rfl, le_rfl⟩

/-- Certified enclosure of rational `num / den`. -/
@[expose] def IVal.rat (num den : ℤ) : IVal := ⟨(num * S).ediv den, ceilDiv (num * S) den⟩

/-- Interval addition. -/
@[expose] def IVal.add (a b : IVal) : IVal := ⟨a.lo + b.lo, a.hi + b.hi⟩

/-- Interval subtraction. -/
@[expose] def IVal.sub (a b : IVal) : IVal := ⟨a.lo - b.hi, a.hi - b.lo⟩

/-- Interval negation. -/
@[expose] def IVal.neg (a : IVal) : IVal := ⟨-a.hi, -a.lo⟩

/-- Interval pointwise minimum with scaled integer constant `c / 10^16`. -/
@[expose] def IVal.minConst (c : ℤ) (a : IVal) : IVal := ⟨min c a.lo, min c a.hi⟩

/-- Upper bound `max |lo| |hi|` on the scaled absolute value of elements in `a`. -/
@[expose] def IVal.absHi (a : IVal) : ℤ := max (|a.lo|) (|a.hi|)

lemma IVal.rat_mem {num den : ℤ} (hd : 0 < den) :
    (IVal.rat num den).mem ((num : ℝ) / (den : ℝ)) :=
  ⟨(div_le_iff₀ Sr_pos).mpr ((ediv_le_div_real hd).trans_eq (by push_cast; ring)),
   (le_div_iff₀ Sr_pos).mpr ((div_real_le_ceilDiv hd).trans_eq' (by push_cast; ring))⟩

private lemma IVal.add_mem {a b : IVal} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (a.add b).mem (x + y) :=
  ⟨by simpa [IVal.add, Int.cast_add, add_div] using add_le_add hx.1 hy.1,
   by simpa [IVal.add, Int.cast_add, add_div] using add_le_add hx.2 hy.2⟩

lemma IVal.sub_mem {a b : IVal} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (a.sub b).mem (x - y) :=
  ⟨by simpa [IVal.sub, Int.cast_sub, sub_div] using sub_le_sub hx.1 hy.2,
   by simpa [IVal.sub, Int.cast_sub, sub_div] using sub_le_sub hx.2 hy.1⟩

private lemma IVal.neg_mem {a : IVal} {x : ℝ} (hx : a.mem x) : a.neg.mem (-x) :=
  ⟨by simpa [IVal.neg, Int.cast_neg, neg_div] using neg_le_neg hx.2,
   by simpa [IVal.neg, Int.cast_neg, neg_div] using neg_le_neg hx.1⟩

private lemma IVal.minConst_mem {c : ℤ} {a : IVal} {x : ℝ} (hx : a.mem x) :
    (a.minConst c).mem (min ((c : ℝ) / Sr) x) := by
  simp only [IVal.mem, IVal.minConst, Int.cast_min, ← min_div_div_right Sr_pos.le]
  exact ⟨min_le_min_left _ hx.1, min_le_min_left _ hx.2⟩

lemma IVal.absHi_le {a : IVal} {x : ℝ} (hx : a.mem x) : |x| ≤ (a.absHi : ℝ) / Sr := by
  have habs : |x| ≤ max (|(a.lo : ℝ) / Sr|) (|(a.hi : ℝ) / Sr|) := abs_le.mpr
    ⟨(by linarith [le_max_left (|(a.lo : ℝ) / Sr|) (|(a.hi : ℝ) / Sr|),
      neg_abs_le ((a.lo : ℝ) / Sr)] : -max _ _ ≤ (a.lo : ℝ) / Sr).trans hx.1,
     hx.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  exact habs.trans_eq (by
    rw [abs_div, abs_div, abs_of_pos Sr_pos, IVal.absHi, Int.cast_max, Int.cast_abs,
      Int.cast_abs, max_div_div_right Sr_pos.le])

/-- Certified interval multiplication. -/
@[expose] def IVal.mul (a b : IVal) : IVal :=
  if 0 ≤ a.lo then
    if 0 ≤ b.lo then ⟨(a.lo * b.lo).ediv S, ceilDiv (a.hi * b.hi) S⟩
    else if b.hi ≤ 0 then ⟨(a.hi * b.lo).ediv S, ceilDiv (a.lo * b.hi) S⟩
    else ⟨(a.hi * b.lo).ediv S, ceilDiv (a.hi * b.hi) S⟩
  else
    let p1 := a.lo * b.lo; let p2 := a.lo * b.hi
    let p3 := a.hi * b.lo; let p4 := a.hi * b.hi
    ⟨(min (min p1 p2) (min p3 p4)).ediv S, ceilDiv (max (max p1 p2) (max p3 p4)) S⟩

private lemma mul_mem_corners {u0 u1 u v0 v1 v : ℝ}
    (hu0 : u0 ≤ u) (hu1 : u ≤ u1) (hv0 : v0 ≤ v) (hv1 : v ≤ v1) :
    min (min (u0 * v0) (u0 * v1)) (min (u1 * v0) (u1 * v1)) ≤ u * v ∧
      u * v ≤ max (max (u0 * v0) (u0 * v1)) (max (u1 * v0) (u1 * v1)) := by
  have hf : ∀ w : ℝ, min (w * v0) (w * v1) ≤ w * v ∧ w * v ≤ max (w * v0) (w * v1) := fun w ↦ by
    rcases le_total 0 w with hw | hw
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hv0 hw),
        (mul_le_mul_of_nonneg_left hv1 hw).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hv1 hw),
        (mul_le_mul_of_nonpos_left hv0 hw).trans (le_max_left _ _)⟩
  have h1 : min (u0 * v) (u1 * v) ≤ u * v ∧ u * v ≤ max (u0 * v) (u1 * v) := by
    rcases le_total 0 v with hv | hv
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hu0 hv),
        (mul_le_mul_of_nonneg_right hu1 hv).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hu1 hv),
        (mul_le_mul_of_nonpos_right hu0 hv).trans (le_max_left _ _)⟩
  exact ⟨(min_le_min (hf u0).1 (hf u1).1).trans h1.1, h1.2.trans (max_le_max (hf u0).2 (hf u1).2)⟩

lemma IVal.mul_mem {a b : IVal} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (a.mul b).mem (x * y) := by
  have hu0 := (div_le_iff₀ Sr_pos).mp hx.1; have hu1 := (le_div_iff₀ Sr_pos).mp hx.2
  have hv0 := (div_le_iff₀ Sr_pos).mp hy.1; have hv1 := (le_div_iff₀ Sr_pos).mp hy.2
  have hxy : (x * Sr) * (y * Sr) = (x * y) * (Sr * Sr) := by ring
  have mk_mem : ∀ {lo hi : ℤ}, (lo : ℝ) ≤ (x * Sr) * (y * Sr) →
      (x * Sr) * (y * Sr) ≤ (hi : ℝ) → IVal.mem ⟨lo.ediv S, ceilDiv hi S⟩ (x * y) :=
    fun hlo hhi ↦ ⟨(div_le_iff₀ Sr_pos).mpr ((ediv_le_div_real S_pos).trans
        ((div_le_iff₀ Sr_pos).mpr (by rw [mul_assoc, ← hxy]; exact hlo))),
      (le_div_iff₀ Sr_pos).mpr (le_trans ((le_div_iff₀ Sr_pos).mpr
        (by rw [mul_assoc, ← hxy]; exact hhi)) (div_real_le_ceilDiv S_pos))⟩
  rw [IVal.mul]; split_ifs with ha hb hbh
  · have : (0 : ℝ) ≤ a.lo := by exact_mod_cast ha
    have : (0 : ℝ) ≤ b.lo := by exact_mod_cast hb
    exact mk_mem (by rw [Int.cast_mul]; nlinarith) (by rw [Int.cast_mul]; nlinarith)
  · have : (0 : ℝ) ≤ a.lo := by exact_mod_cast ha
    have : (b.hi : ℝ) ≤ 0 := by exact_mod_cast hbh
    exact mk_mem (by rw [Int.cast_mul]; nlinarith) (by rw [Int.cast_mul]; nlinarith)
  · have : (0 : ℝ) ≤ a.lo := by exact_mod_cast ha
    have : (b.lo : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hb
    have : (0 : ℝ) ≤ b.hi := by exact_mod_cast le_of_not_ge hbh
    exact mk_mem (by rw [Int.cast_mul]; nlinarith) (by rw [Int.cast_mul]; nlinarith)
  · have hc := mul_mem_corners hu0 hu1 hv0 hv1
    exact mk_mem (by push_cast; exact hc.1) (by push_cast; exact hc.2)

/-- Exact integer scaling of an interval. -/
@[expose] def IVal.scale (k : ℤ) (a : IVal) : IVal :=
  if 0 ≤ k then ⟨k * a.lo, k * a.hi⟩ else ⟨k * a.hi, k * a.lo⟩

private lemma IVal.scale_mem (k : ℤ) {a : IVal} {x : ℝ} (ha : a.mem x) :
    (a.scale k).mem ((k : ℝ) * x) := by
  rw [IVal.scale]; split_ifs with hk
  · have hkR : (0 : ℝ) ≤ k := by exact_mod_cast hk
    exact ⟨by rw [Int.cast_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left ha.1 hkR,
      by rw [Int.cast_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left ha.2 hkR⟩
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast Int.le_of_not_le hk
    exact ⟨by rw [Int.cast_mul, mul_div_assoc]; exact mul_le_mul_of_nonpos_left ha.2 hkR,
      by rw [Int.cast_mul, mul_div_assoc]; exact mul_le_mul_of_nonpos_left ha.1 hkR⟩

/-- Certified interval halving `a / 2`. -/
@[expose] def IVal.half (a : IVal) : IVal := ⟨a.lo.ediv 2, ceilDiv a.hi 2⟩

private lemma IVal.half_mem {a : IVal} {x : ℝ} (ha : a.mem x) : a.half.mem (x / 2) := by
  have h2 : (0 : ℤ) < 2 := by norm_num
  have hlo : ((a.lo.ediv 2 : ℤ) : ℝ) ≤ (a.lo : ℝ) / 2 := by
    simpa only [Int.cast_ofNat] using @ediv_le_div_real a.lo 2 h2
  have hhi : (a.hi : ℝ) / 2 ≤ ((ceilDiv a.hi 2 : ℤ) : ℝ) := by
    simpa only [Int.cast_ofNat] using @div_real_le_ceilDiv a.hi 2 h2
  exact ⟨(div_le_div_of_nonneg_right hlo Sr_pos.le).trans
      (by rw [div_right_comm]; exact div_le_div_of_nonneg_right ha.1 zero_le_two),
    (div_le_div_of_nonneg_right ha.2 zero_le_two).trans
      (by rw [div_right_comm]; exact div_le_div_of_nonneg_right hhi Sr_pos.le)⟩

/-- Certified interval division `a / b` when `0 < b.lo`. -/
@[expose] def IVal.div? (a b : IVal) : Option IVal :=
  if b.lo ≤ 0 then none
  else some ⟨if 0 ≤ a.lo then (a.lo * S).ediv b.hi else (a.lo * S).ediv b.lo,
    if 0 ≤ a.hi then ceilDiv (a.hi * S) b.lo else ceilDiv (a.hi * S) b.hi⟩

private lemma ediv_Sr_le {a b : ℤ} (hb : 0 < b) :
    (((a * S).ediv b : ℤ) : ℝ) / Sr ≤ ((a : ℝ) / Sr) / ((b : ℝ) / Sr) := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ Sr_pos]
  exact (ediv_le_div_real hb).trans_eq (by push_cast; field_simp [Sr_pos.ne', hbR.ne'])

private lemma le_ceilDiv_Sr {a b : ℤ} (hb : 0 < b) :
    ((a : ℝ) / Sr) / ((b : ℝ) / Sr) ≤ ((ceilDiv (a * S) b : ℤ) : ℝ) / Sr := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ Sr_pos]
  exact (div_real_le_ceilDiv hb).trans_eq' (by push_cast; field_simp [Sr_pos.ne', hbR.ne'])

private lemma IVal.div?_mem {a b c : IVal} {x y : ℝ}
    (hdiv : a.div? b = some c) (hx : a.mem x) (hy : b.mem y) : c.mem (x / y) := by
  rw [IVal.div?] at hdiv
  by_cases hbl : b.lo ≤ 0
  · simp [hbl] at hdiv
  simp only [hbl, ↓reduceIte, Option.some.injEq] at hdiv; subst hdiv
  have hb0 : 0 < b.lo := Int.lt_of_not_ge hbl
  have hblR : (0 : ℝ) < b.lo := by exact_mod_cast hb0
  have hbhiR : (0 : ℝ) < b.hi := hblR.trans_le
    (by exact_mod_cast (div_le_div_iff_of_pos_right Sr_pos).mp (hy.1.trans hy.2))
  have hb1 : 0 < b.hi := by exact_mod_cast hbhiR
  have hy0 : 0 < y := (div_pos hblR Sr_pos).trans_le hy.1
  refine ⟨?_, ?_⟩
  · dsimp only; by_cases ha : 0 ≤ a.lo
    · simp only [ha, ↓reduceIte]
      exact (ediv_Sr_le hb1).trans ((div_le_div_iff₀ (div_pos hbhiR Sr_pos) hy0).mpr
        (by have : (0 : ℝ) ≤ a.lo / Sr := div_nonneg (by exact_mod_cast ha) Sr_pos.le
            nlinarith [hx.1, hy.2]))
    · simp only [ha, ↓reduceIte]
      exact (ediv_Sr_le hb0).trans ((div_le_div_iff₀ (div_pos hblR Sr_pos) hy0).mpr
        (by have : (a.lo : ℝ) / Sr ≤ 0 := div_nonpos_of_nonpos_of_nonneg
              (by exact_mod_cast Int.le_of_not_le ha) Sr_pos.le
            nlinarith [hx.1, hy.1]))
  · dsimp only; by_cases ha : 0 ≤ a.hi
    · simp only [ha, ↓reduceIte]
      exact ((div_le_div_iff₀ hy0 (div_pos hblR Sr_pos)).mpr
        (by have : (0 : ℝ) ≤ a.hi / Sr := div_nonneg (by exact_mod_cast ha) Sr_pos.le
            nlinarith [hx.2, hy.1])).trans (le_ceilDiv_Sr hb0)
    · simp only [ha, ↓reduceIte]
      exact ((div_le_div_iff₀ hy0 (div_pos hbhiR Sr_pos)).mpr
        (by have : (a.hi : ℝ) / Sr ≤ 0 := div_nonpos_of_nonpos_of_nonneg
              (by exact_mod_cast Int.le_of_not_le ha) Sr_pos.le
            nlinarith [hx.2, hy.2])).trans (le_ceilDiv_Sr hb1)

/-- Option-lifted interval membership invariant. -/
@[expose] def OMem (o : Option IVal) (x : ℝ) : Prop := ∀ v, o = some v → v.mem x

lemma OMem.of_some {v : IVal} {x : ℝ} (h : v.mem x) : OMem (some v) x :=
  fun _ hv ↦ Option.some.inj hv ▸ h

/-- Exact integer constant as an option interval. -/
@[expose] def ip (n : ℤ) : Option IVal := some (IVal.pt (n * S))

lemma om_ip (n : ℤ) : OMem (ip n) (n : ℝ) := fun v hv ↦ by
  cases hv; simpa [Int.cast_mul, mul_div_assoc, div_self Sr_pos.ne'] using IVal.pt_mem (n * S)

lemma om_rat {num den : ℤ} (hd : 0 < den) :
    OMem (some (IVal.rat num den)) ((num : ℝ) / (den : ℝ)) := OMem.of_some (IVal.rat_mem hd)

lemma om1 : OMem (ip 1) 1 := by simpa using om_ip 1
lemma om2 : OMem (ip 2) 2 := by simpa using om_ip 2
lemma om3 : OMem (ip 3) 3 := by simpa using om_ip 3
lemma om4 : OMem (ip 4) 4 := by simpa using om_ip 4
lemma om5 : OMem (ip 5) 5 := by simpa using om_ip 5
lemma om8 : OMem (ip 8) 8 := by simpa using om_ip 8

/-- Option-lifted interval addition. -/
@[expose] def oAdd (a b : Option IVal) : Option IVal :=
  match a, b with | some x, some y => some (x.add y) | _, _ => none

/-- Option-lifted interval subtraction. -/
@[expose] def oSub (a b : Option IVal) : Option IVal :=
  match a, b with | some x, some y => some (x.sub y) | _, _ => none

/-- Option-lifted interval multiplication. -/
@[expose] def oMul (a b : Option IVal) : Option IVal :=
  match a, b with | some x, some y => some (x.mul y) | _, _ => none

/-- Option-lifted interval negation. -/
@[expose] def oNeg (a : Option IVal) : Option IVal :=
  match a with | some x => some x.neg | none => none

/-- Option-lifted interval integer scaling. -/
@[expose] def oScale (k : ℤ) (a : Option IVal) : Option IVal :=
  match a with | some x => some (x.scale k) | none => none

/-- Option-lifted interval halving. -/
@[expose] def oHalf (a : Option IVal) : Option IVal :=
  match a with | some x => some x.half | none => none

/-- Option-lifted interval division. -/
@[expose] def oDiv (a b : Option IVal) : Option IVal :=
  match a, b with | some x, some y => x.div? y | _, _ => none

/-- Option-lifted pointwise minimum with scaled constant `c / 10^16`. -/
@[expose] def oMinC (c : ℤ) (a : Option IVal) : Option IVal :=
  match a with | some x => some (x.minConst c) | none => none

lemma oAdd_mem {a b : Option IVal} {x y : ℝ} (ha : OMem a x) (hb : OMem b y) :
    OMem (oAdd a b) (x + y) := fun _ hv ↦ by
  cases a <;> cases b <;> cases hv; exact IVal.add_mem (ha _ rfl) (hb _ rfl)

lemma oSub_mem {a b : Option IVal} {x y : ℝ} (ha : OMem a x) (hb : OMem b y) :
    OMem (oSub a b) (x - y) := fun _ hv ↦ by
  cases a <;> cases b <;> cases hv; exact IVal.sub_mem (ha _ rfl) (hb _ rfl)

lemma oMul_mem {a b : Option IVal} {x y : ℝ} (ha : OMem a x) (hb : OMem b y) :
    OMem (oMul a b) (x * y) := fun _ hv ↦ by
  cases a <;> cases b <;> cases hv; exact IVal.mul_mem (ha _ rfl) (hb _ rfl)

lemma oNeg_mem {a : Option IVal} {x : ℝ} (ha : OMem a x) : OMem (oNeg a) (-x) :=
  fun _ hv ↦ by cases a <;> cases hv; exact IVal.neg_mem (ha _ rfl)

lemma oScale_mem (k : ℤ) {a : Option IVal} {x : ℝ} (ha : OMem a x) :
    OMem (oScale k a) ((k : ℝ) * x) := fun _ hv ↦ by
  cases a <;> cases hv; exact IVal.scale_mem k (ha _ rfl)

lemma oHalf_mem {a : Option IVal} {x : ℝ} (ha : OMem a x) : OMem (oHalf a) (x / 2) :=
  fun _ hv ↦ by cases a <;> cases hv; exact IVal.half_mem (ha _ rfl)

lemma oDiv_mem {a b : Option IVal} {x y : ℝ} (ha : OMem a x) (hb : OMem b y) :
    OMem (oDiv a b) (x / y) := fun _ hv ↦ by
  cases a with | none => cases hv | some u =>
  cases b with | none => cases hv | some w => exact IVal.div?_mem hv (ha u rfl) (hb w rfl)

lemma oMinC_mem {c : ℤ} {a : Option IVal} {x : ℝ} (ha : OMem a x) :
    OMem (oMinC c a) (min ((c : ℝ) / Sr) x) := fun _ hv ↦ by
  cases a <;> cases hv; exact IVal.minConst_mem (ha _ rfl)

/-- Check that an optional interval is present with lower endpoint at least `gap`. -/
@[expose] def checkOptLo (o : Option IVal) (gap : ℤ) : Bool :=
  match o with | some m => decide (gap ≤ m.lo) | none => false

lemma checkOptLo_sound {o : Option IVal} {gap : ℤ} {x : ℝ}
    (hx : OMem o x) (hchk : checkOptLo o gap = true) : (gap : ℝ) / Sr ≤ x := by
  cases o with
  | none => cases hchk
  | some m => exact (div_le_div_of_nonneg_right
      (by exact_mod_cast of_decide_eq_true hchk) Sr_pos.le).trans (hx m rfl).1

/-! ### Certified Exponential Enclosure `exp(-x)` for `0 ≤ x ≤ 16` -/

/-- Natural-number fixed-point scale `SN = 10^16`. -/
abbrev SN : ℕ := 10000000000000000

private lemma SN_pos : 0 < SN := by decide

private noncomputable def realExpHorner (u : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | rem + 1, k => 1 + u / (k : ℝ) * realExpHorner u rem (k + 1)

private lemma realExpHorner_eq (u : ℝ) (rem : ℕ) : ∀ k : ℕ, 1 ≤ k →
    realExpHorner u rem k = ∑ m ∈ Finset.range (rem + 1),
      u ^ m * ((k - 1).factorial : ℝ) / ((k - 1 + m).factorial : ℝ) := by
  induction rem with
  | zero => intro k _; simp [realExpHorner, div_self (by positivity : ((k - 1).factorial : ℝ) ≠ 0)]
  | succ rem ih =>
      intro k hk; rw [realExpHorner, ih (k + 1) (Nat.le_add_left 1 k)]
      have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk
      rw [Nat.add_sub_cancel, Finset.mul_sum, Finset.sum_range_succ' _ (rem + 1)]
      simp only [pow_zero, one_mul, Nat.add_zero,
        div_self (by positivity : ((k - 1).factorial : ℝ) ≠ 0)]
      rw [add_comm _ (1 : ℝ)]; congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hfact : (k : ℝ) * ((k - 1).factorial : ℝ) = (k.factorial : ℝ) := by
        exact_mod_cast show k * (k - 1).factorial = k.factorial by
          conv_rhs => rw [← hsub, Nat.factorial_succ, hsub]
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      rw [show k - 1 + (m + 1) = k + m by omega, pow_succ']; field_simp [hk0]; rw [← hfact]; ring

/-- Lower fixed-point Horner evaluation of `exp(t / (32 * 10^16))`. -/
@[expose] def expHornerLo (t : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => SN
  | rem + 1, k => SN + (expHornerLo t rem (k + 1) * t) / (32 * SN * k)

/-- Upper fixed-point Horner evaluation of `exp(t / (32 * 10^16))`. -/
@[expose] def expHornerHi (t : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => SN
  | rem + 1, k => SN + (expHornerHi t rem (k + 1) * t + 32 * SN * k - 1) / (32 * SN * k)

/-- Lower iterated squaring in scale `SN`. -/
@[expose] def sqIterLo (k z : ℕ) : ℕ := Nat.rec z (fun _ r ↦ (r * r) / SN) k

/-- One ceiling-rounded squaring step in scale `SN`. -/
@[expose] def sqStepHi (z : ℕ) : ℕ := (z * z + SN - 1) / SN

/-- Upper iterated squaring in scale `SN`. -/
@[expose] def sqIterHi (k z : ℕ) : ℕ := Nat.rec z (fun _ r ↦ sqStepHi r) k

/-- Certified lower bound for `exp(t / 10^16)` (`t ≥ 0`). -/
@[expose] def expPosLo (t : ℤ) : ℤ := (sqIterLo 5 (expHornerLo t.toNat 14 1) : ℤ)

/-- Certified upper bound for `exp(t / 10^16)` (`0 ≤ t ≤ 16 * 10^16`). -/
@[expose] def expPosHi (t : ℤ) : ℤ := (sqIterHi 5 (expHornerHi t.toNat 14 1 + 1) : ℤ)

private lemma nat_div_le_real {a b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) :=
  (le_div_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)).mpr (by exact_mod_cast Nat.div_mul_le_self a b)

private lemma real_div_le_nat_ceil {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) :=
  (div_le_iff₀ (by exact_mod_cast hb : (0 : ℝ) < b)).mpr (by
    exact_mod_cast show a ≤ ((a + b - 1) / b) * b by
      have h1 := Nat.div_add_mod (a + b - 1) b; rw [Nat.mul_comm b] at h1
      have h2 := Nat.mod_lt (a + b - 1) hb; omega)

private lemma expHornerLo_bounds (t rem : ℕ) : ∀ k : ℕ, 1 ≤ k → SN ≤ expHornerLo t rem k ∧
    (expHornerLo t rem k : ℝ) / Sr ≤ realExpHorner ((t : ℝ) / (32 * Sr)) rem k := by
  induction rem with
  | zero => intro k _; exact ⟨le_rfl, by rw [expHornerLo, realExpHorner]; norm_num⟩
  | succ rem ih =>
      intro k hk; obtain ⟨_, ihle⟩ := ih (k + 1) (Nat.le_add_left 1 k)
      have hk0 : 0 < k := Nat.succ_le_iff.mp hk
      have hden : 0 < 32 * SN * k := mul_pos (mul_pos (by decide) SN_pos) hk0
      have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
      have hd1 : (((expHornerLo t rem (k + 1) * t) / (32 * SN * k) : ℕ) : ℝ) / Sr ≤
          (t : ℝ) / (32 * Sr) / (k : ℝ) * realExpHorner ((t : ℝ) / (32 * Sr)) rem (k + 1) :=
        ((div_le_div_of_nonneg_right (nat_div_le_real hden) Sr_pos.le).trans_eq
          (by push_cast; field_simp [hkR.ne'])).trans
          ((mul_le_mul_of_nonneg_right ihle (by positivity)).trans_eq (mul_comm _ _))
      refine ⟨by rw [expHornerLo]; exact Nat.le_add_right _ _, ?_⟩
      rw [expHornerLo, realExpHorner, Nat.cast_add, add_div,
        show ((SN : ℕ) : ℝ) / Sr = 1 from by norm_num]
      exact add_le_add le_rfl hd1

private lemma expHornerHi_ge (t rem : ℕ) : ∀ k : ℕ, 1 ≤ k →
    realExpHorner ((t : ℝ) / (32 * Sr)) rem k ≤ (expHornerHi t rem k : ℝ) / Sr := by
  induction rem with
  | zero => intro k _; rw [expHornerHi, realExpHorner]; norm_num
  | succ rem ih =>
      intro k hk; have ihge := ih (k + 1) (Nat.le_add_left 1 k)
      have hk0 : 0 < k := Nat.succ_le_iff.mp hk
      have hden : 0 < 32 * SN * k := mul_pos (mul_pos (by decide) SN_pos) hk0
      have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
      have hd1 :
          (t : ℝ) / (32 * Sr) / (k : ℝ) * realExpHorner ((t : ℝ) / (32 * Sr)) rem (k + 1) ≤
            (((expHornerHi t rem (k + 1) * t + 32 * SN * k - 1) / (32 * SN * k) : ℕ) : ℝ) / Sr :=
        (((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right ihge (by positivity))).trans_eq
          (by push_cast; field_simp [hkR.ne'])).trans
          (div_le_div_of_nonneg_right (real_div_le_nat_ceil hden) Sr_pos.le)
      rw [expHornerHi, realExpHorner, Nat.cast_add, add_div,
        show ((SN : ℕ) : ℝ) / Sr = 1 from by norm_num]
      exact add_le_add le_rfl hd1

private lemma sqIterLo_ge_SN (k : ℕ) {z : ℕ} (hz : SN ≤ z) : SN ≤ sqIterLo k z := by
  induction k with
  | zero => exact hz
  | succ k ih =>
      change SN ≤ (sqIterLo k z * sqIterLo k z) / SN
      exact (by decide : (SN * SN) / SN = SN) ▸ Nat.div_le_div_right (Nat.mul_le_mul ih ih)

private lemma sqIterLo_le (k : ℕ) {z : ℕ} {A : ℝ} (hzA : (z : ℝ) / Sr ≤ A) :
    (sqIterLo k z : ℝ) / Sr ≤ A ^ (2 ^ k) := by
  induction k with
  | zero => change (z : ℝ) / Sr ≤ A ^ 1; simpa using hzA
  | succ k ih =>
      change ((sqIterLo k z * sqIterLo k z) / SN : ℕ) / Sr ≤ A ^ (2 ^ (k + 1))
      have hcast : ((sqIterLo k z * sqIterLo k z : ℕ) : ℝ) / (SN : ℝ) / Sr =
          ((sqIterLo k z : ℝ) / Sr) ^ 2 := by
        rw [Nat.cast_mul, show ((SN : ℕ) : ℝ) = Sr from by norm_num]; ring
      rw [show 2 ^ (k + 1) = 2 ^ k * 2 by ring, pow_mul]
      exact ((div_le_div_of_nonneg_right (nat_div_le_real SN_pos) Sr_pos.le).trans_eq hcast).trans
        (pow_le_pow_left₀ (by positivity) ih 2)

private lemma sqIterHi_ge (k : ℕ) {z : ℕ} {A : ℝ} (hA0 : 0 ≤ A) (hAz : A ≤ (z : ℝ) / Sr) :
    A ^ (2 ^ k) ≤ (sqIterHi k z : ℝ) / Sr := by
  induction k with
  | zero => change A ^ 1 ≤ (z : ℝ) / Sr; simpa using hAz
  | succ k ih =>
      change A ^ (2 ^ (k + 1)) ≤ (sqStepHi (sqIterHi k z) : ℝ) / Sr
      have hcast : ((sqIterHi k z : ℝ) / Sr) ^ 2 =
          ((sqIterHi k z * sqIterHi k z : ℕ) : ℝ) / (SN : ℝ) / Sr := by
        rw [Nat.cast_mul, show ((SN : ℕ) : ℝ) = Sr from by norm_num]; ring
      rw [sqStepHi, show 2 ^ (k + 1) = 2 ^ k * 2 by ring, pow_mul]
      exact ((pow_le_pow_left₀ (pow_nonneg hA0 _) ih 2).trans_eq hcast).trans
        (div_le_div_of_nonneg_right (real_div_le_nat_ceil SN_pos) Sr_pos.le)

private lemma expPosLo_mem {t : ℤ} (ht : 0 ≤ t) :
    S ≤ expPosLo t ∧ (expPosLo t : ℝ) / Sr ≤ Real.exp ((t : ℝ) / Sr) := by
  have htN : (t.toNat : ℝ) = (t : ℝ) := by exact_mod_cast Int.toNat_of_nonneg ht
  have hlo := expHornerLo_bounds t.toNat 14 1 le_rfl
  have hu0 : 0 ≤ (t : ℝ) / (32 * Sr) := div_nonneg (by exact_mod_cast ht) (by positivity)
  have hsum_eq : realExpHorner ((t.toNat : ℝ) / (32 * Sr)) 14 1 =
      ∑ m ∈ Finset.range 15, ((t : ℝ) / (32 * Sr)) ^ m / (m.factorial : ℝ) := by
    simpa [htN] using realExpHorner_eq ((t.toNat : ℝ) / (32 * Sr)) 14 1 le_rfl
  have hpow : (Real.exp ((t : ℝ) / (32 * Sr))) ^ (2 ^ 5) = Real.exp ((t : ℝ) / Sr) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  refine ⟨Int.ofNat_le.mpr (sqIterLo_ge_SN 5 hlo.1), ?_⟩
  rw [expPosLo, Int.cast_natCast]
  have hle := hlo.2.trans (hsum_eq.symm ▸ Real.sum_le_exp_of_nonneg hu0 15)
  exact (sqIterLo_le 5 hle).trans_eq hpow

private lemma expPosHi_mem {t : ℤ} (ht : 0 ≤ t) (ht16 : t ≤ 16 * S) :
    Real.exp ((t : ℝ) / Sr) ≤ (expPosHi t : ℝ) / Sr := by
  have htN : (t.toNat : ℝ) = (t : ℝ) := by exact_mod_cast Int.toNat_of_nonneg ht
  have hhi := expHornerHi_ge t.toNat 14 1 le_rfl
  have hu0 : 0 ≤ (t : ℝ) / (32 * Sr) := div_nonneg (by exact_mod_cast ht) (by positivity)
  have hu_half : (t : ℝ) / (32 * Sr) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [show (t : ℝ) ≤ (16 * S : ℝ) by exact_mod_cast ht16, show (Sr : ℝ) = (S : ℝ) by rfl]
  have hsum_eq : realExpHorner ((t.toNat : ℝ) / (32 * Sr)) 14 1 =
      ∑ m ∈ Finset.range 15, ((t : ℝ) / (32 * Sr)) ^ m / (m.factorial : ℝ) := by
    simpa [htN] using realExpHorner_eq ((t.toNat : ℝ) / (32 * Sr)) 14 1 le_rfl
  have hbd := Real.exp_bound' hu0 (hu_half.trans (by norm_num)) (n := 15) (by norm_num)
  have hfac : Nat.factorial 15 = 1307674368000 := by decide
  have hrem :
      ((t : ℝ) / (32 * Sr)) ^ 15 * ((15 : ℕ) + 1) / ((Nat.factorial 15 : ℝ) * 15) ≤ 1 / Sr :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu0 hu_half 15)
      (by norm_num)) (by positivity)).trans (by rw [hfac]; norm_num)
  have hexp_u : Real.exp ((t : ℝ) / (32 * Sr)) ≤ ((expHornerHi t.toNat 14 1 + 1 : ℕ) : ℝ) / Sr :=
    by rw [Nat.cast_add, Nat.cast_one, add_div]; rw [hsum_eq] at hhi; linarith [hbd, hhi, hrem]
  have hpow : (Real.exp ((t : ℝ) / (32 * Sr))) ^ (2 ^ 5) = Real.exp ((t : ℝ) / Sr) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [expPosHi, Int.cast_natCast, ← hpow]; exact sqIterHi_ge 5 (Real.exp_pos _).le hexp_u

/-- Certified interval enclosure of `exp(-x)` for `x ⊆ [0, 16]`. -/
@[expose] def IVal.expNeg? (x : IVal) : Option IVal :=
  if x.lo < 0 ∨ 16 * S < x.hi then none else (IVal.pt S).div? ⟨expPosLo x.lo, expPosHi x.hi⟩

private lemma IVal.expNeg?_mem {x c : IVal} {y : ℝ}
    (hexp : x.expNeg? = some c) (hx : x.mem y) : c.mem (Real.exp (-y)) := by
  rw [IVal.expNeg?] at hexp; by_cases hbad : x.lo < 0 ∨ 16 * S < x.hi
  · simp [hbad] at hexp
  simp only [hbad, ↓reduceIte] at hexp; push Not at hbad
  have hle : (x.lo : ℝ) ≤ (x.hi : ℝ) := (div_le_div_iff_of_pos_right Sr_pos).mp (hx.1.trans hx.2)
  have hxhi0 : 0 ≤ x.hi := by exact_mod_cast (by exact_mod_cast hbad.1 : (0 : ℝ) ≤ x.lo).trans hle
  have hexp_y : (⟨expPosLo x.lo, expPosHi x.hi⟩ : IVal).mem (Real.exp y) :=
    ⟨(expPosLo_mem hbad.1).2.trans (Real.exp_le_exp.mpr hx.1),
      (Real.exp_le_exp.mpr hx.2).trans (expPosHi_mem hxhi0 hbad.2)⟩
  have hdiv := IVal.div?_mem hexp (IVal.pt_mem S) hexp_y
  rwa [show (S : ℝ) / Sr / Real.exp y = Real.exp (-y) by
    rw [div_self Sr_pos.ne', one_div, Real.exp_neg]] at hdiv

/-- Option-lifted enclosure of `exp(-x)`. -/
@[expose] def oExp (a : Option IVal) : Option IVal :=
  match a with | some x => x.expNeg? | none => none

lemma oExp_mem {a : Option IVal} {x : ℝ} (ha : OMem a x) : OMem (oExp a) (Real.exp (-x)) :=
  fun _ hv ↦ by cases a with | none => cases hv | some u => exact IVal.expNeg?_mem hv (ha u rfl)

/-! ### Binary Branch-and-Bound Trees, Shared Tree Checker & Parameter Boxes -/

/-- Binary branch-and-bound certificate tree splitting `[0, 1]` grid index (`a`), `q`, or `τ`. -/
inductive CertTree : Type
  /-- Leaf box checked directly. -/
  | l : CertTree
  /-- Bisect the learning-rate grid index range `[j0, j1)`. -/
  | a (lo hi : CertTree) : CertTree
  /-- Bisect the fixed-point prevalence interval `[q0, q1]`. -/
  | q (lo hi : CertTree) : CertTree
  /-- Bisect the fixed-point budget interval `[t0, t1]`. -/
  | t (lo hi : CertTree) : CertTree

lemma rareVar_mono_Icc {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    rareVar x ≤ rareVar y := by
  rw [rareVar_def, rareVar_def]
  have : y * (1 - y) - x * (1 - x) = (y - x) * (1 - x - y) := by ring
  nlinarith

lemma rareWeight_anti_Icc {x y : ℝ} (hxy : x ≤ y) (hy1 : y ≤ 1) :
    rareWeight y ≤ rareWeight x := by
  rw [rareWeight_def, rareWeight_def]
  have : (1 - x) ^ 2 - (1 - y) ^ 2 = (y - x) * (2 - x - y) := by ring
  nlinarith

lemma pt_sub_one_mem (q : ℤ) : (IVal.pt (S - q)).mem (1 - (q : ℝ) / Sr) := by
  have hm := IVal.pt_mem (S - q)
  rwa [show ((S - q : ℤ) : ℝ) / Sr = 1 - (q : ℝ) / Sr by
    rw [Int.cast_sub, sub_div, div_self Sr_pos.ne']] at hm

lemma div_Sr_le_sixteenth {x : ℤ} (hx : x ≤ S / 16) : (x : ℝ) / Sr ≤ 1 / 16 :=
  (div_le_div_of_nonneg_right (by exact_mod_cast hx : (x : ℝ) ≤ ((S / 16 : ℤ) : ℝ))
    Sr_pos.le).trans_eq (by norm_num)

lemma one_le_div_Sr {x : ℤ} (hx : S ≤ x) : 1 ≤ (x : ℝ) / Sr :=
  (div_self Sr_pos.ne').symm.trans_le
    (div_le_div_of_nonneg_right (by exact_mod_cast hx) Sr_pos.le)

private lemma ediv2_bounds {a b : ℤ} (hab : a ≤ b) :
    a ≤ (a + b).ediv 2 ∧ (a + b).ediv 2 ≤ b := by
  rw [show (a + b).ediv 2 = (a + b) / 2 from rfl]; constructor <;> omega

/-- Certified box enclosure of `rareVar q = q (1 - q)` on `[q0, q1] ⊆ [0, 1/16]`. -/
@[expose] def rareVarBox (qBox : IVal) : IVal :=
  ⟨(qBox.lo * (S - qBox.lo)).ediv S, ceilDiv (qBox.hi * (S - qBox.hi)) S⟩

lemma rareVarBox_mem {q0 q1 : ℤ} {q : ℝ} (hq0 : 0 ≤ q0) (hq1 : q1 ≤ S / 16)
    (hq : (⟨q0, q1⟩ : IVal).mem q) : (rareVarBox ⟨q0, q1⟩).mem (rareVar q) ∧
      0 ≤ (rareVarBox ⟨q0, q1⟩).lo ∧ (rareVarBox ⟨q0, q1⟩).hi ≤ S / 16 := by
  have hq01 : q0 ≤ q1 := by
    exact_mod_cast (div_le_div_iff_of_pos_right Sr_pos).mp (hq.1.trans hq.2)
  have hq1_le : (q1 : ℝ) / Sr ≤ 1 / 16 := div_Sr_le_sixteenth hq1
  have hmul0 : (((q0 * (S - q0)).ediv S : ℤ) : ℝ) / Sr ≤ rareVar ((q0 : ℝ) / Sr) := by
    rw [rareVar_def, div_le_iff₀ Sr_pos]
    exact (ediv_le_div_real S_pos).trans_eq
      (by rw [Int.cast_mul, Int.cast_sub]; field_simp [Sr_pos.ne'])
  have hmul1 : rareVar ((q1 : ℝ) / Sr) ≤ ((ceilDiv (q1 * (S - q1)) S : ℤ) : ℝ) / Sr := by
    rw [rareVar_def, le_div_iff₀ Sr_pos]
    exact le_trans (le_of_eq (by rw [Int.cast_mul, Int.cast_sub]; field_simp [Sr_pos.ne']))
      (div_real_le_ceilDiv S_pos)
  have hq1_S : q1 ≤ S := hq1.trans (by decide : S / 16 ≤ S)
  have hb0_nn : 0 ≤ (rareVarBox ⟨q0, q1⟩).lo :=
    Int.ediv_nonneg (mul_nonneg hq0 (sub_nonneg.mpr (hq01.trans hq1_S))) S_pos.le
  have hb1_le : (rareVarBox ⟨q0, q1⟩).hi ≤ S / 16 := by
    rw [rareVarBox, ceilDiv]
    have hprod : q1 * (S - q1) ≤ (S / 16) * S :=
      mul_le_mul hq1 (sub_le_self S (hq0.trans hq01)) (sub_nonneg.mpr hq1_S) (by norm_num)
    have hed : -(S / 16) ≤ (-(q1 * (S - q1))).ediv S := (by
      norm_num : (-((S / 16) * S)).ediv S = -(S / 16)) ▸ Int.ediv_le_ediv S_pos (neg_le_neg hprod)
    exact (neg_le_neg hed).trans_eq (neg_neg _)
  exact ⟨⟨hmul0.trans (rareVar_mono_Icc hq.1 (hq.2.trans (hq1_le.trans (by norm_num)))),
    (rareVar_mono_Icc hq.2 (hq1_le.trans (by norm_num))).trans hmul1⟩, hb0_nn, hb1_le⟩

/-- Certified box enclosure of `rareWeight q = (1 - q)^2` on `[q0, q1] ⊆ [0, 1/16]`. -/
@[expose] def rareWeightBox (qBox : IVal) : IVal :=
  ⟨((S - qBox.hi) * (S - qBox.hi)).ediv S, ceilDiv ((S - qBox.lo) * (S - qBox.lo)) S⟩

lemma rareWeightBox_mem {q0 q1 : ℤ} {q : ℝ} (hq1 : q1 ≤ S / 16)
    (hq : (⟨q0, q1⟩ : IVal).mem q) :
    (rareWeightBox ⟨q0, q1⟩).mem (rareWeight q) ∧ 0 ≤ (rareWeightBox ⟨q0, q1⟩).lo := by
  have hq1_le : (q1 : ℝ) / Sr ≤ 1 / 16 := div_Sr_le_sixteenth hq1
  have hmul1 : ((((S - q1) * (S - q1)).ediv S : ℤ) : ℝ) / Sr ≤ rareWeight ((q1 : ℝ) / Sr) := by
    rw [rareWeight_def, div_le_iff₀ Sr_pos]
    exact (ediv_le_div_real S_pos).trans_eq
      (by rw [Int.cast_mul, Int.cast_sub]; field_simp [Sr_pos.ne'])
  have hmul0 :
      rareWeight ((q0 : ℝ) / Sr) ≤ ((ceilDiv ((S - q0) * (S - q0)) S : ℤ) : ℝ) / Sr := by
    rw [rareWeight_def, le_div_iff₀ Sr_pos]
    exact le_trans (le_of_eq (by rw [Int.cast_mul, Int.cast_sub]; field_simp [Sr_pos.ne']))
      (div_real_le_ceilDiv S_pos)
  exact ⟨⟨hmul1.trans (rareWeight_anti_Icc hq.2 (hq1_le.trans (by norm_num))),
    (rareWeight_anti_Icc hq.1 (hq.2.trans (hq1_le.trans (by norm_num)))).trans hmul0⟩,
    Int.ediv_nonneg (mul_self_nonneg _) S_pos.le⟩

/-- Generic recursive checker for a branch-and-bound certificate tree. -/
@[expose] def verifyTree (leaf : ℕ → ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool) :
    ℕ → ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → CertTree → Bool
  | j0, j1, q0, q1, t0, t1, gap, .l => leaf j0 j1 q0 q1 t0 t1 gap
  | j0, j1, q0, q1, t0, t1, gap, .a lo hi =>
      if j1 ≤ j0 + 1 then false
      else
        let jm := (j0 + j1) / 2
        verifyTree leaf j0 jm q0 q1 t0 t1 gap lo && verifyTree leaf jm j1 q0 q1 t0 t1 gap hi
  | j0, j1, q0, q1, t0, t1, gap, .q lo hi =>
      let qm := (q0 + q1).ediv 2
      verifyTree leaf j0 j1 q0 qm t0 t1 gap lo && verifyTree leaf j0 j1 qm q1 t0 t1 gap hi
  | j0, j1, q0, q1, t0, t1, gap, .t lo hi =>
      let tm := (t0 + t1).ediv 2
      verifyTree leaf j0 j1 q0 q1 t0 tm gap lo && verifyTree leaf j0 j1 q0 q1 tm t1 gap hi

lemma verifyTree_a {f : ℕ → ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool}
    {j0 j1 jm : ℕ} {q0 q1 t0 t1 gap : ℤ} {lo hi : CertTree}
    (h1 : verifyTree f j0 jm q0 q1 t0 t1 gap lo = true)
    (h2 : verifyTree f jm j1 q0 q1 t0 t1 gap hi = true)
    (_ : j0 + 1 < j1 := by decide) (hjm : (j0 + j1) / 2 = jm := by decide) :
    verifyTree f j0 j1 q0 q1 t0 t1 gap (.a lo hi) = true := by
  subst hjm; rw [verifyTree, ite_eq_right_iff.mpr (fun _ ↦ False.elim (by omega)),
    Bool.and_eq_true]; exact ⟨h1, h2⟩

lemma verifyTree_q {f : ℕ → ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool}
    {j0 j1 : ℕ} {q0 q1 qm t0 t1 gap : ℤ} {lo hi : CertTree}
    (h1 : verifyTree f j0 j1 q0 qm t0 t1 gap lo = true)
    (h2 : verifyTree f j0 j1 qm q1 t0 t1 gap hi = true) (hqm : (q0 + q1).ediv 2 = qm := by decide) :
    verifyTree f j0 j1 q0 q1 t0 t1 gap (.q lo hi) = true := by
  subst hqm; rw [verifyTree, Bool.and_eq_true]; exact ⟨h1, h2⟩

lemma verifyTree_t {f : ℕ → ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool}
    {j0 j1 : ℕ} {q0 q1 t0 t1 tm gap : ℤ} {lo hi : CertTree}
    (h1 : verifyTree f j0 j1 q0 q1 t0 tm gap lo = true)
    (h2 : verifyTree f j0 j1 q0 q1 tm t1 gap hi = true) (htm : (t0 + t1).ediv 2 = tm := by decide) :
    verifyTree f j0 j1 q0 q1 t0 t1 gap (.t lo hi) = true := by
  subst htm; rw [verifyTree, Bool.and_eq_true]; exact ⟨h1, h2⟩

lemma verifyTree_sound (leaf : ℕ → ℕ → ℤ → ℤ → ℤ → ℤ → ℤ → Bool)
    (P : ℤ → ℝ → ℝ → Fin 4096 → Prop)
    (hleaf : ∀ {j0 j1 : ℕ} {q0 q1 t0 t1 gap : ℤ},
      j0 + 1 ≤ j1 → j1 ≤ 4096 → 0 ≤ q0 → q0 ≤ q1 → q1 ≤ S / 16 → S ≤ t0 → t0 ≤ t1 →
      leaf j0 j1 q0 q1 t0 t1 gap = true → ∀ {q τ : ℝ} {j : Fin 4096},
        (⟨q0, q1⟩ : IVal).mem q → (⟨t0, t1⟩ : IVal).mem τ → j0 ≤ j.1 → j.1 + 1 ≤ j1 → P gap q τ j)
    (tree : CertTree) : ∀ {j0 j1 : ℕ} {q0 q1 t0 t1 gap : ℤ},
      j0 + 1 ≤ j1 → j1 ≤ 4096 → 0 ≤ q0 → q0 ≤ q1 → q1 ≤ S / 16 → S ≤ t0 → t0 ≤ t1 →
      verifyTree leaf j0 j1 q0 q1 t0 t1 gap tree = true → ∀ {q τ : ℝ} {j : Fin 4096},
        (⟨q0, q1⟩ : IVal).mem q → (⟨t0, t1⟩ : IVal).mem τ → j0 ≤ j.1 → j.1 + 1 ≤ j1 →
        P gap q τ j := by
  induction tree with
  | l => exact hleaf
  | a lo hi il ih =>
      intro j0 j1 q0 q1 t0 t1 gap hj01 hj1 hq0 hq01 hq1 ht0 ht01 hc q τ j hq hτ hj0 hj1'
      rw [verifyTree] at hc
      by_cases hbad : j1 ≤ j0 + 1
      · simp [hbad] at hc
      simp only [hbad, ↓reduceIte, Bool.and_eq_true] at hc
      set jm := (j0 + j1) / 2
      rcases lt_or_ge j.1 jm with h | h
      · exact il (by omega) (by omega) hq0 hq01 hq1 ht0 ht01 hc.1 hq hτ hj0 h
      · exact ih (by omega) hj1 hq0 hq01 hq1 ht0 ht01 hc.2 hq hτ h hj1'
  | q lo hi il ih =>
      intro j0 j1 q0 q1 t0 t1 gap hj01 hj1 hq0 hq01 hq1 ht0 ht01 hc q τ j hq hτ hj0 hj1'
      rw [verifyTree, Bool.and_eq_true] at hc; set qm := (q0 + q1).ediv 2
      obtain ⟨h1, h2⟩ := ediv2_bounds hq01
      rcases le_total q ((qm : ℝ) / Sr) with h | h
      · exact il hj01 hj1 hq0 h1 (h2.trans hq1) ht0 ht01 hc.1 ⟨hq.1, h⟩ hτ hj0 hj1'
      · exact ih hj01 hj1 (hq0.trans h1) h2 hq1 ht0 ht01 hc.2 ⟨h, hq.2⟩ hτ hj0 hj1'
  | t lo hi il ih =>
      intro j0 j1 q0 q1 t0 t1 gap hj01 hj1 hq0 hq01 hq1 ht0 ht01 hc q τ j hq hτ hj0 hj1'
      rw [verifyTree, Bool.and_eq_true] at hc; set tm := (t0 + t1).ediv 2
      obtain ⟨h1, h2⟩ := ediv2_bounds ht01
      rcases le_total τ ((tm : ℝ) / Sr) with h | h
      · exact il hj01 hj1 hq0 hq01 hq1 ht0 h1 hc.1 hq ⟨hτ.1, h⟩ hj0 hj1'
      · exact ih hj01 hj1 hq0 hq01 hq1 (ht0.trans h1) h2 hc.2 hq ⟨h, hτ.2⟩ hj0 hj1'

end Papers.arxiv_2610_16845
