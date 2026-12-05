module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patthadon Tantiameorn, Grittin Nuntasombat,
   Jittat Fakcharoenphol, "An Improved Linear Extractable Sketch Data Structure for Flow Count
   Statistics", arXiv:2607.20830, https://arxiv.org/abs/2607.20830, DOI:
   https://doi.org/10.1109/ICSEC67360.2025.11298010. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Multiset.Count
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Linear Extractable Sketches for Flow Count Statistics

Formalizes Sections 2, 3, and 4.1 of Patthadon Tantiameorn, Grittin Nuntasombat, and Jittat
Fakcharoenphol, *An Improved Linear Extractable Sketch Data Structure for Flow Count Statistics*
(`arXiv:2607.20830`):

- Flow-count maps (`ZMod p →₀ ZMod p`) and multiset embeddings (`multisetToCounts`).
- Review of `FermatSketch` (`main.tex` Section 2.1): `addFlow`, `ZMod p`-linearity, bucket
  purity, and modular recovery via Fermat's Little Theorem.
- The illustrative two-flow example (`main.tex` Section 3).
- The improved `k`-slot linear extractable sketch `FlowSketch` (`main.tex` Section 3 & Section
  4.1): `addFlow`, full `ZMod p`-linearity (including stream differences and flow removal),
  `k`-purity, bucket linear systems `M *ᵥ c = b` and `M *ᵥ y = b'`, and exact recovery when
  the coefficient matrix `M` is full-rank.
-/

public section

namespace Papers.arxiv_2607_20830

/-! ## Flow Multisets and Flow-Count Maps -/

/-- Convert a multiset of flow identifiers into a finitely supported count map modulo `p`. -/
noncomputable def multisetToCounts (p : ℕ) (F : Multiset (ZMod p)) : ZMod p →₀ ZMod p :=
  (F.map fun f ↦ Finsupp.single f (1 : ZMod p)).sum

/-- The count assigned to flow `f` by `multisetToCounts p F` equals `F.count f` modulo `p`. -/
theorem multisetToCounts_apply (p : ℕ) (F : Multiset (ZMod p)) (f : ZMod p) :
    multisetToCounts p F f = (F.count f : ZMod p) := by
  classical
  induction F using Multiset.induction_on with
  | empty => simp [multisetToCounts]
  | cons a s ih =>
    simp only [multisetToCounts, Multiset.map_cons, Multiset.sum_cons, Finsupp.coe_add,
      Pi.add_apply, Finsupp.single_apply, Multiset.count_cons, Nat.cast_add] at ih ⊢
    rw [ih]
    by_cases h : a = f
    · subst h; simp [add_comm]
    · simp [h, Ne.symm h]

@[simp]
theorem multisetToCounts_zero (p : ℕ) : multisetToCounts p 0 = 0 := by
  simp [multisetToCounts]

@[simp]
theorem multisetToCounts_add (p : ℕ) (F₁ F₂ : Multiset (ZMod p)) :
    multisetToCounts p (F₁ + F₂) = multisetToCounts p F₁ + multisetToCounts p F₂ := by
  simp [multisetToCounts]

@[simp]
theorem multisetToCounts_nsmul (p : ℕ) (a : ℕ) (F : Multiset (ZMod p)) :
    multisetToCounts p (a • F) = (a : ZMod p) • multisetToCounts p F := by
  induction a with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, multisetToCounts_add, ih, Nat.cast_succ, add_smul, one_smul]

@[simp]
theorem multisetToCounts_singleton (p : ℕ) (f : ZMod p) :
    multisetToCounts p {f} = Finsupp.single f (1 : ZMod p) := by
  simp [multisetToCounts]

/-! ## Section 2.1: Review of FermatSketch -/

/-- State of a FermatSketch with `d` bucket arrays of size `m` modulo `p`. -/
@[ext]
structure FermatSketch (p d m : ℕ) where
  /-- Per-bucket counter table `B_i^c[j]`. -/
  counter : Fin d → Fin m → ZMod p
  /-- Per-bucket ID-sum table `B_i^{id}[j]`. -/
  idSum : Fin d → Fin m → ZMod p

namespace FermatSketch

variable {p d m : ℕ}

instance : Zero (FermatSketch p d m) where
  zero := ⟨0, 0⟩

instance : Add (FermatSketch p d m) where
  add S₁ S₂ := ⟨S₁.counter + S₂.counter, S₁.idSum + S₂.idSum⟩

instance : Neg (FermatSketch p d m) where
  neg S := ⟨-S.counter, -S.idSum⟩

instance : Sub (FermatSketch p d m) where
  sub S₁ S₂ := ⟨S₁.counter - S₂.counter, S₁.idSum - S₂.idSum⟩

instance : SMul (ZMod p) (FermatSketch p d m) where
  smul a S := ⟨a • S.counter, a • S.idSum⟩

@[simp] theorem zero_counter : (0 : FermatSketch p d m).counter = 0 := rfl
@[simp] theorem zero_idSum : (0 : FermatSketch p d m).idSum = 0 := rfl
@[simp] theorem add_counter (S₁ S₂ : FermatSketch p d m) :
    (S₁ + S₂).counter = S₁.counter + S₂.counter := rfl
@[simp] theorem add_idSum (S₁ S₂ : FermatSketch p d m) :
    (S₁ + S₂).idSum = S₁.idSum + S₂.idSum := rfl
@[simp] theorem neg_counter (S : FermatSketch p d m) : (-S).counter = -S.counter := rfl
@[simp] theorem neg_idSum (S : FermatSketch p d m) : (-S).idSum = -S.idSum := rfl
@[simp] theorem sub_counter (S₁ S₂ : FermatSketch p d m) :
    (S₁ - S₂).counter = S₁.counter - S₂.counter := rfl
@[simp] theorem sub_idSum (S₁ S₂ : FermatSketch p d m) :
    (S₁ - S₂).idSum = S₁.idSum - S₂.idSum := rfl
@[simp] theorem smul_counter (a : ZMod p) (S : FermatSketch p d m) :
    (a • S).counter = a • S.counter := rfl
@[simp] theorem smul_idSum (a : ZMod p) (S : FermatSketch p d m) :
    (a • S).idSum = a • S.idSum := rfl

instance : AddCommGroup (FermatSketch p d m) where
  add_assoc a b c := by ext i j <;> simp [add_assoc]
  zero_add a := by ext i j <;> simp
  add_zero a := by ext i j <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext i j <;> simp
  add_comm a b := by ext i j <;> simp [add_comm]
  sub_eq_add_neg a b := by ext i j <;> simp [sub_eq_add_neg]

instance : Module (ZMod p) (FermatSketch p d m) where
  one_smul a := by ext i j <;> simp
  mul_smul r s a := by ext i j <;> simp [mul_assoc]
  smul_zero r := by ext i j <;> simp
  smul_add r a b := by ext i j <;> simp [mul_add]
  add_smul r s a := by ext i j <;> simp [add_mul]
  zero_smul a := by ext i j <;> simp

/-- Single-flow update `addFlow(S, f, c)` for FermatSketch (`main.tex` Section 2.1). -/
def addFlow (h : Fin d → ZMod p → Fin m) (S : FermatSketch p d m)
    (f c : ZMod p) : FermatSketch p d m where
  counter i j := S.counter i j + if h i f = j then c else 0
  idSum i j := S.idSum i j + if h i f = j then c * f else 0

/-- Unit-increment update `addFlow(S, f) := addFlow(S, f, 1)`. -/
def addFlowOne (h : Fin d → ZMod p → Fin m) (S : FermatSketch p d m)
    (f : ZMod p) : FermatSketch p d m :=
  addFlow h S f 1

/-- The `ZMod p`-linear map sending a flow-count map to its FermatSketch. -/
noncomputable def ofCounts (h : Fin d → ZMod p → Fin m) :
    (ZMod p →₀ ZMod p) →ₗ[ZMod p] FermatSketch p d m where
  toFun cnt :=
    { counter := fun i j ↦ cnt.sum fun f c ↦ if h i f = j then c else 0
      idSum := fun i j ↦ cnt.sum fun f c ↦ if h i f = j then c * f else 0 }
  map_add' cnt₁ cnt₂ := by
    ext i j
    · simp only [add_counter, Pi.add_apply]
      rw [Finsupp.sum_add_index']
      · intro a; simp
      · intro a b₁ b₂; split_ifs <;> simp
    · simp only [add_idSum, Pi.add_apply]
      rw [Finsupp.sum_add_index']
      · intro a; simp
      · intro a b₁ b₂; split_ifs <;> simp [add_mul]
  map_smul' a cnt := by
    ext i j
    · simp only [smul_counter, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [Finsupp.sum_smul_index', Finsupp.mul_sum]
      · refine Finsupp.sum_congr fun f _ ↦ ?_
        split_ifs <;> simp
      · intro f; simp
    · simp only [smul_idSum, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [Finsupp.sum_smul_index', Finsupp.mul_sum]
      · refine Finsupp.sum_congr fun f _ ↦ ?_
        split_ifs <;> simp [mul_assoc]
      · intro f; simp

/-- Adding flow `(f, c)` to `ofCounts h cnt` equals `ofCounts h (cnt + Finsupp.single f c)`. -/
theorem addFlow_ofCounts (h : Fin d → ZMod p → Fin m) (cnt : ZMod p →₀ ZMod p) (f c : ZMod p) :
    addFlow h (ofCounts h cnt) f c = ofCounts h (cnt + Finsupp.single f c) := by
  rw [map_add]
  ext i j
  · simp [addFlow, ofCounts]
  · simp [addFlow, ofCounts]

/-- Sequential updates to the same flow `f` add their counters. -/
theorem addFlow_addFlow_same (h : Fin d → ZMod p → Fin m) (S : FermatSketch p d m)
    (f c₁ c₂ : ZMod p) :
    addFlow h (addFlow h S f c₁) f c₂ = addFlow h S f (c₁ + c₂) := by
  ext i j <;> simp only [addFlow] <;> split_ifs <;> ring

/-- Removing a flow with counter `-c` cancels adding it with counter `c`. -/
theorem addFlow_neg_cancel (h : Fin d → ZMod p → Fin m) (S : FermatSketch p d m)
    (f c : ZMod p) :
    addFlow h (addFlow h S f c) f (-c) = S := by
  rw [addFlow_addFlow_same, add_neg_cancel]
  ext i j <;> simp [addFlow]

/-- A FermatSketch bucket `(i, j)` is pure for `cnt` with flow `f` if `f` is the unique flow in
`cnt.support` hashing to `(i, j)`. -/
def IsPureBucket (h : Fin d → ZMod p → Fin m) (cnt : ZMod p →₀ ZMod p)
    (i : Fin d) (j : Fin m) (f : ZMod p) : Prop :=
  f ∈ cnt.support ∧ h i f = j ∧ ∀ x ∈ cnt.support, h i x = j → x = f

/-- In a pure FermatSketch bucket, the counter equals `cnt f` and the ID sum equals
`f * counter (mod p)` (`main.tex` Section 2.1). -/
theorem pure_bucket_equations (h : Fin d → ZMod p → Fin m) (cnt : ZMod p →₀ ZMod p)
    (i : Fin d) (j : Fin m) (f : ZMod p) (hpure : IsPureBucket h cnt i j f) :
    (ofCounts h cnt).counter i j = cnt f ∧
    (ofCounts h cnt).idSum i j = f * (ofCounts h cnt).counter i j := by
  rcases hpure with ⟨hf, hhf, huniq⟩
  have hc : (ofCounts h cnt).counter i j = cnt f := by
    change ∑ x ∈ cnt.support, (if h i x = j then cnt x else 0) = cnt f
    rw [Finset.sum_eq_single f]
    · simp [hhf]
    · intro x hx hne
      split_ifs with hxj
      · exact (hne (huniq x hx hxj)).elim
      · rfl
    · intro hnot; exact (hnot hf).elim
  have hid : (ofCounts h cnt).idSum i j = cnt f * f := by
    change ∑ x ∈ cnt.support, (if h i x = j then cnt x * x else 0) = cnt f * f
    rw [Finset.sum_eq_single f]
    · simp [hhf]
    · intro x hx hne
      split_ifs with hxj
      · exact (hne (huniq x hx hxj)).elim
      · rfl
    · intro hnot; exact (hnot hf).elim
  exact ⟨hc, by rw [hc, hid, mul_comm]⟩

/-- Pure-bucket recovery via modular inversion and Fermat's Little Theorem (`c ^ (p - 2) = c⁻¹`)
for prime `p` (`main.tex` Section 2.1). -/
theorem pure_bucket_recover [Fact p.Prime] (h : Fin d → ZMod p → Fin m)
    (cnt : ZMod p →₀ ZMod p) (i : Fin d) (j : Fin m) (f : ZMod p)
    (hpure : IsPureBucket h cnt i j f) :
    (ofCounts h cnt).counter i j ≠ 0 ∧
    (ofCounts h cnt).idSum i j * ((ofCounts h cnt).counter i j)⁻¹ = f ∧
    (ofCounts h cnt).idSum i j * ((ofCounts h cnt).counter i j) ^ (p - 2) = f ∧
    h i f = j := by
  have ⟨hc, hid⟩ := pure_bucket_equations h cnt i j f hpure
  have hne : (ofCounts h cnt).counter i j ≠ 0 := by
    rw [hc]
    exact Finsupp.mem_support_iff.mp hpure.1
  have hinv : (ofCounts h cnt).idSum i j * ((ofCounts h cnt).counter i j)⁻¹ = f := by
    rw [hid, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpow : ((ofCounts h cnt).counter i j) ^ (p - 2) = ((ofCounts h cnt).counter i j)⁻¹ := by
    have hmul : (ofCounts h cnt).counter i j * ((ofCounts h cnt).counter i j) ^ (p - 2) = 1 := by
      rw [← pow_succ', show (p - 2) + 1 = p - 1 by omega]
      exact ZMod.pow_card_sub_one_eq_one hne
    exact eq_inv_of_mul_eq_one_right hmul
  exact ⟨hne, hinv, by rw [hpow, hinv], hpure.2.1⟩

end FermatSketch

/-! ## Section 3: Illustrative Two-Flow Example -/

/-- Illustrative example (`main.tex` Section 3): from the four linear combinations
`c₁ + c₂`, `c₁ + 2 c₂`, `c₁ f₁ + c₂ f₂`, and `c₁ f₁ + 2 c₂ f₂` in `ZMod p` with prime `p` and
`c₁, c₂ ≠ 0`, both flow counters and flow IDs are uniquely recovered. -/
theorem twoFlow_example_recovery {p : ℕ} [Fact p.Prime]
    {f₁ f₂ c₁ c₂ b₁ b₂ b₁' b₂' : ZMod p}
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (hb₁ : b₁ = c₁ + c₂) (hb₂ : b₂ = c₁ + 2 * c₂)
    (hb₁' : b₁' = c₁ * f₁ + c₂ * f₂) (hb₂' : b₂' = c₁ * f₁ + 2 * c₂ * f₂) :
    2 * b₁ - b₂ = c₁ ∧ b₂ - b₁ = c₂ ∧
    (2 * b₁' - b₂') / (2 * b₁ - b₂) = f₁ ∧
    (b₂' - b₁') / (b₂ - b₁) = f₂ := by
  have h1 : 2 * b₁ - b₂ = c₁ := by rw [hb₁, hb₂]; ring
  have h2 : b₂ - b₁ = c₂ := by rw [hb₁, hb₂]; ring
  have h1' : 2 * b₁' - b₂' = c₁ * f₁ := by rw [hb₁', hb₂']; ring
  have h2' : b₂' - b₁' = c₂ * f₂ := by rw [hb₁', hb₂']; ring
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [h1, h1', mul_div_cancel_left₀ f₁ hc₁]
  · rw [h2, h2', mul_div_cancel_left₀ f₂ hc₂]

/-! ## Section 3 & Section 4.1: Improved `k`-Slot Linear Extractable Sketch -/

/-- State of the improved `k`-slot linear extractable sketch (`main.tex` Section 3):
`d` arrays of `m` buckets, each storing `k` counter combinations `B_i^c[j][r]` and `k`
ID-sum combinations `B_i^{id}[j][r]` modulo `p`. -/
@[ext]
structure FlowSketch (p d m k : ℕ) where
  /-- Counter linear combinations `B_i^c[j][r]`. -/
  counter : Fin d → Fin m → Fin k → ZMod p
  /-- ID-sum linear combinations `B_i^{id}[j][r]`. -/
  idSum : Fin d → Fin m → Fin k → ZMod p

namespace FlowSketch

variable {p d m k : ℕ}

instance : Zero (FlowSketch p d m k) where
  zero := ⟨0, 0⟩

instance : Add (FlowSketch p d m k) where
  add S₁ S₂ := ⟨S₁.counter + S₂.counter, S₁.idSum + S₂.idSum⟩

instance : Neg (FlowSketch p d m k) where
  neg S := ⟨-S.counter, -S.idSum⟩

instance : Sub (FlowSketch p d m k) where
  sub S₁ S₂ := ⟨S₁.counter - S₂.counter, S₁.idSum - S₂.idSum⟩

instance : SMul (ZMod p) (FlowSketch p d m k) where
  smul a S := ⟨a • S.counter, a • S.idSum⟩

@[simp] theorem zero_counter : (0 : FlowSketch p d m k).counter = 0 := rfl
@[simp] theorem zero_idSum : (0 : FlowSketch p d m k).idSum = 0 := rfl
@[simp] theorem add_counter (S₁ S₂ : FlowSketch p d m k) :
    (S₁ + S₂).counter = S₁.counter + S₂.counter := rfl
@[simp] theorem add_idSum (S₁ S₂ : FlowSketch p d m k) :
    (S₁ + S₂).idSum = S₁.idSum + S₂.idSum := rfl
@[simp] theorem neg_counter (S : FlowSketch p d m k) : (-S).counter = -S.counter := rfl
@[simp] theorem neg_idSum (S : FlowSketch p d m k) : (-S).idSum = -S.idSum := rfl
@[simp] theorem sub_counter (S₁ S₂ : FlowSketch p d m k) :
    (S₁ - S₂).counter = S₁.counter - S₂.counter := rfl
@[simp] theorem sub_idSum (S₁ S₂ : FlowSketch p d m k) :
    (S₁ - S₂).idSum = S₁.idSum - S₂.idSum := rfl
@[simp] theorem smul_counter (a : ZMod p) (S : FlowSketch p d m k) :
    (a • S).counter = a • S.counter := rfl
@[simp] theorem smul_idSum (a : ZMod p) (S : FlowSketch p d m k) :
    (a • S).idSum = a • S.idSum := rfl

instance : AddCommGroup (FlowSketch p d m k) where
  add_assoc a b c := by ext i j r <;> simp [add_assoc]
  zero_add a := by ext i j r <;> simp
  add_zero a := by ext i j r <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext i j r <;> simp
  add_comm a b := by ext i j r <;> simp [add_comm]
  sub_eq_add_neg a b := by ext i j r <;> simp [sub_eq_add_neg]

instance : Module (ZMod p) (FlowSketch p d m k) where
  one_smul a := by ext i j r <;> simp
  mul_smul r s a := by ext i j r' <;> simp [mul_assoc]
  smul_zero r := by ext i j r' <;> simp
  smul_add r a b := by ext i j r' <;> simp [mul_add]
  add_smul r s a := by ext i j r' <;> simp [add_mul]
  zero_smul a := by ext i j r' <;> simp

/-- Single-flow update `addFlow(S, f, c)` for the improved `k`-slot sketch
(`main.tex` Section 3): for each array `i` and slot `r`, adds `c * g_r(f)` to the counter and
`c * g_r(f) * f` to the ID sum at bucket `h_i(f)`. -/
def addFlow (h : Fin d → ZMod p → Fin m) (g : Fin k → ZMod p → ZMod p)
    (S : FlowSketch p d m k) (f c : ZMod p) : FlowSketch p d m k where
  counter i j r := S.counter i j r + if h i f = j then c * g r f else 0
  idSum i j r := S.idSum i j r + if h i f = j then c * g r f * f else 0

/-- Unit-increment update `addFlow(S, f) := addFlow(S, f, 1)`. -/
def addFlowOne (h : Fin d → ZMod p → Fin m) (g : Fin k → ZMod p → ZMod p)
    (S : FlowSketch p d m k) (f : ZMod p) : FlowSketch p d m k :=
  addFlow h g S f 1

/-- The `ZMod p`-linear map sending a flow-count map `cnt` to its improved `k`-slot sketch
(`main.tex` Section 2 & Section 4.1). -/
noncomputable def ofCounts (h : Fin d → ZMod p → Fin m) (g : Fin k → ZMod p → ZMod p) :
    (ZMod p →₀ ZMod p) →ₗ[ZMod p] FlowSketch p d m k where
  toFun cnt :=
    { counter := fun i j r ↦ cnt.sum fun f c ↦ if h i f = j then c * g r f else 0
      idSum := fun i j r ↦ cnt.sum fun f c ↦ if h i f = j then c * g r f * f else 0 }
  map_add' cnt₁ cnt₂ := by
    ext i j r
    · simp only [add_counter, Pi.add_apply]
      rw [Finsupp.sum_add_index']
      · intro a; simp
      · intro a b₁ b₂; split_ifs <;> simp [add_mul]
    · simp only [add_idSum, Pi.add_apply]
      rw [Finsupp.sum_add_index']
      · intro a; simp
      · intro a b₁ b₂; split_ifs <;> simp [add_mul]
  map_smul' a cnt := by
    ext i j r
    · simp only [smul_counter, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [Finsupp.sum_smul_index', Finsupp.mul_sum]
      · refine Finsupp.sum_congr fun f _ ↦ ?_
        split_ifs <;> simp [mul_assoc]
      · intro f; simp
    · simp only [smul_idSum, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      rw [Finsupp.sum_smul_index', Finsupp.mul_sum]
      · refine Finsupp.sum_congr fun f _ ↦ ?_
        split_ifs <;> simp [mul_assoc]
      · intro f; simp

/-- Evaluation formula for the counter slot of `ofCounts h g cnt`. -/
theorem ofCounts_counter_apply (h : Fin d → ZMod p → Fin m) (g : Fin k → ZMod p → ZMod p)
    (cnt : ZMod p →₀ ZMod p) (i : Fin d) (j : Fin m) (r : Fin k) :
    (ofCounts h g cnt).counter i j r =
      cnt.sum fun f c ↦ if h i f = j then c * g r f else 0 := by
  rfl

/-- Evaluation formula for the ID-sum slot of `ofCounts h g cnt`. -/
theorem ofCounts_idSum_apply (h : Fin d → ZMod p → Fin m) (g : Fin k → ZMod p → ZMod p)
    (cnt : ZMod p →₀ ZMod p) (i : Fin d) (j : Fin m) (r : Fin k) :
    (ofCounts h g cnt).idSum i j r =
      cnt.sum fun f c ↦ if h i f = j then c * g r f * f else 0 := by
  rfl

/-- Sketch of a multiset of flows `F`. -/
noncomputable def ofMultiset (h : Fin d → ZMod p → Fin m) (g : Fin k → ZMod p → ZMod p)
    (F : Multiset (ZMod p)) : FlowSketch p d m k :=
  ofCounts h g (multisetToCounts p F)

/-- Linearity of `ofMultiset` on `a • F' + b • F` (`main.tex` Section 2). -/
theorem ofMultiset_linear_comb (h : Fin d → ZMod p → Fin m) (g : Fin k → ZMod p → ZMod p)
    (a b : ℕ) (F' F : Multiset (ZMod p)) :
    ofMultiset h g (a • F' + b • F) =
      (a : ZMod p) • ofMultiset h g F' + (b : ZMod p) • ofMultiset h g F := by
  simp [ofMultiset, map_add, map_smul]

/-- Difference of sketches `S' - S` tracks counter differences `c' - c` (`main.tex` Section 2). -/
theorem ofCounts_sub (h : Fin d → ZMod p → Fin m) (g : Fin k → ZMod p → ZMod p)
    (cnt' cnt : ZMod p →₀ ZMod p) :
    ofCounts h g cnt' - ofCounts h g cnt = ofCounts h g (cnt' - cnt) :=
  (map_sub (ofCounts h g) cnt' cnt).symm

/-- Interconnect packet-loss difference `S_A - (S_B + S_C + S_D)` equals the sketch of
`F_A - (F_B + F_C + F_D)` (`main.tex` Section 2, Figure 1). -/
theorem interconnect_difference (h : Fin d → ZMod p → Fin m) (g : Fin k → ZMod p → ZMod p)
    (F_A F_B F_C F_D : ZMod p →₀ ZMod p) :
    ofCounts h g F_A - (ofCounts h g F_B + ofCounts h g F_C + ofCounts h g F_D) =
      ofCounts h g (F_A - (F_B + F_C + F_D)) := by
  simp [map_sub, map_add]

/-- Correctness of `addFlow` on `ofCounts`: updating adds `Finsupp.single f c`. -/
theorem addFlow_ofCounts (h : Fin d → ZMod p → Fin m) (g : Fin k → ZMod p → ZMod p)
    (cnt : ZMod p →₀ ZMod p) (f c : ZMod p) :
    addFlow h g (ofCounts h g cnt) f c = ofCounts h g (cnt + Finsupp.single f c) := by
  rw [map_add]
  ext i j r
  · simp [addFlow, ofCounts]
  · simp [addFlow, ofCounts]

/-- Section 4.1 linearity property: invoking `addFlow(S, f, c₂)` after `addFlow(S, f, c₁)`
equals invoking `addFlow(S, f, c₁ + c₂)` (`main.tex` Section 4.1). -/
theorem addFlow_addFlow_same (h : Fin d → ZMod p → Fin m) (g : Fin k → ZMod p → ZMod p)
    (S : FlowSketch p d m k) (f c₁ c₂ : ZMod p) :
    addFlow h g (addFlow h g S f c₁) f c₂ = addFlow h g S f (c₁ + c₂) := by
  ext i j r <;> simp only [addFlow] <;> split_ifs <;> ring

/-- Updates to any two flows commute. -/
theorem addFlow_comm (h : Fin d → ZMod p → Fin m) (g : Fin k → ZMod p → ZMod p)
    (S : FlowSketch p d m k) (f₁ c₁ f₂ c₂ : ZMod p) :
    addFlow h g (addFlow h g S f₁ c₁) f₂ c₂ = addFlow h g (addFlow h g S f₂ c₂) f₁ c₁ := by
  ext i j r <;> simp only [addFlow] <;> ring

/-- Adding counter `0` leaves the sketch unchanged. -/
@[simp]
theorem addFlow_zero (h : Fin d → ZMod p → Fin m) (g : Fin k → ZMod p → ZMod p)
    (S : FlowSketch p d m k) (f : ZMod p) :
    addFlow h g S f 0 = S := by
  ext i j r <;> simp [addFlow]

/-- Removing flow `f` via `addFlow(S, f, -c)` cancels `addFlow(S, f, c)`. -/
theorem addFlow_neg_cancel (h : Fin d → ZMod p → Fin m) (g : Fin k → ZMod p → ZMod p)
    (S : FlowSketch p d m k) (f c : ZMod p) :
    addFlow h g (addFlow h g S f c) f (-c) = S := by
  rw [addFlow_addFlow_same, add_neg_cancel, addFlow_zero]

/-- Specializing `FlowSketch` to `k = 1` with constant coefficient `g 0 f = 1` recovers
`FermatSketch`. -/
theorem ofCounts_k1_eq_fermat (h : Fin d → ZMod p → Fin m) (cnt : ZMod p →₀ ZMod p)
    (i : Fin d) (j : Fin m) :
    (ofCounts h (fun (_ : Fin 1) _ ↦ (1 : ZMod p)) cnt).counter i j 0 =
      (FermatSketch.ofCounts h cnt).counter i j ∧
    (ofCounts h (fun (_ : Fin 1) _ ↦ (1 : ZMod p)) cnt).idSum i j 0 =
      (FermatSketch.ofCounts h cnt).idSum i j := by
  constructor <;> simp [ofCounts, FermatSketch.ofCounts]

/-! ### Pure Buckets and Bucket Linear Systems (`main.tex` Section 3) -/

/-- The set of active flows in `cnt` hashed to bucket `(i, j)`. -/
def bucketFlows (h : Fin d → ZMod p → Fin m) (cnt : ZMod p →₀ ZMod p)
    (i : Fin d) (j : Fin m) : Finset (ZMod p) :=
  cnt.support.filter fun f ↦ h i f = j

/-- Membership characterization for `bucketFlows`. -/
theorem mem_bucketFlows (h : Fin d → ZMod p → Fin m) (cnt : ZMod p →₀ ZMod p)
    (i : Fin d) (j : Fin m) (x : ZMod p) :
    x ∈ bucketFlows h cnt i j ↔ x ∈ cnt.support ∧ h i x = j := by
  simp [bucketFlows]

/-- Bucket `(i, j)` is pure for the `k`-slot sketch if at most `k` active flows hash to it
(`main.tex` Section 3). -/
def IsPureBucket (h : Fin d → ZMod p → Fin m) (cnt : ZMod p →₀ ZMod p)
    (i : Fin d) (j : Fin m) (k : ℕ) : Prop :=
  (bucketFlows h cnt i j).card ≤ k

/-- The `k × k` coefficient matrix `M_{r, t} = g_r(f_t)` associated with `k` flows
`f : Fin k → ZMod p` (`main.tex` Section 3). -/
def coeffMatrix (g : Fin k → ZMod p → ZMod p) (f : Fin k → ZMod p) :
    Matrix (Fin k) (Fin k) (ZMod p) :=
  Matrix.of fun r t ↦ g r (f t)

@[simp]
theorem coeffMatrix_apply (g : Fin k → ZMod p → ZMod p) (f : Fin k → ZMod p)
    (r t : Fin k) :
    coeffMatrix g f r t = g r (f t) := by
  simp [coeffMatrix]

/-- If the active flows in bucket `(i, j)` are covered by a list of `k` distinct candidate flows
`f : Fin k → ZMod p` (with counters `c t = if h i (f t) = j then cnt (f t) else 0`, so unused
slots have `c t = 0`), then the bucket counters and ID sums satisfy the two linear systems
`M *ᵥ c = b` and `M *ᵥ (fun t ↦ c t * f t) = b'` (`main.tex` Section 3). -/
theorem bucket_linear_systems (h : Fin d → ZMod p → Fin m) (g : Fin k → ZMod p → ZMod p)
    (cnt : ZMod p →₀ ZMod p) (i : Fin d) (j : Fin m) (f : Fin k → ZMod p)
    (hinj : Function.Injective f)
    (hcover : bucketFlows h cnt i j ⊆ Finset.image f Finset.univ) :
    let c : Fin k → ZMod p := fun t ↦ if h i (f t) = j then cnt (f t) else 0
    (coeffMatrix g f).mulVec c = (ofCounts h g cnt).counter i j ∧
    (coeffMatrix g f).mulVec (fun t ↦ c t * f t) = (ofCounts h g cnt).idSum i j := by
  intro c
  constructor
  · funext r
    simp only [Matrix.mulVec, dotProduct, coeffMatrix_apply, ofCounts, LinearMap.coe_mk,
      AddHom.coe_mk, Finsupp.sum]
    rw [← Finset.sum_filter (p := fun x ↦ h i x = j)]
    have hbij :
        ∑ t : Fin k, g r (f t) * c t =
          ∑ x ∈ Finset.image f Finset.univ, if h i x = j then cnt x * g r x else 0 := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [c]
      split_ifs <;> ring
    rw [hbij]
    have hrewrite :
        ∑ x ∈ bucketFlows h cnt i j, cnt x * g r x =
          ∑ x ∈ bucketFlows h cnt i j, if h i x = j then cnt x * g r x else 0 := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp [(Finset.mem_filter.mp hx).2]
    change (∑ x ∈ Finset.image f Finset.univ, if h i x = j then cnt x * g r x else 0) =
      ∑ x ∈ bucketFlows h cnt i j, cnt x * g r x
    rw [hrewrite]
    symm
    refine Finset.sum_subset hcover fun x _ hxnot ↦ ?_
    simp only [bucketFlows, Finset.mem_filter, Finsupp.mem_support_iff, not_and] at hxnot
    split_ifs with hxj
    · have hzero : cnt x = 0 := by
        by_contra hne
        exact hxnot hne hxj
      simp [hzero]
    · rfl
  · funext r
    simp only [Matrix.mulVec, dotProduct, coeffMatrix_apply, ofCounts, LinearMap.coe_mk,
      AddHom.coe_mk, Finsupp.sum]
    rw [← Finset.sum_filter (p := fun x ↦ h i x = j)]
    have hbij :
        ∑ t : Fin k, g r (f t) * (c t * f t) =
          ∑ x ∈ Finset.image f Finset.univ, if h i x = j then cnt x * g r x * x else 0 := by
      rw [Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp only [c]
      split_ifs <;> ring
    rw [hbij]
    have hrewrite :
        ∑ x ∈ bucketFlows h cnt i j, cnt x * g r x * x =
          ∑ x ∈ bucketFlows h cnt i j, if h i x = j then cnt x * g r x * x else 0 := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      simp [(Finset.mem_filter.mp hx).2]
    change (∑ x ∈ Finset.image f Finset.univ, if h i x = j then cnt x * g r x * x else 0) =
      ∑ x ∈ bucketFlows h cnt i j, cnt x * g r x * x
    rw [hrewrite]
    symm
    refine Finset.sum_subset hcover fun x _ hxnot ↦ ?_
    simp only [bucketFlows, Finset.mem_filter, Finsupp.mem_support_iff, not_and] at hxnot
    split_ifs with hxj
    · have hzero : cnt x = 0 := by
        by_contra hne
        exact hxnot hne hxj
      simp [hzero]
    · rfl

/-- A matrix over a field has column rank equal to the number of columns if and only if
left multiplication `M.mulVec` is injective. -/
theorem rank_eq_card_iff_mulVec_injective {m n K : Type*} [Fintype n] [Field K]
    (M : Matrix m n K) :
    M.rank = Fintype.card n ↔ Function.Injective M.mulVec := by
  have hrn : M.rank + Module.finrank K (LinearMap.ker M.mulVecLin) = Fintype.card n := by
    have h := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card] at h
    exact h
  have hinj : Function.Injective M.mulVec ↔ LinearMap.ker M.mulVecLin = ⊥ := by
    have hcoe : (⇑M.mulVecLin : (n → K) → (m → K)) = M.mulVec :=
      funext fun v ↦ Matrix.mulVecLin_apply M v
    rw [← hcoe]
    exact LinearMap.ker_eq_bot.symm
  rw [hinj, ← Submodule.finrank_eq_zero]
  omega

/-- Equivalent characterizations of a square matrix over `ZMod p` (for prime `p`) being
full-rank: `M.rank = k ↔ M.det ≠ 0`. -/
theorem fullRank_iff_det_ne_zero [Fact p.Prime] (M : Matrix (Fin k) (Fin k) (ZMod p)) :
    M.rank = k ↔ M.det ≠ 0 := by
  have h1 : M.rank = Fintype.card (Fin k) ↔ Function.Injective M.mulVec :=
    rank_eq_card_iff_mulVec_injective M
  rw [Fintype.card_fin] at h1
  rw [h1]
  constructor
  · intro hinj
    have hsurj : Function.Surjective M.mulVecLin :=
      LinearMap.injective_iff_surjective.mp hinj
    let e := LinearEquiv.ofBijective M.mulVecLin ⟨hinj, hsurj⟩
    let N : Matrix (Fin k) (Fin k) (ZMod p) := LinearMap.toMatrix' e.symm.toLinearMap
    have hNM : N * M = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one]
      apply LinearMap.ext
      intro v
      simp only [LinearMap.comp_apply, LinearMap.id_apply, N, Matrix.toLin'_toMatrix']
      exact e.symm_apply_apply v
    intro hdet
    have h0 : (1 : ZMod p) = 0 := by
      have h := congrArg Matrix.det hNM
      rw [Matrix.det_mul, hdet, mul_zero, Matrix.det_one] at h
      exact h.symm
    exact one_ne_zero h0
  · intro hdet
    have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
    intro x y hxy
    have hx := congrArg (M⁻¹.mulVec ·) hxy
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hu] using hx

/-- Exact recovery of counters and flow IDs from a pure bucket when the coefficient matrix `M`
is full-rank (`main.tex` Section 3). -/
theorem bucket_linear_systems_recovery [Fact p.Prime]
    (h : Fin d → ZMod p → Fin m) (g : Fin k → ZMod p → ZMod p)
    (cnt : ZMod p →₀ ZMod p) (i : Fin d) (j : Fin m) (f : Fin k → ZMod p)
    (hinj : Function.Injective f)
    (hcover : bucketFlows h cnt i j ⊆ Finset.image f Finset.univ)
    (hfull : (coeffMatrix g f).rank = k) :
    let M := coeffMatrix g f
    let c : Fin k → ZMod p := fun t ↦ if h i (f t) = j then cnt (f t) else 0
    M⁻¹.mulVec ((ofCounts h g cnt).counter i j) = c ∧
    M⁻¹.mulVec ((ofCounts h g cnt).idSum i j) = (fun t ↦ c t * f t) ∧
    ∀ t : Fin k, c t ≠ 0 →
      (M⁻¹.mulVec ((ofCounts h g cnt).idSum i j)) t /
        (M⁻¹.mulVec ((ofCounts h g cnt).counter i j)) t =
        f t ∧ h i (f t) = j := by
  intro M c
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr ((fullRank_iff_det_ne_zero M).mp hfull)
  have ⟨hc_sys, hy_sys⟩ := bucket_linear_systems h g cnt i j f hinj hcover
  have hc_sol : M⁻¹.mulVec ((ofCounts h g cnt).counter i j) = c := by
    rw [← hc_sys, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
  have hy_sol : M⁻¹.mulVec ((ofCounts h g cnt).idSum i j) = fun t ↦ c t * f t := by
    rw [← hy_sys, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
  refine ⟨hc_sol, hy_sol, ?_⟩
  intro t hct
  rw [hc_sol, hy_sol]
  refine ⟨mul_div_cancel_left₀ (f t) hct, ?_⟩
  by_contra hne
  exact hct (by simp [c, hne])

/-- Non-vacuity witness for `FlowSketch` pure-bucket recovery on non-degenerate parameters
(`p = 101`, `d = 2`, `m = 3`, `k = 2`, two distinct flows hashed to the same bucket). -/
theorem bucket_recovery_nonvacuity :
    ∃ (h : Fin 2 → ZMod 101 → Fin 3) (g : Fin 2 → ZMod 101 → ZMod 101)
      (cnt : ZMod 101 →₀ ZMod 101) (f : Fin 2 → ZMod 101),
      Function.Injective f ∧
      bucketFlows h cnt 0 0 ⊆ Finset.image f Finset.univ ∧
      (bucketFlows h cnt 0 0).card = 2 ∧
      (coeffMatrix g f).rank = 2 := by
  have h12 : (1 : ZMod 101) ≠ 2 := by decide
  have h21 : (2 : ZMod 101) ≠ 1 := h12.symm
  have h50 : (5 : ZMod 101) ≠ 0 := by decide
  have h90 : (9 : ZMod 101) ≠ 0 := by decide
  have hdet : (7 - 2 * 3 : ZMod 101) ≠ 0 := by decide
  let h : Fin 2 → ZMod 101 → Fin 3 := fun _ _ ↦ 0
  let g : Fin 2 → ZMod 101 → ZMod 101 := fun r x ↦
    if r = 0 then (if x = 1 then 1 else 2) else (if x = 1 then 3 else 7)
  let cnt : ZMod 101 →₀ ZMod 101 := Finsupp.single 1 5 + Finsupp.single 2 9
  let f : Fin 2 → ZMod 101 := ![1, 2]
  refine ⟨h, g, cnt, f, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact (h12 (by simpa [f] using hab)).elim
    · exact (h21 (by simpa [f] using hab)).elim
    · rfl
  · intro x hx
    simp only [bucketFlows, Finset.mem_filter, Finsupp.mem_support_iff, cnt, Finsupp.add_apply,
      Finsupp.single_apply] at hx
    by_cases h1 : (1 : ZMod 101) = x
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, h1⟩
    · by_cases h2 : (2 : ZMod 101) = x
      · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, h2⟩
      · exfalso
        exact hx.1 (by simp [h1, h2])
  · have hset : bucketFlows h cnt 0 0 = {1, 2} := by
      ext x
      simp only [bucketFlows, Finset.mem_filter, Finsupp.mem_support_iff, cnt, Finsupp.add_apply,
        Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton, h, and_true]
      constructor
      · intro hx
        by_contra hnot
        push Not at hnot
        exact hx (by simp [Ne.symm hnot.1, Ne.symm hnot.2])
      · rintro (rfl | rfl)
        · simp [h21, h50]
        · simp [h12, h90]
    rw [hset, Finset.card_pair h12]
  · have : Fact (Nat.Prime 101) := ⟨by decide⟩
    rw [fullRank_iff_det_ne_zero]
    rw [Matrix.det_fin_two]
    simp only [coeffMatrix_apply, g, f, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ↓reduceIte, h21, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      one_mul]
    exact hdet

end FlowSketch

end Papers.arxiv_2607_20830

end
