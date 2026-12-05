module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoqing Wang, "The universal zero-sum
   invariant and weighted zero-sum for infinite abelian groups II", arXiv:2607.02132 (v1),
   https://arxiv.org/abs/2607.02132v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Pivot Decomposition and Low-Rank Coordinate Deletion over $\mathbb{F}_3$

Establishes the reduced row-echelon pivot decomposition for subspaces
$K \le (\mathrm{Fin}\,m \to \mathrm{ZMod}\,3)$ containing the constant all-ones vector $\mathbf{1}$
whose $\{0, 1\}$-valued vectors are only $0$ and $\mathbf{1}$, together with single-coordinate
deletion lemmas in dimensions $k = 2$ and $k = 3$. These results provide the linear-algebraic input
to `ElemAbelianThreeSubspace` for the elementary abelian $3$-group classification of Guoqing Wang,
*The universal zero-sum invariant and weighted zero-sum for infinite abelian groups II*
(`arXiv:2607.02132v1`).

All declarations live strictly inside `namespace Papers.arxiv_2607_02132` under standard Lean
axioms.

## Main declarations

* `exists_rref_decomp`, `exists_nonpivot_equiv`, `exists_coord_of_eq_on_basis`: pivot-basis
  decomposition of $K$ relative to the constant vector $\mathbf{1}$ and non-pivot coordinate
  parametrization.
* `rref_exists_two_on_nonpivot`, `rref_single_two_p0`, `rref_single_two_other`: non-pivot entry
  constraints forced by $\{0, 1\}$-isolation and single-$2$ witness reductions.
* `exists_coord_no_single_two_k2`, `exists_coord_no_single_two_k3`: existence of a deletable
  coordinate $j_0$ preserving $\{0, 1\}$-isolation in dimensions $k = 2$ and $k = 3$.

## Source correspondence

`UniversalZeroSumInvariantII.tex` (`arXiv:2607.02132v1`, Section 3):
* First theorem with `\label{theorem in group exp(G)geq 6}` ($1 \le r \le 4$ direction, relation
  subspace coordinate isolation).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02132

local instance instFactPrimeThreeRref : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-! ### Finite-domain `F3` column checker for `k = 3` -/

private inductive F3 where
  | z0 | z1 | z2
  deriving DecidableEq

private def F3.add : F3 → F3 → F3
  | .z0, y => y
  | x, .z0 => x
  | .z1, .z1 => .z2
  | .z1, .z2 => .z0
  | .z2, .z1 => .z0
  | .z2, .z2 => .z1

private def F3.dbl : F3 → F3
  | .z0 => .z0
  | .z1 => .z2
  | .z2 => .z1

private def F3.isTwo : F3 → Bool
  | .z2 => true
  | _ => false

private def F3.isNonZero : F3 → Bool
  | .z0 => false
  | _ => true

private def toF3 (x : ZMod 3) : F3 :=
  if x = 0 then .z0 else if x = 1 then .z1 else .z2

private lemma toF3_add (x y : ZMod 3) : (toF3 x).add (toF3 y) = toF3 (x + y) := by
  fin_cases x <;> fin_cases y <;> decide

private lemma toF3_two_mul (x : ZMod 3) : (toF3 x).dbl = toF3 (2 * x) := by
  fin_cases x <;> decide

private lemma toF3_isTwo (x : ZMod 3) : (toF3 x).isTwo = true ↔ x = 2 := by
  decide +revert

private lemma toF3_isNonZero (x : ZMod 3) : (toF3 x).isNonZero = true ↔ x ≠ 0 := by
  decide +revert

private lemma eq_two_of_not_zero_one {x : ZMod 3} (h : ¬(x = 0 ∨ x = 1)) : x = 2 := by
  revert x h; decide

private lemma one_sub_zero_one_iff (x : ZMod 3) :
    (1 - x = 0 ∨ 1 - x = 1) ↔ (x = 0 ∨ x = 1) := by
  decide +revert

private lemma one_sub_eq_two_iff (x : ZMod 3) : 1 - x = 2 ↔ x = 2 := by
  decide +revert

private def pairOfNat : ℕ → F3 × F3
  | 0 => (.z0, .z0)
  | 1 => (.z0, .z1)
  | 2 => (.z0, .z2)
  | 3 => (.z1, .z0)
  | 4 => (.z1, .z1)
  | 5 => (.z1, .z2)
  | 6 => (.z2, .z0)
  | 7 => (.z2, .z1)
  | _ => (.z2, .z2)

private lemma pairOfNat_code (x y : ZMod 3) :
    pairOfNat (3 * x.val + y.val) = (toF3 x, toF3 y) := by
  fin_cases x <;> fin_cases y <;> decide

private lemma code_lt_nine (x y : ZMod 3) : 3 * x.val + y.val < 9 := by
  fin_cases x <;> fin_cases y <;> decide

private lemma code_injective {x₁ y₁ x₂ y₂ : ZMod 3}
    (h : 3 * x₁.val + y₁.val = 3 * x₂.val + y₂.val) : x₁ = x₂ ∧ y₁ = y₂ := by
  revert x₁ y₁ x₂ y₂ h; decide

private def listHasTwo : List F3 → Bool
  | [] => false
  | x :: xs => x.isTwo || listHasTwo xs

private def listNoTwo (xs : List F3) : Bool := !(listHasTwo xs)

private def listAllNonZero : List F3 → Bool
  | [] => true
  | x :: xs => x.isNonZero && listAllNonZero xs

private def listOnlyTwoAt : List F3 → ℕ → Bool
  | [], _ => false
  | x :: xs, 0 => x.isTwo && listNoTwo xs
  | x :: xs, k + 1 => !(x.isTwo) && listOnlyTwoAt xs k

private lemma listHasTwo_ofFn {n : ℕ} (f : Fin n → ZMod 3) :
    listHasTwo (List.ofFn fun j ↦ toF3 (f j)) = true ↔ ∃ j : Fin n, f j = 2 := by
  induction n with
  | zero => simp [listHasTwo]
  | succ n ih =>
    rw [List.ofFn_succ, listHasTwo, Bool.or_eq_true, toF3_isTwo, ih, Fin.exists_fin_succ]

private lemma listAllNonZero_ofFn {n : ℕ} (f : Fin n → ZMod 3) :
    listAllNonZero (List.ofFn fun j ↦ toF3 (f j)) = true ↔ ∀ j : Fin n, f j ≠ 0 := by
  induction n with
  | zero => simp [listAllNonZero]
  | succ n ih =>
    rw [List.ofFn_succ, listAllNonZero, Bool.and_eq_true, toF3_isNonZero, ih, Fin.forall_fin_succ]

private lemma listOnlyTwoAt_ofFn {n : ℕ} (f : Fin n → ZMod 3) (j₀ : Fin n) :
    listOnlyTwoAt (List.ofFn fun j ↦ toF3 (f j)) j₀.val = true ↔
      f j₀ = 2 ∧ ∀ j : Fin n, j ≠ j₀ → f j ≠ 2 := by
  induction n with
  | zero => exact Fin.elim0 j₀
  | succ n ih =>
    rw [List.ofFn_succ]
    refine Fin.cases ?_ ?_ j₀
    · simp only [Fin.val_zero, listOnlyTwoAt, listNoTwo, Bool.and_eq_true, Bool.not_eq_true',
        toF3_isTwo, Bool.eq_false_iff, ne_eq, listHasTwo_ofFn, not_exists, Fin.forall_fin_succ,
        not_true_eq_false, IsEmpty.forall_iff, true_and, Fin.succ_ne_zero, not_false_eq_true,
        forall_const]
    · intro j'
      have ih' := ih (f ∘ Fin.succ) j'
      simp only [Fin.val_succ, listOnlyTwoAt, Bool.and_eq_true, Bool.not_eq_true',
        Bool.eq_false_iff, ne_eq, toF3_isTwo]
      rw [show (List.ofFn fun i : Fin n ↦ toF3 (f i.succ)) =
          (List.ofFn fun j : Fin n ↦ toF3 ((f ∘ Fin.succ) j)) from rfl, ih']
      simp only [Function.comp_apply, Fin.forall_fin_succ, Fin.succ_inj]
      have h0ne : (0 : Fin (n + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
      tauto

private def checkColsK3 (codes : List ℕ) : Bool :=
  let pairs := codes.map pairOfNat
  let r0 := pairs.map Prod.fst
  let r1 := pairs.map Prod.snd
  let r01 := pairs.map fun p ↦ p.1.add p.2
  if !(listHasTwo r0 && listHasTwo r1 && listHasTwo r01) then true else
  let d0 := r0.map F3.dbl
  let d1 := r1.map F3.dbl
  let r0_d1 := pairs.map fun p ↦ p.1.add p.2.dbl
  if !(listAllNonZero r01 || listAllNonZero r0_d1) then true else
  let d0_r1 := pairs.map fun p ↦ p.1.dbl.add p.2
  if !(listNoTwo d0 || listNoTwo d0_r1) then true else
  if !(listNoTwo d1 || listNoTwo r0_d1) then true else
  let s3 := [r0, r1, r01]
  (List.range codes.length).any fun j ↦ !(s3.any fun row ↦ listOnlyTwoAt row j)

private def strictLists : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | n + 1, lo, hi =>
    (List.range' lo (hi - lo)).flatMap fun x ↦
      (strictLists n (x + 1) hi).map (x :: ·)

private lemma ofFn_mem_strictLists {n lo hi : ℕ} (u : Fin n → ℕ)
    (hlo : ∀ j, lo ≤ u j) (hhi : ∀ j, u j < hi) (hmono : StrictMono u) :
    List.ofFn u ∈ strictLists n lo hi := by
  induction n generalizing lo with
  | zero => simp [strictLists]
  | succ n ih =>
    rw [List.ofFn_succ, strictLists, List.mem_flatMap]
    refine ⟨u 0, List.mem_range'_1.mpr ?_, List.mem_map.mpr ⟨List.ofFn (u ∘ Fin.succ), ?_, rfl⟩⟩
    · have h0 := hlo 0
      have h1 := hhi 0
      omega
    · refine ih (u ∘ Fin.succ) (fun j ↦ ?_) (fun j ↦ hhi j.succ)
        (hmono.comp fun _ _ h ↦ Fin.succ_lt_succ_iff.mpr h)
      exact hmono (Fin.succ_pos j)

private lemma checkK3_all :
    (strictLists 3 0 9).all checkColsK3 = true ∧
    (strictLists 4 0 9).all checkColsK3 = true ∧
    (strictLists 5 0 9).all checkColsK3 = true := by
  decide

/-! ### Hyperplane rank-drop and RREF pivot basis -/

private lemma finrank_inf_ker_proj {m d : ℕ}
    (W : Submodule (ZMod 3) (Fin m → ZMod 3))
    (hd : Module.finrank (ZMod 3) W = d + 1)
    (j₀ : Fin m) {w₀ : Fin m → ZMod 3} (hw₀ : w₀ ∈ W) (hj₀ : w₀ j₀ = 1) :
    Module.finrank (ZMod 3) ↥(W ⊓ LinearMap.ker (LinearMap.proj j₀)) = d := by
  let f : W →ₗ[ZMod 3] ZMod 3 := (LinearMap.proj (R := ZMod 3) j₀).comp W.subtype
  have hrange : LinearMap.range f = ⊤ := by
    rw [eq_top_iff]
    intro a _
    refine ⟨a • ⟨w₀, hw₀⟩, ?_⟩
    simp [f, hj₀]
  have hrf : Module.finrank (ZMod 3) (LinearMap.range f) = 1 := by
    rw [hrange, finrank_top, Module.finrank_self]
  have hker : Module.finrank (ZMod 3) (LinearMap.ker f) = d := by
    have h := LinearMap.finrank_range_add_finrank_ker f
    omega
  have hmap : W ⊓ LinearMap.ker (LinearMap.proj j₀) =
      Submodule.map W.subtype (LinearMap.ker f) := by
    ext x
    constructor
    · rintro ⟨hxW, hxj⟩
      exact Submodule.mem_map.mpr ⟨⟨x, hxW⟩, hxj, rfl⟩
    · rintro ⟨⟨y, hyW⟩, hyj, rfl⟩
      exact ⟨hyW, hyj⟩
  rw [hmap, Submodule.finrank_map_subtype_eq]
  exact hker

private lemma exists_pivot_basis {m r : ℕ}
    (W : Submodule (ZMod 3) (Fin m → ZMod 3))
    (hr : Module.finrank (ZMod 3) W = r) :
    ∃ (p : Fin r → Fin m) (v : Fin r → Fin m → ZMod 3),
      (∀ t, v t ∈ W) ∧
      (∀ t s, v t (p s) = if t = s then 1 else 0) ∧
      (∀ w ∈ W, w = ∑ t : Fin r, w (p t) • v t) := by
  induction r generalizing W with
  | zero =>
    have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp hr
    refine ⟨Fin.elim0, Fin.elim0, fun t ↦ t.elim0, fun t ↦ t.elim0, fun w hw ↦ ?_⟩
    rw [hbot, Submodule.mem_bot] at hw
    simp [hw]
  | succ r ih =>
    have hne : W ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hr
      omega
    obtain ⟨w, hwW, hw0⟩ := W.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hw0
    have hj₀' : w j₀ ≠ 0 := hj₀
    let w₀ : Fin m → ZMod 3 := (w j₀)⁻¹ • w
    have hw₀W : w₀ ∈ W := W.smul_mem _ hwW
    have hw₀j : w₀ j₀ = 1 := by simp [w₀, inv_mul_cancel₀ hj₀']
    let W' : Submodule (ZMod 3) (Fin m → ZMod 3) := W ⊓ LinearMap.ker (LinearMap.proj j₀)
    have hr' : Module.finrank (ZMod 3) W' = r := finrank_inf_ker_proj W hr j₀ hw₀W hw₀j
    obtain ⟨p', v', hv'W', hv'p, hv'exp⟩ := ih W' hr'
    have hv'W : ∀ t, v' t ∈ W := fun t ↦ (hv'W' t).1
    have hv'j : ∀ t, v' t j₀ = 0 := fun t ↦ (hv'W' t).2
    let w₁ : Fin m → ZMod 3 := w₀ - ∑ t : Fin r, w₀ (p' t) • v' t
    have hw₁W : w₁ ∈ W := W.sub_mem hw₀W (W.sum_mem fun t _ ↦ W.smul_mem _ (hv'W t))
    have hw₁j : w₁ j₀ = 1 := by simp [w₁, Finset.sum_apply, hv'j, hw₀j]
    have hw₁p : ∀ s, w₁ (p' s) = 0 := by
      intro s
      simp [w₁, Finset.sum_apply, hv'p]
    refine ⟨Fin.cons j₀ p', Fin.cons w₁ v', ?_, ?_, ?_⟩
    · intro t
      refine Fin.cases hw₁W hv'W t
    · intro t s
      refine Fin.cases ?_ ?_ t <;> refine Fin.cases ?_ ?_ s
      · simp [hw₁j]
      · intro s'
        simp [(Fin.succ_ne_zero s').symm, hw₁p s']
      · intro t'
        simp [Fin.succ_ne_zero t', hv'j t']
      · intro s' t'
        simp [hv'p t' s']
    · intro u huW
      let u' : Fin m → ZMod 3 := u - u j₀ • w₁
      have hu'W' : u' ∈ W' := by
        refine ⟨W.sub_mem huW (W.smul_mem _ hw₁W), ?_⟩
        simp [u', hw₁j]
      have hexp := hv'exp u' hu'W'
      have hu'p : ∀ t, u' (p' t) = u (p' t) := fun t ↦ by simp [u', hw₁p t]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      calc
        u = u j₀ • w₁ + u' := by simp [u']
        _ = u j₀ • w₁ + ∑ t : Fin r, u (p' t) • v' t := by
          rw [hexp]
          exact congrArg (u j₀ • w₁ + ·) (Finset.sum_congr rfl fun t _ ↦ by rw [hu'p t])

/-- Pivot-basis decomposition of an $(r + 1)$-dimensional subspace
$K \le (\mathrm{Fin}\,m \to \mathrm{ZMod}\,3)$ containing the constant vector $\mathbf{1}$. -/
theorem exists_rref_decomp {m r : ℕ} (hm : 1 ≤ m)
    (K : Submodule (ZMod 3) (Fin m → ZMod 3))
    (hrank : Module.finrank (ZMod 3) K = r + 1)
    (hone : (fun _ ↦ (1 : ZMod 3)) ∈ K) :
    ∃ (p₀ : Fin m) (p : Fin r → Fin m) (v : Fin r → Fin m → ZMod 3),
      (∀ t, v t ∈ K) ∧
      (∀ t, v t p₀ = 0) ∧
      (∀ t s, v t (p s) = if t = s then 1 else 0) ∧
      (∀ c ∈ K, c = c p₀ • (fun _ ↦ (1 : ZMod 3)) + ∑ t : Fin r, (c (p t) - c p₀) • v t) := by
  let p₀ : Fin m := ⟨0, by omega⟩
  let K₀ : Submodule (ZMod 3) (Fin m → ZMod 3) := K ⊓ LinearMap.ker (LinearMap.proj p₀)
  have hr₀ : Module.finrank (ZMod 3) K₀ = r := finrank_inf_ker_proj K hrank p₀ hone rfl
  obtain ⟨p, v, hvK₀, hvp, hvexp⟩ := exists_pivot_basis K₀ hr₀
  refine ⟨p₀, p, v, fun t ↦ (hvK₀ t).1, fun t ↦ (hvK₀ t).2, hvp, ?_⟩
  intro c hc
  let c' : Fin m → ZMod 3 := c - c p₀ • fun _ ↦ (1 : ZMod 3)
  have hc'K₀ : c' ∈ K₀ := ⟨K.sub_mem hc (K.smul_mem _ hone), by simp [c']⟩
  have hexp := hvexp c' hc'K₀
  calc
    c = c p₀ • (fun _ ↦ (1 : ZMod 3)) + c' := by simp [c']
    _ = c p₀ • (fun _ ↦ (1 : ZMod 3)) + ∑ t : Fin r, (c (p t) - c p₀) • v t := by
      rw [hexp]
      simp [c']

/-! ### Non-pivot parametrization and single-coordinate deletion (`k = 2, 3`) -/

/-- If two distinct coordinates $j_0 \neq j_1$ agree on every pivot basis vector $v_t$, then
deleting $j_0$ preserves $\{0, 1\}$-isolation on $K$. -/
theorem exists_coord_of_eq_on_basis {m r : ℕ}
    {K : Submodule (ZMod 3) (Fin m → ZMod 3)}
    (hatom : ∀ c ∈ K, (∀ i : Fin m, c i = 0 ∨ c i = 1) → c = 0 ∨ c = fun _ ↦ (1 : ZMod 3))
    {p₀ : Fin m} {p : Fin r → Fin m} {v : Fin r → Fin m → ZMod 3}
    (hexp : ∀ c ∈ K, c = c p₀ • (fun _ ↦ (1 : ZMod 3)) + ∑ t : Fin r, (c (p t) - c p₀) • v t)
    {j₀ j₁ : Fin m} (hne : j₀ ≠ j₁) (heq : ∀ t, v t j₀ = v t j₁) :
    ∀ c ∈ K, (∀ i ≠ j₀, c i = 0 ∨ c i = 1) → c = 0 ∨ c = fun _ ↦ (1 : ZMod 3) := by
  intro c hc hci
  refine hatom c hc fun i ↦ ?_
  by_cases hi : i = j₀
  · subst hi
    have hcj : c i = c j₁ := by
      have h := hexp c hc
      calc
        c i = (c p₀ • (fun _ : Fin m ↦ (1 : ZMod 3)) + ∑ t, (c (p t) - c p₀) • v t) i := by
          rw [← h]
        _ = (c p₀ • (fun _ : Fin m ↦ (1 : ZMod 3)) + ∑ t, (c (p t) - c p₀) • v t) j₁ := by
          simp [Finset.sum_apply, heq]
        _ = c j₁ := by rw [← h]
    rw [hcj]
    exact hci j₁ hne.symm
  · exact hci i hi

/-- Parametrization of the $n$ non-pivot coordinates complementary to
$\{p_0\} \cup \mathrm{range}\,p$ when $r + 1 + n = m$. -/
theorem exists_nonpivot_equiv {m r n : ℕ} (hm : r + 1 + n = m)
    {p₀ : Fin m} {p : Fin r → Fin m} {v : Fin r → Fin m → ZMod 3}
    (hvp₀ : ∀ t, v t p₀ = 0)
    (hvp : ∀ t s, v t (p s) = if t = s then 1 else 0) :
    ∃ q : Fin n → Fin m,
      Function.Injective q ∧
      (∀ j, q j ≠ p₀) ∧
      (∀ j t, q j ≠ p t) ∧
      (∀ i : Fin m, i = p₀ ∨ (∃ t, i = p t) ∨ (∃ j, i = q j)) := by
  have hp_inj : Function.Injective p := by
    intro t s hts
    by_contra hne
    have h1 : v t (p t) = 1 := by simp [hvp]
    have h0 : v t (p s) = 0 := by simp [hvp, hne]
    rw [hts, h0] at h1
    exact one_ne_zero h1.symm
  have hp_ne : ∀ t, p t ≠ p₀ := by
    intro t ht
    have h1 : v t (p t) = 1 := by simp [hvp]
    rw [ht, hvp₀] at h1
    exact one_ne_zero h1.symm
  let S : Finset (Fin m) := insert p₀ (Finset.univ.image p)
  have hp₀_not : p₀ ∉ Finset.univ.image p := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    exact hp_ne
  have hScard : S.card = r + 1 := by
    rw [Finset.card_insert_of_notMem hp₀_not, Finset.card_image_of_injective _ hp_inj,
      Finset.card_fin]
  let T : Finset (Fin m) := Finset.univ \ S
  have hTcard : T.card = n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_fin, hScard]
    omega
  let eT : Fin n ≃ T := (T.equivFinOfCardEq hTcard).symm
  refine ⟨fun j ↦ (eT j).1, fun j₁ j₂ h ↦ eT.injective (Subtype.ext h), ?_, ?_, ?_⟩
  · intro j hj
    have hmem : (eT j).1 ∈ T := (eT j).2
    simp [T, S, hj] at hmem
  · intro j t hjt
    have hmem : (eT j).1 ∈ T := (eT j).2
    simp only [T, Finset.mem_sdiff, Finset.mem_univ, true_and, S, Finset.mem_insert,
      Finset.mem_image] at hmem
    exact hmem (Or.inr ⟨t, hjt.symm⟩)
  · intro i
    by_cases hi : i ∈ S
    · simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hi
      rcases hi with rfl | ⟨t, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨t, rfl⟩)
    · have hiT : i ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
      exact Or.inr (Or.inr ⟨eT.symm ⟨i, hiT⟩, by simp⟩)

/-- Every nonzero $\{0, 1\}$-combination of the pivot basis vectors $v_t$ takes the value $2$ on at
least one non-pivot coordinate $q_j$. -/
theorem rref_exists_two_on_nonpivot {m r n : ℕ}
    {K : Submodule (ZMod 3) (Fin m → ZMod 3)}
    (hatom : ∀ c ∈ K, (∀ i : Fin m, c i = 0 ∨ c i = 1) → c = 0 ∨ c = fun _ ↦ (1 : ZMod 3))
    {p₀ : Fin m} {p : Fin r → Fin m} {q : Fin n → Fin m} {v : Fin r → Fin m → ZMod 3}
    (hvK : ∀ t, v t ∈ K) (hvp₀ : ∀ t, v t p₀ = 0)
    (hvp : ∀ t s, v t (p s) = if t = s then 1 else 0)
    (hpart : ∀ i : Fin m, i = p₀ ∨ (∃ t, i = p t) ∨ (∃ j, i = q j))
    (b : Fin r → ZMod 3) (hb01 : ∀ t, b t = 0 ∨ b t = 1) (hbne : ∃ t, b t ≠ 0) :
    ∃ j : Fin n, (∑ t : Fin r, b t * v t (q j)) = 2 := by
  let c : Fin m → ZMod 3 := ∑ t : Fin r, b t • v t
  have hcK : c ∈ K := K.sum_mem fun t _ ↦ K.smul_mem _ (hvK t)
  have hcp₀ : c p₀ = 0 := by simp [c, Finset.sum_apply, hvp₀]
  have hc_ne_one : c ≠ fun _ ↦ (1 : ZMod 3) := by
    intro h
    have h1 : c p₀ = 1 := congr_fun h p₀
    rw [hcp₀] at h1
    exact zero_ne_one h1
  obtain ⟨t₀, ht₀⟩ := hbne
  have hc_ne_zero : c ≠ 0 := by
    intro h
    have h0 : c (p t₀) = 0 := congr_fun h (p t₀)
    have hbt : c (p t₀) = b t₀ := by simp [c, Finset.sum_apply, hvp]
    exact ht₀ (hbt.symm.trans h0)
  by_contra hno
  push Not at hno
  have hall : ∀ i : Fin m, c i = 0 ∨ c i = 1 := by
    intro i
    rcases hpart i with rfl | ⟨t, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl hcp₀
    · have hbt : c (p t) = b t := by simp [c, Finset.sum_apply, hvp]
      rw [hbt]
      exact hb01 t
    · by_contra hj
      have h2 : c (q j) = 2 := eq_two_of_not_zero_one hj
      simp only [c, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
      exact hno j h2
  rcases hatom c hcK hall with hc0 | h1
  · exact hc_ne_zero hc0
  · exact hc_ne_one h1

/-- A vector in $K \setminus \{0, \mathbf{1}\}$ taking $\{0, 1\}$-values outside $p_0$ induces a
normalized $\{1, 2\}$-combination of the pivot rows that vanishes nowhere on the non-pivot columns.
-/
theorem rref_single_two_p0 {m r n : ℕ} (hr : 0 < r)
    {K : Submodule (ZMod 3) (Fin m → ZMod 3)}
    (hatom : ∀ c ∈ K, (∀ i : Fin m, c i = 0 ∨ c i = 1) → c = 0 ∨ c = fun _ ↦ (1 : ZMod 3))
    {p₀ : Fin m} {p : Fin r → Fin m} {q : Fin n → Fin m} {v : Fin r → Fin m → ZMod 3}
    (hp_ne : ∀ t, p t ≠ p₀) (hq_ne : ∀ j, q j ≠ p₀)
    (hexp : ∀ c ∈ K, c = c p₀ • (fun _ ↦ (1 : ZMod 3)) + ∑ t : Fin r, (c (p t) - c p₀) • v t)
    (hex : ∃ c ∈ K, (∀ i ≠ p₀, c i = 0 ∨ c i = 1) ∧ c ≠ 0 ∧ c ≠ fun _ ↦ (1 : ZMod 3)) :
    ∃ b : Fin r → ZMod 3, b ⟨0, hr⟩ = 1 ∧ (∀ t, b t = 1 ∨ b t = 2) ∧
      ∀ j : Fin n, (∑ t : Fin r, b t * v t (q j)) ≠ 0 := by
  obtain ⟨c, hcK, hci, hcne⟩ := hex
  have hcp₀ : c p₀ = 2 := by
    refine eq_two_of_not_zero_one fun hp₀01 ↦ (not_or.mpr hcne) (hatom c hcK fun i ↦ ?_)
    by_cases hi : i = p₀
    · exact hi ▸ hp₀01
    · exact hci i hi
  let d : Fin r → ZMod 3 := fun t ↦ c (p t) - 2
  have hd12 : ∀ t, d t = 1 ∨ d t = 2 := by
    intro t
    rcases hci (p t) (hp_ne t) with h0 | h1
    · exact Or.inl (by dsimp [d]; rw [h0]; decide)
    · exact Or.inr (by dsimp [d]; rw [h1]; decide)
  have hdj : ∀ j : Fin n, (∑ t : Fin r, d t * v t (q j)) ≠ 0 := by
    intro j hsum
    have hcq : c (q j) = 2 := by
      have h := congr_fun (hexp c hcK) (q j)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_apply, hcp₀] at h
      calc
        c (q j) = 2 + ∑ t : Fin r, d t * v t (q j) := h
        _ = 2 := by rw [hsum, add_zero]
    rcases hci (q j) (hq_ne j) with h0 | h1
    · rw [hcq] at h0; exact absurd h0 (by decide)
    · rw [hcq] at h1; exact absurd h1 (by decide)
  by_cases hd0 : d ⟨0, hr⟩ = 1
  · exact ⟨d, hd0, hd12, hdj⟩
  · have hd02 : d ⟨0, hr⟩ = 2 := (hd12 ⟨0, hr⟩).resolve_left hd0
    refine ⟨fun t ↦ 2 * d t, by dsimp; rw [hd02]; decide, fun t ↦ ?_, fun j ↦ ?_⟩
    · dsimp
      rcases hd12 t with h1 | h2
      · rw [h1]; decide
      · rw [h2]; decide
    · have hsum_mul : (∑ t : Fin r, (2 * d t) * v t (q j)) =
          2 * ∑ t : Fin r, d t * v t (q j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun t _ ↦ mul_assoc _ _ _
      dsimp
      rw [hsum_mul]
      exact mul_ne_zero (by decide) (hdj j)

/-- A vector in $K \setminus \{0, \mathbf{1}\}$ taking $\{0, 1\}$-values outside $\mathrm{idx} \neq
p_0$ normalizes (via $c \mapsto \mathbf{1} - c$ when $c(p_0) = 1$) to a vector in the span of the
pivot rows $v_t$ taking value $2$ uniquely at $\mathrm{idx}$. -/
theorem rref_single_two_other {m r : ℕ}
    {K : Submodule (ZMod 3) (Fin m → ZMod 3)}
    (hone : (fun _ ↦ (1 : ZMod 3)) ∈ K)
    (hatom : ∀ c ∈ K, (∀ i : Fin m, c i = 0 ∨ c i = 1) → c = 0 ∨ c = fun _ ↦ (1 : ZMod 3))
    {p₀ : Fin m} {p : Fin r → Fin m} {v : Fin r → Fin m → ZMod 3}
    (hexp : ∀ c ∈ K, c = c p₀ • (fun _ ↦ (1 : ZMod 3)) + ∑ t : Fin r, (c (p t) - c p₀) • v t)
    {idx : Fin m} (hidx : idx ≠ p₀)
    (hex : ∃ c ∈ K, (∀ i ≠ idx, c i = 0 ∨ c i = 1) ∧ c ≠ 0 ∧ c ≠ fun _ ↦ (1 : ZMod 3)) :
    ∃ c' : Fin m → ZMod 3,
      (∀ i, c' i = ∑ t : Fin r, c' (p t) * v t i) ∧
      c' idx = 2 ∧ (∀ i ≠ idx, c' i = 0 ∨ c' i = 1) := by
  obtain ⟨c, hcK, hci, hcne⟩ := hex
  have hcidx : c idx = 2 := by
    refine eq_two_of_not_zero_one fun h01 ↦ (not_or.mpr hcne) (hatom c hcK fun i ↦ ?_)
    by_cases hi : i = idx
    · exact hi ▸ h01
    · exact hci i hi
  let c' : Fin m → ZMod 3 := if c p₀ = 0 then c else (fun _ ↦ (1 : ZMod 3)) - c
  have hc'K : c' ∈ K := by
    dsimp only [c']
    split_ifs
    · exact hcK
    · exact K.sub_mem hone hcK
  have hc'p₀ : c' p₀ = 0 := by
    rcases hci p₀ hidx.symm with h0 | h1
    · simp [c', h0]
    · simp [c', h1]
  refine ⟨c', fun i ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · simpa [hc'p₀, Finset.sum_apply] using congr_fun (hexp c' hc'K) i
  · dsimp only [c']
    split_ifs
    · exact hcidx
    · simp [hcidx, one_sub_eq_two_iff]
  · dsimp only [c']
    split_ifs
    · exact hci i hi
    · simp only [Pi.sub_apply]
      exact (one_sub_zero_one_iff (c i)).mpr (hci i hi)

/-- Single-coordinate deletion for $2$-dimensional $\{0, 1\}$-isolated subspaces ($m \ge 4$). -/
theorem exists_coord_no_single_two_k2 {m : ℕ} (hm : 4 ≤ m)
    (K : Submodule (ZMod 3) (Fin m → ZMod 3))
    (hrank : Module.finrank (ZMod 3) K = 2)
    (hone : (fun _ ↦ (1 : ZMod 3)) ∈ K)
    (hatom : ∀ c ∈ K, (∀ i : Fin m, c i = 0 ∨ c i = 1) → c = 0 ∨ c = fun _ ↦ (1 : ZMod 3)) :
    ∃ j₀ : Fin m, ∀ c ∈ K, (∀ i ≠ j₀, c i = 0 ∨ c i = 1) →
      c = 0 ∨ c = fun _ ↦ (1 : ZMod 3) := by
  obtain ⟨p₀, p, v, -, -, -, hexp⟩ := exists_rref_decomp (r := 1) (by omega) K hrank hone
  have hcard : Fintype.card (ZMod 3) < Fintype.card (Fin m) := by
    rw [ZMod.card 3, Fintype.card_fin]
    omega
  obtain ⟨j₀, j₁, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun j ↦ v 0 j) hcard
  refine ⟨j₀, exists_coord_of_eq_on_basis hatom hexp hne fun t ↦ ?_⟩
  fin_cases t
  exact heq

/-- Single-coordinate deletion for $3$-dimensional $\{0, 1\}$-isolated subspaces ($6 \le m \le 8$).
-/
theorem exists_coord_no_single_two_k3 {m : ℕ} (hm_lo : 6 ≤ m) (hm_hi : m ≤ 8)
    (K : Submodule (ZMod 3) (Fin m → ZMod 3))
    (hrank : Module.finrank (ZMod 3) K = 3)
    (hone : (fun _ ↦ (1 : ZMod 3)) ∈ K)
    (hatom : ∀ c ∈ K, (∀ i : Fin m, c i = 0 ∨ c i = 1) → c = 0 ∨ c = fun _ ↦ (1 : ZMod 3)) :
    ∃ j₀ : Fin m, ∀ c ∈ K, (∀ i ≠ j₀, c i = 0 ∨ c i = 1) →
      c = 0 ∨ c = fun _ ↦ (1 : ZMod 3) := by
  obtain ⟨p₀, p, v, hvK, hvp₀, hvp, hexp⟩ := exists_rref_decomp (r := 2) (by omega) K hrank hone
  by_cases hinj : Function.Injective (fun j : Fin m ↦ (v 0 j, v 1 j))
  · obtain ⟨n, hn_eq⟩ : ∃ n, 2 + 1 + n = m := ⟨m - 3, by omega⟩
    obtain ⟨q₀, hq₀_inj, hq₀_p₀, hq₀_p, hpart₀⟩ := exists_nonpivot_equiv hn_eq hvp₀ hvp
    let σ : Equiv.Perm (Fin n) := Tuple.sort fun j ↦ 3 * (v 0 (q₀ j)).val + (v 1 (q₀ j)).val
    let q : Fin n → Fin m := q₀ ∘ σ
    have hq_inj : Function.Injective q := hq₀_inj.comp σ.injective
    have hq_p₀ : ∀ j, q j ≠ p₀ := fun j ↦ hq₀_p₀ (σ j)
    have hq_p : ∀ j t, q j ≠ p t := fun j t ↦ hq₀_p (σ j) t
    have hpart : ∀ i : Fin m, i = p₀ ∨ (∃ t, i = p t) ∨ (∃ j, i = q j) := by
      intro i
      rcases hpart₀ i with rfl | ⟨t, rfl⟩ | ⟨j, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨t, rfl⟩)
      · exact Or.inr (Or.inr ⟨σ.symm j, by simp [q]⟩)
    let f0 : Fin n → ℕ := fun j ↦ 3 * (v 0 (q₀ j)).val + (v 1 (q₀ j)).val
    let u : Fin n → ℕ := f0 ∘ σ
    have hu_mono : Monotone u := Tuple.monotone_sort f0
    have hu_inj : Function.Injective u := by
      intro j₁ j₂ hu
      obtain ⟨h0, h1⟩ := code_injective hu
      exact hq_inj (hinj (Prod.ext h0 h1))
    have hu_strict : StrictMono u := hu_mono.strictMono_of_injective hu_inj
    have hmem : List.ofFn u ∈ strictLists n 0 9 :=
      ofFn_mem_strictLists u (fun _ ↦ Nat.zero_le _) (fun j ↦ code_lt_nine _ _) hu_strict
    have hchk : checkColsK3 (List.ofFn u) = true := by
      have hn345 : n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases checkK3_all with ⟨h3, h4, h5⟩
      rcases hn345 with rfl | rfl | rfl
      · exact List.all_eq_true.mp h3 _ hmem
      · exact List.all_eq_true.mp h4 _ hmem
      · exact List.all_eq_true.mp h5 _ hmem
    by_contra hno
    push Not at hno
    have hp_ne : ∀ t, p t ≠ p₀ := fun t ht ↦ by
      have h1 : v t (p t) = 1 := by simp [hvp]
      rw [ht, hvp₀] at h1
      exact one_ne_zero h1.symm
    have hp_inj : Function.Injective p := fun t s hts ↦ by
      by_contra hne
      have h1 : v t (p t) = 1 := by simp [hvp]
      have h0 : v t (p s) = 0 := by simp [hvp, hne]
      rw [hts, h0] at h1
      exact one_ne_zero h1.symm
    have hpairs : (List.ofFn u).map pairOfNat =
        List.ofFn (fun j ↦ (toF3 (v 0 (q j)), toF3 (v 1 (q j)))) := by
      rw [List.map_ofFn]
      exact congrArg List.ofFn (funext fun j ↦ pairOfNat_code _ _)
    have hr0_eq : ((List.ofFn u).map pairOfNat).map Prod.fst =
        List.ofFn (fun j ↦ toF3 (v 0 (q j))) := by rw [hpairs, List.map_ofFn]; rfl
    have hr1_eq : ((List.ofFn u).map pairOfNat).map Prod.snd =
        List.ofFn (fun j ↦ toF3 (v 1 (q j))) := by rw [hpairs, List.map_ofFn]; rfl
    have hr01_eq : ((List.ofFn u).map pairOfNat).map (fun x ↦ x.1.add x.2) =
        List.ofFn (fun j ↦ toF3 (v 0 (q j) + v 1 (q j))) := by
      rw [hpairs, List.map_ofFn]
      congr 1; ext j; exact toF3_add _ _
    have hr0_2 : listHasTwo (List.ofFn fun j ↦ toF3 (v 0 (q j))) = true := by
      rw [listHasTwo_ofFn]
      obtain ⟨j, hj⟩ := rref_exists_two_on_nonpivot hatom hvK hvp₀ hvp hpart ![1, 0]
        (fun t ↦ by fin_cases t <;> simp) ⟨0, by simp⟩
      exact ⟨j, by simpa [Fin.sum_univ_two] using hj⟩
    have hr1_2 : listHasTwo (List.ofFn fun j ↦ toF3 (v 1 (q j))) = true := by
      rw [listHasTwo_ofFn]
      obtain ⟨j, hj⟩ := rref_exists_two_on_nonpivot hatom hvK hvp₀ hvp hpart ![0, 1]
        (fun t ↦ by fin_cases t <;> simp) ⟨1, by simp⟩
      exact ⟨j, by simpa [Fin.sum_univ_two] using hj⟩
    have hr01_2 : listHasTwo (List.ofFn fun j ↦ toF3 (v 0 (q j) + v 1 (q j))) = true := by
      rw [listHasTwo_ofFn]
      obtain ⟨j, hj⟩ := rref_exists_two_on_nonpivot hatom hvK hvp₀ hvp hpart ![1, 1]
        (fun t ↦ by fin_cases t <;> simp) ⟨0, by simp⟩
      exact ⟨j, by simpa [Fin.sum_univ_two] using hj⟩
    have hp0_ok : listAllNonZero (List.ofFn fun j ↦ toF3 (v 0 (q j) + v 1 (q j))) = true ∨
        listAllNonZero (((List.ofFn u).map pairOfNat).map fun x ↦ x.1.add x.2.dbl) = true := by
      have hrd1 : ((List.ofFn u).map pairOfNat).map (fun x ↦ x.1.add x.2.dbl) =
          List.ofFn (fun j ↦ toF3 (v 0 (q j) + 2 * v 1 (q j))) := by
        rw [hpairs, List.map_ofFn]
        congr 1; ext j; simp [toF3_two_mul, toF3_add]
      rw [hrd1, listAllNonZero_ofFn, listAllNonZero_ofFn]
      obtain ⟨b, hb0, hb12, hbj⟩ := rref_single_two_p0 (by omega) hatom hp_ne hq_p₀ hexp (hno p₀)
      have hb0' : b 0 = 1 := hb0
      rcases hb12 1 with hb1 | hb2
      · left; intro j; simpa [Fin.sum_univ_two, hb0', hb1] using hbj j
      · right; intro j; simpa [Fin.sum_univ_two, hb0', hb2] using hbj j
    have hpt0_ok : listNoTwo ((List.ofFn fun j ↦ toF3 (v 0 (q j))).map F3.dbl) = true ∨
        listNoTwo (((List.ofFn u).map pairOfNat).map fun x ↦ x.1.dbl.add x.2) = true := by
      have hd0 : (List.ofFn fun j ↦ toF3 (v 0 (q j))).map F3.dbl =
          List.ofFn (fun j ↦ toF3 (2 * v 0 (q j))) := by
        rw [List.map_ofFn]; congr 1; ext j; exact toF3_two_mul _
      have hd0r1 : ((List.ofFn u).map pairOfNat).map (fun x ↦ x.1.dbl.add x.2) =
          List.ofFn (fun j ↦ toF3 (2 * v 0 (q j) + v 1 (q j))) := by
        rw [hpairs, List.map_ofFn]; congr 1; ext j; simp [toF3_two_mul, toF3_add]
      rw [hd0, hd0r1]
      simp only [listNoTwo, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, listHasTwo_ofFn,
        not_exists]
      obtain ⟨c', hc'exp, hc'idx, hc'other⟩ :=
        rref_single_two_other hone hatom hexp (hp_ne 0) (hno (p 0))
      have hc'1 : c' (p 1) = 0 ∨ c' (p 1) = 1 :=
        hc'other (p 1) fun h ↦ Fin.zero_ne_one (hp_inj h.symm)
      rcases hc'1 with h0 | h1
      · left; intro j hj
        have hq01 := hc'other (q j) (hq_p j 0)
        have hval : c' (q j) = 2 * v 0 (q j) := by
          simpa [Fin.sum_univ_two, hc'idx, h0] using hc'exp (q j)
        rw [hval, hj] at hq01; revert hq01; decide
      · right; intro j hj
        have hq01 := hc'other (q j) (hq_p j 0)
        have hval : c' (q j) = 2 * v 0 (q j) + v 1 (q j) := by
          simpa [Fin.sum_univ_two, hc'idx, h1] using hc'exp (q j)
        rw [hval, hj] at hq01; revert hq01; decide
    have hpt1_ok : listNoTwo ((List.ofFn fun j ↦ toF3 (v 1 (q j))).map F3.dbl) = true ∨
        listNoTwo (((List.ofFn u).map pairOfNat).map fun x ↦ x.1.add x.2.dbl) = true := by
      have hd1 : (List.ofFn fun j ↦ toF3 (v 1 (q j))).map F3.dbl =
          List.ofFn (fun j ↦ toF3 (2 * v 1 (q j))) := by
        rw [List.map_ofFn]; congr 1; ext j; exact toF3_two_mul _
      have hrd1 : ((List.ofFn u).map pairOfNat).map (fun x ↦ x.1.add x.2.dbl) =
          List.ofFn (fun j ↦ toF3 (v 0 (q j) + 2 * v 1 (q j))) := by
        rw [hpairs, List.map_ofFn]; congr 1; ext j; simp [toF3_two_mul, toF3_add]
      rw [hd1, hrd1]
      simp only [listNoTwo, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, listHasTwo_ofFn,
        not_exists]
      obtain ⟨c', hc'exp, hc'idx, hc'other⟩ :=
        rref_single_two_other hone hatom hexp (hp_ne 1) (hno (p 1))
      have hc'0 : c' (p 0) = 0 ∨ c' (p 0) = 1 :=
        hc'other (p 0) fun h ↦ Fin.zero_ne_one (hp_inj h)
      rcases hc'0 with h0 | h1
      · left; intro j hj
        have hq01 := hc'other (q j) (hq_p j 1)
        have hval : c' (q j) = 2 * v 1 (q j) := by
          simpa [Fin.sum_univ_two, hc'idx, h0] using hc'exp (q j)
        rw [hval, hj] at hq01; revert hq01; decide
      · right; intro j hj
        have hq01 := hc'other (q j) (hq_p j 1)
        have hval : c' (q j) = v 0 (q j) + 2 * v 1 (q j) := by
          simpa [Fin.sum_univ_two, hc'idx, h1] using hc'exp (q j)
        rw [hval, hj] at hq01; revert hq01; decide
    have hqj_ok : ∀ j₀ : Fin n,
        ([List.ofFn (fun j ↦ toF3 (v 0 (q j))),
          List.ofFn (fun j ↦ toF3 (v 1 (q j))),
          List.ofFn (fun j ↦ toF3 (v 0 (q j) + v 1 (q j)))].any fun row ↦
            listOnlyTwoAt row j₀.val) = true := by
      intro j₀
      obtain ⟨c', hc'exp, hc'idx, hc'other⟩ :=
        rref_single_two_other hone hatom hexp (hq_p₀ j₀) (hno (q j₀))
      have hb0 := hc'other (p 0) fun h ↦ hq_p j₀ 0 h.symm
      have hb1 := hc'other (p 1) fun h ↦ hq_p j₀ 1 h.symm
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, listOnlyTwoAt_ofFn]
      have hne2 : ∀ j : Fin n, j ≠ j₀ → c' (q j) ≠ 2 := by
        intro j hj h2
        rcases hc'other (q j) (fun h ↦ hj (hq_inj h)) with h0 | h1
        · rw [h2] at h0; exact absurd h0 (by decide)
        · rw [h2] at h1; exact absurd h1 (by decide)
      rcases hb0 with h00 | h01 <;> rcases hb1 with h10 | h11
      · have h0 := hc'exp (q j₀)
        rw [Fin.sum_univ_two, h00, h10, zero_mul, zero_mul, add_zero, hc'idx] at h0
        exact absurd h0 (by decide)
      · right; left
        refine ⟨by simpa [Fin.sum_univ_two, h00, h11, hc'idx] using (hc'exp (q j₀)).symm,
          fun j hj ↦ ?_⟩
        simpa [hc'exp (q j), Fin.sum_univ_two, h00, h11] using hne2 j hj
      · left
        refine ⟨by simpa [Fin.sum_univ_two, h01, h10, hc'idx] using (hc'exp (q j₀)).symm,
          fun j hj ↦ ?_⟩
        simpa [hc'exp (q j), Fin.sum_univ_two, h01, h10] using hne2 j hj
      · right; right
        refine ⟨by simpa [Fin.sum_univ_two, h01, h11, hc'idx] using (hc'exp (q j₀)).symm,
          fun j hj ↦ ?_⟩
        simpa [hc'exp (q j), Fin.sum_univ_two, h01, h11] using hne2 j hj
    dsimp only [checkColsK3] at hchk
    rw [hr0_eq, hr1_eq, hr01_eq] at hchk
    simp only [hr0_2, hr1_2, hr01_2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.length_ofFn] at hchk
    have hp0_b : (listAllNonZero (List.ofFn fun j ↦ toF3 (v 0 (q j) + v 1 (q j))) ||
        listAllNonZero (List.map (fun p_1 ↦ p_1.1.add p_1.2.dbl)
          (List.map pairOfNat (List.ofFn u)))) = true := by simpa [Bool.or_eq_true] using hp0_ok
    have hpt0_b : (listNoTwo (List.map F3.dbl (List.ofFn fun j ↦ toF3 (v 0 (q j)))) ||
        listNoTwo (List.map (fun p_1 ↦ p_1.1.dbl.add p_1.2)
          (List.map pairOfNat (List.ofFn u)))) = true := by simpa [Bool.or_eq_true] using hpt0_ok
    have hpt1_b : (listNoTwo (List.map F3.dbl (List.ofFn fun j ↦ toF3 (v 1 (q j)))) ||
        listNoTwo (List.map (fun p_1 ↦ p_1.1.add p_1.2.dbl)
          (List.map pairOfNat (List.ofFn u)))) = true := by simpa [Bool.or_eq_true] using hpt1_ok
    simp only [hp0_b, hpt0_b, hpt1_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.any_eq_true, List.mem_range, Bool.not_eq_true'] at hchk
    obtain ⟨j, hj_lt, hj_false⟩ := hchk
    have hj_true := hqj_ok ⟨j, hj_lt⟩
    simp only [List.any_cons, List.any_nil, Bool.or_false] at hj_true hj_false
    exact absurd hj_true (by rw [hj_false]; decide)
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨j₀, j₁, heq, hne⟩ := hinj
    refine ⟨j₀, exists_coord_of_eq_on_basis hatom hexp hne fun t ↦ ?_⟩
    fin_cases t
    · exact congr_arg Prod.fst heq
    · exact congr_arg Prod.snd heq

end Papers.arxiv_2607_02132
