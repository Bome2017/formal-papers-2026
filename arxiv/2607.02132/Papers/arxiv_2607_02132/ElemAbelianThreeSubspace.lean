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
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Papers.arxiv_2607_02132.ElemAbelianThreeRref

/-!
# Isolating Coordinate Subsets for Elementary Abelian 3-Group Atom Subspaces

Proves the coordinate-isolation theorem over $\mathbb{F}_3$ needed to classify minimal zero-sum
sets for elementary abelian $3$-groups of rank at most $4$ in Guoqing Wang, *The universal
zero-sum invariant and weighted zero-sum for infinite abelian groups II* (`arXiv:2607.02132v1`).
Given a $k$-dimensional subspace $K \le (\mathrm{Fin}\,m \to \mathrm{ZMod}\,3)$ ($1 \le k \le 4$,
$2k \le m \le 8$) containing the all-ones vector $\mathbf{1}$ whose $\{0, 1\}$-valued vectors are
only $0$ and $\mathbf{1}$ (and containing no coordinate difference $e_b - e_a$ when $k = 4$,
$m = 8$), there exists a coordinate subset $R \subseteq \mathrm{Fin}\,m$ of size $2k - 1$ on which
the $\{0, 1\}$-condition already forces membership in $\{0, \mathbf{1}\}$.

All declarations live strictly inside `namespace Papers.arxiv_2607_02132` under standard Lean
axioms.

## Main declarations

* `exists_isolating_finset_of_atomSubspace`: existence of an isolating coordinate subset $R$ of
  cardinality $2k - 1$.

## Source correspondence

`UniversalZeroSumInvariantII.tex` (`arXiv:2607.02132v1`, Section 3):
* First theorem with `\label{theorem in group exp(G)geq 6}` ($1 \le r \le 4$ direction, relation
  subspace coordinate isolation) — `exists_isolating_finset_of_atomSubspace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02132

local instance instFactPrimeThreeSubspace : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-! ### Finite-domain `Quad3` row checker for `k = 4, m = 8` -/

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

private def F3.wt : F3 → ℕ
  | .z0 => 0
  | .z1 => 1
  | .z2 => 8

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

private structure Quad3 where
  (a b c d : F3)
  deriving DecidableEq

private def Quad3.add (x y : Quad3) : Quad3 :=
  ⟨x.a.add y.a, x.b.add y.b, x.c.add y.c, x.d.add y.d⟩

private def Quad3.dbl (x : Quad3) : Quad3 :=
  ⟨x.a.dbl, x.b.dbl, x.c.dbl, x.d.dbl⟩

private def Quad3.hasTwo (x : Quad3) : Bool :=
  x.a.isTwo || x.b.isTwo || x.c.isTwo || x.d.isTwo

private def Quad3.noTwo (x : Quad3) : Bool :=
  !(x.hasTwo)

private def Quad3.allNonZero (x : Quad3) : Bool :=
  x.a.isNonZero && x.b.isNonZero && x.c.isNonZero && x.d.isNonZero

private def Quad3.onlyTwoAt (x : Quad3) : Fin 4 → Bool
  | 0 => x.a.isTwo && !(x.b.isTwo) && !(x.c.isTwo) && !(x.d.isTwo)
  | 1 => !(x.a.isTwo) && x.b.isTwo && !(x.c.isTwo) && !(x.d.isTwo)
  | 2 => !(x.a.isTwo) && !(x.b.isTwo) && x.c.isTwo && !(x.d.isTwo)
  | 3 => !(x.a.isTwo) && !(x.b.isTwo) && !(x.c.isTwo) && x.d.isTwo

private def Quad3.rowKey (x : Quad3) : ℕ :=
  x.a.wt + x.b.wt + x.c.wt + x.d.wt

private def natLeBool : ℕ → ℕ → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLeBool a b

private lemma natLeBool_iff {a b : ℕ} : natLeBool a b = true ↔ a ≤ b := by
  induction a generalizing b with
  | zero => simp [natLeBool]
  | succ a ih =>
    cases b with
    | zero => simp [natLeBool]
    | succ b => simp [natLeBool, ih]

private def rows65 : List Quad3 :=
  let v := [F3.z0, F3.z1, F3.z2]
  (v.flatMap fun a ↦ v.flatMap fun b ↦ v.flatMap fun c ↦ v.map fun d ↦ Quad3.mk a b c d).filter
    Quad3.hasTwo

private lemma mk_mem_rows65 (x₀ x₁ x₂ x₃ : ZMod 3)
    (h2 : Quad3.hasTwo ⟨toF3 x₀, toF3 x₁, toF3 x₂, toF3 x₃⟩ = true) :
    Quad3.mk (toF3 x₀) (toF3 x₁) (toF3 x₂) (toF3 x₃) ∈ rows65 := by
  have mem_v : ∀ z : ZMod 3, toF3 z ∈ [F3.z0, F3.z1, F3.z2] := by intro z; fin_cases z <;> decide
  simp only [rows65, List.mem_filter, List.mem_flatMap, List.mem_map]
  exact ⟨⟨toF3 x₀, mem_v x₀, toF3 x₁, mem_v x₁, toF3 x₂, mem_v x₂, toF3 x₃, mem_v x₃, rfl⟩, h2⟩

private def r0SortedCandidates : List Quad3 :=
  [ ⟨.z0, .z0, .z1, .z2⟩,
    ⟨.z0, .z0, .z2, .z2⟩,
    ⟨.z0, .z1, .z1, .z2⟩,
    ⟨.z0, .z1, .z2, .z2⟩,
    ⟨.z0, .z2, .z2, .z2⟩,
    ⟨.z1, .z1, .z1, .z2⟩,
    ⟨.z1, .z1, .z2, .z2⟩,
    ⟨.z1, .z2, .z2, .z2⟩,
    ⟨.z2, .z2, .z2, .z2⟩ ]

private lemma mk_mem_r0SortedCandidates (x₀ x₁ x₂ x₃ : ZMod 3)
    (h01 : x₀.val ≤ x₁.val) (h12 : x₁.val ≤ x₂.val) (h23 : x₂.val ≤ x₃.val)
    (h2 : x₀ = 2 ∨ x₁ = 2 ∨ x₂ = 2 ∨ x₃ = 2)
    (hnot0002 : ¬(x₀ = 0 ∧ x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 2)) :
    Quad3.mk (toF3 x₀) (toF3 x₁) (toF3 x₂) (toF3 x₃) ∈ r0SortedCandidates := by
  revert x₀ x₁ x₂ x₃ h01 h12 h23 h2 hnot0002; decide

private def checkThreeRows (r0 r1 r2 : Quad3) : Bool :=
  let r01 := r0.add r1
  let r02 := r0.add r2
  let r12 := r1.add r2
  let r012 := r01.add r2
  if !(r01.hasTwo && r02.hasTwo && r12.hasTwo && r012.hasTwo) then true else
  let d0 := r0.dbl
  let d1 := r1.dbl
  let d2 := r2.dbl
  let hasP0 :=
    (r0.add r1 |>.add r2).allNonZero ||
    (r0.add r1 |>.add d2).allNonZero ||
    (r0.add d1 |>.add r2).allNonZero ||
    (r0.add d1 |>.add d2).allNonZero
  if !hasP0 then true else
  let hasPt0 :=
    d0.noTwo || (d0.add r1).noTwo || (d0.add r2).noTwo || (d0.add r12).noTwo
  if !hasPt0 then true else
  let hasPt1 :=
    d1.noTwo || (d1.add r0).noTwo || (d1.add r2).noTwo || (d1.add r02).noTwo
  if !hasPt1 then true else
  let hasPt2 :=
    d2.noTwo || (d2.add r0).noTwo || (d2.add r1).noTwo || (d2.add r01).noTwo
  if !hasPt2 then true else
  let s7 := [r0, r1, r2, r01, r02, r12, r012]
  if !(s7.any fun x ↦ x.onlyTwoAt 0) then true else
  if !(s7.any fun x ↦ x.onlyTwoAt 1) then true else
  if !(s7.any fun x ↦ x.onlyTwoAt 2) then true else
  !(s7.any fun x ↦ x.onlyTwoAt 3)

private def checkForR0 (r0 : Quad3) : Bool :=
  let rs := rows65
  let k0 := r0.rowKey
  rs.all fun r1 ↦
    if !(natLeBool k0 r1.rowKey) then true else
    if !(r0.add r1).hasTwo then true else
    let k1 := r1.rowKey
    rs.all fun r2 ↦
      if !(natLeBool k1 r2.rowKey) then true else
      checkThreeRows r0 r1 r2

private lemma checkForR0_all {r0 : Quad3} (hr0 : r0 ∈ r0SortedCandidates) :
    checkForR0 r0 = true := by
  simp only [r0SortedCandidates, List.mem_cons, List.not_mem_nil, or_false] at hr0
  rcases hr0 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def quadOfVec (f : Fin 4 → ZMod 3) : Quad3 :=
  ⟨toF3 (f 0), toF3 (f 1), toF3 (f 2), toF3 (f 3)⟩

private lemma quadOfVec_add (f g : Fin 4 → ZMod 3) :
    (quadOfVec f).add (quadOfVec g) = quadOfVec (f + g) := by
  simp [quadOfVec, Quad3.add, toF3_add]

private lemma quadOfVec_dbl (f : Fin 4 → ZMod 3) :
    (quadOfVec f).dbl = quadOfVec (fun j ↦ 2 * f j) := by
  simp [quadOfVec, Quad3.dbl, toF3_two_mul]

private lemma quadOfVec_hasTwo (f : Fin 4 → ZMod 3) :
    (quadOfVec f).hasTwo = true ↔ ∃ j : Fin 4, f j = 2 := by
  simp only [quadOfVec, Quad3.hasTwo, Bool.or_eq_true, toF3_isTwo, Fin.exists_fin_succ,
    Fin.isValue, IsEmpty.exists_iff, or_false]
  tauto

private lemma quadOfVec_allNonZero (f : Fin 4 → ZMod 3) :
    (quadOfVec f).allNonZero = true ↔ ∀ j : Fin 4, f j ≠ 0 := by
  simp only [quadOfVec, Quad3.allNonZero, Bool.and_eq_true, toF3_isNonZero, Fin.forall_fin_succ,
    Fin.isValue, IsEmpty.forall_iff, and_true]
  tauto

/-! ### Single-coordinate deletion for `k = 4, m = 8` -/

private lemma exists_coord_no_single_two_k4
    (K : Submodule (ZMod 3) (Fin 8 → ZMod 3))
    (hrank : Module.finrank (ZMod 3) K = 4)
    (hone : (fun _ ↦ (1 : ZMod 3)) ∈ K)
    (hatom : ∀ c ∈ K, (∀ i : Fin 8, c i = 0 ∨ c i = 1) → c = 0 ∨ c = fun _ ↦ (1 : ZMod 3))
    (hdistinct : ∀ a b : Fin 8, a ≠ b →
      Pi.single b (1 : ZMod 3) - Pi.single a (1 : ZMod 3) ∉ K) :
    ∃ j₀ : Fin 8, ∀ c ∈ K, (∀ i ≠ j₀, c i = 0 ∨ c i = 1) →
      c = 0 ∨ c = fun _ ↦ (1 : ZMod 3) := by
  obtain ⟨p₀, p₁, v₁, hv₁K, hv₁p₀, hv₁p, hexp₁⟩ :=
    exists_rref_decomp (r := 3) (by omega) K hrank hone
  obtain ⟨q₀, hq₀_inj, hq₀_p₀, hq₀_p, hpart₀⟩ := exists_nonpivot_equiv (n := 4) rfl hv₁p₀ hv₁p
  let f_row : Fin 3 → ℕ := fun t ↦ ∑ j : Fin 4, (toF3 (v₁ t (q₀ j))).wt
  let σ_row : Equiv.Perm (Fin 3) := Tuple.sort f_row
  let p : Fin 3 → Fin 8 := p₁ ∘ σ_row
  let v : Fin 3 → Fin 8 → ZMod 3 := v₁ ∘ σ_row
  have hvK : ∀ t, v t ∈ K := fun t ↦ hv₁K (σ_row t)
  have hvp₀ : ∀ t, v t p₀ = 0 := fun t ↦ hv₁p₀ (σ_row t)
  have hvp : ∀ t s, v t (p s) = if t = s then 1 else 0 := fun t s ↦ by
    simp [v, p, hv₁p, σ_row.injective.eq_iff]
  have hexp : ∀ c ∈ K,
      c = c p₀ • (fun _ ↦ (1 : ZMod 3)) + ∑ t : Fin 3, (c (p t) - c p₀) • v t := by
    intro c hc
    refine (hexp₁ c hc).trans (congrArg _ ?_)
    exact (Equiv.sum_comp σ_row fun t ↦ (c (p₁ t) - c p₀) • v₁ t).symm
  let f_col : Fin 4 → ℕ := fun j ↦ (v 0 (q₀ j)).val
  let σ_col : Equiv.Perm (Fin 4) := Tuple.sort f_col
  let q : Fin 4 → Fin 8 := q₀ ∘ σ_col
  have hq_inj : Function.Injective q := hq₀_inj.comp σ_col.injective
  have hq_p₀ : ∀ j, q j ≠ p₀ := fun j ↦ hq₀_p₀ (σ_col j)
  have hq_p : ∀ j t, q j ≠ p t := fun j t ↦ hq₀_p (σ_col j) (σ_row t)
  have hpart : ∀ i : Fin 8, i = p₀ ∨ (∃ t, i = p t) ∨ (∃ j, i = q j) := by
    intro i
    rcases hpart₀ i with rfl | ⟨t, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨σ_row.symm t, by simp [p]⟩)
    · exact Or.inr (Or.inr ⟨σ_col.symm j, by simp [q]⟩)
  let r0 := quadOfVec fun j ↦ v 0 (q j)
  let r1 := quadOfVec fun j ↦ v 1 (q j)
  let r2 := quadOfVec fun j ↦ v 2 (q j)
  have hkey_eq : ∀ t : Fin 3, (quadOfVec fun j ↦ v t (q j)).rowKey =
      ∑ j : Fin 4, (toF3 (v₁ (σ_row t) (q₀ j))).wt := by
    intro t
    have hsum := Equiv.sum_comp σ_col fun j ↦ (toF3 (v t (q₀ j))).wt
    simpa [quadOfVec, Quad3.rowKey, Fin.sum_univ_four, v, q, add_assoc] using hsum
  have hrow_mono : Monotone (f_row ∘ σ_row) := Tuple.monotone_sort f_row
  have hk01 : natLeBool r0.rowKey r1.rowKey = true := by
    rw [natLeBool_iff, hkey_eq 0, hkey_eq 1]
    exact hrow_mono (by decide)
  have hk12 : natLeBool r1.rowKey r2.rowKey = true := by
    rw [natLeBool_iff, hkey_eq 1, hkey_eq 2]
    exact hrow_mono (by decide)
  have hcomb2 : ∀ b : Fin 3 → ZMod 3, (∀ t, b t = 0 ∨ b t = 1) → (∃ t, b t ≠ 0) →
      (quadOfVec fun j ↦ ∑ t : Fin 3, b t * v t (q j)).hasTwo = true := by
    intro b hb01 hbne
    rw [quadOfVec_hasTwo]
    exact rref_exists_two_on_nonpivot hatom hvK hvp₀ hvp hpart b hb01 hbne
  have hr0_2 : ∃ j : Fin 4, v 0 (q j) = 2 := by
    rw [← quadOfVec_hasTwo]
    simpa [Fin.sum_univ_three] using
      hcomb2 ![1, 0, 0] (fun t ↦ by fin_cases t <;> simp) ⟨0, by simp⟩
  have hr1_2 : r1.hasTwo = true := by
    simpa [r1, Fin.sum_univ_three] using
      hcomb2 ![0, 1, 0] (fun t ↦ by fin_cases t <;> simp) ⟨1, by simp⟩
  have hr2_2 : r2.hasTwo = true := by
    simpa [r2, Fin.sum_univ_three] using
      hcomb2 ![0, 0, 1] (fun t ↦ by fin_cases t <;> simp) ⟨2, by simp⟩
  have hr01_2 : (r0.add r1).hasTwo = true := by
    rw [quadOfVec_add]
    simpa [Pi.add_def, Fin.sum_univ_three] using
      hcomb2 ![1, 1, 0] (fun t ↦ by fin_cases t <;> simp) ⟨0, by simp⟩
  have hr02_2 : (r0.add r2).hasTwo = true := by
    rw [quadOfVec_add]
    simpa [Pi.add_def, Fin.sum_univ_three] using
      hcomb2 ![1, 0, 1] (fun t ↦ by fin_cases t <;> simp) ⟨0, by simp⟩
  have hr12_2 : (r1.add r2).hasTwo = true := by
    rw [quadOfVec_add]
    simpa [Pi.add_def, Fin.sum_univ_three] using
      hcomb2 ![0, 1, 1] (fun t ↦ by fin_cases t <;> simp) ⟨1, by simp⟩
  have hr012_2 : ((r0.add r1).add r2).hasTwo = true := by
    rw [quadOfVec_add, quadOfVec_add]
    simpa [Pi.add_def, Fin.sum_univ_three, add_assoc] using
      hcomb2 ![1, 1, 1] (fun t ↦ by fin_cases t <;> simp) ⟨0, by simp⟩
  have hnot0002 : ¬(v 0 (q 0) = 0 ∧ v 0 (q 1) = 0 ∧ v 0 (q 2) = 0 ∧ v 0 (q 3) = 2) := by
    rintro ⟨hq0, hq1, hq2, hq3⟩
    have hv0_eq : v 0 = Pi.single (p 0) (1 : ZMod 3) - Pi.single (q 3) (1 : ZMod 3) := by
      ext i
      rcases hpart i with hi | ⟨t, rfl⟩ | ⟨j, rfl⟩
      · rw [hi]
        have hp0ne : p₀ ≠ p 0 := fun h ↦ by
          have h1 : v 0 (p 0) = 1 := by simp [hvp]
          rw [← h, hvp₀] at h1; exact one_ne_zero h1.symm
        simp [hvp₀, Pi.single_eq_of_ne hp0ne, Pi.single_eq_of_ne (hq_p₀ 3).symm]
      · fin_cases t
        · simp [hvp, Pi.single_eq_same, Pi.single_eq_of_ne (hq_p 3 0).symm]
        · have hp10 : p 1 ≠ p 0 := fun h ↦ by
            have h1 : v 0 (p 0) = 1 := by simp [hvp]
            have h0 : v 0 (p 1) = 0 := by simp [hvp]
            rw [h] at h0; exact zero_ne_one (h0.symm.trans h1)
          simp [hvp, Pi.single_eq_of_ne hp10, Pi.single_eq_of_ne (hq_p 3 1).symm]
        · have hp20 : p 2 ≠ p 0 := fun h ↦ by
            have h1 : v 0 (p 0) = 1 := by simp [hvp]
            have h0 : v 0 (p 2) = 0 := by simp [hvp]
            rw [h] at h0; exact zero_ne_one (h0.symm.trans h1)
          simp [hvp, Pi.single_eq_of_ne hp20, Pi.single_eq_of_ne (hq_p 3 2).symm]
      · fin_cases j
        · have hq03 : q 0 ≠ q 3 := fun h ↦ absurd (hq_inj h) (by decide)
          simp [hq0, Pi.single_eq_of_ne (hq_p 0 0), Pi.single_eq_of_ne hq03]
        · have hq13 : q 1 ≠ q 3 := fun h ↦ absurd (hq_inj h) (by decide)
          simp [hq1, Pi.single_eq_of_ne (hq_p 1 0), Pi.single_eq_of_ne hq13]
        · have hq23 : q 2 ≠ q 3 := fun h ↦ absurd (hq_inj h) (by decide)
          simp [hq2, Pi.single_eq_of_ne (hq_p 2 0), Pi.single_eq_of_ne hq23]
        · have hj3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
          dsimp only
          rw [hj3, Pi.sub_apply, hq3, Pi.single_eq_of_ne (hq_p 3 0), Pi.single_eq_same]
          decide
    exact hdistinct (q 3) (p 0) (hq_p 3 0) (hv0_eq ▸ hvK 0)
  have hcol_mono : Monotone (f_col ∘ σ_col) := Tuple.monotone_sort f_col
  have hr0_mem : r0 ∈ r0SortedCandidates := by
    refine mk_mem_r0SortedCandidates _ _ _ _ (hcol_mono (by decide)) (hcol_mono (by decide))
      (hcol_mono (by decide)) ?_ hnot0002
    obtain ⟨j, hj⟩ := hr0_2
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr (Or.inl hj))
    · exact Or.inr (Or.inr (Or.inr hj))
  have hr1_mem : r1 ∈ rows65 := mk_mem_rows65 _ _ _ _ hr1_2
  have hr2_mem : r2 ∈ rows65 := mk_mem_rows65 _ _ _ _ hr2_2
  have hchk3 : checkThreeRows r0 r1 r2 = true := by
    have h0 := checkForR0_all hr0_mem
    dsimp only [checkForR0] at h0
    have h1 := List.all_eq_true.mp h0 r1 hr1_mem
    simp only [hk01, hr01_2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h1
    have h2 := List.all_eq_true.mp h1 r2 hr2_mem
    simpa [hk12] using h2
  by_contra hno
  push Not at hno
  have hp_ne : ∀ t, p t ≠ p₀ := fun t ht ↦ by
    have h1 : v t (p t) = 1 := by simp [hvp]
    rw [ht, hvp₀] at h1; exact one_ne_zero h1.symm
  have hp_inj : Function.Injective p := fun t s hts ↦ by
    by_contra hne
    have h1 : v t (p t) = 1 := by simp [hvp]
    have h0 : v t (p s) = 0 := by simp [hvp, hne]
    rw [hts, h0] at h1; exact one_ne_zero h1.symm
  have hp0_true :
      ((r0.add r1 |>.add r2).allNonZero ||
        (r0.add r1 |>.add r2.dbl).allNonZero ||
        (r0.add r1.dbl |>.add r2).allNonZero ||
        (r0.add r1.dbl |>.add r2.dbl).allNonZero) = true := by
    obtain ⟨b, hb0, hb12, hbj⟩ := rref_single_two_p0 (by omega) hatom hp_ne hq_p₀ hexp (hno p₀)
    have hb0' : b 0 = 1 := hb0
    simp only [r0, r1, r2, quadOfVec_dbl, quadOfVec_add, Bool.or_eq_true, quadOfVec_allNonZero]
    rcases hb12 1 with hb1 | hb1 <;> rcases hb12 2 with hb2 | hb2
    · left; left; left; intro j
      simpa [Pi.add_def, Fin.sum_univ_three, hb0', hb1, hb2] using hbj j
    · left; left; right; intro j
      simpa [Pi.add_def, Fin.sum_univ_three, hb0', hb1, hb2] using hbj j
    · left; right; intro j
      simpa [Pi.add_def, Fin.sum_univ_three, hb0', hb1, hb2] using hbj j
    · right; intro j
      simpa [Pi.add_def, Fin.sum_univ_three, hb0', hb1, hb2] using hbj j
  have hpt_helper : ∀ (t₀ s₁ s₂ : Fin 3), t₀ ≠ s₁ → t₀ ≠ s₂ → s₁ ≠ s₂ →
      ∀ (rt rs1 rs2 : Quad3),
        rt = quadOfVec (fun j ↦ v t₀ (q j)) →
        rs1 = quadOfVec (fun j ↦ v s₁ (q j)) →
        rs2 = quadOfVec (fun j ↦ v s₂ (q j)) →
        (∀ f : Fin 3 → ZMod 3, ∑ t : Fin 3, f t = f t₀ + f s₁ + f s₂) →
        (rt.dbl.noTwo || (rt.dbl.add rs1).noTwo || (rt.dbl.add rs2).noTwo ||
          (rt.dbl.add (rs1.add rs2)).noTwo) = true := by
    intro t₀ s₁ s₂ hts1 hts2 _ rt rs1 rs2 hrt hrs1 hrs2 hperm
    subst hrt hrs1 hrs2
    obtain ⟨c', hc'exp, hc'idx, hc'other⟩ :=
      rref_single_two_other hone hatom hexp (hp_ne t₀) (hno (p t₀))
    have hbs1 := hc'other (p s₁) fun h ↦ hts1 (hp_inj h.symm)
    have hbs2 := hc'other (p s₂) fun h ↦ hts2 (hp_inj h.symm)
    have hsum_perm : ∀ j, c' (q j) = 2 * v t₀ (q j) + c' (p s₁) * v s₁ (q j) +
        c' (p s₂) * v s₂ (q j) := fun j ↦ by
      rw [hc'exp (q j), hperm fun t ↦ c' (p t) * v t (q j), hc'idx]
    have hnot2 : ∀ j, c' (q j) ≠ 2 := fun j hj ↦ by
      rcases hc'other (q j) (hq_p j t₀) with h0 | h1
      · rw [hj] at h0; exact absurd h0 (by decide)
      · rw [hj] at h1; exact absurd h1 (by decide)
    simp only [quadOfVec_dbl, quadOfVec_add, Quad3.noTwo, Bool.or_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, quadOfVec_hasTwo, not_exists]
    rcases hbs1 with h10 | h11 <;> rcases hbs2 with h20 | h21
    · left; left; left; intro j; simpa [hsum_perm j, h10, h20] using hnot2 j
    · left; right; intro j; simpa [Pi.add_def, hsum_perm j, h10, h21] using hnot2 j
    · left; left; right; intro j; simpa [Pi.add_def, hsum_perm j, h11, h20] using hnot2 j
    · right; intro j; simpa [Pi.add_def, hsum_perm j, h11, h21, add_assoc] using hnot2 j
  have hpt0_true := hpt_helper 0 1 2 (by decide) (by decide) (by decide) r0 r1 r2 rfl rfl rfl
    (fun f ↦ by simp [Fin.sum_univ_three])
  have hpt1_true := hpt_helper 1 0 2 (by decide) (by decide) (by decide) r1 r0 r2 rfl rfl rfl
    (fun f ↦ by simp [Fin.sum_univ_three]; ring)
  have hpt2_true := hpt_helper 2 0 1 (by decide) (by decide) (by decide) r2 r0 r1 rfl rfl rfl
    (fun f ↦ by simp [Fin.sum_univ_three]; ring)
  have hqj_true : ∀ j₀ : Fin 4,
      ([r0, r1, r2, r0.add r1, r0.add r2, r1.add r2, (r0.add r1).add r2].any fun x ↦
        x.onlyTwoAt j₀) = true := by
    intro j₀
    obtain ⟨c', hc'exp, hc'idx, hc'other⟩ :=
      rref_single_two_other hone hatom hexp (hq_p₀ j₀) (hno (q j₀))
    have hb0 := hc'other (p 0) fun h ↦ hq_p j₀ 0 h.symm
    have hb1 := hc'other (p 1) fun h ↦ hq_p j₀ 1 h.symm
    have hb2 := hc'other (p 2) fun h ↦ hq_p j₀ 2 h.symm
    have hnot2 : ∀ j : Fin 4, j ≠ j₀ → c' (q j) ≠ 2 := fun j hj h2 ↦ by
      rcases hc'other (q j) (fun h ↦ hj (hq_inj h)) with h0 | h1
      · rw [h2] at h0; exact absurd h0 (by decide)
      · rw [h2] at h1; exact absurd h1 (by decide)
    have hval : ∀ j, c' (q j) = c' (p 0) * v 0 (q j) + c' (p 1) * v 1 (q j) +
        c' (p 2) * v 2 (q j) := fun j ↦ by
      simpa [Fin.sum_univ_three] using hc'exp (q j)
    have onlyTwo_iff : ∀ f : Fin 4 → ZMod 3, (quadOfVec f).onlyTwoAt j₀ = true ↔
        f j₀ = 2 ∧ ∀ j : Fin 4, j ≠ j₀ → f j ≠ 2 := fun f ↦ by
      fin_cases j₀ <;>
        simp only [quadOfVec, Quad3.onlyTwoAt, Fin.isValue, Bool.and_eq_true, Bool.not_eq_true',
          Bool.eq_false_iff, ne_eq, toF3_isTwo]
      · refine ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ ↦
            ⟨h0, fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | assumption⟩,
          fun ⟨h0, hall⟩ ↦ ⟨⟨⟨h0, hall 1 (by decide)⟩, hall 2 (by decide)⟩, hall 3 (by decide)⟩⟩
      · refine ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ ↦
            ⟨h1, fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | assumption⟩,
          fun ⟨h1, hall⟩ ↦ ⟨⟨⟨hall 0 (by decide), h1⟩, hall 2 (by decide)⟩, hall 3 (by decide)⟩⟩
      · refine ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ ↦
            ⟨h2, fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | assumption⟩,
          fun ⟨h2, hall⟩ ↦ ⟨⟨⟨hall 0 (by decide), hall 1 (by decide)⟩, h2⟩, hall 3 (by decide)⟩⟩
      · refine ⟨fun ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ ↦
            ⟨h3, fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | assumption⟩,
          fun ⟨h3, hall⟩ ↦ ⟨⟨⟨hall 0 (by decide), hall 1 (by decide)⟩, hall 2 (by decide)⟩, h3⟩⟩
    simp only [r0, r1, r2, quadOfVec_add, List.any_cons, List.any_nil, Bool.or_false,
      Bool.or_eq_true, onlyTwo_iff]
    rcases hb0 with h00 | h01 <;> rcases hb1 with h10 | h11 <;> rcases hb2 with h20 | h21
    · have h0 := hval j₀
      rw [h00, h10, h20, zero_mul, zero_mul, zero_mul, add_zero, add_zero, hc'idx] at h0
      exact absurd h0 (by decide)
    · right; right; left
      exact ⟨by simpa [h00, h10, h21, hc'idx] using (hval j₀).symm,
        fun j hj ↦ by simpa [hval j, h00, h10, h21] using hnot2 j hj⟩
    · right; left
      exact ⟨by simpa [h00, h11, h20, hc'idx] using (hval j₀).symm,
        fun j hj ↦ by simpa [hval j, h00, h11, h20] using hnot2 j hj⟩
    · right; right; right; right; right; left
      exact ⟨by simpa [Pi.add_def, h00, h11, h21, hc'idx] using (hval j₀).symm,
        fun j hj ↦ by simpa [Pi.add_def, hval j, h00, h11, h21] using hnot2 j hj⟩
    · left
      exact ⟨by simpa [h01, h10, h20, hc'idx] using (hval j₀).symm,
        fun j hj ↦ by simpa [hval j, h01, h10, h20] using hnot2 j hj⟩
    · right; right; right; right; left
      exact ⟨by simpa [Pi.add_def, h01, h10, h21, hc'idx] using (hval j₀).symm,
        fun j hj ↦ by simpa [Pi.add_def, hval j, h01, h10, h21] using hnot2 j hj⟩
    · right; right; right; left
      exact ⟨by simpa [Pi.add_def, h01, h11, h20, hc'idx] using (hval j₀).symm,
        fun j hj ↦ by simpa [Pi.add_def, hval j, h01, h11, h20] using hnot2 j hj⟩
    · right; right; right; right; right; right
      exact ⟨by simpa [Pi.add_def, h01, h11, h21, hc'idx] using (hval j₀).symm,
        fun j hj ↦ by simpa [Pi.add_def, hval j, h01, h11, h21] using hnot2 j hj⟩
  dsimp only [checkThreeRows] at hchk3
  have hq0 := hqj_true 0
  have hq1 := hqj_true 1
  have hq2 := hqj_true 2
  have hq3 := hqj_true 3
  simp only [hr01_2, hr02_2, hr12_2, hr012_2, Bool.and_self, hp0_true, hpt0_true, hpt1_true,
    hpt2_true, hq0, hq1, hq2, hq3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk3

/-! ### Coordinate-deletion recursion and main theorem -/

private lemma exists_isolating_finset_k1 {m : ℕ} (hm : 2 ≤ m)
    (K : Submodule (ZMod 3) (Fin m → ZMod 3))
    (hrank : Module.finrank (ZMod 3) K = 1)
    (hone : (fun _ ↦ (1 : ZMod 3)) ∈ K) :
    ∃ R : Finset (Fin m), R.card = 1 ∧
      ∀ c ∈ K, (∀ i ∈ R, c i = 0 ∨ c i = 1) →
        c = 0 ∨ c = fun _ ↦ (1 : ZMod 3) := by
  let one : Fin m → ZMod 3 := fun _ ↦ 1
  let i₀ : Fin m := ⟨0, by omega⟩
  have hone_ne : one ≠ 0 := fun h ↦ one_ne_zero (congr_fun h i₀)
  have hspan : (ZMod 3 ∙ one) = K := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hone)) ?_
    rw [finrank_span_singleton hone_ne, hrank]
  refine ⟨{i₀}, Finset.card_singleton i₀, fun c hc hci ↦ ?_⟩
  rw [← hspan, Submodule.mem_span_singleton] at hc
  obtain ⟨a, rfl⟩ := hc
  rcases hci i₀ (Finset.mem_singleton_self i₀) with h0 | h1
  · left
    have ha : a = 0 := by simpa [one] using h0
    simp [ha]
  · right
    have ha : a = 1 := by simpa [one] using h1
    simp [ha, one]

/-- Every $k$-dimensional subspace $K \le (\mathrm{Fin}\,m \to \mathrm{ZMod}\,3)$ ($1 \le k \le 4$,
$2k \le m \le 8$) containing the constant vector $\mathbf{1}$ whose $\{0, 1\}$-valued elements are
only $0$ and $\mathbf{1}$ (and containing no coordinate difference $e_b - e_a$ when $k = 4$,
$m = 8$) admits a subset $R \subseteq \mathrm{Fin}\,m$ of size $2k - 1$ isolating $0$ and
$\mathbf{1}$. -/
theorem exists_isolating_finset_of_atomSubspace
    {m k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (hm_lo : 2 * k ≤ m) (hm_hi : m ≤ 8)
    (K : Submodule (ZMod 3) (Fin m → ZMod 3))
    (hrank : Module.finrank (ZMod 3) K = k)
    (hone : (fun _ ↦ (1 : ZMod 3)) ∈ K)
    (hatom : ∀ c ∈ K, (∀ i : Fin m, c i = 0 ∨ c i = 1) →
      c = 0 ∨ c = fun _ ↦ (1 : ZMod 3))
    (hdistinct : k = 4 → m = 8 → ∀ a b : Fin m, a ≠ b →
      Pi.single b (1 : ZMod 3) - Pi.single a (1 : ZMod 3) ∉ K) :
    ∃ R : Finset (Fin m), R.card = 2 * k - 1 ∧
      ∀ c ∈ K, (∀ i ∈ R, c i = 0 ∨ c i = 1) →
        c = 0 ∨ c = fun _ ↦ (1 : ZMod 3) := by
  by_cases hk : k = 1
  · subst hk
    simpa using exists_isolating_finset_k1 (by omega) K hrank hone
  · have hj₀_ex : ∃ j₀ : Fin m, ∀ c ∈ K, (∀ i ≠ j₀, c i = 0 ∨ c i = 1) →
        c = 0 ∨ c = fun _ ↦ (1 : ZMod 3) := by
      have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · exact exists_coord_no_single_two_k2 (by omega) K hrank hone hatom
      · exact exists_coord_no_single_two_k3 (by omega) hm_hi K hrank hone hatom
      · have hm8 : m = 8 := by omega
        subst hm8
        exact exists_coord_no_single_two_k4 K hrank hone hatom (hdistinct rfl rfl)
    obtain ⟨j₀, hj₀⟩ := hj₀_ex
    by_cases hmeq : m = 2 * k
    · refine ⟨Finset.univ.erase j₀, ?_, fun c hc hci ↦ hj₀ c hc fun i hi ↦ ?_⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_fin, hmeq]
      · exact hci i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hm'_lo : 2 * k ≤ m' := by omega
      let res : (Fin (m' + 1) → ZMod 3) →ₗ[ZMod 3] (Fin m' → ZMod 3) :=
        LinearMap.funLeft (ZMod 3) (ZMod 3) j₀.succAbove
      have hres_inj : ∀ {c₁ c₂ : Fin (m' + 1) → ZMod 3}, c₁ ∈ K → c₂ ∈ K →
          res c₁ = res c₂ → c₁ = c₂ := by
        intro c₁ c₂ hc₁ hc₂ hres
        have hdiff_mem : c₁ - c₂ ∈ K := K.sub_mem hc₁ hc₂
        have hdiff_res : res (c₁ - c₂) = 0 := by rw [map_sub, hres, sub_self]
        have hdiff_01 : ∀ i ≠ j₀, (c₁ - c₂) i = 0 ∨ (c₁ - c₂) i = 1 := by
          intro i hi
          obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hi
          left
          exact congr_fun hdiff_res x
        rcases hj₀ (c₁ - c₂) hdiff_mem hdiff_01 with h0 | h1
        · exact sub_eq_zero.mp h0
        · exfalso
          have hx0 : (0 : ZMod 3) = 1 := by
            have h := congr_fun hdiff_res ⟨0, by omega⟩
            have h' := congr_fun h1 (j₀.succAbove ⟨0, by omega⟩)
            exact h.symm.trans h'
          exact zero_ne_one hx0
      let K' : Submodule (ZMod 3) (Fin m' → ZMod 3) := K.map res
      have hrank' : Module.finrank (ZMod 3) K' = k := by
        have hker : LinearMap.ker (res.comp K.subtype) = ⊥ := by
          rw [Submodule.eq_bot_iff]
          rintro ⟨c, hcK⟩ hmem
          ext i
          have hc0 : c = 0 := hres_inj hcK K.zero_mem (by simpa using hmem)
          simp [hc0]
        have hrange : K' = LinearMap.range (res.comp K.subtype) := by
          ext y
          simp [K', LinearMap.mem_range]
        rw [hrange, LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hker), hrank]
      have hone' : (fun _ ↦ (1 : ZMod 3)) ∈ K' := ⟨fun _ ↦ 1, hone, rfl⟩
      have hatom' : ∀ c' ∈ K', (∀ x : Fin m', c' x = 0 ∨ c' x = 1) →
          c' = 0 ∨ c' = fun _ ↦ (1 : ZMod 3) := by
        rintro _ ⟨c, hcK, rfl⟩ hc01
        have hci : ∀ i ≠ j₀, c i = 0 ∨ c i = 1 := by
          intro i hi
          obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq hi
          exact hc01 x
        rcases hj₀ c hcK hci with rfl | rfl
        · left; exact map_zero res
        · right; rfl
      have hdistinct' : k = 4 → m' = 8 → ∀ a b : Fin m', a ≠ b →
          Pi.single b (1 : ZMod 3) - Pi.single a (1 : ZMod 3) ∉ K' := by
        intro hk4' hm8'
        omega
      obtain ⟨R', hR'card, hR'iso⟩ := exists_isolating_finset_of_atomSubspace
        hk1 hk4 hm'_lo (by omega) K' hrank' hone' hatom' hdistinct'
      let emb : Fin m' ↪ Fin (m' + 1) := ⟨j₀.succAbove, Fin.succAbove_right_injective⟩
      refine ⟨R'.map emb, by rw [Finset.card_map, hR'card], fun c hc hci ↦ ?_⟩
      have hres_iso := hR'iso (res c) ⟨c, hc, rfl⟩ fun x hx ↦
        hci (j₀.succAbove x) (Finset.mem_map_of_mem emb hx)
      rcases hres_iso with h0 | h1
      · left; exact hres_inj hc K.zero_mem (h0.trans (map_zero res).symm)
      · right; exact hres_inj hc hone h1
termination_by m

end Papers.arxiv_2607_02132
