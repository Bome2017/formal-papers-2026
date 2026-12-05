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

public import Papers.arxiv_2609_25843.OddCycleVarieties
public import Mathlib.Data.ZMod.Basic

/-!
# The Odd-Cycle Separating Semirings and Nonfinite Basedness of `TR6`

This module constructs the finite commutative additively idempotent semirings
`OddCycleSemiring N` of cardinality `2 * (2 * N + 3) + 2`, proves that `OddCycleSemiring N`
belongs to `varB N` while refuting `sigmaOddEq (N + 1)`, and deduces the strict descending chain
`aiVarietyOf TR6 < varB (N + 1) < varB N` (`1 ≤ N`) together with the nonfinite basedness of
`aiVarietyOf TR6` and `TR6`, all proved in Lean with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_25843.OddCycleSemiring`,
  `Papers.arxiv_2609_25843.OddCycleSemiring.equivSum`,
  `Papers.arxiv_2609_25843.OddCycleSemiring.card_oddCycleSemiring`,
  `Papers.arxiv_2609_25843.OddCycleSemiring.cl`,
  `Papers.arxiv_2609_25843.OddCycleSemiring.addOp`,
  `Papers.arxiv_2609_25843.OddCycleSemiring.mulOp`.
- `Papers.arxiv_2609_25843.bundled_oddCycleSemiring_mem_varB`,
  `Papers.arxiv_2609_25843.not_satisfies_sigmaOddEq_succ_oddCycleSemiring`.
- `Papers.arxiv_2609_25843.varB_succ_lt_varB`,
  `Papers.arxiv_2609_25843.aiVarietyOf_TR6_lt_varB`,
  `Papers.arxiv_2609_25843.not_isFinitelyBasedClass_aiVarietyOf_TR6`,
  `Papers.arxiv_2609_25843.not_isFinitelyBased_TR6`.

## Source correspondence

- Source file: `SY.tex`:
  - Section 2 (lines 120–121): `TR6` and nonfinite basedness of `\mathbf{V}(\mathrm{TR}_6)`.
  - Section 12 (, lines 1052–1087): strictness `\mathcal{B}_{N+1} < \mathcal{B}_N`
    and `\mathbf{V}(\mathrm{TR}_6) < \mathcal{B}_N` in Proposition 12.1.

## Formalization Notes

None.
-/

@[expose] public section

open FirstOrder FirstOrder.Language CategoryTheory

namespace Papers.arxiv_2609_25843

/-! ### Construction and Semiring Structure of `OddCycleSemiring N` -/

section OddCycleSemiring

/-- Finite separating commutative ai-semiring of cardinality `2 * (2 * N + 3) + 2` witnessing
`varB (N + 1) < varB N`. -/
inductive OddCycleSemiring (N : ℕ) : Type
  /-- Cyclic atom indexed by `ZMod (2 * N + 3)`. -/
  | atom (i : ZMod (2 * N + 3))
  /-- Two-neighbor element `{i - 1, i + 1}` indexed by `ZMod (2 * N + 3)`. -/
  | pair (i : ZMod (2 * N + 3))
  /-- Intermediate join element below `top`. -/
  | mid
  /-- Absorbing top element. -/
  | top
  deriving DecidableEq

namespace OddCycleSemiring

/-- Explicit bijection between `OddCycleSemiring N` and
`(ZMod (2 * N + 3) ⊕ ZMod (2 * N + 3)) ⊕ Bool`. -/
def equivSum (N : ℕ) :
    OddCycleSemiring N ≃ (ZMod (2 * N + 3) ⊕ ZMod (2 * N + 3)) ⊕ Bool where
  toFun
    | .atom i => .inl (.inl i)
    | .pair i => .inl (.inr i)
    | .mid => .inr false
    | .top => .inr true
  invFun
    | .inl (.inl i) => .atom i
    | .inl (.inr i) => .pair i
    | .inr false => .mid
    | .inr true => .top
  left_inv x := by cases x <;> rfl
  right_inv s := by
    rcases s with (i | i) | b
    · rfl
    · rfl
    · cases b <;> rfl

/-- `Fintype` instance on `OddCycleSemiring N`. -/
instance instFintype (N : ℕ) : Fintype (OddCycleSemiring N) :=
  let _ : NeZero (2 * N + 3) := ⟨Nat.succ_ne_zero (2 * N + 2)⟩
  Fintype.ofEquiv ((ZMod (2 * N + 3) ⊕ ZMod (2 * N + 3)) ⊕ Bool) (equivSum N).symm

/-- Cardinality of `OddCycleSemiring N` is `2 * (2 * N + 3) + 2`. -/
@[simp] theorem card_oddCycleSemiring (N : ℕ) :
    Fintype.card (OddCycleSemiring N) = 2 * (2 * N + 3) + 2 := by
  let _ : NeZero (2 * N + 3) := ⟨Nat.succ_ne_zero (2 * N + 2)⟩
  rw [Fintype.card_congr (equivSum N), Fintype.card_sum, Fintype.card_sum,
    ZMod.card, Fintype.card_bool]
  omega

private def toFinset {N : ℕ} : OddCycleSemiring N → Finset (ZMod (2 * N + 3))
  | .atom i => {i}
  | .pair i => {i - 1, i + 1}
  | .mid =>
    let _ : NeZero (2 * N + 3) := ⟨Nat.succ_ne_zero (2 * N + 2)⟩
    Finset.univ
  | .top =>
    let _ : NeZero (2 * N + 3) := ⟨Nat.succ_ne_zero (2 * N + 2)⟩
    Finset.univ

private lemma one_ne_neg_one_zmod (N : ℕ) : (1 : ZMod (2 * N + 3)) ≠ -1 := by
  intro h
  have h2 : ((2 : ℤ) : ZMod (2 * N + 3)) = 0 := by
    have := congrArg (· + (1 : ZMod (2 * N + 3))) h
    norm_num at this
    exact_mod_cast this
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
  have hd : (2 * N + 3 : ℤ) ≤ 2 := by exact_mod_cast Int.le_of_dvd (by decide) h2
  omega

private lemma four_ne_zero_zmod (N : ℕ) : ((4 : ℤ) : ZMod (2 * N + 3)) ≠ 0 := by
  rcases eq_or_ne N 0 with rfl | hN
  · decide
  · intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have hd : (2 * N + 3 : ℤ) ≤ 4 := by exact_mod_cast Int.le_of_dvd (by decide) h
    omega

private lemma one_ne_zero_zmod (N : ℕ) : (1 : ZMod (2 * N + 3)) ≠ 0 := by
  intro h
  have h10 : ((1 : ℤ) : ZMod (2 * N + 3)) = 0 := by exact_mod_cast h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h10
  have hd : (2 * N + 3 : ℤ) ≤ 1 := by exact_mod_cast Int.le_of_dvd (by decide) h10
  omega

private lemma pair_ne_atom {N : ℕ} (i j : ZMod (2 * N + 3)) :
    ({i - 1, i + 1} : Finset (ZMod (2 * N + 3))) ≠ {j} := by
  intro h
  have h1 : i - 1 ∈ ({j} : Finset (ZMod (2 * N + 3))) := h ▸ Finset.mem_insert_self _ _
  have h2 : i + 1 ∈ ({j} : Finset (ZMod (2 * N + 3))) :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_singleton] at h1 h2
  have heq : i + 1 = i - 1 := h2.trans h1.symm
  have h12 : (1 : ZMod (2 * N + 3)) = -1 := by
    have := congrArg (· - i) heq
    ring_nf at this ⊢
    exact this
  exact one_ne_neg_one_zmod N h12

private lemma pair_inj {N : ℕ} {i j : ZMod (2 * N + 3)}
    (h : ({i - 1, i + 1} : Finset (ZMod (2 * N + 3))) = {j - 1, j + 1}) : i = j := by
  have h1 : i - 1 ∈ ({j - 1, j + 1} : Finset (ZMod (2 * N + 3))) :=
    h ▸ Finset.mem_insert_self _ _
  have h2 : i + 1 ∈ ({j - 1, j + 1} : Finset (ZMod (2 * N + 3))) :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · calc i = (i - 1) + 1 := by ring
      _ = (j - 1) + 1 := by rw [h1]
      _ = j := by ring
  · calc i = (i - 1) + 1 := by ring
      _ = (j - 1) + 1 := by rw [h1]
      _ = j := by ring
  · exfalso
    refine four_ne_zero_zmod N ?_
    calc ((4 : ℤ) : ZMod (2 * N + 3))
        = (i + 1 - (i - 1)) - (j - 1 - (j + 1)) := by push_cast; ring
      _ = 0 := by rw [h1, h2]; ring
  · calc i = (i + 1) - 1 := by ring
      _ = (j + 1) - 1 := by rw [h2]
      _ = j := by ring

/-- Closure operator sending a finite subset of `ZMod (2 * N + 3)` to `atom i`, `pair i`, or
`mid`. -/
noncomputable def cl {N : ℕ} (S : Finset (ZMod (2 * N + 3))) : OddCycleSemiring N :=
  if h1 : ∃ i, S = {i} then .atom h1.choose
  else if h2 : ∃ i, S = {i - 1, i + 1} then .pair h2.choose
  else .mid

/-- Definitional unfolding of `OddCycleSemiring.cl`. -/
theorem cl_def {N : ℕ} (S : Finset (ZMod (2 * N + 3))) :
    cl S =
      if h1 : ∃ i, S = {i} then .atom h1.choose
      else if h2 : ∃ i, S = {i - 1, i + 1} then .pair h2.choose
      else .mid := rfl

private lemma cl_subset_toFinset {N : ℕ} (S : Finset (ZMod (2 * N + 3))) :
    S ⊆ (cl S).toFinset := by
  let _ : NeZero (2 * N + 3) := ⟨Nat.succ_ne_zero (2 * N + 2)⟩
  dsimp [cl]
  split_ifs with h1 h2
  · intro x hx; dsimp [toFinset]; rwa [← h1.choose_spec]
  · intro x hx; dsimp [toFinset]; rwa [← h2.choose_spec]
  · exact Finset.subset_univ S

private lemma cl_atom {N : ℕ} (i : ZMod (2 * N + 3)) :
    cl ({i} : Finset (ZMod (2 * N + 3))) = .atom i := by
  dsimp [cl]
  split_ifs with h1 _
  · congr 1; exact (Finset.singleton_injective h1.choose_spec).symm
  · exact absurd ⟨i, rfl⟩ h1
  · exact absurd ⟨i, rfl⟩ h1

private lemma cl_pair {N : ℕ} (i : ZMod (2 * N + 3)) :
    cl ({i - 1, i + 1} : Finset (ZMod (2 * N + 3))) = .pair i := by
  dsimp [cl]
  split_ifs with h1 h2
  · rcases h1 with ⟨j, hj⟩; exact (pair_ne_atom i j hj).elim
  · congr 1; exact (pair_inj h2.choose_spec).symm
  · exact absurd ⟨i, rfl⟩ h2

private lemma cl_eq_mid {N : ℕ} {S : Finset (ZMod (2 * N + 3))}
    (h1 : ¬ ∃ i, S = {i}) (h2 : ¬ ∃ i, S = {i - 1, i + 1}) : cl S = .mid := by
  simp only [cl, h1, h2, ↓reduceDIte]

private lemma cl_mid {N : ℕ} :
    let _ : NeZero (2 * N + 3) := ⟨Nat.succ_ne_zero (2 * N + 2)⟩
    cl (Finset.univ : Finset (ZMod (2 * N + 3))) = .mid := by
  let _ : NeZero (2 * N + 3) := ⟨Nat.succ_ne_zero (2 * N + 2)⟩
  apply cl_eq_mid
  · rintro ⟨j, hj⟩
    have hc := congrArg Finset.card hj
    rw [Finset.card_univ, ZMod.card, Finset.card_singleton] at hc
    omega
  · rintro ⟨j, hj⟩
    have hc := congrArg Finset.card hj
    rw [Finset.card_univ, ZMod.card] at hc
    have hle : ({j - 1, j + 1} : Finset (ZMod (2 * N + 3))).card ≤ 2 := Finset.card_le_two
    omega

private lemma cl_toFinset {N : ℕ} {x : OddCycleSemiring N} (hx : x ≠ .top) :
    cl x.toFinset = x := by
  cases x with
  | atom i => exact cl_atom i
  | pair i => exact cl_pair i
  | mid => exact cl_mid
  | top => exact (hx rfl).elim

private lemma cl_mono {N : ℕ} {S T : Finset (ZMod (2 * N + 3))} (hS : S.Nonempty)
    (hST : S ⊆ T) :
    (cl S).toFinset ⊆ (cl T).toFinset := by
  let _ : NeZero (2 * N + 3) := ⟨Nat.succ_ne_zero (2 * N + 2)⟩
  by_cases hS1 : ∃ i, S = {i}
  · obtain ⟨i, rfl⟩ := hS1
    rw [cl_atom]
    by_cases hT1 : ∃ j, T = {j}
    · obtain ⟨j, rfl⟩ := hT1; rw [cl_atom]; exact hST
    · by_cases hT2 : ∃ j, T = {j - 1, j + 1}
      · obtain ⟨j, rfl⟩ := hT2; rw [cl_pair]; exact hST
      · rw [cl_eq_mid hT1 hT2]; exact Finset.subset_univ _
  · by_cases hS2 : ∃ i, S = {i - 1, i + 1}
    · obtain ⟨i, rfl⟩ := hS2
      rw [cl_pair]
      by_cases hT1 : ∃ j, T = {j}
      · exfalso
        obtain ⟨j, rfl⟩ := hT1
        have h1 : i - 1 = j := by simpa using hST (Finset.mem_insert_self _ _)
        have h2 : i + 1 = j := by
          simpa using hST (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have h12 : (1 : ZMod (2 * N + 3)) = -1 := by
          have := congrArg (· - i) (h2.trans h1.symm); ring_nf at this ⊢; exact this
        exact one_ne_neg_one_zmod N h12
      · by_cases hT2 : ∃ j, T = {j - 1, j + 1}
        · obtain ⟨j, rfl⟩ := hT2; rw [cl_pair]; exact hST
        · rw [cl_eq_mid hT1 hT2]; exact Finset.subset_univ _
    · rw [cl_eq_mid hS1 hS2]
      have hT1 : ¬ ∃ j, T = {j} := by
        rintro ⟨j, rfl⟩
        obtain ⟨a, ha⟩ := hS
        exact hS1 ⟨a, Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun b hb ↦ by
          have hb' := hST hb; have ha' := hST ha
          rw [Finset.mem_singleton] at hb' ha'; exact hb'.trans ha'.symm⟩⟩
      have hT2 : ¬ ∃ j, T = {j - 1, j + 1} := by
        rintro ⟨j, rfl⟩
        by_cases hjm : j - 1 ∈ S <;> by_cases hjp : j + 1 ∈ S
        · exact hS2 ⟨j, Finset.Subset.antisymm hST (fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption)⟩
        · exact hS1 ⟨j - 1, Finset.eq_singleton_iff_unique_mem.mpr ⟨hjm, fun b hb ↦ by
            have := hST hb
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            exact this.resolve_right fun h ↦ hjp (h ▸ hb)⟩⟩
        · exact hS1 ⟨j + 1, Finset.eq_singleton_iff_unique_mem.mpr ⟨hjp, fun b hb ↦ by
            have := hST hb
            simp only [Finset.mem_insert, Finset.mem_singleton] at this
            exact this.resolve_left fun h ↦ hjm (h ▸ hb)⟩⟩
        · obtain ⟨a, ha⟩ := hS
          have := hST ha
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> contradiction
      rw [cl_eq_mid hT1 hT2]

private lemma cl_idemp {N : ℕ} (S : Finset (ZMod (2 * N + 3))) : cl (cl S).toFinset = cl S := by
  have hne : cl S ≠ .top := by dsimp [cl]; split_ifs <;> simp
  exact cl_toFinset hne

private lemma toFinset_nonempty {N : ℕ} (x : OddCycleSemiring N) : x.toFinset.Nonempty := by
  let _ : NeZero (2 * N + 3) := ⟨Nat.succ_ne_zero (2 * N + 2)⟩
  cases x <;> simp [toFinset, Finset.insert_nonempty, Finset.univ_nonempty]

private lemma cl_toFinset_union_eq {N : ℕ} {S T : Finset (ZMod (2 * N + 3))}
    (hS : S.Nonempty) :
    cl ((cl S).toFinset ∪ T) = cl (S ∪ T) := by
  have h1 : S ∪ T ⊆ (cl S).toFinset ∪ T :=
    Finset.union_subset_union_left (cl_subset_toFinset S)
  have h2 : (cl S).toFinset ∪ T ⊆ (cl (S ∪ T)).toFinset :=
    Finset.union_subset (cl_mono hS Finset.subset_union_left)
      (Finset.subset_union_right.trans (cl_subset_toFinset _))
  have hc1 := cl_mono (hS.mono Finset.subset_union_left) h1
  have hc2 := cl_mono ((toFinset_nonempty _).mono Finset.subset_union_left) h2
  rw [cl_idemp] at hc2
  have heq : (cl ((cl S).toFinset ∪ T)).toFinset = (cl (S ∪ T)).toFinset :=
    Finset.Subset.antisymm hc2 hc1
  have hcl_inj : ∀ a b : OddCycleSemiring N, a ≠ .top → b ≠ .top →
      a.toFinset = b.toFinset → a = b := fun a b ha hb h ↦ by
    rw [← cl_toFinset ha, ← cl_toFinset hb, h]
  apply hcl_inj _ _
  · dsimp [cl]; split_ifs <;> simp
  · dsimp [cl]; split_ifs <;> simp
  · exact heq

/-- Join-semilattice addition on `OddCycleSemiring N`. -/
noncomputable def addOp {N : ℕ} (x y : OddCycleSemiring N) : OddCycleSemiring N :=
  match x, y with
  | .top, _ | _, .top => .top
  | .atom i, .atom j => cl ({i} ∪ {j})
  | .atom i, .pair j => cl ({i} ∪ {j - 1, j + 1})
  | .atom _, .mid => .mid
  | .pair i, .atom j => cl ({i - 1, i + 1} ∪ {j})
  | .pair i, .pair j => cl ({i - 1, i + 1} ∪ {j - 1, j + 1})
  | .pair _, .mid => .mid
  | .mid, .atom _ => .mid
  | .mid, .pair _ => .mid
  | .mid, .mid => .mid

/-- Definitional unfolding of `OddCycleSemiring.addOp`. -/
theorem addOp_def {N : ℕ} (x y : OddCycleSemiring N) :
    addOp x y =
      match x, y with
      | .top, _ | _, .top => .top
      | .atom i, .atom j => cl ({i} ∪ {j})
      | .atom i, .pair j => cl ({i} ∪ {j - 1, j + 1})
      | .atom _, .mid => .mid
      | .pair i, .atom j => cl ({i - 1, i + 1} ∪ {j})
      | .pair i, .pair j => cl ({i - 1, i + 1} ∪ {j - 1, j + 1})
      | .pair _, .mid => .mid
      | .mid, .atom _ => .mid
      | .mid, .pair _ => .mid
      | .mid, .mid => .mid := rfl

private lemma addOp_eq_cl {N : ℕ} {x y : OddCycleSemiring N} (hx : x ≠ .top) (hy : y ≠ .top) :
    addOp x y = cl (x.toFinset ∪ y.toFinset) := by
  let _ : NeZero (2 * N + 3) := ⟨Nat.succ_ne_zero (2 * N + 2)⟩
  have hu1 : ∀ S : Finset (ZMod (2 * N + 3)), S ∪ Finset.univ = Finset.univ := fun S ↦ by
    ext a; simp
  have hu2 : ∀ S : Finset (ZMod (2 * N + 3)), Finset.univ ∪ S = Finset.univ := fun S ↦ by
    ext a; simp
  match x, y with
  | .top, _ => exact (hx rfl).elim
  | _, .top => exact (hy rfl).elim
  | .atom _, .atom _ => rfl
  | .atom _, .pair _ => rfl
  | .atom _, .mid =>
    change OddCycleSemiring.mid = cl ((OddCycleSemiring.atom _).toFinset ∪ Finset.univ)
    rw [hu1]; exact cl_mid.symm
  | .pair _, .atom _ => rfl
  | .pair _, .pair _ => rfl
  | .pair _, .mid =>
    change OddCycleSemiring.mid = cl ((OddCycleSemiring.pair _).toFinset ∪ Finset.univ)
    rw [hu1]; exact cl_mid.symm
  | .mid, .atom _ =>
    change OddCycleSemiring.mid = cl (Finset.univ ∪ (OddCycleSemiring.atom _).toFinset)
    rw [hu2]; exact cl_mid.symm
  | .mid, .pair _ =>
    change OddCycleSemiring.mid = cl (Finset.univ ∪ (OddCycleSemiring.pair _).toFinset)
    rw [hu2]; exact cl_mid.symm
  | .mid, .mid =>
    change OddCycleSemiring.mid = cl (Finset.univ ∪ (Finset.univ : Finset (ZMod (2 * N + 3))))
    rw [hu1]; exact cl_mid.symm

private lemma addOp_ne_top {N : ℕ} {x y : OddCycleSemiring N} (hx : x ≠ .top) (hy : y ≠ .top) :
    addOp x y ≠ .top := by
  rw [addOp_eq_cl hx hy]
  dsimp [cl]; split_ifs <;> simp

private lemma addOp_top {N : ℕ} (x : OddCycleSemiring N) : addOp x .top = .top := by
  cases x <;> rfl

private lemma top_addOp {N : ℕ} (x : OddCycleSemiring N) : addOp .top x = .top := by
  cases x <;> rfl

private lemma addOp_assoc {N : ℕ} (x y z : OddCycleSemiring N) :
    addOp (addOp x y) z = addOp x (addOp y z) := by
  by_cases hx : x = .top
  · subst hx; simp [top_addOp]
  by_cases hy : y = .top
  · subst hy; simp [addOp_top, top_addOp]
  by_cases hz : z = .top
  · subst hz; simp [addOp_top]
  rw [addOp_eq_cl (addOp_ne_top hx hy) hz, addOp_eq_cl hx hy]
  rw [addOp_eq_cl hx (addOp_ne_top hy hz), addOp_eq_cl hy hz]
  rw [cl_toFinset_union_eq (Finset.union_nonempty.mpr (Or.inl (toFinset_nonempty x)))]
  have hcomm : x.toFinset ∪ (cl (y.toFinset ∪ z.toFinset)).toFinset =
      (cl (y.toFinset ∪ z.toFinset)).toFinset ∪ x.toFinset := Finset.union_comm _ _
  rw [hcomm, cl_toFinset_union_eq (Finset.union_nonempty.mpr (Or.inl (toFinset_nonempty y)))]
  congr 1
  ac_rfl

private lemma addOp_comm {N : ℕ} (x y : OddCycleSemiring N) : addOp x y = addOp y x := by
  by_cases hx : x = .top
  · subst hx; simp [top_addOp, addOp_top]
  by_cases hy : y = .top
  · subst hy; simp [top_addOp, addOp_top]
  rw [addOp_eq_cl hx hy, addOp_eq_cl hy hx, Finset.union_comm]

private lemma addOp_self {N : ℕ} (x : OddCycleSemiring N) : addOp x x = x := by
  by_cases hx : x = .top
  · subst hx; rfl
  rw [addOp_eq_cl hx hx, Finset.union_idempotent, cl_toFinset hx]

/-- Multiplication on `OddCycleSemiring N`, evaluating adjacent cyclic atoms and matching
`(pair i, atom i)` pairs to `mid`, and all other products to `top`. -/
def mulOp {N : ℕ} (x y : OddCycleSemiring N) : OddCycleSemiring N :=
  match x, y with
  | .atom i, .atom j => if j = i + 1 ∨ i = j + 1 then .mid else .top
  | .pair i, .atom j => if i = j then .mid else .top
  | .atom i, .pair j => if i = j then .mid else .top
  | _, _ => .top

/-- Definitional unfolding of `OddCycleSemiring.mulOp`. -/
theorem mulOp_def {N : ℕ} (x y : OddCycleSemiring N) :
    mulOp x y =
      match x, y with
      | .atom i, .atom j => if j = i + 1 ∨ i = j + 1 then .mid else .top
      | .pair i, .atom j => if i = j then .mid else .top
      | .atom i, .pair j => if i = j then .mid else .top
      | _, _ => .top := rfl

private lemma mulOp_comm {N : ℕ} (x y : OddCycleSemiring N) : mulOp x y = mulOp y x := by
  cases x <;> cases y <;> simp [mulOp, or_comm, eq_comm]

private lemma mulOp_eq_mid_or_top {N : ℕ} (x y : OddCycleSemiring N) :
    mulOp x y = .mid ∨ mulOp x y = .top := by
  cases x <;> cases y <;> dsimp [mulOp] <;> (try split_ifs) <;> simp

private lemma mulOp_assoc {N : ℕ} (x y z : OddCycleSemiring N) :
    mulOp (mulOp x y) z = mulOp x (mulOp y z) := by
  have h1 : mulOp (mulOp x y) z = .top := by
    rcases mulOp_eq_mid_or_top x y with h | h <;> rw [h] <;> cases z <;> rfl
  have h2 : mulOp x (mulOp y z) = .top := by
    rcases mulOp_eq_mid_or_top y z with h | h <;> rw [h] <;> cases x <;> rfl
  rw [h1, h2]

private lemma mulOp_eq_mid_iff_subset {N : ℕ} (x y : OddCycleSemiring N) :
    mulOp x y = .mid ↔
      x ≠ .top ∧
        ((∃ j : ZMod (2 * N + 3), y = .atom j ∧ x.toFinset ⊆ {j - 1, j + 1}) ∨
          (∃ j : ZMod (2 * N + 3), y = .pair j ∧ x.toFinset ⊆ {j})) := by
  let _ : NeZero (2 * N + 3) := ⟨Nat.succ_ne_zero (2 * N + 2)⟩
  cases y with
  | atom j =>
    cases x with
    | atom i =>
      simp only [mulOp, ne_eq, reduceCtorEq, not_false_eq_true, true_and, atom.injEq,
        exists_eq_left', false_and, exists_false, or_false]
      dsimp [toFinset]
      simp only [Finset.singleton_subset_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        split_ifs at h with h1
        rcases h1 with h1 | h1
        · left
          calc i = (i + 1) - 1 := by ring
            _ = j - 1 := by rw [h1]
        · right; exact h1
      · intro h
        have h1 : j = i + 1 ∨ i = j + 1 := by
          rcases h with h | h
          · left
            calc j = (j - 1) + 1 := by ring
              _ = i + 1 := by rw [h]
          · right; exact h
        simp only [h1, ↓reduceIte]
    | pair i =>
      simp only [mulOp, ne_eq, reduceCtorEq, not_false_eq_true, true_and, atom.injEq,
        exists_eq_left', false_and, exists_false, or_false]
      dsimp [toFinset]
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro h; split_ifs at h with hij; subst hij; simp
      · rintro ⟨h1, h2⟩
        have h_eq : i = j := by
          rcases h1 with ha | ha <;> rcases h2 with hb | hb
          · calc i = (i - 1) + 1 := by ring
              _ = (j - 1) + 1 := by rw [ha]
              _ = j := by ring
          · calc i = (i - 1) + 1 := by ring
              _ = (j - 1) + 1 := by rw [ha]
              _ = j := by ring
          · exfalso
            refine four_ne_zero_zmod N ?_
            calc ((4 : ℤ) : ZMod (2 * N + 3))
                = (i + 1 - (i - 1)) - (j - 1 - (j + 1)) := by push_cast; ring
              _ = 0 := by rw [ha, hb]; ring
          · calc i = (i + 1) - 1 := by ring
              _ = (j + 1) - 1 := by rw [hb]
              _ = j := by ring
        simp only [h_eq, ↓reduceIte]
    | mid =>
      simp only [mulOp, ne_eq, reduceCtorEq, not_false_eq_true, true_and, atom.injEq,
        exists_eq_left', false_and, exists_false, or_false, false_iff]
      dsimp [toFinset]
      intro hsub
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_univ, ZMod.card] at hcard
      have hle : ({j - 1, j + 1} : Finset (ZMod (2 * N + 3))).card ≤ 2 := Finset.card_le_two
      omega
    | top => simp [mulOp]
  | pair j =>
    cases x with
    | atom i =>
      simp only [mulOp, ne_eq, reduceCtorEq, not_false_eq_true, true_and, false_and,
        exists_false, pair.injEq, exists_eq_left', false_or]
      dsimp [toFinset]
      simp only [Finset.singleton_subset_iff, Finset.mem_singleton]
      split_ifs with h <;> simp [h]
    | pair i =>
      simp only [mulOp, ne_eq, reduceCtorEq, not_false_eq_true, true_and, false_and,
        exists_false, pair.injEq, exists_eq_left', false_or, false_iff]
      dsimp [toFinset]
      intro hsub
      have h1 : i - 1 = j := by simpa using hsub (Finset.mem_insert_self _ _)
      have h2 : i + 1 = j := by
        simpa using hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have h12 : (1 : ZMod (2 * N + 3)) = -1 := by
        have hsub' := congrArg (· - i) (h2.trans h1.symm)
        ring_nf at hsub' ⊢
        exact hsub'
      exact one_ne_neg_one_zmod N h12
    | mid =>
      simp only [mulOp, ne_eq, reduceCtorEq, not_false_eq_true, true_and, false_and,
        exists_false, pair.injEq, exists_eq_left', false_or, false_iff]
      dsimp [toFinset]
      intro hsub
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_univ, ZMod.card, Finset.card_singleton] at hcard
      omega
    | top => simp [mulOp]
  | mid => cases x <;> simp [mulOp]
  | top => cases x <;> simp [mulOp]

private lemma right_distrib_op {N : ℕ} (x₁ x₂ y : OddCycleSemiring N) :
    mulOp (addOp x₁ x₂) y = addOp (mulOp x₁ y) (mulOp x₂ y) := by
  have hmid : mulOp (addOp x₁ x₂) y = .mid ↔ mulOp x₁ y = .mid ∧ mulOp x₂ y = .mid := by
    by_cases h1 : x₁ = .top
    · subst h1; simp [top_addOp, mulOp_eq_mid_iff_subset]
    by_cases h2 : x₂ = .top
    · subst h2; simp [addOp_top, mulOp_eq_mid_iff_subset]
    have h12 : addOp x₁ x₂ ≠ .top := addOp_ne_top h1 h2
    rw [mulOp_eq_mid_iff_subset, mulOp_eq_mid_iff_subset, mulOp_eq_mid_iff_subset]
    simp only [h1, h2, h12, ne_eq, not_false_eq_true, true_and]
    rw [addOp_eq_cl h1 h2]
    cases y with
    | atom j =>
      simp only [atom.injEq, exists_eq_left', reduceCtorEq, false_and, exists_false, or_false]
      constructor
      · intro hsub
        have hu : x₁.toFinset ∪ x₂.toFinset ⊆ {j - 1, j + 1} :=
          (cl_subset_toFinset _).trans hsub
        exact ⟨Finset.subset_union_left.trans hu, Finset.subset_union_right.trans hu⟩
      · rintro ⟨hs1, hs2⟩
        have hc := cl_mono (Finset.union_nonempty.mpr (Or.inl (toFinset_nonempty x₁)))
          (Finset.union_subset hs1 hs2)
        rwa [cl_pair j] at hc
    | pair j =>
      simp only [reduceCtorEq, false_and, exists_false, pair.injEq, exists_eq_left', false_or]
      constructor
      · intro hsub
        have hu : x₁.toFinset ∪ x₂.toFinset ⊆ {j} := (cl_subset_toFinset _).trans hsub
        exact ⟨Finset.subset_union_left.trans hu, Finset.subset_union_right.trans hu⟩
      · rintro ⟨hs1, hs2⟩
        have hc := cl_mono (Finset.union_nonempty.mpr (Or.inl (toFinset_nonempty x₁)))
          (Finset.union_subset hs1 hs2)
        rwa [cl_atom j] at hc
    | mid => simp
    | top => simp
  rcases mulOp_eq_mid_or_top (addOp x₁ x₂) y with hL | hL <;>
    rcases mulOp_eq_mid_or_top x₁ y with h1 | h1 <;>
    rcases mulOp_eq_mid_or_top x₂ y with h2 | h2 <;>
    rw [hL, h1, h2]
  · rfl
  · exfalso; have := hmid.mp hL; rw [this.2] at h2; cases h2
  · exfalso; have := hmid.mp hL; rw [this.1] at h1; cases h1
  · exfalso; have := hmid.mp hL; rw [this.1] at h1; cases h1
  · exfalso; have := hmid.mpr ⟨h1, h2⟩; rw [this] at hL; cases hL
  · rfl
  · rfl
  · rfl

/-- `AddIdempSemiring` instance on `OddCycleSemiring N`. -/
noncomputable instance instAddIdempSemiring {N : ℕ} : AddIdempSemiring (OddCycleSemiring N) where
  add := addOp
  mul := mulOp
  add_assoc := by exact addOp_assoc
  add_comm := by exact addOp_comm
  add_self := by exact addOp_self
  mul_assoc := by exact mulOp_assoc
  left_distrib a b c := by
    change mulOp a (addOp b c) = addOp (mulOp a b) (mulOp a c)
    rw [mulOp_comm a (addOp b c), mulOp_comm a b, mulOp_comm a c]
    exact right_distrib_op b c a
  right_distrib := by exact right_distrib_op

/-- `CommSemigroup` instance on `OddCycleSemiring N`. -/
noncomputable instance instCommSemigroup {N : ℕ} : CommSemigroup (OddCycleSemiring N) where
  toSemigroup := instAddIdempSemiring.toSemigroup
  mul_comm := by exact mulOp_comm

private lemma mid_add_eq_mid {N : ℕ} {x : OddCycleSemiring N} (hx : x ≠ .top) :
    (.mid : OddCycleSemiring N) + x = .mid := by
  change addOp .mid x = .mid
  cases x <;> [rfl; rfl; rfl; exact (hx rfl).elim]

/-- Left additive absorption of `top` in `OddCycleSemiring N`. -/
@[simp] theorem top_add {N : ℕ} (x : OddCycleSemiring N) :
    (.top : OddCycleSemiring N) + x = .top := by
  change addOp .top x = .top; cases x <;> rfl

/-- Right additive absorption of `top` in `OddCycleSemiring N`. -/
@[simp] theorem add_top {N : ℕ} (x : OddCycleSemiring N) :
    x + (.top : OddCycleSemiring N) = .top := by
  change addOp x .top = .top; cases x <;> rfl

private lemma mul_eq_mid_or_top {N : ℕ} (x y : OddCycleSemiring N) :
    x * y = .mid ∨ x * y = .top := mulOp_eq_mid_or_top x y

/-- Right multiplicative absorption of `top` in `OddCycleSemiring N`. -/
@[simp] theorem mul_top {N : ℕ} (x : OddCycleSemiring N) :
    x * (.top : OddCycleSemiring N) = .top := by
  change mulOp x .top = .top; cases x <;> rfl

/-- Left multiplicative absorption of `top` in `OddCycleSemiring N`. -/
@[simp] theorem top_mul {N : ℕ} (x : OddCycleSemiring N) :
    (.top : OddCycleSemiring N) * x = .top := by
  change mulOp .top x = .top; cases x <;> rfl

/-- Every square in `OddCycleSemiring N` equals `top`. -/
@[simp] theorem mul_self_eq_top {N : ℕ} (x : OddCycleSemiring N) : x * x = .top := by
  cases x with
  | atom i =>
    change mulOp (.atom i) (.atom i) = .top
    dsimp [mulOp]
    have hne : ¬ (i = i + 1 ∨ i = i + 1) := fun h ↦ by
      rcases h with h | h <;>
      · have h1 : (1 : ZMod (2 * N + 3)) = 0 := by
          have := congrArg (· - i) h; ring_nf at this; exact this.symm
        exact one_ne_zero_zmod N h1
    simp only [hne, ↓reduceIte]
  | pair _ => rfl
  | mid => rfl
  | top => rfl

private lemma satisfies_sigmaOddEq {N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    SatisfiesEquation (OddCycleSemiring N) (sigmaOddEq n hn1).2.1 (sigmaOddEq n hn1).2.2 := by
  rw [satisfiesEquation_sigmaOddEq_iff]
  intro v
  let uVal := ((oddCycleTerm n hn1).relabel (oddCycleLift n)).realize v
  by_cases hu_top : uVal = .top
  · change uVal + v (oddCycleLastVar n) = uVal
    rw [hu_top, top_add]
  · exfalso
    have hedges : ∀ i : Fin (2 * n + 1),
        v (oddCycleLift n i) *
          v (oddCycleLift n ⟨(i.1 + 1) % (2 * n + 1), Nat.mod_lt _ (by omega)⟩) = .mid := by
      intro i
      have hle : AddIdempSemiring.natLE
          (v (oddCycleLift n i) *
            v (oddCycleLift n ⟨(i.1 + 1) % (2 * n + 1), Nat.mod_lt _ (by omega)⟩)) uVal := by
        dsimp [uVal]
        rw [Term.realize_relabel, oddCycleTerm_def, AddIdempSemiring.realize_termListSum]
        exact AddIdempSemiring.natLE_listSum_of_mem _ <| List.mem_map.mpr
          ⟨_, List.mem_map.mpr ⟨i, List.mem_finRange _, rfl⟩, rfl⟩
      rcases mul_eq_mid_or_top (v (oddCycleLift n i))
          (v (oddCycleLift n ⟨(i.1 + 1) % (2 * n + 1), Nat.mod_lt _ (by omega)⟩)) with h | h
      · exact h
      · rw [h, AddIdempSemiring.natLE_iff, top_add] at hle
        exact (hu_top hle.symm).elim
    have hkind : ∀ k : ℕ, k ≤ 2 * n + 1 →
        ∃ (c : ZMod (2 * N + 3)) (p : ℕ) (d : ℤ),
          ((v (oddCycleLift n ⟨0, by omega⟩) = .atom c ∧ p = 0) ∨
            (v (oddCycleLift n ⟨0, by omega⟩) = .pair c ∧ p = 1)) ∧
          ((v (oddCycleLift n ⟨k % (2 * n + 1), Nat.mod_lt _ (by omega)⟩) =
              .atom (c + (d : ZMod (2 * N + 3))) ∧ (d.natAbs + 0) % 2 = (p + k) % 2) ∨
            (v (oddCycleLift n ⟨k % (2 * n + 1), Nat.mod_lt _ (by omega)⟩) =
              .pair (c + (d : ZMod (2 * N + 3))) ∧ (d.natAbs + 1) % 2 = (p + k) % 2)) ∧
          d.natAbs ≤ k := by
      intro k hk
      induction k with
      | zero =>
        have h0 := hedges ⟨0, by omega⟩
        change mulOp _ _ = .mid at h0
        have h0mod : (⟨0 % (2 * n + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n + 1)) =
            ⟨0, by omega⟩ := Fin.ext (Nat.zero_mod _)
        cases hx0 : v (oddCycleLift n ⟨0, by omega⟩) with
        | atom c =>
          refine ⟨c, 0, 0, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨?_, rfl⟩, by decide⟩
          rw [h0mod, hx0]; simp
        | pair c =>
          refine ⟨c, 1, 0, Or.inr ⟨rfl, rfl⟩, Or.inr ⟨?_, rfl⟩, by decide⟩
          rw [h0mod, hx0]; simp
        | mid => rw [hx0] at h0; cases v _ <;> cases h0
        | top => rw [hx0] at h0; cases v _ <;> cases h0
      | succ k ih =>
        obtain ⟨c, p, d, h0, hcurr, hd⟩ := ih (by omega)
        have hed := hedges ⟨k % (2 * n + 1), Nat.mod_lt _ (by omega)⟩
        have hmod : ((k % (2 * n + 1)) + 1) % (2 * n + 1) = (k + 1) % (2 * n + 1) := by simp
        have hfin : (⟨((k % (2 * n + 1)) + 1) % (2 * n + 1), Nat.mod_lt _ (by omega)⟩ :
            Fin (2 * n + 1)) = ⟨(k + 1) % (2 * n + 1), Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext hmod
        rw [hfin] at hed
        change mulOp (v (oddCycleLift n ⟨k % (2 * n + 1), _⟩))
          (v (oddCycleLift n ⟨(k + 1) % (2 * n + 1), _⟩)) = .mid at hed
        rcases hcurr with ⟨hat, hpar⟩ | ⟨hpa, hpar⟩
        · rw [hat] at hed
          cases hnxt : v (oddCycleLift n ⟨(k + 1) % (2 * n + 1), Nat.mod_lt _ (by omega)⟩) with
          | atom j =>
            rw [hnxt] at hed
            dsimp [mulOp] at hed
            split_ifs at hed with hj
            rcases hj with rfl | hj'
            · refine ⟨c, p, d + 1, h0, Or.inl ⟨?_, ?_⟩, by omega⟩
              · push_cast; ring_nf
              · omega
            · have hj_eq : j = c + (d : ZMod (2 * N + 3)) - 1 := by
                have := congrArg (· - 1) hj'; ring_nf at this ⊢; exact this.symm
              refine ⟨c, p, d - 1, h0, Or.inl ⟨?_, ?_⟩, by omega⟩
              · rw [hj_eq]; push_cast; ring_nf
              · omega
          | pair j =>
            rw [hnxt] at hed
            dsimp [mulOp] at hed
            split_ifs at hed with hj
            subst hj
            refine ⟨c, p, d, h0, Or.inr ⟨rfl, ?_⟩, by omega⟩
            omega
          | mid => rw [hnxt] at hed; cases hed
          | top => rw [hnxt] at hed; cases hed
        · rw [hpa] at hed
          cases hnxt : v (oddCycleLift n ⟨(k + 1) % (2 * n + 1), Nat.mod_lt _ (by omega)⟩) with
          | atom j =>
            rw [hnxt] at hed
            dsimp [mulOp] at hed
            split_ifs at hed with hj
            subst hj
            refine ⟨c, p, d, h0, Or.inl ⟨rfl, ?_⟩, by omega⟩
            omega
          | pair j => rw [hnxt] at hed; cases hed
          | mid => rw [hnxt] at hed; cases hed
          | top => rw [hnxt] at hed; cases hed
    obtain ⟨c, p, d, h0, hfin, hd⟩ := hkind (2 * n + 1) le_rfl
    have hfin0 : (⟨(2 * n + 1) % (2 * n + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n + 1)) =
        ⟨0, by omega⟩ := Fin.ext (Nat.mod_self _)
    rw [hfin0] at hfin
    have hdz : (d : ZMod (2 * N + 3)) = 0 := by
      rcases h0 with ⟨ha0, _⟩ | ⟨hp0, _⟩
      · rcases hfin with ⟨ha1, _⟩ | ⟨hp1, _⟩
        · have heq : c = c + (d : ZMod (2 * N + 3)) := atom.inj (ha0.symm.trans ha1)
          have := congrArg (· - c) heq; ring_nf at this; exact this.symm
        · rw [ha0] at hp1; cases hp1
      · rcases hfin with ⟨ha1, _⟩ | ⟨hp1, _⟩
        · rw [hp0] at ha1; cases ha1
        · have heq : c = c + (d : ZMod (2 * N + 3)) := pair.inj (hp0.symm.trans hp1)
          have := congrArg (· - c) heq; ring_nf at this; exact this.symm
    have hd_odd : d.natAbs % 2 = 1 := by
      rcases h0 with ⟨ha0, rfl⟩ | ⟨hp0, rfl⟩
      · rcases hfin with ⟨_, hpar⟩ | ⟨hp1, _⟩
        · omega
        · rw [ha0] at hp1; cases hp1
      · rcases hfin with ⟨ha1, _⟩ | ⟨_, hpar⟩
        · rw [hp0] at ha1; cases ha1
        · omega
    have hd_pos : 0 < d.natAbs := by omega
    have hd_lt : d.natAbs < 2 * N + 3 := by omega
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hdz
    have hdvd : (2 * N + 3 : ℕ) ∣ d.natAbs := Int.natCast_dvd.mp hdz
    exact Nat.not_dvd_of_pos_of_lt hd_pos hd_lt hdvd

private lemma satisfies_eqA (N : ℕ) :
    SatisfiesEquation (OddCycleSemiring N) eqA.2.1 eqA.2.2 := by
  rw [satisfiesEquation_eqA_iff]
  intro x y
  rcases mul_eq_mid_or_top x y with h | h
  · rw [h]
    have hx : x ≠ .top := by rintro rfl; rw [top_mul] at h; cases h
    exact mid_add_eq_mid hx
  · rw [h, top_add]

private lemma satisfies_greatestPowEq_two (N : ℕ) :
    SatisfiesEquation (OddCycleSemiring N) (greatestPowEq 2).2.1 (greatestPowEq 2).2.2 := by
  rw [satisfiesEquation_greatestPowEq_iff]
  intro x z
  rw [powPos_two, mul_self_eq_top, top_add]

private lemma satisfies_tripleEqSq (N : ℕ) :
    SatisfiesEquation (OddCycleSemiring N) tripleEqSq.2.1 tripleEqSq.2.2 := by
  rw [satisfiesEquation_tripleEqSq_iff]
  intro x y z
  have h3 : (x * y) * z = .top := by
    rcases mul_eq_mid_or_top x y with h | h
    · rw [h]; cases z <;> rfl
    · rw [h, top_mul]
  rw [h3, mul_self_eq_top]

end OddCycleSemiring

/-! ### Strict Descending Chain and Nonfinite Basedness of `TR6` -/

/-- `OddCycleSemiring N` belongs to `varB N` for every `N : ℕ`. -/
theorem bundled_oddCycleSemiring_mem_varB (N : ℕ) :
    AddIdempSemiring.bundled (OddCycleSemiring N) ∈ varB N := by
  rw [varB_def, AiVariety.mem_iff, coe_aiVarietyModels, mem_modelsFinEquations_iff]
  intro e he
  rw [sigmaB_def, Finset.mem_coe, Finset.mem_union] at he
  rcases he with hbase | hodd
  · rcases Finset.mem_insert.mp hbase with rfl | he1
    · exact OddCycleSemiring.satisfies_eqA N
    · rcases Finset.mem_insert.mp he1 with rfl | he2
      · exact OddCycleSemiring.satisfies_greatestPowEq_two N
      · rcases Finset.mem_insert.mp he2 with rfl | hec
        · exact OddCycleSemiring.satisfies_tripleEqSq N
        · change SatisfiesEquation (OddCycleSemiring N) e.2.1 e.2.2
          exact satisfies_commAiAxioms e hec
  · rcases Finset.mem_image.mp hodd with ⟨⟨n, hn⟩, _, rfl⟩
    rw [Finset.mem_Icc] at hn
    exact OddCycleSemiring.satisfies_sigmaOddEq hn.1 hn.2

/-- `OddCycleSemiring N` refutes the `(N + 1)`-st odd-cycle identity `sigmaOddEq (N + 1)`. -/
theorem not_satisfies_sigmaOddEq_succ_oddCycleSemiring (N : ℕ) :
    ¬ SatisfiesEquation (OddCycleSemiring N)
        (sigmaOddEq (N + 1) (Nat.succ_pos N)).2.1
        (sigmaOddEq (N + 1) (Nat.succ_pos N)).2.2 := by
  rw [satisfiesEquation_sigmaOddEq_iff]
  intro hsat
  let v : Fin (2 * (N + 1) + 2) → OddCycleSemiring N := fun j ↦
    if _ : j.1 < 2 * (N + 1) + 1 then .atom (j.1 : ZMod (2 * N + 3))
    else .top
  have hv := hsat v
  have hedges : ∀ i : Fin (2 * (N + 1) + 1),
      v (oddCycleLift (N + 1) i) *
        v (oddCycleLift (N + 1) ⟨(i.1 + 1) % (2 * (N + 1) + 1), Nat.mod_lt _ (by omega)⟩) =
        .mid := fun i ↦ by
    have hi1 : i.1 < 2 * (N + 1) + 1 := i.2
    have hi2 : (i.1 + 1) % (2 * (N + 1) + 1) < 2 * (N + 1) + 1 := Nat.mod_lt _ (by omega)
    simp only [v, val_oddCycleLift, hi1, hi2, ↓reduceDIte]
    change OddCycleSemiring.mulOp (.atom _) (.atom _) = .mid
    dsimp [OddCycleSemiring.mulOp]
    by_cases hlt : i.1 + 1 < 2 * (N + 1) + 1
    · have hmod : (i.1 + 1) % (2 * (N + 1) + 1) = i.1 + 1 := Nat.mod_eq_of_lt hlt
      rw [hmod]
      have hcond : ((i.1 + 1 : ℕ) : ZMod (2 * N + 3)) = (i.1 : ZMod (2 * N + 3)) + 1 ∨
          (i.1 : ZMod (2 * N + 3)) = ((i.1 + 1 : ℕ) : ZMod (2 * N + 3)) + 1 :=
        Or.inl (by push_cast; rfl)
      simp only [hcond, ↓reduceIte]
    · have him : i.1 = 2 * (N + 1) := by omega
      have hmod : (i.1 + 1) % (2 * (N + 1) + 1) = 0 := by rw [him]; exact Nat.mod_self _
      rw [hmod, him]
      have hcyc_eq : ((2 * (N + 1) : ℕ) : ZMod (2 * N + 3)) + 1 = 0 := by
        have h23 : (2 * (N + 1) + 1 : ℕ) = 2 * N + 3 := by omega
        have hz : ((2 * N + 3 : ℕ) : ZMod (2 * N + 3)) = 0 := ZMod.natCast_self _
        rw [← h23, Nat.cast_add, Nat.cast_one] at hz
        exact hz
      have hcond : ((0 : ℕ) : ZMod (2 * N + 3)) = ((2 * (N + 1) : ℕ) : ZMod (2 * N + 3)) + 1 ∨
          ((2 * (N + 1) : ℕ) : ZMod (2 * N + 3)) = ((0 : ℕ) : ZMod (2 * N + 3)) + 1 :=
        Or.inl (by simpa using hcyc_eq.symm)
      simp only [hcond, ↓reduceIte]
  have hu_mid : ((oddCycleTerm (N + 1) (Nat.succ_pos N)).relabel
      (oddCycleLift (N + 1))).realize v = .mid := by
    rw [Term.realize_relabel, oddCycleTerm_def, AddIdempSemiring.realize_termListSum]
    refine AddIdempSemiring.natLE_antisymm
      (AddIdempSemiring.listSum_natLE_of_forall _ fun x hx ↦ ?_)
      (AddIdempSemiring.natLE_listSum_of_mem _ ?_)
    · rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
      rcases List.mem_map.mp ht with ⟨i, _, rfl⟩
      simp only [AddIdempSemiring.realize_mulTerm, Term.realize_var, Function.comp_apply]
      rw [hedges i]
    · exact List.mem_map.mpr
        ⟨_, List.mem_map.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩, by
          simp only [AddIdempSemiring.realize_mulTerm, Term.realize_var, Function.comp_apply]
          exact hedges ⟨0, by omega⟩⟩
  have hz_top : v (oddCycleLastVar (N + 1)) = .top := by simp [v]
  rw [hu_mid, hz_top, OddCycleSemiring.add_top] at hv
  cases hv

/-- Strict inclusion `varB (N + 1) < varB N` along the odd-cycle variety chain. -/
theorem varB_succ_lt_varB (N : ℕ) : varB (N + 1) < varB N := by
  rw [lt_iff_le_and_ne]
  refine ⟨varB_succ_le_varB N, fun heq ↦ ?_⟩
  have hmem : AddIdempSemiring.bundled (OddCycleSemiring N) ∈ (varB (N + 1) : AiClass) := by
    rw [congrArg (fun V : AiVariety ↦ (V : AiClass)) heq]
    exact bundled_oddCycleSemiring_mem_varB N
  rw [varB_def, coe_aiVarietyModels, mem_modelsFinEquations_iff] at hmem
  have hsat := hmem (sigmaOddEq (N + 1) (Nat.succ_pos N)) (by
    rw [sigmaB_def, Finset.mem_coe, Finset.mem_union]
    right; exact Finset.mem_image.mpr ⟨⟨N + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos N, le_rfl⟩⟩,
      Finset.mem_attach _ _, rfl⟩)
  exact not_satisfies_sigmaOddEq_succ_oddCycleSemiring N hsat

/-- Strict inclusion `aiVarietyOf TR6 < varB N` for every `N : ℕ`. -/
theorem aiVarietyOf_TR6_lt_varB (N : ℕ) : aiVarietyOf TR6 < varB N := by
  have hle : aiVarietyOf TR6 ≤ varB (N + 1) := by
    rw [← iInf_varB_eq_aiVarietyOf_TR6]
    exact iInf₂_le (N + 1) (Nat.succ_pos N)
  exact lt_of_le_of_lt hle (varB_succ_lt_varB N)

private lemma sigmaB_mono {M N : ℕ} (h : M ≤ N) : sigmaB M ⊆ sigmaB N := by
  intro e he
  rw [sigmaB_def, Finset.mem_union] at he ⊢
  rcases he with h0 | h1
  · exact Or.inl h0
  · right
    rcases Finset.mem_image.mp h1 with ⟨⟨n, hn⟩, _, rfl⟩
    rw [Finset.mem_Icc] at hn
    exact Finset.mem_image.mpr ⟨⟨n, Finset.mem_Icc.mpr ⟨hn.1, hn.2.trans h⟩⟩,
      Finset.mem_attach _ _, rfl⟩

private lemma exists_le_sigmaB_of_finset_subset (G : Finset addIdempSemiring.FinEquation)
    (hG : (G : Set addIdempSemiring.FinEquation) ⊆
      ⋃ (N : ℕ) (_ : 1 ≤ N), (sigmaB N : Set addIdempSemiring.FinEquation)) :
    ∃ N : ℕ, (G : Set addIdempSemiring.FinEquation) ⊆
      (sigmaB N : Set addIdempSemiring.FinEquation) := by
  classical
  induction G using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert a s _ ih =>
    have ha : a ∈ ⋃ (N : ℕ) (_ : 1 ≤ N), (sigmaB N : Set addIdempSemiring.FinEquation) :=
      hG (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
    have hs : (s : Set addIdempSemiring.FinEquation) ⊆
        ⋃ (N : ℕ) (_ : 1 ≤ N), (sigmaB N : Set addIdempSemiring.FinEquation) :=
      fun x hx ↦ hG (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx)))
    obtain ⟨N₁, hN₁⟩ := Set.mem_iUnion.mp ha
    obtain ⟨_, haN₁⟩ := Set.mem_iUnion.mp hN₁
    obtain ⟨N₂, hsN₂⟩ := ih hs
    refine ⟨max N₁ N₂, fun x hx ↦ ?_⟩
    rw [Finset.coe_insert, Set.mem_insert_iff] at hx
    rcases hx with rfl | hxs
    · exact Finset.coe_subset.mpr (sigmaB_mono (le_max_left _ _)) haN₁
    · exact Finset.coe_subset.mpr (sigmaB_mono (le_max_right _ _)) (hsN₂ hxs)

private lemma exists_derives_sigmaB_of_forall (F : Finset addIdempSemiring.FinEquation)
    (hder : ∀ e ∈ F,
      ∃ N : ℕ, Derives (sigmaB N : Set addIdempSemiring.FinEquation) e.2.1 e.2.2) :
    ∃ N₀ : ℕ, ∀ e ∈ F,
      Derives (sigmaB N₀ : Set addIdempSemiring.FinEquation) e.2.1 e.2.2 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨N₁, hN₁⟩ := hder a (Finset.mem_insert_self a s)
    obtain ⟨N₂, hN₂⟩ := ih (fun e he ↦ hder e (Finset.mem_insert_of_mem he))
    refine ⟨max N₁ N₂, fun e he ↦ ?_⟩
    rcases Finset.mem_insert.mp he with rfl | hes
    · exact hN₁.mono (Finset.coe_subset.mpr (sigmaB_mono (le_max_left _ _)))
    · exact (hN₂ e hes).mono (Finset.coe_subset.mpr (sigmaB_mono (le_max_right _ _)))

/-- The variety `aiVarietyOf TR6` generated by `TR6` is not finitely based. -/
theorem not_isFinitelyBasedClass_aiVarietyOf_TR6 :
    ¬ IsFinitelyBasedClass (aiVarietyOf TR6 : AiClass) := by
  rw [isFinitelyBasedClass_iff_exists_finset]
  rintro ⟨F, hF_eq⟩
  have hF_in : ∀ e ∈ F, e ∈ finEquationalTheory (aiVarietyOf TR6 : AiClass) := fun e he ↦ by
    rw [hF_eq]
    exact subset_finEquationalTheory_modelsFinEquations (F : Set addIdempSemiring.FinEquation)
      (Finset.mem_coe.mpr he)
  have hder_each : ∀ e ∈ F,
      ∃ N : ℕ, Derives (sigmaB N : Set addIdempSemiring.FinEquation) e.2.1 e.2.2 := by
    intro e he
    have hder : Derives (⋃ (N : ℕ) (_ : 1 ≤ N), (sigmaB N : Set addIdempSemiring.FinEquation))
        e.2.1 e.2.2 := by
      rw [derives_fin_iff_forall_modelsFinEquations_zero.{0}]
      intro B hB
      let VB : AiVariety := mkAiVariety (classHSP.{0, 0, 0} {B})
        (isEquationalVariety_classHSP {B})
      have hVB_le : VB ≤ ⨅ (N : ℕ) (_ : 1 ≤ N), varB N := by
        refine le_iInf fun N ↦ le_iInf fun hN ↦ ?_
        rw [AiVariety.le_iff, coe_mkAiVariety, varB_def, coe_aiVarietyModels]
        have hcl := isEquationalVariety_iff_closed.mp (varB N).isEquationalVariety
        rw [varB_def, coe_aiVarietyModels] at hcl
        refine (classHSP_subset_iff hcl.1 hcl.2.1 hcl.2.2).mpr (Set.singleton_subset_iff.mpr ?_)
        rw [mem_modelsFinEquations_iff]
        intro e' he'
        exact (mem_modelsFinEquations_iff.mp hB) e'
          (Set.mem_iUnion.mpr ⟨N, Set.mem_iUnion.mpr ⟨hN, he'⟩⟩)
      rw [iInf_varB_eq_aiVarietyOf_TR6] at hVB_le
      have hB_in : B ∈ (aiVarietyOf TR6 : AiClass) :=
        (AiVariety.le_iff.mp hVB_le) (by
          rw [coe_mkAiVariety]; exact subset_classHSP {B} (Set.mem_singleton B))
      exact hF_in e he B hB_in
    obtain ⟨G, hG_sub, hG_der⟩ := hder.exists_finset_subset
    obtain ⟨N, hGN⟩ := exists_le_sigmaB_of_finset_subset G hG_sub
    exact ⟨N, hG_der.mono hGN⟩
  obtain ⟨N₀, hN₀_der⟩ := exists_derives_sigmaB_of_forall F hder_each
  have hle_N₀ : varB N₀ ≤ aiVarietyOf TR6 := by
    rw [AiVariety.le_iff]
    intro B hB
    rw [hF_eq, mem_modelsFinEquations_iff]
    intro e he
    rw [varB_def, coe_aiVarietyModels] at hB
    exact (derives_fin_iff_forall_modelsFinEquations_zero.{0}.mp
      (hN₀_der e (Finset.mem_coe.mp he))) B hB
  exact (AiVariety.lt_iff.mp (aiVarietyOf_TR6_lt_varB N₀)).2 (AiVariety.le_iff.mp hle_N₀)

/-- The six-element semiring `TR6` is not finitely based. -/
theorem not_isFinitelyBased_TR6 : ¬ IsFinitelyBased addIdempSemiring TR6 := by
  rw [AddIdempSemiring.isFinitelyBased_iff_isFinitelyBasedClass_variety, ← coe_aiVarietyOf]
  exact not_isFinitelyBasedClass_aiVarietyOf_TR6

end OddCycleSemiring

end Papers.arxiv_2609_25843
