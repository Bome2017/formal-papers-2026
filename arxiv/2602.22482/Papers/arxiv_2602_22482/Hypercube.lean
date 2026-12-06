module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufeng Zhou, Hua Sun, "On the Computation
   Rate of All-Reduce", arXiv:2602.22482 (v1), https://arxiv.org/abs/2602.22482. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22482.Model
public import Papers.arxiv_2602_22482.TreesAndLP
public import Papers.arxiv_2602_22482.CutSetBound
public import Papers.arxiv_2602_22482.PipelinedAchievability
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Hypercube Network All-Reduce Computation Rate Bounds

Formalization of the $U$-dimensional uniform hypercube network $\mathcal{N}_H(\vec{\beta}_H)$
on $K = 2^U$ vertices, its cut-set upper bound $\overline{R} \le U$, the $2^U \times U!$
coordinate-permutation rooted MAC-BC trees $\mathcal{N}_{T_{MB}}^\pi(\vec{\beta}_{T_{MB}}^\pi, r)$,
the exact edge-multiplicity count $2(2^U - 1)(U - 1)!$ (along with the 3-dimensional cube
example $4 + 8 + 16 = 28$), the tight linear programming lower bound
$\underline{R} = \frac{2^{U-1}}{2^U - 1} U$, and Theorem 7
($\frac{2^{U-1}}{2^U - 1} U \le R^* \le U$).

## Main declarations

- `Papers.arxiv_2602_22482.flipBit`,
  `Papers.arxiv_2602_22482.uniformHypercubeNetwork`,
  `Papers.arxiv_2602_22482.totalBw_uniformHypercubeNetwork`,
  `Papers.arxiv_2602_22482.cutSetBound_uniformHypercubeNetwork_le`: single-coordinate bit-flip
  operator, uniform hypercube network on `Fin U → Bool`, total bandwidth $2^U U$, and singleton
  cut-set upper bound $\overline{R} \le U$.
- `Papers.arxiv_2602_22482.hypercubeMACBC`,
  `Papers.arxiv_2602_22482.hypercubeMACBC_bw_flipBit`,
  `Papers.arxiv_2602_22482.hypercubeMACBC_bw_of_not_flipBit`: coordinate-permutation rooted
  MAC-BC trees and their exact directed link incidence characterization.
- `Papers.arxiv_2602_22482.hypercubeMACBC_edge_count`,
  `Papers.arxiv_2602_22482.hypercube_dim3_edge_count`: exact multiplicity
  $2(2^U - 1)(U - 1)!$ of every hypercube link across all $2^U \times U!$ trees, and the
  3-dimensional cube example $(0,0,0) \to (0,0,1)$ with case counts $4 + 8 + 16 = 28$.
- `Papers.arxiv_2602_22482.lpLowerBound_uniformHypercubeNetwork`,
  `Papers.arxiv_2602_22482.uniformHypercubeNetwork_rate_bounds`: tight LP lower bound
  $\underline{R} = \frac{2^{U-1}}{2^U - 1} U$ and Theorem 7 rate bounds
  $\frac{2^{U-1}}{2^U - 1} U \le R^* \le U$.

## Source correspondence

Corresponds to Section 3.4.3 (`Uniform Hypercubes`, Eq. (42) at `main.tex:833`, Theorem 7 at
`main.tex:839`, and Example 1 at `main.tex:943`) of `arXiv:2602.22482v1`.

## Formalization Notes

None.
-/

public section

open scoped Nat
open Finset BigOperators

namespace Papers.arxiv_2602_22482

/-! ### 1. Uniform Hypercube Network and Cut-Set Bound -/

section HypercubeNetwork

/-- Flip the `u`-th Boolean coordinate of `x : Fin U → Bool`. -/
@[expose] def flipBit {U : ℕ} (x : Fin U → Bool) (u : Fin U) : Fin U → Bool :=
  Function.update x u (!(x u))

/-- Definitional unfolding of `flipBit`. -/
lemma flipBit_def {U : ℕ} (x : Fin U → Bool) (u : Fin U) :
    flipBit x u = Function.update x u (!(x u)) := rfl

/-- Evaluating `flipBit x u` at coordinate `u` negates `x u`. -/
@[simp, grind =]
lemma flipBit_apply_self {U : ℕ} (x : Fin U → Bool) (u : Fin U) :
    flipBit x u u = !(x u) := by
  rw [flipBit_def]
  exact Function.update_self u (!(x u)) x

/-- Evaluating `flipBit x u` at any coordinate `v ≠ u` leaves `x v` unchanged. -/
@[simp, grind =]
lemma flipBit_apply_ne {U : ℕ} (x : Fin U → Bool) {u v : Fin U} (h : v ≠ u) :
    flipBit x u v = x v := by
  rw [flipBit_def]
  exact Function.update_of_ne h (!(x u)) x

/-- Flipping the same coordinate `u` twice recovers `x`. -/
@[simp]
lemma flipBit_flipBit {U : ℕ} (x : Fin U → Bool) (u : Fin U) :
    flipBit (flipBit x u) u = x := by
  ext v
  by_cases hv : v = u <;> simp [hv]

/-- Flipping a coordinate always produces a distinct vertex. -/
lemma flipBit_ne_self {U : ℕ} (x : Fin U → Bool) (u : Fin U) : flipBit x u ≠ x := by
  intro h
  have h0 := congrFun h u
  rw [flipBit_apply_self] at h0
  exact Bool.not_ne_self (x u) h0

/-- For a fixed vertex `x`, `flipBit x` is injective in the flipped coordinate `u`. -/
lemma flipBit_injective {U : ℕ} (x : Fin U → Bool) : Function.Injective (flipBit x) := by
  intro u₁ u₂ h
  by_contra hne
  have h0 := congrFun h u₁
  rw [flipBit_apply_self, flipBit_apply_ne x (u := u₂) (v := u₁) hne] at h0
  exact Bool.not_ne_self (x u₁) h0

/-- Symmetry of adjacency via `flipBit`: `y = flipBit x u` iff `x = flipBit y u`. -/
lemma eq_flipBit_comm {U : ℕ} (x y : Fin U → Bool) (u : Fin U) :
    y = flipBit x u ↔ x = flipBit y u := by
  constructor <;> rintro rfl <;> simp

/-- Uniform `U`-dimensional hypercube network $\mathcal{N}_H(\vec{\beta}_H)$ on `Fin U → Bool`,
with unit-bandwidth directed links between vertices differing in exactly one bit. -/
@[expose] def uniformHypercubeNetwork (U : ℕ) : Network (Fin U → Bool) where
  bw x y := if ∃ u : Fin U, y = flipBit x u then 1 else 0
  loopless x := by
    split_ifs with h
    · obtain ⟨u, hu⟩ := h
      exact absurd hu.symm (flipBit_ne_self x u)
    · rfl

/-- Definitional unfolding of `(uniformHypercubeNetwork U).bw`. -/
@[simp, grind =]
lemma uniformHypercubeNetwork_bw (U : ℕ) (x y : Fin U → Bool) :
    (uniformHypercubeNetwork U).bw x y = if ∃ u : Fin U, y = flipBit x u then 1 else 0 := rfl

/-- Adjacent vertices `x` and `flipBit x u` have unit bandwidth in `uniformHypercubeNetwork U`. -/
lemma uniformHypercubeNetwork_bw_flipBit (U : ℕ) (x : Fin U → Bool) (u : Fin U) :
    (uniformHypercubeNetwork U).bw x (flipBit x u) = 1 := by
  simp

/-- Characterization of unit-bandwidth links in `uniformHypercubeNetwork U`. -/
lemma uniformHypercubeNetwork_bw_eq_one_iff (U : ℕ) (x y : Fin U → Bool) :
    (uniformHypercubeNetwork U).bw x y = 1 ↔ ∃ u : Fin U, y = flipBit x u := by
  rw [uniformHypercubeNetwork_bw]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

/-- Characterization of zero-bandwidth links in `uniformHypercubeNetwork U`. -/
lemma uniformHypercubeNetwork_bw_eq_zero_iff (U : ℕ) (x y : Fin U → Bool) :
    (uniformHypercubeNetwork U).bw x y = 0 ↔ ¬ ∃ u : Fin U, y = flipBit x u := by
  rw [uniformHypercubeNetwork_bw]
  split_ifs with h
  · exact iff_of_false (by decide) (not_not.mpr h)
  · exact iff_of_true rfl h

private lemma row_sum_uniformHypercubeNetwork (U : ℕ) (x : Fin U → Bool) :
    (∑ y : Fin U → Bool, (uniformHypercubeNetwork U).bw x y) = U := by
  have hcongr :
      (∑ y : Fin U → Bool, (uniformHypercubeNetwork U).bw x y) =
      ∑ y : Fin U → Bool, if y ∈ Finset.univ.image (flipBit x) then 1 else 0 := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [Finset.mem_image, eq_comm]
  rw [hcongr, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_image_of_injective _ (flipBit_injective x), Finset.card_univ, Fintype.card_fin]

/-- Total link bandwidth of the uniform `U`-dimensional hypercube network is `2 ^ U * U`. -/
theorem totalBw_uniformHypercubeNetwork (U : ℕ) :
    (uniformHypercubeNetwork U).totalBw = 2 ^ U * U := by
  rw [Network.totalBw_def]
  simp_rw [row_sum_uniformHypercubeNetwork]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    smul_eq_mul]

/-- Cut-set upper bound $\overline{R} \le U$ for the uniform `U`-dimensional hypercube network
with `U ≥ 1`, obtained by isolating the all-false vertex `{fun _ ↦ false}`. -/
theorem cutSetBound_uniformHypercubeNetwork_le (U : ℕ) (hU : 1 ≤ U)
    (hK : 2 ≤ Fintype.card (Fin U → Bool) := by
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact Nat.le_self_pow (by omega) 2) :
    cutSetBound (uniformHypercubeNetwork U) hK ≤ (U : ℝ) := by
  let x₀ : Fin U → Bool := fun _ ↦ false
  have hne : ({x₀} : Finset (Fin U → Bool)).Nonempty := Finset.singleton_nonempty x₀
  have hnu : ({x₀} : Finset (Fin U → Bool)) ≠ Finset.univ := by
    intro huniv
    have hmem : flipBit x₀ ⟨0, hU⟩ ∈ ({x₀} : Finset (Fin U → Bool)) :=
      huniv ▸ Finset.mem_univ _
    rw [Finset.mem_singleton] at hmem
    exact flipBit_ne_self x₀ ⟨0, hU⟩ hmem
  refine (cutSetBound_le_cutCapacity (uniformHypercubeNetwork U) hK hne hnu).trans ?_
  rw [cutCapacity_def, Finset.sum_singleton]
  have hsdiff : Finset.univ \ ({x₀} : Finset (Fin U → Bool)) = Finset.univ.erase x₀ := by
    ext y
    simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
  have htotal := Finset.add_sum_erase Finset.univ
    (fun j ↦ (uniformHypercubeNetwork U).bw x₀ j) (Finset.mem_univ x₀)
  rw [(uniformHypercubeNetwork U).loopless x₀, zero_add,
    row_sum_uniformHypercubeNetwork] at htotal
  rw [hsdiff, htotal]

end HypercubeNetwork

/-! ### 2. Coordinate-Permutation Rooted MAC-BC Trees -/

section HypercubeTrees

/-- Coordinate indices `d : Fin U` where `x (π d)` differs from `r (π d)`. -/
@[expose] def hypercubeDiffSet {U : ℕ} (r x : Fin U → Bool) (π : Equiv.Perm (Fin U)) :
    Finset (Fin U) :=
  Finset.univ.filter fun d : Fin U ↦ x (π d) ≠ r (π d)

private lemma mem_hypercubeDiffSet {U : ℕ} (r x : Fin U → Bool) (π : Equiv.Perm (Fin U))
    (d : Fin U) :
    d ∈ hypercubeDiffSet r x π ↔ x (π d) ≠ r (π d) := by
  simp [hypercubeDiffSet]

private lemma hypercubeDiffSet_nonempty_iff {U : ℕ} (r x : Fin U → Bool)
    (π : Equiv.Perm (Fin U)) :
    (hypercubeDiffSet r x π).Nonempty ↔ x ≠ r := by
  constructor
  · rintro ⟨d, hd⟩ hxr
    rw [mem_hypercubeDiffSet, hxr] at hd
    exact hd rfl
  · intro hxr
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    apply hxr
    ext u
    have hmem : π.symm u ∉ hypercubeDiffSet r x π := by
      rw [hempty]
      exact Finset.notMem_empty _
    rw [mem_hypercubeDiffSet, Equiv.apply_symm_apply, not_not] at hmem
    exact hmem

private lemma hypercubeDiffSet_self {U : ℕ} (r : Fin U → Bool) (π : Equiv.Perm (Fin U)) :
    hypercubeDiffSet r r π = ∅ := by
  ext d
  simp [hypercubeDiffSet]

/-- Parent map on `Fin U → Bool` sending `x ≠ r` to `flipBit x (π dMax)` where `dMax` is the
largest coordinate index `d` with `x (π d) ≠ r (π d)`, and fixing `r`. -/
@[expose] def hypercubeParent {U : ℕ} (r : Fin U → Bool) (π : Equiv.Perm (Fin U))
    (x : Fin U → Bool) : Fin U → Bool :=
  if h : (hypercubeDiffSet r x π).Nonempty then
    flipBit x (π ((hypercubeDiffSet r x π).max' h))
  else
    x

private lemma hypercubeParent_root {U : ℕ} (r : Fin U → Bool) (π : Equiv.Perm (Fin U)) :
    hypercubeParent r π r = r := by
  rw [hypercubeParent, dite_eq_right]
  intro h
  simp [hypercubeDiffSet_self] at h

private lemma hypercubeParent_of_ne {U : ℕ} (r : Fin U → Bool) (π : Equiv.Perm (Fin U))
    {x : Fin U → Bool} (hx : x ≠ r) :
    ∃ h : (hypercubeDiffSet r x π).Nonempty,
      hypercubeParent r π x = flipBit x (π ((hypercubeDiffSet r x π).max' h)) := by
  have h : (hypercubeDiffSet r x π).Nonempty := (hypercubeDiffSet_nonempty_iff r x π).mpr hx
  exact ⟨h, by rw [hypercubeParent, dite_eq_left h]⟩

private lemma hypercubeDiffSet_hypercubeParent {U : ℕ} (r x : Fin U → Bool)
    (π : Equiv.Perm (Fin U)) (h : (hypercubeDiffSet r x π).Nonempty) :
    hypercubeDiffSet r (hypercubeParent r π x) π =
      (hypercubeDiffSet r x π).erase ((hypercubeDiffSet r x π).max' h) := by
  set dMax := (hypercubeDiffSet r x π).max' h
  have hpar : hypercubeParent r π x = flipBit x (π dMax) := by
    rw [hypercubeParent, dite_eq_left h]
  rw [hpar]
  ext d
  rw [mem_hypercubeDiffSet, Finset.mem_erase, mem_hypercubeDiffSet]
  by_cases hd : d = dMax
  · rw [hd]
    have hmem : dMax ∈ hypercubeDiffSet r x π := Finset.max'_mem (hypercubeDiffSet r x π) h
    rw [mem_hypercubeDiffSet] at hmem
    have hflip : flipBit x (π dMax) (π dMax) = r (π dMax) := by
      rw [flipBit_apply_self]
      cases hx : x (π dMax) <;> cases hr : r (π dMax) <;> simp_all
    rw [hflip]
    simp [hmem]
  · have hpi : π d ≠ π dMax := π.injective.ne hd
    rw [flipBit_apply_ne x hpi]
    exact ⟨fun hne ↦ ⟨hd, hne⟩, fun ⟨_, hne⟩ ↦ hne⟩

private lemma hypercubeParent_reaches_root {U : ℕ} (r : Fin U → Bool) (π : Equiv.Perm (Fin U))
    (x : Fin U → Bool) :
    ∃ k : ℕ, (hypercubeParent r π)^[k] x = r := by
  suffices h : ∀ (n : ℕ) (x : Fin U → Bool),
      (hypercubeDiffSet r x π).card = n → ∃ k : ℕ, (hypercubeParent r π)^[k] x = r from
    h _ x rfl
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty, hypercubeDiffSet_nonempty_iff,
      not_not] at hx
    exact ⟨0, hx⟩
  | succ n ih =>
    intro x hx
    have hne : (hypercubeDiffSet r x π).Nonempty := Finset.card_pos.mp (by omega)
    have hcard : (hypercubeDiffSet r (hypercubeParent r π x) π).card = n := by
      rw [hypercubeDiffSet_hypercubeParent r x π hne,
        Finset.card_erase_of_mem (Finset.max'_mem (hypercubeDiffSet r x π) hne), hx]
      omega
    obtain ⟨k, hk⟩ := ih (hypercubeParent r π x) hcard
    exact ⟨k + 1, by rw [Function.iterate_succ_apply, hk]⟩

/-- Coordinate-permutation rooted MAC-BC tree
$\mathcal{N}_{T_{MB}}^\pi(\vec{\beta}_{T_{MB}}^\pi, r)$ on `Fin U → Bool`: for `x ≠ r`, the parent
of `x` flips coordinate `π dMax`, where `dMax` is the largest index `d : Fin U` with
`x (π d) ≠ r (π d)`. -/
@[expose] def hypercubeMACBC {U : ℕ} (r : Fin U → Bool) (π : Equiv.Perm (Fin U)) :
    RootedMACBC (Fin U → Bool) where
  macTree :=
    { root := r
      parent := hypercubeParent r π
      parent_root := by exact hypercubeParent_root r π
      reaches_root := by exact hypercubeParent_reaches_root r π }
  bcTree :=
    { root := r
      parent := hypercubeParent r π
      parent_root := by exact hypercubeParent_root r π
      reaches_root := by exact hypercubeParent_reaches_root r π }
  same_root := rfl

/-- The root of `hypercubeMACBC r π` is `r`. -/
@[simp]
lemma hypercubeMACBC_root {U : ℕ} (r : Fin U → Bool) (π : Equiv.Perm (Fin U)) :
    (hypercubeMACBC r π).root = r := rfl

private lemma macTree_bw_flipBit {U : ℕ} (r : Fin U → Bool) (π : Equiv.Perm (Fin U))
    (x : Fin U → Bool) (u : Fin U) :
    (hypercubeMACBC r π).macTree.toNetwork.bw x (flipBit x u) =
      if x u ≠ r u ∧ ∀ d' : Fin U, π.symm u < d' → r (π d') = x (π d') then 1 else 0 := by
  rw [RootedMACTree.toNetwork_bw]
  have hroot : (hypercubeMACBC r π).macTree.root = r := rfl
  have hpar : (hypercubeMACBC r π).macTree.parent x = hypercubeParent r π x := rfl
  rw [hroot, hpar]
  by_cases hcond : x u ≠ r u ∧ ∀ d' : Fin U, π.symm u < d' → r (π d') = x (π d')
  · rw [ite_eq_left hcond]
    have hmem : π.symm u ∈ hypercubeDiffSet r x π := by
      rw [mem_hypercubeDiffSet, Equiv.apply_symm_apply]
      exact hcond.1
    have hne : (hypercubeDiffSet r x π).Nonempty := ⟨π.symm u, hmem⟩
    have hmax : (hypercubeDiffSet r x π).max' hne = π.symm u := by
      rw [Finset.max'_eq_iff]
      refine ⟨hmem, fun d' hd' ↦ ?_⟩
      by_contra hlt
      rw [not_le] at hlt
      rw [mem_hypercubeDiffSet] at hd'
      exact hd' (hcond.2 d' hlt).symm
    have hxr : x ≠ r := (hypercubeDiffSet_nonempty_iff r x π).mp hne
    have hpar_eq : hypercubeParent r π x = flipBit x u := by
      rw [hypercubeParent, dite_eq_left hne, hmax, Equiv.apply_symm_apply]
    exact ite_eq_left ⟨hxr, hpar_eq.symm⟩
  · rw [ite_eq_right hcond]
    split_ifs with hbw
    · exfalso
      obtain ⟨hne, hpar_eq⟩ := hypercubeParent_of_ne r π hbw.1
      have hflip : flipBit x u = flipBit x (π ((hypercubeDiffSet r x π).max' hne)) :=
        hbw.2.trans hpar_eq
      have hu_eq : π.symm u = (hypercubeDiffSet r x π).max' hne := by
        rw [Equiv.symm_apply_eq]
        exact flipBit_injective x hflip
      apply hcond
      refine ⟨?_, fun d' hd' ↦ ?_⟩
      · have hmem := Finset.max'_mem (hypercubeDiffSet r x π) hne
        rw [← hu_eq, mem_hypercubeDiffSet, Equiv.apply_symm_apply] at hmem
        exact hmem
      · rw [hu_eq] at hd'
        by_contra hneq
        have hle : d' ≤ (hypercubeDiffSet r x π).max' hne :=
          Finset.le_max' (hypercubeDiffSet r x π) d'
            ((mem_hypercubeDiffSet r x π d').mpr (Ne.symm hneq))
        exact (not_le.mpr hd') hle
    · rfl

private lemma bcTree_bw_flipBit {U : ℕ} (r : Fin U → Bool) (π : Equiv.Perm (Fin U))
    (x : Fin U → Bool) (u : Fin U) :
    (hypercubeMACBC r π).bcTree.toNetwork.bw x (flipBit x u) =
      if x u = r u ∧ ∀ d' : Fin U, π.symm u < d' → r (π d') = x (π d') then 1 else 0 := by
  have hrev :
      (hypercubeMACBC r π).bcTree.toNetwork.bw x (flipBit x u) =
      (hypercubeMACBC r π).macTree.toNetwork.bw (flipBit x u) (flipBit (flipBit x u) u) := by
    rw [RootedBCTree.toNetwork_bw_eq_toMACTree, flipBit_flipBit]
    rfl
  rw [hrev, macTree_bw_flipBit]
  have hbit : (flipBit x u u ≠ r u) ↔ (x u = r u) := by
    rw [flipBit_apply_self]
    cases hx : x u <;> cases hr : r u <;> simp
  have hall :
      (∀ d' : Fin U, π.symm u < d' → r (π d') = flipBit x u (π d')) ↔
      (∀ d' : Fin U, π.symm u < d' → r (π d') = x (π d')) := by
    refine forall₂_congr fun d' hd' ↦ ?_
    have hne : π d' ≠ u := fun heq ↦ by
      have hsymm : d' = π.symm u := (Equiv.eq_symm_apply π).mpr heq
      rw [hsymm] at hd'
      exact lt_irrefl _ hd'
    rw [flipBit_apply_ne x hne]
  simp only [hbit, hall]

/-- Exact link incidence formula for `hypercubeMACBC r π` along any hypercube edge
`x → flipBit x u`: the directed link is present (with bandwidth `1`) iff `r` agrees with `x` on
all coordinates `π d'` with `π.symm u < d'`. -/
@[simp]
theorem hypercubeMACBC_bw_flipBit {U : ℕ} (r : Fin U → Bool) (π : Equiv.Perm (Fin U))
    (x : Fin U → Bool) (u : Fin U) :
    (hypercubeMACBC r π).toNetwork.bw x (flipBit x u) =
      if ∀ d' : Fin U, π.symm u < d' → r (π d') = x (π d') then 1 else 0 := by
  rw [RootedMACBC.toNetwork_bw, macTree_bw_flipBit, bcTree_bw_flipBit]
  by_cases hP : ∀ d' : Fin U, π.symm u < d' → r (π d') = x (π d')
  · by_cases hxu : x u = r u
    · rw [ite_eq_right (fun h : x u ≠ r u ∧ _ ↦ h.1 hxu), ite_eq_left ⟨hxu, hP⟩, ite_eq_left hP]
    · rw [ite_eq_left ⟨hxu, hP⟩, ite_eq_right (fun h : x u = r u ∧ _ ↦ hxu h.1), ite_eq_left hP]
  · simp [hP]

/-- Non-hypercube pairs `(x, y)` always have zero bandwidth in `hypercubeMACBC r π`. -/
theorem hypercubeMACBC_bw_of_not_flipBit {U : ℕ} (r : Fin U → Bool) (π : Equiv.Perm (Fin U))
    {x y : Fin U → Bool} (h : ¬ ∃ u : Fin U, y = flipBit x u) :
    (hypercubeMACBC r π).toNetwork.bw x y = 0 := by
  rw [RootedMACBC.toNetwork_bw]
  have hmac : (hypercubeMACBC r π).macTree.toNetwork.bw x y = 0 := by
    rw [RootedMACTree.toNetwork_bw_eq_zero_iff]
    change x = r ∨ y ≠ hypercubeParent r π x
    by_cases hxr : x = r
    · exact Or.inl hxr
    · right
      intro hy
      obtain ⟨hne, hpar⟩ := hypercubeParent_of_ne r π hxr
      exact h ⟨π ((hypercubeDiffSet r x π).max' hne), hy.trans hpar⟩
  have hbc : (hypercubeMACBC r π).bcTree.toNetwork.bw x y = 0 := by
    rw [RootedBCTree.toNetwork_bw_eq_zero_iff]
    change y = r ∨ x ≠ hypercubeParent r π y
    by_cases hyr : y = r
    · exact Or.inl hyr
    · right
      intro hx
      obtain ⟨hne, hpar⟩ := hypercubeParent_of_ne r π hyr
      exact h ⟨π ((hypercubeDiffSet r y π).max' hne), (eq_flipBit_comm y x _).mp (hx.trans hpar)⟩
  rw [hmac, hbc]

end HypercubeTrees

/-! ### 3. Exact Edge-Multiplicity Counting and 3-Cube Example -/

section EdgeCounting

private def rootSliceEquiv {U : ℕ} (x : Fin U → Bool) (π : Equiv.Perm (Fin U)) (d : Fin U) :
    {r : Fin U → Bool // ∀ d' : Fin U, d < d' → r (π d') = x (π d')} ≃
      (Fin (d.val + 1) → Bool) where
  toFun r k := r.1 (π ⟨k.val, Nat.lt_of_lt_of_le k.isLt d.isLt⟩)
  invFun f :=
    ⟨fun v ↦ if hk : (π.symm v).val < d.val + 1 then f ⟨(π.symm v).val, hk⟩ else x v,
      fun d' hd' ↦ by
        have hnot : ¬ (π.symm (π d')).val < d.val + 1 := by
          rw [Equiv.symm_apply_apply]
          exact not_lt.mpr hd'
        exact dite_eq_right hnot⟩
  left_inv r := by
    ext v
    dsimp only
    split_ifs with hk
    · have hidx : (⟨(π.symm v).val, Nat.lt_of_lt_of_le hk d.isLt⟩ : Fin U) = π.symm v :=
        Fin.ext rfl
      rw [hidx, Equiv.apply_symm_apply]
    · have hlt : d < π.symm v := not_lt.mp hk
      have hr := (r.2 (π.symm v) hlt).symm
      rw [Equiv.apply_symm_apply] at hr
      exact hr
  right_inv f := by
    ext k
    dsimp only
    have hk : (π.symm (π ⟨k.val, Nat.lt_of_lt_of_le k.isLt d.isLt⟩)).val < d.val + 1 := by
      rw [Equiv.symm_apply_apply]
      exact k.isLt
    rw [dite_eq_left hk]
    congr 1
    ext
    simp

private lemma card_rootSlice {U : ℕ} (x : Fin U → Bool) (π : Equiv.Perm (Fin U)) (d : Fin U) :
    Fintype.card {r : Fin U → Bool // ∀ d' : Fin U, d < d' → r (π d') = x (π d')} =
      2 ^ (d.val + 1) := by
  rw [Fintype.card_congr (rootSliceEquiv x π d), Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

private def permSymmEqEquiv {U : ℕ} (u d : Fin U) :
    {π : Equiv.Perm (Fin U) // π.symm u = d} ≃ Equiv.Perm (Fin (U - 1)) :=
  match U with
  | 0 => Fin.elim0 u
  | m + 1 =>
    { toFun := fun ⟨π, _⟩ ↦
        (Equiv.Perm.decomposeFin ((Equiv.swap 0 d).trans (π.trans (Equiv.swap 0 u)))).2
      invFun := fun e ↦
        let τ := Equiv.Perm.decomposeFin.symm (0, e)
        ⟨(Equiv.swap 0 d).trans (τ.trans (Equiv.swap 0 u)), by
          rw [Equiv.symm_apply_eq]
          simp [τ]⟩
      left_inv := fun ⟨π, hπ⟩ ↦ by
        ext k
        let τ := (Equiv.swap 0 d).trans (π.trans (Equiv.swap 0 u))
        have hτ0 : τ 0 = 0 := by
          dsimp [τ]
          rw [Equiv.swap_apply_left, (Equiv.symm_apply_eq π).mp hπ, Equiv.swap_apply_right]
        have hp0 : (Equiv.Perm.decomposeFin τ).1 = 0 := by
          have h1 : Equiv.Perm.decomposeFin.symm
              ((Equiv.Perm.decomposeFin τ).1, (Equiv.Perm.decomposeFin τ).2) 0 =
              (Equiv.Perm.decomposeFin τ).1 :=
            Equiv.Perm.decomposeFin_symm_apply_zero _ _
          have h2 : Equiv.Perm.decomposeFin.symm
              ((Equiv.Perm.decomposeFin τ).1, (Equiv.Perm.decomposeFin τ).2) = τ :=
            Equiv.Perm.decomposeFin.symm_apply_apply τ
          rw [h2, hτ0] at h1
          exact h1.symm
        have hdec : Equiv.Perm.decomposeFin.symm (0, (Equiv.Perm.decomposeFin τ).2) = τ := by
          rw [← hp0]
          exact Equiv.Perm.decomposeFin.symm_apply_apply τ
        dsimp only
        simp only [Equiv.trans_apply]
        rw [hdec]
        simp [τ]
      right_inv := fun e ↦ by
        let τ := Equiv.Perm.decomposeFin.symm (0, e)
        have hconj :
            (Equiv.swap 0 d).trans
              (((Equiv.swap 0 d).trans (τ.trans (Equiv.swap 0 u))).trans (Equiv.swap 0 u)) =
            τ := by
          ext k
          simp
        dsimp only
        rw [hconj]
        simp [τ] }

private lemma card_permSymmEq {U : ℕ} (u d : Fin U) :
    Fintype.card {π : Equiv.Perm (Fin U) // π.symm u = d} = (U - 1)! := by
  rw [Fintype.card_congr (permSymmEqEquiv u d), Fintype.card_perm, Fintype.card_fin]

private lemma hypercubeMACBC_edge_count_fiber {U : ℕ} (x : Fin U → Bool) (u d : Fin U) :
    (∑ p ∈ Finset.univ.filter
        (fun p : (Fin U → Bool) × Equiv.Perm (Fin U) ↦ p.2.symm u = d),
      (hypercubeMACBC p.1 p.2).toNetwork.bw x (flipBit x u)) =
      (U - 1)! * 2 ^ (d.val + 1) := by
  classical
  have hfilt :
      (∑ p ∈ Finset.univ.filter
          (fun p : (Fin U → Bool) × Equiv.Perm (Fin U) ↦ p.2.symm u = d),
        (hypercubeMACBC p.1 p.2).toNetwork.bw x (flipBit x u)) =
      ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin U) ↦ π.symm u = d),
        ∑ r : Fin U → Bool, (hypercubeMACBC r π).toNetwork.bw x (flipBit x u) := by
    simp_rw [Finset.sum_filter, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    by_cases hπ : π.symm u = d <;> simp [hπ]
  rw [hfilt]
  have hinner : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin U) ↦ π.symm u = d),
      (∑ r : Fin U → Bool, (hypercubeMACBC r π).toNetwork.bw x (flipBit x u)) =
      2 ^ (d.val + 1) := by
    intro π hπ
    rw [Finset.mem_filter] at hπ
    have hcongr :
        (∑ r : Fin U → Bool, (hypercubeMACBC r π).toNetwork.bw x (flipBit x u)) =
        ∑ r : Fin U → Bool,
          if (∀ d' : Fin U, d < d' → r (π d') = x (π d')) then 1 else 0 := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hypercubeMACBC_bw_flipBit, hπ.2]
    rw [hcongr, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one,
      ← Fintype.card_subtype, card_rootSlice x π d]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, ← Fintype.card_subtype,
    card_permSymmEq u d]

private lemma geomSum_two_eq (U : ℕ) : (∑ d : Fin U, 2 ^ d.val) = 2 ^ U - 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ 2 ^ i), Nat.geomSum_eq (by decide) U]
  simp

/-- Exact edge-multiplicity counting theorem: every directed link `x → flipBit x u` of the
`U`-dimensional hypercube appears with unit bandwidth in exactly `2 * (2 ^ U - 1) * (U - 1)!`
trees among the `2 ^ U * U!` coordinate-permutation rooted MAC-BC trees. -/
theorem hypercubeMACBC_edge_count {U : ℕ} (x : Fin U → Bool) (u : Fin U) :
    (∑ p : (Fin U → Bool) × Equiv.Perm (Fin U),
      (hypercubeMACBC p.1 p.2).toNetwork.bw x (flipBit x u)) =
      2 * (2 ^ U - 1) * (U - 1)! := by
  classical
  have hpart :
      (∑ p : (Fin U → Bool) × Equiv.Perm (Fin U),
        (hypercubeMACBC p.1 p.2).toNetwork.bw x (flipBit x u)) =
      ∑ d : Fin U, ∑ p ∈ Finset.univ.filter
        (fun p : (Fin U → Bool) × Equiv.Perm (Fin U) ↦ p.2.symm u = d),
        (hypercubeMACBC p.1 p.2).toNetwork.bw x (flipBit x u) :=
    (Finset.sum_fiberwise Finset.univ
      (fun p : (Fin U → Bool) × Equiv.Perm (Fin U) ↦ p.2.symm u)
      (fun p : (Fin U → Bool) × Equiv.Perm (Fin U) ↦
        (hypercubeMACBC p.1 p.2).toNetwork.bw x (flipBit x u))).symm
  rw [hpart]
  simp_rw [hypercubeMACBC_edge_count_fiber x u]
  have hpow : ∀ d : Fin U, (U - 1)! * 2 ^ (d.val + 1) = (2 * (U - 1)!) * 2 ^ d.val := by
    intro d
    rw [pow_succ']
    ring
  simp_rw [hpow, ← Finset.mul_sum, geomSum_two_eq U]
  ring

/-- Example 1 (case breakdown by `d = π.symm u₂`): in the 3-dimensional hypercube (`U = 3`), the
link `(0,0,0) → (0,0,1)` appears `4` times when `π.symm u₂ = 0`, `8` times when `π.symm u₂ = 1`,
and `16` times when `π.symm u₂ = 2`. -/
theorem hypercube_dim3_edge_count_case (d : Fin 3) :
    (∑ p ∈ Finset.univ.filter
        (fun p : (Fin 3 → Bool) × Equiv.Perm (Fin 3) ↦ p.2.symm ⟨2, by decide⟩ = d),
      (hypercubeMACBC p.1 p.2).toNetwork.bw
        (fun _ ↦ false) (flipBit (fun _ ↦ false) ⟨2, by decide⟩)) =
      if d = 0 then 4 else if d = 1 then 8 else 16 := by
  rw [hypercubeMACBC_edge_count_fiber]
  fin_cases d <;> simp

/-- Example 1, Case 1 (`π₁ = 3`, i.e. `π.symm u₂ = 0`): the link `(0,0,0) → (0,0,1)` appears `4`
times. -/
theorem hypercube_dim3_edge_count_case0 :
    (∑ p ∈ Finset.univ.filter
        (fun p : (Fin 3 → Bool) × Equiv.Perm (Fin 3) ↦ p.2.symm ⟨2, by decide⟩ = 0),
      (hypercubeMACBC p.1 p.2).toNetwork.bw
        (fun _ ↦ false) (flipBit (fun _ ↦ false) ⟨2, by decide⟩)) = 4 := by
  simpa using hypercube_dim3_edge_count_case 0

/-- Example 1, Case 2 (`π₂ = 3`, i.e. `π.symm u₂ = 1`): the link `(0,0,0) → (0,0,1)` appears `8`
times. -/
theorem hypercube_dim3_edge_count_case1 :
    (∑ p ∈ Finset.univ.filter
        (fun p : (Fin 3 → Bool) × Equiv.Perm (Fin 3) ↦ p.2.symm ⟨2, by decide⟩ = 1),
      (hypercubeMACBC p.1 p.2).toNetwork.bw
        (fun _ ↦ false) (flipBit (fun _ ↦ false) ⟨2, by decide⟩)) = 8 := by
  simpa using hypercube_dim3_edge_count_case 1

/-- Example 1, Case 3 (`π₃ = 3`, i.e. `π.symm u₂ = 2`): the link `(0,0,0) → (0,0,1)` appears `16`
times. -/
theorem hypercube_dim3_edge_count_case2 :
    (∑ p ∈ Finset.univ.filter
        (fun p : (Fin 3 → Bool) × Equiv.Perm (Fin 3) ↦ p.2.symm ⟨2, by decide⟩ = 2),
      (hypercubeMACBC p.1 p.2).toNetwork.bw
        (fun _ ↦ false) (flipBit (fun _ ↦ false) ⟨2, by decide⟩)) = 16 := by
  simpa using hypercube_dim3_edge_count_case 2

/-- **Example 1**: in the 3-dimensional hypercube (`U = 3`), the link `(0,0,0) → (0,0,1)` appears
`4 + 8 + 16 = 28` times across all `2 ^ 3 * 3! = 48` coordinate-permutation rooted MAC-BC trees. -/
theorem hypercube_dim3_edge_count :
    (∑ p : (Fin 3 → Bool) × Equiv.Perm (Fin 3),
      (hypercubeMACBC p.1 p.2).toNetwork.bw
        (fun _ ↦ false) (flipBit (fun _ ↦ false) ⟨2, by decide⟩)) = 28 := by
  rw [hypercubeMACBC_edge_count]
  decide

end EdgeCounting

/-! ### 4. Linear Programming Lower Bound and Theorem 7 -/

section RateBounds

/-- Exact linear programming lower bound $\underline{R} = \frac{2^{U-1}}{2^U - 1} U$ for the
uniform `U`-dimensional hypercube network (`U ≥ 1`), achieved by assigning uniform weight
$\frac{1}{2(2^U - 1)(U - 1)!}$ to each of the `2 ^ U * U!` coordinate-permutation trees. -/
theorem lpLowerBound_uniformHypercubeNetwork (U : ℕ) (hU : 1 ≤ U) :
    lpLowerBound (uniformHypercubeNetwork U) =
      ((2 ^ (U - 1) : ℕ) : ℝ) / ((2 ^ U - 1 : ℕ) : ℝ) * (U : ℝ) := by
  have hK : 2 ≤ Fintype.card (Fin U → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.le_self_pow (by omega) 2
  let denom : ℕ := 2 * (2 ^ U - 1) * (U - 1)!
  have hpow_ge : 2 ≤ 2 ^ U := Nat.le_self_pow (by omega) 2
  have hdenom_pos : 0 < denom :=
    Nat.mul_pos (Nat.mul_pos two_pos (by omega)) (Nat.factorial_pos (U - 1))
  have hdenom_real_pos : (0 : ℝ) < (denom : ℝ) := Nat.cast_pos.mpr hdenom_pos
  have hdenom_real_ne : (denom : ℝ) ≠ 0 := hdenom_real_pos.ne'
  let f : (Fin U → Bool) × Equiv.Perm (Fin U) → RootedMACBC (Fin U → Bool) :=
    fun p ↦ hypercubeMACBC p.1 p.2
  let w : (Fin U → Bool) × Equiv.Perm (Fin U) → ℝ := fun _ ↦ 1 / (denom : ℝ)
  have hw_nonneg : ∀ p, 0 ≤ w p := fun _ ↦ by positivity
  have hbw :
      ∀ x y : Fin U → Bool,
        (∑ p : (Fin U → Bool) × Equiv.Perm (Fin U),
          w p * ((f p).toNetwork.bw x y : ℝ)) ≤
        ((uniformHypercubeNetwork U).bw x y : ℝ) := by
    intro x y
    by_cases hadj : ∃ u : Fin U, y = flipBit x u
    · obtain ⟨u, rfl⟩ := hadj
      rw [uniformHypercubeNetwork_bw_flipBit]
      dsimp only [w, f]
      rw [← Finset.mul_sum]
      have hsum_nat :
          (∑ p : (Fin U → Bool) × Equiv.Perm (Fin U),
            ((hypercubeMACBC p.1 p.2).toNetwork.bw x (flipBit x u) : ℝ)) = (denom : ℝ) := by
        exact_mod_cast hypercubeMACBC_edge_count x u
      rw [hsum_nat, one_div_mul_cancel hdenom_real_ne, Nat.cast_one]
    · have hzero :
          (∑ p : (Fin U → Bool) × Equiv.Perm (Fin U),
            w p * ((f p).toNetwork.bw x y : ℝ)) = 0 := by
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        dsimp only [f]
        rw [hypercubeMACBC_bw_of_not_flipBit p.1 p.2 hadj, Nat.cast_zero, mul_zero]
      rw [hzero]
      exact Nat.cast_nonneg _
  have hobj_eq :
      (∑ p : (Fin U → Bool) × Equiv.Perm (Fin U), w p) =
      ((2 ^ (U - 1) : ℕ) : ℝ) / ((2 ^ U - 1 : ℕ) : ℝ) * (U : ℝ) := by
    dsimp only [w]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    cases U with
    | zero => omega
    | succ m =>
      have hpow_ne : ((2 ^ (m + 1) - 1 : ℕ) : ℝ) ≠ 0 := by
        have hpos : 0 < 2 ^ (m + 1) - 1 := by
          have h2 : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (Nat.succ_ne_zero m) 2
          omega
        exact Nat.cast_ne_zero.mpr hpos.ne'
      have hfac_ne : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hpow_succ : (2 ^ (m + 1) : ℝ) = 2 * (2 ^ m : ℝ) := by
        rw [pow_succ']
      have hfac_succ : (((m + 1)! : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m ! : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hdenom_cast : (denom : ℝ) = 2 * ((2 ^ (m + 1) - 1 : ℕ) : ℝ) * (m ! : ℝ) := by
        dsimp only [denom]
        simp only [Nat.add_sub_cancel]
        push_cast
        ring
      rw [hdenom_cast]
      push_cast
      rw [hpow_succ, hfac_succ]
      push_cast
      field_simp
  have htotal_eq :
      ((uniformHypercubeNetwork U).totalBw : ℝ) /
        (2 * ((Fintype.card (Fin U → Bool) : ℝ) - 1)) =
      ((2 ^ (U - 1) : ℕ) : ℝ) / ((2 ^ U - 1 : ℕ) : ℝ) * (U : ℝ) := by
    rw [totalBw_uniformHypercubeNetwork, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    cases U with
    | zero => omega
    | succ m =>
      have hpow_ge1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      have hsub_cast : ((2 ^ (m + 1) - 1 : ℕ) : ℝ) = (2 ^ (m + 1) : ℝ) - 1 := by
        rw [Nat.cast_sub hpow_ge1]
        norm_num
      have hpow_ne : (2 ^ (m + 1) : ℝ) - 1 ≠ 0 := by
        have h2 : (2 : ℝ) ≤ (2 ^ (m + 1) : ℝ) := by
          exact_mod_cast (Nat.le_self_pow (Nat.succ_ne_zero m) 2)
        linarith
      have hpow_succ : (2 ^ (m + 1) : ℝ) = 2 * (2 ^ m : ℝ) := by
        rw [pow_succ']
      simp only [Nat.add_sub_cancel]
      rw [hsub_cast]
      push_cast
      rw [hpow_succ]
      field_simp
  have htight :
      (∑ p : (Fin U → Bool) × Equiv.Perm (Fin U), w p) =
      ((uniformHypercubeNetwork U).totalBw : ℝ) /
        (2 * ((Fintype.card (Fin U → Bool) : ℝ) - 1)) :=
    hobj_eq.trans htotal_eq.symm
  exact (lpLowerBound_eq_of_family_tight hK f w hw_nonneg hbw htight).trans htotal_eq

/-- **Theorem 7 (`uniformHypercubeNetwork_rate_bounds`)**: for any `U ≥ 1` and any finite field `F`,
the maximum All-Reduce computation rate $R^*$ of the uniform `U`-dimensional hypercube network
satisfies $\frac{2^{U-1}}{2^U - 1} U \le R^* \le U$. -/
theorem uniformHypercubeNetwork_rate_bounds (U : ℕ) (hU : 1 ≤ U)
    (F : Type*) [Field F] [Finite F] :
    ((2 ^ (U - 1) : ℕ) : ℝ) / ((2 ^ U - 1 : ℕ) : ℝ) * (U : ℝ) ≤
      maxComputationRate (uniformHypercubeNetwork U) F ∧
    maxComputationRate (uniformHypercubeNetwork U) F ≤ (U : ℝ) := by
  have hK : 2 ≤ Fintype.card (Fin U → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.le_self_pow (by omega) 2
  refine ⟨?_, ?_⟩
  · rw [← lpLowerBound_uniformHypercubeNetwork U hU]
    exact lpLowerBound_le_maxComputationRate (uniformHypercubeNetwork U) hK F
  · exact (maxComputationRate_le_cutSetBound (uniformHypercubeNetwork U) hK F).trans
      (cutSetBound_uniformHypercubeNetwork_le U hU hK)

end RateBounds

end Papers.arxiv_2602_22482
