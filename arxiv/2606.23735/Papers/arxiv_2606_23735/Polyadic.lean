module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, Jaeho Lee, "N-ary groups of
   panmagic permutations from the Post coset theorem", arXiv:2606.23735,
   https://arxiv.org/abs/2606.23735, DOI: https://doi.org/10.1016/j.disc.2025.114467. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Coset.Affine
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Sign

import Mathlib.Tactic.Ring

/-!
# Polyadic Closure, $N$-ary Subgroups, and Strict Arity

This module formalizes the foundational $N$-ary subgroup definitions, Dörnte skew characterization,
non-binary ternary witnesses, arity step-up, and strict $N$-arity from Section 3 (`$N$-ary
subgroups`) of Sergiy Koshkin and Jaeho Lee, *$N$-ary groups of panmagic permutations from the Post
coset theorem* (`arXiv:2606.23735`).

## Main declarations

- **Polyadic closure and $N$-ary subgroups**:
  - `Papers.«arxiv-2606.23735».IsMulNaryClosed`,
    `Papers.«arxiv-2606.23735».isMulNaryClosed_iff_pow_subset`,
    `Papers.«arxiv-2606.23735».IsMulNaryClosed.pow_subset`,
    `Papers.«arxiv-2606.23735».IsMulNaryClosed.pow_mem`: closure of $C \subseteq G$ under $N$-ary
    products and its pointwise characterization $C^N \subseteq C$.
  - `Papers.«arxiv-2606.23735».IsNarySubgroup`,
    `Papers.«arxiv-2606.23735».IsNarySubgroup.pow_eq_self`,
    `Papers.«arxiv-2606.23735».isNarySubgroup_coe`,
    `Papers.«arxiv-2606.23735».isNarySubgroup_two_iff`,
    `Papers.«arxiv-2606.23735».IsNarySubgroup.one_mem_iff_exists_subgroup`: $N$-ary subgroups of
    $G$, binary recovery at $N = 2$, and characterization of ordinary subgroups via $1 \in C$.
  - `Papers.«arxiv-2606.23735».IsNarySubgroup.skew_mem`,
    `Papers.«arxiv-2606.23735».isNarySubgroup_iff_skew`,
    `Papers.«arxiv-2606.23735».isNarySubgroup_three_iff_inv`,
    `Papers.«arxiv-2606.23735».IsNarySubgroup.inv_mem_of_three`,
    `Papers.«arxiv-2606.23735».IsNarySubgroup.isMulTernaryClosed_of_three`,
    `Papers.«arxiv-2606.23735».IsNarySubgroup.isMulCoset_of_three`: Dörnte skew elements
    $a^{2 - N}$ for $N \ge 3$ and inversion closure in the ternary case $N = 3$.
  - `Papers.«arxiv-2606.23735».isNarySubgroup_three_odd_multiplicativeInt`,
    `Papers.«arxiv-2606.23735».one_notMem_odd_multiplicativeInt`,
    `Papers.«arxiv-2606.23735».isNarySubgroup_three_odd_perm`,
    `Papers.«arxiv-2606.23735».one_notMem_odd_perm`: non-binary ternary subgroup witnesses.
- **Arity step-up and strict $N$-arity**:
  - `Papers.«arxiv-2606.23735».IsMulNaryClosed.add_mul_pred`: promotion from arity $N'$ to
    $N' + k (N' - 1)$.
  - `Papers.«arxiv-2606.23735».IsStrictlyNary`,
    `Papers.«arxiv-2606.23735».IsStrictlyNary.eq_of_isStrictlyNary`,
    `Papers.«arxiv-2606.23735».IsStrictlyNarySubgroup`: strict $N$-arity ($N \ge 2$) and uniqueness
    of strict arity.

## Source correspondence

- `CompPanMag.tex` (`arXiv:2606.23735`), Section 3 (`\label{N-ary}`):
  - `\label{NaryG}` (lines 224–234): `IsMulNaryClosed`,
    `isMulNaryClosed_iff_pow_subset`, `IsNarySubgroup`, `isNarySubgroup_two_iff`,
    `IsNarySubgroup.skew_mem`, `isNarySubgroup_iff_skew`, `isNarySubgroup_three_iff_inv`,
    `isNarySubgroup_coe`, `IsNarySubgroup.one_mem_iff_exists_subgroup`,
    `isNarySubgroup_three_odd_multiplicativeInt`, `one_notMem_odd_multiplicativeInt`,
    `isNarySubgroup_three_odd_perm`, `one_notMem_odd_perm`.
  - Arity step-up and strict arity (lines 262–264): `IsMulNaryClosed.add_mul_pred`,
    `IsStrictlyNary`, `IsStrictlyNary.eq_of_isStrictlyNary`, `IsStrictlyNarySubgroup`.
-/

public section

namespace Papers.arxiv_2606_23735

open Subgroup
open scoped Pointwise

section Polyadic

variable {G : Type*} [Group G] {C : Set G}

/-! ### `N`-ary multiplicative closure and `N`-ary subgroups -/

/-- A subset `C ⊆ G` is closed under `N`-ary multiplication if the product of every list of `N`
elements of `C` belongs to `C`. -/
def IsMulNaryClosed (N : ℕ) (C : Set G) : Prop :=
  ∀ l : List G, l.length = N → (∀ x ∈ l, x ∈ C) → l.prod ∈ C

lemma isMulNaryClosed_def (N : ℕ) (C : Set G) :
    IsMulNaryClosed N C = ∀ l : List G, l.length = N → (∀ x ∈ l, x ∈ C) → l.prod ∈ C := by rfl

@[simp, grind =]
lemma isMulNaryClosed_iff {N : ℕ} :
    IsMulNaryClosed N C ↔ ∀ l : List G, l.length = N → (∀ x ∈ l, x ∈ C) → l.prod ∈ C := by rfl

/-- Characterization of pointwise `N`-th set power `C ^ N` via lists of length `N`. -/
theorem mem_set_pow_iff_exists_list (N : ℕ) (C : Set G) (g : G) :
    g ∈ C ^ N ↔ ∃ l : List G, l.length = N ∧ (∀ x ∈ l, x ∈ C) ∧ l.prod = g := by
  induction N generalizing g with
  | zero =>
    simp only [pow_zero, Set.mem_one, List.length_eq_zero_iff]
    exact ⟨fun hg ↦ ⟨[], rfl, by simp, hg.symm⟩, fun ⟨_, hl, _, hp⟩ ↦ by subst hl; exact hp.symm⟩
  | succ n ih =>
    rw [pow_succ']
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rcases (ih b).mp hb with ⟨l, hlen, hmem, rfl⟩
      refine ⟨a :: l, by simp [hlen], ?_, List.prod_cons⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact hmem x hx
    · rintro ⟨l, hlen, hmem, rfl⟩
      cases l with
      | nil => simp at hlen
      | cons a tl =>
        rw [List.prod_cons]
        refine Set.mul_mem_mul (hmem a List.mem_cons_self) ((ih tl.prod).mpr ?_)
        exact ⟨tl, Nat.succ.inj hlen, fun x hx ↦ hmem x (List.mem_cons_of_mem a hx), rfl⟩

/-- A subset `C ⊆ G` is closed under `N`-ary multiplication if and only if `C ^ N ⊆ C`. -/
theorem isMulNaryClosed_iff_pow_subset {N : ℕ} :
    IsMulNaryClosed N C ↔ C ^ N ⊆ C := by
  constructor
  · intro hC g hg
    rcases (mem_set_pow_iff_exists_list N C g).mp hg with ⟨l, hlen, hmem, rfl⟩
    exact hC l hlen hmem
  · intro hsub l hlen hmem
    exact hsub ((mem_set_pow_iff_exists_list N C l.prod).mpr ⟨l, hlen, hmem, rfl⟩)

/-- Pointwise power inclusion `C ^ N ⊆ C` for an `N`-ary multiplicatively closed subset `C`. -/
theorem IsMulNaryClosed.pow_subset {N : ℕ} (hC : IsMulNaryClosed N C) : C ^ N ⊆ C :=
  isMulNaryClosed_iff_pow_subset.mp hC

/-- For an `N`-ary multiplicatively closed subset `C`, every `a ∈ C` satisfies `a ^ N ∈ C`. -/
theorem IsMulNaryClosed.pow_mem {N : ℕ} (hC : IsMulNaryClosed N C) {a : G} (ha : a ∈ C) :
    a ^ N ∈ C := by
  have hprod : (List.replicate N a).prod ∈ C :=
    hC (List.replicate N a) (List.length_replicate) fun x hx ↦ List.eq_of_mem_replicate hx ▸ ha
  rwa [List.prod_replicate] at hprod

/-- A subset `C ⊆ G` is an `N`-ary subgroup of `G` if `C` is nonempty, closed under `N`-ary
multiplication, and satisfies `a ^ (3 - 2 * (N : ℤ)) ∈ C` for every `a ∈ C`. -/
def IsNarySubgroup (N : ℕ) (C : Set G) : Prop :=
  C.Nonempty ∧ IsMulNaryClosed N C ∧ ∀ a ∈ C, a ^ (3 - 2 * (N : ℤ)) ∈ C

lemma isNarySubgroup_def (N : ℕ) (C : Set G) :
    IsNarySubgroup N C =
      (C.Nonempty ∧ IsMulNaryClosed N C ∧ ∀ a ∈ C, a ^ (3 - 2 * (N : ℤ)) ∈ C) := by rfl

@[simp, grind =]
lemma isNarySubgroup_iff {N : ℕ} :
    IsNarySubgroup N C ↔
      C.Nonempty ∧ IsMulNaryClosed N C ∧ ∀ a ∈ C, a ^ (3 - 2 * (N : ℤ)) ∈ C := by rfl

/-- Every `N`-ary subgroup is nonempty. -/
theorem IsNarySubgroup.nonempty {N : ℕ} (hC : IsNarySubgroup N C) : C.Nonempty := by
  exact hC.1

/-- Every `N`-ary subgroup is closed under `N`-ary multiplication. -/
theorem IsNarySubgroup.isMulNaryClosed {N : ℕ} (hC : IsNarySubgroup N C) :
    IsMulNaryClosed N C := by
  exact hC.2.1

/-- Every element `a` of an `N`-ary subgroup `C` satisfies `a ^ (3 - 2 * (N : ℤ)) ∈ C`. -/
theorem IsNarySubgroup.zpow_three_sub_two_mul_mem {N : ℕ} (hC : IsNarySubgroup N C) {a : G}
    (ha : a ∈ C) : a ^ (3 - 2 * (N : ℤ)) ∈ C := by
  exact hC.2.2 a ha

/-- The underlying set of any subgroup `H : Subgroup G` is an `N`-ary subgroup for every `N : ℕ`. -/
theorem isNarySubgroup_coe (H : Subgroup G) (N : ℕ) : IsNarySubgroup N (H : Set G) := by
  exact ⟨⟨1, H.one_mem⟩, fun _ _ hl ↦ H.list_prod_mem hl, fun _ ha ↦ H.zpow_mem ha _⟩

/-- A subset `C ⊆ G` is a `2`-ary subgroup if and only if it is the underlying set of a subgroup
of `G`. -/
theorem isNarySubgroup_two_iff :
    IsNarySubgroup 2 C ↔ ∃ H : Subgroup G, (H : Set G) = C := by
  constructor
  · rintro ⟨⟨a₀, ha₀⟩, hmul, hinv⟩
    have hinv' : ∀ a ∈ C, a⁻¹ ∈ C := fun a ha ↦ by simpa using hinv a ha
    have hmul' : ∀ {x y : G}, x ∈ C → y ∈ C → x * y ∈ C := fun {x y} hx hy ↦ by
      have hp : [x, y].prod ∈ C := hmul [x, y] rfl (by simp [hx, hy])
      simpa using hp
    refine ⟨{
      carrier := C
      one_mem' := mul_inv_cancel a₀ ▸ hmul' ha₀ (hinv' a₀ ha₀)
      mul_mem' := hmul'
      inv_mem' := fun {x} hx ↦ hinv' x hx
    }, rfl⟩
  · rintro ⟨H, rfl⟩
    exact isNarySubgroup_coe H 2

/-- For `3 ≤ N`, every element `a` of an `N`-ary subgroup `C` has its Dörnte skew element
`a ^ (2 - (N : ℤ))` in `C`. -/
theorem IsNarySubgroup.skew_mem {N : ℕ} (hN : 3 ≤ N) (hC : IsNarySubgroup N C) {a : G}
    (ha : a ∈ C) : a ^ (2 - (N : ℤ)) ∈ C := by
  let l : List G := List.replicate (N - 1) a ++ [a ^ (3 - 2 * (N : ℤ))]
  have hlen : l.length = N := by simp [l]; omega
  have hmem : ∀ x ∈ l, x ∈ C := by
    intro x hx
    simp only [l, List.mem_append, List.mem_replicate, List.mem_singleton] at hx
    rcases hx with ⟨_, rfl⟩ | rfl
    · exact ha
    · exact hC.zpow_three_sub_two_mul_mem ha
  have hprod : l.prod = a ^ (2 - (N : ℤ)) := by
    simp only [l, List.prod_append, List.prod_replicate, List.prod_singleton]
    rw [← zpow_natCast, ← zpow_add]
    congr 1
    omega
  exact hprod ▸ hC.isMulNaryClosed l hlen hmem

/-- For `3 ≤ N`, a subset `C ⊆ G` is an `N`-ary subgroup if and only if `C` is nonempty, closed
under `N`-ary multiplication, and closed under the skew operation `a ↦ a ^ (2 - (N : ℤ))`. -/
theorem isNarySubgroup_iff_skew {N : ℕ} (hN : 3 ≤ N) :
    IsNarySubgroup N C ↔
      C.Nonempty ∧ IsMulNaryClosed N C ∧ ∀ a ∈ C, a ^ (2 - (N : ℤ)) ∈ C := by
  refine ⟨fun hC ↦ ⟨hC.nonempty, hC.isMulNaryClosed, fun _ ha ↦ hC.skew_mem hN ha⟩, ?_⟩
  rintro ⟨hne, hmul, hskew⟩
  refine ⟨hne, hmul, fun a ha ↦ ?_⟩
  let l : List G := List.replicate (N - 3) a ++ List.replicate 3 (a ^ (2 - (N : ℤ)))
  have hlen : l.length = N := by simp [l]; omega
  have hmem : ∀ x ∈ l, x ∈ C := by
    intro x hx
    simp only [l, List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact ha
    · exact hskew a ha
  have hprod : l.prod = a ^ (3 - 2 * (N : ℤ)) := by
    simp only [l, List.prod_append, List.prod_replicate]
    rw [← zpow_natCast a (N - 3), ← zpow_natCast (a ^ (2 - (N : ℤ))) 3, ← zpow_mul, ← zpow_add]
    congr 1
    omega
  exact hprod ▸ hmul l hlen hmem

/-- A subset `C ⊆ G` is a ternary (`3`-ary) subgroup if and only if `C` is nonempty, closed under
triple products, and closed under inversion. -/
theorem isNarySubgroup_three_iff_inv :
    IsNarySubgroup 3 C ↔ C.Nonempty ∧ IsMulNaryClosed 3 C ∧ ∀ a ∈ C, a⁻¹ ∈ C := by
  rw [isNarySubgroup_iff_skew (by decide : 3 ≤ 3)]
  simp

/-- Every ternary (`3`-ary) subgroup is closed under group inversion. -/
theorem IsNarySubgroup.inv_mem_of_three (hC : IsNarySubgroup 3 C) {a : G} (ha : a ∈ C) :
    a⁻¹ ∈ C :=
  (isNarySubgroup_three_iff_inv.mp hC).2.2 a ha

/-- Every ternary subgroup is closed under the Prüfer–Baer heap operation
`(x, y, z) ↦ x * y⁻¹ * z`. -/
theorem IsNarySubgroup.isMulTernaryClosed_of_three (hC : IsNarySubgroup 3 C) :
    IsMulTernaryClosed C := by
  intro x hx y hy z hz
  have hy' : y⁻¹ ∈ C := hC.inv_mem_of_three hy
  have hp : [x, y⁻¹, z].prod ∈ C := hC.isMulNaryClosed [x, y⁻¹, z] rfl (by simp [hx, hy', hz])
  simpa [mul_assoc] using hp

/-- Every ternary subgroup is a coset subset of `G`. -/
theorem IsNarySubgroup.isMulCoset_of_three (hC : IsNarySubgroup 3 C) : IsMulCoset C :=
  isMulCoset_iff_nonempty_and_isMulTernaryClosed.mpr
    ⟨hC.nonempty, hC.isMulTernaryClosed_of_three⟩

/-- For `1 ≤ N`, every `N`-ary subgroup `C` satisfies `C ^ N = C`. -/
theorem IsNarySubgroup.pow_eq_self {N : ℕ} (hN : 1 ≤ N) (hC : IsNarySubgroup N C) :
    C ^ N = C := by
  refine Set.Subset.antisymm hC.isMulNaryClosed.pow_subset fun x hx ↦ ?_
  obtain rfl | hN2 := eq_or_lt_of_le hN
  · simpa using hx
  · obtain rfl | hN3 := eq_or_lt_of_le (Nat.succ_le_of_lt hN2)
    · rcases isNarySubgroup_two_iff.mp hC with ⟨H, rfl⟩
      rw [sq]
      exact ⟨x, hx, 1, H.one_mem, mul_one x⟩
    · have hskew : x ^ (2 - (N : ℤ)) ∈ C := hC.skew_mem (Nat.succ_le_of_lt hN3) hx
      let l : List G := List.replicate (N - 1) x ++ [x ^ (2 - (N : ℤ))]
      refine (mem_set_pow_iff_exists_list N C x).mpr ⟨l, by simp [l]; omega, ?_, ?_⟩
      · intro y hy
        simp only [l, List.mem_append, List.mem_replicate, List.mem_singleton] at hy
        rcases hy with ⟨_, rfl⟩ | rfl
        · exact hx
        · exact hskew
      · simp only [l, List.prod_append, List.prod_replicate, List.prod_singleton]
        rw [← zpow_natCast, ← zpow_add]
        have hexp : ((N - 1 : ℕ) : ℤ) + (2 - (N : ℤ)) = 1 := by omega
        rw [hexp, zpow_one]

/-- For `2 ≤ N`, an `N`-ary subgroup `C ⊆ G` contains the identity element `1` if and only if `C`
is the underlying set of an ordinary subgroup of `G`. -/
theorem IsNarySubgroup.one_mem_iff_exists_subgroup {N : ℕ} (hN : 2 ≤ N)
    (hC : IsNarySubgroup N C) :
    (1 : G) ∈ C ↔ ∃ H : Subgroup G, (H : Set G) = C := by
  refine ⟨fun h1 ↦ ?_, fun ⟨H, hH⟩ ↦ hH ▸ H.one_mem⟩
  have hmul : ∀ {x y : G}, x ∈ C → y ∈ C → x * y ∈ C := by
    intro x y hx hy
    let l : List G := [x, y] ++ List.replicate (N - 2) 1
    have hlen : l.length = N := by simp [l]; omega
    have hmem : ∀ z ∈ l, z ∈ C := by
      intro z hz
      simp only [l, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_replicate] at hz
      rcases hz with (rfl | rfl) | ⟨_, rfl⟩
      · exact hx
      · exact hy
      · exact h1
    have hprod : l.prod = x * y := by simp [l]
    exact hprod ▸ hC.isMulNaryClosed l hlen hmem
  have hpow : ∀ {a : G}, a ∈ C → ∀ k : ℕ, a ^ k ∈ C := by
    intro a ha k
    induction k with
    | zero => simpa using h1
    | succ k ih => rw [pow_succ]; exact hmul ih ha
  have hinv : ∀ {a : G}, a ∈ C → a⁻¹ ∈ C := by
    intro a ha
    have hprod : a ^ (2 * N - 4) * a ^ (3 - 2 * (N : ℤ)) ∈ C :=
      hmul (hpow ha (2 * N - 4)) (hC.zpow_three_sub_two_mul_mem ha)
    have heq : a ^ (2 * N - 4) * a ^ (3 - 2 * (N : ℤ)) = a⁻¹ := by
      rw [← zpow_natCast, ← zpow_add]
      have hexp : ((2 * N - 4 : ℕ) : ℤ) + (3 - 2 * (N : ℤ)) = -1 := by omega
      rw [hexp, zpow_neg_one]
    exact heq ▸ hprod
  exact ⟨{ carrier := C, one_mem' := h1, mul_mem' := hmul, inv_mem' := hinv }, rfl⟩

/-! ### Non-binary ternary subgroup witnesses -/

/-- The odd integers, viewed inside `Multiplicative ℤ`, form a ternary (`3`-ary) subgroup. -/
theorem isNarySubgroup_three_odd_multiplicativeInt :
    IsNarySubgroup 3 {x : Multiplicative ℤ | Odd (Multiplicative.toAdd x)} := by
  rw [isNarySubgroup_three_iff_inv]
  refine ⟨⟨Multiplicative.ofAdd 1, odd_one⟩, ?_, ?_⟩
  · intro l hl hmem
    match l, hl with
    | [a, b, c], _ =>
      rcases hmem a (by simp) with ⟨i, hi⟩
      rcases hmem b (by simp) with ⟨j, hj⟩
      rcases hmem c (by simp) with ⟨k, hk⟩
      refine ⟨i + j + k + 1, ?_⟩
      simp only [List.prod_cons, List.prod_nil, mul_one, toAdd_mul, hi, hj, hk]
      ring
  · intro a ⟨k, hk⟩
    exact ⟨-k - 1, by simp [toAdd_inv, hk]; ring⟩

/-- The multiplicative identity of `Multiplicative ℤ` (`0 : ℤ`) does not belong to the ternary
subgroup of odd integers, so this ternary subgroup is not a binary subgroup. -/
theorem one_notMem_odd_multiplicativeInt :
    (1 : Multiplicative ℤ) ∉ {x : Multiplicative ℤ | Odd (Multiplicative.toAdd x)} := by
  simp

/-- For `2 ≤ n`, the odd permutations in `Equiv.Perm (Fin n)` form a ternary (`3`-ary) subgroup. -/
theorem isNarySubgroup_three_odd_perm {n : ℕ} (hn : 2 ≤ n) :
    IsNarySubgroup 3 {σ : Equiv.Perm (Fin n) | Equiv.Perm.sign σ = -1} := by
  rw [isNarySubgroup_three_iff_inv]
  refine ⟨⟨Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, Equiv.Perm.sign_swap (by simp)⟩, ?_, ?_⟩
  · intro l hl hmem
    match l, hl with
    | [a, b, c], _ =>
      have ha : Equiv.Perm.sign a = -1 := hmem a (by simp)
      have hb : Equiv.Perm.sign b = -1 := hmem b (by simp)
      have hc : Equiv.Perm.sign c = -1 := hmem c (by simp)
      simp [ha, hb, hc]
  · intro σ hσ
    have hσ' : Equiv.Perm.sign σ = -1 := hσ
    simp [map_inv, hσ']

/-- The identity permutation in `Equiv.Perm (Fin n)` does not belong to the set of odd
permutations. -/
theorem one_notMem_odd_perm (n : ℕ) :
    (1 : Equiv.Perm (Fin n)) ∉ {σ : Equiv.Perm (Fin n) | Equiv.Perm.sign σ = -1} := by
  simp

/-! ### Arity step-up and strict `N`-arity -/

/-- If `C ⊆ G` is closed under `N'`-ary multiplication (`1 ≤ N'`), then `C` is closed under
`(N' + k * (N' - 1))`-ary multiplication for every `k : ℕ`. -/
theorem IsMulNaryClosed.add_mul_pred {N' : ℕ} (hN' : 1 ≤ N') (hC : IsMulNaryClosed N' C)
    (k : ℕ) : IsMulNaryClosed (N' + k * (N' - 1)) C := by
  rw [isMulNaryClosed_iff_pow_subset]
  induction k with
  | zero => simpa using hC.pow_subset
  | succ k ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, pow_add]
    calc C ^ (N' + k * (N' - 1)) * C ^ (N' - 1)
        ⊆ C * C ^ (N' - 1) := Set.mul_subset_mul_right ih
      _ = C ^ N' := by rw [← pow_succ', show N' - 1 + 1 = N' by omega]
      _ ⊆ C := hC.pow_subset

/-- A subset `C ⊆ G` is strictly `N`-ary (`2 ≤ N`) if it is closed under `N`-ary multiplication
and not closed under `N'`-ary multiplication for any `2 ≤ N' < N`. -/
def IsStrictlyNary (N : ℕ) (C : Set G) : Prop :=
  2 ≤ N ∧ IsMulNaryClosed N C ∧ ∀ N', 2 ≤ N' → N' < N → ¬ IsMulNaryClosed N' C

lemma isStrictlyNary_def (N : ℕ) (C : Set G) :
    IsStrictlyNary N C =
      (2 ≤ N ∧ IsMulNaryClosed N C ∧ ∀ N', 2 ≤ N' → N' < N → ¬ IsMulNaryClosed N' C) := by rfl

@[simp, grind =]
lemma isStrictlyNary_iff {N : ℕ} :
    IsStrictlyNary N C ↔
      2 ≤ N ∧ IsMulNaryClosed N C ∧ ∀ N', 2 ≤ N' → N' < N → ¬ IsMulNaryClosed N' C := by rfl

/-- Every strictly `N`-ary subset has `2 ≤ N`. -/
theorem IsStrictlyNary.two_le {N : ℕ} (hC : IsStrictlyNary N C) : 2 ≤ N := by exact hC.1

/-- Every strictly `N`-ary subset is closed under `N`-ary multiplication. -/
theorem IsStrictlyNary.isMulNaryClosed {N : ℕ} (hC : IsStrictlyNary N C) :
    IsMulNaryClosed N C := by exact hC.2.1

/-- A strictly `N`-ary subset is not closed under `N'`-ary multiplication for `2 ≤ N' < N`. -/
theorem IsStrictlyNary.not_isMulNaryClosed {N N' : ℕ} (hC : IsStrictlyNary N C)
    (hN' : 2 ≤ N') (hlt : N' < N) : ¬ IsMulNaryClosed N' C := by
  exact hC.2.2 N' hN' hlt

/-- The strict arity `N` of a subset `C ⊆ G`, when it exists, is unique. -/
theorem IsStrictlyNary.eq_of_isStrictlyNary {N₁ N₂ : ℕ} (h₁ : IsStrictlyNary N₁ C)
    (h₂ : IsStrictlyNary N₂ C) : N₁ = N₂ := by
  rcases lt_trichotomy N₁ N₂ with hlt | rfl | hgt
  · exact False.elim (h₂.not_isMulNaryClosed h₁.two_le hlt h₁.isMulNaryClosed)
  · rfl
  · exact False.elim (h₁.not_isMulNaryClosed h₂.two_le hgt h₂.isMulNaryClosed)

/-- A subset `C ⊆ G` is a strictly `N`-ary subgroup if it is both an `N`-ary subgroup and strictly
`N`-ary. -/
def IsStrictlyNarySubgroup (N : ℕ) (C : Set G) : Prop :=
  IsNarySubgroup N C ∧ IsStrictlyNary N C

lemma isStrictlyNarySubgroup_def (N : ℕ) (C : Set G) :
    IsStrictlyNarySubgroup N C = (IsNarySubgroup N C ∧ IsStrictlyNary N C) := by rfl

@[simp, grind =]
lemma isStrictlyNarySubgroup_iff {N : ℕ} :
    IsStrictlyNarySubgroup N C ↔ IsNarySubgroup N C ∧ IsStrictlyNary N C := by rfl

/-- Every strictly `N`-ary subgroup is an `N`-ary subgroup. -/
theorem IsStrictlyNarySubgroup.isNarySubgroup {N : ℕ} (hC : IsStrictlyNarySubgroup N C) :
    IsNarySubgroup N C := by exact hC.1

/-- Every strictly `N`-ary subgroup is strictly `N`-ary. -/
theorem IsStrictlyNarySubgroup.isStrictlyNary {N : ℕ} (hC : IsStrictlyNarySubgroup N C) :
    IsStrictlyNary N C := by exact hC.2

/-- Every strictly `N`-ary subgroup has arity `2 ≤ N`. -/
theorem IsStrictlyNarySubgroup.two_le {N : ℕ} (hC : IsStrictlyNarySubgroup N C) : 2 ≤ N :=
  hC.isStrictlyNary.two_le

end Polyadic

end Papers.arxiv_2606_23735
