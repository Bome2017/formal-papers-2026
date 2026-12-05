module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Italo J. Dejter, "List and total colorings
   of multiset permutation graphs", arXiv:2602.09965, https://arxiv.org/abs/2602.09965. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09965.Defs
public import Papers.arxiv_2602_09965.MultisetPerm

/-!
# Prefix Involutions and Involution-Augmented Multiset Permutation Graphs

Formalizes prefix-involution families `IsPrefixInvolution n π`, concentric pancake prefix reversals
`pancakePrefixPerm n i`, general involution-augmented multiset permutation graphs
`involutionPermGraph k ℓ π`, and multiset pancake permutation graphs `pancakePermGraph k ℓ`
($PC_k^\ell$) from Section 9 of Italo J. Dejter, *"List and total colorings of multiset
permutation graphs"* (`arXiv:2602.09965`, `te021026.tex`), together with regularity
`(k - 1) * ℓ` and triangle-freeness (`3 < egirth`).

## Main declarations

- **Prefix involutions and pancake prefix reversals**: `IsPrefixInvolution`,
  `isPrefixInvolution_def`, `isPrefixInvolution_iff`, `IsPrefixInvolution.mul_self`,
  `IsPrefixInvolution.apply_apply`, `IsPrefixInvolution.apply_zero`,
  `IsPrefixInvolution.apply_of_le`, `IsPrefixInvolution.apply_self`, `isPrefixInvolution_one`,
  `prefixAction`, `prefixAction_def`, `prefixAction_apply`, `prefixAction_one`,
  `prefixAction_zero`, `prefixAction_self`, `prefixAction_of_lt`, `prefixAction_mul_self`,
  `prefixAction_apply_apply`, `pancakePrefixPerm`, `pancakePrefixPerm_apply`,
  `isPrefixInvolution_pancakePrefixPerm`, `prefixAction_pancakePrefixPerm_apply`.
- **General involution-augmented multiset permutation graphs**: `involutionPermGraph`,
  `involutionPermGraph_def`, `instDecidableRelInvolutionPermGraphAdj`,
  `involutionPermGraph_adj_iff`, `involutionPermGraph_unique_index`,
  `isRegularOfDegree_involutionPermGraph`, `three_lt_egirth_involutionPermGraph`.
- **Multiset pancake permutation graphs $PC_k^\ell$**: `pancakePermGraph`,
  `pancakePermGraph_def`, `instDecidableRelPancakePermGraphAdj`, `pancakePermGraph_adj_iff`,
  `isRegularOfDegree_pancakePermGraph`, `three_lt_egirth_pancakePermGraph`.

## Source correspondence

Corresponds to `te021026.tex` (`arXiv:2602.09965`):
- Section 9 (`\label{panqueque}`, lines 443–459): `IsPrefixInvolution`, `prefixAction`,
  `pancakePrefixPerm`, `involutionPermGraph`, `pancakePermGraph`,
  `isRegularOfDegree_involutionPermGraph`, `three_lt_egirth_involutionPermGraph`,
  `isRegularOfDegree_pancakePermGraph`, `three_lt_egirth_pancakePermGraph`.

## Formalization notes

- In `te021026.tex` (`\label{panqueque}`, line 449), the generator set
  $A(\pi_1, \dots, \pi_{2k-1})$ and pancake prefix involutions $\pi_i$ ($i = 3, \dots, k - 1$)
  carry index bounds from the $\ell = 2$ and $\ell = 1$ specializations when defining $PC_k^\ell$
  for general $\ell$; the formalization indexes $\pi$ uniformly over `Fin (k * ℓ)` via
  `IsPrefixInvolution (k * ℓ)` and `pancakePrefixPerm (k * ℓ)`.
-/

@[expose] public section

namespace Papers.arxiv_2602_09965

open SimpleGraph

/-! ### 1. Prefix Involutions and Pancake Prefix Reversals -/

section PrefixInvolution

/-- A family of position permutations `π : Fin n → Equiv.Perm (Fin n)` is a **prefix involution
family** if every `π i` is an involution fixing position `0` (when `0 < n`) and fixing every
position `j` with `i ≤ j`, so `π i` acts solely within the open prefix `{1, ..., i - 1}`. -/
def IsPrefixInvolution (n : ℕ) (π : Fin n → Equiv.Perm (Fin n)) : Prop :=
  (∀ i, π i * π i = 1) ∧
    (∀ (hpos : 0 < n) (i : Fin n), π i ⟨0, hpos⟩ = ⟨0, hpos⟩) ∧
    (∀ i j : Fin n, i.val ≤ j.val → π i j = j)

/-- Definitional unfolding of `IsPrefixInvolution`. -/
theorem isPrefixInvolution_def (n : ℕ) (π : Fin n → Equiv.Perm (Fin n)) :
    IsPrefixInvolution n π =
      ((∀ i, π i * π i = 1) ∧
        (∀ (hpos : 0 < n) (i : Fin n), π i ⟨0, hpos⟩ = ⟨0, hpos⟩) ∧
        (∀ i j : Fin n, i.val ≤ j.val → π i j = j)) := rfl

@[simp, grind =]
theorem isPrefixInvolution_iff {n : ℕ} {π : Fin n → Equiv.Perm (Fin n)} :
    IsPrefixInvolution n π ↔
      (∀ i, π i * π i = 1) ∧
        (∀ (hpos : 0 < n) (i : Fin n), π i ⟨0, hpos⟩ = ⟨0, hpos⟩) ∧
        (∀ i j : Fin n, i.val ≤ j.val → π i j = j) := Iff.rfl

/-- Every component `π i` of a prefix involution family has square `1`. -/
theorem IsPrefixInvolution.mul_self {n : ℕ} {π : Fin n → Equiv.Perm (Fin n)}
    (hπ : IsPrefixInvolution n π) (i : Fin n) : π i * π i = 1 :=
  hπ.1 i

/-- Pointwise involution law `π i (π i j) = j` for a prefix involution family. -/
theorem IsPrefixInvolution.apply_apply {n : ℕ} {π : Fin n → Equiv.Perm (Fin n)}
    (hπ : IsPrefixInvolution n π) (i j : Fin n) : π i (π i j) = j :=
  Equiv.Perm.ext_iff.mp (hπ.mul_self i) j

/-- Every component `π i` of a prefix involution family fixes position `0`. -/
theorem IsPrefixInvolution.apply_zero {n : ℕ} {π : Fin n → Equiv.Perm (Fin n)}
    (hπ : IsPrefixInvolution n π) (hpos : 0 < n) (i : Fin n) :
    π i ⟨0, hpos⟩ = ⟨0, hpos⟩ :=
  hπ.2.1 hpos i

/-- Every component `π i` of a prefix involution family fixes positions `j` with `i.val ≤ j.val`. -/
theorem IsPrefixInvolution.apply_of_le {n : ℕ} {π : Fin n → Equiv.Perm (Fin n)}
    (hπ : IsPrefixInvolution n π) {i j : Fin n} (hij : i.val ≤ j.val) :
    π i j = j :=
  hπ.2.2 i j hij

/-- Every component `π i` of a prefix involution family fixes `i` itself. -/
theorem IsPrefixInvolution.apply_self {n : ℕ} {π : Fin n → Equiv.Perm (Fin n)}
    (hπ : IsPrefixInvolution n π) (i : Fin n) : π i i = i :=
  hπ.apply_of_le le_rfl

/-- The trivial family `fun _ ↦ 1` is a prefix involution family (corresponding to pure star
transpositions). -/
theorem isPrefixInvolution_one (n : ℕ) : IsPrefixInvolution n (fun _ : Fin n ↦ 1) :=
  ⟨fun _ ↦ mul_one 1, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- The generator `(0 i) * π_i` associated to index `i : Fin n` and family `π`. -/
def prefixAction {n : ℕ} (hpos : 0 < n) (π : Fin n → Equiv.Perm (Fin n)) (i : Fin n) :
    Equiv.Perm (Fin n) :=
  Equiv.swap ⟨0, hpos⟩ i * π i

/-- Definitional unfolding of `prefixAction`. -/
theorem prefixAction_def {n : ℕ} (hpos : 0 < n) (π : Fin n → Equiv.Perm (Fin n)) (i : Fin n) :
    prefixAction hpos π i = Equiv.swap ⟨0, hpos⟩ i * π i := rfl

@[simp, grind =]
theorem prefixAction_apply {n : ℕ} (hpos : 0 < n) (π : Fin n → Equiv.Perm (Fin n))
    (i j : Fin n) :
    prefixAction hpos π i j = Equiv.swap ⟨0, hpos⟩ i (π i j) := rfl

@[simp]
theorem prefixAction_one {n : ℕ} (hpos : 0 < n) (i : Fin n) :
    prefixAction hpos (fun _ : Fin n ↦ 1) i = Equiv.swap ⟨0, hpos⟩ i :=
  mul_one _

/-- Under `IsPrefixInvolution`, `prefixAction hpos π i` sends position `0` to `i`. -/
theorem prefixAction_zero {n : ℕ} {hpos : 0 < n} {π : Fin n → Equiv.Perm (Fin n)}
    (hπ : IsPrefixInvolution n π) (i : Fin n) :
    prefixAction hpos π i ⟨0, hpos⟩ = i := by
  rw [prefixAction_apply, hπ.apply_zero hpos i, Equiv.swap_apply_left]

/-- Under `IsPrefixInvolution`, `prefixAction hpos π i` sends position `i` to `0`. -/
theorem prefixAction_self {n : ℕ} {hpos : 0 < n} {π : Fin n → Equiv.Perm (Fin n)}
    (hπ : IsPrefixInvolution n π) (i : Fin n) :
    prefixAction hpos π i i = ⟨0, hpos⟩ := by
  rw [prefixAction_apply, hπ.apply_self i, Equiv.swap_apply_right]

/-- Under `IsPrefixInvolution`, `prefixAction hpos π i` fixes every position `j` strictly above
`i`. -/
theorem prefixAction_of_lt {n : ℕ} {hpos : 0 < n} {π : Fin n → Equiv.Perm (Fin n)}
    (hπ : IsPrefixInvolution n π) {i j : Fin n} (hij : i < j) :
    prefixAction hpos π i j = j := by
  have hj0 : j ≠ ⟨0, hpos⟩ := fun h ↦ by
    have hval := congrArg Fin.val h
    simp only at hval
    exact absurd hij (by rw [Fin.lt_def, hval]; omega)
  have hji : j ≠ i := ne_of_gt hij
  rw [prefixAction_apply, hπ.apply_of_le (le_of_lt hij), Equiv.swap_apply_of_ne_of_ne hj0 hji]

/-- Under `IsPrefixInvolution`, every generator `prefixAction hpos π i` is an involution. -/
theorem prefixAction_mul_self {n : ℕ} {hpos : 0 < n} {π : Fin n → Equiv.Perm (Fin n)}
    (hπ : IsPrefixInvolution n π) (i : Fin n) :
    prefixAction hpos π i * prefixAction hpos π i = 1 := by
  refine Equiv.Perm.ext fun j ↦ ?_
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  by_cases hj0 : j = ⟨0, hpos⟩
  · rw [hj0, prefixAction_zero hπ i, prefixAction_self hπ i]
  · by_cases hji : j = i
    · rw [hji, prefixAction_self hπ i, prefixAction_zero hπ i]
    · have hp0 : π i j ≠ ⟨0, hpos⟩ := fun h ↦
        hj0 ((π i).injective (h.trans (hπ.apply_zero hpos i).symm))
      have hpi : π i j ≠ i := fun h ↦
        hji ((π i).injective (h.trans (hπ.apply_self i).symm))
      have hpaj : prefixAction hpos π i j = π i j := by
        rw [prefixAction_apply, Equiv.swap_apply_of_ne_of_ne hp0 hpi]
      rw [hpaj, prefixAction_apply, hπ.apply_apply i j, Equiv.swap_apply_of_ne_of_ne hj0 hji]

/-- Pointwise involution law for `prefixAction` under `IsPrefixInvolution`. -/
theorem prefixAction_apply_apply {n : ℕ} {hpos : 0 < n} {π : Fin n → Equiv.Perm (Fin n)}
    (hπ : IsPrefixInvolution n π) (i j : Fin n) :
    prefixAction hpos π i (prefixAction hpos π i j) = j :=
  Equiv.Perm.ext_iff.mp (prefixAction_mul_self hπ i) j

/-- Concentric prefix reversal on `{1, ..., i.val - 1}` for pancake permutation graphs: maps `j`
with `0 < j.val < i.val` to `i.val - j.val`, and fixes all other positions. -/
def pancakePrefixPerm (n : ℕ) (i : Fin n) : Equiv.Perm (Fin n) where
  toFun j :=
    if 0 < j.val ∧ j.val < i.val then
      ⟨i.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le i.val j.val) i.isLt⟩
    else j
  invFun j :=
    if 0 < j.val ∧ j.val < i.val then
      ⟨i.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le i.val j.val) i.isLt⟩
    else j
  left_inv j := by
    dsimp only
    split_ifs with h₁ h₂
    · exact Fin.ext (by dsimp only; omega)
    · exfalso
      exact h₂ ⟨Nat.sub_pos_of_lt h₁.2, Nat.sub_lt (lt_trans h₁.1 h₁.2) h₁.1⟩
    · rfl
  right_inv j := by
    dsimp only
    split_ifs with h₁ h₂
    · exact Fin.ext (by dsimp only; omega)
    · exfalso
      exact h₂ ⟨Nat.sub_pos_of_lt h₁.2, Nat.sub_lt (lt_trans h₁.1 h₁.2) h₁.1⟩
    · rfl

@[simp, grind =]
theorem pancakePrefixPerm_apply (n : ℕ) (i j : Fin n) :
    pancakePrefixPerm n i j =
      if 0 < j.val ∧ j.val < i.val then
        ⟨i.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le i.val j.val) i.isLt⟩
      else j := rfl

/-- The concentric pancake prefix reversals `pancakePrefixPerm n` form a prefix involution
family. -/
theorem isPrefixInvolution_pancakePrefixPerm (n : ℕ) :
    IsPrefixInvolution n (pancakePrefixPerm n) := by
  refine ⟨fun i ↦ Equiv.Perm.ext fun j ↦ (pancakePrefixPerm n i).left_inv j,
    fun hpos i ↦ by simp, fun i j hij ↦ ?_⟩
  rw [pancakePrefixPerm_apply]
  split_ifs with h
  · exfalso
    omega
  · rfl

/-- Combining `(0 i)` with `pancakePrefixPerm n i` yields the full prefix reversal on
`{0, ..., i.val}`: `j ↦ i.val - j.val` for `j.val ≤ i.val`, and `j ↦ j` for `i.val < j.val`. -/
theorem prefixAction_pancakePrefixPerm_apply {n : ℕ} (hpos : 0 < n) (i j : Fin n) :
    prefixAction hpos (pancakePrefixPerm n) i j =
      if j.val ≤ i.val then
        ⟨i.val - j.val, Nat.lt_of_le_of_lt (Nat.sub_le i.val j.val) i.isLt⟩
      else j := by
  by_cases hj0 : j = ⟨0, hpos⟩
  · subst hj0
    rw [prefixAction_zero (isPrefixInvolution_pancakePrefixPerm n) i]
    simp
  · by_cases hji : j = i
    · subst hji
      rw [prefixAction_self (isPrefixInvolution_pancakePrefixPerm n) j]
      simp
    · have hj0_pos : 0 < j.val := by
        have hne : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h)
        omega
      by_cases hlt : j.val < i.val
      · have hle : j.val ≤ i.val := le_of_lt hlt
        rw [prefixAction_apply, pancakePrefixPerm_apply]
        simp only [hj0_pos, hlt, hle, and_self, ↓reduceIte]
        refine Equiv.swap_apply_of_ne_of_ne ?_ ?_
        · intro h
          have hval := congrArg Fin.val h
          dsimp only at hval
          omega
        · intro h
          have hval := congrArg Fin.val h
          dsimp only at hval
          omega
      · have hji_val : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
        have hgt : i < j := Fin.lt_def.mpr (by omega)
        rw [prefixAction_of_lt (isPrefixInvolution_pancakePrefixPerm n) hgt]
        split_ifs with h₂
        · exfalso
          omega
        · rfl

end PrefixInvolution

/-! ### 2. General Involution-Augmented Multiset Permutation Graphs -/

section InvolutionPermGraph

/-- The multiset permutation graph on `MultisetPerm k ℓ` generated by `(0 i) * π i` across nonzero
positions `i : Fin (k * ℓ)` whose entry differs from the initial entry at position `0`. -/
def involutionPermGraph (k ℓ : ℕ) (π : Fin (k * ℓ) → Equiv.Perm (Fin (k * ℓ))) :
    SimpleGraph (MultisetPerm k ℓ) :=
  SimpleGraph.fromRel fun u v ↦
    ∃ (hpos : 0 < k * ℓ) (i : Fin (k * ℓ)),
      i.val ≠ 0 ∧ u ⟨0, hpos⟩ ≠ u i ∧ v = u.permAct (prefixAction hpos π i)

/-- Definitional unfolding of `involutionPermGraph`. -/
theorem involutionPermGraph_def (k ℓ : ℕ) (π : Fin (k * ℓ) → Equiv.Perm (Fin (k * ℓ))) :
    involutionPermGraph k ℓ π =
      SimpleGraph.fromRel fun u v ↦
        ∃ (hpos : 0 < k * ℓ) (i : Fin (k * ℓ)),
          i.val ≠ 0 ∧ u ⟨0, hpos⟩ ≠ u i ∧ v = u.permAct (prefixAction hpos π i) := rfl

/-- Computable decidability of adjacency in `involutionPermGraph k ℓ π`. -/
instance instDecidableRelInvolutionPermGraphAdj (k ℓ : ℕ)
    (π : Fin (k * ℓ) → Equiv.Perm (Fin (k * ℓ))) :
    DecidableRel (involutionPermGraph k ℓ π).Adj := fun u v ↦
  let r : MultisetPerm k ℓ → MultisetPerm k ℓ → Prop := fun x y ↦
    ∃ (hpos : 0 < k * ℓ) (i : Fin (k * ℓ)),
      i.val ≠ 0 ∧ x ⟨0, hpos⟩ ≠ x i ∧ y = x.permAct (prefixAction hpos π i)
  have decR : ∀ x y, Decidable (r x y) := fun x y ↦
    if hpos : 0 < k * ℓ then
      decidable_of_iff
        (∃ i : Fin (k * ℓ),
          i.val ≠ 0 ∧ x ⟨0, hpos⟩ ≠ x i ∧ y = x.permAct (prefixAction hpos π i))
        ⟨fun ⟨i, hi⟩ ↦ ⟨hpos, i, hi⟩, fun ⟨_, i, hi⟩ ↦ ⟨i, hi⟩⟩
    else
      isFalse fun ⟨h, _⟩ ↦ hpos h
  @decidable_of_iff (u ≠ v ∧ (r u v ∨ r v u)) _ (SimpleGraph.fromRel_adj r u v).symm
    (@instDecidableAnd _ _ (inferInstanceAs (Decidable (u ≠ v)))
      (@instDecidableOr _ _ (decR u v) (decR v u)))

/-- Adjacency characterization for `involutionPermGraph k ℓ π` when `π` is a prefix involution
family. -/
theorem involutionPermGraph_adj_iff {k ℓ : ℕ} {π : Fin (k * ℓ) → Equiv.Perm (Fin (k * ℓ))}
    (hπ : IsPrefixInvolution (k * ℓ) π) {u v : MultisetPerm k ℓ} :
    (involutionPermGraph k ℓ π).Adj u v ↔
      ∃ (hpos : 0 < k * ℓ) (i : Fin (k * ℓ)),
        i.val ≠ 0 ∧ u ⟨0, hpos⟩ ≠ u i ∧ v = u.permAct (prefixAction hpos π i) := by
  rw [involutionPermGraph_def, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, ⟨hpos, i, hi0, hne, rfl⟩ | ⟨hpos, i, hi0, hne, rfl⟩⟩
    · exact ⟨hpos, i, hi0, hne, rfl⟩
    · refine ⟨hpos, i, hi0, ?_, ?_⟩
      · rw [MultisetPerm.permAct_apply, prefixAction_zero hπ i, MultisetPerm.permAct_apply,
          prefixAction_self hπ i]
        exact hne.symm
      · rw [← MultisetPerm.permAct_mul, prefixAction_mul_self hπ i, MultisetPerm.permAct_one]
  · rintro ⟨hpos, i, hi0, hne, rfl⟩
    refine ⟨fun heq ↦ ?_, Or.inl ⟨hpos, i, hi0, hne, rfl⟩⟩
    have h0 := congrArg (fun w : MultisetPerm k ℓ ↦ w ⟨0, hpos⟩) heq
    rw [MultisetPerm.permAct_apply, prefixAction_zero hπ i] at h0
    exact hne h0

/-- Uniqueness of the swapped index: for a prefix involution family `π`, if two generators at `i₁`
and `i₂` with `u 0 ≠ u i₁` and `u 0 ≠ u i₂` produce the same multiset permutation from `u`, then
`i₁ = i₂`. -/
theorem involutionPermGraph_unique_index {k ℓ : ℕ} {hpos : 0 < k * ℓ}
    {π : Fin (k * ℓ) → Equiv.Perm (Fin (k * ℓ))} (hπ : IsPrefixInvolution (k * ℓ) π)
    {u : MultisetPerm k ℓ} {i₁ i₂ : Fin (k * ℓ)}
    (hu₁ : u ⟨0, hpos⟩ ≠ u i₁) (hu₂ : u ⟨0, hpos⟩ ≠ u i₂)
    (heq : u.permAct (prefixAction hpos π i₁) = u.permAct (prefixAction hpos π i₂)) :
    i₁ = i₂ := by
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exfalso
    have hval := congrArg (fun w : MultisetPerm k ℓ ↦ w i₂) heq
    rw [MultisetPerm.permAct_apply, prefixAction_of_lt hπ hlt, MultisetPerm.permAct_apply,
      prefixAction_self hπ i₂] at hval
    exact hu₂ hval.symm
  · rfl
  · exfalso
    have hval := congrArg (fun w : MultisetPerm k ℓ ↦ w i₁) heq
    rw [MultisetPerm.permAct_apply, prefixAction_self hπ i₁, MultisetPerm.permAct_apply,
      prefixAction_of_lt hπ hgt] at hval
    exact hu₁ hval

/-- For `0 < k`, `0 < ℓ`, and any prefix involution family `π`, `involutionPermGraph k ℓ π` is
regular of degree `(k - 1) * ℓ`. -/
theorem isRegularOfDegree_involutionPermGraph {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    {π : Fin (k * ℓ) → Equiv.Perm (Fin (k * ℓ))} (hπ : IsPrefixInvolution (k * ℓ) π) :
    (involutionPermGraph k ℓ π).IsRegularOfDegree ((k - 1) * ℓ) := by
  intro u
  let hpos : 0 < k * ℓ := Nat.mul_pos hk hℓ
  let z : Fin (k * ℓ) := ⟨0, hpos⟩
  let I : Finset (Fin (k * ℓ)) := Finset.univ.filter fun i ↦ ¬ u i = u z
  have hIcard : I.card = (k - 1) * ℓ := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (k * ℓ))))
      (p := fun i ↦ u i = u z)
    rw [MultisetPerm.card_filter_coe_eq u (u z), Finset.card_fin] at hsum
    have hsub : k * ℓ - ℓ = (k - 1) * ℓ := by
      rw [Nat.sub_mul, one_mul]
    change (Finset.univ.filter fun i ↦ ¬ u i = u z).card = (k - 1) * ℓ
    omega
  rw [← card_neighborFinset_eq_degree, ← hIcard]
  symm
  refine Finset.card_bij (fun i _ ↦ u.permAct (prefixAction hpos π i))
    (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun v hv ↦ ?_)
  · have hne : u z ≠ u i := Ne.symm (Finset.mem_filter.mp hi).2
    have hi0 : i.val ≠ 0 := fun h0 ↦ hne (congrArg u (Fin.ext h0.symm))
    rw [mem_neighborFinset, involutionPermGraph_adj_iff hπ]
    exact ⟨hpos, i, hi0, hne, rfl⟩
  · have hne₁ : u z ≠ u i₁ := Ne.symm (Finset.mem_filter.mp hi₁).2
    have hne₂ : u z ≠ u i₂ := Ne.symm (Finset.mem_filter.mp hi₂).2
    exact involutionPermGraph_unique_index hπ hne₁ hne₂ heq
  · rw [mem_neighborFinset, involutionPermGraph_adj_iff hπ] at hv
    obtain ⟨hpos', i, _, hne, rfl⟩ := hv
    have hh : hpos' = hpos := Subsingleton.elim _ _
    subst hh
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm⟩, rfl⟩

private lemma not_max_index_three_cycle {k ℓ : ℕ} {hpos : 0 < k * ℓ}
    {π : Fin (k * ℓ) → Equiv.Perm (Fin (k * ℓ))} (hπ : IsPrefixInvolution (k * ℓ) π)
    {x y w : MultisetPerm k ℓ} {j₁ j₂ j₃ : Fin (k * ℓ)}
    (hx : x ⟨0, hpos⟩ ≠ x j₁)
    (hy : y = x.permAct (prefixAction hpos π j₁))
    (hw : w = y.permAct (prefixAction hpos π j₂))
    (hx' : x = w.permAct (prefixAction hpos π j₃))
    (hj₂ : j₂ < j₁) (hj₃ : j₃ < j₁) : False := by
  have hval : x j₁ = x ⟨0, hpos⟩ := by
    calc
      x j₁ = w.permAct (prefixAction hpos π j₃) j₁ := congrArg (· j₁) hx'
      _ = w j₁ := by rw [MultisetPerm.permAct_apply, prefixAction_of_lt hπ hj₃]
      _ = y.permAct (prefixAction hpos π j₂) j₁ := congrArg (· j₁) hw
      _ = y j₁ := by rw [MultisetPerm.permAct_apply, prefixAction_of_lt hπ hj₂]
      _ = x.permAct (prefixAction hpos π j₁) j₁ := congrArg (· j₁) hy
      _ = x ⟨0, hpos⟩ := by rw [MultisetPerm.permAct_apply, prefixAction_self hπ j₁]
  exact hx hval.symm

/-- Every `involutionPermGraph k ℓ π` associated to a prefix involution family `π` is triangle-free
(`3 < egirth`) for all `k, ℓ : ℕ`. -/
theorem three_lt_egirth_involutionPermGraph {k ℓ : ℕ}
    {π : Fin (k * ℓ) → Equiv.Perm (Fin (k * ℓ))} (hπ : IsPrefixInvolution (k * ℓ) π) :
    (3 : ℕ∞) < (involutionPermGraph k ℓ π).egirth := by
  rw [three_lt_egirth_iff_forall_adj]
  intro a b c hab hbc hca
  have hab_ne : a ≠ b := hab.ne
  have hbc_ne : b ≠ c := hbc.ne
  have hca_ne : c ≠ a := hca.ne
  rw [involutionPermGraph_adj_iff hπ] at hab hbc hca
  obtain ⟨hpos, i₁, _, ha₁, hb⟩ := hab
  obtain ⟨_, i₂, _, hb₂, hc⟩ := hbc
  obtain ⟨_, i₃, _, hc₃, ha⟩ := hca
  have h₁₂ : i₁ ≠ i₂ := fun h ↦ by
    subst h
    apply hca_ne
    rw [hc, hb, ← MultisetPerm.permAct_mul, prefixAction_mul_self hπ i₁, MultisetPerm.permAct_one]
  have h₂₃ : i₂ ≠ i₃ := fun h ↦ by
    subst h
    apply hab_ne
    rw [ha, hc, ← MultisetPerm.permAct_mul, prefixAction_mul_self hπ i₂, MultisetPerm.permAct_one]
  have h₃₁ : i₃ ≠ i₁ := fun h ↦ by
    subst h
    apply hbc_ne
    rw [hb, ha, ← MultisetPerm.permAct_mul, prefixAction_mul_self hπ i₃, MultisetPerm.permAct_one]
  rcases lt_or_gt_of_ne h₁₂ with h12_lt | h21_lt
  · rcases lt_or_gt_of_ne h₂₃ with h23_lt | h32_lt
    · exact not_max_index_three_cycle hπ hc₃ ha hb hc (lt_trans h12_lt h23_lt) h23_lt
    · exact not_max_index_three_cycle hπ hb₂ hc ha hb h32_lt h12_lt
  · rcases lt_or_gt_of_ne h₃₁ with h31_lt | h13_lt
    · exact not_max_index_three_cycle hπ ha₁ hb hc ha h21_lt h31_lt
    · exact not_max_index_three_cycle hπ hc₃ ha hb hc h13_lt (lt_trans h21_lt h13_lt)

end InvolutionPermGraph

/-! ### 3. Multiset Pancake Permutation Graphs $PC_k^\ell$ -/

section PancakePermGraph

/-- The multiset pancake permutation graph $PC_k^\ell$ on `MultisetPerm k ℓ`, whose edges reverse
prefixes `{0, ..., i}` whenever position `i` carries a symbol distinct from position `0`. -/
def pancakePermGraph (k ℓ : ℕ) : SimpleGraph (MultisetPerm k ℓ) :=
  involutionPermGraph k ℓ (pancakePrefixPerm (k * ℓ))

/-- Definitional unfolding of `pancakePermGraph`. -/
theorem pancakePermGraph_def (k ℓ : ℕ) :
    pancakePermGraph k ℓ = involutionPermGraph k ℓ (pancakePrefixPerm (k * ℓ)) := rfl

/-- Computable decidability of adjacency in `pancakePermGraph k ℓ`. -/
instance instDecidableRelPancakePermGraphAdj (k ℓ : ℕ) :
    DecidableRel (pancakePermGraph k ℓ).Adj :=
  instDecidableRelInvolutionPermGraphAdj k ℓ (pancakePrefixPerm (k * ℓ))

/-- Adjacency characterization for `pancakePermGraph k ℓ`. -/
theorem pancakePermGraph_adj_iff {k ℓ : ℕ} {u v : MultisetPerm k ℓ} :
    (pancakePermGraph k ℓ).Adj u v ↔
      ∃ (hpos : 0 < k * ℓ) (i : Fin (k * ℓ)),
        i.val ≠ 0 ∧ u ⟨0, hpos⟩ ≠ u i ∧
          v = u.permAct (prefixAction hpos (pancakePrefixPerm (k * ℓ)) i) :=
  involutionPermGraph_adj_iff (isPrefixInvolution_pancakePrefixPerm (k * ℓ))

/-- For `0 < k` and `0 < ℓ`, `pancakePermGraph k ℓ` is regular of degree `(k - 1) * ℓ`. -/
theorem isRegularOfDegree_pancakePermGraph {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) :
    (pancakePermGraph k ℓ).IsRegularOfDegree ((k - 1) * ℓ) :=
  isRegularOfDegree_involutionPermGraph hk hℓ (isPrefixInvolution_pancakePrefixPerm (k * ℓ))

/-- Every multiset pancake permutation graph `pancakePermGraph k ℓ` has extended girth strictly
greater than `3`. -/
theorem three_lt_egirth_pancakePermGraph (k ℓ : ℕ) :
    (3 : ℕ∞) < (pancakePermGraph k ℓ).egirth :=
  three_lt_egirth_involutionPermGraph (isPrefixInvolution_pancakePrefixPerm (k * ℓ))

end PancakePermGraph

end Papers.arxiv_2602_09965
