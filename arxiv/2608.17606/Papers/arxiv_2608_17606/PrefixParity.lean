module

public import Papers.arxiv_2608_17606.Defs

import Mathlib.Tactic.FinCases

/-!
# Binary Prefix-Parity Encoding and Weight Formula

Formalizes Section 3 of Hacène Belbachir and Randa Ouchene, *Delannoy--Steinhaus triangles over
$\mathbb{Z}/2\mathbb{Z}$: weight spectrum, balanced triangles, and extremal values*
(`main.tex`):

1. **Binary entry reduction (`entry_zmod_two_eq_sum`, `entry_zmod_two_eq_prefixParity_add`)**:
   uses the oddness of Delannoy coefficients to reduce every binary triangle entry $a_{i, j}$
   over $\mathbb{Z}/2\mathbb{Z}$ to the interval sum $\sum_{k=0}^i a_{j+k} = P_j + P_{j+i+1}$.
2. **Prefix-parity bijection (`prefixParity`, `prefixParityEquiv`)**: defines the prefix-parity
   sequence $P = (P_0, P_1, \ldots, P_n)$ with $P_0 = 0$ and constructs the bijection between
   $(\mathbb{Z}/2\mathbb{Z})^n$ and $\{P \in (\mathbb{Z}/2\mathbb{Z})^{n+1} : P_0 = 0\}$ with
   inverse $a_r = P_r + P_{r+1}$.
3. **Discordant-pair and product weight formula (`weight_eq_card_discordantPairs`,
   `weight_eq_zeroCount_mul`)**: proves that $|D(X)|$ equals the number of discordant index pairs
   $0 \le u < v \le n$ with $P_u \ne P_v$, and hence equals $z(n + 1 - z)$ when $P$ has $z$ zeros
   and $n + 1 - z$ ones, together with the verification on Example 2.2 (`exampleSeq`).

## Main declarations

- `Papers.arxiv_2608_17606.entry_zmod_two_eq_sum`, `prefixParity`, `prefixParity_def`,
  `prefixParity_zero`, `prefixParity_succ`, `prefixParity_castSucc_add_succ`,
  `prefixParity_add_prefixParity_eq_sum`, `entry_zmod_two_eq_prefixParity_add`,
  `entry_zmod_two_eq_one_iff`.
- `Papers.arxiv_2608_17606.prefixParityEquiv`, `prefixParityEquiv_apply`,
  `prefixParityEquiv_symm_apply`.
- `Papers.arxiv_2608_17606.zeroCount`, `zeroCount_def`, `oneCount`, `oneCount_def`,
  `zeroCount_add_oneCount`, `zeroCount_le`, `one_le_zeroCount_prefixParity`, `discordantPairs`,
  `discordantPairs_def`, `triangleIndexEquivOrderedPairs`, `weight_eq_card_discordantPairs`,
  `card_discordantPairs_eq_mul`, `weight_eq_zeroCount_mul`.
- `Papers.arxiv_2608_17606.prefixParity_exampleSeq`,
  `zeroCount_prefixParity_exampleSeq`, `oneCount_prefixParity_exampleSeq`.

## Source correspondence

- `main.tex`, Section 3:
  - Equation (3): `entry_zmod_two_eq_sum`.
  - Prefix-parity definition (Definition 3.1) and bijection $X \leftrightarrow P$: `prefixParity`,
    `prefixParityEquiv`.
  - Proposition 3.2, Equation (4): `weight_eq_card_discordantPairs`,
    `card_discordantPairs_eq_mul`, `weight_eq_zeroCount_mul`.
  - Section 3 remark on Example 2.2: `prefixParity_exampleSeq`,
    `zeroCount_prefixParity_exampleSeq`, `oneCount_prefixParity_exampleSeq`.
-/

@[expose] public section

namespace Papers.arxiv_2608_17606

private lemma zmod_two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod_two_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma zmod_two_add_eq_one_iff (a b : ZMod 2) : a + b = 1 ↔ a ≠ b := by
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;> decide

/-! ### Binary entry formula and prefix-parity sequence -/

/-- Over `ZMod 2`, every valid entry `(i, j)` (`i + j < n`) of `D(X)` reduces to the interval
sum `∑ k : Fin (i + 1), X ⟨j + k.1, ...⟩`. -/
theorem entry_zmod_two_eq_sum {n : ℕ} (X : Fin n → ZMod 2) {i j : ℕ} (hij : i + j < n) :
    entry X i j =
      ∑ k : Fin (i + 1), X ⟨j + k.1, by have hk := k.isLt; omega⟩ := by
  rw [entry_eq_sum_delannoyTri X hij]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : k.1 ≤ i := Nat.lt_succ_iff.mp k.isLt
  rw [delannoyTri_cast_zmod_two hk, one_mul]

/-- The prefix-parity sequence `P : Fin (n + 1) → ZMod 2` associated with `X : Fin n → ZMod 2`,
defined by `P 0 = 0` and `P r = ∑ h < r, X h`. -/
def prefixParity {n : ℕ} (X : Fin n → ZMod 2) (r : Fin (n + 1)) : ZMod 2 :=
  ∑ h : Fin r.1, X ⟨h.1, by have hh := h.isLt; omega⟩

/-- Definitional unfolding lemma for `prefixParity`. -/
theorem prefixParity_def {n : ℕ} (X : Fin n → ZMod 2) (r : Fin (n + 1)) :
    prefixParity X r =
      ∑ h : Fin r.1, X ⟨h.1, by have hh := h.isLt; omega⟩ :=
  rfl

@[simp, grind =]
theorem prefixParity_zero {n : ℕ} (X : Fin n → ZMod 2) : prefixParity X 0 = 0 := by
  rw [prefixParity_def]
  exact Fin.sum_univ_zero _

/-- Step relation for `prefixParity`: `P (r + 1) = P r + X r`. -/
theorem prefixParity_succ {n : ℕ} (X : Fin n → ZMod 2) (r : Fin n) :
    prefixParity X r.succ = prefixParity X r.castSucc + X r := by
  rw [prefixParity_def, prefixParity_def]
  change (∑ h : Fin (r.1 + 1), X ⟨h.1, by have hh := h.isLt; omega⟩) =
    (∑ h : Fin r.1, X ⟨h.1, by have hh := h.isLt; omega⟩) + X r
  rw [Fin.sum_univ_castSucc]
  rfl

/-- Difference recovery for `prefixParity`: `P r + P (r + 1) = X r`. -/
theorem prefixParity_castSucc_add_succ {n : ℕ} (X : Fin n → ZMod 2) (r : Fin n) :
    prefixParity X r.castSucc + prefixParity X r.succ = X r := by
  rw [prefixParity_succ, ← add_assoc, zmod_two_add_self, zero_add]

private lemma prefixParity_add_prefixParity_aux {n : ℕ} (X : Fin n → ZMod 2) (u : Fin (n + 1)) :
    ∀ (d : ℕ) (v : Fin (n + 1)) (huv : u ≤ v) (_ : v.1 - u.1 = d),
      prefixParity X u + prefixParity X v =
        ∑ k : Fin d, X ⟨u.1 + k.1, by have hk := k.isLt; omega⟩
  | 0, v, huv, hd => by
    have huv_eq : u = v := Fin.ext (by have := Fin.le_def.mp huv; omega)
    subst huv_eq
    rw [zmod_two_add_self, Fin.sum_univ_zero]
  | d + 1, v, huv, hd => by
    have huv_lt : u.1 < v.1 := by have := Fin.le_def.mp huv; omega
    let v' : Fin n := ⟨v.1 - 1, by have := v.isLt; omega⟩
    have hv_eq : v'.succ = v := Fin.ext (by dsimp [v']; omega)
    have hv'_le : u ≤ v'.castSucc := Fin.le_def.mpr (by dsimp [v']; omega)
    have hdiff : v'.castSucc.1 - u.1 = d := by dsimp [v']; omega
    have ih := prefixParity_add_prefixParity_aux X u d v'.castSucc hv'_le hdiff
    have hv_step : prefixParity X v = prefixParity X v'.castSucc + X v' := by
      rw [← hv_eq, prefixParity_succ]
    rw [hv_step, ← add_assoc, ih]
    rw [Fin.sum_univ_castSucc (n := d)
      (fun k : Fin (d + 1) ↦
        X ⟨u.1 + k.1, by have hk := k.isLt; have hv := v.isLt; omega⟩)]
    congr 1
    congr 1
    ext
    dsimp [v']
    omega

/-- Telescoping interval sum in `ZMod 2`: for `u ≤ v` in `Fin (n + 1)`,
`P u + P v = ∑ k : Fin (v.1 - u.1), X ⟨u.1 + k.1, ...⟩`. -/
theorem prefixParity_add_prefixParity_eq_sum {n : ℕ} (X : Fin n → ZMod 2)
    {u v : Fin (n + 1)} (huv : u ≤ v) :
    prefixParity X u + prefixParity X v =
      ∑ k : Fin (v.1 - u.1), X ⟨u.1 + k.1, by have hk := k.isLt; omega⟩ :=
  prefixParity_add_prefixParity_aux X u (v.1 - u.1) v huv rfl

/-- Prefix-parity representation of any valid entry `(i, j)` (`i + j < n`):
`a_{i, j} = P j + P (j + i + 1)`. -/
theorem entry_zmod_two_eq_prefixParity_add {n : ℕ} (X : Fin n → ZMod 2)
    {i j : ℕ} (hij : i + j < n) :
    entry X i j =
      prefixParity X ⟨j, by omega⟩ + prefixParity X ⟨j + i + 1, by omega⟩ := by
  have huv : (⟨j, by omega⟩ : Fin (n + 1)) ≤ ⟨j + i + 1, by omega⟩ :=
    Fin.le_def.mpr (by dsimp; omega)
  rw [entry_zmod_two_eq_sum X hij, prefixParity_add_prefixParity_eq_sum X huv]
  let e : Fin (i + 1) ≃ Fin ((⟨j + i + 1, by omega⟩ : Fin (n + 1)).1 -
      (⟨j, by omega⟩ : Fin (n + 1)).1) :=
    finCongr (by dsimp; omega)
  refine Fintype.sum_equiv e _ _ fun k ↦ ?_
  rfl

/-- An entry `a_{i, j}` (`i + j < n`) equals `1` if and only if `P j ≠ P (j + i + 1)`. -/
theorem entry_zmod_two_eq_one_iff {n : ℕ} (X : Fin n → ZMod 2)
    {i j : ℕ} (hij : i + j < n) :
    entry X i j = 1 ↔
      prefixParity X ⟨j, by omega⟩ ≠ prefixParity X ⟨j + i + 1, by omega⟩ := by
  rw [entry_zmod_two_eq_prefixParity_add X hij, zmod_two_add_eq_one_iff]

/-! ### Bijection between binary sequences and prefix-parity sequences -/

/-- The bijection `X ↦ P` between binary sequences `Fin n → ZMod 2` and binary sequences
`P : Fin (n + 1) → ZMod 2` satisfying `P 0 = 0`, with inverse `r ↦ P r + P (r + 1)`. -/
def prefixParityEquiv (n : ℕ) :
    (Fin n → ZMod 2) ≃ { P : Fin (n + 1) → ZMod 2 // P 0 = 0 } where
  toFun X := ⟨prefixParity X, prefixParity_zero X⟩
  invFun P r := P.1 r.castSucc + P.1 r.succ
  left_inv X := funext fun r ↦ prefixParity_castSucc_add_succ X r
  right_inv P := Subtype.ext <| funext fun r ↦ by
    dsimp only
    induction r using Fin.induction with
    | zero => exact (prefixParity_zero _).trans P.2.symm
    | succ i ih =>
      rw [prefixParity_succ, ih, ← add_assoc, zmod_two_add_self, zero_add]

@[simp, grind =]
theorem prefixParityEquiv_apply (n : ℕ) (X : Fin n → ZMod 2) :
    (prefixParityEquiv n X).1 = prefixParity X :=
  rfl

@[simp, grind =]
theorem prefixParityEquiv_symm_apply (n : ℕ)
    (P : { P : Fin (n + 1) → ZMod 2 // P 0 = 0 }) (r : Fin n) :
    (prefixParityEquiv n).symm P r = P.1 r.castSucc + P.1 r.succ :=
  rfl

/-! ### Discordant pairs and the fundamental weight identity -/

/-- Number of zeros in a sequence `P : Fin (n + 1) → ZMod 2`. -/
def zeroCount {n : ℕ} (P : Fin (n + 1) → ZMod 2) : ℕ :=
  (Finset.univ.filter fun r ↦ P r = 0).card

/-- Definitional unfolding lemma for `zeroCount`. -/
theorem zeroCount_def {n : ℕ} (P : Fin (n + 1) → ZMod 2) :
    zeroCount P = (Finset.univ.filter fun r ↦ P r = 0).card :=
  rfl

/-- Number of ones in a sequence `P : Fin (n + 1) → ZMod 2`. -/
def oneCount {n : ℕ} (P : Fin (n + 1) → ZMod 2) : ℕ :=
  (Finset.univ.filter fun r ↦ P r = 1).card

/-- Definitional unfolding lemma for `oneCount`. -/
theorem oneCount_def {n : ℕ} (P : Fin (n + 1) → ZMod 2) :
    oneCount P = (Finset.univ.filter fun r ↦ P r = 1).card :=
  rfl

/-- The counts of zeros and ones in `P : Fin (n + 1) → ZMod 2` sum to `n + 1`. -/
theorem zeroCount_add_oneCount {n : ℕ} (P : Fin (n + 1) → ZMod 2) :
    zeroCount P + oneCount P = n + 1 := by
  rw [zeroCount_def, oneCount_def]
  have hpart : (Finset.univ.filter fun r ↦ P r = 1) = Finset.univ.filter fun r ↦ ¬ P r = 0 := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod_two_cases (P r) with h0 | h1
    · rw [h0]
      exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd rfl h⟩
    · rw [h1]
      exact ⟨fun _ h ↦ absurd h (by decide), fun _ ↦ rfl⟩
  rw [hpart, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

/-- Upper bound `zeroCount P ≤ n + 1`. -/
theorem zeroCount_le {n : ℕ} (P : Fin (n + 1) → ZMod 2) : zeroCount P ≤ n + 1 := by
  have h := zeroCount_add_oneCount P
  omega

/-- Because `prefixParity X 0 = 0`, every prefix-parity sequence contains at least one zero. -/
theorem one_le_zeroCount_prefixParity {n : ℕ} (X : Fin n → ZMod 2) :
    1 ≤ zeroCount (prefixParity X) := by
  rw [zeroCount_def]
  exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, prefixParity_zero X⟩⟩

/-- The finite set of discordant pairs `(u, v)` (`u < v`, `P u ≠ P v`) in `Fin (n + 1)`. -/
def discordantPairs {n : ℕ} (P : Fin (n + 1) → ZMod 2) :
    Finset (Fin (n + 1) × Fin (n + 1)) :=
  Finset.univ.filter fun uv ↦ uv.1 < uv.2 ∧ P uv.1 ≠ P uv.2

/-- Definitional unfolding lemma for `discordantPairs`. -/
theorem discordantPairs_def {n : ℕ} (P : Fin (n + 1) → ZMod 2) :
    discordantPairs P = Finset.univ.filter fun uv ↦ uv.1 < uv.2 ∧ P uv.1 ≠ P uv.2 :=
  rfl

/-- Explicit bijection `(i, j) ↔ (u, v)` (`u = j`, `v = j + i + 1`; inverse `j = u`,
`i = v - u - 1`) between valid triangle entries and strictly increasing pairs in
`Fin (n + 1)`. -/
def triangleIndexEquivOrderedPairs (n : ℕ) :
    TriangleIndex n ≃ { uv : Fin (n + 1) × Fin (n + 1) // uv.1 < uv.2 } where
  toFun p :=
    ⟨(⟨p.1.2.1, by have := p.2; omega⟩, ⟨p.1.2.1 + p.1.1.1 + 1, by have := p.2; omega⟩),
      Fin.lt_def.mpr (by dsimp; omega)⟩
  invFun uv :=
    ⟨(⟨uv.1.2.1 - uv.1.1.1 - 1, by
        have hlt := Fin.lt_def.mp uv.2
        have hv := uv.1.2.isLt
        omega⟩,
      ⟨uv.1.1.1, by
        have hlt := Fin.lt_def.mp uv.2
        have hv := uv.1.2.isLt
        omega⟩),
      by
        have hlt := Fin.lt_def.mp uv.2
        have hv := uv.1.2.isLt
        change (uv.1.2.1 - uv.1.1.1 - 1) + uv.1.1.1 < n
        omega⟩
  left_inv p := by
    ext <;> dsimp; omega
  right_inv uv := by
    have hlt := Fin.lt_def.mp uv.2
    ext <;> dsimp; omega

/-- Discordant-pair representation of the triangle weight:
`|D(X)| = #{(u, v) : 0 ≤ u < v ≤ n, P_u ≠ P_v}`. -/
theorem weight_eq_card_discordantPairs {n : ℕ} (X : Fin n → ZMod 2) :
    weight X = (discordantPairs (prefixParity X)).card := by
  rw [weight_def, triangleWeight_def, discordantPairs_def]
  refine Finset.card_bij
    (fun p _ ↦ (triangleIndexEquivOrderedPairs n p).1) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [triangle_apply, entry_zmod_two_eq_one_iff X p.2] at hp
    exact ⟨(triangleIndexEquivOrderedPairs n p).2, hp⟩
  · intro p₁ _ p₂ _ h
    exact (triangleIndexEquivOrderedPairs n).injective (Subtype.ext h)
  · intro uv huv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv
    let p := (triangleIndexEquivOrderedPairs n).symm ⟨uv, huv.1⟩
    refine ⟨p, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩
      rw [triangle_apply, entry_zmod_two_eq_one_iff X p.2]
      have hp_eq := (triangleIndexEquivOrderedPairs n).apply_symm_apply ⟨uv, huv.1⟩
      have h1 : (⟨(p.1.2 : ℕ), by have := p.2; omega⟩ : Fin (n + 1)) = uv.1 :=
        congrArg (fun q ↦ q.1.1) hp_eq
      have h2 : (⟨(p.1.2 : ℕ) + (p.1.1 : ℕ) + 1, by have := p.2; omega⟩ : Fin (n + 1)) = uv.2 :=
        congrArg (fun q ↦ q.1.2) hp_eq
      rw [h1, h2]
      exact huv.2
    · exact congrArg Subtype.val ((triangleIndexEquivOrderedPairs n).apply_symm_apply ⟨uv, huv.1⟩)

/-- For every binary sequence `P : Fin (n + 1) → ZMod 2`, the number of discordant increasing
pairs equals `zeroCount P * (n + 1 - zeroCount P)`. -/
theorem card_discordantPairs_eq_mul {n : ℕ} (P : Fin (n + 1) → ZMod 2) :
    (discordantPairs P).card = zeroCount P * (n + 1 - zeroCount P) := by
  have hone : oneCount P = n + 1 - zeroCount P := by
    have hsum := zeroCount_add_oneCount P
    omega
  rw [← hone, zeroCount_def, oneCount_def, ← Finset.card_product, discordantPairs_def]
  refine (Finset.card_bij (s := (Finset.univ.filter fun r ↦ P r = 0) ×ˢ
      (Finset.univ.filter fun r ↦ P r = 1))
    (t := Finset.univ.filter fun uv ↦ uv.1 < uv.2 ∧ P uv.1 ≠ P uv.2)
    (fun ab _ ↦ if ab.1 < ab.2 then (ab.1, ab.2) else (ab.2, ab.1)) ?_ ?_ ?_).symm
  · intro ab hab
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
    rcases hab with ⟨ha, hb⟩
    have hne : ab.1 ≠ ab.2 := fun h ↦ by
      rw [h] at ha
      rw [ha] at hb
      exact absurd hb (by decide)
    split_ifs with hlt
    · refine ⟨hlt, ?_⟩
      rw [ha, hb]
      decide
    · refine ⟨lt_of_le_of_ne (not_lt.mp hlt) hne.symm, ?_⟩
      rw [ha, hb]
      decide
  · intro ab₁ hab₁ ab₂ hab₂ h
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hab₁ hab₂
    by_cases h1 : ab₁.1 < ab₁.2 <;> by_cases h2 : ab₂.1 < ab₂.2
    · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at h
      exact Prod.ext h.1 h.2
    · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at h
      exfalso
      have hbad : P ab₁.1 = P ab₂.2 := congrArg P h.1
      rw [hab₁.1, hab₂.2] at hbad
      exact absurd hbad (by decide)
    · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at h
      exfalso
      have hbad : P ab₁.2 = P ab₂.1 := congrArg P h.1
      rw [hab₁.2, hab₂.1] at hbad
      exact absurd hbad (by decide)
    · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
  · intro uv huv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv
    rcases huv with ⟨hlt, hne⟩
    rcases zmod_two_cases (P uv.1) with hu0 | hu1 <;> rcases zmod_two_cases (P uv.2) with hv0 | hv1
    · exfalso; exact hne (hu0.trans hv0.symm)
    · refine ⟨(uv.1, uv.2), ?_, ?_⟩
      · simp [Finset.mem_product, hu0, hv1]
      · simp [hlt]
    · refine ⟨(uv.2, uv.1), ?_, ?_⟩
      · simp [Finset.mem_product, hu1, hv0]
      · simp [not_lt.mpr hlt.le]
    · exfalso; exact hne (hu1.trans hv1.symm)

/-- Fundamental weight identity: if the prefix-parity sequence `prefixParity X` contains `z`
zeros, then `|D(X)| = z * (n + 1 - z)`. -/
theorem weight_eq_zeroCount_mul {n : ℕ} (X : Fin n → ZMod 2) :
    weight X = zeroCount (prefixParity X) * (n + 1 - zeroCount (prefixParity X)) := by
  rw [weight_eq_card_discordantPairs, card_discordantPairs_eq_mul]

/-! ### Prefix-parity verification on Example 2.2 -/

/-- For `exampleSeq = (1, 0, 1, 1, 0)`, the prefix-parity sequence is `(0, 1, 1, 0, 1, 1)`. -/
theorem prefixParity_exampleSeq :
    prefixParity exampleSeq = ![0, 1, 1, 0, 1, 1] := by
  decide

/-- The prefix-parity sequence of `exampleSeq` contains `2` zeros. -/
theorem zeroCount_prefixParity_exampleSeq :
    zeroCount (prefixParity exampleSeq) = 2 := by
  decide

/-- The prefix-parity sequence of `exampleSeq` contains `4` ones. -/
theorem oneCount_prefixParity_exampleSeq :
    oneCount (prefixParity exampleSeq) = 4 := by
  decide

end Papers.arxiv_2608_17606

end
