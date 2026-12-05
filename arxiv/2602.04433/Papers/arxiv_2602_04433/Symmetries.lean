module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild, "New upper
   bounds for the period of a negative orientable sequence", arXiv:2602.04433 (v3),
   https://arxiv.org/abs/2602.04433. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04433.Defs

/-!
# Negative Orientable Sequences: Tuple Symmetries and Prefix/Suffix Vertices

Symmetry predicates on $k$-ary $n$-tuples `DeBruijnVertex (ZMod k) n` and prefix/suffix maps
connecting $n$-tuples with $(n - 1)$-tuples, from Mitchell and Wild,
*New upper bounds for the period of a negative orientable sequence* (`arXiv:2602.04433v3`).

## Main declarations

* `Papers.arxiv_2602_04433.IsNegasymmetric`: `negRevTuple u = u`
* `Papers.arxiv_2602_04433.IsUniform`: all coordinates equal
* `Papers.arxiv_2602_04433.IsAlternating`: alternating between two distinct constants `c₀ ≠ c₁`
* `Papers.arxiv_2602_04433.IsNegativelyAlternating`: consecutive entries satisfy `u_{i+1} = -u_i`
* `Papers.arxiv_2602_04433.isUniform_of_isNegativelyAlternating_iff_zero_or_half`: Remark 2.2
* `Papers.arxiv_2602_04433.prefixVertex`, `Papers.arxiv_2602_04433.suffixVertex`,
  `Papers.arxiv_2602_04433.mkOfPrefixSuffix`
* `Papers.arxiv_2602_04433.IsLeftSns`, `Papers.arxiv_2602_04433.IsRightSns`

## Source correspondence

* `Better_new_NOS_bounds_final_corrected_arXiv_w_bbl.tex`:
  Preliminaries (basic definitions, tuple symmetries, and Remark 2.2 for
  `Papers.arxiv_2602_04433.isUniform_of_isNegativelyAlternating_iff_zero_or_half`).

## Formalization notes

None for the definitions in this module.
-/

public section

namespace Papers.arxiv_2602_04433

section TupleSymmetries

/-- A $k$-ary $n$-tuple $\mathbf{u}$ is *negasymmetric* if $\mathbf{u} = -\mathbf{u}^R$,
equivalently $u_i = -u_{n-1-i}$ for all $0 \le i < n$. -/
@[expose] def IsNegasymmetric {k n : ℕ} (u : DeBruijnVertex (ZMod k) n) : Prop :=
  negRevTuple u = u

/-- Definitional unfolding of `IsNegasymmetric`. -/
theorem isNegasymmetric_def {k n : ℕ} (u : DeBruijnVertex (ZMod k) n) :
    IsNegasymmetric u = (negRevTuple u = u) :=
  rfl

/-- Logical characterization of `IsNegasymmetric`. -/
@[grind =]
theorem isNegasymmetric_iff {k n : ℕ} {u : DeBruijnVertex (ZMod k) n} :
    IsNegasymmetric u ↔ negRevTuple u = u :=
  Iff.rfl

/-- Coordinatewise characterization of `IsNegasymmetric`. -/
theorem isNegasymmetric_iff_forall_getElem {k n : ℕ} {u : DeBruijnVertex (ZMod k) n} :
    IsNegasymmetric u ↔
      ∀ (i : ℕ) (hi : i < n),
        u.val[i]'(by rw [u.length_val]; exact hi) =
          -(u.val[n - 1 - i]'(by rw [u.length_val]; omega)) := by
  rw [isNegasymmetric_iff, DeBruijnVertex.ext_iff, List.ext_getElem_iff]
  simp only [negRevTuple_val, List.length_map, List.length_reverse, u.length_val, true_and]
  refine ⟨fun h i hi ↦ ?_, fun h i hi₁ hi₂ ↦ ?_⟩
  · have h' := h i (by simpa [u.length_val] using hi) (by simpa [u.length_val] using hi)
    simp only [List.getElem_map, List.getElem_reverse, u.length_val] at h'
    exact h'.symm
  · have h' := (h i hi₂).symm
    simp only [List.getElem_map, List.getElem_reverse, u.length_val]
    exact h'

/-- Decidability of `IsNegasymmetric`. -/
instance instDecidablePredIsNegasymmetric (k n : ℕ) :
    DecidablePred (IsNegasymmetric (k := k) (n := n)) :=
  fun u ↦ inferInstanceAs (Decidable (negRevTuple u = u))

/-- `negRevTuple u` is negasymmetric if and only if `u` is negasymmetric. -/
@[simp]
theorem isNegasymmetric_negRevTuple_iff {k n : ℕ} {u : DeBruijnVertex (ZMod k) n} :
    IsNegasymmetric (negRevTuple u) ↔ IsNegasymmetric u := by
  simp only [isNegasymmetric_iff, negRevTuple_negRevTuple, eq_comm]

/-- A negative orientable sequence cannot contain any negasymmetric $n$-tuple. -/
theorem IsNegOrientableSeq.not_isNegasymmetric_biSliceVertex {k n m : ℕ} {s : ℤ → ZMod k}
    (hs : IsNegOrientableSeq n m s) (i : ℤ) : ¬ IsNegasymmetric (biSliceVertex s i n) := by
  intro hneg
  exact hs.ne_negRevTuple i i hneg.symm

/-- A $k$-ary $n$-tuple $\mathbf{a}$ is *uniform* if $a_i = a_j$ for all
$i, j \in \{0, \dots, n - 1\}$. -/
@[expose] def IsUniform {k n : ℕ} (u : DeBruijnVertex (ZMod k) n) : Prop :=
  ∀ (i j : ℕ) (hi : i < n) (hj : j < n),
    u.val[i]'(by rw [u.length_val]; exact hi) = u.val[j]'(by rw [u.length_val]; exact hj)

/-- Definitional unfolding of `IsUniform`. -/
theorem isUniform_def {k n : ℕ} (u : DeBruijnVertex (ZMod k) n) :
    IsUniform u =
      (∀ (i j : ℕ) (hi : i < n) (hj : j < n),
        u.val[i]'(by rw [u.length_val]; exact hi) = u.val[j]'(by rw [u.length_val]; exact hj)) :=
  rfl

/-- Coordinatewise characterization of `IsUniform`. -/
theorem isUniform_iff_forall_getElem {k n : ℕ} {u : DeBruijnVertex (ZMod k) n} :
    IsUniform u ↔
      ∀ (i j : ℕ) (hi : i < n) (hj : j < n),
        u.val[i]'(by rw [u.length_val]; exact hi) = u.val[j]'(by rw [u.length_val]; exact hj) :=
  Iff.rfl

/-- Adjacent-coordinate characterization of `IsUniform`. -/
theorem isUniform_iff_forall_succ {k n : ℕ} {u : DeBruijnVertex (ZMod k) n} :
    IsUniform u ↔
      ∀ (i : ℕ) (hi : i + 1 < n),
        u.val[i + 1]'(by rw [u.length_val]; exact hi) =
          u.val[i]'(by rw [u.length_val]; omega) := by
  refine ⟨fun h i hi ↦ h (i + 1) i hi (by omega), fun h i j hi hj ↦ ?_⟩
  have hstep : ∀ (d x : ℕ) (hxd : x + d < n),
      u.val[x + d]'(by rw [u.length_val]; exact hxd) =
        u.val[x]'(by rw [u.length_val]; omega) := by
    intro d
    induction d with
    | zero => intro x _; rfl
    | succ d ih =>
      intro x hx
      have h1 : u.val[x + d + 1]'(by rw [u.length_val]; exact hx) =
          u.val[x + d]'(by rw [u.length_val]; omega) := h (x + d) hx
      exact h1.trans (ih x (by omega))
  rcases le_total i j with hij | hij
  · have hd := hstep (j - i) i (by omega)
    have heq : i + (j - i) = j := Nat.add_sub_cancel' hij
    have heq' : u.val[i + (j - i)]'(by rw [u.length_val]; omega) =
        u.val[j]'(by rw [u.length_val]; exact hj) := by
      congr 1
    exact (heq'.symm.trans hd).symm
  · have hd := hstep (i - j) j (by omega)
    have heq : j + (i - j) = i := Nat.add_sub_cancel' hij
    have heq' : u.val[j + (i - j)]'(by rw [u.length_val]; omega) =
        u.val[i]'(by rw [u.length_val]; exact hi) := by
      congr 1
    exact heq'.symm.trans hd

/-- Uniformity on nonempty $n$-tuples is equivalent to agreeing with `u[0]` at all positions. -/
theorem isUniform_iff_eq_zero {k n : ℕ} (hn : 1 ≤ n) {u : DeBruijnVertex (ZMod k) n} :
    IsUniform u ↔
      ∀ (i : ℕ) (hi : i < n),
        u.val[i]'(by rw [u.length_val]; exact hi) =
          u.val[0]'(by rw [u.length_val]; exact hn) :=
  ⟨fun h i hi ↦ h i 0 hi hn, fun h i j hi hj ↦ (h i hi).trans (h j hj).symm⟩

/-- Decidability of `IsUniform`. -/
instance instDecidablePredIsUniform (k n : ℕ) :
    DecidablePred (IsUniform (k := k) (n := n)) := fun u ↦
  decidable_of_iff
    (∀ i : Fin n, ∀ j : Fin n,
      u.val[i.1]'(by rw [u.length_val]; exact i.2) =
        u.val[j.1]'(by rw [u.length_val]; exact j.2))
    ⟨fun h i j hi hj ↦ h ⟨i, hi⟩ ⟨j, hj⟩, fun h i j ↦ h i.1 j.1 i.2 j.2⟩

/-- Every $1$-tuple is uniform. -/
theorem isUniform_one {k : ℕ} (u : DeBruijnVertex (ZMod k) 1) : IsUniform u := by
  intro i j hi hj
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 0 := by omega
  rfl

/-- `negRevTuple u` is uniform if and only if `u` is uniform. -/
@[simp]
theorem isUniform_negRevTuple_iff {k n : ℕ} {u : DeBruijnVertex (ZMod k) n} :
    IsUniform (negRevTuple u) ↔ IsUniform u := by
  refine ⟨fun h i j hi hj ↦ ?_, fun h i j hi hj ↦ ?_⟩
  · have h' := h (n - 1 - i) (n - 1 - j) (by omega) (by omega)
    rw [negRevTuple_getElem _ (by omega), negRevTuple_getElem _ (by omega)] at h'
    have hs := neg_inj.mp h'
    have hi' : n - 1 - (n - 1 - i) = i := by omega
    have hj' : n - 1 - (n - 1 - j) = j := by omega
    simpa [hi', hj'] using hs
  · rw [negRevTuple_getElem _ hi, negRevTuple_getElem _ hj]
    exact congrArg (-·) (h (n - 1 - i) (n - 1 - j) (by omega) (by omega))

/-- For `1 ≤ n`, a uniform $n$-tuple is negasymmetric if and only if its constant entry `a`
satisfies `2 * a = 0`. -/
theorem isNegasymmetric_of_isUniform_iff {k n : ℕ} (hn : 1 ≤ n)
    {u : DeBruijnVertex (ZMod k) n} (hu : IsUniform u) :
    IsNegasymmetric u ↔
      (2 : ZMod k) * (u.val[0]'(by rw [u.length_val]; exact hn)) = 0 := by
  rw [isNegasymmetric_iff_forall_getElem]
  have heq : (2 : ZMod k) * (u.val[0]'(by rw [u.length_val]; exact hn)) = 0 ↔
      u.val[0]'(by rw [u.length_val]; exact hn) =
        -(u.val[0]'(by rw [u.length_val]; exact hn)) := by
    rw [two_mul, add_eq_zero_iff_eq_neg]
  rw [heq]
  refine ⟨fun h ↦ ?_, fun h i hi ↦ ?_⟩
  · have h0 := h 0 hn
    rwa [hu (n - 1 - 0) 0 (by omega) hn] at h0
  · rw [hu i 0 hi hn, hu (n - 1 - i) 0 (by omega) hn]
    exact h

/-- A $k$-ary $n$-tuple $\mathbf{u}$ ($n \ge 2$) is *alternating* if there exist
$c_0 \ne c_1$ in $\mathbb{Z}_k$ such that $u_{2i} = c_0$ and $u_{2i+1} = c_1$ for all $i$. -/
@[expose] def IsAlternating {k n : ℕ} (u : DeBruijnVertex (ZMod k) n) : Prop :=
  2 ≤ n ∧ ∃ c₀ c₁ : ZMod k, c₀ ≠ c₁ ∧
    ∀ (i : ℕ) (hi : i < n),
      u.val[i]'(by rw [u.length_val]; exact hi) = if i % 2 = 0 then c₀ else c₁

/-- Definitional unfolding of `IsAlternating`. -/
theorem isAlternating_def {k n : ℕ} (u : DeBruijnVertex (ZMod k) n) :
    IsAlternating u =
      (2 ≤ n ∧ ∃ c₀ c₁ : ZMod k, c₀ ≠ c₁ ∧
        ∀ (i : ℕ) (hi : i < n),
          u.val[i]'(by rw [u.length_val]; exact hi) = if i % 2 = 0 then c₀ else c₁) :=
  rfl

/-- Characterization of `IsAlternating` in terms of even and odd indices `2 * i` and `2 * i + 1`. -/
theorem isAlternating_iff_two_mul {k n : ℕ} {u : DeBruijnVertex (ZMod k) n} :
    IsAlternating u ↔
      2 ≤ n ∧ ∃ c₀ c₁ : ZMod k, c₀ ≠ c₁ ∧
        (∀ (i : ℕ) (hi : 2 * i < n),
          u.val[2 * i]'(by rw [u.length_val]; exact hi) = c₀) ∧
        (∀ (i : ℕ) (hi : 2 * i + 1 < n),
          u.val[2 * i + 1]'(by rw [u.length_val]; exact hi) = c₁) := by
  refine and_congr Iff.rfl (exists₂_congr fun c₀ c₁ ↦ and_congr Iff.rfl ⟨fun h ↦ ⟨?_, ?_⟩, ?_⟩)
  · intro i hi
    simpa [Nat.mul_mod_right] using h (2 * i) hi
  · intro i hi
    have hmod : (2 * i + 1) % 2 = 1 := by omega
    simpa [hmod] using h (2 * i + 1) hi
  · rintro ⟨he, ho⟩ i hi
    rcases Nat.even_or_odd i with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hij : i = 2 * j := by omega
      subst hij
      simpa [Nat.mul_mod_right] using he j hi
    · have hij : i = 2 * j + 1 := by omega
      subst hij
      have hmod : (2 * j + 1) % 2 = 1 := by omega
      simpa [hmod] using ho j hi

/-- Decidable coordinate characterization of `IsAlternating`: `2 ≤ n`, `u[0] ≠ u[1]`, and every
entry equals `u[0]` at even indices and `u[1]` at odd indices. -/
theorem isAlternating_iff_getElem {k n : ℕ} {u : DeBruijnVertex (ZMod k) n} :
    IsAlternating u ↔
      ∃ hn : 2 ≤ n,
        u.val[0]'(by rw [u.length_val]; omega) ≠ u.val[1]'(by rw [u.length_val]; omega) ∧
        ∀ (i : ℕ) (hi : i < n),
          u.val[i]'(by rw [u.length_val]; exact hi) =
            if i % 2 = 0 then u.val[0]'(by rw [u.length_val]; omega)
            else u.val[1]'(by rw [u.length_val]; omega) := by
  constructor
  · rintro ⟨hn, c₀, c₁, hne, hall⟩
    have h0 := hall 0 (by omega)
    have h1 := hall 1 (by omega)
    simp only [Nat.zero_mod, ↓reduceIte] at h0
    simp only [show (1 : ℕ) % 2 = 1 by decide, one_ne_zero, ↓reduceIte] at h1
    refine ⟨hn, ?_, fun i hi ↦ ?_⟩
    · rwa [h0, h1]
    · rw [hall i hi, h0, h1]
  · rintro ⟨hn, hne, hall⟩
    exact ⟨hn, _, _, hne, hall⟩

/-- Decidability of `IsAlternating`. -/
instance instDecidablePredIsAlternating (k n : ℕ) :
    DecidablePred (IsAlternating (k := k) (n := n)) := fun u ↦
  if hn : 2 ≤ n then
    decidable_of_iff
      (u.val[0]'(by rw [u.length_val]; omega) ≠ u.val[1]'(by rw [u.length_val]; omega) ∧
        ∀ i : Fin n,
          u.val[i.1]'(by rw [u.length_val]; exact i.2) =
            if i.1 % 2 = 0 then u.val[0]'(by rw [u.length_val]; omega)
            else u.val[1]'(by rw [u.length_val]; omega))
      (by
        rw [isAlternating_iff_getElem]
        exact ⟨fun h ↦ ⟨hn, h.1, fun i hi ↦ h.2 ⟨i, hi⟩⟩,
          fun ⟨_, hne, hall⟩ ↦ ⟨hne, fun i ↦ hall i.1 i.2⟩⟩)
  else
    isFalse fun h ↦ hn h.1

/-- An alternating $n$-tuple is never uniform. -/
theorem IsAlternating.not_isUniform {k n : ℕ} {u : DeBruijnVertex (ZMod k) n}
    (hu : IsAlternating u) : ¬ IsUniform u := by
  obtain ⟨hn, hne, _⟩ := isAlternating_iff_getElem.mp hu
  intro hunif
  exact hne (hunif 0 1 (by omega) (by omega))

/-- `negRevTuple u` is alternating if and only if `u` is alternating. -/
@[simp]
theorem isAlternating_negRevTuple_iff {k n : ℕ} {u : DeBruijnVertex (ZMod k) n} :
    IsAlternating (negRevTuple u) ↔ IsAlternating u := by
  suffices h : ∀ v : DeBruijnVertex (ZMod k) n, IsAlternating v → IsAlternating (negRevTuple v) from
    ⟨fun hv ↦ negRevTuple_negRevTuple u ▸ h (negRevTuple u) hv, h u⟩
  rintro v ⟨hn, c₀, c₁, hne, hall⟩
  refine ⟨hn, ?_⟩
  rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · refine ⟨-c₁, -c₀, fun h ↦ hne (neg_inj.mp h.symm), fun i hi ↦ ?_⟩
    rw [negRevTuple_getElem v hi, hall (r + r - 1 - i) (by omega)]
    have hpar : (r + r - 1 - i) % 2 = 0 ↔ i % 2 ≠ 0 := by omega
    split_ifs <;> first | rfl | exfalso; omega
  · refine ⟨-c₀, -c₁, fun h ↦ hne (neg_inj.mp h), fun i hi ↦ ?_⟩
    rw [negRevTuple_getElem v hi, hall (2 * r + 1 - 1 - i) (by omega)]
    have hpar : (2 * r + 1 - 1 - i) % 2 = 0 ↔ i % 2 = 0 := by omega
    split_ifs <;> first | rfl | exfalso; omega

/-- A $k$-ary $n$-tuple $\mathbf{u}$ is *negatively-alternating* if
$u_{i+1} = -u_i$ for every $0 \le i \le n - 2$. -/
@[expose] def IsNegativelyAlternating {k n : ℕ} (u : DeBruijnVertex (ZMod k) n) : Prop :=
  ∀ (i : ℕ) (hi : i + 1 < n),
    u.val[i + 1]'(by rw [u.length_val]; exact hi) =
      -(u.val[i]'(by rw [u.length_val]; omega))

/-- Definitional unfolding of `IsNegativelyAlternating`. -/
theorem isNegativelyAlternating_def {k n : ℕ} (u : DeBruijnVertex (ZMod k) n) :
    IsNegativelyAlternating u =
      (∀ (i : ℕ) (hi : i + 1 < n),
        u.val[i + 1]'(by rw [u.length_val]; exact hi) =
          -(u.val[i]'(by rw [u.length_val]; omega))) :=
  rfl

/-- Logical characterization of `IsNegativelyAlternating`. -/
@[grind =]
theorem isNegativelyAlternating_iff {k n : ℕ} {u : DeBruijnVertex (ZMod k) n} :
    IsNegativelyAlternating u ↔
      ∀ (i : ℕ) (hi : i + 1 < n),
        u.val[i + 1]'(by rw [u.length_val]; exact hi) =
          -(u.val[i]'(by rw [u.length_val]; omega)) :=
  Iff.rfl

/-- Decidability of `IsNegativelyAlternating`. -/
instance instDecidablePredIsNegativelyAlternating (k n : ℕ) :
    DecidablePred (IsNegativelyAlternating (k := k) (n := n)) := fun u ↦
  decidable_of_iff
    (∀ i : Fin (n - 1),
      u.val[i.1 + 1]'(by rw [u.length_val]; have := i.2; omega) =
        -(u.val[i.1]'(by rw [u.length_val]; have := i.2; omega)))
    ⟨fun h i hi ↦ h ⟨i, by omega⟩, fun h i ↦ h i.1 (by have := i.2; omega)⟩

/-- Every $1$-tuple is negatively-alternating. -/
theorem isNegativelyAlternating_one {k : ℕ} (u : DeBruijnVertex (ZMod k) 1) :
    IsNegativelyAlternating u :=
  fun _ hi ↦ absurd hi (by omega)

/-- A nonempty $n$-tuple is negatively-alternating if and only if its entries equal
`(-1)^i * u[0]`. -/
theorem isNegativelyAlternating_iff_even_odd {k n : ℕ} (hn : 1 ≤ n)
    {u : DeBruijnVertex (ZMod k) n} :
    IsNegativelyAlternating u ↔
      ∀ (i : ℕ) (hi : i < n),
        u.val[i]'(by rw [u.length_val]; exact hi) =
          if i % 2 = 0 then u.val[0]'(by rw [u.length_val]; exact hn)
          else -(u.val[0]'(by rw [u.length_val]; exact hn)) := by
  constructor
  · intro hua i hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [hua i hi, ih (by omega)]
      split_ifs <;> first | rfl | exact neg_neg _ | (exfalso; omega)
  · intro h i hi
    rw [h (i + 1) hi, h i (by omega)]
    split_ifs <;> first | rfl | exact (neg_neg _).symm | (exfalso; omega)

/-- A negatively-alternating $n$-tuple ($n \ge 2$) is uniform if and only if $2 u_0 = 0$. -/
theorem isUniform_of_isNegativelyAlternating_iff {k n : ℕ} (hn : 2 ≤ n)
    {u : DeBruijnVertex (ZMod k) n} (hua : IsNegativelyAlternating u) :
    IsUniform u ↔
      (2 : ZMod k) * (u.val[0]'(by rw [u.length_val]; omega)) = 0 := by
  have heq : (2 : ZMod k) * (u.val[0]'(by rw [u.length_val]; omega)) = 0 ↔
      -(u.val[0]'(by rw [u.length_val]; omega)) =
        u.val[0]'(by rw [u.length_val]; omega) := by
    rw [two_mul, add_eq_zero_iff_neg_eq]
  rw [heq]
  constructor
  · intro hu
    have h01 : u.val[1]'(by rw [u.length_val]; omega) =
        u.val[0]'(by rw [u.length_val]; omega) := hu 1 0 (by omega) (by omega)
    rw [hua 0 (by omega)] at h01
    exact h01
  · intro h0
    rw [isUniform_iff_eq_zero (by omega)]
    intro i hi
    rw [(isNegativelyAlternating_iff_even_odd (by omega)).mp hua i hi]
    split_ifs
    · rfl
    · exact h0

/-- A negatively-alternating $n$-tuple ($n \ge 2$, $k > 0$) is uniform if and only if
$u_0 = 0$ or $k$ is even and $u_0 = k/2$. -/
theorem isUniform_of_isNegativelyAlternating_iff_zero_or_half {k n : ℕ} (hk : 0 < k)
    (hn : 2 ≤ n) {u : DeBruijnVertex (ZMod k) n} (hua : IsNegativelyAlternating u) :
    IsUniform u ↔
      u.val[0]'(by rw [u.length_val]; omega) = 0 ∨
        (Even k ∧ u.val[0]'(by rw [u.length_val]; omega) = ((k / 2 : ℕ) : ZMod k)) :=
  (isUniform_of_isNegativelyAlternating_iff hn hua).trans (two_mul_eq_zero_iff_zmod hk _)

/-- A non-uniform negatively-alternating $n$-tuple ($n \ge 2$) is alternating. -/
theorem IsAlternating.of_isNegativelyAlternating {k n : ℕ} (hn : 2 ≤ n)
    {u : DeBruijnVertex (ZMod k) n} (hua : IsNegativelyAlternating u) (hnu : ¬ IsUniform u) :
    IsAlternating u := by
  refine ⟨hn, u.val[0]'(by rw [u.length_val]; omega), -(u.val[0]'(by rw [u.length_val]; omega)),
    ?_, fun i hi ↦ (isNegativelyAlternating_iff_even_odd (by omega)).mp hua i hi⟩
  intro heq
  apply hnu
  rw [isUniform_of_isNegativelyAlternating_iff hn hua]
  calc
    (2 : ZMod k) * u.val[0]'(by rw [u.length_val]; omega)
        = u.val[0]'(by rw [u.length_val]; omega) +
            u.val[0]'(by rw [u.length_val]; omega) := two_mul _
    _ = u.val[0]'(by rw [u.length_val]; omega) +
          -(u.val[0]'(by rw [u.length_val]; omega)) := by
          conv_lhs => rhs; rw [heq]
    _ = 0 := add_neg_cancel _

/-- `negRevTuple u` is negatively-alternating if and only if `u` is negatively-alternating. -/
@[simp]
theorem isNegativelyAlternating_negRevTuple_iff {k n : ℕ} {u : DeBruijnVertex (ZMod k) n} :
    IsNegativelyAlternating (negRevTuple u) ↔ IsNegativelyAlternating u := by
  suffices h : ∀ v : DeBruijnVertex (ZMod k) n,
      IsNegativelyAlternating v → IsNegativelyAlternating (negRevTuple v) from
    ⟨fun hv ↦ negRevTuple_negRevTuple u ▸ h (negRevTuple u) hv, h u⟩
  intro v hv i hi
  rw [negRevTuple_getElem v hi, negRevTuple_getElem v (by omega)]
  have hstep := hv (n - 2 - i) (by omega)
  have heq : v.val[n - 1 - i]'(by rw [v.length_val]; omega) =
      -(v.val[n - 1 - (i + 1)]'(by rw [v.length_val]; omega)) := by
    have hidx1 : n - 1 - i = n - 2 - i + 1 := by omega
    have hidx2 : n - 2 - i = n - 1 - (i + 1) := by omega
    have hl : v.val[n - 1 - i]'(by rw [v.length_val]; omega) =
        v.val[n - 2 - i + 1]'(by rw [v.length_val]; omega) := by
      congr 1
    have hr : v.val[n - 2 - i]'(by rw [v.length_val]; omega) =
        v.val[n - 1 - (i + 1)]'(by rw [v.length_val]; omega) := by
      congr 1
    rw [hl, hstep, hr]
  rw [heq, neg_neg]

end TupleSymmetries

section PrefixSuffix

/-- The length-`(n - 1)` prefix of an $n$-tuple. -/
@[expose] def prefixVertex {α : Type*} {n : ℕ} (u : DeBruijnVertex α n) :
    DeBruijnVertex α (n - 1) :=
  DeBruijnVertex.mk (u.val.take (n - 1)) (by simp [u.length_val])

/-- The length-`(n - 1)` suffix of an $n$-tuple. -/
@[expose] def suffixVertex {α : Type*} {n : ℕ} (u : DeBruijnVertex α n) :
    DeBruijnVertex α (n - 1) :=
  DeBruijnVertex.mk (u.val.drop 1) (by simp [u.length_val])

/-- Definitional unfolding of `prefixVertex`. -/
theorem prefixVertex_def {α : Type*} {n : ℕ} (u : DeBruijnVertex α n) :
    prefixVertex u = DeBruijnVertex.mk (u.val.take (n - 1)) (by simp [u.length_val]) :=
  rfl

/-- Definitional unfolding of `suffixVertex`. -/
theorem suffixVertex_def {α : Type*} {n : ℕ} (u : DeBruijnVertex α n) :
    suffixVertex u = DeBruijnVertex.mk (u.val.drop 1) (by simp [u.length_val]) :=
  rfl

/-- Underlying list of `prefixVertex u`. -/
@[simp]
theorem prefixVertex_val {α : Type*} {n : ℕ} (u : DeBruijnVertex α n) :
    (prefixVertex u).val = u.val.take (n - 1) :=
  rfl

/-- Underlying list of `suffixVertex u`. -/
@[simp]
theorem suffixVertex_val {α : Type*} {n : ℕ} (u : DeBruijnVertex α n) :
    (suffixVertex u).val = u.val.drop 1 :=
  rfl

/-- Entry `i` of `prefixVertex u` is `u.val[i]`. -/
theorem prefixVertex_getElem {α : Type*} {n : ℕ} (u : DeBruijnVertex α n)
    {i : ℕ} (hi : i < n - 1) :
    (prefixVertex u).val[i]'(by rw [DeBruijnVertex.length_val]; exact hi) =
      u.val[i]'(by rw [u.length_val]; omega) := by
  simp [prefixVertex_val]

/-- Entry `i` of `suffixVertex u` is `u.val[i + 1]`. -/
theorem suffixVertex_getElem {α : Type*} {n : ℕ} (u : DeBruijnVertex α n)
    {i : ℕ} (hi : i < n - 1) :
    (suffixVertex u).val[i]'(by rw [DeBruijnVertex.length_val]; exact hi) =
      u.val[i + 1]'(by rw [u.length_val]; omega) := by
  simp [suffixVertex_val]

/-- Taking the prefix of a negative reversal reverses and negates the suffix. -/
@[simp]
theorem prefixVertex_negRevTuple {k n : ℕ} (u : DeBruijnVertex (ZMod k) n) :
    prefixVertex (negRevTuple u) = negRevTuple (suffixVertex u) := by
  ext1
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [DeBruijnVertex.length_val] at hi
  rw [prefixVertex_getElem _ hi, negRevTuple_getElem _ (by omega),
    negRevTuple_getElem _ hi, suffixVertex_getElem _ (by omega)]
  congr 2
  omega

/-- Taking the suffix of a negative reversal reverses and negates the prefix. -/
@[simp]
theorem suffixVertex_negRevTuple {k n : ℕ} (u : DeBruijnVertex (ZMod k) n) :
    suffixVertex (negRevTuple u) = negRevTuple (prefixVertex u) := by
  ext1
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [DeBruijnVertex.length_val] at hi
  rw [suffixVertex_getElem _ hi, negRevTuple_getElem _ (by omega),
    negRevTuple_getElem _ hi, prefixVertex_getElem _ (by omega)]
  congr 2
  omega

/-- The prefix of `biSliceVertex s i n` is `biSliceVertex s i (n - 1)`. -/
@[simp]
theorem prefixVertex_biSliceVertex {k : ℕ} (s : ℤ → ZMod k) (i : ℤ) (n : ℕ) :
    prefixVertex (biSliceVertex s i n) = biSliceVertex s i (n - 1) := by
  ext1
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  rw [DeBruijnVertex.length_val] at hj
  rw [prefixVertex_getElem _ hj, biSliceVertex_getElem _ _ (by omega),
    biSliceVertex_getElem _ _ hj]

/-- For `1 ≤ n`, the suffix of `biSliceVertex s i n` is `biSliceVertex s (i + 1) (n - 1)`. -/
@[simp]
theorem suffixVertex_biSliceVertex {k : ℕ} (s : ℤ → ZMod k) (i : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    suffixVertex (biSliceVertex s i n) = biSliceVertex s (i + 1) (n - 1) := by
  ext1
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  rw [DeBruijnVertex.length_val] at hj
  rw [suffixVertex_getElem _ hj, biSliceVertex_getElem _ _ (by omega),
    biSliceVertex_getElem _ _ hj]
  congr 1
  push_cast
  omega

/-- For `2 ≤ n`, an `n`-tuple is uniquely determined by its `(n - 1)`-prefix and `(n - 1)`-suffix.
-/
theorem eq_of_prefixVertex_eq_of_suffixVertex_eq {α : Type*} {n : ℕ} (hn : 2 ≤ n)
    {u v : DeBruijnVertex α n} (hp : prefixVertex u = prefixVertex v)
    (hs : suffixVertex u = suffixVertex v) : u = v := by
  ext1
  refine List.ext_getElem (by rw [u.length_val, v.length_val]) fun i hi _ ↦ ?_
  rw [u.length_val] at hi
  rcases eq_or_ne i 0 with rfl | hne
  · have h0 := congrArg (fun x : DeBruijnVertex α (n - 1) ↦ x.val[0]'(by
        rw [x.length_val]; omega)) hp
    rw [prefixVertex_getElem u (by omega), prefixVertex_getElem v (by omega)] at h0
    exact h0
  · have h1 := congrArg (fun x : DeBruijnVertex α (n - 1) ↦ x.val[i - 1]'(by
        rw [x.length_val]; omega)) hs
    rw [suffixVertex_getElem u (by omega), suffixVertex_getElem v (by omega)] at h1
    have hi' : i - 1 + 1 = i := Nat.sub_add_cancel (Nat.pos_of_ne_zero hne)
    simpa [hi'] using h1

/-- Assemble an `n`-tuple (`2 ≤ n`) from the first symbol of `a` and the `(n - 1)`-tuple `b`. -/
@[expose] def mkOfPrefixSuffix {α : Type*} {n : ℕ} (hn : 2 ≤ n)
    (a b : DeBruijnVertex α (n - 1)) : DeBruijnVertex α n :=
  DeBruijnVertex.mk (a.val.take 1 ++ b.val) (by simp [a.length_val, b.length_val]; omega)

/-- Definitional unfolding of `mkOfPrefixSuffix`. -/
theorem mkOfPrefixSuffix_def {α : Type*} {n : ℕ} (hn : 2 ≤ n)
    (a b : DeBruijnVertex α (n - 1)) :
    mkOfPrefixSuffix hn a b =
      DeBruijnVertex.mk (a.val.take 1 ++ b.val) (by simp [a.length_val, b.length_val]; omega) :=
  rfl

/-- Prefix of `mkOfPrefixSuffix hn a b` is `a` when `DeBruijnAdj a b`. -/
theorem prefixVertex_mkOfPrefixSuffix {α : Type*} {n : ℕ} (hn : 2 ≤ n)
    {a b : DeBruijnVertex α (n - 1)} (hadj : DeBruijnAdj a b) :
    prefixVertex (mkOfPrefixSuffix hn a b) = a := by
  have hdrop : a.val.drop 1 = b.val.take (n - 2) := by
    have h := (deBruijnAdj_iff_drop_eq_take (k := n - 1) (by omega)).mp hadj
    simpa [show n - 1 - 1 = n - 2 by omega] using h
  ext1
  rw [prefixVertex_val, mkOfPrefixSuffix_def, DeBruijnVertex.val_mk]
  have hlen : (a.val.take 1).length = 1 := by simp [a.length_val]; omega
  rw [List.take_append, List.take_take, Nat.min_eq_right (by omega), hlen,
    show n - 1 - 1 = n - 2 by omega, ← hdrop, List.take_append_drop]

/-- Suffix of `mkOfPrefixSuffix hn a b` is `b`. -/
@[simp]
theorem suffixVertex_mkOfPrefixSuffix {α : Type*} {n : ℕ} (hn : 2 ≤ n)
    (a b : DeBruijnVertex α (n - 1)) :
    suffixVertex (mkOfPrefixSuffix hn a b) = b := by
  ext1
  rw [suffixVertex_val, mkOfPrefixSuffix_def, DeBruijnVertex.val_mk]
  have hlen : (a.val.take 1).length = 1 := by simp [a.length_val]; omega
  rw [List.drop_append, hlen, Nat.sub_self, List.drop_zero,
    List.drop_of_length_le (by omega), List.nil_append]

/-- Every `n`-tuple (`2 ≤ n`) induces `DeBruijnAdj (prefixVertex u) (suffixVertex u)`. -/
theorem deBruijnAdj_prefixVertex_suffixVertex {α : Type*} {n : ℕ} (hn : 2 ≤ n)
    (u : DeBruijnVertex α n) : DeBruijnAdj (prefixVertex u) (suffixVertex u) := by
  rw [deBruijnAdj_iff_drop_eq_take (k := n - 1) (by omega)]
  rw [prefixVertex_val, suffixVertex_val, List.drop_take, List.take_drop]

/-- Every `n`-tuple equals `mkOfPrefixSuffix` applied to its prefix and suffix. -/
theorem mkOfPrefixSuffix_prefixVertex_suffixVertex {α : Type*} {n : ℕ} (hn : 2 ≤ n)
    (u : DeBruijnVertex α n) :
    mkOfPrefixSuffix hn (prefixVertex u) (suffixVertex u) = u :=
  eq_of_prefixVertex_eq_of_suffixVertex_eq hn
    (prefixVertex_mkOfPrefixSuffix hn (deBruijnAdj_prefixVertex_suffixVertex hn u))
    (suffixVertex_mkOfPrefixSuffix hn _ _)

end PrefixSuffix

section SemiNegasymmetric

/-- A $k$-ary $n$-tuple $(a_0, \dots, a_{n-1})$ ($n \ge 2$) is *left-semi-negasymmetric*
if $a_i = -a_{n-2-i}$ for $0 \le i \le n - 2$. -/
@[expose] def IsLeftSns {k n : ℕ} (u : DeBruijnVertex (ZMod k) n) : Prop :=
  2 ≤ n ∧ ∀ (i : ℕ) (hi : i + 1 < n),
    u.val[i]'(by rw [u.length_val]; omega) =
      -(u.val[n - 2 - i]'(by rw [u.length_val]; omega))

/-- Definitional unfolding of `IsLeftSns`. -/
theorem isLeftSns_def {k n : ℕ} (u : DeBruijnVertex (ZMod k) n) :
    IsLeftSns u =
      (2 ≤ n ∧ ∀ (i : ℕ) (hi : i + 1 < n),
        u.val[i]'(by rw [u.length_val]; omega) =
          -(u.val[n - 2 - i]'(by rw [u.length_val]; omega))) :=
  rfl

/-- Logical characterization of `IsLeftSns`. -/
@[grind =]
theorem isLeftSns_iff {k n : ℕ} {u : DeBruijnVertex (ZMod k) n} :
    IsLeftSns u ↔
      2 ≤ n ∧ ∀ (i : ℕ) (hi : i + 1 < n),
        u.val[i]'(by rw [u.length_val]; omega) =
          -(u.val[n - 2 - i]'(by rw [u.length_val]; omega)) :=
  Iff.rfl

/-- Decidability of `IsLeftSns`. -/
instance instDecidablePredIsLeftSns (k n : ℕ) :
    DecidablePred (IsLeftSns (k := k) (n := n)) := fun u ↦
  if hn : 2 ≤ n then
    decidable_of_iff
      (∀ i : Fin (n - 1),
        u.val[i.1]'(by rw [u.length_val]; have := i.2; omega) =
          -(u.val[n - 2 - i.1]'(by rw [u.length_val]; have := i.2; omega)))
      (by
        rw [isLeftSns_iff]
        exact ⟨fun h ↦ ⟨hn, fun i hi ↦ h ⟨i, by omega⟩⟩,
          fun ⟨_, h⟩ i ↦ h i.1 (by have := i.2; omega)⟩)
  else
    isFalse fun h ↦ hn h.1

/-- An $n$-tuple is left-semi-negasymmetric if and only if $n \ge 2$ and its $(n-1)$-prefix is
negasymmetric. -/
theorem isLeftSns_iff_isNegasymmetric_prefixVertex {k n : ℕ} {u : DeBruijnVertex (ZMod k) n} :
    IsLeftSns u ↔ 2 ≤ n ∧ IsNegasymmetric (prefixVertex u) := by
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, isNegasymmetric_iff_forall_getElem.mpr fun i hi ↦ ?_⟩
    rw [prefixVertex_getElem _ hi, prefixVertex_getElem _ (by omega)]
    have hidx : n - 1 - 1 - i = n - 2 - i := by omega
    have h1 := h i (by omega)
    simpa [hidx] using h1
  · rintro ⟨hn, hneg⟩
    refine ⟨hn, fun i hi ↦ ?_⟩
    have h0 := (isNegasymmetric_iff_forall_getElem.mp hneg) i (by omega)
    rw [prefixVertex_getElem _ (by omega), prefixVertex_getElem _ (by omega)] at h0
    have hidx : n - 1 - 1 - i = n - 2 - i := by omega
    simpa [hidx] using h0

/-- A $k$-ary $n$-tuple $(a_0, \dots, a_{n-1})$ ($n \ge 2$) is *right-semi-negasymmetric*
if $a_i = -a_{n-i}$ for $1 \le i \le n - 1$. -/
@[expose] def IsRightSns {k n : ℕ} (u : DeBruijnVertex (ZMod k) n) : Prop :=
  2 ≤ n ∧ ∀ (i : ℕ) (hi₁ : 1 ≤ i) (hi₂ : i < n),
    u.val[i]'(by rw [u.length_val]; exact hi₂) =
      -(u.val[n - i]'(by rw [u.length_val]; omega))

/-- Definitional unfolding of `IsRightSns`. -/
theorem isRightSns_def {k n : ℕ} (u : DeBruijnVertex (ZMod k) n) :
    IsRightSns u =
      (2 ≤ n ∧ ∀ (i : ℕ) (hi₁ : 1 ≤ i) (hi₂ : i < n),
        u.val[i]'(by rw [u.length_val]; exact hi₂) =
          -(u.val[n - i]'(by rw [u.length_val]; omega))) :=
  rfl

/-- Logical characterization of `IsRightSns`. -/
@[grind =]
theorem isRightSns_iff {k n : ℕ} {u : DeBruijnVertex (ZMod k) n} :
    IsRightSns u ↔
      2 ≤ n ∧ ∀ (i : ℕ) (hi₁ : 1 ≤ i) (hi₂ : i < n),
        u.val[i]'(by rw [u.length_val]; exact hi₂) =
          -(u.val[n - i]'(by rw [u.length_val]; omega)) :=
  Iff.rfl

/-- Decidability of `IsRightSns`. -/
instance instDecidablePredIsRightSns (k n : ℕ) :
    DecidablePred (IsRightSns (k := k) (n := n)) := fun u ↦
  if hn : 2 ≤ n then
    decidable_of_iff
      (∀ i : Fin (n - 1),
        u.val[i.1 + 1]'(by rw [u.length_val]; have := i.2; omega) =
          -(u.val[n - (i.1 + 1)]'(by rw [u.length_val]; have := i.2; omega)))
      (by
        rw [isRightSns_iff]
        exact ⟨fun h ↦ ⟨hn, fun i hi₁ hi₂ ↦ by
            have h1 := h ⟨i - 1, by omega⟩
            have hidx : i - 1 + 1 = i := Nat.sub_add_cancel hi₁
            simpa [hidx] using h1⟩,
          fun ⟨_, h⟩ i ↦ h (i.1 + 1) (by omega) (by have := i.2; omega)⟩)
  else
    isFalse fun h ↦ hn h.1

/-- An $n$-tuple is right-semi-negasymmetric if and only if $n \ge 2$ and its $(n-1)$-suffix is
negasymmetric. -/
theorem isRightSns_iff_isNegasymmetric_suffixVertex {k n : ℕ} {u : DeBruijnVertex (ZMod k) n} :
    IsRightSns u ↔ 2 ≤ n ∧ IsNegasymmetric (suffixVertex u) := by
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, isNegasymmetric_iff_forall_getElem.mpr fun i hi ↦ ?_⟩
    rw [suffixVertex_getElem _ hi, suffixVertex_getElem _ (by omega)]
    have hidx : n - 1 - 1 - i + 1 = n - (i + 1) := by omega
    have h1 := h (i + 1) (by omega) (by omega)
    simpa [hidx] using h1
  · rintro ⟨hn, hneg⟩
    refine ⟨hn, fun i hi₁ hi₂ ↦ ?_⟩
    have h0 := (isNegasymmetric_iff_forall_getElem.mp hneg) (i - 1) (by omega)
    rw [suffixVertex_getElem _ (by omega), suffixVertex_getElem _ (by omega)] at h0
    have hidx1 : i - 1 + 1 = i := Nat.sub_add_cancel hi₁
    have hidx2 : n - 1 - 1 - (i - 1) + 1 = n - i := by omega
    simpa [hidx1, hidx2] using h0

/-- Negative reversal swaps `IsLeftSns` and `IsRightSns`. -/
@[simp]
theorem isLeftSns_negRevTuple_iff {k n : ℕ} {u : DeBruijnVertex (ZMod k) n} :
    IsLeftSns (negRevTuple u) ↔ IsRightSns u := by
  rw [isLeftSns_iff_isNegasymmetric_prefixVertex, isRightSns_iff_isNegasymmetric_suffixVertex]
  exact ⟨fun ⟨hn, h⟩ ↦
      ⟨hn, by rwa [prefixVertex_negRevTuple, isNegasymmetric_negRevTuple_iff] at h⟩,
    fun ⟨hn, h⟩ ↦
      ⟨hn, by rwa [prefixVertex_negRevTuple, isNegasymmetric_negRevTuple_iff]⟩⟩

/-- Negative reversal swaps `IsRightSns` and `IsLeftSns`. -/
@[simp]
theorem isRightSns_negRevTuple_iff {k n : ℕ} {u : DeBruijnVertex (ZMod k) n} :
    IsRightSns (negRevTuple u) ↔ IsLeftSns u := by
  rw [isRightSns_iff_isNegasymmetric_suffixVertex, isLeftSns_iff_isNegasymmetric_prefixVertex]
  exact ⟨fun ⟨hn, h⟩ ↦
      ⟨hn, by rwa [suffixVertex_negRevTuple, isNegasymmetric_negRevTuple_iff] at h⟩,
    fun ⟨hn, h⟩ ↦
      ⟨hn, by rwa [suffixVertex_negRevTuple, isNegasymmetric_negRevTuple_iff]⟩⟩

end SemiNegasymmetric

end Papers.arxiv_2602_04433
