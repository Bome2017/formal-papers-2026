module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
P. M. Catarino and P. M. Higgins, "The Monoid of Orientation-preserving Mappings on a Chain",
arXiv:2611.20987 (v1), https://arxiv.org/abs/2611.20987. Original paper copyright (c) 1999, 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2611_20987.CyclicSeq
public import Papers.arxiv_2611_20987.OrderPreserving

/-!
# The Monoid of Orientation-Preserving Mappings on a Finite Chain

Formalization of the foundational structure of the monoid $\mathrm{OP}_n$ of
orientation-preserving self-mappings on a finite chain `Fin n` (embedded as a submonoid of
`(Function.End (Fin n))ᵐᵒᵖ` under diagram-order composition) from Section 2 (excluding
Lemma 2.9(ii) and Theorem 2.10) of P. M. Catarino and P. M. Higgins,
*The Monoid of Orientation-preserving Mappings on a Chain*
(`main.tex`, `arXiv:2611.20987v1`).

## Main declarations

- `Papers.arxiv_2611_20987.isCyclicSeq_comp_of_isCyclicSeq`: composition of an
  orientation-preserving map with a cyclic sequence preserves cyclicity.
- `Papers.arxiv_2611_20987.orientationPreservingMonoid`,
  `Papers.arxiv_2611_20987.orientationPreservingMonoid_def`,
  `Papers.arxiv_2611_20987.mem_orientationPreservingMonoid_iff`: the submonoid $\mathrm{OP}_n$ of
  `(Function.End (Fin n))ᵐᵒᵖ`.
- `Papers.arxiv_2611_20987.orderPreservingMonoid_le_orientationPreservingMonoid`: inclusion
  $O_n \le \mathrm{OP}_n$.
- `Papers.arxiv_2611_20987.mem_orderPreservingMonoid_iff_apply_zero_lt_neg_one`,
  `Papers.arxiv_2611_20987.isCyclicSeq_map_triple_iff`,
  `Papers.arxiv_2611_20987.isAntiCyclicSeq_map_triple_iff`: characterization of $O_n$ inside
  $\mathrm{OP}_n$ via $0 \mapsto \alpha(0) < \alpha(-1)$ and orientation preservation on triples of
  distinct points.
- `Papers.arxiv_2611_20987.cyclicShift`, `Papers.arxiv_2611_20987.cyclicShiftSubmonoid`,
  `Papers.arxiv_2611_20987.natCard_cyclicShiftSubmonoid`: the $n$-cycle shift
  $a = (1\,2\,\cdots\,n)$ and its cyclic submonoid $Z_n$.
- `Papers.arxiv_2611_20987.cyclicShift_pow_mul_mem_orderPreservingMonoid_iff`,
  `Papers.arxiv_2611_20987.exists_cyclicShift_pow_mul_mem_orderPreservingMonoid`,
  `Papers.arxiv_2611_20987.eq_of_cyclicShift_pow_mul_eq`,
  `Papers.arxiv_2611_20987.closure_orderPreservingMonoid_union_cyclicShift`: the factorization
  $\mathrm{OP}_n = Z_n \cdot O_n$ and generation $\langle O_n \cup \{a\}\rangle = \mathrm{OP}_n$.
- `Papers.arxiv_2611_20987.natCard_orientationPreservingMonoid`: cardinality
  $|\mathrm{OP}_n| = n \binom{2n - 1}{n - 1} - n(n - 1)$ for $n \ge 1$.
- `Papers.arxiv_2611_20987.isCyclicConvex_preimage_singleton`: convexity of kernel classes of
  $\alpha \in \mathrm{OP}_n$.
- `Papers.arxiv_2611_20987.orderPreservingMonoid_mul_cyclicShiftSubmonoid`,
  `Papers.arxiv_2611_20987.orderPreservingMonoid_mul_cyclicShiftSubmonoid_sq`,
  `Papers.arxiv_2611_20987.exists_mem_orientationPreservingMonoid_not_mem_mul`: description of
  $O_n \cdot Z_n$, $(O_n \cdot Z_n)^2 = \mathrm{OP}_n$, and strict containment
  $O_n \cdot Z_n \subsetneq \mathrm{OP}_n$ for $n \ge 3$.

## Source correspondence

- `main.tex` (`arXiv:2611.20987v1`):
  - Section 2 (`lines 218–229`, `\label{lem:2.1}`):
    `Papers.arxiv_2611_20987.isCyclicSeq_comp_of_isCyclicSeq`,
    `Papers.arxiv_2611_20987.orientationPreservingMonoid`.
  - Section 2 (`lines 265–267`, Theorem 2.2):
    `Papers.arxiv_2611_20987.orderPreservingMonoid_le_orientationPreservingMonoid`.
  - Section 2 (`lines 272–275`, `\label{prop:2.3}`):
    `Papers.arxiv_2611_20987.mem_orderPreservingMonoid_iff_apply_zero_lt_neg_one`.
  - Section 2 (`lines 286–290`, Proposition 2.4):
    `Papers.arxiv_2611_20987.isCyclicSeq_map_triple_iff`,
    `Papers.arxiv_2611_20987.isAntiCyclicSeq_map_triple_iff`.
  - Section 2 (`lines 309–323`, `\label{lem:2.5}`):
    `Papers.arxiv_2611_20987.cyclicShift`, `Papers.arxiv_2611_20987.cyclicShiftSubmonoid`,
    `Papers.arxiv_2611_20987.cyclicShift_pow_mul_mem_orderPreservingMonoid_iff`.
  - Section 2 (`lines 329–351`, `\label{thm:2.6}`):
    `Papers.arxiv_2611_20987.exists_cyclicShift_pow_mul_mem_orderPreservingMonoid`,
    `Papers.arxiv_2611_20987.eq_of_cyclicShift_pow_mul_eq`,
    `Papers.arxiv_2611_20987.closure_orderPreservingMonoid_union_cyclicShift`.
  - Section 2 (`lines 356–366`, `\label{cor:2.7}`):
    `Papers.arxiv_2611_20987.natCard_orientationPreservingMonoid`.
  - Section 2 (`lines 371–384`, `\label{lem:2.8}`):
    `Papers.arxiv_2611_20987.isCyclicConvex_preimage_singleton`.
  - Section 2 (`lines 479–515`, Proposition 2.11):
    `Papers.arxiv_2611_20987.orderPreservingMonoid_mul_cyclicShiftSubmonoid`,
    `Papers.arxiv_2611_20987.orderPreservingMonoid_mul_cyclicShiftSubmonoid_sq`,
    `Papers.arxiv_2611_20987.exists_mem_orientationPreservingMonoid_not_mem_mul`.
-/

@[expose] public section

namespace Papers.arxiv_2611_20987

section OrientationPreservingMonoid

/-- Composing an orientation-preserving map on `Fin n` with a cyclic sequence yields a cyclic
sequence. -/
theorem isCyclicSeq_comp_of_isCyclicSeq {γ : Type*} [LinearOrder γ] {n t : ℕ}
    {α : Fin n → γ} (hα : IsCyclicSeq α) {b : Fin t → Fin n} (hb : IsCyclicSeq b) :
    IsCyclicSeq (α ∘ b) := by
  cases t with
  | zero => exact isCyclicSeq_zero (α ∘ b)
  | succ m =>
    have hn : NeZero n := ⟨(b 0).pos.ne'⟩
    obtain ⟨j, hj⟩ := isCyclicSeq_iff_exists_monotone_rotate.mp hα
    have hb_shift : IsCyclicSeq (fun i : Fin (m + 1) ↦ b i - j) :=
      (isCyclicSeq_shiftedLinearOrder_iff j b).mp
        ((isCyclicSeq_shiftedLinearOrder_iff_isCyclicSeq j b).mpr hb)
    obtain ⟨r, hr⟩ := isCyclicSeq_iff_exists_monotone_rotate.mp hb_shift
    refine isCyclicSeq_iff_exists_monotone_rotate.mpr ⟨r, fun k₁ k₂ hk ↦ ?_⟩
    have hle : b (k₁ + r) - j ≤ b (k₂ + r) - j := hr hk
    simpa [Function.comp_apply, sub_add_cancel] using hj hle

/-- The monoid $\mathrm{OP}_n$ of orientation-preserving self-mappings on `Fin n`, realized as a
submonoid of `(Function.End (Fin n))ᵐᵒᵖ` under diagram-order composition. -/
def orientationPreservingMonoid (n : ℕ) : Submonoid (Function.End (Fin n))ᵐᵒᵖ where
  carrier := {α | IsCyclicSeq α.unop}
  one_mem' := IsCyclicSeq.of_monotone monotone_id
  mul_mem' {_ _} hα hβ := isCyclicSeq_comp_of_isCyclicSeq hβ hα

/-- Definitional unfolding of `Papers.arxiv_2611_20987.orientationPreservingMonoid`. -/
lemma orientationPreservingMonoid_def (n : ℕ) :
    (orientationPreservingMonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) =
      {α | IsCyclicSeq α.unop} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2611_20987.orientationPreservingMonoid`. -/
@[simp, grind =]
theorem mem_orientationPreservingMonoid_iff {n : ℕ} {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ orientationPreservingMonoid n ↔ IsCyclicSeq α.unop :=
  Iff.rfl

/-- Every order-preserving mapping on `Fin n` is orientation-preserving: $O_n \le \mathrm{OP}_n$. -/
theorem orderPreservingMonoid_le_orientationPreservingMonoid (n : ℕ) :
    orderPreservingMonoid n ≤ orientationPreservingMonoid n :=
  fun _ hα ↦ IsCyclicSeq.of_monotone hα

private lemma monotone_of_apply_zero_lt_neg_one {n : ℕ} [NeZero n]
    {α : (Function.End (Fin n))ᵐᵒᵖ}
    (hα : α ∈ orientationPreservingMonoid n) (hlt : α.unop 0 < α.unop (-1)) :
    Monotone α.unop := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  have hα' : ∀ i j : Fin (m + 1), α.unop (i + 1) < α.unop i → α.unop (j + 1) < α.unop j →
      i = j :=
    isCyclicSeq_iff.mp hα
  refine Fin.monotone_iff_le_succ.mpr fun k ↦ ?_
  by_contra hk
  rw [not_le] at hk
  have hcast : k.castSucc + 1 = k.succ := by
    ext
    simp
  have hdrop : α.unop (k.castSucc + 1) < α.unop k.castSucc := by simpa [hcast] using hk
  have hdrop0 : α.unop ((-1 : Fin (m + 1)) + 1) < α.unop (-1) := by simpa using hlt
  have heq : k.castSucc = -1 := hα' k.castSucc (-1) hdrop hdrop0
  have hval := congrArg Fin.val heq
  simp only [Fin.val_castSucc, Fin.coe_neg_one] at hval
  omega

/-- A non-constant orientation-preserving mapping $\alpha \in \mathrm{OP}_n$ ($n \ge 1$) is
order-preserving if and only if $\alpha(0) < \alpha(-1)$. -/
theorem mem_orderPreservingMonoid_iff_apply_zero_lt_neg_one {n : ℕ} [NeZero n]
    {α : (Function.End (Fin n))ᵐᵒᵖ} (hα : α ∈ orientationPreservingMonoid n)
    (hnc : ¬ (Set.range α.unop).Subsingleton) :
    α ∈ orderPreservingMonoid n ↔ α.unop 0 < α.unop (-1) := by
  constructor
  · intro hmono
    rw [mem_orderPreservingMonoid_iff] at hmono
    have h0le : α.unop 0 ≤ α.unop (-1) := hmono (Fin.zero_le (-1))
    refine lt_of_le_of_ne h0le fun heq ↦ hnc ?_
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    have hx : α.unop x = α.unop 0 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
      have hle : x ≤ -1 := by
        change x.val ≤ (-1 : Fin (m + 1)).val
        simp only [Fin.coe_neg_one]
        omega
      exact le_antisymm ((hmono hle).trans heq.symm.le) (hmono (Fin.zero_le x))
    have hy : α.unop y = α.unop 0 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
      have hle : y ≤ -1 := by
        change y.val ≤ (-1 : Fin (m + 1)).val
        simp only [Fin.coe_neg_one]
        omega
      exact le_antisymm ((hmono hle).trans heq.symm.le) (hmono (Fin.zero_le y))
    exact hx.trans hy.symm
  · intro hlt
    exact monotone_of_apply_zero_lt_neg_one hα hlt

private lemma triple_isCyclicSeq_of_lt {γ : Type*} [LinearOrder γ] {a b c : γ}
    (hab : a < b) (hbc : b < c) :
    IsCyclicSeq (fun t : Fin 3 ↦ [a, b, c][t]) := by
  rw [isCyclicSeq_iff]
  have h2 : ∀ k : Fin 3, [a, b, c][k + 1] < [a, b, c][k] → k = 2 := by
    intro k hk
    fin_cases k
    · exact False.elim (lt_asymm hab hk)
    · exact False.elim (lt_asymm hbc hk)
    · rfl
  intro i j hi hj
  exact (h2 i hi).trans (h2 j hj).symm

private lemma triple_isAntiCyclicSeq_of_gt {γ : Type*} [LinearOrder γ] {a b c : γ}
    (hab : b < a) (hbc : c < b) :
    IsAntiCyclicSeq (fun t : Fin 3 ↦ [a, b, c][t]) := by
  rw [isAntiCyclicSeq_iff]
  have h2 : ∀ k : Fin 3, [a, b, c][k] < [a, b, c][k + 1] → k = 2 := by
    intro k hk
    fin_cases k
    · exact False.elim (lt_asymm hab hk)
    · exact False.elim (lt_asymm hbc hk)
    · rfl
  intro i j hi hj
  exact (h2 i hi).trans (h2 j hj).symm

private lemma triple_isCyclicSeq_or_isAntiCyclicSeq {γ : Type*} [LinearOrder γ] {x y z : γ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    IsCyclicSeq (fun t : Fin 3 ↦ [x, y, z][t]) ∨
      IsAntiCyclicSeq (fun t : Fin 3 ↦ [x, y, z][t]) := by
  rcases lt_trichotomy x y with h1 | h1 | h1
  · rcases lt_trichotomy x z with h2 | h2 | h2
    · rcases lt_trichotomy y z with h3 | h3 | h3
      · exact Or.inl (triple_isCyclicSeq_of_lt h1 h3)
      · exact absurd h3 hyz
      · right
        have hrot := (IsAntiCyclicSeq.rotate (fun t : Fin 3 ↦ [y, z, x][t]) 2).mpr
          (triple_isAntiCyclicSeq_of_gt h3 h2)
        simpa only [show (fun t : Fin 3 ↦ [y, z, x][t + 2]) =
          (fun t : Fin 3 ↦ [x, y, z][t]) from funext fun t ↦ by fin_cases t <;> rfl] using hrot
    · exact absurd h2 hxz
    · left
      have hrot := (IsCyclicSeq.rotate (fun t : Fin 3 ↦ [z, x, y][t]) 1).mpr
        (triple_isCyclicSeq_of_lt h2 h1)
      simpa only [show (fun t : Fin 3 ↦ [z, x, y][t + 1]) =
        (fun t : Fin 3 ↦ [x, y, z][t]) from funext fun t ↦ by fin_cases t <;> rfl] using hrot
  · exact absurd h1 hxy
  · rcases lt_trichotomy x z with h2 | h2 | h2
    · right
      have hrot := (IsAntiCyclicSeq.rotate (fun t : Fin 3 ↦ [z, x, y][t]) 1).mpr
        (triple_isAntiCyclicSeq_of_gt h2 h1)
      simpa only [show (fun t : Fin 3 ↦ [z, x, y][t + 1]) =
        (fun t : Fin 3 ↦ [x, y, z][t]) from funext fun t ↦ by fin_cases t <;> rfl] using hrot
    · exact absurd h2 hxz
    · rcases lt_trichotomy y z with h3 | h3 | h3
      · left
        have hrot := (IsCyclicSeq.rotate (fun t : Fin 3 ↦ [y, z, x][t]) 2).mpr
          (triple_isCyclicSeq_of_lt h3 h2)
        simpa only [show (fun t : Fin 3 ↦ [y, z, x][t + 2]) =
          (fun t : Fin 3 ↦ [x, y, z][t]) from funext fun t ↦ by fin_cases t <;> rfl] using hrot
      · exact absurd h3 hyz
      · exact Or.inr (triple_isAntiCyclicSeq_of_gt h1 h3)

private lemma triple_not_isCyclicSeq_and_isAntiCyclicSeq {γ : Type*} [LinearOrder γ] {x y z : γ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ¬ (IsCyclicSeq (fun t : Fin 3 ↦ [x, y, z][t]) ∧
      IsAntiCyclicSeq (fun t : Fin 3 ↦ [x, y, z][t])) := by
  rintro ⟨hc, ha⟩
  have hcard : (Set.range (fun t : Fin 3 ↦ [x, y, z][t])).ncard ≤ 2 :=
    (isCyclicSeq_and_isAntiCyclicSeq_iff hc).mp ha
  have hrange : Set.range (fun t : Fin 3 ↦ [x, y, z][t]) = {x, y, z} := by
    ext w
    simp only [Set.mem_range, Fin.exists_fin_succ, Fin.isValue,
      IsEmpty.exists_iff, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have h3 : ({x, y, z} : Set γ).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hxy, hxz]), Set.ncard_pair hyz]
  rw [hrange, h3] at hcard
  omega

/-- An orientation-preserving mapping $\alpha \in \mathrm{OP}_n$ preserves the cyclic orientation
of any triple $(i, j, k)$ whose images $(\alpha(i), \alpha(j), \alpha(k))$ are pairwise distinct. -/
theorem isCyclicSeq_map_triple_iff {n : ℕ} {α : (Function.End (Fin n))ᵐᵒᵖ}
    (hα : α ∈ orientationPreservingMonoid n) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (haij : α.unop i ≠ α.unop j) (haik : α.unop i ≠ α.unop k)
    (hajk : α.unop j ≠ α.unop k) :
    IsCyclicSeq (fun t : Fin 3 ↦ [α.unop i, α.unop j, α.unop k][t]) ↔
      IsCyclicSeq (fun t : Fin 3 ↦ [i, j, k][t]) := by
  have hcomp : (fun t : Fin 3 ↦ [α.unop i, α.unop j, α.unop k][t]) =
      α.unop ∘ (fun t : Fin 3 ↦ [i, j, k][t]) := by
    ext t
    fin_cases t <;> rfl
  constructor
  · intro hcyc
    by_contra hnc
    have hanti : IsAntiCyclicSeq (fun t : Fin 3 ↦ [i, j, k][t]) :=
      (triple_isCyclicSeq_or_isAntiCyclicSeq hij hik hjk).resolve_left hnc
    have hcrev : IsCyclicSeq (revSeq (fun t : Fin 3 ↦ [i, j, k][t])) :=
      isCyclicSeq_revSeq_iff.mpr hanti
    have hcrev' : IsCyclicSeq (α.unop ∘ revSeq (fun t : Fin 3 ↦ [i, j, k][t])) :=
      isCyclicSeq_comp_of_isCyclicSeq hα hcrev
    have hrev_eq : α.unop ∘ revSeq (fun t : Fin 3 ↦ [i, j, k][t]) =
        revSeq (fun t : Fin 3 ↦ [α.unop i, α.unop j, α.unop k][t]) := by
      ext t
      fin_cases t <;> rfl
    rw [hrev_eq, isCyclicSeq_revSeq_iff] at hcrev'
    exact triple_not_isCyclicSeq_and_isAntiCyclicSeq haij haik hajk ⟨hcyc, hcrev'⟩
  · intro hcyc
    rw [hcomp]
    exact isCyclicSeq_comp_of_isCyclicSeq hα hcyc

/-- An orientation-preserving mapping $\alpha \in \mathrm{OP}_n$ preserves the anti-cyclic
orientation of any triple $(i, j, k)$ whose images $(\alpha(i), \alpha(j), \alpha(k))$ are
pairwise distinct. -/
theorem isAntiCyclicSeq_map_triple_iff {n : ℕ} {α : (Function.End (Fin n))ᵐᵒᵖ}
    (hα : α ∈ orientationPreservingMonoid n) {i j k : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (haij : α.unop i ≠ α.unop j) (haik : α.unop i ≠ α.unop k)
    (hajk : α.unop j ≠ α.unop k) :
    IsAntiCyclicSeq (fun t : Fin 3 ↦ [α.unop i, α.unop j, α.unop k][t]) ↔
      IsAntiCyclicSeq (fun t : Fin 3 ↦ [i, j, k][t]) := by
  have h1 := isCyclicSeq_map_triple_iff hα hij hik hjk haij haik hajk
  constructor
  · intro ha
    have hnc : ¬ IsCyclicSeq (fun t : Fin 3 ↦ [α.unop i, α.unop j, α.unop k][t]) :=
      fun hc ↦ triple_not_isCyclicSeq_and_isAntiCyclicSeq haij haik hajk ⟨hc, ha⟩
    exact (triple_isCyclicSeq_or_isAntiCyclicSeq hij hik hjk).resolve_left
      (fun hc ↦ hnc (h1.mpr hc))
  · intro ha
    have hnc : ¬ IsCyclicSeq (fun t : Fin 3 ↦ [i, j, k][t]) :=
      fun hc ↦ triple_not_isCyclicSeq_and_isAntiCyclicSeq hij hik hjk ⟨hc, ha⟩
    exact (triple_isCyclicSeq_or_isAntiCyclicSeq haij haik hajk).resolve_left
      (fun hc ↦ hnc (h1.mp hc))

end OrientationPreservingMonoid

section CyclicShiftFactorization

/-- The $n$-cycle shift $a = (1\,2\,\cdots\,n)$ on `Fin n`, mapping $x \mapsto x + 1 \pmod n$,
embedded in `(Function.End (Fin n))ᵐᵒᵖ`. -/
def cyclicShift (n : ℕ) : (Function.End (Fin n))ᵐᵒᵖ :=
  MulOpposite.op fun x : Fin n ↦ have : NeZero n := ⟨x.pos.ne'⟩; x + 1

/-- Definitional unfolding of `Papers.arxiv_2611_20987.cyclicShift` when `NeZero n`. -/
theorem cyclicShift_def (n : ℕ) [NeZero n] :
    cyclicShift n = MulOpposite.op (· + 1) :=
  rfl

@[simp, grind =]
theorem cyclicShift_apply {n : ℕ} [NeZero n] (x : Fin n) :
    (cyclicShift n).unop x = x + 1 :=
  rfl

/-- Applying the $r$-th power of `Papers.arxiv_2611_20987.cyclicShift n` shifts every index by `r`
modulo `n`. -/
@[simp]
theorem cyclicShift_pow_unop {n : ℕ} [NeZero n] (r : ℕ) (x : Fin n) :
    (cyclicShift n ^ r).unop x = x + Fin.ofNat n r := by
  induction r generalizing x with
  | zero =>
    change x = x + Fin.ofNat n 0
    have h0 : Fin.ofNat n 0 = 0 := by ext; simp
    rw [h0, add_zero]
  | succ r ih =>
    rw [pow_succ, MulOpposite.unop_mul]
    change (cyclicShift n).unop ((cyclicShift n ^ r).unop x) = x + Fin.ofNat n (r + 1)
    have hsucc : Fin.ofNat n (r + 1) = Fin.ofNat n r + 1 := by
      ext
      simp [Fin.val_add, Nat.add_mod]
    rw [ih, cyclicShift_apply, hsucc, add_assoc]

/-- The $n$-th power of `Papers.arxiv_2611_20987.cyclicShift n` is the identity for $n \ge 1$. -/
theorem cyclicShift_pow_n (n : ℕ) [NeZero n] :
    cyclicShift n ^ n = 1 := by
  apply MulOpposite.unop_injective
  refine funext fun x ↦ ?_
  change (cyclicShift n ^ n).unop x = x
  rw [cyclicShift_pow_unop]
  have h0 : Fin.ofNat n n = 0 := by ext; simp
  rw [h0, add_zero]

/-- The cyclic shift `Papers.arxiv_2611_20987.cyclicShift n` belongs to
`Papers.arxiv_2611_20987.orientationPreservingMonoid n`. -/
theorem cyclicShift_mem_orientationPreservingMonoid (n : ℕ) :
    cyclicShift n ∈ orientationPreservingMonoid n := by
  cases n with
  | zero => exact isCyclicSeq_zero _
  | succ m =>
    rw [mem_orientationPreservingMonoid_iff]
    exact (IsCyclicSeq.rotate (id : Fin (m + 1) → Fin (m + 1)) 1).mpr
      (IsCyclicSeq.of_monotone monotone_id)

/-- The cyclic submonoid $Z_n = \langle a \rangle$ generated by
`Papers.arxiv_2611_20987.cyclicShift n`. -/
def cyclicShiftSubmonoid (n : ℕ) : Submonoid (Function.End (Fin n))ᵐᵒᵖ :=
  Submonoid.powers (cyclicShift n)

/-- Definitional unfolding of `Papers.arxiv_2611_20987.cyclicShiftSubmonoid`. -/
lemma cyclicShiftSubmonoid_def (n : ℕ) :
    cyclicShiftSubmonoid n = Submonoid.powers (cyclicShift n) :=
  rfl

/-- Membership characterization for `Papers.arxiv_2611_20987.cyclicShiftSubmonoid`. -/
@[simp, grind =]
theorem mem_cyclicShiftSubmonoid_iff {n : ℕ} {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ cyclicShiftSubmonoid n ↔ ∃ r : ℕ, cyclicShift n ^ r = α :=
  Submonoid.mem_powers_iff α (cyclicShift n)

/-- Bounded-exponent membership characterization for
`Papers.arxiv_2611_20987.cyclicShiftSubmonoid` when `NeZero n`. -/
theorem mem_cyclicShiftSubmonoid_iff_lt {n : ℕ} [NeZero n]
    {α : (Function.End (Fin n))ᵐᵒᵖ} :
    α ∈ cyclicShiftSubmonoid n ↔ ∃ r < n, cyclicShift n ^ r = α := by
  constructor
  · rintro ⟨r, rfl⟩
    refine ⟨r % n, Nat.mod_lt r (NeZero.pos n), ?_⟩
    calc cyclicShift n ^ (r % n)
        = (1 : (Function.End (Fin n))ᵐᵒᵖ) ^ (r / n) * cyclicShift n ^ (r % n) := by simp
      _ = (cyclicShift n ^ n) ^ (r / n) * cyclicShift n ^ (r % n) := by rw [cyclicShift_pow_n]
      _ = cyclicShift n ^ (n * (r / n) + r % n) := by rw [pow_add, pow_mul]
      _ = cyclicShift n ^ r := by rw [Nat.div_add_mod]
  · rintro ⟨r, -, hr⟩
    exact ⟨r, hr⟩

/-- $Z_n$ is a submonoid of $\mathrm{OP}_n$. -/
theorem cyclicShiftSubmonoid_le_orientationPreservingMonoid (n : ℕ) :
    cyclicShiftSubmonoid n ≤ orientationPreservingMonoid n :=
  Submonoid.powers_le.mpr (cyclicShift_mem_orientationPreservingMonoid n)

private def cyclicShiftEquivFin (n : ℕ) [NeZero n] : Fin n ≃ cyclicShiftSubmonoid n where
  toFun r :=
    ⟨cyclicShift n ^ r.val, (cyclicShiftSubmonoid n).pow_mem (Submonoid.mem_powers _) _⟩
  invFun x :=
    ⟨((x.1.unop 0 : Fin n) : ℕ), (x.1.unop 0).isLt⟩
  left_inv r := by
    ext
    change ((cyclicShift n ^ r.val).unop 0).val = r.val
    rw [cyclicShift_pow_unop, zero_add, Fin.val_ofNat, Nat.mod_eq_of_lt r.isLt]
  right_inv x := by
    ext1
    obtain ⟨r, hr, hrx⟩ := mem_cyclicShiftSubmonoid_iff_lt.mp x.2
    dsimp only
    rw [← hrx]
    congr 1
    rw [cyclicShift_pow_unop, zero_add, Fin.val_ofNat, Nat.mod_eq_of_lt hr]

/-- The cyclic submonoid $Z_n$ has cardinality $n$ for $n \ge 1$. -/
theorem natCard_cyclicShiftSubmonoid (n : ℕ) [NeZero n] :
    Nat.card (cyclicShiftSubmonoid n) = n := by
  rw [← Nat.card_congr (cyclicShiftEquivFin n), Nat.card_fin]

/-- For $g \in O_n$ and $1 \le r \le n - 1$, $a^r g \in O_n$ if and only if $g$ is constant. -/
theorem cyclicShift_pow_mul_mem_orderPreservingMonoid_iff {n : ℕ} [NeZero n]
    {g : (Function.End (Fin n))ᵐᵒᵖ} (hg : g ∈ orderPreservingMonoid n)
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ n - 1) :
    cyclicShift n ^ r * g ∈ orderPreservingMonoid n ↔ (Set.range g.unop).Subsingleton := by
  constructor
  · intro hmul
    by_contra hnc
    have hlt : g.unop 0 < g.unop (-1) :=
      (mem_orderPreservingMonoid_iff_apply_zero_lt_neg_one
        (orderPreservingMonoid_le_orientationPreservingMonoid n hg) hnc).mp hg
    let x : Fin n := ⟨n - r - 1, by omega⟩
    let y : Fin n := ⟨n - r, by omega⟩
    have hxy : x ≤ y := Fin.mk_le_mk.mpr (by omega)
    have hmono := hmul hxy
    change g.unop ((cyclicShift n ^ r).unop x) ≤ g.unop ((cyclicShift n ^ r).unop y) at hmono
    rw [cyclicShift_pow_unop, cyclicShift_pow_unop] at hmono
    have hneg1 : (-1 : Fin n).val = n - 1 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
      simp
    have hx_eq : x + Fin.ofNat n r = -1 := by
      ext
      rw [Fin.val_add, Fin.val_ofNat, hneg1]
      have hrn : r < n := by omega
      rw [Nat.mod_eq_of_lt hrn]
      change (n - r - 1 + r) % n = n - 1
      rw [show n - r - 1 + r = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
    have hy_eq : y + Fin.ofNat n r = 0 := by
      ext
      rw [Fin.val_add, Fin.val_ofNat, Fin.val_zero]
      have hrn : r < n := by omega
      rw [Nat.mod_eq_of_lt hrn]
      change (n - r + r) % n = 0
      rw [show n - r + r = n by omega, Nat.mod_self]
    rw [hx_eq, hy_eq] at hmono
    exact (not_le_of_gt hlt) hmono
  · intro hsub _ _ _
    have hconst : ∀ u v : Fin n, g.unop u = g.unop v := fun u v ↦ hsub ⟨u, rfl⟩ ⟨v, rfl⟩
    change g.unop ((cyclicShift n ^ r).unop _) ≤ g.unop ((cyclicShift n ^ r).unop _)
    exact (hconst _ _).le

/-- Every $\alpha \in \mathrm{OP}_n$ ($n \ge 1$) admits a factorization $\alpha = a^r f$ with
$0 \le r < n$ and $f \in O_n$. -/
theorem exists_cyclicShift_pow_mul_mem_orderPreservingMonoid {n : ℕ} [NeZero n]
    {α : (Function.End (Fin n))ᵐᵒᵖ} (hα : α ∈ orientationPreservingMonoid n) :
    ∃ r < n, ∃ f ∈ orderPreservingMonoid n, α = cyclicShift n ^ r * f := by
  obtain ⟨i, hi⟩ := isCyclicSeq_iff_exists_monotone_rotate.mp hα
  let f : (Function.End (Fin n))ᵐᵒᵖ := MulOpposite.op fun x : Fin n ↦ α.unop (x + i)
  refine ⟨(-i : Fin n).val, (-i : Fin n).isLt, f, hi, ?_⟩
  apply MulOpposite.unop_injective
  refine funext fun x ↦ ?_
  change α.unop x = f.unop ((cyclicShift n ^ (-i : Fin n).val).unop x)
  rw [cyclicShift_pow_unop]
  have hof : Fin.ofNat n (-i : Fin n).val = -i := by
    ext
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (-i : Fin n).isLt]
  rw [hof]
  change α.unop x = α.unop ((x + -i) + i)
  rw [add_assoc, neg_add_cancel, add_zero]

/-- For non-constant $\alpha \in \mathrm{OP}_n$, the factorization $\alpha = a^r f$ with
$0 \le r < n$ and $f \in O_n$ is unique. -/
theorem eq_of_cyclicShift_pow_mul_eq {n : ℕ} {α : (Function.End (Fin n))ᵐᵒᵖ}
    (hnc : ¬ (Set.range α.unop).Subsingleton) {r₁ r₂ : ℕ}
    (hr₁ : r₁ < n) (hr₂ : r₂ < n) {f₁ f₂ : (Function.End (Fin n))ᵐᵒᵖ}
    (hf₁ : f₁ ∈ orderPreservingMonoid n) (hf₂ : f₂ ∈ orderPreservingMonoid n)
    (h₁ : α = cyclicShift n ^ r₁ * f₁) (h₂ : α = cyclicShift n ^ r₂ * f₂) :
    r₁ = r₂ ∧ f₁ = f₂ := by
  have : NeZero n := ⟨by omega⟩
  have hcancel : ∀ r < n, ∀ u v : (Function.End (Fin n))ᵐᵒᵖ,
      cyclicShift n ^ r * u = cyclicShift n ^ r * v → u = v := by
    intro r hr u v heq
    have hmul := congrArg (cyclicShift n ^ (n - r) * ·) heq
    rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hr.le,
      cyclicShift_pow_n, one_mul, one_mul] at hmul
    exact hmul
  have hf₂_nc : ¬ (Set.range f₂.unop).Subsingleton := by
    intro hsub
    apply hnc
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [h₂]
    exact hsub ⟨(cyclicShift n ^ r₂).unop x, rfl⟩ ⟨(cyclicShift n ^ r₂).unop y, rfl⟩
  have hr_eq : r₁ = r₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have heq :
          cyclicShift n ^ r₁ * f₁ =
            cyclicShift n ^ r₁ * (cyclicShift n ^ (r₂ - r₁) * f₂) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le, ← h₂, h₁]
      have hf1_eq := hcancel r₁ hr₁ _ _ heq
      have hmem : cyclicShift n ^ (r₂ - r₁) * f₂ ∈ orderPreservingMonoid n :=
        hf1_eq ▸ hf₁
      exact hf₂_nc ((cyclicShift_pow_mul_mem_orderPreservingMonoid_iff hf₂
        (by omega) (by omega)).mp hmem)
    · have heq :
          cyclicShift n ^ r₂ * f₂ =
            cyclicShift n ^ r₂ * (cyclicShift n ^ (r₁ - r₂) * f₁) := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le, ← h₁, h₂]
      have hf2_eq := hcancel r₂ hr₂ _ _ heq
      have hf₁_nc : ¬ (Set.range f₁.unop).Subsingleton := by
        intro hsub
        apply hnc
        rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
        rw [h₁]
        exact hsub ⟨(cyclicShift n ^ r₁).unop x, rfl⟩ ⟨(cyclicShift n ^ r₁).unop y, rfl⟩
      have hmem : cyclicShift n ^ (r₁ - r₂) * f₁ ∈ orderPreservingMonoid n :=
        hf2_eq ▸ hf₂
      exact hf₁_nc ((cyclicShift_pow_mul_mem_orderPreservingMonoid_iff hf₁
        (by omega) (by omega)).mp hmem)
  refine ⟨hr_eq, hcancel r₁ hr₁ f₁ f₂ ?_⟩
  rw [← h₁, h₂, hr_eq]

/-- $\mathrm{OP}_n$ is generated as a submonoid by $O_n \cup \{a\}$. -/
theorem closure_orderPreservingMonoid_union_cyclicShift (n : ℕ) :
    Submonoid.closure ((orderPreservingMonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) ∪
      {cyclicShift n}) = orientationPreservingMonoid n := by
  apply le_antisymm
  · rw [Submonoid.closure_le]
    rintro α (hα | rfl)
    · exact orderPreservingMonoid_le_orientationPreservingMonoid n hα
    · exact cyclicShift_mem_orientationPreservingMonoid n
  · intro α hα
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h1 : α = 1 := MulOpposite.unop_injective (funext fun x ↦ x.elim0)
      rw [h1]
      exact Submonoid.one_mem _
    · have : NeZero n := ⟨hn.ne'⟩
      obtain ⟨r, -, f, hf, rfl⟩ := exists_cyclicShift_pow_mul_mem_orderPreservingMonoid hα
      refine (Submonoid.closure _).mul_mem
        ((Submonoid.closure _).pow_mem (Submonoid.subset_closure (Or.inr (Set.mem_singleton _))) r)
        (Submonoid.subset_closure (Or.inl hf))

end CyclicShiftFactorization

section Cardinality

private lemma range_subsingleton_iff_exists_const {n : ℕ} [NeZero n] (f : Fin n → Fin n) :
    (Set.range f).Subsingleton ↔ ∃ c : Fin n, f = fun _ ↦ c := by
  constructor
  · intro hsub
    refine ⟨f 0, funext fun x ↦ hsub ⟨x, rfl⟩ ⟨0, rfl⟩⟩
  · rintro ⟨c, rfl⟩ _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rfl

private def constOrderPreservingEquivFin (n : ℕ) [NeZero n] :
    {f : orderPreservingMonoid n // (Set.range f.1.unop).Subsingleton} ≃ Fin n where
  toFun f := f.1.1.unop 0
  invFun c := ⟨⟨MulOpposite.op fun _ ↦ c, fun _ _ _ ↦ le_rfl⟩,
    (range_subsingleton_iff_exists_const _).mpr ⟨c, rfl⟩⟩
  left_inv f := by
    ext1
    apply Subtype.ext
    apply MulOpposite.unop_injective
    refine funext fun x ↦ ?_
    exact f.2 ⟨0, rfl⟩ ⟨x, rfl⟩
  right_inv c := rfl

private def constOrientationPreservingEquivFin (n : ℕ) [NeZero n] :
    {α : orientationPreservingMonoid n // (Set.range α.1.unop).Subsingleton} ≃ Fin n where
  toFun α := α.1.1.unop 0
  invFun c := ⟨⟨MulOpposite.op fun _ ↦ c, IsCyclicSeq.const c⟩,
    (range_subsingleton_iff_exists_const _).mpr ⟨c, rfl⟩⟩
  left_inv α := by
    ext1
    apply Subtype.ext
    apply MulOpposite.unop_injective
    refine funext fun x ↦ ?_
    exact α.2 ⟨0, rfl⟩ ⟨x, rfl⟩
  right_inv c := rfl

private lemma range_cyclicShift_pow_mul_eq {n : ℕ} [NeZero n] (r : ℕ)
    (f : (Function.End (Fin n))ᵐᵒᵖ) :
    Set.range (cyclicShift n ^ r * f).unop = Set.range f.unop := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨(cyclicShift n ^ r).unop x, rfl⟩
  · rintro ⟨x, rfl⟩
    refine ⟨x - Fin.ofNat n r, ?_⟩
    change f.unop ((cyclicShift n ^ r).unop (x - Fin.ofNat n r)) = f.unop x
    rw [cyclicShift_pow_unop, sub_add_cancel]

private noncomputable def nonConstOrientationPreservingEquiv (n : ℕ) [NeZero n] :
    Fin n × {f : orderPreservingMonoid n // ¬ (Set.range f.1.unop).Subsingleton} ≃
      {α : orientationPreservingMonoid n // ¬ (Set.range α.1.unop).Subsingleton} where
  toFun p :=
    ⟨⟨cyclicShift n ^ p.1.val * p.2.1.1,
      (orientationPreservingMonoid n).mul_mem
        ((orientationPreservingMonoid n).pow_mem (cyclicShift_mem_orientationPreservingMonoid n) _)
        (orderPreservingMonoid_le_orientationPreservingMonoid n p.2.1.2)⟩, by
      rw [range_cyclicShift_pow_mul_eq]
      exact p.2.2⟩
  invFun α :=
    let h := exists_cyclicShift_pow_mul_mem_orderPreservingMonoid α.1.2
    let r := Classical.choose h
    let hr := Classical.choose_spec h
    let f := Classical.choose hr.2
    let hf := Classical.choose_spec hr.2
    ⟨⟨r, hr.1⟩, ⟨⟨f, hf.1⟩, by
      intro hsub
      apply α.2
      rw [hf.2, range_cyclicShift_pow_mul_eq]
      exact hsub⟩⟩
  left_inv p := by
    obtain ⟨r, f⟩ := p
    dsimp only
    set α : orientationPreservingMonoid n :=
      ⟨cyclicShift n ^ r.val * f.1.1,
        (orientationPreservingMonoid n).mul_mem
          ((orientationPreservingMonoid n).pow_mem
            (cyclicShift_mem_orientationPreservingMonoid n) _)
          (orderPreservingMonoid_le_orientationPreservingMonoid n f.1.2)⟩
    have h := exists_cyclicShift_pow_mul_mem_orderPreservingMonoid α.2
    have hnc : ¬ (Set.range α.1.unop).Subsingleton := by
      dsimp only [α]
      rw [range_cyclicShift_pow_mul_eq]
      exact f.2
    have hr := Classical.choose_spec h
    have hf := Classical.choose_spec hr.2
    have uniq := eq_of_cyclicShift_pow_mul_eq hnc hr.1 r.isLt hf.1 f.1.2 hf.2 rfl
    ext1
    · exact Fin.ext uniq.1
    · exact Subtype.ext (Subtype.ext uniq.2)
  right_inv α := by
    ext1
    apply Subtype.ext
    have h := exists_cyclicShift_pow_mul_mem_orderPreservingMonoid α.1.2
    have hr := Classical.choose_spec h
    have hf := Classical.choose_spec hr.2
    exact hf.2.symm

private lemma natCard_subtype_add_compl {α : Type*} [Finite α] (P : α → Prop) :
    Nat.card {x : α // P x} + Nat.card {x : α // ¬ P x} = Nat.card α := by
  classical
  have e : {x : α // P x} ⊕ {x : α // ¬ P x} ≃ α :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x ↦ if hx : P x then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hx⟩
      left_inv := fun s ↦ by
        rcases s with ⟨x, hx⟩ | ⟨x, hx⟩ <;> simp [hx]
      right_inv := fun x ↦ by
        by_cases hx : P x <;> simp [hx] }
  rw [← Nat.card_sum, Nat.card_congr e]

/-- Cardinality of the monoid of orientation-preserving mappings on `Fin n` for $n \ge 1$:
$|\mathrm{OP}_n| = n \binom{2n - 1}{n - 1} - n(n - 1)$. -/
theorem natCard_orientationPreservingMonoid (n : ℕ) [NeZero n] :
    Nat.card (orientationPreservingMonoid n) =
      n * Nat.choose (2 * n - 1) (n - 1) - n * (n - 1) := by
  have : Finite (orientationPreservingMonoid n) :=
    Finite.of_injective (fun α (x : Fin n) ↦ α.1.unop x) fun _ _ h ↦
      Subtype.ext (MulOpposite.unop_injective (funext (congrFun h)))
  have : Finite (orderPreservingMonoid n) :=
    Finite.of_injective (fun f (x : Fin n) ↦ f.1.unop x) fun _ _ h ↦
      Subtype.ext (MulOpposite.unop_injective (funext (congrFun h)))
  have hOP := natCard_subtype_add_compl
    (fun α : orientationPreservingMonoid n ↦ (Set.range α.1.unop).Subsingleton)
  have hO := natCard_subtype_add_compl
    (fun f : orderPreservingMonoid n ↦ (Set.range f.1.unop).Subsingleton)
  have hcOP : Nat.card {α : orientationPreservingMonoid n //
      (Set.range α.1.unop).Subsingleton} = n := by
    rw [Nat.card_congr (constOrientationPreservingEquivFin n), Nat.card_fin]
  have hcO : Nat.card {f : orderPreservingMonoid n //
      (Set.range f.1.unop).Subsingleton} = n := by
    rw [Nat.card_congr (constOrderPreservingEquivFin n), Nat.card_fin]
  have hncOP : Nat.card {α : orientationPreservingMonoid n //
      ¬ (Set.range α.1.unop).Subsingleton} =
      n * Nat.card {f : orderPreservingMonoid n // ¬ (Set.range f.1.unop).Subsingleton} := by
    rw [← Nat.card_congr (nonConstOrientationPreservingEquiv n), Nat.card_prod, Nat.card_fin]
  rw [hcOP, hncOP] at hOP
  rw [hcO, natCard_orderPreservingMonoid n] at hO
  set k := Nat.card {f : orderPreservingMonoid n // ¬ (Set.range f.1.unop).Subsingleton}
  rw [← hOP, ← hO]
  have hn1 : 1 ≤ n := NeZero.pos n
  have hmul : n * (n - 1) + n = n * n := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn1]
  rw [Nat.mul_add, ← hmul]
  omega

end Cardinality

section ConvexityAndRightProduct

/-- Convexity Lemma: every kernel class $\alpha^{-1}(x)$ ($x \in \mathrm{im}(\alpha)$) of an
orientation-preserving mapping $\alpha \in \mathrm{OP}_n$ is cyclically convex. -/
theorem isCyclicConvex_preimage_singleton {n : ℕ} {α : (Function.End (Fin n))ᵐᵒᵖ}
    (hα : α ∈ orientationPreservingMonoid n) {x : Fin n} (hx : x ∈ Set.range α.unop) :
    IsCyclicConvex (α.unop ⁻¹' {x}) := by
  have : NeZero n := ⟨x.pos.ne'⟩
  obtain ⟨j, hj⟩ := isCyclicSeq_iff_exists_monotone_rotate.mp hα
  let b : Fin n → Fin n := fun k ↦ α.unop (k + j)
  have hb : Monotone b := hj
  let S : Finset (Fin n) := Finset.univ.filter fun k ↦ b k = x
  have hS : S.Nonempty := by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨y - j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [b]⟩⟩
  let k₁ : Fin n := S.min' hS
  let k₂ : Fin n := S.max' hS
  have hk₁ : b k₁ = x := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hk₂ : b k₂ = x := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hk₁₂ : k₁ ≤ k₂ := Finset.min'_le S k₂ (Finset.max'_mem S hS)
  refine ⟨k₁ + j, k₂ + j, ?_⟩
  ext y
  change α.unop y = x ↔ y ∈ finCyclicInterval (k₁ + j) (k₂ + j)
  rw [mem_finCyclicInterval_iff]
  have hsub : y - (k₁ + j) = (y - j) - k₁ ∧ (k₂ + j) - (k₁ + j) = k₂ - k₁ :=
    ⟨(sub_add_eq_sub_sub y k₁ j).trans (sub_right_comm y k₁ j),
      add_sub_add_right_eq_sub k₂ k₁ j⟩
  rw [hsub.1, hsub.2]
  have hiff_b : b (y - j) = x ↔ k₁ ≤ y - j ∧ y - j ≤ k₂ := by
    constructor
    · intro hby
      have hmem : y - j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hby⟩
      exact ⟨Finset.min'_le S _ hmem, Finset.le_max' S _ hmem⟩
    · rintro ⟨h1, h2⟩
      exact le_antisymm ((hb h2).trans hk₂.le) (hk₁.ge.trans (hb h1))
  have hby_eq : α.unop y = b (y - j) := by simp [b]
  rw [hby_eq, hiff_b]
  set u := y - j
  constructor
  · rintro ⟨h1, h2⟩
    rw [Fin.le_def, Fin.coe_sub_iff_le.mpr h1, Fin.coe_sub_iff_le.mpr hk₁₂]
    exact Nat.sub_le_sub_right (Fin.le_def.mp h2) _
  · intro hle
    have h1 : k₁ ≤ u := by
      by_contra hlt
      rw [not_le] at hlt
      have hlt_val : u.val < k₁.val := hlt
      have hk_val : k₁.val ≤ k₂.val := hk₁₂
      have hu_sub : (u - k₁).val = n - k₁.val + u.val := by
        rw [Fin.val_sub, Nat.mod_eq_of_lt (by have := k₁.isLt; omega)]
      have hk_sub : (k₂ - k₁).val = k₂.val - k₁.val := Fin.coe_sub_iff_le.mpr hk₁₂
      have hle' : (u - k₁).val ≤ (k₂ - k₁).val := hle
      rw [hu_sub, hk_sub] at hle'
      have := k₂.isLt
      omega
    refine ⟨h1, Fin.le_def.mpr ?_⟩
    have hu_sub : (u - k₁).val = u.val - k₁.val := Fin.coe_sub_iff_le.mpr h1
    have hk_sub : (k₂ - k₁).val = k₂.val - k₁.val := Fin.coe_sub_iff_le.mpr hk₁₂
    have hle' : (u - k₁).val ≤ (k₂ - k₁).val := hle
    rw [hu_sub, hk_sub] at hle'
    have hk_val : k₁.val ≤ u.val := h1
    omega

open scoped Pointwise in
/-- Characterization of the right product $O_n \cdot Z_n$ inside $\mathrm{OP}_n$ for $n \ge 1$:
$O_n \cdot Z_n = \{\alpha \in \mathrm{OP}_n : \alpha(0) \ne \alpha(-1)\} \cup
\{\alpha \in \mathrm{OP}_n : |\mathrm{im}(\alpha)| = 1\}$. -/
theorem orderPreservingMonoid_mul_cyclicShiftSubmonoid (n : ℕ) [NeZero n] :
    (orderPreservingMonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) *
        (cyclicShiftSubmonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) =
      {α ∈ orientationPreservingMonoid n | α.unop 0 ≠ α.unop (-1)} ∪
        {α ∈ orientationPreservingMonoid n | (Set.range α.unop).Subsingleton} := by
  ext α
  simp only [Set.mem_mul, SetLike.mem_coe, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨f, hf, z, hz, rfl⟩
    have hmem : f * z ∈ orientationPreservingMonoid n :=
      (orientationPreservingMonoid n).mul_mem
        (orderPreservingMonoid_le_orientationPreservingMonoid n hf)
        (cyclicShiftSubmonoid_le_orientationPreservingMonoid n hz)
    by_cases hsub : (Set.range (f * z).unop).Subsingleton
    · exact Or.inr ⟨hmem, hsub⟩
    · left
      refine ⟨hmem, fun heq ↦ hsub ?_⟩
      obtain ⟨m, rfl⟩ := mem_cyclicShiftSubmonoid_iff.mp hz
      have hfm : (f * cyclicShift n ^ m).unop 0 = f.unop 0 + Fin.ofNat n m ∧
          (f * cyclicShift n ^ m).unop (-1) = f.unop (-1) + Fin.ofNat n m := by
        constructor <;>
          exact cyclicShift_pow_unop m _
      have hf0 : f.unop 0 = f.unop (-1) := add_right_cancel (hfm.1.symm.trans (heq.trans hfm.2))
      have hfc : (Set.range f.unop).Subsingleton := by
        rintro a ⟨x, rfl⟩ b ⟨y, rfl⟩
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
        have hle_last : ∀ u : Fin (k + 1), u ≤ -1 := fun u ↦ by
          change u.val ≤ (-1 : Fin (k + 1)).val
          simp only [Fin.coe_neg_one]
          omega
        have hx : f.unop x = f.unop 0 :=
          le_antisymm ((hf (hle_last x)).trans hf0.symm.le) (hf (Fin.zero_le x))
        have hy : f.unop y = f.unop 0 :=
          le_antisymm ((hf (hle_last y)).trans hf0.symm.le) (hf (Fin.zero_le y))
        exact hx.trans hy.symm
      rintro a ⟨x, rfl⟩ b ⟨y, rfl⟩
      have hxy : f.unop x = f.unop y := hfc ⟨x, rfl⟩ ⟨y, rfl⟩
      change (cyclicShift n ^ m).unop (f.unop x) = (cyclicShift n ^ m).unop (f.unop y)
      rw [hxy]
  · rintro (⟨hα, hne⟩ | ⟨hα, hsub⟩)
    · have hnc : ¬ (Set.range α.unop).Subsingleton :=
        fun hsub ↦ hne (hsub ⟨0, rfl⟩ ⟨-1, rfl⟩)
      rcases lt_or_gt_of_ne hne with hlt | _
      · refine ⟨α, ?_, 1, Submonoid.one_mem _, mul_one α⟩
        exact (mem_orderPreservingMonoid_iff_apply_zero_lt_neg_one hα hnc).mpr hlt
      · let k : Fin n := α.unop 0
        let f : (Function.End (Fin n))ᵐᵒᵖ := α * cyclicShift n ^ (-k).val
        have hf_op : f ∈ orientationPreservingMonoid n :=
          (orientationPreservingMonoid n).mul_mem hα
            ((orientationPreservingMonoid n).pow_mem
              (cyclicShift_mem_orientationPreservingMonoid n) _)
        have hf_apply : ∀ x : Fin n, f.unop x = α.unop x - k := fun x ↦ by
          change (cyclicShift n ^ (-k).val).unop (α.unop x) = α.unop x - k
          rw [cyclicShift_pow_unop]
          have hof : Fin.ofNat n (-k).val = -k := by
            ext
            rw [Fin.val_ofNat, Nat.mod_eq_of_lt (-k).isLt]
          rw [hof, sub_eq_add_neg]
        have hf0 : f.unop 0 = 0 := by rw [hf_apply]; exact sub_self k
        have hflast : f.unop (-1) ≠ 0 := by
          rw [hf_apply, sub_ne_zero]
          exact hne.symm
        have hflt : f.unop 0 < f.unop (-1) := by
          rw [hf0]
          exact lt_of_le_of_ne (Fin.zero_le _) hflast.symm
        have hf_nc : ¬ (Set.range f.unop).Subsingleton := fun hsub' ↦
          hflt.ne (hsub' ⟨0, rfl⟩ ⟨-1, rfl⟩)
        have hf_ord : f ∈ orderPreservingMonoid n :=
          (mem_orderPreservingMonoid_iff_apply_zero_lt_neg_one hf_op hf_nc).mpr hflt
        refine ⟨f, hf_ord, cyclicShift n ^ k.val,
          mem_cyclicShiftSubmonoid_iff.mpr ⟨k.val, rfl⟩, ?_⟩
        apply MulOpposite.unop_injective
        refine funext fun x ↦ ?_
        change (cyclicShift n ^ k.val).unop (f.unop x) = α.unop x
        rw [cyclicShift_pow_unop]
        have hof : Fin.ofNat n k.val = k := by
          ext
          rw [Fin.val_ofNat, Nat.mod_eq_of_lt k.isLt]
        rw [hof, hf_apply, sub_add_cancel]
    · have hmono : α ∈ orderPreservingMonoid n := by
        intro x y _
        exact (hsub ⟨x, rfl⟩ ⟨y, rfl⟩).le
      exact ⟨α, hmono, 1, Submonoid.one_mem _, mul_one α⟩

open scoped Pointwise in
/-- The square of $O_n \cdot Z_n$ equals $\mathrm{OP}_n$ for $n \ge 1$. -/
theorem orderPreservingMonoid_mul_cyclicShiftSubmonoid_sq (n : ℕ) [NeZero n] :
    ((orderPreservingMonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) *
        (cyclicShiftSubmonoid n : Set (Function.End (Fin n))ᵐᵒᵖ)) *
      ((orderPreservingMonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) *
        (cyclicShiftSubmonoid n : Set (Function.End (Fin n))ᵐᵒᵖ)) =
      (orientationPreservingMonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) := by
  ext α
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    obtain ⟨f₁, hf₁, z₁, hz₁, rfl⟩ := Set.mem_mul.mp hx
    obtain ⟨f₂, hf₂, z₂, hz₂, rfl⟩ := Set.mem_mul.mp hy
    exact (orientationPreservingMonoid n).mul_mem
      ((orientationPreservingMonoid n).mul_mem
        (orderPreservingMonoid_le_orientationPreservingMonoid n hf₁)
        (cyclicShiftSubmonoid_le_orientationPreservingMonoid n hz₁))
      ((orientationPreservingMonoid n).mul_mem
        (orderPreservingMonoid_le_orientationPreservingMonoid n hf₂)
        (cyclicShiftSubmonoid_le_orientationPreservingMonoid n hz₂))
  · intro hα
    obtain ⟨r, -, f, hf, rfl⟩ := exists_cyclicShift_pow_mul_mem_orderPreservingMonoid hα
    refine Set.mem_mul.mpr ⟨cyclicShift n ^ r, ?_, f, ?_, rfl⟩
    · exact Set.mem_mul.mpr ⟨1, (orderPreservingMonoid n).one_mem, cyclicShift n ^ r,
        (cyclicShiftSubmonoid n).pow_mem (Submonoid.mem_powers (cyclicShift n)) r, one_mul _⟩
    · exact Set.mem_mul.mpr ⟨f, hf, 1, (cyclicShiftSubmonoid n).one_mem, mul_one f⟩

open scoped Pointwise in
/-- For $n \ge 3$, $O_n \cdot Z_n$ is strictly contained in $\mathrm{OP}_n$. -/
theorem exists_mem_orientationPreservingMonoid_not_mem_mul {n : ℕ} (hn : 3 ≤ n) :
    ∃ α ∈ orientationPreservingMonoid n,
      α ∉ (orderPreservingMonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) *
        (cyclicShiftSubmonoid n : Set (Function.End (Fin n))ᵐᵒᵖ) := by
  have : NeZero n := ⟨by omega⟩
  let α : (Function.End (Fin n))ᵐᵒᵖ :=
    MulOpposite.op fun i : Fin n ↦ if i = 1 then (0 : Fin n) else (1 : Fin n)
  have hα_op : α ∈ orientationPreservingMonoid n := by
    rw [mem_orientationPreservingMonoid_iff]
    refine isCyclicSeq_iff.mpr fun i j hi hj ↦ ?_
    have h01 : (0 : Fin n) < 1 := Fin.lt_def.mpr (by
      rw [Fin.val_zero, Fin.val_one']
      rw [Nat.mod_eq_of_lt (by omega)]
      omega)
    have hstep : ∀ u : Fin n, α.unop (u + 1) < α.unop u → u + 1 = 1 := by
      intro u hu
      change (if u + 1 = 1 then (0 : Fin n) else 1) < (if u = 1 then (0 : Fin n) else 1) at hu
      by_cases hu1 : u + 1 = 1
      · exact hu1
      · exfalso
        simp only [hu1, ↓reduceIte] at hu
        split_ifs at hu
        · exact (not_lt_of_gt h01) hu
        · exact (lt_irrefl (1 : Fin n)) hu
    exact add_right_cancel ((hstep i hi).trans (hstep j hj).symm)
  refine ⟨α, hα_op, fun hmem ↦ ?_⟩
  rw [orderPreservingMonoid_mul_cyclicShiftSubmonoid n] at hmem
  have h1val : (1 : Fin n).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hneg1val : (-1 : Fin n).val = n - 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    simp
  have h0_ne_1 : (0 : Fin n) ≠ 1 := fun h ↦ by
    have hv := congrArg Fin.val h
    rw [Fin.val_zero, h1val] at hv
    omega
  have hneg1_ne_1 : (-1 : Fin n) ≠ 1 := fun h ↦ by
    have hv := congrArg Fin.val h
    rw [hneg1val, h1val] at hv
    omega
  have h0 : α.unop 0 = 1 := by
    change (if (0 : Fin n) = 1 then (0 : Fin n) else 1) = 1
    simp [h0_ne_1]
  have h1 : α.unop 1 = 0 := by
    change (if (1 : Fin n) = 1 then (0 : Fin n) else 1) = 0
    simp
  have hneg1 : α.unop (-1) = 1 := by
    change (if (-1 : Fin n) = 1 then (0 : Fin n) else 1) = 1
    simp [hneg1_ne_1]
  rcases hmem with ⟨-, hne⟩ | ⟨-, hsub⟩
  · exact hne (h0.trans hneg1.symm)
  · exact h0_ne_1 ((h1.symm.trans (hsub ⟨1, rfl⟩ ⟨0, rfl⟩)).trans h0)

end ConvexityAndRightProduct

end Papers.arxiv_2611_20987
