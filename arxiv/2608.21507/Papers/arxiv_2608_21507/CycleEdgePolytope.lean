module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Hofscheier, Vadym Kurylenko,
   Benjamin Nill, "A very ample lattice polytope with a non-unimodal $h^*$-vector",
   arXiv:2608.21507, https://arxiv.org/abs/2608.21507. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatticePolytope.VeryAmple

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edge Polytope of the $30$-Cycle and Exact Ehrhart Counts

This module formalizes the base polytope $B = \mathrm{conv}(u_1, \dots, u_{30}) \subset
\mathbb{R}^{30}$ of the Lasoń–Michałek segmental fibration used in `arXiv:2608.21507`, where
$u_i = e_i + e_{i+1} \in \mathbb{Z}^{30}$ with indices cyclic modulo $30$.

## Main declarations

- `Papers.arxiv_2608_21507.stdBasis30`, `Papers.arxiv_2608_21507.cycleEdgeVec`,
  `Papers.arxiv_2608_21507.cycleEdgeVerts`, `Papers.arxiv_2608_21507.cycleEdgePolytope`:
  the standard basis vectors, cyclic edge vectors $u_i = e_i + e_{i+1}$, vertex set, and
  convex hull $B \subset \mathbb{R}^{30}$.
- `Papers.arxiv_2608_21507.intAltPrefix`, `Papers.arxiv_2608_21507.intLowerBound`,
  `Papers.arxiv_2608_21507.intUpperBound`: alternating-sum prefix reconstruction and integer
  weight interval bounds $[L(x), U(x)]$ on representations $x = \sum_i w_i u_i$.
- `Papers.arxiv_2608_21507.mem_latticeSet_cycleEdgePolytope_iff`,
  `Papers.arxiv_2608_21507.ehrCount_cycleEdgePolytope`: exact membership characterization and
  the closed-form Ehrhart count $\mathrm{ehr}_B(k) = \binom{k + 29}{29} - \binom{k + 14}{29}$.

## Source correspondence

- `main.tex` lines 159–171: edge polytope of the even cycle on
  $30$ vertices underlying $Q = \mathcal{P}_{15, 332}$.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2608_21507

open LatticePolytope

/-! ### 1. Cyclic edge vectors and the base polytope $B$ -/

section BasePolytope

/-- The $i$-th standard basis integer vector $e_i \in \mathbb{Z}^{30}$. -/
def stdBasis30 (i : Fin 30) : Fin 30 → ℤ := Pi.single i 1

/-- Definitional characterization of `stdBasis30`. -/
theorem stdBasis30_def (i : Fin 30) : stdBasis30 i = Pi.single i 1 := by rfl

@[simp, grind =] lemma stdBasis30_apply (i j : Fin 30) :
    stdBasis30 i j = if j = i then 1 else 0 := by
  simp [stdBasis30, Pi.single_apply, eq_comm]

/-- Cyclic edge vector $u_i = e_i + e_{i+1} \in \mathbb{Z}^{30}$ (indices modulo $30$). -/
def cycleEdgeVec (i : Fin 30) : Fin 30 → ℤ := stdBasis30 i + stdBasis30 (i + 1)

/-- Definitional characterization of `cycleEdgeVec`. -/
theorem cycleEdgeVec_def (i : Fin 30) :
    cycleEdgeVec i = stdBasis30 i + stdBasis30 (i + 1) := by rfl

private lemma fin30_ne_add_one (i : Fin 30) : i ≠ i + 1 := by
  intro h
  have h1 : (i.1 : ℕ) = (i.1 + 1) % 30 := by simpa [Fin.add_def] using congrArg Fin.val h
  omega

private lemma fin30_sub_one_ne (i : Fin 30) : i - 1 ≠ i := by
  intro h
  exact fin30_ne_add_one (i - 1) (by rw [sub_add_cancel]; exact h)

/-- Coordinate evaluation of `cycleEdgeVec`. -/
@[simp, grind =] lemma cycleEdgeVec_apply (i j : Fin 30) :
    cycleEdgeVec i j = if j = i ∨ j = i + 1 then 1 else 0 := by
  rw [cycleEdgeVec_def, Pi.add_apply, stdBasis30_apply, stdBasis30_apply]
  have hne : i ≠ i + 1 := fin30_ne_add_one i
  by_cases h1 : j = i <;> by_cases h2 : j = i + 1
  · exfalso; exact hne (h1.symm.trans h2)
  · simp [h1]
  · simp [h2]
  · simp [h1, h2]

/-- The cyclic edge vectors $u_0, \dots, u_{29}$ are pairwise distinct. -/
theorem cycleEdgeVec_injective : Function.Injective cycleEdgeVec := by
  intro i k hik
  have hj : cycleEdgeVec i i = cycleEdgeVec k i := congrFun hik i
  have hj1 : cycleEdgeVec i (i + 1) = cycleEdgeVec k (i + 1) := congrFun hik (i + 1)
  simp only [cycleEdgeVec_apply, true_or, or_true, ↓reduceIte] at hj hj1
  split_ifs at hj with hki
  · split_ifs at hj1 with hk1
    · rcases hki with hki | hki <;> rcases hk1 with hk1 | hk1
      · exact hki
      · exact hki
      · exfalso
        have hstep : k + 1 + 1 = k := by rw [← hki, hk1]
        have hv := congrArg Fin.val hstep
        simp [Fin.add_def] at hv
        omega
      · exact add_right_cancel hk1
    · norm_num at hj1
  · norm_num at hj

/-- The finite vertex set $\{u_i : i \in \mathrm{Fin}\,30\} \subseteq \mathbb{Z}^{30}$. -/
def cycleEdgeVerts : Finset (Fin 30 → ℤ) := Finset.univ.image cycleEdgeVec

/-- Definitional characterization of `cycleEdgeVerts`. -/
theorem cycleEdgeVerts_def : cycleEdgeVerts = Finset.univ.image cycleEdgeVec := by rfl

/-- The cardinality of `cycleEdgeVerts` is $30$. -/
theorem card_cycleEdgeVerts : cycleEdgeVerts.card = 30 := by
  rw [cycleEdgeVerts_def, Finset.card_image_of_injective _ cycleEdgeVec_injective,
    Finset.card_fin]

/-- Canonical bijection between `Fin 30` and `cycleEdgeVerts`. -/
noncomputable def cycleEdgeVertEquiv : Fin 30 ≃ cycleEdgeVerts :=
  Equiv.ofBijective
    (fun i ↦ ⟨cycleEdgeVec i, by simp [cycleEdgeVerts_def]⟩)
    ⟨fun _ _ h ↦ cycleEdgeVec_injective (congrArg Subtype.val h),
     fun ⟨v, hv⟩ ↦ by
       rw [cycleEdgeVerts_def, Finset.mem_image] at hv
       rcases hv with ⟨i, _, rfl⟩
       exact ⟨i, rfl⟩⟩

@[simp] lemma cycleEdgeVertEquiv_apply_val (i : Fin 30) :
    (cycleEdgeVertEquiv i).1 = cycleEdgeVec i := by
  exact congrArg Subtype.val (Equiv.ofBijective_apply _ _ i)

/-- The base polytope $B = \mathrm{conv}(u_0, \dots, u_{29}) \subset \mathbb{R}^{30}$. -/
def cycleEdgePolytope : Set (Fin 30 → ℝ) := latticePolytope cycleEdgeVerts

/-- Definitional characterization of `cycleEdgePolytope`. -/
theorem cycleEdgePolytope_def : cycleEdgePolytope = latticePolytope cycleEdgeVerts := by rfl

/-- `cycleEdgePolytope` is a nonempty lattice polytope. -/
theorem cycleEdgePolytope_nonempty : cycleEdgePolytope.Nonempty := by
  rw [cycleEdgePolytope_def, latticePolytope_nonempty_iff, cycleEdgeVerts_def]
  exact Finset.univ_nonempty.image _

/-- `cycleEdgePolytope` satisfies `IsLatticePolytope`. -/
theorem isLatticePolytope_cycleEdgePolytope : IsLatticePolytope cycleEdgePolytope :=
  ⟨cycleEdgeVerts, cycleEdgePolytope_def⟩

/-- Coordinate evaluation of a real linear combination $\sum_i w_i u_i$. -/
theorem sum_smul_cycleEdgeVec_apply (w : Fin 30 → ℝ) (j : Fin 30) :
    (∑ i : Fin 30, w i • intCast (cycleEdgeVec i)) j = w (j - 1) + w j := by
  rw [Finset.sum_apply]
  have hterm : ∀ i : Fin 30,
      (w i • intCast (cycleEdgeVec i)) j =
        (if i = j - 1 then w i else 0) + (if i = j then w i else 0) := fun i ↦ by
    rw [Pi.smul_apply, intCast_apply, cycleEdgeVec_apply, smul_eq_mul]
    have hne : j - 1 ≠ j := fin30_sub_one_ne j
    have heq1 : j = i + 1 ↔ i = j - 1 :=
      ⟨fun h ↦ eq_sub_of_add_eq h.symm, fun h ↦ by rw [h, sub_add_cancel]⟩
    by_cases h1 : i = j - 1 <;> by_cases h2 : i = j
    · exfalso; exact hne (h1.symm.trans h2)
    · have h12 : j = i ∨ j = i + 1 := Or.inr (heq1.mpr h1)
      rw [ite_eq_left h12, ite_eq_left h1, ite_eq_right h2]; push_cast; ring
    · have h12 : j = i ∨ j = i + 1 := Or.inl h2.symm
      rw [ite_eq_left h12, ite_eq_right h1, ite_eq_left h2]; push_cast; ring
    · have h12 : ¬(j = i ∨ j = i + 1) := by
        rintro (h | h)
        · exact h2 h.symm
        · exact h1 (heq1.mp h)
      rw [ite_eq_right h12, ite_eq_right h1, ite_eq_right h2]; push_cast; ring
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Coordinate evaluation of an integer linear combination $\sum_i c_i u_i$. -/
theorem sum_zsmul_cycleEdgeVec_apply (c : Fin 30 → ℤ) (j : Fin 30) :
    (∑ i : Fin 30, c i • cycleEdgeVec i) j = c (j - 1) + c j := by
  apply Int.cast_injective (α := ℝ)
  have hreal : ((∑ i : Fin 30, c i • cycleEdgeVec i) j : ℝ) =
      (∑ i : Fin 30, (c i : ℝ) • intCast (cycleEdgeVec i)) j := by
    rw [← intCast_apply, intCast_sum, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intCast_zsmul]
  rw [hreal, sum_smul_cycleEdgeVec_apply]
  push_cast
  rfl

/-- Membership in $k B$ as a nonnegative linear combination of $u_0, \dots, u_{29}$ summing to
$k$. -/
theorem mem_smul_cycleEdgePolytope_iff_exists_weights {k : ℕ} {x : Fin 30 → ℝ} :
    x ∈ (k : ℝ) • cycleEdgePolytope ↔
      ∃ w : Fin 30 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i : Fin 30, w i) = (k : ℝ) ∧
        x = ∑ i : Fin 30, w i • intCast (cycleEdgeVec i) := by
  by_cases hk : k = 0
  · subst hk
    simp only [Nat.cast_zero]
    constructor
    · rintro ⟨y, _, rfl⟩
      exact ⟨0, fun _ ↦ le_rfl, by simp, by simp⟩
    · rintro ⟨w, hw0, hwsum, rfl⟩
      have hwz : ∀ i, w i = 0 := fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hw0 j).mp hwsum i (Finset.mem_univ i)
      rcases cycleEdgePolytope_nonempty with ⟨y₀, hy₀⟩
      refine ⟨y₀, hy₀, ?_⟩
      have hzero : (∑ i : Fin 30, w i • intCast (cycleEdgeVec i)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hwz i, zero_smul]
      simp [hzero]
  · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    rw [Set.mem_smul_set]
    constructor
    · rintro ⟨y, hy, hky⟩
      rw [cycleEdgePolytope_def, mem_latticePolytope_iff_exists_weights] at hy
      rcases hy with ⟨c, hc0, hcsum, rfl⟩
      let w : Fin 30 → ℝ := fun i ↦ (k : ℝ) * c (cycleEdgeVertEquiv i)
      refine ⟨w, fun i ↦ mul_nonneg hkpos.le (hc0 _), ?_, ?_⟩
      · rw [← Finset.mul_sum,
          Fintype.sum_equiv cycleEdgeVertEquiv (fun i ↦ c (cycleEdgeVertEquiv i)) c (fun _ ↦ rfl),
          hcsum, mul_one]
      · rw [← hky, Finset.smul_sum, ← Fintype.sum_equiv cycleEdgeVertEquiv
          (fun i ↦ ((k : ℝ) * c (cycleEdgeVertEquiv i)) • intCast (cycleEdgeVec i))
          (fun v ↦ (k : ℝ) • c v • intCast v.1) (fun _ ↦ by rw [smul_smul]; rfl)]
    · rintro ⟨w, hw0, hwsum, rfl⟩
      let c : cycleEdgeVerts → ℝ := fun v ↦ w (cycleEdgeVertEquiv.symm v) / (k : ℝ)
      refine ⟨∑ v : cycleEdgeVerts, c v • intCast v.1, ?_, ?_⟩
      · rw [cycleEdgePolytope_def, mem_latticePolytope_iff_exists_weights]
        refine ⟨c, fun v ↦ div_nonneg (hw0 _) hkpos.le, ?_, rfl⟩
        rw [← Fintype.sum_equiv cycleEdgeVertEquiv (fun i ↦ w i / (k : ℝ)) c (fun i ↦ by simp [c]),
          ← Finset.sum_div, hwsum, div_self hkpos.ne']
      · rw [Finset.smul_sum, ← Fintype.sum_equiv cycleEdgeVertEquiv
          (fun i ↦ ((k : ℝ) * (w i / (k : ℝ))) • intCast (cycleEdgeVec i))
          (fun v ↦ (k : ℝ) • c v • intCast v.1) (fun i ↦ by simp [c, smul_smul])]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_div_cancel₀ _ hkpos.ne']

end BasePolytope

/-! ### 2. Alternating-prefix weight parametrization -/

section WeightParametrization

/-- Alternating-sum prefix sequence $A_n(x)$ over $\mathbb{R}$ defined by $A_0 = 0$ and
$A_{n+1} = x_{n+1} - A_n$ for $n < 29$. -/
def realAltPrefixNat (x : Fin 30 → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => x ⟨(n + 1) % 30, Nat.mod_lt _ (by decide)⟩ - realAltPrefixNat x n

@[simp] theorem realAltPrefixNat_zero (x : Fin 30 → ℝ) : realAltPrefixNat x 0 = 0 := by rfl

@[simp] theorem realAltPrefixNat_succ (x : Fin 30 → ℝ) (n : ℕ) :
    realAltPrefixNat x (n + 1) =
      x ⟨(n + 1) % 30, Nat.mod_lt _ (by decide)⟩ - realAltPrefixNat x n := by rfl

/-- Alternating-sum prefix sequence $A_i(x)$ over $\mathbb{R}$ indexed by `i : Fin 30`. -/
def realAltPrefix (x : Fin 30 → ℝ) (i : Fin 30) : ℝ := realAltPrefixNat x i.1

theorem realAltPrefix_def (x : Fin 30 → ℝ) (i : Fin 30) :
    realAltPrefix x i = realAltPrefixNat x i.1 := by rfl

/-- Alternating-sum prefix sequence $A_n(x)$ over $\mathbb{Z}$ defined by $A_0 = 0$ and
$A_{n+1} = x_{n+1} - A_n$. -/
def intAltPrefixNat (x : Fin 30 → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => x ⟨(n + 1) % 30, Nat.mod_lt _ (by decide)⟩ - intAltPrefixNat x n

@[simp] theorem intAltPrefixNat_zero (x : Fin 30 → ℤ) : intAltPrefixNat x 0 = 0 := by rfl

@[simp] theorem intAltPrefixNat_succ (x : Fin 30 → ℤ) (n : ℕ) :
    intAltPrefixNat x (n + 1) =
      x ⟨(n + 1) % 30, Nat.mod_lt _ (by decide)⟩ - intAltPrefixNat x n := by rfl

/-- Alternating-sum prefix sequence $A_i(x)$ over $\mathbb{Z}$ indexed by `i : Fin 30`. -/
def intAltPrefix (x : Fin 30 → ℤ) (i : Fin 30) : ℤ := intAltPrefixNat x i.1

theorem intAltPrefix_def (x : Fin 30 → ℤ) (i : Fin 30) :
    intAltPrefix x i = intAltPrefixNat x i.1 := by rfl

/-- Casting `intAltPrefix x i` to $\mathbb{R}$ equals `realAltPrefix (intCast x) i`. -/
@[simp] theorem intCast_intAltPrefix (x : Fin 30 → ℤ) (i : Fin 30) :
    (intAltPrefix x i : ℝ) = realAltPrefix (intCast x) i := by
  have hnat : ∀ n : ℕ, (intAltPrefixNat x n : ℝ) = realAltPrefixNat (intCast x) n := fun n ↦ by
    induction n with
    | zero => simp [intAltPrefixNat, realAltPrefixNat]
    | succ n ih =>
      simp only [intAltPrefixNat, realAltPrefixNat, Int.cast_sub, intCast_apply, ih]
  exact hnat i.1

/-- Indices $i \in \mathrm{Fin}\,30$ with $i \equiv 0 \pmod{2}$ (where $(-1)^i = +1$). -/
def evenModIndices : Finset (Fin 30) := Finset.univ.filter (fun i : Fin 30 ↦ i.1 % 2 = 0)

theorem evenModIndices_def :
    evenModIndices = Finset.univ.filter (fun i : Fin 30 ↦ i.1 % 2 = 0) := by rfl

/-- Indices $i \in \mathrm{Fin}\,30$ with $i \equiv 1 \pmod{2}$ (where $(-1)^i = -1$). -/
def oddModIndices : Finset (Fin 30) := Finset.univ.filter (fun i : Fin 30 ↦ i.1 % 2 = 1)

theorem oddModIndices_def :
    oddModIndices = Finset.univ.filter (fun i : Fin 30 ↦ i.1 % 2 = 1) := by rfl

theorem evenModIndices_nonempty : evenModIndices.Nonempty :=
  ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, rfl⟩⟩

theorem oddModIndices_nonempty : oddModIndices.Nonempty :=
  ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ 1, rfl⟩⟩

theorem card_evenModIndices : evenModIndices.card = 15 := by decide

theorem card_oddModIndices : oddModIndices.card = 15 := by decide

/-- Lower integer bound $L(x) = \max_{i \equiv 0 \pmod 2} (-A_i(x))$. -/
def intLowerBound (x : Fin 30 → ℤ) : ℤ :=
  evenModIndices.sup' evenModIndices_nonempty (fun i ↦ -intAltPrefix x i)

theorem intLowerBound_def (x : Fin 30 → ℤ) :
    intLowerBound x = evenModIndices.sup' evenModIndices_nonempty (fun i ↦ -intAltPrefix x i) := by
  rfl

/-- Upper integer bound $U(x) = \min_{i \equiv 1 \pmod 2} A_i(x)$. -/
def intUpperBound (x : Fin 30 → ℤ) : ℤ :=
  oddModIndices.inf' oddModIndices_nonempty (fun i ↦ intAltPrefix x i)

theorem intUpperBound_def (x : Fin 30 → ℤ) :
    intUpperBound x = oddModIndices.inf' oddModIndices_nonempty (fun i ↦ intAltPrefix x i) := by
  rfl

/-- Lower real weight bound $L(x) = \max_{i \equiv 0 \pmod 2} (-A_i(x))$. -/
def realLowerBound (x : Fin 30 → ℝ) : ℝ :=
  evenModIndices.sup' evenModIndices_nonempty (fun i ↦ -realAltPrefix x i)

theorem realLowerBound_def (x : Fin 30 → ℝ) :
    realLowerBound x =
      evenModIndices.sup' evenModIndices_nonempty (fun i ↦ -realAltPrefix x i) := by rfl

/-- Upper real weight bound $U(x) = \min_{i \equiv 1 \pmod 2} A_i(x)$. -/
def realUpperBound (x : Fin 30 → ℝ) : ℝ :=
  oddModIndices.inf' oddModIndices_nonempty (fun i ↦ realAltPrefix x i)

theorem realUpperBound_def (x : Fin 30 → ℝ) :
    realUpperBound x = oddModIndices.inf' oddModIndices_nonempty (fun i ↦ realAltPrefix x i) := by
  rfl

/-- Since $0 \in \mathrm{evenModIndices}$ and $A_0(x) = 0$, $0 \le L(x)$ for all $x$. -/
theorem zero_le_intLowerBound (x : Fin 30 → ℤ) : 0 ≤ intLowerBound x := by
  have h0 : (0 : Fin 30) ∈ evenModIndices := Finset.mem_filter.mpr ⟨Finset.mem_univ 0, rfl⟩
  have hle : -intAltPrefix x 0 ≤ intLowerBound x :=
    Finset.le_sup' (fun i ↦ -intAltPrefix x i) h0
  have h0eq : -intAltPrefix x 0 = 0 := by simp [intAltPrefix, intAltPrefixNat]
  linarith

/-- Casting `intLowerBound x` to $\mathbb{R}$ equals `realLowerBound (intCast x)`. -/
theorem cast_intLowerBound (x : Fin 30 → ℤ) :
    (intLowerBound x : ℝ) = realLowerBound (intCast x) := by
  apply le_antisymm
  · obtain ⟨i₀, hi₀, heq⟩ :=
      Finset.exists_mem_eq_sup' evenModIndices_nonempty (fun i ↦ -intAltPrefix x i)
    have h1 : (intLowerBound x : ℝ) = -realAltPrefix (intCast x) i₀ := by
      have : intLowerBound x = -intAltPrefix x i₀ := heq
      rw [this, Int.cast_neg, intCast_intAltPrefix]
    rw [h1]
    exact Finset.le_sup' (fun i ↦ -realAltPrefix (intCast x) i) hi₀
  · refine Finset.sup'_le evenModIndices_nonempty _ fun i hi ↦ ?_
    rw [← intCast_intAltPrefix, ← Int.cast_neg]
    exact Int.cast_le.mpr (Finset.le_sup' (fun j ↦ -intAltPrefix x j) hi)

/-- Casting `intUpperBound x` to $\mathbb{R}$ equals `realUpperBound (intCast x)`. -/
theorem cast_intUpperBound (x : Fin 30 → ℤ) :
    (intUpperBound x : ℝ) = realUpperBound (intCast x) := by
  apply le_antisymm
  · refine Finset.le_inf' oddModIndices_nonempty _ fun i hi ↦ ?_
    rw [← intCast_intAltPrefix]
    exact Int.cast_le.mpr (Finset.inf'_le (fun j ↦ intAltPrefix x j) hi)
  · obtain ⟨i₀, hi₀, heq⟩ :=
      Finset.exists_mem_eq_inf' oddModIndices_nonempty (fun i ↦ intAltPrefix x i)
    have h1 : (intUpperBound x : ℝ) = realAltPrefix (intCast x) i₀ := by
      have : intUpperBound x = intAltPrefix x i₀ := heq
      rw [this, intCast_intAltPrefix]
    rw [h1]
    exact Finset.inf'_le (fun i ↦ realAltPrefix (intCast x) i) hi₀

/-- Alternating coordinate sum $\sum_{j=0}^{29} (-1)^j x_j$ over $\mathbb{R}$. -/
def realAltSum (x : Fin 30 → ℝ) : ℝ := ∑ j : Fin 30, (-1 : ℝ) ^ j.1 * x j

theorem realAltSum_def (x : Fin 30 → ℝ) :
    realAltSum x = ∑ j : Fin 30, (-1 : ℝ) ^ j.1 * x j := by rfl

/-- Alternating coordinate sum $\sum_{j=0}^{29} (-1)^j x_j$ over $\mathbb{Z}$. -/
def intAltSum (x : Fin 30 → ℤ) : ℤ := ∑ j : Fin 30, (-1 : ℤ) ^ j.1 * x j

theorem intAltSum_def (x : Fin 30 → ℤ) :
    intAltSum x = ∑ j : Fin 30, (-1 : ℤ) ^ j.1 * x j := by rfl

private lemma realAltPrefixNat_add_succ (x : Fin 30 → ℝ) {n : ℕ} (hn : n + 1 < 30) :
    realAltPrefixNat x n + realAltPrefixNat x (n + 1) = x ⟨n + 1, hn⟩ := by
  simp [realAltPrefixNat, Nat.mod_eq_of_lt hn]

private lemma realAltPrefixNat_29_eq_sub_realAltSum (x : Fin 30 → ℝ) :
    realAltPrefixNat x 29 = x 0 - realAltSum x := by
  have hrec : ∀ n : ℕ, n < 30 →
      (-1 : ℝ) ^ n * realAltPrefixNat x n =
        ∑ k ∈ Finset.Icc 1 n,
          (-1 : ℝ) ^ k * x ⟨k % 30, Nat.mod_lt _ (by decide)⟩ := fun n hn ↦ by
    induction n with
    | zero => simp [realAltPrefixNat]
    | succ n ih =>
      have hn' : n < 30 := Nat.lt_of_succ_lt hn
      rw [Finset.sum_Icc_succ_top (by omega), ← ih hn']
      simp only [realAltPrefixNat, Nat.mod_eq_of_lt hn, pow_succ (-1 : ℝ) n]
      ring
  have h29 := hrec 29 (by decide)
  rw [show (-1 : ℝ) ^ 29 = -1 by norm_num, neg_one_mul] at h29
  have hsum : realAltSum x =
      x 0 + ∑ k ∈ Finset.Icc 1 29,
        (-1 : ℝ) ^ k * x ⟨k % 30, Nat.mod_lt _ (by decide)⟩ := by
    have heq : realAltSum x =
        ∑ k ∈ Finset.range 30, (-1 : ℝ) ^ k * x ⟨k % 30, Nat.mod_lt _ (by decide)⟩ := by
      rw [realAltSum, Finset.sum_range (n := 30)
        (fun k ↦ (-1 : ℝ) ^ k * x ⟨k % 30, Nat.mod_lt _ (by decide)⟩)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : (⟨j.1 % 30, Nat.mod_lt _ (by decide)⟩ : Fin 30) = j :=
        Fin.ext (Nat.mod_eq_of_lt j.isLt)
      rw [hj]
    rw [heq]
    have hsplit : Finset.range 30 = insert 0 (Finset.Icc 1 29) := by decide
    have hmem0 : 0 ∉ Finset.Icc 1 29 := by decide
    rw [hsplit, Finset.sum_insert hmem0, pow_zero, one_mul]
    rfl
  linarith

private lemma sum_realAltPrefix_eq_odd (x : Fin 30 → ℝ) :
    ∑ i : Fin 30, realAltPrefix x i =
      ∑ m : Fin 15, x ⟨2 * m.1 + 1, by omega⟩ := by
  simp only [realAltPrefix, ← Finset.sum_range (n := 30) (fun k ↦ realAltPrefixNat x k)]
  have hpair : ∀ n : ℕ, ∑ k ∈ Finset.range (2 * n), realAltPrefixNat x k =
      ∑ m ∈ Finset.range n, (realAltPrefixNat x (2 * m) + realAltPrefixNat x (2 * m + 1)) :=
    fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ih, Finset.sum_range_succ]
        ring
  change ∑ k ∈ Finset.range (2 * 15), realAltPrefixNat x k = _
  rw [hpair 15, Finset.sum_range (n := 15)
    (fun m ↦ realAltPrefixNat x (2 * m) + realAltPrefixNat x (2 * m + 1))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hlt : 2 * m.1 + 1 < 30 := by omega
  simpa using realAltPrefixNat_add_succ x hlt

/-- Any weight vector $w : \mathrm{Fin}\,30 \to \mathbb{R}$ generating $x = \sum_i w_i u_i$
satisfies $w_i = A_i(x) + (-1)^i w_0$, $\sum_j (-1)^j x_j = 0$, and
$2 \sum_i w_i = \sum_j x_j$. -/
theorem weights_formula_of_sum_smul {w x : Fin 30 → ℝ}
    (hx : x = ∑ i : Fin 30, w i • intCast (cycleEdgeVec i)) :
    (∀ i : Fin 30, w i = realAltPrefix x i + (-1 : ℝ) ^ i.1 * w 0) ∧
      realAltSum x = 0 ∧
      2 * (∑ i : Fin 30, w i) = ∑ j : Fin 30, x j := by
  have hcoord : ∀ j : Fin 30, w (j - 1) + w j = x j := fun j ↦ by
    rw [hx, sum_smul_cycleEdgeVec_apply]
  have hrec : ∀ n : ℕ, (hn : n < 30) →
      w ⟨n, hn⟩ = realAltPrefixNat x n + (-1 : ℝ) ^ n * w 0 := fun n ↦ by
    induction n with
    | zero => intro hn; simp [realAltPrefixNat]
    | succ n ih =>
      intro hn
      have hn' : n < 30 := Nat.lt_of_succ_lt hn
      have hj := hcoord ⟨n + 1, hn⟩
      have hsub : (⟨n + 1, hn⟩ : Fin 30) - 1 = ⟨n, hn'⟩ := by
        ext; simp [Fin.sub_def]; omega
      rw [hsub] at hj
      have hstep := ih hn'
      simp only [realAltPrefixNat, Nat.mod_eq_of_lt hn, pow_succ (-1 : ℝ) n]
      linarith
  have hw : ∀ i : Fin 30, w i = realAltPrefix x i + (-1 : ℝ) ^ i.1 * w 0 := fun i ↦ by
    simpa [realAltPrefix] using hrec i.1 i.2
  have h0 := hcoord 0
  have h29_sub : (0 : Fin 30) - 1 = 29 := by decide
  rw [h29_sub] at h0
  have hw29 : w 29 = realAltPrefixNat x 29 + (-1 : ℝ) ^ (29 : ℕ) * w 0 := hw 29
  have halt : realAltSum x = 0 := by
    have h29eq := realAltPrefixNat_29_eq_sub_realAltSum x
    rw [show (-1 : ℝ) ^ (29 : ℕ) = -1 by norm_num] at hw29
    linarith
  have hsum_sign : ∑ i : Fin 30, (-1 : ℝ) ^ i.1 = 0 := by
    rw [← Finset.sum_range (n := 30) (fun k ↦ (-1 : ℝ) ^ k)]
    norm_num [Finset.sum_range_succ]
  have hsum_w : ∑ i : Fin 30, w i = ∑ i : Fin 30, realAltPrefix x i := by
    calc ∑ i : Fin 30, w i
        = ∑ i : Fin 30, (realAltPrefix x i + (-1 : ℝ) ^ i.1 * w 0) :=
          Finset.sum_congr rfl fun i _ ↦ hw i
      _ = (∑ i : Fin 30, realAltPrefix x i) + (∑ i : Fin 30, (-1 : ℝ) ^ i.1) * w 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ = ∑ i : Fin 30, realAltPrefix x i := by rw [hsum_sign, zero_mul, add_zero]
  have hsum_x_even_odd : ∑ j : Fin 30, x j =
      2 * (∑ m : Fin 15, x ⟨2 * m.1 + 1, by omega⟩) := by
    have haltsplit : realAltSum x =
        (∑ m : Fin 15, x ⟨2 * m.1, by omega⟩) -
          (∑ m : Fin 15, x ⟨2 * m.1 + 1, by omega⟩) := by
      have heq : realAltSum x =
          ∑ k ∈ Finset.range 30, (-1 : ℝ) ^ k * x ⟨k % 30, Nat.mod_lt _ (by decide)⟩ := by
        rw [realAltSum, Finset.sum_range (n := 30)
          (fun k ↦ (-1 : ℝ) ^ k * x ⟨k % 30, Nat.mod_lt _ (by decide)⟩)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : (⟨j.1 % 30, Nat.mod_lt _ (by decide)⟩ : Fin 30) = j :=
          Fin.ext (Nat.mod_eq_of_lt j.isLt)
        rw [hj]
      have hpair : ∀ n : ℕ,
          ∑ k ∈ Finset.range (2 * n), (-1 : ℝ) ^ k * x ⟨k % 30, Nat.mod_lt _ (by decide)⟩ =
            ∑ m ∈ Finset.range n,
              (x ⟨(2 * m) % 30, Nat.mod_lt _ (by decide)⟩ -
                x ⟨(2 * m + 1) % 30, Nat.mod_lt _ (by decide)⟩) := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, ih, Finset.sum_range_succ]
          have h1 : (-1 : ℝ) ^ (2 * n) = 1 := by simp [pow_mul]
          have h2 : (-1 : ℝ) ^ (2 * n + 1) = -1 := by simp [pow_succ, pow_mul]
          rw [h1, h2]; ring
      rw [heq]
      change ∑ k ∈ Finset.range (2 * 15), (-1 : ℝ) ^ k * x ⟨k % 30, Nat.mod_lt _ (by decide)⟩ = _
      rw [hpair 15, Finset.sum_sub_distrib,
        Finset.sum_range (n := 15) (fun m ↦ x ⟨(2 * m) % 30, Nat.mod_lt _ (by decide)⟩),
        Finset.sum_range (n := 15) (fun m ↦ x ⟨(2 * m + 1) % 30, Nat.mod_lt _ (by decide)⟩)]
      refine congrArg₂ (· - ·)
        (Finset.sum_congr rfl fun m _ ↦ congrArg x (Fin.ext (Nat.mod_eq_of_lt (by omega))))
        (Finset.sum_congr rfl fun m _ ↦ congrArg x (Fin.ext (Nat.mod_eq_of_lt (by omega))))
    have hsplit_x : ∑ j : Fin 30, x j =
        (∑ m : Fin 15, x ⟨2 * m.1, by omega⟩) +
          (∑ m : Fin 15, x ⟨2 * m.1 + 1, by omega⟩) := by
      have heq : ∑ j : Fin 30, x j =
          ∑ k ∈ Finset.range 30, x ⟨k % 30, Nat.mod_lt _ (by decide)⟩ := by
        rw [Finset.sum_range (n := 30) (fun k ↦ x ⟨k % 30, Nat.mod_lt _ (by decide)⟩)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : (⟨j.1 % 30, Nat.mod_lt _ (by decide)⟩ : Fin 30) = j :=
          Fin.ext (Nat.mod_eq_of_lt j.isLt)
        rw [hj]
      have hpair : ∀ n : ℕ,
          ∑ k ∈ Finset.range (2 * n), x ⟨k % 30, Nat.mod_lt _ (by decide)⟩ =
            ∑ m ∈ Finset.range n,
              (x ⟨(2 * m) % 30, Nat.mod_lt _ (by decide)⟩ +
                x ⟨(2 * m + 1) % 30, Nat.mod_lt _ (by decide)⟩) := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
      rw [heq]
      change ∑ k ∈ Finset.range (2 * 15), x ⟨k % 30, Nat.mod_lt _ (by decide)⟩ = _
      rw [hpair 15, Finset.sum_add_distrib,
        Finset.sum_range (n := 15) (fun m ↦ x ⟨(2 * m) % 30, Nat.mod_lt _ (by decide)⟩),
        Finset.sum_range (n := 15) (fun m ↦ x ⟨(2 * m + 1) % 30, Nat.mod_lt _ (by decide)⟩)]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun m _ ↦ congrArg x (Fin.ext (Nat.mod_eq_of_lt (by omega))))
        (Finset.sum_congr rfl fun m _ ↦ congrArg x (Fin.ext (Nat.mod_eq_of_lt (by omega))))
    linarith
  exact ⟨hw, halt, by rw [hsum_w, sum_realAltPrefix_eq_odd, hsum_x_even_odd]⟩

/-- Integer-coefficient version of `weights_formula_of_sum_smul`. -/
theorem int_weights_formula_of_sum_zsmul {c x : Fin 30 → ℤ}
    (hx : x = ∑ i : Fin 30, c i • cycleEdgeVec i) :
    (∀ i : Fin 30, c i = intAltPrefix x i + (-1 : ℤ) ^ i.1 * c 0) ∧
      intAltSum x = 0 ∧
      2 * (∑ i : Fin 30, c i) = ∑ j : Fin 30, x j := by
  have hreal : intCast x = ∑ i : Fin 30, (c i : ℝ) • intCast (cycleEdgeVec i) := by
    rw [hx, intCast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [intCast_zsmul]
  obtain ⟨hw, halt, hsum⟩ := weights_formula_of_sum_smul hreal
  refine ⟨fun i ↦ Int.cast_injective (α := ℝ) ?_, Int.cast_injective (α := ℝ) ?_,
    Int.cast_injective (α := ℝ) ?_⟩
  · simpa [intCast_intAltPrefix] using hw i
  · simpa [intAltSum, realAltSum, intCast_apply] using halt
  · simpa [intCast_apply] using hsum

/-- Reconstructing `x` from `intAltPrefix x i + (-1)^i * w0` whenever `intAltSum x = 0`. -/
theorem sum_zsmul_intAltPrefix_add (x : Fin 30 → ℤ) (halt : intAltSum x = 0) (w0 : ℤ) :
    (∑ i : Fin 30, (intAltPrefix x i + (-1 : ℤ) ^ i.1 * w0) • cycleEdgeVec i) = x := by
  have haltR : realAltSum (intCast x) = 0 := by
    have : realAltSum (intCast x) = (intAltSum x : ℝ) := by
      simp [realAltSum, intAltSum, intCast_apply]
    rw [this, halt, Int.cast_zero]
  have h29 : intAltPrefixNat x 29 = x 0 := by
    apply Int.cast_injective (α := ℝ)
    have hnat : (intAltPrefixNat x 29 : ℝ) = realAltPrefixNat (intCast x) 29 := by
      have : (29 : ℕ) = (29 : Fin 30).1 := rfl
      rw [this]
      exact intCast_intAltPrefix x 29
    rw [hnat, realAltPrefixNat_29_eq_sub_realAltSum, haltR, sub_zero, intCast_apply]
  funext j
  rw [sum_zsmul_cycleEdgeVec_apply]
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · have hsub : (0 : Fin 30) - 1 = 29 := by decide
    rw [hsub]
    change (intAltPrefixNat x 29 + (-1 : ℤ) ^ (29 : ℕ) * w0) +
        (intAltPrefixNat x 0 + (-1 : ℤ) ^ (0 : ℕ) * w0) = x 0
    have h0 : intAltPrefixNat x 0 = 0 := rfl
    rw [h29, h0, show (-1 : ℤ) ^ (29 : ℕ) = -1 by decide, show (-1 : ℤ) ^ (0 : ℕ) = 1 by decide]
    ring
  · have hk : k.1 + 1 < 30 := Nat.succ_lt_succ k.isLt
    have hsub : k.succ - 1 = ⟨k.1, Nat.lt_trans k.isLt (by decide)⟩ := by
      ext; simp [Fin.sub_def]; omega
    rw [hsub]
    simp only [intAltPrefix, Fin.val_succ, intAltPrefixNat, Nat.mod_eq_of_lt hk,
      pow_succ (-1 : ℤ) k.1]
    change (intAltPrefixNat x k.1 + (-1 : ℤ) ^ k.1 * w0) +
        (x ⟨k.1 + 1, hk⟩ - intAltPrefixNat x k.1 + (-1 : ℤ) ^ k.1 * (-1) * w0) =
      x k.succ
    have hfin : (⟨k.1 + 1, hk⟩ : Fin 30) = k.succ := Fin.ext rfl
    rw [hfin]
    ring

/-- Real-coefficient reconstruction of `x` from `realAltPrefix x i + (-1)^i * w0`. -/
theorem sum_smul_realAltPrefix_add (x : Fin 30 → ℝ) (halt : realAltSum x = 0) (w0 : ℝ) :
    (∑ i : Fin 30, (realAltPrefix x i + (-1 : ℝ) ^ i.1 * w0) • intCast (cycleEdgeVec i)) = x := by
  have h29 : realAltPrefixNat x 29 = x 0 := by
    rw [realAltPrefixNat_29_eq_sub_realAltSum, halt, sub_zero]
  funext j
  rw [sum_smul_cycleEdgeVec_apply]
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
  · have hsub : (0 : Fin 30) - 1 = 29 := by decide
    rw [hsub]
    change (realAltPrefixNat x 29 + (-1 : ℝ) ^ (29 : ℕ) * w0) +
        (realAltPrefixNat x 0 + (-1 : ℝ) ^ (0 : ℕ) * w0) = x 0
    have h0 : realAltPrefixNat x 0 = 0 := rfl
    rw [h29, h0, show (-1 : ℝ) ^ (29 : ℕ) = -1 by norm_num,
      show (-1 : ℝ) ^ (0 : ℕ) = 1 by norm_num]
    ring
  · have hk : k.1 + 1 < 30 := Nat.succ_lt_succ k.isLt
    have hsub : k.succ - 1 = ⟨k.1, Nat.lt_trans k.isLt (by decide)⟩ := by
      ext; simp [Fin.sub_def]; omega
    rw [hsub]
    simp only [realAltPrefix, Fin.val_succ, realAltPrefixNat, Nat.mod_eq_of_lt hk,
      pow_succ (-1 : ℝ) k.1]
    have hfin : (⟨k.1 + 1, hk⟩ : Fin 30) = k.succ := Fin.ext rfl
    rw [hfin]
    ring

/-- Nonnegativity of `realAltPrefix x i + (-1)^i * w0` is equivalent to
`realLowerBound x ≤ w0 ∧ w0 ≤ realUpperBound x`. -/
theorem forall_nonneg_realAltPrefix_add_iff (x : Fin 30 → ℝ) (w0 : ℝ) :
    (∀ i : Fin 30, 0 ≤ realAltPrefix x i + (-1 : ℝ) ^ i.1 * w0) ↔
      realLowerBound x ≤ w0 ∧ w0 ≤ realUpperBound x := by
  have heven : ∀ i : Fin 30, i.1 % 2 = 0 → (-1 : ℝ) ^ i.1 = 1 := fun i hi ↦ by
    have : ∃ m, i.1 = 2 * m := ⟨i.1 / 2, by omega⟩
    rcases this with ⟨m, hm⟩; rw [hm, pow_mul]; norm_num
  have hodd : ∀ i : Fin 30, i.1 % 2 = 1 → (-1 : ℝ) ^ i.1 = -1 := fun i hi ↦ by
    have : ∃ m, i.1 = 2 * m + 1 := ⟨i.1 / 2, by omega⟩
    rcases this with ⟨m, hm⟩; rw [hm, pow_succ, pow_mul]; norm_num
  constructor
  · intro h
    refine ⟨Finset.sup'_le evenModIndices_nonempty _ fun i hi ↦ ?_,
      Finset.le_inf' oddModIndices_nonempty _ fun i hi ↦ ?_⟩
    · have hi0 := (Finset.mem_filter.mp hi).2
      have h1 := h i
      rw [heven i hi0, one_mul] at h1
      linarith
    · have hi1 := (Finset.mem_filter.mp hi).2
      have h1 := h i
      rw [hodd i hi1] at h1
      linarith
  · rintro ⟨hlo, hhi⟩ i
    by_cases him : i.1 % 2 = 0
    · have hi : i ∈ evenModIndices := Finset.mem_filter.mpr ⟨Finset.mem_univ i, him⟩
      have hle := (Finset.le_sup' (fun j ↦ -realAltPrefix x j) hi).trans hlo
      rw [heven i him, one_mul]
      linarith
    · have him1 : i.1 % 2 = 1 := by omega
      have hi : i ∈ oddModIndices := Finset.mem_filter.mpr ⟨Finset.mem_univ i, him1⟩
      have hle := hhi.trans (Finset.inf'_le (fun j ↦ realAltPrefix x j) hi)
      rw [hodd i him1]
      linarith

/-- Integer-weight nonnegativity characterization:
`∀ i, 0 ≤ intAltPrefix x i + (-1)^i * w0 ↔ intLowerBound x ≤ w0 ∧ w0 ≤ intUpperBound x`. -/
theorem forall_nonneg_intAltPrefix_add_iff (x : Fin 30 → ℤ) (w0 : ℤ) :
    (∀ i : Fin 30, 0 ≤ intAltPrefix x i + (-1 : ℤ) ^ i.1 * w0) ↔
      intLowerBound x ≤ w0 ∧ w0 ≤ intUpperBound x := by
  have hreal := forall_nonneg_realAltPrefix_add_iff (intCast x) (w0 : ℝ)
  rw [← cast_intLowerBound x, ← cast_intUpperBound x] at hreal
  constructor
  · intro h
    have hr : ∀ i : Fin 30, 0 ≤ realAltPrefix (intCast x) i + (-1 : ℝ) ^ i.1 * (w0 : ℝ) :=
      fun i ↦ by
        rw [← intCast_intAltPrefix]
        exact_mod_cast h i
    have ⟨h1, h2⟩ := hreal.mp hr
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩ i
    have hr := hreal.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩ i
    rw [← intCast_intAltPrefix] at hr
    exact_mod_cast hr

end WeightParametrization

/-! ### 3. Lattice points and exact Ehrhart count of $B$ -/

section EhrhartOfBase

/-- Characterization of integer lattice points in $k B$. -/
theorem mem_latticeSet_cycleEdgePolytope_iff {k : ℕ} {x : Fin 30 → ℤ} :
    x ∈ latticeSet cycleEdgePolytope k ↔
      (∑ j : Fin 30, x j) = 2 * (k : ℤ) ∧ intAltSum x = 0 ∧
        intLowerBound x ≤ intUpperBound x := by
  constructor
  · intro hx
    rw [mem_latticeSet, ← intCast_def, mem_smul_cycleEdgePolytope_iff_exists_weights] at hx
    rcases hx with ⟨w, hw0, hwsum, hxeq⟩
    obtain ⟨hw, halt, h2w⟩ := weights_formula_of_sum_smul hxeq
    have hbounds := (forall_nonneg_realAltPrefix_add_iff (intCast x) (w 0)).mp fun i ↦ by
      rw [← hw i]; exact hw0 i
    have hsumZ : (∑ j : Fin 30, x j) = 2 * (k : ℤ) := Int.cast_injective (α := ℝ) <| by
      simpa [intCast_apply, hwsum] using h2w.symm
    have haltZ : intAltSum x = 0 := Int.cast_injective (α := ℝ) <| by
      simpa [intAltSum, realAltSum, intCast_apply] using halt
    have hlu : intLowerBound x ≤ intUpperBound x := by
      have : (intLowerBound x : ℝ) ≤ (intUpperBound x : ℝ) := by
        rw [cast_intLowerBound, cast_intUpperBound]; exact hbounds.1.trans hbounds.2
      exact_mod_cast this
    exact ⟨hsumZ, haltZ, hlu⟩
  · rintro ⟨hsumZ, haltZ, hlu⟩
    let c : Fin 30 → ℤ := fun i ↦ intAltPrefix x i + (-1 : ℤ) ^ i.1 * intLowerBound x
    have hc_nonneg : ∀ i, 0 ≤ c i := (forall_nonneg_intAltPrefix_add_iff x (intLowerBound x)).mpr
      ⟨le_rfl, hlu⟩
    have hc_eq : ∑ i : Fin 30, c i • cycleEdgeVec i = x :=
      sum_zsmul_intAltPrefix_add x haltZ (intLowerBound x)
    obtain ⟨_, _, h2c⟩ := int_weights_formula_of_sum_zsmul hc_eq.symm
    have hc_sum : ∑ i : Fin 30, c i = (k : ℤ) := by omega
    rw [mem_latticeSet, ← intCast_def, mem_smul_cycleEdgePolytope_iff_exists_weights]
    refine ⟨fun i ↦ (c i : ℝ), fun i ↦ Int.cast_nonneg (hc_nonneg i),
      ?_, ?_⟩
    · rw [← Int.cast_sum, hc_sum, Int.cast_natCast]
    · rw [← hc_eq, intCast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intCast_zsmul]

/-- Every $x \in L_k(B)$ has a unique nonnegative integer representation
$x = \sum_i c_i u_i$ with $\sum_i c_i = k$ and $\min_{i \equiv 0 \pmod 2} c_i = 0$. -/
theorem existsUnique_canonical_tuple_of_mem_latticeSet {k : ℕ} {x : Fin 30 → ℤ}
    (hx : x ∈ latticeSet cycleEdgePolytope k) :
    ∃! c : Fin 30 → ℕ, (∑ i : Fin 30, c i = k) ∧
      (∑ i : Fin 30, (c i : ℤ) • cycleEdgeVec i = x) ∧
      (∃ i : Fin 30, i.1 % 2 = 0 ∧ c i = 0) := by
  obtain ⟨hsumZ, haltZ, hlu⟩ := mem_latticeSet_cycleEdgePolytope_iff.mp hx
  let cZ : Fin 30 → ℤ := fun i ↦ intAltPrefix x i + (-1 : ℤ) ^ i.1 * intLowerBound x
  have hcZ_nonneg : ∀ i, 0 ≤ cZ i :=
    (forall_nonneg_intAltPrefix_add_iff x (intLowerBound x)).mpr ⟨le_rfl, hlu⟩
  let c : Fin 30 → ℕ := fun i ↦ (cZ i).toNat
  have hc_cast : ∀ i, (c i : ℤ) = cZ i := fun i ↦ Int.toNat_of_nonneg (hcZ_nonneg i)
  have hc_eq : ∑ i : Fin 30, (c i : ℤ) • cycleEdgeVec i = x := by
    simp_rw [hc_cast]
    exact sum_zsmul_intAltPrefix_add x haltZ (intLowerBound x)
  obtain ⟨_, _, h2c⟩ := int_weights_formula_of_sum_zsmul hc_eq.symm
  have hc_sum : ∑ i : Fin 30, c i = k := by
    have hz : ((∑ i : Fin 30, c i : ℕ) : ℤ) = (k : ℤ) := by
      rw [Nat.cast_sum]
      omega
    exact Int.ofNat_inj.mp hz
  obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ :=
    Finset.exists_mem_eq_sup' evenModIndices_nonempty (fun i ↦ -intAltPrefix x i)
  have hi₀_even : i₀.1 % 2 = 0 := (Finset.mem_filter.mp hi₀_mem).2
  have hi₀_pow : (-1 : ℤ) ^ i₀.1 = 1 := by
    have : ∃ m, i₀.1 = 2 * m := ⟨i₀.1 / 2, by omega⟩
    rcases this with ⟨m, hm⟩; rw [hm, pow_mul]; norm_num
  have hc_i₀ : c i₀ = 0 := by
    have hz : ((c i₀ : ℕ) : ℤ) = 0 := by
      rw [hc_cast]
      change intAltPrefix x i₀ + (-1 : ℤ) ^ i₀.1 * intLowerBound x = 0
      rw [hi₀_pow, one_mul, intLowerBound, hi₀_eq]
      ring
    exact Int.ofNat_inj.mp hz
  refine ⟨c, ⟨hc_sum, hc_eq, i₀, hi₀_even, hc_i₀⟩, ?_⟩
  rintro c' ⟨hc'_sum, hc'_eq, j₀, hj₀_even, hc'_j₀⟩
  obtain ⟨hc'w, _, _⟩ := int_weights_formula_of_sum_zsmul hc'_eq.symm
  have hj₀_mem : j₀ ∈ evenModIndices := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀_even⟩
  have hj₀_pow : (-1 : ℤ) ^ j₀.1 = 1 := by
    have : ∃ m, j₀.1 = 2 * m := ⟨j₀.1 / 2, by omega⟩
    rcases this with ⟨m, hm⟩; rw [hm, pow_mul]; norm_num
  have hc'0_ge : intLowerBound x ≤ (c' 0 : ℤ) :=
    ((forall_nonneg_intAltPrefix_add_iff x (c' 0 : ℤ)).mp fun i ↦ by
      rw [← hc'w i]; exact Int.natCast_nonneg _).1
  have hc'0_le : (c' 0 : ℤ) ≤ intLowerBound x := by
    have h0 := hc'w j₀
    rw [hc'_j₀, Nat.cast_zero, hj₀_pow, one_mul] at h0
    have hle := Finset.le_sup' (fun i ↦ -intAltPrefix x i) hj₀_mem
    change -intAltPrefix x j₀ ≤ intLowerBound x at hle
    linarith
  have hc'0_eq : (c' 0 : ℤ) = intLowerBound x := le_antisymm hc'0_le hc'0_ge
  funext i
  have hzi : ((c' i : ℕ) : ℤ) = ((c i : ℕ) : ℤ) := by
    rw [hc'w i, hc'0_eq, hc_cast]
  exact Int.ofNat_inj.mp hzi

/-- Exact Ehrhart count of the $30$-cycle edge polytope:
$\mathrm{ehr}_B(k) = \binom{k + 29}{29} - \binom{k + 14}{29}$ for all $k \in \mathbb{N}$. -/
theorem ehrCount_cycleEdgePolytope (k : ℕ) :
    ehrCount cycleEdgePolytope k = (k + 29).choose 29 - (k + 14).choose 29 := by
  classical
  let allTuples := Finset.Nat.antidiagonalTuple 30 k
  let goodTuples := allTuples.filter (fun c ↦ ∃ i : Fin 30, i.1 % 2 = 0 ∧ c i = 0)
  let badTuples := allTuples.filter (fun c ↦ ∀ i : Fin 30, i.1 % 2 = 0 → 1 ≤ c i)
  have hpart : goodTuples.card + badTuples.card = allTuples.card := by
    have hdisj : Disjoint goodTuples badTuples := Finset.disjoint_filter.mpr fun c _ h1 h2 ↦ by
      rcases h1 with ⟨i, hi, h0⟩
      have := h2 i hi
      omega
    have hunion : goodTuples ∪ badTuples = allTuples := by
      ext c
      simp only [Finset.mem_union, goodTuples, badTuples, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases hex : ∃ i : Fin 30, i.1 % 2 = 0 ∧ c i = 0
        · exact Or.inl ⟨h, hex⟩
        · refine Or.inr ⟨h, fun i hi ↦ ?_⟩
          push Not at hex
          exact Nat.pos_of_ne_zero (hex i hi)
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have heven_odd_union : evenModIndices ∪ oddModIndices = Finset.univ := by
    ext i
    simp only [Finset.mem_union, evenModIndices, oddModIndices, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact iff_true_intro (by omega)
  have heven_odd_disj : Disjoint evenModIndices oddModIndices :=
    Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ by omega
  have hbad : badTuples.card = (k + 14).choose 29 := by
    by_cases hk : k < 15
    · have hemp : badTuples = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro c hc
        rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hc
        have hsum_ge : 15 ≤ ∑ i ∈ evenModIndices, c i := by
          calc 15 = evenModIndices.card := card_evenModIndices.symm
            _ = ∑ _ ∈ evenModIndices, 1 := by simp
            _ ≤ ∑ i ∈ evenModIndices, c i :=
              Finset.sum_le_sum fun i hi ↦ hc.2 i (Finset.mem_filter.mp hi).2
        have hsum_le : ∑ i ∈ evenModIndices, c i ≤ ∑ i : Fin 30, c i :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        omega
      rw [hemp, Finset.card_empty, Nat.choose_eq_zero_of_lt (by omega)]
    · have hk15 : 15 ≤ k := Nat.le_of_not_lt hk
      let f : badTuples ≃ Finset.Nat.antidiagonalTuple 30 (k - 15) :=
        { toFun := fun ⟨c, hc⟩ ↦
            ⟨fun i ↦ if i.1 % 2 = 0 then c i - 1 else c i, by
              rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hc
              rw [Finset.Nat.mem_antidiagonalTuple]
              have hsplit : ∑ i : Fin 30, c i =
                  (∑ i ∈ evenModIndices, c i) + (∑ i ∈ oddModIndices, c i) := by
                rw [← heven_odd_union, Finset.sum_union heven_odd_disj]
              have hsplit' : ∑ i : Fin 30, (if i.1 % 2 = 0 then c i - 1 else c i) =
                  (∑ i ∈ evenModIndices, (c i - 1)) + (∑ i ∈ oddModIndices, c i) := by
                rw [← heven_odd_union, Finset.sum_union heven_odd_disj]
                congr 1
              have heven_add : (∑ i ∈ evenModIndices, (c i - 1)) + 15 =
                  ∑ i ∈ evenModIndices, c i := by
                have h15 : 15 = ∑ _ ∈ evenModIndices, 1 := by simp [card_evenModIndices]
                rw [h15, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i hi ↦ ?_
                have := hc.2 i (Finset.mem_filter.mp hi).2
                omega
              have hc1 := hc.1
              omega⟩
          invFun := fun ⟨d, hd⟩ ↦
            ⟨fun i ↦ if i.1 % 2 = 0 then d i + 1 else d i, by
              rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
              rw [Finset.Nat.mem_antidiagonalTuple] at hd
              refine ⟨?_, fun i hi ↦ by simp [hi]⟩
              have hsplit_d : ∑ i : Fin 30, d i =
                  (∑ i ∈ evenModIndices, d i) + (∑ i ∈ oddModIndices, d i) := by
                rw [← heven_odd_union, Finset.sum_union heven_odd_disj]
              have hsplit' : ∑ i : Fin 30, (if i.1 % 2 = 0 then d i + 1 else d i) =
                  (∑ i ∈ evenModIndices, (d i + 1)) + (∑ i ∈ oddModIndices, d i) := by
                rw [← heven_odd_union, Finset.sum_union heven_odd_disj]
                congr 1
              have heven_add : ∑ i ∈ evenModIndices, (d i + 1) =
                  (∑ i ∈ evenModIndices, d i) + 15 := by
                rw [Finset.sum_add_distrib]
                simp [card_evenModIndices]
              omega⟩
          left_inv := fun ⟨c, hc⟩ ↦ by
            apply Subtype.ext; funext i
            rw [Finset.mem_filter] at hc
            by_cases hi : i.1 % 2 = 0
            · have := hc.2 i hi; simp [hi]; omega
            · simp [hi]
          right_inv := fun ⟨d, hd⟩ ↦ by
            apply Subtype.ext; funext i
            by_cases hi : i.1 % 2 = 0 <;> simp [hi] }
      rw [← Fintype.card_coe, Fintype.card_congr f, Fintype.card_coe,
        card_antidiagonalTuple_succ 29 (k - 15), show k - 15 + 29 = k + 14 by omega]
  have hall : allTuples.card = (k + 29).choose 29 := card_antidiagonalTuple_succ 29 k
  have hmem_tuple : ∀ c : Fin 30 → ℕ, ∑ i : Fin 30, c i = k →
      (∑ i : Fin 30, (c i : ℤ) • cycleEdgeVec i) ∈ latticeSet cycleEdgePolytope k := by
    intro c hc
    rw [mem_latticeSet, ← intCast_def, mem_smul_cycleEdgePolytope_iff_exists_weights]
    refine ⟨fun i ↦ (c i : ℝ), fun i ↦ Nat.cast_nonneg _, ?_, ?_⟩
    · rw [← Nat.cast_sum, hc]
    · rw [intCast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [intCast_zsmul]
      rfl
  have hbij : goodTuples ≃ latticeSet cycleEdgePolytope k :=
    { toFun := fun ⟨c, hc⟩ ↦
        ⟨∑ i : Fin 30, (c i : ℤ) • cycleEdgeVec i,
          hmem_tuple c (Finset.Nat.mem_antidiagonalTuple.mp (Finset.mem_filter.mp hc).1)⟩
      invFun := fun ⟨x, hx⟩ ↦
        ⟨(existsUnique_canonical_tuple_of_mem_latticeSet hx).choose, by
          have hspec := (existsUnique_canonical_tuple_of_mem_latticeSet hx).choose_spec.1
          rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
          exact ⟨hspec.1, hspec.2.2⟩⟩
      left_inv := fun ⟨c, hc⟩ ↦ by
        apply Subtype.ext
        rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hc
        have hx := hmem_tuple c hc.1
        have huniq := (existsUnique_canonical_tuple_of_mem_latticeSet hx).choose_spec.2
        exact (huniq c ⟨hc.1, rfl, hc.2⟩).symm
      right_inv := fun ⟨x, hx⟩ ↦ by
        apply Subtype.ext
        exact (existsUnique_canonical_tuple_of_mem_latticeSet hx).choose_spec.1.2.1 }
  rw [ehrCount_def, ← Nat.card_coe_set_eq, ← Nat.card_congr hbij, Nat.card_eq_fintype_card,
    Fintype.card_coe]
  omega

end EhrhartOfBase

end Papers.arxiv_2608_21507
