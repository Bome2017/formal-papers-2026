module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
P. M. Catarino and P. M. Higgins, "The Monoid of Orientation-preserving Mappings on a Chain",
arXiv:2611.20987 (v1), https://arxiv.org/abs/2611.20987. Original paper copyright (c) 1999, 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2611_20987.ConjugateSubsemigroups

/-!
# Functional Digraphs of $\mathrm{OP}_n$ and the Core $\langle E(\mathrm{OP}_n) \rangle$

Formalization of the second half of Section 4 (`lines 835–1074`) of P. M. Catarino and
P. M. Higgins, *The Monoid of Orientation-preserving Mappings on a Chain*
(`main.tex`, `arXiv:2611.20987v1`).

## Main declarations

- `Papers.arxiv_2611_20987.InFuncCycle`, `Papers.arxiv_2611_20987.funcComponentRel`,
  `Papers.arxiv_2611_20987.funcComponentSetoid`,
  `Papers.arxiv_2611_20987.not_exists_fixedPoint_and_nontrivial_cycle`,
  `Papers.arxiv_2611_20987.minimalPeriod_eq_of_mem_periodicPts`: functional digraph cycles and
  components, incompatibility of fixed points and non-trivial cycles, and equality of minimal
  cycle lengths in $\mathrm{OP}_n$.
- `Papers.arxiv_2611_20987.apply_eq_self_of_exists_fixedPoint_of_inFuncCycle`,
  `Papers.arxiv_2611_20987.isCyclicConvex_funcComponent_of_exists_fixedPoint`,
  `Papers.arxiv_2611_20987.funcComponent_mapsTo_and_monotone_shifted`: component structure of
  elements of $\mathrm{OP}_n$ with fixed points.
- `Papers.arxiv_2611_20987.mem_conjugateOrderPreservingUnion_of_exists_fixedPoint`,
  `Papers.arxiv_2611_20987.mem_conjugateOrderPreservingUnion_iff_exists_fixedPoint`,
  `Papers.arxiv_2611_20987.conjugateOrderPreservingUnion_eq_fixedPoint`,
  `Papers.arxiv_2611_20987.fin4NotCyclicShiftNotUnion_spec`: characterization
  $U = \{\alpha \in \mathrm{OP}_n : \mathrm{Fix}(\alpha) \ne \emptyset\}$ and the
  $\mathrm{OP}_4 \setminus (Z_4 \cup U)$ example.
- `Papers.arxiv_2611_20987.mem_conjugateOrderPreservingUnion_of_isIdempotentElem`,
  `Papers.arxiv_2611_20987.closure_idempotents_eq_closure_conjugateOrderPreservingUnion`:
  $E(\mathrm{OP}_n) \subseteq U$ and $\langle E(\mathrm{OP}_n) \rangle = \langle U \rangle$.
- `Papers.arxiv_2611_20987.exists_mul_cyclicShift_pow_mem_conjugateOrderPreservingUnion`,
  `Papers.arxiv_2611_20987.shiftStepMap`,
  `Papers.arxiv_2611_20987.shiftStepMap_mem_conjugateOrderPreservingUnion`,
  `Papers.arxiv_2611_20987.mul_cyclicShift_mem_closure_conjugateOrderPreservingUnion`,
  `Papers.arxiv_2611_20987.closure_conjugateOrderPreservingUnion_eq`,
  `Papers.arxiv_2611_20987.closure_idempotents_orientationPreservingMonoid_eq`,
  `Papers.arxiv_2611_20987.fin6TwoCompExample_spec`: description of the core
  $\langle E(\mathrm{OP}_n) \rangle = (\mathrm{OP}_n \setminus Z_n) \cup \{1\}$ and the
  $\mathrm{OP}_6$ 2-component example.

## Source correspondence

- `main.tex` (`arXiv:2611.20987v1`):
  - Section 4 (`lines 835–866`, `\label{lem:4.8}`):
    `Papers.arxiv_2611_20987.InFuncCycle`, `Papers.arxiv_2611_20987.funcComponentRel`,
    `Papers.arxiv_2611_20987.funcComponentSetoid`,
    `Papers.arxiv_2611_20987.not_exists_fixedPoint_and_nontrivial_cycle`.
  - Section 4 (`lines 868–879`, Theorem 4.9):
    `Papers.arxiv_2611_20987.minimalPeriod_eq_of_mem_periodicPts`.
  - Section 4 (`lines 881–930`, `\label{lem:4.10}`, `\label{lem:4.11}`):
    `Papers.arxiv_2611_20987.apply_eq_self_of_exists_fixedPoint_of_inFuncCycle`,
    `Papers.arxiv_2611_20987.isCyclicConvex_funcComponent_of_exists_fixedPoint`,
    `Papers.arxiv_2611_20987.funcComponent_mapsTo_and_monotone_shifted`.
  - Section 4 (`lines 932–993`, `\label{cor:4.12}`, `\label{thm:4.13}`, Corollaries 4.14–4.15,
    $\mathrm{OP}_4 \setminus Z_4$ example):
    `Papers.arxiv_2611_20987.mem_conjugateOrderPreservingUnion_of_exists_fixedPoint`,
    `Papers.arxiv_2611_20987.mem_conjugateOrderPreservingUnion_iff_exists_fixedPoint`,
    `Papers.arxiv_2611_20987.conjugateOrderPreservingUnion_eq_fixedPoint`,
    `Papers.arxiv_2611_20987.fin4NotCyclicShiftNotUnion_spec`,
    `Papers.arxiv_2611_20987.mem_conjugateOrderPreservingUnion_of_isIdempotentElem`,
    `Papers.arxiv_2611_20987.closure_idempotents_eq_closure_conjugateOrderPreservingUnion`.
  - Section 4 (`lines 998–1073`, `\label{lem:4.16}`, `\label{lem:4.17}`, `\label{lem:4.18}`,
    Theorem 4.19, $\mathrm{OP}_6$ 2-component example):
    `Papers.arxiv_2611_20987.exists_mul_cyclicShift_pow_mem_conjugateOrderPreservingUnion`,
    `Papers.arxiv_2611_20987.shiftStepMap`,
    `Papers.arxiv_2611_20987.shiftStepMap_mem_conjugateOrderPreservingUnion`,
    `Papers.arxiv_2611_20987.mul_cyclicShift_mem_closure_conjugateOrderPreservingUnion`,
    `Papers.arxiv_2611_20987.closure_conjugateOrderPreservingUnion_eq`,
    `Papers.arxiv_2611_20987.closure_idempotents_orientationPreservingMonoid_eq`,
    `Papers.arxiv_2611_20987.fin6TwoCompExample_spec`.
-/

@[expose] public section

namespace Papers.arxiv_2611_20987

section FixedPointsAndDigraph

/-- `InFuncCycle f x` holds when `x` lies on a directed cycle of the functional digraph of `f`. -/
def InFuncCycle {X : Type*} (f : X → X) (x : X) : Prop :=
  ∃ p : ℕ, 0 < p ∧ f^[p] x = x

/-- Definitional unfolding of `Papers.arxiv_2611_20987.InFuncCycle`. -/
lemma inFuncCycle_def {X : Type*} (f : X → X) (x : X) :
    InFuncCycle f x = ∃ p : ℕ, 0 < p ∧ f^[p] x = x :=
  rfl

/-- Simp characterization of `Papers.arxiv_2611_20987.InFuncCycle`. -/
@[simp, grind =]
theorem inFuncCycle_iff {X : Type*} {f : X → X} {x : X} :
    InFuncCycle f x ↔ ∃ p : ℕ, 0 < p ∧ f^[p] x = x :=
  Iff.rfl

/-- `Papers.arxiv_2611_20987.InFuncCycle f x` is equivalent to `x ∈ Function.periodicPts f`. -/
theorem inFuncCycle_iff_mem_periodicPts {X : Type*} {f : X → X} {x : X} :
    InFuncCycle f x ↔ x ∈ Function.periodicPts f :=
  Iff.rfl

/-- Two vertices `x` and `y` lie in the same connected component of the functional digraph
of `f` when `∃ p q, f^[p] x = f^[q] y`. -/
def funcComponentRel {X : Type*} (f : X → X) (x y : X) : Prop :=
  ∃ p q : ℕ, f^[p] x = f^[q] y

/-- Definitional unfolding of `Papers.arxiv_2611_20987.funcComponentRel`. -/
lemma funcComponentRel_def {X : Type*} (f : X → X) (x y : X) :
    funcComponentRel f x y = ∃ p q : ℕ, f^[p] x = f^[q] y :=
  rfl

/-- Simp characterization of `Papers.arxiv_2611_20987.funcComponentRel`. -/
@[simp, grind =]
theorem funcComponentRel_iff {X : Type*} {f : X → X} {x y : X} :
    funcComponentRel f x y ↔ ∃ p q : ℕ, f^[p] x = f^[q] y :=
  Iff.rfl

/-- `Papers.arxiv_2611_20987.funcComponentRel f` is an equivalence relation on `X`. -/
theorem funcComponentRel_equivalence {X : Type*} (f : X → X) :
    Equivalence (funcComponentRel f) where
  refl x := ⟨0, 0, rfl⟩
  symm := fun ⟨p, q, hpq⟩ ↦ ⟨q, p, hpq.symm⟩
  trans := fun ⟨p₁, q₁, h₁⟩ ⟨p₂, q₂, h₂⟩ ↦
    ⟨p₁ + p₂, q₂ + q₁, by
      rw [add_comm p₁ p₂, Function.iterate_add_apply, h₁,
        ← Function.iterate_add_apply, add_comm p₂ q₁, Function.iterate_add_apply, h₂,
        ← Function.iterate_add_apply, add_comm q₁ q₂]⟩

/-- Setoid of connected components of the functional digraph of `f`. -/
def funcComponentSetoid {X : Type*} (f : X → X) : Setoid X :=
  ⟨funcComponentRel f, funcComponentRel_equivalence f⟩

private lemma pow_unop_eq_iterate {n : ℕ} (α : orientationPreservingMonoid n) (k : ℕ) :
    ((α ^ k).1.unop : Fin n → Fin n) = (α.1.unop : Fin n → Fin n)^[k] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, Submonoid.coe_mul, MulOpposite.unop_mul]
    funext x
    have h1 := Function.iterate_succ_apply' (α.1.unop : Fin n → Fin n) k x
    have h2 : ((α ^ k).1.unop : Fin n → Fin n) x = (α.1.unop : Fin n → Fin n)^[k] x :=
      congrFun ih x
    change α.1.unop (((α ^ k).1.unop : Fin n → Fin n) x) = _
    rw [h1, h2]

private lemma triple_shifted_lt_of_isCyclicSeq_min {n : ℕ} [NeZero n] (x a b : Fin n)
    (hxb : x ≠ b) (hab : a ≠ b)
    (hcyc : IsCyclicSeq (fun t : Fin 3 ↦ [x, a, b][t])) :
    a - x < b - x := by
  have hcyc' : IsCyclicSeq (fun t : Fin 3 ↦ [x - x, a - x, b - x][t]) := by
    have hrot := (isCyclicSeq_shiftedLinearOrder_iff_isCyclicSeq x
      (fun t : Fin 3 ↦ [x, a, b][t])).mpr hcyc
    rw [isCyclicSeq_shiftedLinearOrder_iff] at hrot
    have heq : (fun t : Fin 3 ↦ [x, a, b][t] - x) =
        (fun t : Fin 3 ↦ [x - x, a - x, b - x][t]) := by
      ext t; fin_cases t <;> rfl
    rwa [heq] at hrot
  rw [sub_self] at hcyc'
  have hb0 : (0 : Fin n) < b - x := by
    rw [Fin.pos_iff_ne_zero, sub_ne_zero]
    exact hxb.symm
  have hab' : a - x ≠ b - x := fun h ↦ hab (sub_left_inj.mp h)
  rcases lt_trichotomy (a - x) (b - x) with hlt | heq | hgt
  · exact hlt
  · exact absurd heq hab'
  · exfalso
    have hc := isCyclicSeq_iff.mp hcyc'
    have h1 : ([0, a - x, b - x][((1 : Fin 3) + 1)] : Fin n) < [0, a - x, b - x][1] := hgt
    have h2 : ([0, a - x, b - x][((2 : Fin 3) + 1)] : Fin n) < [0, a - x, b - x][2] := hb0
    exact absurd (hc 1 2 h1 h2) (by decide)

/-- An orientation-preserving mapping $\alpha \in \mathrm{OP}_n$ cannot have both a fixed
point and a non-trivial cycle. -/
theorem not_exists_fixedPoint_and_nontrivial_cycle {n : ℕ}
    {α : orientationPreservingMonoid n} {x y : Fin n} {p : ℕ}
    (hx : α.1.unop x = x) (hp : 0 < p) (hy : (α.1.unop : Fin n → Fin n)^[p] y = y)
    (hne : α.1.unop y ≠ y) :
    False := by
  have : NeZero n := ⟨x.pos.ne'⟩
  let f : Fin n → Fin n := α.1.unop
  have hx' : f x = x := hx
  have hy' : f^[p] y = y := hy
  have hne' : f y ≠ y := hne
  have hle_total : ∃ i : Fin n, f^[p] i = i ∧ i - x < f i - x := by
    by_contra hno
    push Not at hno
    have hchain : ∀ j : ℕ, j < p → (f^[j + 1] y) - x ≤ (f^[j] y) - x := fun j _ ↦ by
      rw [Function.iterate_succ_apply']
      exact hno (f^[j] y) (by
        rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hy'])
    have hy_le : y - x ≤ f y - x := by
      have hmid : ∀ k : ℕ, k ≤ p → (f^[p] y) - x ≤ (f^[k] y) - x := by
        intro k hk
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
        rw [hd]
        clear hk hd
        induction d with
        | zero => simp
        | succ d ihd =>
          have h1 := hno (f^[k + d] y) (by
            rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hy'])
          rw [← add_assoc, Function.iterate_succ_apply']
          exact h1.trans ihd
      have h1 := hmid 1 hp
      rw [hy', Function.iterate_one] at h1
      exact h1
    have h0 := hchain 0 hp
    simp only [Function.iterate_zero, id_eq] at h0
    exact hne' (sub_left_inj.mp (le_antisymm h0 hy_le))
  obtain ⟨i, hi_cyc, hi_lt⟩ := hle_total
  have hi_ne_fi : f i ≠ i := fun h ↦ by rw [h] at hi_lt; exact lt_irrefl _ hi_lt
  have hp_mod : ∀ m : ℕ, ∃ q : ℕ, m + q = p * (m / p + 1) := fun m ↦
    ⟨p * (m / p + 1) - m, by
      have hdiv := Nat.div_add_mod m p
      have hmod : m % p < p := Nat.mod_lt m hp
      rw [Nat.mul_add, mul_one]
      omega⟩
  have hf_p : ∀ u : Fin n, f^[p] u = u → ∀ r : ℕ, f^[p * r] u = u := fun u hu r ↦ by
    induction r with
    | zero => simp
    | succ r ihr => rw [mul_add, mul_one, Function.iterate_add_apply, hu, ihr]
  have hcyc_ne_x : ∀ m : ℕ, f^[m] i ≠ x := by
    intro m hm
    obtain ⟨q, hq⟩ := hp_mod m
    have hfq : f^[q] x = x := by
      clear hm hq
      induction q with
      | zero => simp
      | succ q ihq => rw [Function.iterate_succ_apply', ihq, hx']
    have heq := hf_p i hi_cyc (m / p + 1)
    rw [← hq, add_comm m q, Function.iterate_add_apply, hm, hfq] at heq
    exact hi_ne_fi (by rw [← heq, hx'])
  have hcyc_step_ne : ∀ m : ℕ, f^[m] i ≠ f^[m + 1] i := by
    intro m hm
    obtain ⟨q, hq⟩ := hp_mod m
    have heq1 := congrArg (f^[q]) hm
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm q m, hq] at heq1
    have hq1 : q + (m + 1) = p * (m / p + 1) + 1 := by omega
    rw [hq1, add_comm (p * (m / p + 1)) 1, Function.iterate_add_apply,
      hf_p i hi_cyc, Function.iterate_one] at heq1
    exact hi_ne_fi heq1.symm
  have hmono : ∀ m : ℕ, (f^[m] i) - x < (f^[m + 1] i) - x := by
    intro m
    induction m with
    | zero => simpa using hi_lt
    | succ m ih =>
      have h1 : x ≠ f^[m] i := (hcyc_ne_x m).symm
      have h2 : x ≠ f^[m + 1] i := (hcyc_ne_x (m + 1)).symm
      have h3 : f^[m] i ≠ f^[m + 1] i := hcyc_step_ne m
      have ha1 : α.1.unop x ≠ α.1.unop (f^[m] i) := by
        rw [hx]
        change x ≠ f (f^[m] i)
        rw [← Function.iterate_succ_apply' f]
        exact (hcyc_ne_x (m + 1)).symm
      have ha2 : α.1.unop x ≠ α.1.unop (f^[m + 1] i) := by
        rw [hx]
        change x ≠ f (f^[m + 1] i)
        rw [← Function.iterate_succ_apply' f]
        exact (hcyc_ne_x (m + 2)).symm
      have ha3 : α.1.unop (f^[m] i) ≠ α.1.unop (f^[m + 1] i) := by
        change f (f^[m] i) ≠ f (f^[m + 1] i)
        rw [← Function.iterate_succ_apply' f, ← Function.iterate_succ_apply' f]
        exact hcyc_step_ne (m + 1)
      have hcyc_shift : IsCyclicSeq (fun t : Fin 3 ↦ [x, f^[m] i, f^[m + 1] i][t]) := by
        rw [← isCyclicSeq_shiftedLinearOrder_iff_isCyclicSeq x,
          isCyclicSeq_shiftedLinearOrder_iff]
        have heq : (fun t : Fin 3 ↦ [x, f^[m] i, f^[m + 1] i][t] - x) =
            (fun t : Fin 3 ↦ [0, (f^[m] i) - x, (f^[m + 1] i) - x][t]) := by
          ext t; fin_cases t <;> simp
        rw [heq, isCyclicSeq_iff]
        have h2' : ∀ k : Fin 3,
            [0, (f^[m] i) - x, (f^[m + 1] i) - x][k + 1] <
              [0, (f^[m] i) - x, (f^[m + 1] i) - x][k] → k = 2 := fun k hk ↦ by
          fin_cases k
          · exact False.elim (not_lt_of_ge (Fin.zero_le _) hk)
          · exact False.elim (lt_asymm ih hk)
          · rfl
        intro k₁ k₂ hk₁ hk₂
        exact (h2' k₁ hk₁).trans (h2' k₂ hk₂).symm
      have hcyc_img := (isCyclicSeq_map_triple_iff α.2 h1 h2 h3 ha1 ha2 ha3).mpr hcyc_shift
      have htri : (fun t : Fin 3 ↦
            [α.1.unop x, α.1.unop (f^[m] i), α.1.unop (f^[m + 1] i)][t]) =
          (fun t : Fin 3 ↦ [x, f^[m + 1] i, f^[m + 2] i][t]) := by
        funext t
        fin_cases t
        · exact hx
        · exact (Function.iterate_succ_apply' f m i).symm
        · exact (Function.iterate_succ_apply' f (m + 1) i).symm
      rw [htri] at hcyc_img
      exact triple_shifted_lt_of_isCyclicSeq_min x (f^[m + 1] i) (f^[m + 2] i)
        (hcyc_ne_x (m + 2)).symm (hcyc_step_ne (m + 1)) hcyc_img
  have hstrict : ∀ k : ℕ, (f^[0] i) - x < (f^[k + 1] i) - x := fun k ↦ by
    induction k with
    | zero => exact hmono 0
    | succ k ihk => exact ihk.trans (hmono (k + 1))
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hlt := hstrict k
  rw [show k + 1 = p from hk.symm, hi_cyc, Function.iterate_zero, id_eq] at hlt
  exact lt_irrefl _ hlt

/-- An orientation-preserving mapping $\alpha \in \mathrm{OP}_n$ cannot have two cycles of
different minimal lengths. -/
theorem minimalPeriod_eq_of_mem_periodicPts {n : ℕ} (α : orientationPreservingMonoid n)
    {x y : Fin n} (hx : x ∈ Function.periodicPts (α.1.unop : Fin n → Fin n))
    (hy : y ∈ Function.periodicPts (α.1.unop : Fin n → Fin n)) :
    Function.minimalPeriod (α.1.unop : Fin n → Fin n) x =
      Function.minimalPeriod (α.1.unop : Fin n → Fin n) y := by
  let f : Fin n → Fin n := α.1.unop
  let t := Function.minimalPeriod f x
  let r := Function.minimalPeriod f y
  have ht_pos : 0 < t := Function.minimalPeriod_pos_of_mem_periodicPts hx
  have hr_pos : 0 < r := Function.minimalPeriod_pos_of_mem_periodicPts hy
  wlog htr : t ≤ r generalizing x y
  · exact (this (x := y) (y := x) hy hx hr_pos ht_pos (le_of_not_ge htr)).symm
  rcases eq_or_lt_of_le htr with heq | hlt
  · exact heq
  · exfalso
    let β : orientationPreservingMonoid n := α ^ t
    have hβ_unop : (β.1.unop : Fin n → Fin n) = f^[t] := pow_unop_eq_iterate α t
    have hβx : β.1.unop x = x := by
      rw [hβ_unop]
      exact Function.iterate_minimalPeriod
    have hβy_per : (β.1.unop : Fin n → Fin n)^[r] y = y := by
      rw [hβ_unop, ← Function.iterate_mul, mul_comm, Function.iterate_mul]
      clear hx hy ht_pos hr_pos htr hlt hβx hβ_unop β
      induction t with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, Function.iterate_minimalPeriod]
    have hβy_ne : β.1.unop y ≠ y := by
      rw [hβ_unop]
      exact fun heq ↦
        absurd (Function.IsPeriodicPt.minimalPeriod_le ht_pos heq) (not_le_of_gt hlt)
    exact not_exists_fixedPoint_and_nontrivial_cycle hβx hr_pos hβy_per hβy_ne

/-- If $\alpha \in \mathrm{OP}_n$ has a fixed point, then every periodic point of $\alpha$ is a
fixed point. -/
theorem apply_eq_self_of_exists_fixedPoint_of_inFuncCycle {n : ℕ}
    {α : orientationPreservingMonoid n} (hfix : ∃ x : Fin n, α.1.unop x = x)
    {y : Fin n} (hy : InFuncCycle (α.1.unop : Fin n → Fin n) y) : α.1.unop y = y := by
  obtain ⟨x, hx⟩ := hfix
  obtain ⟨p, hp, hpy⟩ := hy
  by_contra hne
  exact not_exists_fixedPoint_and_nontrivial_cycle hx hp hpy hne

private lemma exists_fixedPoint_iterate_n_of_exists_fixedPoint {n : ℕ}
    {α : orientationPreservingMonoid n} (hfix : ∃ x : Fin n, α.1.unop x = x) (y : Fin n) :
    α.1.unop ((α.1.unop : Fin n → Fin n)^[n] y) = (α.1.unop : Fin n → Fin n)^[n] y := by
  let f : Fin n → Fin n := α.1.unop
  let g : Fin (n + 1) → Fin n := fun k ↦ f^[k.val] y
  have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hcard
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)
  have hper : InFuncCycle f (f^[i.val] y) :=
    ⟨j.val - i.val, Nat.sub_pos_of_lt hlt, by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
      exact heq.symm⟩
  have hfx : f (f^[i.val] y) = f^[i.val] y :=
    apply_eq_self_of_exists_fixedPoint_of_inFuncCycle hfix hper
  have hconst : ∀ d : ℕ, f^[i.val + d] y = f^[i.val] y := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih => rw [← add_assoc, Function.iterate_succ_apply', ih, hfx]
  have hle : i.val ≤ n := by have := i.isLt; omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  have hfn : f^[n] y = f^[i.val + d] y := congrArg (fun k ↦ f^[k] y) hd
  change f (f^[n] y) = f^[n] y
  rw [hfn, hconst d]
  exact hfx

private lemma funcComponentRel_iff_iterate_n_eq {n : ℕ} {α : orientationPreservingMonoid n}
    (hfix : ∃ x : Fin n, α.1.unop x = x) (y z : Fin n) :
    funcComponentRel (α.1.unop : Fin n → Fin n) y z ↔
      (α.1.unop : Fin n → Fin n)^[n] y = (α.1.unop : Fin n → Fin n)^[n] z := by
  let f : Fin n → Fin n := α.1.unop
  have hf_n : ∀ u : Fin n, f (f^[n] u) = f^[n] u :=
    exists_fixedPoint_iterate_n_of_exists_fixedPoint hfix
  have hf_add : ∀ u : Fin n, ∀ p : ℕ, f^[n] (f^[p] u) = f^[n] u := fun u p ↦ by
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
    induction p with
    | zero => simp
    | succ p ih => rw [Function.iterate_succ_apply', ih, hf_n]
  constructor
  · rintro ⟨p, q, hpq⟩
    change f^[n] y = f^[n] z
    rw [← hf_add y p, hpq, hf_add z q]
  · intro heq
    exact ⟨n, n, heq⟩

/-- If $\alpha \in \mathrm{OP}_n$ has a fixed point, every connected component of the digraph
of $\alpha$ is cyclically convex (a cyclic interval). -/
theorem isCyclicConvex_funcComponent_of_exists_fixedPoint {n : ℕ}
    {α : orientationPreservingMonoid n} (hfix : ∃ x : Fin n, α.1.unop x = x) (y : Fin n) :
    IsCyclicConvex {z : Fin n | funcComponentRel (α.1.unop : Fin n → Fin n) y z} := by
  have heq : {z : Fin n | funcComponentRel (α.1.unop : Fin n → Fin n) y z} =
      (α ^ n).1.unop ⁻¹' {(α.1.unop : Fin n → Fin n)^[n] y} := by
    have hpow : ((α ^ n).1.unop : Fin n → Fin n) = (α.1.unop : Fin n → Fin n)^[n] :=
      pow_unop_eq_iterate α n
    ext z
    simp only [Set.mem_ofPred_eq]
    change funcComponentRel (α.1.unop : Fin n → Fin n) y z ↔
      ((α ^ n).1.unop : Fin n → Fin n) z = (α.1.unop : Fin n → Fin n)^[n] y
    rw [hpow, funcComponentRel_iff_iterate_n_eq hfix, eq_comm]
  rw [heq]
  apply isCyclicConvex_preimage_singleton (α ^ n).2
  refine ⟨y, ?_⟩
  rw [pow_unop_eq_iterate α n]

private lemma exists_k_monotone_shifted_of_isCyclicSeq_zero {n : ℕ} [NeZero n]
    {g : Fin n → Fin n} (hg : IsCyclicSeq g) (hg0 : g 0 = 0) :
    ∃ k : Fin n,
      @Monotone (Fin n) (Fin n) (shiftedLinearOrder k).toPreorder
        (shiftedLinearOrder k).toPreorder g := by
  by_cases hmono : Monotone g
  · refine ⟨0, fun i j hij ↦ ?_⟩
    simpa only [shiftedLinearOrder_le_iff, sub_zero] using hmono (by simpa using hij)
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    subst hm
    have hnot : ¬ ∀ r : Fin m, g r.castSucc ≤ g r.succ := fun h ↦
      hmono (Fin.monotone_iff_le_succ.mpr h)
    push Not at hnot
    obtain ⟨r, hr⟩ := hnot
    let r₀ : Fin (m + 1) := r.castSucc
    have hr_drop : g (r₀ + 1) < g r₀ := by
      have hsucc : r₀ + 1 = r.succ := by ext; simp [r₀]
      simpa only [hsucc] using hr
    have hcyc := isCyclicSeq_iff.mp hg
    have huniq : ∀ j : Fin (m + 1), g (j + 1) < g j → j = r₀ := fun j hj ↦
      hcyc j r₀ hj hr_drop
    have hstep_le : ∀ j : Fin m, j ≠ r → g j.castSucc ≤ g j.succ := by
      intro j hj
      by_contra hlt
      rw [not_le] at hlt
      have hsucc : j.castSucc + 1 = j.succ := by ext; simp
      have heq := huniq j.castSucc (by simpa only [hsucc] using hlt)
      have hv : j.castSucc.val = r₀.val := congrArg Fin.val heq
      exact hj (Fin.ext hv)
    have hrange_mono : ∀ a b : ℕ, (ha : a < m + 1) → (hb : b < m + 1) →
        (a ≤ b ∧ b ≤ r.val ∨ r.val + 1 ≤ a ∧ a ≤ b) →
        (g ⟨a, ha⟩).val ≤ (g ⟨b, hb⟩).val := by
      intro a b ha hb hab
      have hab_le : a ≤ b := by
        rcases hab with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact h1.trans (by omega)
        · exact h2
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab_le
      clear hab_le
      induction d with
      | zero => simp
      | succ d ihd =>
        have hlt_j : a + d < m := by omega
        let j : Fin m := ⟨a + d, hlt_j⟩
        have hj_ne : j ≠ r := by
          intro heq
          have hv : a + d = r.val := congrArg Fin.val heq
          rcases hab with ⟨-, hbr⟩ | ⟨hra, -⟩ <;> omega
        have hstep : (g ⟨a + d, by omega⟩).val ≤ (g ⟨a + d + 1, hb⟩).val :=
          Fin.le_def.mp (hstep_le j hj_ne)
        have ih' := ihd (by omega) (by rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        exact ih'.trans hstep
    have hlast_le0 : g (Fin.last m) ≤ g 0 := by
      by_contra hlt
      rw [not_le] at hlt
      have hadd : Fin.last m + 1 = 0 := Fin.ext (by simp)
      have heq := huniq (Fin.last m) (by simpa only [hadd] using hlt)
      have hv : m = r.val := congrArg Fin.val heq
      have := r.isLt
      omega
    have hg_zero_tail : ∀ j : Fin (m + 1), r.val + 1 ≤ j.val → g j = 0 := by
      intro j hj
      have hj_le_m : j.val ≤ m := Nat.le_of_lt_succ j.isLt
      have h1 := hrange_mono j.val m j.isLt (Nat.lt_succ_self m) (Or.inr ⟨hj, hj_le_m⟩)
      have h2 : (g ⟨m, Nat.lt_succ_self m⟩).val = 0 := by
        have hle0 : (g (Fin.last m)).val ≤ (g 0).val := hlast_le0
        rw [hg0, Fin.val_zero] at hle0
        change (g ⟨m, Nat.lt_succ_self m⟩).val ≤ 0 at hle0
        omega
      have h3 : g ⟨j.val, j.isLt⟩ = g j := rfl
      rw [h3] at h1
      exact Fin.ext (by rw [Fin.val_zero]; omega)
    by_cases hgr : (g r₀).val < r.val + 1
    · refine ⟨r.succ, fun i j hij ↦ ?_⟩
      let k : Fin (m + 1) := r.succ
      have hk_val : k.val = r.val + 1 := rfl
      change (g i - k).val ≤ (g j - k).val
      change (i - k : Fin (m + 1)) ≤ (j - k : Fin (m + 1)) at hij
      have hij' : (i - k).val ≤ (j - k).val := Fin.le_def.mp hij
      have hsub_ge : ∀ u : Fin (m + 1), k ≤ u →
          (u - k).val = u.val - k.val ∧ (g u - k).val = m + 1 - k.val := fun u hu ↦ by
        have hg0' : g u = 0 := hg_zero_tail u (by simpa [k] using Fin.le_def.mp hu)
        have hneg : ((0 : Fin (m + 1)) - k).val = m + 1 - k.val := by
          rw [Fin.val_sub, Fin.val_zero, add_zero, Nat.mod_eq_of_lt (by omega)]
        rw [Fin.coe_sub_iff_le.mpr hu, hg0', hneg]
        exact ⟨rfl, rfl⟩
      have hsub_lt : ∀ u : Fin (m + 1), u < k →
          (u - k).val = m + 1 - k.val + u.val ∧
          (g u - k).val = m + 1 - k.val + (g u).val := fun u hu ↦ by
        have hur : u.val ≤ r.val := by change u.val < r.val + 1 at hu; omega
        have hgu_le' := hrange_mono u.val r.val u.isLt (by omega)
          (Or.inl ⟨hur, le_rfl⟩)
        have hgu_le : (g u).val ≤ (g r₀).val := hgu_le'
        have hgu_lt : g u < k := Fin.lt_def.mpr (by rw [hk_val]; omega)
        refine ⟨?_, ?_⟩
        · rw [Fin.val_sub, Nat.mod_eq_of_lt (by have := k.isLt; have := Fin.lt_def.mp hu; omega)]
        · rw [Fin.val_sub, Nat.mod_eq_of_lt
            (by have := k.isLt; have := Fin.lt_def.mp hgu_lt; omega)]
      by_cases hi : k ≤ i <;> by_cases hj : k ≤ j
      · rw [(hsub_ge i hi).2, (hsub_ge j hj).2]
      · rw [not_le] at hj
        rw [(hsub_ge i hi).2, (hsub_lt j hj).2]
        omega
      · rw [not_le] at hi
        rw [(hsub_lt i hi).1, (hsub_ge j hj).1] at hij'
        have := j.isLt
        omega
      · rw [not_le] at hi hj
        rw [(hsub_lt i hi).1, (hsub_lt j hj).1] at hij'
        rw [(hsub_lt i hi).2, (hsub_lt j hj).2]
        have hle_ij : i.val ≤ j.val := by omega
        have hjr : j.val ≤ r.val := by change j.val < r.val + 1 at hj; omega
        have hmono_ij : (g i).val ≤ (g j).val :=
          hrange_mono i.val j.val i.isLt j.isLt (Or.inl ⟨hle_ij, hjr⟩)
        omega
    · rw [not_lt] at hgr
      have hr_pos : 1 ≤ r.val := by
        by_contra h0
        have hr0 : r.val = 0 := by omega
        have hr₀0 : r₀ = 0 := Fin.ext hr0
        rw [hr₀0, hg0, Fin.val_zero] at hgr
        omega
      let S : Finset (Fin (m + 1)) :=
        Finset.univ.filter fun t ↦ 1 ≤ t.val ∧ t.val ≤ r.val ∧ t.val ≤ (g t).val
      have hr₀_mem : r₀ ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_pos, le_rfl,
          by change r.val ≤ (g r₀).val; omega⟩
      have hS : S.Nonempty := ⟨r₀, hr₀_mem⟩
      let k : Fin (m + 1) := S.min' hS
      have hk_spec := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
      have hk_pos : 1 ≤ k.val := hk_spec.1
      have hk_le_r : k.val ≤ r.val := hk_spec.2.1
      have hk_le_gk : k.val ≤ (g k).val := hk_spec.2.2
      have hlt_k : ∀ u : Fin (m + 1), u < k → (g u).val < k.val := fun u hu ↦ by
        rcases Nat.eq_zero_or_pos u.val with hu0 | hupos
        · have hu_eq : u = 0 := Fin.ext hu0
          rw [hu_eq, hg0, Fin.val_zero]
          omega
        · have hu_not : u ∉ S := fun hmem ↦
            absurd (Finset.min'_le S u hmem) (not_le_of_gt hu)
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_le] at hu_not
          have hu_lt : u.val < k.val := hu
          exact (hu_not hupos (by omega)).trans hu_lt
      have hsub_lt : ∀ u : Fin (m + 1), u < k →
          (u - k).val = m + 1 - k.val + u.val ∧
          (g u - k).val = m + 1 - k.val + (g u).val := fun u hu ↦ by
        have hgu_lt := hlt_k u hu
        refine ⟨?_, ?_⟩
        · rw [Fin.val_sub, Nat.mod_eq_of_lt (by have := k.isLt; have := Fin.lt_def.mp hu; omega)]
        · rw [Fin.val_sub, Nat.mod_eq_of_lt (by have := k.isLt; omega)]
      have hsub_mid : ∀ u : Fin (m + 1), k ≤ u → u ≤ r₀ →
          (u - k).val = u.val - k.val ∧ (g u - k).val = (g u).val - k.val := fun u hu hur ↦ by
        have hle_ku : (g k).val ≤ (g u).val :=
          hrange_mono k.val u.val k.isLt u.isLt (Or.inl ⟨hu, hur⟩)
        have hku_le : k ≤ g u := Fin.mk_le_mk.mpr (hk_le_gk.trans hle_ku)
        exact ⟨Fin.coe_sub_iff_le.mpr hu, Fin.coe_sub_iff_le.mpr hku_le⟩
      have hsub_tail : ∀ u : Fin (m + 1), r₀ < u →
          (u - k).val = u.val - k.val ∧ (g u - k).val = m + 1 - k.val := fun u hu ↦ by
        have hk_le_u : k ≤ u := Fin.le_def.mpr (by have : r.val < u.val := hu; omega)
        have hg0' : g u = 0 := hg_zero_tail u (by have : r.val < u.val := hu; omega)
        have hneg : ((0 : Fin (m + 1)) - k).val = m + 1 - k.val := by
          rw [Fin.val_sub, Fin.val_zero, add_zero, Nat.mod_eq_of_lt (by omega)]
        rw [Fin.coe_sub_iff_le.mpr hk_le_u, hg0', hneg]
        exact ⟨rfl, rfl⟩
      refine ⟨k, fun i j hij ↦ ?_⟩
      change (g i - k).val ≤ (g j - k).val
      change (i - k : Fin (m + 1)) ≤ (j - k : Fin (m + 1)) at hij
      have hij' : (i - k).val ≤ (j - k).val := Fin.le_def.mp hij
      by_cases hi : i < k
      · have hj : j < k := by
          by_contra hge
          rw [not_lt] at hge
          rw [(hsub_lt i hi).1, Fin.coe_sub_iff_le.mpr hge] at hij'
          have := j.isLt
          omega
        rw [(hsub_lt i hi).1, (hsub_lt j hj).1] at hij'
        rw [(hsub_lt i hi).2, (hsub_lt j hj).2]
        have hj_le_r : j.val ≤ r.val := by have : j.val < k.val := hj; omega
        have hmono_ij : (g i).val ≤ (g j).val :=
          hrange_mono i.val j.val i.isLt j.isLt (Or.inl ⟨by omega, hj_le_r⟩)
        omega
      · rw [not_lt] at hi
        by_cases hj : j < k
        · rw [(hsub_lt j hj).2]
          by_cases hir : i ≤ r₀
          · rw [(hsub_mid i hi hir).2]
            have := (g i).isLt
            omega
          · rw [not_le] at hir
            rw [(hsub_tail i hir).2]
            omega
        · rw [not_lt] at hj
          rw [Fin.coe_sub_iff_le.mpr hi, Fin.coe_sub_iff_le.mpr hj] at hij'
          have hij_val : i.val ≤ j.val := by
            have : k.val ≤ i.val := hi
            have : k.val ≤ j.val := hj
            omega
          by_cases hir : i ≤ r₀ <;> by_cases hjr : j ≤ r₀
          · rw [(hsub_mid i hi hir).2, (hsub_mid j hj hjr).2]
            have hmono_ij : (g i).val ≤ (g j).val :=
              hrange_mono i.val j.val i.isLt j.isLt (Or.inl ⟨hij_val, hjr⟩)
            have hgk_i : k.val ≤ (g i).val :=
              hk_le_gk.trans (hrange_mono k.val i.val k.isLt i.isLt (Or.inl ⟨hi, hir⟩))
            omega
          · rw [not_le] at hjr
            rw [(hsub_mid i hi hir).2, (hsub_tail j hjr).2]
            have := (g i).isLt
            omega
          · rw [not_le] at hir
            exact absurd (hij_val.trans hjr) (not_le_of_gt hir)
          · rw [not_le] at hir hjr
            rw [(hsub_tail i hir).2, (hsub_tail j hjr).2]

/-- If $\alpha \in \mathrm{OP}_n$ ($n \ge 1$) has a fixed point, then $\alpha \in U$. -/
theorem mem_conjugateOrderPreservingUnion_of_exists_fixedPoint {n : ℕ} [NeZero n]
    {α : orientationPreservingMonoid n} (hfix : ∃ x : Fin n, α.1.unop x = x) :
    α ∈ conjugateOrderPreservingUnion n := by
  obtain ⟨x, hx⟩ := hfix
  let g : Fin n → Fin n := fun t ↦ α.1.unop (x + t) - x
  have hg_cyc : IsCyclicSeq g := by
    rw [show g = fun t ↦ (fun u ↦ α.1.unop (u + x)) t - x from by
      ext t; simp [g, add_comm]]
    rw [← isCyclicSeq_shiftedLinearOrder_iff x]
    rw [isCyclicSeq_shiftedLinearOrder_iff_isCyclicSeq x]
    rw [IsCyclicSeq.rotate α.1.unop x]
    exact α.2
  have hg0 : g 0 = 0 := by simp [g, hx]
  obtain ⟨k, hk⟩ := exists_k_monotone_shifted_of_isCyclicSeq_zero hg_cyc hg0
  refine ⟨(x + k).val, ?_⟩
  rw [mem_conjugateOrderPreservingMonoid_iff_monotone_shifted_fin]
  intro u v huv
  change α.1.unop u - (x + k) ≤ α.1.unop v - (x + k)
  have huv'' : @LE.le (Fin n) (shiftedLinearOrder k).toPreorder.toLE (u - x) (v - x) := by
    change (u - x) - k ≤ (v - x) - k
    have huv' : u - (x + k) ≤ v - (x + k) := huv
    simpa only [sub_add_eq_sub_sub] using huv'
  have hg_mono := hk huv''
  change g (u - x) - k ≤ g (v - x) - k at hg_mono
  simpa only [g, add_sub_cancel, sub_add_eq_sub_sub] using hg_mono

private lemma mem_finCyclicInterval_of_not_mem {n : ℕ} [NeZero n] {c d z a b x : Fin n}
    (hz : z ∉ finCyclicInterval c d) (ha : a ∈ finCyclicInterval c d)
    (hx : x ∈ finCyclicInterval c d) (hab : a - z ≤ b - z) (hbx : b - z ≤ x - z) :
    b ∈ finCyclicInterval c d := by
  rw [mem_finCyclicInterval_iff] at hz ha hx ⊢
  rw [not_le] at hz
  have hcz_ne : c ≠ z := by
    rintro rfl
    have h0 : c - c ≤ d - c := by rw [sub_self]; exact Fin.zero_le _
    exact (not_le_of_gt hz) h0
  have h_sub : ∀ w : Fin n, w ∈ finCyclicInterval c d →
      (w - z).1 = n - (z - c).1 + (w - c).1 := fun w hw ↦ by
    rw [mem_finCyclicInterval_iff] at hw
    have hlt : w - c < z - c := hw.trans_lt hz
    have heq : w - z = (w - c) - (z - c) := (sub_sub_sub_cancel_right w z c).symm
    rw [heq, Fin.val_sub, Nat.mod_eq_of_lt (by
      have := (z - c).isLt; have : (w - c).1 < (z - c).1 := hlt; omega)]
  have ha_val := h_sub a (mem_finCyclicInterval_iff.mpr ha)
  have hx_val := h_sub x (mem_finCyclicInterval_iff.mpr hx)
  have hba : (a - z).1 ≤ (b - z).1 := hab
  have hxb : (b - z).1 ≤ (x - z).1 := hbx
  have hbz_ge : n - (z - c).1 ≤ (b - z).1 := by omega
  have hbz_lt_n : (b - z).1 < n := (b - z).isLt
  have hbc : (b - c).1 = (b - z).1 - (n - (z - c).1) := by
    have heq : b - c = (b - z) + (z - c) := by simp [sub_add_sub_cancel]
    rw [heq, Fin.val_add]
    have hsum_ge : n ≤ (b - z).1 + (z - c).1 := by omega
    have hsum_lt : (b - z).1 + (z - c).1 < n + n := by
      have := (z - c).isLt; omega
    have hmod : ((b - z).1 + (z - c).1) % n = (b - z).1 + (z - c).1 - n := by
      rw [← Nat.mod_eq_of_lt (show (b - z).1 + (z - c).1 - n < n by omega)]
      exact Nat.mod_eq_sub_mod hsum_ge
    rw [hmod]
    omega
  rw [Fin.le_def, hbc]
  have hxc : (x - c).1 ≤ (d - c).1 := hx
  omega

private lemma mem_finCyclicInterval_between {n : ℕ} [NeZero n] {i c d z a b x : Fin n}
    (hz : z ∉ finCyclicInterval c d) (ha : a ∈ finCyclicInterval c d)
    (hx : x ∈ finCyclicInterval c d)
    (hab : a - i ≤ b - i) (hbx : b - i ≤ x - i) (hxz : x - i < z - i) :
    b ∈ finCyclicInterval c d := by
  have hsub_z : ∀ w : Fin n, w - i < z - i →
      (w - z).1 = n - (z - i).1 + (w - i).1 := fun w hw ↦ by
    have heq : w - z = (w - i) - (z - i) := (sub_sub_sub_cancel_right w z i).symm
    rw [heq, Fin.val_sub, Nat.mod_eq_of_lt (by
      have := (z - i).isLt; have : (w - i).1 < (z - i).1 := hw; omega)]
  have haz : a - z ≤ b - z := by
    rw [Fin.le_def, hsub_z a (hab.trans_lt (hbx.trans_lt hxz)), hsub_z b (hbx.trans_lt hxz)]
    have : (a - i).1 ≤ (b - i).1 := hab
    omega
  have hbz : b - z ≤ x - z := by
    rw [Fin.le_def, hsub_z b (hbx.trans_lt hxz), hsub_z x hxz]
    have : (b - i).1 ≤ (x - i).1 := hbx
    omega
  exact mem_finCyclicInterval_of_not_mem hz ha hx haz hbz

private lemma triple_shifted_lt_of_isCyclicSeq_lt_right {n : ℕ} [NeZero n] (i a b c : Fin n)
    (hab : a ≠ b) (hac_lt : a - i < c - i)
    (hcyc : IsCyclicSeq (fun t : Fin 3 ↦ [a, b, c][t])) :
    a - i < b - i := by
  have hrot := (isCyclicSeq_shiftedLinearOrder_iff_isCyclicSeq i
    (fun t : Fin 3 ↦ [a, b, c][t])).mpr hcyc
  rw [isCyclicSeq_shiftedLinearOrder_iff] at hrot
  have heq : (fun t : Fin 3 ↦ [a, b, c][t] - i) =
      (fun t : Fin 3 ↦ [a - i, b - i, c - i][t]) := by
    ext t; fin_cases t <;> rfl
  rw [heq, isCyclicSeq_iff] at hrot
  rcases lt_trichotomy (a - i) (b - i) with hlt | heq | hgt
  · exact hlt
  · exact absurd (sub_left_inj.mp heq) hab
  · exfalso
    have h01 : ([a - i, b - i, c - i][((0 : Fin 3) + 1)] : Fin n) < [a - i, b - i, c - i][0] := hgt
    have h20 : ([a - i, b - i, c - i][((2 : Fin 3) + 1)] : Fin n) < [a - i, b - i, c - i][2] :=
      hac_lt
    exact absurd (hrot 0 2 h01 h20) (by decide)

private lemma isCyclicSeq_three_of_shifted_lt {n : ℕ} [NeZero n] (i a b c : Fin n)
    (hab : a - i < b - i) (hbc : b - i < c - i) :
    IsCyclicSeq (fun t : Fin 3 ↦ [a, b, c][t]) := by
  rw [← isCyclicSeq_shiftedLinearOrder_iff_isCyclicSeq i, isCyclicSeq_shiftedLinearOrder_iff]
  have heq : (fun t : Fin 3 ↦ [a, b, c][t] - i) =
      (fun t : Fin 3 ↦ [a - i, b - i, c - i][t]) := by
    ext t; fin_cases t <;> rfl
  rw [heq, isCyclicSeq_iff]
  have h2 : ∀ k : Fin 3, [a - i, b - i, c - i][k + 1] < [a - i, b - i, c - i][k] → k = 2 := by
    intro k hk
    fin_cases k
    · exact False.elim (lt_asymm hab hk)
    · exact False.elim (lt_asymm hbc hk)
    · rfl
  intro k₁ k₂ hk₁ hk₂
  exact (h2 k₁ hk₁).trans (h2 k₂ hk₂).symm

/-- For $\alpha \in \mathrm{OP}_n$ with a fixed point and any component $C$ of $\alpha$,
$C\alpha \subseteq C$, $C = [i, j]$ for some $i, j \in X$, and $\alpha|_C$ is monotone with
respect to `shiftedLinearOrder i`. -/
theorem funcComponent_mapsTo_and_monotone_shifted {n : ℕ}
    {α : orientationPreservingMonoid n} (hfix : ∃ x : Fin n, α.1.unop x = x) (y : Fin n) :
    let C : Set (Fin n) := {z : Fin n | funcComponentRel (α.1.unop : Fin n → Fin n) y z}
    Set.MapsTo α.1.unop C C ∧
      ∃ i j : Fin n, C = finCyclicInterval i j ∧
        ∀ a ∈ C, ∀ b ∈ C, a - i ≤ b - i → α.1.unop a - i ≤ α.1.unop b - i := by
  have : NeZero n := ⟨y.pos.ne'⟩
  let f : Fin n → Fin n := α.1.unop
  let C : Set (Fin n) := {z : Fin n | funcComponentRel f y z}
  have hmaps : Set.MapsTo f C C := fun z hz ↦
    (funcComponentRel_equivalence f).trans hz ⟨1, 0, by simp⟩
  refine ⟨hmaps, ?_⟩
  by_cases hC_univ : C = Set.univ
  · have hU := mem_conjugateOrderPreservingUnion_of_exists_fixedPoint hfix
    simp only [mem_conjugateOrderPreservingUnion_iff, mem_conjugateOrderPreservingMonoid_iff] at hU
    obtain ⟨k, g, hg, hgk⟩ := hU
    let i : Fin n := Fin.ofNat n k
    refine ⟨i, i - 1, ?_, fun a _ b _ hab ↦ ?_⟩
    · change C = finCyclicInterval i (i - 1)
      rw [hC_univ, finCyclicInterval_sub_one]
    · have hmono := (mem_conjugateOrderPreservingMonoid_iff_monotone_shifted k).mp
        ⟨g, hg, hgk⟩
      exact hmono hab
  · have hC_compl : Cᶜ.Nonempty := Set.nonempty_compl.mpr hC_univ
    obtain ⟨z, hzC⟩ := hC_compl
    have hazC : f z ∉ C := fun haz ↦
      hzC ((funcComponentRel_equivalence f).trans haz ⟨0, 1, by simp⟩)
    obtain ⟨i, j, hCij⟩ := isCyclicConvex_funcComponent_of_exists_fixedPoint hfix y
    refine ⟨i, j, hCij, ?_⟩
    let x : Fin n := f^[n] y
    have hx_fix : f x = x := exists_fixedPoint_iterate_n_of_exists_fixedPoint hfix y
    have hxC : x ∈ C := ⟨n, 0, rfl⟩
    have hj_lt_z : j - i < z - i := by
      have hz_not : z ∉ finCyclicInterval i j := hCij ▸ hzC
      rw [mem_finCyclicInterval_iff, not_le] at hz_not
      exact hz_not
    have hj_lt_az : j - i < f z - i := by
      have haz_not : f z ∉ finCyclicInterval i j := hCij ▸ hazC
      rw [mem_finCyclicInterval_iff, not_le] at haz_not
      exact haz_not
    have hmem_le_j : ∀ w ∈ C, w - i ≤ j - i := fun w hw ↦
      mem_finCyclicInterval_iff.mp (hCij ▸ hw)
    have hC_lt_z : ∀ w ∈ C, w - i < z - i := fun w hw ↦ (hmem_le_j w hw).trans_lt hj_lt_z
    have hC_lt_az : ∀ w ∈ C, w - i < f z - i :=
      fun w hw ↦ (hmem_le_j w hw).trans_lt hj_lt_az
    have hy_le_x : ∀ w ∈ C, w - i ≤ x - i → f w - i ≤ x - i := by
      intro w hw hwx
      rcases eq_or_lt_of_le hwx with heq | hlt
      · have hwx_eq : w = x := sub_left_inj.mp heq
        rw [hwx_eq, hx_fix]
      · by_cases haw : f w = x
        · rw [haw]
        · have hw_ne_x : w ≠ x := fun h ↦ hlt.ne (by rw [h])
          have hw_ne_z : w ≠ z := fun h ↦ hzC (h ▸ hw)
          have hx_ne_z : x ≠ z := fun h ↦ hzC (h ▸ hxC)
          have haw_ne_az : f w ≠ f z := fun h ↦ hazC (h ▸ hmaps hw)
          have hx_ne_az : x ≠ f z := fun h ↦ hazC (h ▸ hxC)
          have hcyc := isCyclicSeq_three_of_shifted_lt i w x z hlt (hC_lt_z x hxC)
          have hcyc' := (isCyclicSeq_map_triple_iff α.2 hw_ne_x hw_ne_z hx_ne_z
            (by change f w ≠ f x; rw [hx_fix]; exact haw) haw_ne_az
            (by change f x ≠ f z; rw [hx_fix]; exact hx_ne_az)).mpr hcyc
          change IsCyclicSeq (fun t : Fin 3 ↦ [f w, f x, f z][t]) at hcyc'
          rw [hx_fix] at hcyc'
          exact (triple_shifted_lt_of_isCyclicSeq_lt_right i (f w) x (f z)
            haw (hC_lt_az (f w) (hmaps hw)) hcyc').le
    have hx_le_y : ∀ w ∈ C, x - i ≤ w - i → x - i ≤ f w - i := by
      intro w hw hxw
      rcases eq_or_lt_of_le hxw with heq | hlt
      · have hwx_eq : x = w := sub_left_inj.mp heq
        rw [← hwx_eq, hx_fix]
      · by_cases haw : f w = x
        · rw [haw]
        · have hx_ne_w : x ≠ w := fun h ↦ hlt.ne (by rw [h])
          have hx_ne_z : x ≠ z := fun h ↦ hzC (h ▸ hxC)
          have hw_ne_z : w ≠ z := fun h ↦ hzC (h ▸ hw)
          have hx_ne_aw : x ≠ f w := Ne.symm haw
          have hx_ne_az : x ≠ f z := fun h ↦ hazC (h ▸ hxC)
          have haw_ne_az : f w ≠ f z := fun h ↦ hazC (h ▸ hmaps hw)
          have hcyc := isCyclicSeq_three_of_shifted_lt i x w z hlt (hC_lt_z w hw)
          have hcyc' := (isCyclicSeq_map_triple_iff α.2 hx_ne_w hx_ne_z hw_ne_z
            (by change f x ≠ f w; rw [hx_fix]; exact hx_ne_aw)
            (by change f x ≠ f z; rw [hx_fix]; exact hx_ne_az) haw_ne_az).mpr hcyc
          change IsCyclicSeq (fun t : Fin 3 ↦ [f x, f w, f z][t]) at hcyc'
          rw [hx_fix] at hcyc'
          exact (triple_shifted_lt_of_isCyclicSeq_lt_right i x (f w) (f z)
            hx_ne_aw (hC_lt_az x hxC) hcyc').le
    intro a ha b hb hab
    rcases eq_or_lt_of_le hab with heq | hlt
    · have hab_eq : a = b := sub_left_inj.mp heq
      rw [hab_eq]
    · by_cases hax_b : a - i ≤ x - i ∧ x - i ≤ b - i
      · exact (hy_le_x a ha hax_b.1).trans (hx_le_y b hb hax_b.2)
      · rw [not_and_or, not_le, not_le] at hax_b
        rcases hax_b with hxa | hbx
        · have hxb : x - i < b - i := hxa.trans hlt
          by_cases hbx_eq : f b = x
          · obtain ⟨c, d, hpre⟩ := isCyclicConvex_preimage_singleton α.2 ⟨x, hx_fix⟩
            have hpre_mem : ∀ w : Fin n, f w = x ↔ w ∈ finCyclicInterval c d :=
              Set.ext_iff.mp hpre
            have hz_not : z ∉ finCyclicInterval c d := fun hz' ↦
              hazC (((hpre_mem z).mpr hz') ▸ hxC)
            have hax_eq : f a = x := (hpre_mem a).mpr
              (mem_finCyclicInterval_between hz_not ((hpre_mem x).mp hx_fix)
                ((hpre_mem b).mp hbx_eq) hxa.le hab (hC_lt_z b hb))
            change f a - i ≤ f b - i
            rw [hax_eq, hbx_eq]
          · by_cases ha_eq : f a = x
            · change f a - i ≤ f b - i
              rw [ha_eq]
              exact hx_le_y b hb hxb.le
            · by_cases hab_eq : f a = f b
              · change f a - i ≤ f b - i
                rw [hab_eq]
              · have hx_ne_a : x ≠ a := fun h ↦ hxa.ne (by rw [h])
                have hx_ne_b : x ≠ b := fun h ↦ hxb.ne (by rw [h])
                have ha_ne_b : a ≠ b := fun h ↦ hlt.ne (by rw [h])
                have hcyc := isCyclicSeq_three_of_shifted_lt i x a b hxa hlt
                have hcyc' := (isCyclicSeq_map_triple_iff α.2 hx_ne_a hx_ne_b ha_ne_b
                  (by change f x ≠ f a; rw [hx_fix]; exact Ne.symm ha_eq)
                  (by change f x ≠ f b; rw [hx_fix]; exact Ne.symm hbx_eq) hab_eq).mpr hcyc
                change IsCyclicSeq (fun t : Fin 3 ↦ [f x, f a, f b][t]) at hcyc'
                rw [hx_fix] at hcyc'
                have hx_lt_ab : x - i < f b - i :=
                  lt_of_le_of_ne (hx_le_y b hb hxb.le) fun h ↦ hbx_eq (sub_left_inj.mp h).symm
                have hrot := (isCyclicSeq_shiftedLinearOrder_iff_isCyclicSeq i
                  (fun t : Fin 3 ↦ [x, f a, f b][t])).mpr hcyc'
                rw [isCyclicSeq_shiftedLinearOrder_iff] at hrot
                have heq : (fun t : Fin 3 ↦ [x, f a, f b][t] - i) =
                    (fun t : Fin 3 ↦ [x - i, f a - i, f b - i][t]) := by
                  ext t; fin_cases t <;> rfl
                rw [heq, isCyclicSeq_iff] at hrot
                rcases le_or_gt (f a - i) (f b - i) with hle | hgt
                · exact hle
                · exfalso
                  have h1 : ([x - i, f a - i, f b - i][((1 : Fin 3) + 1)] : Fin n) <
                      [x - i, f a - i, f b - i][1] := hgt
                  have h2 : ([x - i, f a - i, f b - i][((2 : Fin 3) + 1)] : Fin n) <
                      [x - i, f a - i, f b - i][2] := hx_lt_ab
                  exact absurd (hrot 1 2 h1 h2) (by decide)
        · have hax : a - i < x - i := hlt.trans hbx
          by_cases hax_eq : f a = x
          · obtain ⟨c, d, hpre⟩ := isCyclicConvex_preimage_singleton α.2 ⟨x, hx_fix⟩
            have hpre_mem : ∀ w : Fin n, f w = x ↔ w ∈ finCyclicInterval c d :=
              Set.ext_iff.mp hpre
            have hz_not : z ∉ finCyclicInterval c d := fun hz' ↦
              hazC (((hpre_mem z).mpr hz') ▸ hxC)
            have hbx_eq : f b = x := (hpre_mem b).mpr
              (mem_finCyclicInterval_between hz_not ((hpre_mem a).mp hax_eq)
                ((hpre_mem x).mp hx_fix) hab hbx.le (hC_lt_z x hxC))
            change f a - i ≤ f b - i
            rw [hax_eq, hbx_eq]
          · by_cases hbx_eq : f b = x
            · change f a - i ≤ f b - i
              rw [hbx_eq]
              exact hy_le_x a ha hax.le
            · by_cases hab_eq : f a = f b
              · change f a - i ≤ f b - i
                rw [hab_eq]
              · have ha_ne_b : a ≠ b := fun h ↦ hlt.ne (by rw [h])
                have ha_ne_x : a ≠ x := fun h ↦ hax.ne (by rw [h])
                have hb_ne_x : b ≠ x := fun h ↦ hbx.ne (by rw [h])
                have hcyc := isCyclicSeq_three_of_shifted_lt i a b x hlt hbx
                have hcyc' := (isCyclicSeq_map_triple_iff α.2 ha_ne_b ha_ne_x hb_ne_x
                  hab_eq (by change f a ≠ f x; rw [hx_fix]; exact hax_eq)
                  (by change f b ≠ f x; rw [hx_fix]; exact hbx_eq)).mpr hcyc
                change IsCyclicSeq (fun t : Fin 3 ↦ [f a, f b, f x][t]) at hcyc'
                rw [hx_fix] at hcyc'
                have haa_lt_x : f a - i < x - i :=
                  lt_of_le_of_ne (hy_le_x a ha hax.le) fun h ↦ hax_eq (sub_left_inj.mp h)
                have hrot := (isCyclicSeq_shiftedLinearOrder_iff_isCyclicSeq i
                  (fun t : Fin 3 ↦ [f a, f b, x][t])).mpr hcyc'
                rw [isCyclicSeq_shiftedLinearOrder_iff] at hrot
                have heq : (fun t : Fin 3 ↦ [f a, f b, x][t] - i) =
                    (fun t : Fin 3 ↦ [f a - i, f b - i, x - i][t]) := by
                  ext t; fin_cases t <;> rfl
                rw [heq, isCyclicSeq_iff] at hrot
                rcases le_or_gt (f a - i) (f b - i) with hle | hgt
                · exact hle
                · exfalso
                  have h0 : ([f a - i, f b - i, x - i][((0 : Fin 3) + 1)] : Fin n) <
                      [f a - i, f b - i, x - i][0] := hgt
                  have h2 : ([f a - i, f b - i, x - i][((2 : Fin 3) + 1)] : Fin n) <
                      [f a - i, f b - i, x - i][2] := haa_lt_x
                  exact absurd (hrot 0 2 h0 h2) (by decide)

/-- Counterexample showing that an orientation-preserving map $\alpha \in \mathrm{OP}_3$ with a
fixed point `0` and single functional-digraph component `Set.univ` need not be monotone with
respect to `shiftedLinearOrder 0` (though it is monotone with respect to
`shiftedLinearOrder 1`). -/
def fin3ProofStepCounterexample : orientationPreservingMonoid 3 where
  val := MulOpposite.op (![0, 2, 0] : Function.End (Fin 3))
  property := by
    rw [mem_orientationPreservingMonoid_iff]
    change IsCyclicSeq (![0, 2, 0] : Fin 3 → Fin 3)
    rw [isCyclicSeq_iff]
    decide

/-- Verification of `Papers.arxiv_2611_20987.fin3ProofStepCounterexample`. -/
theorem fin3ProofStepCounterexample_spec :
    fin3ProofStepCounterexample.1.unop 0 = 0 ∧
      {z : Fin 3 | funcComponentRel (fin3ProofStepCounterexample.1.unop : Fin 3 → Fin 3) 0 z} =
        Set.univ ∧
      ¬ @Monotone (Fin 3) (Fin 3)
        (shiftedLinearOrder (0 : Fin 3)).toPreorder
        (shiftedLinearOrder (0 : Fin 3)).toPreorder
        fin3ProofStepCounterexample.1.unop := by
  refine ⟨rfl, ?_, ?_⟩
  · ext z
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    fin_cases z
    · exact ⟨0, 0, rfl⟩
    · exact ⟨0, 2, rfl⟩
    · exact ⟨0, 1, rfl⟩
  · intro hmono
    have hle : @LE.le (Fin 3) (shiftedLinearOrder (0 : Fin 3)).toPreorder.toLE 1 2 :=
      by decide
    have h := hmono hle
    change (2 : Fin 3) - 0 ≤ (0 : Fin 3) - 0 at h
    exact absurd h (by decide)

/-- Characterization of $U = \bigcup_k O_n^k$: for $n \ge 1$, $\alpha \in U$ if and only if
$\alpha$ has a fixed point. -/
theorem mem_conjugateOrderPreservingUnion_iff_exists_fixedPoint {n : ℕ} [NeZero n]
    {α : orientationPreservingMonoid n} :
    α ∈ conjugateOrderPreservingUnion n ↔ ∃ x : Fin n, α.1.unop x = x :=
  ⟨exists_fixedPoint_of_mem_conjugateOrderPreservingUnion,
    mem_conjugateOrderPreservingUnion_of_exists_fixedPoint⟩

/-- Set-equality form of the fixed-point characterization of $U$ for $n \ge 1$. -/
theorem conjugateOrderPreservingUnion_eq_fixedPoint (n : ℕ) [NeZero n] :
    conjugateOrderPreservingUnion n =
      {α : orientationPreservingMonoid n | ∃ x : Fin n, α.1.unop x = x} := by
  ext α
  exact mem_conjugateOrderPreservingUnion_iff_exists_fixedPoint

/-- Explicit $\mathrm{OP}_4 \setminus (Z_4 \cup U)$ example `(1, 3, 3, 1)`. -/
def fin4NotCyclicShiftNotUnion : orientationPreservingMonoid 4 where
  val := MulOpposite.op (![1, 3, 3, 1] : Function.End (Fin 4))
  property := by
    rw [mem_orientationPreservingMonoid_iff]
    change IsCyclicSeq (![1, 3, 3, 1] : Fin 4 → Fin 4)
    rw [isCyclicSeq_iff]
    decide

/-- Verification that `(1, 3, 3, 1)` belongs to $\mathrm{OP}_4 \setminus Z_4$ and has no fixed
point (so lies outside $U$). -/
theorem fin4NotCyclicShiftNotUnion_spec :
    fin4NotCyclicShiftNotUnion.1 ∉ cyclicShiftSubmonoid 4 ∧
      fin4NotCyclicShiftNotUnion ∉ conjugateOrderPreservingUnion 4 := by
  refine ⟨?_, ?_⟩
  · intro h
    obtain ⟨r, -, hr⟩ := mem_cyclicShiftSubmonoid_iff_lt.mp h
    have h0 := congrArg (fun f : (Function.End (Fin 4))ᵐᵒᵖ ↦ f.unop 0) hr
    have h3 := congrArg (fun f : (Function.End (Fin 4))ᵐᵒᵖ ↦ f.unop 3) hr
    rw [cyclicShift_pow_unop, zero_add] at h0
    rw [cyclicShift_pow_unop] at h3
    change Fin.ofNat 4 r = 1 at h0
    change (3 : Fin 4) + Fin.ofNat 4 r = 1 at h3
    rw [h0] at h3
    exact absurd h3 (by decide)
  · rw [mem_conjugateOrderPreservingUnion_iff_exists_fixedPoint]
    rintro ⟨x, hx⟩
    fin_cases x <;> exact absurd hx (by decide)

/-- Every idempotent of $\mathrm{OP}_n$ lies in $U = \bigcup_k O_n^k$. -/
theorem mem_conjugateOrderPreservingUnion_of_isIdempotentElem {n : ℕ}
    {α : orientationPreservingMonoid n} (hα : IsIdempotentElem α) :
    α ∈ conjugateOrderPreservingUnion n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, 1, (orderPreservingMonoid 0).one_mem, ?_⟩
    apply MulOpposite.unop_injective
    funext x
    exact x.elim0
  · have : NeZero n := ⟨hn.ne'⟩
    rw [mem_conjugateOrderPreservingUnion_iff_exists_fixedPoint]
    exact ⟨α.1.unop 0, congrFun (congrArg (fun γ : orientationPreservingMonoid n ↦ γ.1.unop)
      hα.eq) 0⟩

/-- The core $\langle E(\mathrm{OP}_n) \rangle$ equals $\langle U \rangle$. -/
theorem closure_idempotents_eq_closure_conjugateOrderPreservingUnion (n : ℕ) :
    Subsemigroup.closure {α : orientationPreservingMonoid n | IsIdempotentElem α} =
      Subsemigroup.closure (conjugateOrderPreservingUnion n) := by
  apply le_antisymm
  · rw [Subsemigroup.closure_le]
    intro α hα
    exact Subsemigroup.subset_closure (mem_conjugateOrderPreservingUnion_of_isIdempotentElem hα)
  · rw [Subsemigroup.closure_le]
    intro α hα
    simp only [mem_conjugateOrderPreservingUnion_iff, mem_conjugateOrderPreservingMonoid_iff] at hα
    obtain ⟨k, f, hf, hfk⟩ := hα
    let φ : orderPreservingMonoid n →ₙ* orientationPreservingMonoid n :=
      { toFun := fun g ↦ ⟨cyclicShiftConjAut n k g.1,
          cyclicShiftConjAut_mem_op k
            (orderPreservingMonoid_le_orientationPreservingMonoid n g.2)⟩
        map_mul' := fun g₁ g₂ ↦ Subtype.ext (map_mul (cyclicShiftConjAut n k) g₁.1 g₂.1) }
    have hin : ∀ x : orderPreservingMonoid n,
        x ∈ Subsemigroup.closure {e : orderPreservingMonoid n | IsIdempotentElem e} →
        φ x ∈ Subsemigroup.closure
          {α : orientationPreservingMonoid n | IsIdempotentElem α} := by
      intro x hx
      induction hx using Subsemigroup.closure_induction with
      | mem e he =>
        refine Subsemigroup.subset_closure ?_
        change φ e * φ e = φ e
        rw [← map_mul, he.eq]
      | mul a b _ _ iha ihb =>
        rw [map_mul]
        exact Subsemigroup.mul_mem _ iha ihb
    have hmem : (⟨f, hf⟩ : orderPreservingMonoid n) ∈
        Subsemigroup.closure {e : orderPreservingMonoid n | IsIdempotentElem e} := by
      rw [closure_idempotents_orderPreservingMonoid]
      trivial
    have hα_eq : φ ⟨f, hf⟩ = α := Subtype.ext hfk
    rw [← hα_eq]
    exact hin ⟨f, hf⟩ hmem

end FixedPointsAndDigraph

section CoreOfOP

/-- For $n \ge 1$ and any $\alpha \in \mathrm{OP}_n$, there exists $p < n$ such that
$\alpha a^p \in U$. -/
theorem exists_mul_cyclicShift_pow_mem_conjugateOrderPreservingUnion {n : ℕ} [NeZero n]
    (α : orientationPreservingMonoid n) :
    ∃ p < n,
      α * ⟨cyclicShift n ^ p,
        (orientationPreservingMonoid n).pow_mem
          (cyclicShift_mem_orientationPreservingMonoid n) p⟩ ∈
          conjugateOrderPreservingUnion n := by
  obtain ⟨m, hm, f, hf, hα⟩ := exists_cyclicShift_pow_mul_mem_orderPreservingMonoid α.2
  let p : ℕ := (n - m) % n
  refine ⟨p, Nat.mod_lt _ (NeZero.pos n), ?_⟩
  rw [mem_conjugateOrderPreservingUnion_iff]
  refine ⟨p, ?_⟩
  rw [mem_conjugateOrderPreservingMonoid_iff]
  refine ⟨f, hf, ?_⟩
  have hsum : m + p = if m = 0 then 0 else n := by
    dsimp only [p]
    split_ifs with hm0
    · simp [hm0]
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hpow_one : cyclicShift n ^ (m + p) = 1 := by
    rw [hsum]; split_ifs <;> [simp; exact cyclicShift_pow_n n]
  have hunit : cyclicShiftUnit n ^ m = (cyclicShiftUnit n)⁻¹ ^ p := by
    have hmul : (cyclicShiftUnit n ^ m) * (cyclicShiftUnit n ^ p) = 1 := Units.ext <| by
      simpa only [Units.val_mul, Units.val_pow_eq_pow_val, cyclicShiftUnit_val, ← pow_add,
        Units.val_one] using hpow_one
    rw [eq_inv_iff_mul_eq_one.mpr hmul, inv_pow]
  have hm_eq : cyclicShift n ^ m = (cyclicShiftUnit n)⁻¹.val ^ p := by
    simpa only [Units.val_pow_eq_pow_val, cyclicShiftUnit_val, ← inv_pow] using
      congrArg Units.val hunit
  rw [cyclicShiftConjAut_apply, ← hm_eq]
  change cyclicShift n ^ m * f * cyclicShift n ^ p = α.1 * cyclicShift n ^ p
  rw [hα]

/-- The step-shift map $f_R(x) = x + 1$ for $x \in R$ and $f_R(x) = x$ for $x \notin R$,
as an element of $\mathrm{OP}_n$. -/
def shiftStepMap {n : ℕ} (R : Set (Fin n)) [DecidablePred (· ∈ R)] :
    orientationPreservingMonoid n where
  val := MulOpposite.op (α := Function.End (Fin n)) fun x : Fin n ↦
    have : NeZero n := ⟨x.pos.ne'⟩; if x ∈ R then x + 1 else x
  property := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact isCyclicSeq_zero _
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [mem_orientationPreservingMonoid_iff]
      let f : Fin (m + 1) → Fin (m + 1) := fun x ↦ if x ∈ R then x + 1 else x
      change IsCyclicSeq f
      have hsucc_add : ∀ u : Fin (m + 1), u.val < m → (u + 1).val = u.val + 1 := fun u hu ↦ by
        have h1 : (1 : Fin (m + 1)).val = 1 := by
          rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        rw [Fin.val_add, h1, Nat.mod_eq_of_lt (by omega)]
      have h_le_step : ∀ u v : Fin (m + 1), u.val < m → v.val = u.val + 1 →
          v.val < m → f u ≤ f v := by
        intro u v hu hv hvm
        have huv : u + 1 = v := Fin.ext ((hsucc_add u hu).trans hv.symm)
        have hfu : f u ≤ v := by
          dsimp only [f]; split_ifs; · rw [huv]
          · exact Fin.le_def.mpr (by omega)
        have hfv : v ≤ f v := by
          dsimp only [f]; split_ifs
          · exact Fin.le_def.mpr (by rw [hsucc_add v hvm]; omega)
          · exact le_rfl
        exact hfu.trans hfv
      by_cases hlast : Fin.last m ∈ R
      · rw [← IsCyclicSeq.rotate f (Fin.last m)]
        apply IsCyclicSeq.of_monotone
        refine Fin.monotone_iff_le_succ.mpr fun t ↦ ?_
        rcases Nat.eq_zero_or_pos t.val with ht0 | htpos
        · have ht_eq : t.castSucc = 0 := Fin.ext ht0
          rw [ht_eq, zero_add]
          have hfl : f (Fin.last m) = 0 := by
            dsimp only [f]
            simp [hlast]
          rw [hfl]
          exact Fin.zero_le _
        · have hcast_val : (t.castSucc + Fin.last m).val = t.val - 1 := by
            rw [Fin.val_add, Fin.val_castSucc, Fin.val_last,
              show t.val + m = (t.val - 1) + (m + 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hsucc_val : (t.succ + Fin.last m).val = t.val := by
            rw [Fin.val_add, Fin.val_succ, Fin.val_last,
              show t.val + 1 + m = t.val + (m + 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          exact h_le_step (t.castSucc + Fin.last m) (t.succ + Fin.last m)
            (by omega) (by omega) (by omega)
      · apply IsCyclicSeq.of_monotone
        refine Fin.monotone_iff_le_succ.mpr fun t ↦ ?_
        rcases lt_or_eq_of_le (show t.val + 1 ≤ m from t.isLt) with hlt | heq
        · exact h_le_step t.castSucc t.succ t.isLt rfl hlt
        · have htsucc : t.succ = Fin.last m := Fin.ext (by simp [Fin.val_succ, heq])
          have ht1 : t.castSucc + 1 = Fin.last m :=
            Fin.ext ((hsucc_add t.castSucc t.isLt).trans (by simp [heq]))
          have hfl : f (Fin.last m) = Fin.last m := by dsimp only [f]; simp [hlast]
          rw [htsucc, hfl]
          dsimp only [f]
          split_ifs
          · rw [ht1]
          · exact Fin.le_last _

@[simp]
theorem shiftStepMap_apply {n : ℕ} [NeZero n] (R : Set (Fin n)) [DecidablePred (· ∈ R)]
    (x : Fin n) :
    (shiftStepMap R).1.unop x = if x ∈ R then x + 1 else x :=
  rfl

/-- If $R \ne X$, then `shiftStepMap R` has a fixed point and lies in $U$. -/
theorem shiftStepMap_mem_conjugateOrderPreservingUnion {n : ℕ}
    (R : Set (Fin n)) [DecidablePred (· ∈ R)] (hR : R ≠ Set.univ) :
    shiftStepMap R ∈ conjugateOrderPreservingUnion n := by
  obtain ⟨x, hx⟩ := Set.nonempty_compl.mpr hR
  have : NeZero n := ⟨x.pos.ne'⟩
  rw [mem_conjugateOrderPreservingUnion_iff_exists_fixedPoint]
  exact ⟨x, by simp [shiftStepMap_apply, show x ∉ R from hx]⟩

private lemma eq_one_of_mem_conjugateOrderPreservingUnion_of_surjective {n : ℕ}
    {α : orientationPreservingMonoid n} (hα : α ∈ conjugateOrderPreservingUnion n)
    (hsurj : Function.Surjective (α.1.unop : Fin n → Fin n)) : α = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · apply Subtype.ext; apply MulOpposite.unop_injective; funext x; exact x.elim0
  · have : NeZero n := ⟨hn.ne'⟩
    simp only [mem_conjugateOrderPreservingUnion_iff, mem_conjugateOrderPreservingMonoid_iff] at hα
    obtain ⟨k, f, hf, hfk⟩ := hα
    have hf_surj : Function.Surjective (f.unop : Fin n → Fin n) := by
      intro y
      obtain ⟨x, hx⟩ := hsurj (y + Fin.ofNat n k)
      refine ⟨x - Fin.ofNat n k, ?_⟩
      have hx' := congrArg (· - Fin.ofNat n k) hx
      rw [← hfk, cyclicShiftConjAut_unop_apply, add_sub_cancel_right,
        add_sub_cancel_right] at hx'
      exact hx'
    have hf_bij : Function.Bijective (f.unop : Fin n → Fin n) :=
      ⟨Finite.injective_iff_surjective.mpr hf_surj, hf_surj⟩
    have hf_strict : StrictMono (f.unop : Fin n → Fin n) :=
      (show Monotone (f.unop : Fin n → Fin n) from hf).strictMono_of_injective hf_bij.1
    have hf_le : ∀ i : Fin n, i.val ≤ (f.unop i).val := fun i ↦ by
      obtain ⟨v, hv⟩ := i
      induction v with
      | zero => exact Nat.zero_le _
      | succ v ih =>
        have hlt : (⟨v, by omega⟩ : Fin n) < ⟨v + 1, hv⟩ := Fin.mk_lt_mk.mpr (by omega)
        have h1 := ih (by omega)
        have h2 : (f.unop ⟨v, by omega⟩).val < (f.unop ⟨v + 1, hv⟩).val := hf_strict hlt
        have hv1 : (⟨v + 1, hv⟩ : Fin n).val = v + 1 := rfl
        have hv0 : (⟨v, by omega⟩ : Fin n).val = v := rfl
        rw [hv1]
        rw [hv0] at h1
        omega
    have hsum : ∑ i : Fin n, i.val = ∑ i : Fin n, (f.unop i).val :=
      (Fintype.sum_bijective (f.unop : Fin n → Fin n) hf_bij _ _ (fun _ ↦ rfl)).symm
    have hf_id : f = 1 := by
      apply MulOpposite.unop_injective
      funext i
      have heq := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (fun j _ ↦ hf_le j)).mp hsum i (Finset.mem_univ i)
      exact Fin.ext heq.symm
    apply Subtype.ext
    rw [← hfk, hf_id, map_one]
    rfl

private lemma eq_one_of_mem_closure_union_of_surjective {n : ℕ}
    {u : orientationPreservingMonoid n}
    (hu : u ∈ Subsemigroup.closure (conjugateOrderPreservingUnion n))
    (hsurj : Function.Surjective (u.1.unop : Fin n → Fin n)) : u = 1 := by
  induction hu using Subsemigroup.closure_induction with
  | mem α hα => exact eq_one_of_mem_conjugateOrderPreservingUnion_of_surjective hα hsurj
  | mul a b ha hb iha ihb =>
    have hcomp :
        Function.Surjective ((b.1.unop : Fin n → Fin n) ∘ (a.1.unop : Fin n → Fin n)) := by
      change Function.Surjective ((a * b).1.unop : Fin n → Fin n) at hsurj
      rw [Submonoid.coe_mul, MulOpposite.unop_mul] at hsurj
      exact hsurj
    have hsurj_b : Function.Surjective (b.1.unop : Fin n → Fin n) := hcomp.of_comp
    have hbij_b : Function.Bijective (b.1.unop : Fin n → Fin n) :=
      ⟨Finite.injective_iff_surjective.mpr hsurj_b, hsurj_b⟩
    have hsurj_a : Function.Surjective (a.1.unop : Fin n → Fin n) := by
      intro y
      obtain ⟨x, hx⟩ := hcomp (b.1.unop y)
      exact ⟨x, hbij_b.1 hx⟩
    rw [iha hsurj_a, ihb hsurj_b, mul_one]

/-- If $u \in \langle U \rangle$ and $u \ne 1$, then $u a \in \langle U \rangle$. -/
theorem mul_cyclicShift_mem_closure_conjugateOrderPreservingUnion {n : ℕ}
    {u : orientationPreservingMonoid n}
    (hu : u ∈ Subsemigroup.closure (conjugateOrderPreservingUnion n)) (hne : u ≠ 1) :
    u * ⟨cyclicShift n, cyclicShift_mem_orientationPreservingMonoid n⟩ ∈
      Subsemigroup.closure (conjugateOrderPreservingUnion n) := by
  classical
  have hnot_surj : ¬ Function.Surjective (u.1.unop : Fin n → Fin n) := fun hs ↦
    hne (eq_one_of_mem_closure_union_of_surjective hu hs)
  have hR : Set.range (u.1.unop : Fin n → Fin n) ≠ Set.univ := fun hr ↦
    hnot_surj (Set.range_eq_univ.mp hr)
  let fR := shiftStepMap (Set.range (u.1.unop : Fin n → Fin n))
  have hfR_mem : fR ∈ Subsemigroup.closure (conjugateOrderPreservingUnion n) :=
    Subsemigroup.subset_closure (shiftStepMap_mem_conjugateOrderPreservingUnion _ hR)
  have heq : u * ⟨cyclicShift n, cyclicShift_mem_orientationPreservingMonoid n⟩ = u * fR := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · apply Subtype.ext; apply MulOpposite.unop_injective; funext x; exact x.elim0
    · have : NeZero n := ⟨hn.ne'⟩
      apply Subtype.ext
      apply MulOpposite.unop_injective
      funext x
      change (u.1 * cyclicShift n).unop x = (u.1 * fR.1).unop x
      rw [MulOpposite.unop_mul, MulOpposite.unop_mul]
      change (cyclicShift n).unop (u.1.unop x) = fR.1.unop (u.1.unop x)
      rw [cyclicShift_apply, shiftStepMap_apply]
      split_ifs with h
      · rfl
      · exact absurd (Set.mem_range_self x) h
  rw [heq]
  exact Subsemigroup.mul_mem _ hu hfR_mem

/-- Characterization of the core $\langle U \rangle$ for $n \ge 1$:
$\langle U \rangle = (\mathrm{OP}_n \setminus Z_n) \cup \{1\}$. -/
theorem closure_conjugateOrderPreservingUnion_eq {n : ℕ} [NeZero n] :
    (Subsemigroup.closure (conjugateOrderPreservingUnion n) :
        Set (orientationPreservingMonoid n)) =
      {α : orientationPreservingMonoid n | α.1 ∉ cyclicShiftSubmonoid n ∨ α = 1} := by
  ext α
  constructor
  · intro hα
    by_cases h1 : α = 1
    · exact Or.inr h1
    · refine Or.inl fun hZ ↦ h1 ?_
      obtain ⟨r, hr⟩ := mem_cyclicShiftSubmonoid_iff.mp hZ
      have hsurj : Function.Surjective (α.1.unop : Fin n → Fin n) := by
        rw [← hr]
        intro y
        refine ⟨y - Fin.ofNat n r, ?_⟩
        rw [cyclicShift_pow_unop, sub_add_cancel]
      exact eq_one_of_mem_closure_union_of_surjective hα hsurj
  · rintro (hnotZ | rfl)
    · obtain ⟨p, _, hp⟩ := exists_mul_cyclicShift_pow_mem_conjugateOrderPreservingUnion α
      let aOP : orientationPreservingMonoid n :=
        ⟨cyclicShift n, cyclicShift_mem_orientationPreservingMonoid n⟩
      let v : orientationPreservingMonoid n := α * aOP ^ p
      have hv_mem : v ∈ Subsemigroup.closure (conjugateOrderPreservingUnion n) :=
        Subsemigroup.subset_closure hp
      have ha_inv_pow :
          ∀ r : ℕ, (cyclicShiftUnit n)⁻¹.val ^ r ∈ cyclicShiftSubmonoid n := by
        intro r
        induction r with
        | zero => simp [(cyclicShiftSubmonoid n).one_mem]
        | succ k ih =>
          rw [pow_succ]
          exact (cyclicShiftSubmonoid n).mul_mem ih
            (by simpa only [pow_one] using cyclicShiftUnit_inv_pow_mem_cyclicShiftSubmonoid 1)
      have hv_notZ : v.1 ∉ cyclicShiftSubmonoid n := by
        intro hvZ
        apply hnotZ
        have hmul_inv : v.1 * (cyclicShiftUnit n)⁻¹.val ^ p = α.1 := by
          have h1 : cyclicShift n ^ p * (cyclicShiftUnit n)⁻¹.val ^ p = 1 := by
            simpa only [Units.val_mul, Units.val_pow_eq_pow_val, cyclicShiftUnit_val,
              Units.val_one] using congrArg Units.val (by
              rw [inv_pow, mul_inv_cancel] :
                (cyclicShiftUnit n) ^ p * (cyclicShiftUnit n)⁻¹ ^ p = 1)
          change (α.1 * cyclicShift n ^ p) * (cyclicShiftUnit n)⁻¹.val ^ p = α.1
          rw [mul_assoc, h1, mul_one]
        rw [← hmul_inv]
        exact (cyclicShiftSubmonoid n).mul_mem hvZ (ha_inv_pow p)
      have hv_pow : ∀ m : ℕ, v * aOP ^ m ∈
          Subsemigroup.closure (conjugateOrderPreservingUnion n) := by
        intro m
        induction m with
        | zero => simpa using hv_mem
        | succ m ihm =>
          have hne1 : v * aOP ^ m ≠ 1 := by
            intro heq1
            apply hv_notZ
            have hv_eq : v.1 = (cyclicShiftUnit n)⁻¹.val ^ m := by
              have hval := congrArg Subtype.val heq1
              change v.1 * cyclicShift n ^ m = 1 at hval
              have h1 : cyclicShift n ^ m * (cyclicShiftUnit n)⁻¹.val ^ m = 1 := by
                simpa only [Units.val_mul, Units.val_pow_eq_pow_val, cyclicShiftUnit_val,
                  Units.val_one] using congrArg Units.val (by
                  rw [inv_pow, mul_inv_cancel] :
                    (cyclicShiftUnit n) ^ m * (cyclicShiftUnit n)⁻¹ ^ m = 1)
              calc v.1 = v.1 * (cyclicShift n ^ m * (cyclicShiftUnit n)⁻¹.val ^ m) := by
                    rw [h1, mul_one]
                _ = (v.1 * cyclicShift n ^ m) * (cyclicShiftUnit n)⁻¹.val ^ m :=
                    (mul_assoc _ _ _).symm
                _ = (cyclicShiftUnit n)⁻¹.val ^ m := by rw [hval, one_mul]
            rw [hv_eq]
            exact ha_inv_pow m
          rw [pow_succ, ← mul_assoc]
          exact mul_cyclicShift_mem_closure_conjugateOrderPreservingUnion ihm hne1
      let m : ℕ := (n - p % n) % n
      have hα_eq : v * aOP ^ m = α := by
        have hsum : p % n + m = if p % n = 0 then 0 else n := by
          dsimp only [m]
          have hplt : p % n < n := Nat.mod_lt p (NeZero.pos n)
          split_ifs with hp0
          · simp [hp0]
          · have hsub_lt : n - p % n < n := Nat.sub_lt (NeZero.pos n) (Nat.pos_of_ne_zero hp0)
            rw [Nat.mod_eq_of_lt hsub_lt]
            omega
        have h1 : cyclicShift n ^ (p % n) = cyclicShift n ^ p := by
          calc cyclicShift n ^ (p % n)
              = (1 : (Function.End (Fin n))ᵐᵒᵖ) ^ (p / n) * cyclicShift n ^ (p % n) := by simp
            _ = (cyclicShift n ^ n) ^ (p / n) * cyclicShift n ^ (p % n) := by
                rw [cyclicShift_pow_n]
            _ = cyclicShift n ^ (n * (p / n) + p % n) := by rw [pow_add, pow_mul]
            _ = cyclicShift n ^ p := by rw [Nat.div_add_mod]
        have hpow_one : cyclicShift n ^ (p + m) = 1 := by
          rw [pow_add, ← h1, ← pow_add, hsum]
          split_ifs
          · simp
          · exact cyclicShift_pow_n n
        apply Subtype.ext
        change (α.1 * cyclicShift n ^ p) * cyclicShift n ^ m = α.1
        rw [mul_assoc, ← pow_add, hpow_one, mul_one]
      rw [← hα_eq]
      exact hv_pow m
    · refine Subsemigroup.subset_closure ⟨0, 1, (orderPreservingMonoid n).one_mem, ?_⟩
      simp

/-- Characterization of the core $\langle E(\mathrm{OP}_n) \rangle$ for $n \ge 1$:
$\langle E(\mathrm{OP}_n) \rangle = (\mathrm{OP}_n \setminus Z_n) \cup \{1\}$. -/
theorem closure_idempotents_orientationPreservingMonoid_eq {n : ℕ} [NeZero n] :
    (Subsemigroup.closure {α : orientationPreservingMonoid n | IsIdempotentElem α} :
        Set (orientationPreservingMonoid n)) =
      {α : orientationPreservingMonoid n | α.1 ∉ cyclicShiftSubmonoid n ∨ α = 1} := by
  rw [closure_idempotents_eq_closure_conjugateOrderPreservingUnion,
    closure_conjugateOrderPreservingUnion_eq]

/-- Intersection of the core $\langle U \rangle$ with the cyclic group $Z_n$ is trivial
for $n \ge 1$. -/
theorem cyclicShiftSubmonoid_inter_closure_conjugateOrderPreservingUnion {n : ℕ} [NeZero n] :
    {α : orientationPreservingMonoid n | α.1 ∈ cyclicShiftSubmonoid n} ∩
        (Subsemigroup.closure (conjugateOrderPreservingUnion n) :
          Set (orientationPreservingMonoid n)) = {1} := by
  ext α
  rw [closure_conjugateOrderPreservingUnion_eq]
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hZ, hnotZ | rfl⟩
    · exact absurd hZ hnotZ
    · rfl
  · rintro rfl
    exact ⟨(cyclicShiftSubmonoid n).one_mem, Or.inr rfl⟩

/-- Explicit $\mathrm{OP}_6$ 2-component example `(2, 3, 4, 1, 2, 2)`. -/
def fin6TwoCompExample : orientationPreservingMonoid 6 where
  val := MulOpposite.op (![2, 3, 4, 1, 2, 2] : Function.End (Fin 6))
  property := by
    rw [mem_orientationPreservingMonoid_iff]
    change IsCyclicSeq (![2, 3, 4, 1, 2, 2] : Fin 6 → Fin 6)
    rw [isCyclicSeq_iff]
    decide

/-- Verification of the $\mathrm{OP}_6$ example: `(2, 3, 4, 1, 2, 2)` lies in
$\langle U \rangle \setminus U$ and its functional digraph has exactly 2 components. -/
theorem fin6TwoCompExample_spec :
    fin6TwoCompExample ∈ Subsemigroup.closure (conjugateOrderPreservingUnion 6) ∧
      fin6TwoCompExample ∉ conjugateOrderPreservingUnion 6 ∧
      Nat.card (Quotient
        (funcComponentSetoid (fin6TwoCompExample.1.unop : Fin 6 → Fin 6))) = 2 := by
  have hnot_fix : ¬ ∃ x : Fin 6, fin6TwoCompExample.1.unop x = x := by
    rintro ⟨x, hx⟩
    fin_cases x <;> exact absurd hx (by decide)
  have hnotU : fin6TwoCompExample ∉ conjugateOrderPreservingUnion 6 := by
    rwa [mem_conjugateOrderPreservingUnion_iff_exists_fixedPoint]
  have hcl : fin6TwoCompExample ∈ Subsemigroup.closure (conjugateOrderPreservingUnion 6) := by
    change fin6TwoCompExample ∈ (Subsemigroup.closure (conjugateOrderPreservingUnion 6) :
      Set (orientationPreservingMonoid 6))
    rw [closure_conjugateOrderPreservingUnion_eq]
    refine Or.inl fun hZ ↦ ?_
    obtain ⟨r, -, hr⟩ := mem_cyclicShiftSubmonoid_iff_lt.mp hZ
    have h0 := congrArg (fun f : (Function.End (Fin 6))ᵐᵒᵖ ↦ f.unop 0) hr
    have h5 := congrArg (fun f : (Function.End (Fin 6))ᵐᵒᵖ ↦ f.unop 5) hr
    rw [cyclicShift_pow_unop, zero_add] at h0
    rw [cyclicShift_pow_unop] at h5
    change Fin.ofNat 6 r = 2 at h0
    change (5 : Fin 6) + Fin.ofNat 6 r = 2 at h5
    rw [h0] at h5
    exact absurd h5 (by decide)
  refine ⟨hcl, hnotU, ?_⟩
  let f : Fin 6 → Fin 6 := fin6TwoCompExample.1.unop
  let tag : Fin 6 → Fin 2 := fun x ↦ if x = 1 ∨ x = 3 then 1 else 0
  have htag_f : ∀ x : Fin 6, tag (f x) = tag x := fun x ↦ by fin_cases x <;> decide
  have htag_iter : ∀ (p : ℕ) (x : Fin 6), tag (f^[p] x) = tag x := fun p x ↦ by
    induction p generalizing x with
    | zero => simp
    | succ p ih => rw [Function.iterate_succ_apply, ih, htag_f]
  have htag_rel : ∀ x y : Fin 6, funcComponentRel f x y → tag x = tag y := by
    rintro x y ⟨p, q, hpq⟩
    rw [← htag_iter p x, ← htag_iter q y, hpq]
  have hrep : ∀ x : Fin 6,
      (tag x = 0 → funcComponentRel f x 2) ∧
        (tag x = 1 → funcComponentRel f x 1) := fun x ↦ by
    fin_cases x <;> constructor <;> intro h <;> first
      | exact absurd h (by decide) | exact ⟨0, 0, rfl⟩ | exact ⟨1, 0, rfl⟩
  let e : Quotient (funcComponentSetoid f) ≃ Fin 2 :=
    { toFun := Quotient.lift tag htag_rel
      invFun := fun i ↦ if i = 0 then Quotient.mk _ 2 else Quotient.mk _ 1
      left_inv := fun q ↦ Quotient.inductionOn q fun x ↦ by
        have ht : tag x = 0 ∨ tag x = 1 := by generalize tag x = t; fin_cases t <;> simp
        rcases ht with h0 | h1
        · change (if tag x = 0 then Quotient.mk _ 2 else Quotient.mk _ 1) = Quotient.mk _ x
          simp only [h0, ↓reduceIte, Quotient.eq]
          exact ((funcComponentRel_equivalence f).symm ((hrep x).1 h0))
        · change (if tag x = 0 then Quotient.mk _ 2 else Quotient.mk _ 1) = Quotient.mk _ x
          simp only [h1, (by decide : (1 : Fin 2) ≠ 0), ↓reduceIte, Quotient.eq]
          exact ((funcComponentRel_equivalence f).symm ((hrep x).2 h1))
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

end CoreOfOP

end Papers.arxiv_2611_20987
