module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mathys Rennela, "Quasilinear Equivalence Checking for Detector Error Models", arXiv:2606.14677 (v1),
https://arxiv.org/abs/2606.14677. Original paper copyright (c) 2026 Mathys Rennela, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2606_14677.Defs
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Tanner Graphs and Complete Invariants for Detector Error Models

Formalization of Section 4 (`\label{def:tanner}` and `\label{thm:invariants}`) of Mathys Rennela,
*Quasilinear Equivalence Checking for Detector Error Models* (`arXiv:2606.14677v1`).

## Main declarations

- **Walsh–Hadamard transform on finite Boolean hypercubes**:
  - `Papers.arxiv_2606_14677.walshChar`, `Papers.arxiv_2606_14677.walshChar_def`,
    `Papers.arxiv_2606_14677.walshChar_zero_left`,
    `Papers.arxiv_2606_14677.walshChar_zero_right`,
    `Papers.arxiv_2606_14677.walshChar_comm`, `Papers.arxiv_2606_14677.walshChar_add`,
    `Papers.arxiv_2606_14677.walshChar_sq`, `Papers.arxiv_2606_14677.walshChar_mul_self`,
    `Papers.arxiv_2606_14677.walshChar_eq_one_or_neg_one`,
    `Papers.arxiv_2606_14677.sum_walshChar_eq`.
  - `Papers.arxiv_2606_14677.walshExpect`, `Papers.arxiv_2606_14677.walshExpect_def`,
    `Papers.arxiv_2606_14677.walshExpect_pure_zero`,
    `Papers.arxiv_2606_14677.walshExpect_xorConv`,
    `Papers.arxiv_2606_14677.walshExpect_bernoulliConfigPMF`,
    `Papers.arxiv_2606_14677.walshExpect_injective`.
- **Canonical instruction lists & Walsh–Hadamard identification**:
  - `Papers.arxiv_2606_14677.CanonInstr`, `Papers.arxiv_2606_14677.CanonInstr.toTerm`,
    `Papers.arxiv_2606_14677.CanonInstr.toTerm_def`,
    `Papers.arxiv_2606_14677.evalCanonList`, `Papers.arxiv_2606_14677.evalCanonList_nil`,
    `Papers.arxiv_2606_14677.evalCanonList_singleton`,
    `Papers.arxiv_2606_14677.evalCanonList_cons_cons`,
    `Papers.arxiv_2606_14677.isFlat_evalCanonList`,
    `Papers.arxiv_2606_14677.scopeDist_evalCanonList_cons`.
  - `Papers.arxiv_2606_14677.IsCanonicalList`,
    `Papers.arxiv_2606_14677.isCanonicalList_def`,
    `Papers.arxiv_2606_14677.isCanonicalList_iff`,
    `Papers.arxiv_2606_14677.canonList_perm_of_scopeDist_eq`,
    `Papers.arxiv_2606_14677.scopeDist_evalCanonList_eq_of_perm`.
- **Tanner graphs & complete set of invariants**:
  - `Papers.arxiv_2606_14677.TannerGraph`, `Papers.arxiv_2606_14677.TannerGraph.graph`,
    `Papers.arxiv_2606_14677.TannerGraph.graph_adj_inl_inr`,
    `Papers.arxiv_2606_14677.TannerGraph.graph_adj_inr_inl`,
    `Papers.arxiv_2606_14677.TannerGraph.graph_bipartite_inl`,
    `Papers.arxiv_2606_14677.TannerGraph.graph_bipartite_inr`.
  - `Papers.arxiv_2606_14677.TannerGraph.TargetPreservingIso`,
    `Papers.arxiv_2606_14677.TannerGraph.TargetPreservingIso.ofInstrEquiv`,
    `Papers.arxiv_2606_14677.TannerGraph.TargetPreservingIso.toInstrEquiv`,
    `Papers.arxiv_2606_14677.TannerGraph.TargetPreservingIso.refl`,
    `Papers.arxiv_2606_14677.TannerGraph.TargetPreservingIso.symm`,
    `Papers.arxiv_2606_14677.TannerGraph.TargetPreservingIso.trans`.
  - `Papers.arxiv_2606_14677.canonListTannerGraph`,
    `Papers.arxiv_2606_14677.canonListTannerGraph_iso_of_perm`,
    `Papers.arxiv_2606_14677.canonList_perm_of_tannerGraph_iso`,
    `Papers.arxiv_2606_14677.canonList_scopeDist_eq_iff_tannerGraph_iso`.

## Source correspondence

`arXiv:2606.14677v1`:

- Section 4: `TannerGraph`, `TannerGraph.graph`, `canonListTannerGraph`.
- Section 4: `walshChar`, `walshExpect`, `CanonInstr`,
  `IsCanonicalList`, `canonList_perm_of_scopeDist_eq`, `TannerGraph.TargetPreservingIso`,
  `canonList_scopeDist_eq_iff_tannerGraph_iso`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2606_14677

/-! ### 1. Walsh–Hadamard Transform on Finite Boolean Hypercubes -/

section WalshHadamard

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hlt : a.val < 2 := ZMod.val_lt a
  have hval : ((a.val : ℕ) : ZMod 2) = a := ZMod.natCast_zmod_val a
  rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h0 | h1
  · left
    rw [← hval, Nat.lt_one_iff.mp h0, Nat.cast_zero]
  · right
    rw [← hval, h1, Nat.cast_one]

private lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
  · simp
  · exact iff_of_false (by decide) (by decide)
  · exact iff_of_false (by decide) (by decide)
  · exact iff_of_true (by decide) rfl

/-- Walsh–Hadamard character $\chi_s(x) = (-1)^{s \cdot x}$ on the finite Boolean hypercube
$(\mathbb{Z}/2\mathbb{Z})^\alpha$. -/
def walshChar {α : Type*} [Fintype α] (s x : α → ZMod 2) : ℝ :=
  ∏ a : α, if s a = 1 ∧ x a = 1 then -1 else 1

/-- Definitional unfolding lemma for `walshChar`. -/
theorem walshChar_def {α : Type*} [Fintype α] (s x : α → ZMod 2) :
    walshChar s x = ∏ a : α, if s a = 1 ∧ x a = 1 then -1 else 1 :=
  rfl

/-- Evaluating `walshChar` at the zero character yields $1$. -/
@[simp]
theorem walshChar_zero_left {α : Type*} [Fintype α] (x : α → ZMod 2) :
    walshChar 0 x = 1 := by
  simp [walshChar_def]

/-- Evaluating any `walshChar` at the zero configuration yields $1$. -/
@[simp]
theorem walshChar_zero_right {α : Type*} [Fintype α] (s : α → ZMod 2) :
    walshChar s 0 = 1 := by
  simp [walshChar_def]

/-- Symmetry of the Walsh–Hadamard pairing $\chi_s(x) = \chi_x(s)$. -/
theorem walshChar_comm {α : Type*} [Fintype α] (s x : α → ZMod 2) :
    walshChar s x = walshChar x s := by
  simp only [walshChar_def, and_comm]

/-- Multiplicativity $\chi_s(x + y) = \chi_s(x)\chi_s(y)$ of Walsh–Hadamard characters. -/
theorem walshChar_add {α : Type*} [Fintype α] (s x y : α → ZMod 2) :
    walshChar s (x + y) = walshChar s x * walshChar s y := by
  simp only [walshChar_def, Pi.add_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rcases zmod2_cases (s a) with hs | hs <;>
    rcases zmod2_cases (x a) with hx | hx <;>
    rcases zmod2_cases (y a) with hy | hy <;>
    simp [hs, hx, hy]

/-- Every Walsh–Hadamard character squares to $1$. -/
@[simp]
theorem walshChar_sq {α : Type*} [Fintype α] (s x : α → ZMod 2) :
    walshChar s x ^ 2 = 1 := by
  rw [sq, ← walshChar_add]
  have hxx : x + x = 0 := by
    ext a
    exact (zmod2_add_eq_zero_iff (x a) (x a)).mpr rfl
  rw [hxx, walshChar_zero_right]

/-- Multiplying a Walsh–Hadamard character by itself yields $1$. -/
@[simp]
theorem walshChar_mul_self {α : Type*} [Fintype α] (s x : α → ZMod 2) :
    walshChar s x * walshChar s x = 1 := by
  rw [← sq, walshChar_sq]

/-- Every Walsh–Hadamard character takes values in $\{1, -1\}$. -/
theorem walshChar_eq_one_or_neg_one {α : Type*} [Fintype α] (s x : α → ZMod 2) :
    walshChar s x = 1 ∨ walshChar s x = -1 :=
  sq_eq_one_iff.mp (walshChar_sq s x)

private lemma sum_zmod2_char (c : ZMod 2) :
    (∑ b : ZMod 2, if b = 1 ∧ c = 1 then (-1 : ℝ) else 1) = if c = 0 then 2 else 0 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  rcases zmod2_cases c with rfl | rfl
  · simp
    norm_num
  · simp

/-- Orthogonality of Walsh–Hadamard characters: $\sum_s \chi_s(x) = 2^{|\alpha|}$ if
$x = 0$, and $0$ otherwise. -/
theorem sum_walshChar_eq {α : Type*} [Fintype α] [DecidableEq α] (x : α → ZMod 2) :
    ∑ s : α → ZMod 2, walshChar s x = if x = 0 then (2 : ℝ) ^ Fintype.card α else 0 := by
  simp only [walshChar_def]
  rw [← Fintype.prod_sum
    (fun (a : α) (b : ZMod 2) ↦ if b = 1 ∧ x a = 1 then (-1 : ℝ) else 1)]
  simp_rw [sum_zmod2_char]
  split_ifs with hx
  · subst hx
    simp
  · obtain ⟨a, ha⟩ := Function.ne_iff.mp hx
    exact Finset.prod_eq_zero (Finset.mem_univ a) (ite_eq_right ha)

/-- Walsh–Hadamard transform $\widehat{\mu}(s) = \mathbb{E}_{x \sim \mu}[\chi_s(x)]$ of a
probability mass function $\mu$ on $(\mathbb{Z}/2\mathbb{Z})^\alpha$. -/
noncomputable def walshExpect {α : Type*} [Fintype α] [DecidableEq α]
    (μ : PMF (α → ZMod 2)) (s : α → ZMod 2) : ℝ :=
  ∑ x : α → ZMod 2, (μ x).toReal * walshChar s x

/-- Definitional unfolding lemma for `walshExpect`. -/
theorem walshExpect_def {α : Type*} [Fintype α] [DecidableEq α]
    (μ : PMF (α → ZMod 2)) (s : α → ZMod 2) :
    walshExpect μ s = ∑ x : α → ZMod 2, (μ x).toReal * walshChar s x :=
  rfl

/-- The Walsh–Hadamard transform of the point mass at $0$ is identically $1$. -/
@[simp]
theorem walshExpect_pure_zero {α : Type*} [Fintype α] [DecidableEq α]
    (s : α → ZMod 2) :
    walshExpect (PMF.pure (0 : α → ZMod 2)) s = 1 := by
  rw [walshExpect_def, Finset.sum_eq_single 0]
  · simp
  · intro x _ hx
    simp [PMF.pure_apply, hx]
  · intro h0
    exact absurd (Finset.mem_univ 0) h0

/-- The Walsh–Hadamard transform maps XOR-convolution of distributions to pointwise product. -/
theorem walshExpect_xorConv {α : Type*} [Fintype α] [DecidableEq α]
    (μ ν : PMF (α → ZMod 2)) (s : α → ZMod 2) :
    walshExpect (xorConv μ ν) s = walshExpect μ s * walshExpect ν s := by
  have hconv : ∀ z : α → ZMod 2,
      (xorConv μ ν z).toReal = ∑ x : α → ZMod 2, (μ x).toReal * (ν (z - x)).toReal := by
    intro z
    rw [xorConv_apply, tsum_fintype,
      ENNReal.toReal_sum (fun x _ ↦ ENNReal.mul_ne_top (μ.apply_ne_top x) (ν.apply_ne_top _))]
    refine Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_mul
  simp_rw [walshExpect_def, hconv, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ x : α → ZMod 2,
      (∑ z : α → ZMod 2, (μ x).toReal * (ν (z - x)).toReal * walshChar s z) =
        ((μ x).toReal * walshChar s x) * ∑ y : α → ZMod 2, (ν y).toReal * walshChar s y := by
    intro x
    have hshift : (∑ z : α → ZMod 2, (μ x).toReal * (ν (z - x)).toReal * walshChar s z) =
        ∑ y : α → ZMod 2, (μ x).toReal * (ν y).toReal * walshChar s (x + y) := by
      refine (Fintype.sum_equiv (Equiv.addLeft x)
        (fun y ↦ (μ x).toReal * (ν y).toReal * walshChar s (x + y))
        (fun z ↦ (μ x).toReal * (ν (z - x)).toReal * walshChar s z)
        fun y ↦ ?_).symm
      simp
    rw [hshift]
    simp only [walshChar_add]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  simp_rw [hinner]

/-- Walsh–Hadamard transform of the Bernoulli point-mass distribution
$(1 - p)\delta_0 + p\delta_v$. -/
theorem walshExpect_bernoulliConfigPMF {α : Type*} [Fintype α] [DecidableEq α]
    (p : Prob) (v s : α → ZMod 2) :
    walshExpect (bernoulliConfigPMF p v) s =
      if walshChar s v = 1 then 1 else 1 - 2 * (p : ℝ) := by
  by_cases hv : v = 0
  · subst hv
    simp [walshExpect_pure_zero]
  · rw [walshExpect_def]
    have hsum : (∑ x : α → ZMod 2, (bernoulliConfigPMF p v x).toReal * walshChar s x) =
        (bernoulliConfigPMF p v 0).toReal * walshChar s 0 +
          (bernoulliConfigPMF p v v).toReal * walshChar s v := by
      have hsub : ∀ x ∈ (Finset.univ : Finset (α → ZMod 2)),
          x ∉ ({0, v} : Finset (α → ZMod 2)) →
            (bernoulliConfigPMF p v x).toReal * walshChar s x = 0 := by
        intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        rw [bernoulliConfigPMF_apply_of_ne p hx.1 hx.2, ENNReal.toReal_zero, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ ({0, v} : Finset (α → ZMod 2))) hsub,
        Finset.sum_pair (Ne.symm hv)]
    rw [hsum, bernoulliConfigPMF_apply_zero p hv, bernoulliConfigPMF_apply_self p hv,
      ENNReal.toReal_ofReal (sub_nonneg.mpr p.le_one), ENNReal.toReal_ofReal p.nonneg,
      walshChar_zero_right, mul_one]
    rcases walshChar_eq_one_or_neg_one s v with h1 | hneg
    · rw [h1, ite_eq_left rfl]
      ring
    · have hne : walshChar s v ≠ 1 := by rw [hneg]; norm_num
      rw [ite_eq_right hne, hneg]
      ring

private lemma sum_walshExpect_mul_walshChar {α : Type*} [Fintype α] [DecidableEq α]
    (μ : PMF (α → ZMod 2)) (x : α → ZMod 2) :
    ∑ s : α → ZMod 2, walshExpect μ s * walshChar s x =
      (μ x).toReal * (2 : ℝ) ^ Fintype.card α := by
  simp only [walshExpect_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : α → ZMod 2,
      (∑ s : α → ZMod 2, (μ y).toReal * walshChar s y * walshChar s x) =
        if y = x then (μ x).toReal * (2 : ℝ) ^ Fintype.card α else 0 := by
    intro y
    have hmul : ∀ s : α → ZMod 2,
        (μ y).toReal * walshChar s y * walshChar s x =
          (μ y).toReal * walshChar s (y + x) := by
      intro s
      rw [mul_assoc, ← walshChar_add s y x]
    simp_rw [hmul, ← Finset.mul_sum, sum_walshChar_eq]
    by_cases hyx : y = x
    · subst hyx
      have hxx : y + y = 0 := by
        ext a
        exact (zmod2_add_eq_zero_iff (y a) (y a)).mpr rfl
      simp [hxx]
    · have hne : y + x ≠ 0 := by
        intro h0
        apply hyx
        ext a
        exact (zmod2_add_eq_zero_iff (y a) (x a)).mp (congrFun h0 a)
      simp [hyx, hne]
  simp_rw [hinner]
  simp

/-- The Walsh–Hadamard transform uniquely determines a probability mass function on
$(\mathbb{Z}/2\mathbb{Z})^\alpha$. -/
theorem walshExpect_injective {α : Type*} [Fintype α] [DecidableEq α] :
    Function.Injective (walshExpect (α := α)) := by
  intro μ ν h
  ext x
  have hreal : (μ x).toReal = (ν x).toReal := by
    have hsum : (μ x).toReal * (2 : ℝ) ^ Fintype.card α =
        (ν x).toReal * (2 : ℝ) ^ Fintype.card α := by
      rw [← sum_walshExpect_mul_walshChar μ x, h, sum_walshExpect_mul_walshChar ν x]
    exact mul_right_cancel₀ (pow_ne_zero _ two_ne_zero) hsum
  rcases (ENNReal.toReal_eq_toReal_iff (μ x) (ν x)).mp hreal with hxy | ⟨_, htop⟩ | ⟨htop, _⟩
  · exact hxy
  · exact absurd htop (ν.apply_ne_top x)
  · exact absurd htop (μ.apply_ne_top x)

end WalshHadamard

/-! ### 2. Canonical Instruction Lists and Walsh–Hadamard Identification -/

section CanonicalLists

/-- Canonical error instruction `(p, S)` with fault probability $p \in [0, 1/2)$ and
duplicate-free target finset $S \subseteq \mathbb{D} \cup \mathbb{O}$. -/
@[ext]
structure CanonInstr (D O : Type*) where
  /-- Fault occurrence probability $p \in [0, 1/2)$. -/
  prob : Prob
  /-- Duplicate-free finite set of detector and observable targets flipped by this fault. -/
  targets : Finset (D ⊕ O)

noncomputable instance {D O : Type*} [DecidableEq D] [DecidableEq O] :
    DecidableEq (CanonInstr D O) :=
  fun a b ↦ decidable_of_iff (a.prob = b.prob ∧ a.targets = b.targets)
    ⟨fun ⟨hp, ht⟩ ↦ CanonInstr.ext hp ht, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- Embedding of a canonical instruction `(p, S)` into `DemTerm D O`. -/
def CanonInstr.toTerm {D O : Type*} (e : CanonInstr D O) : DemTerm D O :=
  .error e.prob e.targets.val

/-- Definitional unfolding lemma for `CanonInstr.toTerm`. -/
theorem CanonInstr.toTerm_def {D O : Type*} (e : CanonInstr D O) :
    e.toTerm = .error e.prob e.targets.val :=
  rfl

/-- Every embedded canonical instruction is a flat DEM term. -/
@[simp]
theorem CanonInstr.isFlat_toTerm {D O : Type*} (e : CanonInstr D O) :
    e.toTerm.IsFlat := by
  simp [toTerm_def]

/-- Scope distribution of a single embedded canonical instruction. -/
@[simp]
theorem CanonInstr.scopeDist_toTerm {D O : Type*} [DecidableEq D] [DecidableEq O]
    (e : CanonInstr D O) :
    scopeDist e.toTerm = bernoulliConfigPMF e.prob (targetVec e.targets.val) := by
  simp [toTerm_def]

/-- Sequential evaluation of a list of canonical instructions into a flat DEM term. -/
def evalCanonList {D O : Type*} : List (CanonInstr D O) → DemTerm D O
  | [] => .empty
  | [e] => e.toTerm
  | e :: es => .seq e.toTerm (evalCanonList es)

/-- Evaluating the empty canonical instruction list yields `.empty`. -/
@[simp]
theorem evalCanonList_nil {D O : Type*} :
    evalCanonList ([] : List (CanonInstr D O)) = .empty :=
  rfl

/-- Evaluating a singleton canonical instruction list yields `e.toTerm`. -/
@[simp]
theorem evalCanonList_singleton {D O : Type*} (e : CanonInstr D O) :
    evalCanonList [e] = e.toTerm :=
  rfl

/-- Evaluating a list of two or more canonical instructions yields sequential composition. -/
@[simp]
theorem evalCanonList_cons_cons {D O : Type*}
    (e₁ e₂ : CanonInstr D O) (es : List (CanonInstr D O)) :
    evalCanonList (e₁ :: e₂ :: es) = .seq e₁.toTerm (evalCanonList (e₂ :: es)) :=
  rfl

/-- Evaluating any canonical instruction list produces a flat DEM term. -/
@[simp]
theorem isFlat_evalCanonList {D O : Type*} (L : List (CanonInstr D O)) :
    (evalCanonList L).IsFlat := by
  induction L with
  | nil => simp
  | cons e es ih =>
    cases es with
    | nil => simp [CanonInstr.toTerm_def]
    | cons e₂ es' => simpa [CanonInstr.toTerm_def] using ih

/-- Scope distribution of a non-empty canonical instruction list decomposes as XOR-convolution. -/
@[simp]
theorem scopeDist_evalCanonList_cons {D O : Type*} [DecidableEq D] [DecidableEq O]
    (e : CanonInstr D O) (es : List (CanonInstr D O)) :
    scopeDist (evalCanonList (e :: es)) =
      xorConv (scopeDist e.toTerm) (scopeDist (evalCanonList es)) := by
  cases es with
  | nil => simp
  | cons e₂ es' => simp

/-- A list of canonical instructions is in canonical normal form if every instruction has
nonzero probability and nonempty target set, and all target sets are pairwise distinct. -/
def IsCanonicalList {D O : Type*} (L : List (CanonInstr D O)) : Prop :=
  (∀ e ∈ L, (e.prob : ℝ) ≠ 0 ∧ e.targets.Nonempty) ∧ (L.map CanonInstr.targets).Nodup

/-- Definitional unfolding lemma for `IsCanonicalList`. -/
theorem isCanonicalList_def {D O : Type*} (L : List (CanonInstr D O)) :
    IsCanonicalList L =
      ((∀ e ∈ L, (e.prob : ℝ) ≠ 0 ∧ e.targets.Nonempty) ∧ (L.map CanonInstr.targets).Nodup) :=
  rfl

/-- Characterization of `IsCanonicalList`. -/
theorem isCanonicalList_iff {D O : Type*} {L : List (CanonInstr D O)} :
    IsCanonicalList L ↔
      (∀ e ∈ L, (e.prob : ℝ) ≠ 0 ∧ e.targets.Nonempty) ∧ (L.map CanonInstr.targets).Nodup :=
  Iff.rfl

private lemma effectiveTargets_finset_val {D O : Type*} [DecidableEq D] [DecidableEq O]
    (S : Finset (D ⊕ O)) :
    effectiveTargets S.val = S := by
  ext x
  rw [mem_effectiveTargets_iff]
  by_cases hx : x ∈ S
  · rw [Multiset.count_eq_one_of_mem S.nodup hx]
    exact iff_of_true odd_one hx
  · rw [Multiset.count_eq_zero_of_notMem hx]
    exact iff_of_false (by decide) hx

private lemma targetVec_finset_val_fst {D O : Type*} [DecidableEq D] [DecidableEq O]
    (S : Finset (D ⊕ O)) (d : D) :
    (targetVec S.val).1 d = if Sum.inl d ∈ S then 1 else 0 := by
  rw [targetVec_fst, effectiveTargets_finset_val]

private lemma targetVec_finset_val_snd {D O : Type*} [DecidableEq D] [DecidableEq O]
    (S : Finset (D ⊕ O)) (o : O) :
    (targetVec S.val).2 o = if Sum.inr o ∈ S then 1 else 0 := by
  rw [targetVec_snd, effectiveTargets_finset_val]

private def targetUnion {D O : Type*} [DecidableEq D] [DecidableEq O]
    (L : List (CanonInstr D O)) : Finset (D ⊕ O) :=
  L.foldr (fun e acc ↦ e.targets ∪ acc) ∅

private lemma subset_targetUnion {D O : Type*} [DecidableEq D] [DecidableEq O]
    {L : List (CanonInstr D O)} {e : CanonInstr D O} (he : e ∈ L) :
    e.targets ⊆ targetUnion L := by
  induction L with
  | nil => simp at he
  | cons a es ih =>
    rcases List.mem_cons.mp he with rfl | he_es
    · exact Finset.subset_union_left
    · exact (ih he_es).trans Finset.subset_union_right

private def restrictConfig {D O : Type*} (F : Finset (D ⊕ O))
    (x : DemConfig D O) : F → ZMod 2 :=
  fun a ↦ Sum.elim x.1 x.2 a.1

private lemma restrictConfig_zero {D O : Type*} (F : Finset (D ⊕ O)) :
    restrictConfig F 0 = 0 := by
  ext a
  cases ha : a.1 <;> simp [restrictConfig, ha]

private lemma restrictConfig_add {D O : Type*} (F : Finset (D ⊕ O))
    (x y : DemConfig D O) :
    restrictConfig F (x + y) = restrictConfig F x + restrictConfig F y := by
  ext a
  cases ha : a.1 <;> simp [restrictConfig, ha]

private def restrictVec {D O : Type*} [DecidableEq D] [DecidableEq O]
    (F S : Finset (D ⊕ O)) : F → ZMod 2 :=
  fun a ↦ if a.1 ∈ S then 1 else 0

private lemma restrictConfig_targetVec {D O : Type*} [DecidableEq D] [DecidableEq O]
    (F S : Finset (D ⊕ O)) :
    restrictConfig F (targetVec S.val) = restrictVec F S := by
  ext a
  cases ha : a.1 with
  | inl d => simp only [restrictConfig, restrictVec, ha, Sum.elim_inl, targetVec_finset_val_fst]
  | inr o => simp only [restrictConfig, restrictVec, ha, Sum.elim_inr, targetVec_finset_val_snd]

private lemma restrictVec_injOn {D O : Type*} [DecidableEq D] [DecidableEq O]
    (F : Finset (D ⊕ O)) :
    Set.InjOn (restrictVec F) {S : Finset (D ⊕ O) | S ⊆ F} := by
  intro S₁ hS₁ S₂ hS₂ h
  ext x
  constructor
  · intro hx
    have hval := congrFun h ⟨x, hS₁ hx⟩
    simp only [restrictVec, hx, ↓reduceIte] at hval
    by_contra hnot
    simp only [hnot, ↓reduceIte] at hval
    exact (by decide : (1 : ZMod 2) ≠ 0) hval
  · intro hx
    have hval := congrFun h ⟨x, hS₂ hx⟩
    simp only [restrictVec, hx, ↓reduceIte] at hval
    by_contra hnot
    simp only [hnot, ↓reduceIte] at hval
    exact (by decide : (0 : ZMod 2) ≠ 1) hval

private lemma restrictVec_ne_zero {D O : Type*} [DecidableEq D] [DecidableEq O]
    {F S : Finset (D ⊕ O)} (hSF : S ⊆ F) (hne : S.Nonempty) :
    restrictVec F S ≠ 0 := by
  obtain ⟨x, hx⟩ := hne
  intro h0
  have hval := congrFun h0 ⟨x, hSF hx⟩
  simp only [restrictVec, hx, ↓reduceIte, Pi.zero_apply] at hval
  exact (by decide : (1 : ZMod 2) ≠ 0) hval

private lemma map_restrictConfig_xorConv {D O : Type*} (F : Finset (D ⊕ O))
    (μ ν : PMF (DemConfig D O)) :
    (xorConv μ ν).map (restrictConfig F) =
      xorConv (μ.map (restrictConfig F)) (ν.map (restrictConfig F)) := by
  simp only [xorConv_def, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def,
    restrictConfig_add]

private lemma map_restrictConfig_bernoulliConfigPMF {D O : Type*} (F : Finset (D ⊕ O))
    (p : Prob) (v : DemConfig D O) :
    (bernoulliConfigPMF p v).map (restrictConfig F) =
      bernoulliConfigPMF p (restrictConfig F v) := by
  simp only [bernoulliConfigPMF_def, PMF.map_comp, Function.comp_def]
  refine congrArg (PMF.map · (bernoulliBoolPMF p)) (funext fun b ↦ ?_)
  cases b <;> simp [restrictConfig_zero]

private noncomputable def walshFactor {D O : Type*} [DecidableEq D] [DecidableEq O]
    (F : Finset (D ⊕ O)) (e : CanonInstr D O) (s : F → ZMod 2) : ℝ :=
  if walshChar s (restrictVec F e.targets) = 1 then 1 else 1 - 2 * (e.prob : ℝ)

private lemma walshFactor_pos {D O : Type*} [DecidableEq D] [DecidableEq O]
    (F : Finset (D ⊕ O)) (e : CanonInstr D O) (s : F → ZMod 2) :
    0 < walshFactor F e s := by
  dsimp [walshFactor]
  split_ifs
  · exact zero_lt_one
  · exact Prob.one_sub_two_mul_pos e.prob

private lemma walshExpect_map_restrictConfig_evalCanonList
    {D O : Type*} [DecidableEq D] [DecidableEq O]
    (F : Finset (D ⊕ O)) (L : List (CanonInstr D O)) (s : F → ZMod 2) :
    walshExpect ((scopeDist (evalCanonList L)).map (restrictConfig F)) s =
      (L.map (fun e ↦ walshFactor F e s)).prod := by
  induction L with
  | nil =>
    simp [PMF.pure_map, restrictConfig_zero]
  | cons e es ih =>
    rw [scopeDist_evalCanonList_cons, map_restrictConfig_xorConv, walshExpect_xorConv, ih,
      CanonInstr.scopeDist_toTerm, map_restrictConfig_bernoulliConfigPMF,
      restrictConfig_targetVec, walshExpect_bernoulliConfigPMF]
    rfl

private noncomputable def probWeight (p : Prob) : ℝ :=
  - (1 / 2) * Real.log (1 - 2 * (p : ℝ))

private lemma probWeight_pos {p : Prob} (hp : (p : ℝ) ≠ 0) : 0 < probWeight p := by
  have hp_pos : 0 < (p : ℝ) := lt_of_le_of_ne p.nonneg hp.symm
  have hlt1 : 1 - 2 * (p : ℝ) < 1 := by linarith
  have hpos : 0 < 1 - 2 * (p : ℝ) := Prob.one_sub_two_mul_pos p
  have hlog : Real.log (1 - 2 * (p : ℝ)) < 0 := Real.log_neg hpos hlt1
  dsimp [probWeight]
  linarith

private lemma probWeight_injective : Function.Injective probWeight := by
  intro p q h
  have hlog : Real.log (1 - 2 * (p : ℝ)) = Real.log (1 - 2 * (q : ℝ)) := by
    dsimp [probWeight] at h
    linarith
  have hexp : Real.exp (Real.log (1 - 2 * (p : ℝ))) = Real.exp (Real.log (1 - 2 * (q : ℝ))) :=
    congrArg Real.exp hlog
  rw [Real.exp_log (Prob.one_sub_two_mul_pos p), Real.exp_log (Prob.one_sub_two_mul_pos q)] at hexp
  exact Prob.coe_injective (by linarith)

private lemma neg_half_log_walshFactor {D O : Type*} [DecidableEq D] [DecidableEq O]
    (F : Finset (D ⊕ O)) (e : CanonInstr D O) (s : F → ZMod 2) :
    - (1 / 2) * Real.log (walshFactor F e s) =
      (probWeight e.prob / 2) * (1 - walshChar s (restrictVec F e.targets)) := by
  rcases walshChar_eq_one_or_neg_one s (restrictVec F e.targets) with h1 | hneg
  · simp [walshFactor, h1]
  · have hne : walshChar s (restrictVec F e.targets) ≠ 1 := by rw [hneg]; norm_num
    rw [walshFactor, ite_eq_right hne, hneg, probWeight]
    ring

private lemma neg_half_log_prod_walshFactor {D O : Type*} [DecidableEq D] [DecidableEq O]
    (F : Finset (D ⊕ O)) (L : List (CanonInstr D O)) (s : F → ZMod 2) :
    - (1 / 2) * Real.log (L.map (fun e ↦ walshFactor F e s)).prod =
      (L.map
        (fun e ↦ (probWeight e.prob / 2) * (1 - walshChar s (restrictVec F e.targets)))).sum := by
  induction L with
  | nil => simp
  | cons e es ih =>
    have hne1 : walshFactor F e s ≠ 0 := (walshFactor_pos F e s).ne'
    have hne2 : (es.map (fun e' ↦ walshFactor F e' s)).prod ≠ 0 := by
      refine List.prod_ne_zero ?_
      simp only [List.mem_map, not_exists, not_and]
      intro e' _ he'
      exact (walshFactor_pos F e' s).ne' he'
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [Real.log_mul hne1 hne2, mul_add, ih, neg_half_log_walshFactor]

private lemma sum_neg_half_log_mul_walshChar {D O : Type*} [DecidableEq D] [DecidableEq O]
    (F : Finset (D ⊕ O)) (L : List (CanonInstr D O)) {x : F → ZMod 2} (hx : x ≠ 0) :
    (∑ s : F → ZMod 2,
      (- (1 / 2) *
        Real.log (walshExpect ((scopeDist (evalCanonList L)).map (restrictConfig F)) s)) *
        walshChar s x) =
      - (2 : ℝ) ^ Fintype.card F *
        (L.map
          (fun e ↦ if restrictVec F e.targets = x then probWeight e.prob / 2 else 0)).sum := by
  simp_rw [walshExpect_map_restrictConfig_evalCanonList, neg_half_log_prod_walshFactor]
  induction L with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib, ih]
    have hhead : (∑ s : F → ZMod 2,
        (probWeight e.prob / 2) * (1 - walshChar s (restrictVec F e.targets)) * walshChar s x) =
        - (2 : ℝ) ^ Fintype.card F *
          (if restrictVec F e.targets = x then probWeight e.prob / 2 else 0) := by
      have hsplit : ∀ s : F → ZMod 2,
          (probWeight e.prob / 2) * (1 - walshChar s (restrictVec F e.targets)) * walshChar s x =
            (probWeight e.prob / 2) *
              (walshChar s x - walshChar s (restrictVec F e.targets + x)) := by
        intro s
        calc
          (probWeight e.prob / 2) * (1 - walshChar s (restrictVec F e.targets)) * walshChar s x
          _ = (probWeight e.prob / 2) *
                (walshChar s x - walshChar s (restrictVec F e.targets) * walshChar s x) := by
            ring
          _ = (probWeight e.prob / 2) *
                (walshChar s x - walshChar s (restrictVec F e.targets + x)) := by
            rw [walshChar_add]
      simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_walshChar_eq, ite_eq_right hx]
      by_cases hyx : restrictVec F e.targets = x
      · have hzero : x + x = 0 := by
          ext a
          exact (zmod2_add_eq_zero_iff (x a) (x a)).mpr rfl
        simp [hyx, hzero, mul_comm]
      · have hne : restrictVec F e.targets + x ≠ 0 := by
          intro h0
          apply hyx
          ext a
          exact (zmod2_add_eq_zero_iff (restrictVec F e.targets a) (x a)).mp (congrFun h0 a)
        simp [hyx, hne]
    rw [hhead]
    ring

private lemma list_sum_ite_restrictVec_eq_zero_of_forall_ne
    {D O : Type*} [DecidableEq D] [DecidableEq O]
    (F : Finset (D ⊕ O)) {L : List (CanonInstr D O)} {x : F → ZMod 2}
    (hne : ∀ e ∈ L, restrictVec F e.targets ≠ x) :
    (L.map (fun e ↦ if restrictVec F e.targets = x then probWeight e.prob / 2 else 0)).sum =
      0 := by
  induction L with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ite_eq_right (hne e List.mem_cons_self), zero_add,
      ih (fun e' he' ↦ hne e' (List.mem_cons_of_mem e he'))]

private lemma list_sum_ite_restrictVec_eq {D O : Type*} [DecidableEq D] [DecidableEq O]
    (F : Finset (D ⊕ O)) {L : List (CanonInstr D O)}
    (hsub : ∀ e ∈ L, e.targets ⊆ F) (hnodup : (L.map CanonInstr.targets).Nodup)
    {e₀ : CanonInstr D O} (he₀ : e₀ ∈ L) :
    (L.map (fun e ↦ if restrictVec F e.targets = restrictVec F e₀.targets then
      probWeight e.prob / 2 else 0)).sum = probWeight e₀.prob / 2 := by
  induction L with
  | nil => simp at he₀
  | cons e es ih =>
    simp only [List.map_cons, List.sum_cons, List.nodup_cons, List.mem_map] at hnodup ⊢
    rcases List.mem_cons.mp he₀ with rfl | he₀_es
    · have hzero : (es.map (fun e' ↦
          if restrictVec F e'.targets = restrictVec F e₀.targets then
            probWeight e'.prob / 2 else 0)).sum = 0 := by
        refine list_sum_ite_restrictVec_eq_zero_of_forall_ne F fun e' he' ↦ ?_
        have hne_t : e'.targets ≠ e₀.targets := fun ht ↦ hnodup.1 ⟨e', he', ht⟩
        exact (restrictVec_injOn F).ne (hsub e' (List.mem_cons_of_mem e₀ he'))
          (hsub e₀ List.mem_cons_self) hne_t
      rw [ite_eq_left rfl, hzero, add_zero]
    · have hne_t : e.targets ≠ e₀.targets := fun ht ↦ hnodup.1 ⟨e₀, he₀_es, ht.symm⟩
      have hne_v : restrictVec F e.targets ≠ restrictVec F e₀.targets :=
        (restrictVec_injOn F).ne (hsub e List.mem_cons_self)
          (hsub e₀ (List.mem_cons_of_mem e he₀_es)) hne_t
      rw [ite_eq_right hne_v, zero_add,
        ih (fun e' he' ↦ hsub e' (List.mem_cons_of_mem e he')) hnodup.2 he₀_es]

private lemma canonList_mem_of_scopeDist_eq {D O : Type*} [DecidableEq D] [DecidableEq O]
    {L₁ L₂ : List (CanonInstr D O)} (h₁ : IsCanonicalList L₁) (h₂ : IsCanonicalList L₂)
    (hdist : scopeDist (evalCanonList L₁) = scopeDist (evalCanonList L₂)) :
    ∀ e ∈ L₁, e ∈ L₂ := by
  let F : Finset (D ⊕ O) := targetUnion L₁ ∪ targetUnion L₂
  have hsub₁ : ∀ e ∈ L₁, e.targets ⊆ F :=
    fun e he ↦ (subset_targetUnion he).trans Finset.subset_union_left
  have hsub₂ : ∀ e ∈ L₂, e.targets ⊆ F :=
    fun e he ↦ (subset_targetUnion he).trans Finset.subset_union_right
  intro e₁ he₁
  obtain ⟨hp₁, hne₁⟩ := h₁.1 e₁ he₁
  let x : F → ZMod 2 := restrictVec F e₁.targets
  have hx : x ≠ 0 := restrictVec_ne_zero (hsub₁ e₁ he₁) hne₁
  have hsum_eq :
      (L₁.map
        (fun e ↦ if restrictVec F e.targets = x then probWeight e.prob / 2 else 0)).sum =
      (L₂.map
        (fun e ↦ if restrictVec F e.targets = x then probWeight e.prob / 2 else 0)).sum := by
    have hlog := calc
      - (2 : ℝ) ^ Fintype.card F *
          (L₁.map
            (fun e ↦ if restrictVec F e.targets = x then probWeight e.prob / 2 else 0)).sum
      _ = ∑ s : F → ZMod 2,
          (- (1 / 2) * Real.log
            (walshExpect ((scopeDist (evalCanonList L₁)).map (restrictConfig F)) s)) *
            walshChar s x := (sum_neg_half_log_mul_walshChar F L₁ hx).symm
      _ = ∑ s : F → ZMod 2,
          (- (1 / 2) * Real.log
            (walshExpect ((scopeDist (evalCanonList L₂)).map (restrictConfig F)) s)) *
            walshChar s x := by rw [hdist]
      _ = - (2 : ℝ) ^ Fintype.card F *
          (L₂.map
            (fun e ↦ if restrictVec F e.targets = x then probWeight e.prob / 2 else 0)).sum :=
        sum_neg_half_log_mul_walshChar F L₂ hx
    exact mul_left_cancel₀ (neg_ne_zero.mpr (pow_ne_zero _ two_ne_zero)) hlog
  have hval₁ :
      (L₁.map (fun e ↦ if restrictVec F e.targets = x then probWeight e.prob / 2 else 0)).sum =
        probWeight e₁.prob / 2 :=
    list_sum_ite_restrictVec_eq F hsub₁ h₁.2 he₁
  have hex₂ : ∃ e₂ ∈ L₂, restrictVec F e₂.targets = x := by
    by_contra hnot
    push Not at hnot
    have hzero := list_sum_ite_restrictVec_eq_zero_of_forall_ne F hnot
    have hpos : 0 < probWeight e₁.prob / 2 := div_pos (probWeight_pos hp₁) two_pos
    linarith
  obtain ⟨e₂, he₂, hx₂⟩ := hex₂
  have hval₂ :
      (L₂.map (fun e ↦ if restrictVec F e.targets = x then probWeight e.prob / 2 else 0)).sum =
        probWeight e₂.prob / 2 := by
    simpa [hx₂] using list_sum_ite_restrictVec_eq F hsub₂ h₂.2 he₂
  have hw : probWeight e₁.prob = probWeight e₂.prob := by linarith
  have hp_eq : e₁.prob = e₂.prob := probWeight_injective hw
  have ht_eq : e₁.targets = e₂.targets :=
    restrictVec_injOn F (hsub₁ e₁ he₁) (hsub₂ e₂ he₂) hx₂.symm
  have he_eq : e₁ = e₂ := CanonInstr.ext hp_eq ht_eq
  exact he_eq ▸ he₂

/-- Two canonical instruction lists inducing the same scope distribution are permutations of one
another (proved via restriction to the finite target union and Walsh–Hadamard inversion). -/
theorem canonList_perm_of_scopeDist_eq {D O : Type*} [DecidableEq D] [DecidableEq O]
    {L₁ L₂ : List (CanonInstr D O)} (h₁ : IsCanonicalList L₁) (h₂ : IsCanonicalList L₂)
    (hdist : scopeDist (evalCanonList L₁) = scopeDist (evalCanonList L₂)) :
    L₁.Perm L₂ := by
  have hnodup₁ : L₁.Nodup := List.Nodup.of_map CanonInstr.targets h₁.2
  have hnodup₂ : L₂.Nodup := List.Nodup.of_map CanonInstr.targets h₂.2
  refine (List.perm_ext_iff_of_nodup hnodup₁ hnodup₂).mpr fun e ↦ ?_
  exact ⟨canonList_mem_of_scopeDist_eq h₁ h₂ hdist e,
    canonList_mem_of_scopeDist_eq h₂ h₁ hdist.symm e⟩

/-- Permuting a canonical instruction list preserves the scope distribution of its evaluation. -/
theorem scopeDist_evalCanonList_eq_of_perm {D O : Type*} [DecidableEq D] [DecidableEq O]
    {L₁ L₂ : List (CanonInstr D O)} (h : L₁.Perm L₂) :
    scopeDist (evalCanonList L₁) = scopeDist (evalCanonList L₂) := by
  induction h with
  | nil => rfl
  | cons e _ ih => simp [ih]
  | swap e₁ e₂ es =>
    simp only [scopeDist_evalCanonList_cons, ← xorConv_assoc]
    rw [xorConv_comm (scopeDist e₁.toTerm) (scopeDist e₂.toTerm)]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end CanonicalLists

/-! ### 3. Tanner Graphs and Complete Set of Invariants -/

section TannerGraphs

/-- Bipartite Tanner graph of a flat detector error model, with left nodes `D ⊕ O` representing
targets, right nodes `Fin numInstrs` representing error instructions, and each instruction node
labelled by its Bernoulli probability $p_e \in [0, 1/2)$. -/
@[ext]
structure TannerGraph (D O : Type*) where
  /-- Number of error-mechanism nodes in the Tanner graph. -/
  numInstrs : ℕ
  /-- Bipartite incidence relation: `adjTarget e x` holds iff instruction `e` flips
  target `x`. -/
  adjTarget : Fin numInstrs → D ⊕ O → Prop
  /-- Bernoulli fault probability $p_e \in [0, 1/2)$ labelling instruction node `e`. -/
  prob : Fin numInstrs → Prob

/-- Underlying undirected bipartite `SimpleGraph` on `(D ⊕ O) ⊕ Fin G.numInstrs` connecting
target node `Sum.inl x` to instruction node `Sum.inr e` if and only if `G.adjTarget e x`. -/
def TannerGraph.graph {D O : Type*} (G : TannerGraph D O) :
    SimpleGraph ((D ⊕ O) ⊕ Fin G.numInstrs) where
  Adj u v := match u, v with
    | Sum.inl x, Sum.inr e => G.adjTarget e x
    | Sum.inr e, Sum.inl x => G.adjTarget e x
    | _, _ => False
  symm := ⟨fun {u v} h ↦ by cases u <;> cases v <;> simp_all⟩
  loopless := ⟨fun u h ↦ by cases u <;> simp at h⟩

/-- Adjacency between left target `Sum.inl x` and right instruction `Sum.inr e` in `G.graph`. -/
@[simp]
theorem TannerGraph.graph_adj_inl_inr {D O : Type*} (G : TannerGraph D O)
    (x : D ⊕ O) (e : Fin G.numInstrs) :
    G.graph.Adj (Sum.inl x) (Sum.inr e) ↔ G.adjTarget e x :=
  Iff.rfl

/-- Adjacency between right instruction `Sum.inr e` and left target `Sum.inl x` in `G.graph`. -/
@[simp]
theorem TannerGraph.graph_adj_inr_inl {D O : Type*} (G : TannerGraph D O)
    (e : Fin G.numInstrs) (x : D ⊕ O) :
    G.graph.Adj (Sum.inr e) (Sum.inl x) ↔ G.adjTarget e x :=
  Iff.rfl

/-- No two left target nodes are adjacent in `G.graph`. -/
@[simp]
theorem TannerGraph.graph_bipartite_inl {D O : Type*} (G : TannerGraph D O)
    (x y : D ⊕ O) :
    ¬ G.graph.Adj (Sum.inl x) (Sum.inl y) :=
  id

/-- No two right instruction nodes are adjacent in `G.graph`. -/
@[simp]
theorem TannerGraph.graph_bipartite_inr {D O : Type*} (G : TannerGraph D O)
    (e₁ e₂ : Fin G.numInstrs) :
    ¬ G.graph.Adj (Sum.inr e₁) (Sum.inr e₂) :=
  id

/-- Target-preserving isomorphism between two Tanner graphs `G₁` and `G₂`: a bipartite graph
isomorphism `G₁.graph ≃g G₂.graph` acting as the identity on target nodes `D ⊕ O` and
preserving instruction probability labels. -/
@[ext]
structure TannerGraph.TargetPreservingIso {D O : Type*} (G₁ G₂ : TannerGraph D O) where
  /-- Underlying simple-graph isomorphism on `(D ⊕ O) ⊕ Fin numInstrs`. -/
  graphIso : G₁.graph ≃g G₂.graph
  /-- Action as the identity on all target nodes `Sum.inl x`. -/
  fixes_targets : ∀ x : D ⊕ O, graphIso (Sum.inl x) = Sum.inl x
  /-- Mapping of instruction nodes preserving probability labels. -/
  preserves_prob : ∀ e : Fin G₁.numInstrs,
    ∃ e' : Fin G₂.numInstrs, graphIso (Sum.inr e) = Sum.inr e' ∧ G₂.prob e' = G₁.prob e

namespace TannerGraph.TargetPreservingIso

/-- Constructs a target-preserving Tanner graph isomorphism from an equivalence of instruction
indices that preserves target incidence and instruction probabilities. -/
def ofInstrEquiv {D O : Type*} {G₁ G₂ : TannerGraph D O}
    (σ : Fin G₁.numInstrs ≃ Fin G₂.numInstrs)
    (hadj : ∀ (e : Fin G₁.numInstrs) (x : D ⊕ O), G₂.adjTarget (σ e) x ↔ G₁.adjTarget e x)
    (hprob : ∀ e : Fin G₁.numInstrs, G₂.prob (σ e) = G₁.prob e) :
    G₁.TargetPreservingIso G₂ where
  graphIso :=
    { toEquiv := Equiv.sumCongr (Equiv.refl (D ⊕ O)) σ
      map_rel_iff' := by
        intro u v
        cases u <;> cases v <;> simp [hadj] }
  fixes_targets _ := rfl
  preserves_prob e := ⟨σ e, rfl, hprob e⟩

/-- Action of `ofInstrEquiv` on target nodes `Sum.inl x`. -/
@[simp]
theorem ofInstrEquiv_apply_inl {D O : Type*} {G₁ G₂ : TannerGraph D O}
    (σ : Fin G₁.numInstrs ≃ Fin G₂.numInstrs)
    (hadj : ∀ (e : Fin G₁.numInstrs) (x : D ⊕ O), G₂.adjTarget (σ e) x ↔ G₁.adjTarget e x)
    (hprob : ∀ e : Fin G₁.numInstrs, G₂.prob (σ e) = G₁.prob e)
    (x : D ⊕ O) :
    (ofInstrEquiv σ hadj hprob).graphIso (Sum.inl x) = Sum.inl x :=
  rfl

/-- Action of `ofInstrEquiv` on instruction nodes `Sum.inr e`. -/
@[simp]
theorem ofInstrEquiv_apply_inr {D O : Type*} {G₁ G₂ : TannerGraph D O}
    (σ : Fin G₁.numInstrs ≃ Fin G₂.numInstrs)
    (hadj : ∀ (e : Fin G₁.numInstrs) (x : D ⊕ O), G₂.adjTarget (σ e) x ↔ G₁.adjTarget e x)
    (hprob : ∀ e : Fin G₁.numInstrs, G₂.prob (σ e) = G₁.prob e)
    (e : Fin G₁.numInstrs) :
    (ofInstrEquiv σ hadj hprob).graphIso (Sum.inr e) = Sum.inr (σ e) :=
  rfl

/-- Extracts the underlying bijection on instruction indices from a target-preserving
Tanner graph isomorphism. -/
noncomputable def toInstrEquiv {D O : Type*} {G₁ G₂ : TannerGraph D O}
    (φ : G₁.TargetPreservingIso G₂) :
    Fin G₁.numInstrs ≃ Fin G₂.numInstrs :=
  let hex : ∀ e' : Fin G₂.numInstrs,
      ∃ e : Fin G₁.numInstrs, φ.graphIso.symm (Sum.inr e') = Sum.inr e := fun e' ↦ by
    cases h : φ.graphIso.symm (Sum.inr e') with
    | inl x =>
      have h1 : Sum.inr e' = φ.graphIso (Sum.inl x) := by
        rw [← h, RelIso.apply_symm_apply]
      rw [φ.fixes_targets x] at h1
      cases h1
    | inr e => exact ⟨e, rfl⟩
  { toFun := fun e ↦ Classical.choose (φ.preserves_prob e)
    invFun := fun e' ↦ Classical.choose (hex e')
    left_inv := fun e ↦ by
      have h1 : φ.graphIso (Sum.inr e) = Sum.inr (Classical.choose (φ.preserves_prob e)) :=
        (Classical.choose_spec (φ.preserves_prob e)).1
      have h2 : φ.graphIso.symm (Sum.inr (Classical.choose (φ.preserves_prob e))) =
          Sum.inr (Classical.choose (hex (Classical.choose (φ.preserves_prob e)))) :=
        Classical.choose_spec (hex (Classical.choose (φ.preserves_prob e)))
      have hsymm :
          φ.graphIso.symm (Sum.inr (Classical.choose (φ.preserves_prob e))) = Sum.inr e := by
        rw [← h1, RelIso.symm_apply_apply]
      exact Sum.inr.inj (h2.symm.trans hsymm)
    right_inv := fun e' ↦ by
      have h1 : φ.graphIso.symm (Sum.inr e') = Sum.inr (Classical.choose (hex e')) :=
        Classical.choose_spec (hex e')
      have h2 : φ.graphIso (Sum.inr (Classical.choose (hex e'))) =
          Sum.inr (Classical.choose (φ.preserves_prob (Classical.choose (hex e')))) :=
        (Classical.choose_spec (φ.preserves_prob (Classical.choose (hex e')))).1
      have happ : φ.graphIso (Sum.inr (Classical.choose (hex e'))) = Sum.inr e' := by
        rw [← h1, RelIso.apply_symm_apply]
      exact Sum.inr.inj (h2.symm.trans happ) }

/-- Characterization of `toInstrEquiv` via `φ.graphIso (Sum.inr e)`. -/
@[simp]
theorem graphIso_inr_toInstrEquiv {D O : Type*} {G₁ G₂ : TannerGraph D O}
    (φ : G₁.TargetPreservingIso G₂) (e : Fin G₁.numInstrs) :
    φ.graphIso (Sum.inr e) = Sum.inr (φ.toInstrEquiv e) :=
  (Classical.choose_spec (φ.preserves_prob e)).1

/-- The instruction-index bijection of a target-preserving Tanner graph isomorphism preserves
target incidence. -/
theorem toInstrEquiv_adj {D O : Type*} {G₁ G₂ : TannerGraph D O}
    (φ : G₁.TargetPreservingIso G₂) (e : Fin G₁.numInstrs) (x : D ⊕ O) :
    G₂.adjTarget (φ.toInstrEquiv e) x ↔ G₁.adjTarget e x := by
  rw [← G₂.graph_adj_inl_inr, ← φ.fixes_targets x, ← φ.graphIso_inr_toInstrEquiv e,
    φ.graphIso.map_adj_iff, G₁.graph_adj_inl_inr]

/-- The instruction-index bijection of a target-preserving Tanner graph isomorphism preserves
instruction probabilities. -/
theorem toInstrEquiv_prob {D O : Type*} {G₁ G₂ : TannerGraph D O}
    (φ : G₁.TargetPreservingIso G₂) (e : Fin G₁.numInstrs) :
    G₂.prob (φ.toInstrEquiv e) = G₁.prob e :=
  (Classical.choose_spec (φ.preserves_prob e)).2

/-- Reflexivity of target-preserving Tanner graph isomorphism. -/
def refl {D O : Type*} (G : TannerGraph D O) : G.TargetPreservingIso G where
  graphIso := SimpleGraph.Iso.refl
  fixes_targets _ := rfl
  preserves_prob e := ⟨e, rfl, rfl⟩

/-- Symmetry of target-preserving Tanner graph isomorphism. -/
def symm {D O : Type*} {G₁ G₂ : TannerGraph D O} (φ : G₁.TargetPreservingIso G₂) :
    G₂.TargetPreservingIso G₁ where
  graphIso := φ.graphIso.symm
  fixes_targets x := by
    conv_lhs => rw [← φ.fixes_targets x]
    exact RelIso.symm_apply_apply _ _
  preserves_prob e' := by
    have hex : ∃ e : Fin G₁.numInstrs, φ.graphIso.symm (Sum.inr e') = Sum.inr e := by
      cases h : φ.graphIso.symm (Sum.inr e') with
      | inl x =>
        have h1 : Sum.inr e' = φ.graphIso (Sum.inl x) := by
          rw [← h, RelIso.apply_symm_apply]
        rw [φ.fixes_targets x] at h1
        cases h1
      | inr e => exact ⟨e, rfl⟩
    obtain ⟨e, he⟩ := hex
    obtain ⟨e'', he'', hp''⟩ := φ.preserves_prob e
    have h1 : Sum.inr e' = φ.graphIso (Sum.inr e) := by
      rw [← he, RelIso.apply_symm_apply]
    have h2 : e'' = e' := Sum.inr.inj (he''.symm.trans h1.symm)
    exact ⟨e, he, h2 ▸ hp''.symm⟩

/-- Transitivity of target-preserving Tanner graph isomorphism. -/
def trans {D O : Type*} {G₁ G₂ G₃ : TannerGraph D O}
    (φ : G₁.TargetPreservingIso G₂) (ψ : G₂.TargetPreservingIso G₃) :
    G₁.TargetPreservingIso G₃ where
  graphIso := φ.graphIso.trans ψ.graphIso
  fixes_targets x := by
    simp [φ.fixes_targets, ψ.fixes_targets]
  preserves_prob e := by
    obtain ⟨e', he', hp'⟩ := φ.preserves_prob e
    obtain ⟨e'', he'', hp''⟩ := ψ.preserves_prob e'
    exact ⟨e'', by simp [he', he''], hp''.trans hp'⟩

end TannerGraph.TargetPreservingIso

/-- Tanner graph $G(L)$ associated to a canonical instruction list $L$, with instruction
nodes indexed by `Fin L.length`. -/
def canonListTannerGraph {D O : Type*} (L : List (CanonInstr D O)) : TannerGraph D O where
  numInstrs := L.length
  adjTarget e x := x ∈ L[e].targets
  prob e := L[e].prob

/-- Number of instruction nodes in `canonListTannerGraph L`. -/
@[simp]
theorem canonListTannerGraph_numInstrs {D O : Type*} (L : List (CanonInstr D O)) :
    (canonListTannerGraph L).numInstrs = L.length :=
  rfl

/-- Target incidence relation in `canonListTannerGraph L`. -/
@[simp]
theorem canonListTannerGraph_adjTarget {D O : Type*} (L : List (CanonInstr D O))
    (e : Fin (canonListTannerGraph L).numInstrs) (x : D ⊕ O) :
    (canonListTannerGraph L).adjTarget e x ↔ x ∈ L[e].targets :=
  Iff.rfl

/-- Instruction probability assignment in `canonListTannerGraph L`. -/
@[simp]
theorem canonListTannerGraph_prob {D O : Type*} (L : List (CanonInstr D O))
    (e : Fin (canonListTannerGraph L).numInstrs) :
    (canonListTannerGraph L).prob e = L[e].prob :=
  rfl

/-- Permuting a canonical instruction list yields a target-preserving isomorphism between the
corresponding Tanner graphs. -/
theorem canonListTannerGraph_iso_of_perm {D O : Type*} {L₁ L₂ : List (CanonInstr D O)}
    (h : L₁.Perm L₂) :
    Nonempty ((canonListTannerGraph L₁).TargetPreservingIso (canonListTannerGraph L₂)) := by
  induction h with
  | nil => exact ⟨.refl _⟩
  | @cons a l₁ l₂ _ ih =>
    obtain ⟨φ⟩ := ih
    let hlen₁ : l₁.length = (canonListTannerGraph l₁).numInstrs :=
      (canonListTannerGraph_numInstrs l₁).symm
    let hlen₂ : l₂.length = (canonListTannerGraph l₂).numInstrs :=
      (canonListTannerGraph_numInstrs l₂).symm
    let σ : Fin (l₁.length + 1) ≃ Fin (l₂.length + 1) :=
      { toFun := Fin.cases 0
          (fun i ↦ Fin.cast (congrArg (· + 1) hlen₂.symm)
            (φ.toInstrEquiv (Fin.cast hlen₁ i)).succ)
        invFun := Fin.cases 0
          (fun j ↦ Fin.cast (congrArg (· + 1) hlen₁.symm)
            (φ.toInstrEquiv.symm (Fin.cast hlen₂ j)).succ)
        left_inv := Fin.cases rfl (fun i ↦ by
          simp only [canonListTannerGraph_numInstrs, Fin.cast_eq_self, Fin.cases_succ,
            Fin.succ_inj]
          exact φ.toInstrEquiv.symm_apply_apply (Fin.cast hlen₁ i))
        right_inv := Fin.cases rfl (fun j ↦ by
          simp only [canonListTannerGraph_numInstrs, Fin.cast_eq_self, Fin.cases_succ,
            Fin.succ_inj]
          exact φ.toInstrEquiv.apply_symm_apply (Fin.cast hlen₂ j)) }
    refine ⟨TannerGraph.TargetPreservingIso.ofInstrEquiv (σ := σ) ?_ ?_⟩
    · intro e x
      induction e using Fin.cases with
      | zero => rfl
      | succ i =>
        change (canonListTannerGraph l₂).adjTarget (φ.toInstrEquiv i) x ↔
          (canonListTannerGraph l₁).adjTarget i x
        exact φ.toInstrEquiv_adj i x
    · intro e
      induction e using Fin.cases with
      | zero => rfl
      | succ i =>
        change (canonListTannerGraph l₂).prob (φ.toInstrEquiv i) =
          (canonListTannerGraph l₁).prob i
        exact φ.toInstrEquiv_prob i
  | swap a b l =>
    let σ : Fin (l.length + 2) ≃ Fin (l.length + 2) :=
      { toFun := Fin.cases 1 (Fin.cases 0 (fun k ↦ k.succ.succ))
        invFun := Fin.cases 1 (Fin.cases 0 (fun k ↦ k.succ.succ))
        left_inv := Fin.cases rfl (Fin.cases rfl (fun _ ↦ rfl))
        right_inv := Fin.cases rfl (Fin.cases rfl (fun _ ↦ rfl)) }
    refine ⟨TannerGraph.TargetPreservingIso.ofInstrEquiv (σ := σ) ?_ ?_⟩
    · intro e x
      induction e using Fin.cases with
      | zero => rfl
      | succ i =>
        induction i using Fin.cases with
        | zero => rfl
        | succ _ => rfl
    · intro e
      induction e using Fin.cases with
      | zero => rfl
      | succ i =>
        induction i using Fin.cases with
        | zero => rfl
        | succ _ => rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨φ₁⟩ := ih₁
    obtain ⟨φ₂⟩ := ih₂
    exact ⟨φ₁.trans φ₂⟩

private lemma list_count_eq_sum_ite {α : Type*} [DecidableEq α]
    (L : List α) (a : α) :
    L.count a = ∑ i : Fin L.length, if L[i] = a then 1 else 0 := by
  induction L with
  | nil => simp
  | cons b bs ih =>
    simp only [List.length_cons]
    rw [List.count_cons, ih, Fin.sum_univ_succ]
    by_cases hba : b = a
    · subst hba
      simp [add_comm]
    · simp [hba]

/-- A target-preserving isomorphism between the Tanner graphs of two canonical instruction
lists implies that the lists are permutations of one another. -/
theorem canonList_perm_of_tannerGraph_iso {D O : Type*}
    {L₁ L₂ : List (CanonInstr D O)}
    (h : Nonempty ((canonListTannerGraph L₁).TargetPreservingIso (canonListTannerGraph L₂))) :
    L₁.Perm L₂ := by
  classical
  obtain ⟨φ⟩ := h
  have helem : ∀ i : Fin (canonListTannerGraph L₁).numInstrs,
      L₁[i] = L₂[φ.toInstrEquiv i] := by
    intro i
    refine CanonInstr.ext ?_ ?_
    · exact (φ.toInstrEquiv_prob i).symm
    · ext x
      exact (φ.toInstrEquiv_adj i x).symm
  rw [List.perm_iff_count]
  intro a
  rw [list_count_eq_sum_ite L₁ a, list_count_eq_sum_ite L₂ a]
  exact Fintype.sum_equiv φ.toInstrEquiv
    (fun i ↦ if L₁[i] = a then 1 else 0)
    (fun j ↦ if L₂[j] = a then 1 else 0)
    (fun i ↦ by rw [helem i])

/-- Two canonical instruction lists induce the same scope distribution if and only if their
Tanner graphs are isomorphic via a target-preserving isomorphism. -/
theorem canonList_scopeDist_eq_iff_tannerGraph_iso {D O : Type*} [DecidableEq D] [DecidableEq O]
    {L₁ L₂ : List (CanonInstr D O)} (h₁ : IsCanonicalList L₁) (h₂ : IsCanonicalList L₂) :
    scopeDist (evalCanonList L₁) = scopeDist (evalCanonList L₂) ↔
      Nonempty ((canonListTannerGraph L₁).TargetPreservingIso (canonListTannerGraph L₂)) :=
  ⟨fun hdist ↦ canonListTannerGraph_iso_of_perm (canonList_perm_of_scopeDist_eq h₁ h₂ hdist),
   fun hiso ↦ scopeDist_evalCanonList_eq_of_perm (canonList_perm_of_tannerGraph_iso hiso)⟩

private theorem example_tanner_invariants_nonvacuous :
    let e₁ : CanonInstr ℕ ℕ :=
      ⟨Prob.ofRat (1 / 10) (by norm_num) (by norm_num), {Sum.inl 0, Sum.inl 1, Sum.inr 1}⟩
    let e₂ : CanonInstr ℕ ℕ :=
      ⟨Prob.ofRat (1 / 5) (by norm_num) (by norm_num), {Sum.inl 1, Sum.inr 0}⟩
    IsCanonicalList [e₁, e₂] ∧ IsCanonicalList [e₂, e₁] ∧
      Nonempty ((canonListTannerGraph [e₁, e₂]).TargetPreservingIso
        (canonListTannerGraph [e₂, e₁])) := by
  let e₁ : CanonInstr ℕ ℕ :=
    ⟨Prob.ofRat (1 / 10) (by norm_num) (by norm_num), {Sum.inl 0, Sum.inl 1, Sum.inr 1}⟩
  let e₂ : CanonInstr ℕ ℕ :=
    ⟨Prob.ofRat (1 / 5) (by norm_num) (by norm_num), {Sum.inl 1, Sum.inr 0}⟩
  have htne : e₁.targets ≠ e₂.targets := by decide
  have hc₁ : IsCanonicalList [e₁, e₂] := by
    refine ⟨?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact ⟨by norm_num [e₁], ⟨Sum.inl 0, by decide⟩⟩
      · rcases List.mem_singleton.mp he' with rfl
        exact ⟨by norm_num [e₂], ⟨Sum.inl 1, by decide⟩⟩
    · simp [htne]
  have hc₂ : IsCanonicalList [e₂, e₁] := by
    refine ⟨?_, ?_⟩
    · intro e he
      rcases List.mem_cons.mp he with rfl | he'
      · exact ⟨by norm_num [e₂], ⟨Sum.inl 1, by decide⟩⟩
      · rcases List.mem_singleton.mp he' with rfl
        exact ⟨by norm_num [e₁], ⟨Sum.inl 0, by decide⟩⟩
    · simp [htne.symm]
  exact ⟨hc₁, hc₂, canonListTannerGraph_iso_of_perm (List.Perm.swap e₂ e₁ [])⟩

end TannerGraphs

end Papers.arxiv_2606_14677

end
