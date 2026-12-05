module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Gallesco, Caio Teodore Genovese
   Huss Oliveira, Daniel Yasumasa Takahashi, "Reduction and classification of higher-order
   Markov chains", arXiv:2601.06674 (v2), https://arxiv.org/abs/2601.06674, DOI:
   https://doi.org/10.1016/j.spl.2026.110787. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06674.BooleanMatrix
public import Papers.arxiv_2601_06674.Skeleton
public import Papers.arxiv_2601_06674.TransientWitnesses

/-!
# Classification of Higher-Order Markov Chains via Skeleton Matrices

This module formalizes the recurrent-class and period classification of finite-alphabet $m$-th
order Markov chains via their Boolean skeleton matrices, together with criteria for irreducibility
and essential irreducibility, following C. Gallesco, C. T. Genovese Huss Oliveira, and
D. Y. Takahashi, *Reduction and classification of higher-order Markov chains*
(`arXiv:2601.06674v2`).

## Main declarations

* `Papers.arxiv_2601_06674.reducedKernel_eq_rowStochasticToKernel`,
  `Papers.arxiv_2601_06674.IsRecurrentOrderClass`,
  `Papers.arxiv_2601_06674.isRecurrentOrderClass_iff_isBoolClosedClass`,
  `Papers.arxiv_2601_06674.period_reducedKernel_eq_boolClassPeriod`,
  `Papers.arxiv_2601_06674.isBoolRowTotal_skeletonMatrix`: bridge identifying recurrent classes
  and periods of `reducedKernel` with closed classes and class periods of
  `boolSupport (reducedMatrix p)`, plus row-totality of `skeletonMatrix p`.
* `Papers.arxiv_2601_06674.liftedSkeletonClass`,
  `Papers.arxiv_2601_06674.recurrentClasses_of_skeletonClosedClasses`,
  `Papers.arxiv_2601_06674.isRecurrentOrderClass_liftedSkeletonClass`: unconditional lifting
  $\mathcal{R}_i = \{yz \in A^m : y \in \mathcal{C}_i \text{ and } yz \in \mathcal{A}\}$ of closed
  classes of $\mathbb{M}$ to recurrent classes of $\mathbb{P}$ with equal periods for all $m \ge 1$.
* `Papers.arxiv_2601_06674.IsEssentiallyIrreducibleOrder`,
  `Papers.arxiv_2601_06674.isEssentiallyIrreducibleOrder_iff_existsUnique_isRecurrentOrderClass`,
  `Papers.arxiv_2601_06674.IsIrreducible.isEssentiallyIrreducibleOrder`,
  `Papers.arxiv_2601_06674`.
  `IsEssentiallyIrreducibleOrder.existsUnique_invariant_probabilityMeasure`,
  `Papers.arxiv_2601_06674.isEssentiallyIrreducibleOrder_of_existsUnique_skeletonClosedClass`,
  `Papers.arxiv_2601_06674.isEssentiallyIrreducibleOrder_iff_existsUnique_skeletonClosedClass`,
  `Papers.arxiv_2601_06674.existsUnique_skeletonClosedClass_iff_exists_col_ones`,
  `Papers.arxiv_2601_06674.isEssentiallyIrreducibleOrder_iff_exists_col_pos`: essential
  irreducibility, unique stationary probability measure, equivalence with a unique closed class of
  $\mathbb{M}$, and positive-column criteria on $\mathbb{M}$ and $\mathbb{P}$.
* `Papers.arxiv_2601_06674.skeletonOrder_eq_order_or_eq_one_of_isIrreducible`,
  `Papers.arxiv_2601_06674.skeletonOrder_eq_order_or_eq_one_of_isIrreducible_of_two_le`,
  `Papers.arxiv_2601_06674.skeletonOrder_eq_order_or_eq_one_of_isIrreducible_kernel`,
  `Papers.arxiv_2601_06674.skeletonOrder_eq_order_or_eq_one_of_isIrreducible_kernel_of_two_le`,
  `Papers.arxiv_2601_06674.not_isIrreducible_reducedMatrix_of_one_lt_of_lt`,
  `Papers.arxiv_2601_06674.isIrreducible_reducedMatrix_of_forall_pos`,
  `Papers.arxiv_2601_06674.twoCycleOrderOneKernel`,
  `Papers.arxiv_2601_06674.not_forall_pos_of_isIrreducible_of_skeletonOrder_eq_one`,
  `Papers.arxiv_2601_06674.reducibleOrderOneSkeletonKernel`,
  `Papers.arxiv_2601_06674.not_forall_isIrreducible_of_skeletonOrder_eq_one`,
  `Papers.arxiv_2601_06674.not_isIrreducible_reducedMatrix_of_mem_skeleton_lt`,
  `Papers.arxiv_2601_06674`.
  `not_isIrreducible_reducedMatrix_of_skeletonOrder_eq_of_mem_skeleton_lt`,
  `Papers.arxiv_2601_06674.not_isIrreducible_reducedKernel_of_mem_skeleton_lt`: skeleton-order
  dichotomy, boundary witnesses for $m = 1$ and $K = 1$, and structural non-irreducibility criteria
  for reduced higher-order chains and kernels.

## Source correspondence

* `main.tex` Theorem 1 (, lines 125–133):
  `Papers.arxiv_2601_06674.liftedSkeletonClass`,
  `Papers.arxiv_2601_06674.recurrentClasses_of_skeletonClosedClasses`,
  `Papers.arxiv_2601_06674.isRecurrentOrderClass_liftedSkeletonClass`.
* `main.tex` transient-state remarks (line 134; re-exported via
  `Papers.arxiv_2601_06674.TransientWitnesses`):
  `Papers.arxiv_2601_06674.exists_skeletonTransient_empty_and_reducedTransient_nonempty`,
  `Papers.arxiv_2601_06674`.
  `exists_skeletonTransient_single_class_and_multiple_reducedTransient_classes`.
* `main.tex` Definition 3 and stationary-measure remark
  (lines 151–154): `Papers.arxiv_2601_06674.IsEssentiallyIrreducibleOrder`,
  `Papers.arxiv_2601_06674.isEssentiallyIrreducibleOrder_iff_existsUnique_isRecurrentOrderClass`,
  `Papers.arxiv_2601_06674.IsIrreducible.isEssentiallyIrreducibleOrder`,
  `Papers.arxiv_2601_06674`.
  `IsEssentiallyIrreducibleOrder.existsUnique_invariant_probabilityMeasure`.
* `main.tex` Corollary 1 (lines 156–158):
  `Papers.arxiv_2601_06674.isEssentiallyIrreducibleOrder_of_existsUnique_skeletonClosedClass`,
  `Papers.arxiv_2601_06674.isEssentiallyIrreducibleOrder_iff_existsUnique_skeletonClosedClass`.
* `main.tex` Proposition 1 (, lines 175–182):
  `Papers.arxiv_2601_06674.existsUnique_skeletonClosedClass_iff_exists_col_ones`.
* `main.tex` Proposition 2 (, lines 189–207):
  `Papers.arxiv_2601_06674.skeletonOrder_eq_order_or_eq_one_of_isIrreducible`,
  `Papers.arxiv_2601_06674.skeletonOrder_eq_order_or_eq_one_of_isIrreducible_of_two_le`,
  `Papers.arxiv_2601_06674.skeletonOrder_eq_order_or_eq_one_of_isIrreducible_kernel`,
  `Papers.arxiv_2601_06674.skeletonOrder_eq_order_or_eq_one_of_isIrreducible_kernel_of_two_le`,
  `Papers.arxiv_2601_06674.not_isIrreducible_reducedMatrix_of_one_lt_of_lt`,
  `Papers.arxiv_2601_06674.isIrreducible_reducedMatrix_of_forall_pos`,
  `Papers.arxiv_2601_06674.not_forall_pos_of_isIrreducible_of_skeletonOrder_eq_one`,
  `Papers.arxiv_2601_06674.not_forall_isIrreducible_of_skeletonOrder_eq_one`.
* `main.tex` Proposition 3 (, lines 209–215):
  `Papers.arxiv_2601_06674.not_isIrreducible_reducedMatrix_of_mem_skeleton_lt`,
  `Papers.arxiv_2601_06674`.
  `not_isIrreducible_reducedMatrix_of_skeletonOrder_eq_of_mem_skeleton_lt`,
  `Papers.arxiv_2601_06674.not_isIrreducible_reducedKernel_of_mem_skeleton_lt`.
* `main.tex` Proposition 4 (, lines 402–405):
  `Papers.arxiv_2601_06674.isEssentiallyIrreducibleOrder_iff_exists_col_pos`.
-/

public section

namespace Papers.arxiv_2601_06674

open Filter MeasureTheory
open scoped ENNReal NNReal Matrix Papers.arxiv_2601_06674

/-! ### Kernel and Recurrent-Class Bridge -/

section KernelBridge

/-- For any $m$-th order Markov transition kernel `p`, its canonical Markov kernel
`reducedKernel p hp` on $A^m$ coincides with `rowStochasticToKernel` applied to
`reducedMatrix p`. -/
theorem reducedKernel_eq_rowStochasticToKernel {A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {m : ℕ}
    {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p) :
    reducedKernel p hp =
      rowStochasticToKernel (reducedMatrix p) (reducedMatrix_mem_rowStochastic hp) := by
  ext x : 1
  apply Measure.ext_iff_singleton.mpr
  intro y
  rw [reducedKernel_apply_singleton, rowStochasticToKernel_apply_singleton]

/-- A subset `R` of $A^m$ is a recurrent communicating class of the reduced $m$-th order Markov
chain if `R` is the communicating class of a state that is recurrent under `reducedKernel p hp`. -/
def IsRecurrentOrderClass {A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {m : ℕ}
    (p : (Fin m → A) → A → ℝ) (hp : IsOrderMarkovKernel p) (R : Set (Fin m → A)) : Prop :=
  ∃ x : Fin m → A,
    R = (reducedKernel p hp).communicatingClass x ∧ (reducedKernel p hp).IsRecurrent x

/-- Unfolding characterization of `Papers.arxiv_2601_06674.IsRecurrentOrderClass`. -/
theorem isRecurrentOrderClass_def {A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {m : ℕ}
    (p : (Fin m → A) → A → ℝ) (hp : IsOrderMarkovKernel p) (R : Set (Fin m → A)) :
    IsRecurrentOrderClass p hp R ↔
      ∃ x : Fin m → A,
        R = (reducedKernel p hp).communicatingClass x ∧ (reducedKernel p hp).IsRecurrent x :=
  Iff.rfl

/-- Recurrent communicating classes of `reducedKernel p hp` coincide with closed communicating
classes of `boolSupport (reducedMatrix p)`. -/
theorem isRecurrentOrderClass_iff_isBoolClosedClass {A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {m : ℕ}
    {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p) {R : Set (Fin m → A)} :
    IsRecurrentOrderClass p hp R ↔ IsBoolClosedClass (boolSupport (reducedMatrix p)) R := by
  let hP := reducedMatrix_mem_rowStochastic hp
  simp only [isRecurrentOrderClass_def, reducedKernel_eq_rowStochasticToKernel hp]
  constructor
  · rintro ⟨x, rfl, hrec⟩
    rw [rowStochasticToKernel_communicatingClass_eq (reducedMatrix p) hP x]
    exact (rowStochasticToKernel_isRecurrent_iff (reducedMatrix p) hP x).mp hrec
  · intro hR
    obtain ⟨⟨x, rfl⟩, -⟩ := (isBoolClosedClass_def (boolSupport (reducedMatrix p)) R).mp hR
    exact ⟨x, (rowStochasticToKernel_communicatingClass_eq (reducedMatrix p) hP x).symm,
      (rowStochasticToKernel_isRecurrent_iff (reducedMatrix p) hP x).mpr hR⟩

/-- Every state `x` belonging to a closed communicating class `R` of `boolSupport (reducedMatrix p)`
has `reducedKernel` period equal to the Boolean class period of `R`. -/
theorem period_reducedKernel_eq_boolClassPeriod {A : Type*} [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {m : ℕ}
    {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p)
    {R : Set (Fin m → A)} {x : Fin m → A}
    (hx : x ∈ R) (hR : IsBoolClosedClass (boolSupport (reducedMatrix p)) R) :
    (reducedKernel p hp).period x = boolClassPeriod (boolSupport (reducedMatrix p)) R := by
  rw [reducedKernel_eq_rowStochasticToKernel hp,
    rowStochasticToKernel_period_eq (reducedMatrix p) (reducedMatrix_mem_rowStochastic hp) x,
    hR.boolClassPeriod_eq_boolStatePeriod hx]

/-- Over a finite nonempty alphabet, the Boolean skeleton matrix `skeletonMatrix p` of any $m$-th
order Markov kernel `p` ($m \ge 1$) is row-total. -/
theorem isBoolRowTotal_skeletonMatrix {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    {m : ℕ} (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p) :
    IsBoolRowTotal (skeletonMatrix p) := by
  rw [isBoolRowTotal_def]
  intro u
  obtain ⟨a, ha⟩ := skeletonMatrix_exists_eq_one hm hp u
  exact ⟨shiftAppend u a, ha⟩

end KernelBridge

/-! ### Lifted Skeleton Classes and Classification of Recurrent Classes -/

private lemma windowWord_shiftAppend_lt {A : Type*} {m K : ℕ} (hK : K ≤ m) (x : Fin m → A) (a : A)
    {t : ℕ} (ht : t < m - K) :
    windowWord hK (shiftAppend x a) ⟨t, by omega⟩ = windowWord hK x ⟨t + 1, by omega⟩ := by
  funext j
  rw [windowWord_apply, windowWord_apply,
    shiftAppend_apply_lt x a ⟨t + j.1, by omega⟩ (by dsimp; omega)]
  exact congrArg x (Fin.ext (by dsimp; omega))

section LiftedSkeletonClass

variable {A : Type*} [Fintype A] [DecidableEq A] {m : ℕ}

/-- Subset $\mathcal{R}(C) = \{yz \in A^m : y \in C \text{ and } yz \in \mathcal{A}\}$ obtained by
extending length-$K$ prefixes in `C` to admissible $m$-words in `admissibleWords p`. -/
noncomputable def liftedSkeletonClass (p : (Fin m → A) → A → ℝ)
    (C : Set (Fin (skeletonOrder p) → A)) : Set (Fin m → A) :=
  {x : Fin m → A |
    (∃ a ∈ C, ∃ b : Fin (m - skeletonOrder p) → A,
      joinPrefix (skeletonOrder_le_order p) a b = x) ∧
    x ∈ admissibleWords p}

/-- Unfolding equation for `Papers.arxiv_2601_06674.liftedSkeletonClass`. -/
theorem liftedSkeletonClass_def (p : (Fin m → A) → A → ℝ)
    (C : Set (Fin (skeletonOrder p) → A)) :
    liftedSkeletonClass p C =
      {x : Fin m → A |
        (∃ a ∈ C, ∃ b : Fin (m - skeletonOrder p) → A,
          joinPrefix (skeletonOrder_le_order p) a b = x) ∧
        x ∈ admissibleWords p} := by
  unfold liftedSkeletonClass
  rfl

/-- An $m$-word `x` belongs to `liftedSkeletonClass p C` if and only if its length-$K$ prefix
belongs to `C` and `x` belongs to `admissibleWords p`. -/
@[simp]
theorem mem_liftedSkeletonClass_iff {p : (Fin m → A) → A → ℝ}
    {C : Set (Fin (skeletonOrder p) → A)} {x : Fin m → A} :
    x ∈ liftedSkeletonClass p C ↔
      prefixWord (skeletonOrder_le_order p) x ∈ C ∧ x ∈ admissibleWords p := by
  rw [liftedSkeletonClass_def, Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨hpref, hxA⟩ ↦ ⟨⟨prefixWord (skeletonOrder_le_order p) x, hpref,
    suffixWord (Nat.sub_le m (skeletonOrder p)) x,
    joinPrefix_prefixWord_suffixWord (skeletonOrder_le_order p) x⟩, hxA⟩⟩
  rintro ⟨⟨a, haC, b, rfl⟩, hxA⟩
  rw [prefixWord_joinPrefix]
  exact ⟨haC, hxA⟩

private lemma exists_joinPrefix_mem_admissibleWords [Nonempty A] (hm : 1 ≤ m)
    {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p)
    (u : Fin (skeletonOrder p) → A) :
    ∃ b : Fin (m - skeletonOrder p) → A,
      joinPrefix (skeletonOrder_le_order p) u b ∈ admissibleWords p := by
  classical
  let K := skeletonOrder p
  let hKle : K ≤ m := skeletonOrder_le_order p
  let nextSym : (Fin K → A) → A :=
    fun w ↦ Classical.choose (skeletonMatrix_exists_eq_one hm hp w)
  have hnext : ∀ w : Fin K → A, skeletonMatrix p w (shiftAppend w (nextSym w)) = 1 :=
    fun w ↦ Classical.choose_spec (skeletonMatrix_exists_eq_one hm hp w)
  let seqW : ℕ → (Fin K → A) := fun t ↦ Nat.rec u (fun _ w ↦ shiftAppend w (nextSym w)) t
  let b : Fin (m - K) → A := fun s ↦ nextSym (seqW s.1)
  let x : Fin m → A := joinPrefix hKle u b
  have hwin : ∀ (t : ℕ) (ht : t ≤ m - K), windowWord hKle x ⟨t, by omega⟩ = seqW t := by
    intro t
    induction t with
    | zero =>
      intro _
      change windowWord hKle x 0 = u
      rw [windowWord_zero, prefixWord_joinPrefix]
    | succ t ih =>
      intro ht
      have hlt : t < m - K := by omega
      have hcoord : x ⟨K + t, by omega⟩ = nextSym (seqW t) := by
        have hsuf := congrFun (suffixWord_sub_joinPrefix hKle u b) ⟨t, hlt⟩
        rw [suffixWord_apply] at hsuf
        have hidx : (⟨m - (m - K) + t, by omega⟩ : Fin m) = ⟨K + t, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simpa only [hidx] using hsuf
      rw [windowWord_succ hKle x ⟨t, hlt⟩, ih (by omega), hcoord]
  refine ⟨b, mem_admissibleWords_iff.mpr fun t ↦ ?_⟩
  rw [hwin t.1 (by omega), hwin (t.1 + 1) (by omega)]
  exact hnext (seqW t.1)

private lemma liftedSkeletonClass_injective [Nonempty A] (hm : 1 ≤ m)
    {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p) :
    Function.Injective (liftedSkeletonClass p) := by
  have himg : ∀ C : Set (Fin (skeletonOrder p) → A),
      prefixWord (skeletonOrder_le_order p) '' liftedSkeletonClass p C = C := by
    intro C
    ext u
    simp only [Set.mem_image, mem_liftedSkeletonClass_iff]
    refine ⟨by rintro ⟨x, ⟨hxC, -⟩, rfl⟩; exact hxC, fun hu ↦ ?_⟩
    obtain ⟨b, hb⟩ := exists_joinPrefix_mem_admissibleWords hm hp u
    exact ⟨joinPrefix (skeletonOrder_le_order p) u b,
      ⟨by simpa only [prefixWord_joinPrefix] using hu, hb⟩,
      prefixWord_joinPrefix (skeletonOrder_le_order p) u b⟩
  intro C₁ C₂ hEq
  rw [← himg C₁, ← himg C₂, hEq]

private lemma disjoint_liftedSkeletonClass {p : (Fin m → A) → A → ℝ}
    {C₁ C₂ : Set (Fin (skeletonOrder p) → A)} (hdisj : Disjoint C₁ C₂) :
    Disjoint (liftedSkeletonClass p C₁) (liftedSkeletonClass p C₂) :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    Set.disjoint_left.mp hdisj (mem_liftedSkeletonClass_iff.mp hx₁).1
      (mem_liftedSkeletonClass_iff.mp hx₂).1

private lemma suffixWord_mem_of_mem_liftedSkeletonClass {p : (Fin m → A) → A → ℝ}
    {C : Set (Fin (skeletonOrder p) → A)} (hC : IsBoolClosedClass (skeletonMatrix p) C)
    {x : Fin m → A} (hx : x ∈ liftedSkeletonClass p C) :
    suffixWord (skeletonOrder_le_order p) x ∈ C := by
  obtain ⟨hx_pref, hx_adm⟩ := mem_liftedSkeletonClass_iff.mp hx
  exact hC.mem_of_boolReaches hx_pref ((boolReaches_iff _ _ _).mpr
    ⟨m - skeletonOrder p, skeletonMatrix_pow_prefix_suffix_of_mem_admissibleWords hx_adm⟩)

private lemma isBoolClosedClass_liftedSkeletonClass [Nonempty A] (hm : 1 ≤ m)
    {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p)
    {C : Set (Fin (skeletonOrder p) → A)} (hC : IsBoolClosedClass (skeletonMatrix p) C) :
    IsBoolClosedClass (boolSupport (reducedMatrix p)) (liftedSkeletonClass p C) := by
  let K := skeletonOrder p
  let hKle : K ≤ m := skeletonOrder_le_order p
  have hclosed : IsBoolClosedSet (boolSupport (reducedMatrix p)) (liftedSkeletonClass p C) := by
    rw [isBoolClosedSet_iff_one_step]
    intro x hx y hy
    by_contra hne
    have hone := (boolSupport_eq_one_iff _ _ _).mp (BoolSemifield.ne_zero_iff_eq_one.mp hne)
    obtain ⟨⟨a, rfl⟩, hM_step⟩ :=
      (reducedMatrix_pos_iff_skeletonMatrix_eq_one hm hp.nonneg x y).mp hone
    obtain ⟨hx_pref, hx_adm⟩ := mem_liftedSkeletonClass_iff.mp hx
    have hx_suf : suffixWord hKle x ∈ C := suffixWord_mem_of_mem_liftedSkeletonClass hC hx
    have hy_suf : suffixWord hKle (shiftAppend x a) ∈ C :=
      hC.mem_of_boolReaches hx_suf (boolReaches_of_eq_one hM_step)
    have hx_win := mem_admissibleWords_iff.mp hx_adm
    refine hy (mem_liftedSkeletonClass_iff.mpr ⟨?_, ?_⟩)
    · rcases eq_or_lt_of_le hKle with hKm | hKlt
      · have hzero_eq_last : (0 : Fin (m - K + 1)) = ⟨m - K, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [← windowWord_zero hKle (shiftAppend x a), hzero_eq_last, windowWord_last]
        exact hy_suf
      · have h0 : 0 < m - K := by omega
        have h0_eq : (⟨(⟨0, h0⟩ : Fin (m - K)).1, by omega⟩ : Fin (m - K + 1)) = 0 := rfl
        have hstep0 :
            skeletonMatrix p (prefixWord hKle x) (windowWord hKle x ⟨1, by omega⟩) = 1 :=
          by simpa only [h0_eq, windowWord_zero, Nat.zero_add] using hx_win ⟨0, h0⟩
        have h0_fin : (0 : Fin (m - K + 1)) = ⟨0, by omega⟩ := rfl
        rw [← windowWord_zero hKle (shiftAppend x a), h0_fin, windowWord_shiftAppend_lt hKle x a h0]
        exact hC.mem_of_boolReaches hx_pref (boolReaches_of_eq_one hstep0)
    · refine mem_admissibleWords_iff.mpr fun t ↦ ?_
      rw [windowWord_shiftAppend_lt hKle x a t.2]
      by_cases ht1 : t.1 + 1 < m - K
      · rw [windowWord_shiftAppend_lt hKle x a ht1]
        exact hx_win ⟨t.1 + 1, ht1⟩
      · have hteq : (⟨t.1 + 1, by omega⟩ : Fin (m - K + 1)) = ⟨m - K, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hteq, windowWord_last, windowWord_last]
        exact hM_step
  obtain ⟨u₀, hu₀⟩ := hC.nonempty
  obtain ⟨b₀, hb₀⟩ := exists_joinPrefix_mem_admissibleWords hm hp u₀
  let x₀ := joinPrefix hKle u₀ b₀
  have hx₀ : x₀ ∈ liftedSkeletonClass p C :=
    mem_liftedSkeletonClass_iff.mpr ⟨by simpa only [prefixWord_joinPrefix, x₀] using hu₀, hb₀⟩
  have hreaches : ∀ x ∈ liftedSkeletonClass p C, ∀ y ∈ liftedSkeletonClass p C,
      BoolReaches (boolSupport (reducedMatrix p)) x y := by
    intro x hx y hy
    have hx_suf : suffixWord hKle x ∈ C := suffixWord_mem_of_mem_liftedSkeletonClass hC hx
    obtain ⟨hy_pref, hy_adm⟩ := mem_liftedSkeletonClass_iff.mp hy
    obtain ⟨ℓ, hℓ⟩ :=
      (boolReaches_iff _ _ _).mp ((boolCommunicates_iff _ _ _).mp
        (hC.boolCommunicates_of_mem hx_suf hy_pref)).1
    have hpos := reducedMatrix_pow_pos_of_skeletonMatrix_pow_eq_one hm hp.nonneg ℓ hy_adm hℓ
    exact (boolReaches_iff _ _ _).mpr ⟨ℓ + (m - skeletonOrder p),
      (boolSupport_pow_eq_one_iff (reducedMatrix_nonneg hp.nonneg) _ x y).mpr hpos⟩
  rw [isBoolClosedClass_def]
  refine ⟨⟨x₀, ?_⟩, hclosed⟩
  ext y
  rw [mem_boolCommunicatingClass_iff, boolCommunicates_iff]
  exact ⟨fun hy ↦ ⟨hreaches x₀ hx₀ y hy, hreaches y hy x₀ hx₀⟩,
    fun ⟨hxy, _⟩ ↦ (isBoolClosedSet_iff_forall_reaches _ _).mp hclosed x₀ hx₀ y hxy⟩

private lemma boolClosedClasses_eq_range_liftedSkeletonClass [Nonempty A] (hm : 1 ≤ m)
    {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p)
    {N : ℕ} {C : Fin N → Set (Fin (skeletonOrder p) → A)}
    (hC_closed : ∀ i, IsBoolClosedClass (skeletonMatrix p) (C i))
    (hC_range : Set.range C = boolClosedClasses (skeletonMatrix p)) :
    Set.range (fun i ↦ liftedSkeletonClass p (C i)) =
      boolClosedClasses (boolSupport (reducedMatrix p)) := by
  let hKle := skeletonOrder_le_order p
  ext R
  simp only [Set.mem_range, mem_boolClosedClasses_iff]
  refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ isBoolClosedClass_liftedSkeletonClass hm hp
    (hC_closed i), fun hR ↦ ?_⟩
  obtain ⟨x, hxR⟩ := hR.nonempty
  obtain ⟨C', hC', v, hvC', hreach⟩ :=
    exists_boolReaches_isBoolClosedClass (skeletonMatrix p) (suffixWord hKle x)
  obtain ⟨ℓ, hℓ⟩ := (boolReaches_iff _ _ _).mp hreach
  obtain ⟨b, hb⟩ := exists_joinPrefix_mem_admissibleWords hm hp v
  let y := joinPrefix hKle v b
  have hy_lift : y ∈ liftedSkeletonClass p C' :=
    mem_liftedSkeletonClass_iff.mpr ⟨by simpa only [prefixWord_joinPrefix, y] using hvC', hb⟩
  have hℓ' : (skeletonMatrix p ^ ℓ) (suffixWord hKle x) (prefixWord hKle y) = 1 := by
    simpa only [prefixWord_joinPrefix, y] using hℓ
  have hxy_pos := reducedMatrix_pow_pos_of_skeletonMatrix_pow_eq_one hm hp.nonneg ℓ hb hℓ'
  have hyR : y ∈ R := hR.mem_of_boolReaches hxR ((boolReaches_iff _ _ _).mpr
    ⟨ℓ + (m - skeletonOrder p),
      (boolSupport_pow_eq_one_iff (reducedMatrix_nonneg hp.nonneg) _ x y).mpr hxy_pos⟩)
  have hRC' := isBoolClosedClass_liftedSkeletonClass hm hp hC'
  have hEq : liftedSkeletonClass p C' = R :=
    (hRC'.disjoint_or_eq hR).resolve_left (Set.not_disjoint_iff.mpr ⟨y, hy_lift, hyR⟩)
  have hC'_mem : C' ∈ Set.range C := by
    rw [hC_range, mem_boolClosedClasses_iff]
    exact hC'
  obtain ⟨i, rfl⟩ := hC'_mem
  exact ⟨i, hEq⟩

private lemma boolClassPeriod_eq_liftedSkeletonClass [Nonempty A] (hm : 1 ≤ m)
    {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p)
    {C : Set (Fin (skeletonOrder p) → A)} (hC : IsBoolClosedClass (skeletonMatrix p) C) :
    boolClassPeriod (skeletonMatrix p) C =
      boolClassPeriod (boolSupport (reducedMatrix p)) (liftedSkeletonClass p C) := by
  let hKle := skeletonOrder_le_order p
  have hR := isBoolClosedClass_liftedSkeletonClass hm hp hC
  obtain ⟨x, hxR⟩ := hR.nonempty
  obtain ⟨hx_pref, hx_adm⟩ := mem_liftedSkeletonClass_iff.mp hxR
  let u := suffixWord hKle x
  have huC : u ∈ C := suffixWord_mem_of_mem_liftedSkeletonClass hC hxR
  rw [hC.boolClassPeriod_eq_boolStatePeriod huC, hR.boolClassPeriod_eq_boolStatePeriod hxR]
  apply Nat.dvd_antisymm
  · refine dvd_boolStatePeriod_iff.mpr fun n hn ↦ ?_
    rw [mem_boolReturnLengths_iff,
      boolSupport_pow_eq_one_iff (reducedMatrix_nonneg hp.nonneg)] at hn
    exact boolStatePeriod_dvd_of_mem_boolReturnLengths ((mem_boolReturnLengths_iff _ _ _).mpr
      ⟨hn.1, skeletonMatrix_pow_eq_one_of_reducedMatrix_pow_pos hm hp.nonneg n hn.2⟩)
  · let d := boolStatePeriod (skeletonMatrix p) u
    have hd_pos : 0 < d :=
      boolStatePeriod_pos_of_mem_isBoolClosedClass (isBoolRowTotal_skeletonMatrix hm hp) hC huC
    obtain ⟨r, hr⟩ :=
      (boolReaches_iff _ _ _).mp ((boolCommunicates_iff _ _ _).mp
        (hC.boolCommunicates_of_mem huC hx_pref)).1
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (eventually_mem_boolReturnLengths_of_pos hd_pos)
    have hret_R : ∀ k ≥ N₀, 1 ≤ k →
        k * d + r + (m -
          skeletonOrder p) ∈ boolReturnLengths (boolSupport (reducedMatrix p)) x := by
      intro k hk₀ hk₁
      have hkd := (mem_boolReturnLengths_iff _ _ _).mp (hN₀ k hk₀)
      have hkdr : (skeletonMatrix p ^ (k * d + r)) u (prefixWord hKle x) = 1 :=
        (bool_pow_add_apply_eq_one_iff (skeletonMatrix p) (k * d) r u (prefixWord hKle x)).mpr
          ⟨u, hkd.2, hr⟩
      have hpos := reducedMatrix_pow_pos_of_skeletonMatrix_pow_eq_one hm hp.nonneg (k * d + r)
        hx_adm hkdr
      have hkd_pos : 0 < k * d := Nat.mul_pos hk₁ hd_pos
      exact (mem_boolReturnLengths_iff _ _ _).mpr ⟨by omega,
        (boolSupport_pow_eq_one_iff (reducedMatrix_nonneg hp.nonneg) _ x x).mpr hpos⟩
    have hdvd₁ := boolStatePeriod_dvd_of_mem_boolReturnLengths
      (hret_R (N₀ + 1) (by omega) (by omega))
    have hdvd₂ := boolStatePeriod_dvd_of_mem_boolReturnLengths
      (hret_R (N₀ + 2) (by omega) (by omega))
    have hadd : (N₀ + 2) * d + r + (m - skeletonOrder p) =
        ((N₀ + 1) * d + r + (m - skeletonOrder p)) + d := by ring
    rw [hadd] at hdvd₂
    exact (Nat.dvd_add_right hdvd₁).mp hdvd₂

/-- Classification of recurrent communicating classes and periods via lifted skeleton classes: for
any $m$-th order Markov kernel `p` ($m \ge 1$) over a finite nonempty alphabet, indexing the
`N ≥ 1` closed classes of `skeletonMatrix p` by `C : Fin N → Set (Fin (skeletonOrder p) → A)`
yields `N` pairwise disjoint closed communicating classes `liftedSkeletonClass p (C i)` exhausting
`boolClosedClasses (boolSupport (reducedMatrix p))` with matching class periods. -/
theorem recurrentClasses_of_skeletonClosedClasses [Nonempty A] (hm : 1 ≤ m)
    {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p)
    (N : ℕ) (C : Fin N → Set (Fin (skeletonOrder p) → A))
    (hC_inj : Function.Injective C)
    (hC_closed : ∀ i, IsBoolClosedClass (skeletonMatrix p) (C i))
    (hC_range : Set.range C = boolClosedClasses (skeletonMatrix p)) :
    Function.Injective (fun i ↦ liftedSkeletonClass p (C i)) ∧
      Pairwise (fun i j ↦ Disjoint (liftedSkeletonClass p (C i)) (liftedSkeletonClass p (C j))) ∧
      (∀ i, IsBoolClosedClass (boolSupport (reducedMatrix p)) (liftedSkeletonClass p (C i))) ∧
      Set.range (fun i ↦ liftedSkeletonClass p (C i)) =
        boolClosedClasses (boolSupport (reducedMatrix p)) ∧
      ∀ i, boolClassPeriod (skeletonMatrix p) (C i) =
        boolClassPeriod (boolSupport (reducedMatrix p)) (liftedSkeletonClass p (C i)) := by
  have hinj : Function.Injective (fun i ↦ liftedSkeletonClass p (C i)) :=
    (liftedSkeletonClass_injective hm hp).comp hC_inj
  have hdisj : Pairwise (fun i j ↦
      Disjoint (liftedSkeletonClass p (C i)) (liftedSkeletonClass p (C j))) :=
    fun i j hij ↦ disjoint_liftedSkeletonClass <|
      ((hC_closed i).disjoint_or_eq (hC_closed j)).resolve_right fun hEq ↦ hij (hC_inj hEq)
  exact ⟨hinj, hdisj,
    fun i ↦ isBoolClosedClass_liftedSkeletonClass hm hp (hC_closed i),
    boolClosedClasses_eq_range_liftedSkeletonClass hm hp hC_closed hC_range,
    fun i ↦ boolClassPeriod_eq_liftedSkeletonClass hm hp (hC_closed i)⟩

/-- Markov-kernel formulation of lifted skeleton classification: for any $m$-th order Markov kernel
`p` ($m \ge 1$) over a finite nonempty alphabet, the sets `liftedSkeletonClass p (C i)` form all
recurrent communicating classes of `reducedKernel p hp` and every state
`x ∈ liftedSkeletonClass p (C i)` has kernel period equal to
`boolClassPeriod (skeletonMatrix p) (C i)`. -/
theorem isRecurrentOrderClass_liftedSkeletonClass [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (hm : 1 ≤ m)
    {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p)
    (N : ℕ) (C : Fin N → Set (Fin (skeletonOrder p) → A))
    (hC_inj : Function.Injective C)
    (hC_closed : ∀ i, IsBoolClosedClass (skeletonMatrix p) (C i))
    (hC_range : Set.range C = boolClosedClasses (skeletonMatrix p)) :
    Function.Injective (fun i ↦ liftedSkeletonClass p (C i)) ∧
      Pairwise (fun i j ↦ Disjoint (liftedSkeletonClass p (C i)) (liftedSkeletonClass p (C j))) ∧
      (∀ i, IsRecurrentOrderClass p hp (liftedSkeletonClass p (C i))) ∧
      {R | IsRecurrentOrderClass p hp R} = Set.range (fun i ↦ liftedSkeletonClass p (C i)) ∧
      ∀ i, ∀ x ∈ liftedSkeletonClass p (C i),
        (reducedKernel p hp).period x = boolClassPeriod (skeletonMatrix p) (C i) := by
  obtain ⟨hinj, hdisj, hclosed, hrange, hper⟩ :=
    recurrentClasses_of_skeletonClosedClasses hm hp N C hC_inj hC_closed hC_range
  refine ⟨hinj, hdisj,
    fun i ↦ (isRecurrentOrderClass_iff_isBoolClosedClass hp).mpr (hclosed i), ?_, ?_⟩
  · ext R
    rw [Set.mem_ofPred_eq, isRecurrentOrderClass_iff_isBoolClosedClass hp,
      ← mem_boolClosedClasses_iff, ← hrange]
  · intro i x hx
    rw [period_reducedKernel_eq_boolClassPeriod hp hx (hclosed i), hper i]

end LiftedSkeletonClass

/-! ### Essential Irreducibility, Unique Stationary Distribution, and Skeleton Criteria -/

section EssentialIrreducibility

/-- An $m$-th order Markov kernel `p` on a finite alphabet `A` is essentially irreducible if its
reduced transition matrix `reducedMatrix p` has a unique closed communicating class in
`boolSupport (reducedMatrix p)`. -/
def IsEssentiallyIrreducibleOrder {A : Type*} [Fintype A] [DecidableEq A] {m : ℕ}
    (p : (Fin m → A) → A → ℝ) : Prop :=
  ∃! R : Set (Fin m → A), IsBoolClosedClass (boolSupport (reducedMatrix p)) R

/-- Unfolding characterization of `Papers.arxiv_2601_06674.IsEssentiallyIrreducibleOrder`. -/
theorem isEssentiallyIrreducibleOrder_def {A : Type*} [Fintype A] [DecidableEq A] {m : ℕ}
    (p : (Fin m → A) → A → ℝ) :
    IsEssentiallyIrreducibleOrder p ↔
      ∃! R : Set (Fin m → A), IsBoolClosedClass (boolSupport (reducedMatrix p)) R :=
  Iff.rfl

/-- Essential irreducibility of `p` is equivalent to the existence of a unique recurrent
communicating class for `reducedKernel p hp`. -/
theorem isEssentiallyIrreducibleOrder_iff_existsUnique_isRecurrentOrderClass
    {A : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p) :
    IsEssentiallyIrreducibleOrder p ↔
      ∃! R : Set (Fin m → A), IsRecurrentOrderClass p hp R := by
  rw [isEssentiallyIrreducibleOrder_def]
  exact existsUnique_congr fun _ ↦ (isRecurrentOrderClass_iff_isBoolClosedClass hp).symm

/-- Every $m$-th order Markov kernel over a nonempty alphabet whose reduced matrix is irreducible
is essentially irreducible. -/
theorem IsIrreducible.isEssentiallyIrreducibleOrder {A : Type*} [Fintype A] [DecidableEq A]
    [Nonempty A] {m : ℕ} {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p)
    (hirr : (reducedMatrix p).IsIrreducible) :
    IsEssentiallyIrreducibleOrder p := by
  have hall := (isIrreducible_iff_forall_boolReaches (reducedMatrix_mem_rowStochastic hp)).mp hirr
  let x₀ : Fin m → A := fun _ ↦ Classical.arbitrary A
  have huniv_class : IsBoolClosedClass (boolSupport (reducedMatrix p)) Set.univ := by
    rw [isBoolClosedClass_def]
    refine ⟨⟨x₀, ?_⟩, ?_⟩
    · ext y
      simp only [Set.mem_univ, mem_boolCommunicatingClass_iff, boolCommunicates_iff, true_iff]
      exact ⟨hall x₀ y, hall y x₀⟩
    · rw [isBoolClosedSet_def]
      exact fun _ _ _ _ j hj ↦ absurd (Set.mem_univ j) hj
  rw [isEssentiallyIrreducibleOrder_def]
  refine ⟨Set.univ, huniv_class, fun R hR ↦ ?_⟩
  obtain ⟨y, hy⟩ := hR.nonempty
  exact Set.eq_univ_of_forall fun z ↦ hR.mem_of_boolReaches hy (hall y z)

/-- Every essentially irreducible $m$-th order Markov chain admits a unique invariant probability
measure on $A^m$ under `reducedKernel p hp`. -/
theorem IsEssentiallyIrreducibleOrder.existsUnique_invariant_probabilityMeasure
    {A : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p)
    (h : IsEssentiallyIrreducibleOrder p) :
    ∃! π : Measure (Fin m → A), IsProbabilityMeasure π ∧ (reducedKernel p hp).Invariant π := by
  rw [reducedKernel_eq_rowStochasticToKernel hp]
  exact existsUnique_invariant_probabilityMeasure_of_existsUnique_closedClass
    (reducedMatrix_mem_rowStochastic hp) ((isEssentiallyIrreducibleOrder_def p).mp h)

private lemma existsUnique_mem_range_iff_eq_one {X : Type*} {N : ℕ} (hN : 1 ≤ N)
    {f : Fin N → X} (hf : Function.Injective f) :
    (∃! y : X, y ∈ Set.range f) ↔ N = 1 := by
  constructor
  · rintro ⟨y, -, hy_uniq⟩
    by_contra hne
    have hgt : 1 < N := by omega
    have h01 : f ⟨0, hN⟩ = f ⟨1, hgt⟩ :=
      (hy_uniq (f ⟨0, hN⟩) (Set.mem_range_self _)).trans
        (hy_uniq (f ⟨1, hgt⟩) (Set.mem_range_self _)).symm
    have hidx := congrArg Fin.val (hf h01)
    norm_num at hidx
  · rintro rfl
    refine ⟨f ⟨0, hN⟩, Set.mem_range_self _, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact congrArg f (Fin.ext (by omega))

/-- For any $m$-th order Markov kernel `p` ($m \ge 1$) over a finite nonempty alphabet `A`,
essential irreducibility of `p` is equivalent to `skeletonMatrix p` having a unique closed
communicating class. -/
theorem isEssentiallyIrreducibleOrder_iff_existsUnique_skeletonClosedClass
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {m : ℕ} (hm : 1 ≤ m)
    {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p) :
    IsEssentiallyIrreducibleOrder p ↔
      ∃! C : Set (Fin (skeletonOrder p) → A), IsBoolClosedClass (skeletonMatrix p) C := by
  obtain ⟨N, hN, C, hC_inj, hC_closed, -, hC_range, -, -, -⟩ :=
    bool_partition_closedClasses (skeletonMatrix p)
  obtain ⟨hR_inj, -, -, hR_range, -⟩ :=
    recurrentClasses_of_skeletonClosedClasses hm hp N C hC_inj hC_closed hC_range
  rw [isEssentiallyIrreducibleOrder_def]
  have hR_iff : (∃! S, IsBoolClosedClass (boolSupport (reducedMatrix p)) S) ↔ N = 1 := by
    simp_rw [← mem_boolClosedClasses_iff, ← hR_range]
    exact existsUnique_mem_range_iff_eq_one hN hR_inj
  have hC_iff : (∃! D, IsBoolClosedClass (skeletonMatrix p) D) ↔ N = 1 := by
    simp_rw [← mem_boolClosedClasses_iff, ← hC_range]
    exact existsUnique_mem_range_iff_eq_one hN hC_inj
  exact hR_iff.trans hC_iff.symm

/-- If `skeletonMatrix p` has a unique closed communicating class, then the $m$-th order Markov
kernel `p` ($m \ge 1$) is essentially irreducible. -/
theorem isEssentiallyIrreducibleOrder_of_existsUnique_skeletonClosedClass
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {m : ℕ} (hm : 1 ≤ m)
    {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p)
    (h : ∃! C : Set (Fin (skeletonOrder p) → A), IsBoolClosedClass (skeletonMatrix p) C) :
    IsEssentiallyIrreducibleOrder p :=
  (isEssentiallyIrreducibleOrder_iff_existsUnique_skeletonClosedClass hm hp).mpr h

/-- The skeleton matrix `skeletonMatrix p` ($m \ge 1$) has a unique closed communicating class if
and only if `∑ n ∈ Finset.Icc 1 (Fintype.card A ^ skeletonOrder p), skeletonMatrix p ^ n` has a
column of all `1`s. -/
theorem existsUnique_skeletonClosedClass_iff_exists_col_ones
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {m : ℕ} (hm : 1 ≤ m)
    {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p) :
    (∃! C : Set (Fin (skeletonOrder p) → A), IsBoolClosedClass (skeletonMatrix p) C) ↔
      ∃ v : Fin (skeletonOrder p) → A,
        ∀ u : Fin (skeletonOrder p) → A,
          (∑ n ∈ Finset.Icc 1 (Fintype.card A ^ skeletonOrder p), skeletonMatrix p ^ n) u v =
            1 := by
  rw [existsUnique_isBoolClosedClass_iff_exists_col_ones (isBoolRowTotal_skeletonMatrix hm hp),
    Fintype.card_fun, Fintype.card_fin]

end EssentialIrreducibility

/-! ### Irreducibility Dichotomy and Structural Criteria -/

section IrreducibilityCriteria

/-- If the reduced matrix `reducedMatrix p` of an $m$-th order Markov kernel `p` ($m \ge 1$) over a
finite nonempty alphabet is irreducible, then either `skeletonOrder p = m` or `skeletonOrder p = 1`,
and whenever `skeletonOrder p < m` every transition probability `p x a` is strictly positive. -/
theorem skeletonOrder_eq_order_or_eq_one_of_isIrreducible
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {m : ℕ} (hm : 1 ≤ m)
    {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p)
    (hirr : (reducedMatrix p).IsIrreducible) :
    (skeletonOrder p = m ∨ skeletonOrder p = 1) ∧
      (skeletonOrder p < m → ∀ x : Fin m → A, ∀ a : A, 0 < p x a) := by
  have hPnn := reducedMatrix_nonneg hp.nonneg
  have hex_pow := (Matrix.isIrreducible_iff_exists_pow_pos hPnn).mp hirr
  have hpos_of_lt : skeletonOrder p < m → ∀ x : Fin m → A, ∀ a : A, 0 < p x a := by
    intro hKlt x a
    let K := skeletonOrder p
    let hKle : K ≤ m := skeletonOrder_le_order p
    let a₀ : A := Classical.arbitrary A
    let u := suffixWord hKle x
    let b : Fin (m - K) → A := fun s ↦ if s.1 = 0 then a else a₀
    let y := joinPrefix hKle u b
    obtain ⟨n, hn_pos, hyy_pos⟩ := hex_pow y y
    have hpow_mul : ∀ k : ℕ, 1 ≤ k → 0 < (reducedMatrix p ^ (k * n)) y y := by
      intro k
      induction k with
      | zero => intro hk; exact absurd hk (by omega)
      | succ k ih =>
        intro _
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · simpa only [Nat.zero_add, one_mul] using hyy_pos
        · rw [Nat.succ_mul, pow_add, Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg
            (fun z _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hPnn (k * n) y z)
              (Matrix.pow_apply_nonneg hPnn n z y))]
          exact ⟨y, Finset.mem_univ y, mul_pos (ih hk_pos) hyy_pos⟩
    have hmn_ge : m - K ≤ m * n :=
      (Nat.sub_le m K).trans (Nat.le_mul_of_pos_right m hn_pos)
    have hy_adm : y ∈ admissibleWords p :=
      mem_admissibleWords_of_reducedMatrix_pow_pos hm hp.nonneg hmn_ge (hpow_mul m hm)
    have h0_lt : 0 < m - K := by omega
    have hstep := (mem_admissibleWords_iff.mp hy_adm) ⟨0, h0_lt⟩
    have hw0 : windowWord hKle y ⟨0, by omega⟩ = u := by
      change windowWord hKle y 0 = u
      rw [windowWord_zero, prefixWord_joinPrefix]
    have hyK : y ⟨K + 0, by omega⟩ = a := by
      have hsuf := congrFun (suffixWord_sub_joinPrefix hKle u b) ⟨0, h0_lt⟩
      rw [suffixWord_apply] at hsuf
      have hidx : (⟨m - (m - K) + 0, by omega⟩ : Fin m) = ⟨K + 0, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simpa only [hidx, b, ↓reduceIte] using hsuf
    have hw1 : windowWord hKle y ⟨1, by omega⟩ = shiftAppend u a := by
      rw [windowWord_succ hKle y ⟨0, h0_lt⟩, hw0, hyK]
    rw [hw0, hw1, skeletonMatrix_shiftAppend_eq_one_iff hm] at hstep
    have hx_pos := hstep (prefixWord (Nat.sub_le m K) x)
    rwa [joinSuffix_prefixWord_suffixWord] at hx_pos
  refine ⟨?_, hpos_of_lt⟩
  rcases eq_or_lt_of_le (skeletonOrder_le_order p) with hKm | hKlt
  · exact Or.inl hKm
  · exact Or.inr (skeletonOrder_eq_one_of_forall_pos hm (hpos_of_lt hKlt))

/-- For higher-order Markov kernels ($m \ge 2$), if `reducedMatrix p` is irreducible, then either
`skeletonOrder p = m` or `skeletonOrder p = 1`, and in the case `skeletonOrder p = 1` every
transition probability `p x a` is strictly positive. -/
theorem skeletonOrder_eq_order_or_eq_one_of_isIrreducible_of_two_le
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {m : ℕ} (hm : 2 ≤ m)
    {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p)
    (hirr : (reducedMatrix p).IsIrreducible) :
    (skeletonOrder p = m ∨ skeletonOrder p = 1) ∧
      (skeletonOrder p = 1 → ∀ x : Fin m → A, ∀ a : A, 0 < p x a) := by
  obtain ⟨hcases, hpos⟩ :=
    skeletonOrder_eq_order_or_eq_one_of_isIrreducible (by omega : 1 ≤ m) hp hirr
  exact ⟨hcases, fun hK1 ↦ hpos (by omega)⟩

/-- Canonical Markov-kernel formulation of Proposition 2 for $m \ge 1$: if `reducedKernel p hp` is
irreducible with respect to `Measure.count`, then either `skeletonOrder p = m` or
`skeletonOrder p = 1`, and whenever `skeletonOrder p < m` every transition probability `p x a` is
strictly positive. -/
theorem skeletonOrder_eq_order_or_eq_one_of_isIrreducible_kernel
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {m : ℕ} (hm : 1 ≤ m)
    {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p)
    (hirr : ProbabilityTheory.Kernel.IsIrreducible Measure.count (reducedKernel p hp)) :
    (skeletonOrder p = m ∨ skeletonOrder p = 1) ∧
      (skeletonOrder p < m → ∀ x : Fin m → A, ∀ a : A, 0 < p x a) := by
  rw [reducedKernel_eq_rowStochasticToKernel hp,
    rowStochasticToKernel_isIrreducible_iff (reducedMatrix p) (reducedMatrix_mem_rowStochastic hp)]
    at hirr
  exact skeletonOrder_eq_order_or_eq_one_of_isIrreducible hm hp hirr

/-- Canonical Markov-kernel formulation of Proposition 2 for $m \ge 2$: if `reducedKernel p hp` is
irreducible with respect to `Measure.count`, then either `skeletonOrder p = m` or
`skeletonOrder p = 1`, and in the case `skeletonOrder p = 1` every transition probability `p x a`
is strictly positive. -/
theorem skeletonOrder_eq_order_or_eq_one_of_isIrreducible_kernel_of_two_le
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {m : ℕ} (hm : 2 ≤ m)
    {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p)
    (hirr : ProbabilityTheory.Kernel.IsIrreducible Measure.count (reducedKernel p hp)) :
    (skeletonOrder p = m ∨ skeletonOrder p = 1) ∧
      (skeletonOrder p = 1 → ∀ x : Fin m → A, ∀ a : A, 0 < p x a) := by
  rw [reducedKernel_eq_rowStochasticToKernel hp,
    rowStochasticToKernel_isIrreducible_iff (reducedMatrix p) (reducedMatrix_mem_rowStochastic hp)]
    at hirr
  exact skeletonOrder_eq_order_or_eq_one_of_isIrreducible_of_two_le hm hp hirr

/-- Contrapositive irreducibility test: if `1 < skeletonOrder p` and `skeletonOrder p < m`, then
`reducedMatrix p` is not irreducible. -/
theorem not_isIrreducible_reducedMatrix_of_one_lt_of_lt
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {m : ℕ} (hm : 1 ≤ m)
    {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p)
    (hgt : 1 < skeletonOrder p) (hlt : skeletonOrder p < m) :
    ¬ (reducedMatrix p).IsIrreducible := by
  intro hirr
  rcases (skeletonOrder_eq_order_or_eq_one_of_isIrreducible hm hp hirr).1 with hKm | hK1 <;> omega

private lemma reducedMatrix_pow_order_pos_of_forall_coord_pos {A : Type*} [Fintype A]
    [DecidableEq A] {m : ℕ} (hm : 1 ≤ m)
    {p : (Fin m → A) → A → ℝ} (hnn : ∀ x a, 0 ≤ p x a)
    (x y : Fin m → A) (hy : ∀ j : Fin m, ∀ z : Fin m → A, 0 < p z (y j)) :
    0 < (reducedMatrix p ^ m) x y := by
  let zStep : ∀ t : ℕ, t ≤ m → (Fin m → A) :=
    fun t _ j ↦ if hj : j.1 + t < m then x ⟨j.1 + t, hj⟩ else y ⟨j.1 + t - m, by omega⟩
  have hz0 : zStep 0 (Nat.zero_le m) = x := by funext j; simp [zStep, j.2]
  have hzm : zStep m le_rfl = y := by
    funext j
    have hnot : ¬ j.1 + m < m := by omega
    simp only [zStep, hnot, ↓reduceDIte]
    exact congrArg y (Fin.ext (by dsimp; omega))
  have hz_shift : ∀ (t : ℕ) (ht : t < m),
      zStep (t + 1) (by omega) = shiftAppend (zStep t (by omega)) (y ⟨t, ht⟩) := by
    intro t ht
    funext j
    by_cases hj1 : j.1 + 1 < m
    · rw [shiftAppend_apply_lt _ _ j hj1]
      dsimp only [zStep]
      by_cases hjt : j.1 + (t + 1) < m
      · have hj1t : (⟨j.1 + 1, hj1⟩ : Fin m).1 + t < m := by dsimp; omega
        rw [dite_eq_left_of_eq_true (eq_true hjt), dite_eq_left_of_eq_true (eq_true hj1t)]
        exact congrArg x (Fin.ext (by dsimp; omega))
      · have hj1t : ¬ (⟨j.1 + 1, hj1⟩ : Fin m).1 + t < m := by dsimp; omega
        rw [dite_eq_right_of_eq_false (eq_false hjt), dite_eq_right_of_eq_false (eq_false hj1t)]
        exact congrArg y (Fin.ext (by dsimp; omega))
    · have hj_last : j = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hj_last, shiftAppend_apply_last hm]
      have hnot : ¬ (⟨m - 1, by omega⟩ : Fin m).1 + (t + 1) < m := by dsimp; omega
      dsimp only [zStep]
      rw [dite_eq_right_of_eq_false (eq_false hnot)]
      exact congrArg y (Fin.ext (by dsimp; omega))
  have hPnn := reducedMatrix_nonneg hnn
  have hchain : ∀ (s : ℕ) (hs : s ≤ m), 0 < (reducedMatrix p ^ s) x (zStep s hs) := by
    intro s
    induction s with
    | zero => intro hs; rw [hz0]; simp
    | succ s ih =>
      intro hs
      have hs_lt : s < m := by omega
      have hstep_pos : 0 < reducedMatrix p (zStep s (by omega)) (zStep (s + 1) hs) := by
        rw [hz_shift s hs_lt, reducedMatrix_shiftAppend hm]
        exact hy ⟨s, hs_lt⟩ _
      rw [pow_succ, Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg
        (fun w _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hPnn s x w)
          (hPnn w (zStep (s + 1) hs)))]
      exact ⟨zStep s (by omega), Finset.mem_univ _, mul_pos (ih (by omega)) hstep_pos⟩
  simpa only [hzm] using hchain m le_rfl

/-- If every one-step transition probability `p x a` is strictly positive, then `reducedMatrix p`
is irreducible. -/
theorem isIrreducible_reducedMatrix_of_forall_pos
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {m : ℕ}
    {p : (Fin m → A) → A → ℝ} (hpos : ∀ x : Fin m → A, ∀ a : A, 0 < p x a) :
    (reducedMatrix p).IsIrreducible := by
  have hnn : ∀ x a, 0 ≤ p x a := fun x a ↦ (hpos x a).le
  have hPnn := reducedMatrix_nonneg hnn
  apply Matrix.IsPrimitive.isIrreducible
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨hPnn, 1, Nat.one_pos, fun x y ↦ ?_⟩
    have hxy : x = y := funext fun j ↦ Fin.elim0 j
    subst hxy
    rw [pow_one, reducedMatrix_def, Finset.sum_pos_iff_of_nonneg]
    · let a₀ : A := Classical.arbitrary A
      have hsh : shiftAppend x a₀ = x := funext fun j ↦ Fin.elim0 j
      exact ⟨a₀, Finset.mem_univ a₀, by simp only [hsh, ↓reduceIte]; exact hpos x a₀⟩
    · intro a _
      split_ifs
      · exact hnn x a
      · exact le_rfl
  · exact ⟨hPnn, m, hm, fun x y ↦
      reducedMatrix_pow_order_pos_of_forall_coord_pos hm hnn x y fun j z ↦ hpos z (y j)⟩

/-- First-order ($m = 1$) deterministic 2-cycle Markov kernel on `Fin 2`, witnessing that an
irreducible chain with $m = K = 1$ need not satisfy $p(x, a) > 0$ for all $x$ and $a$. -/
def twoCycleOrderOneKernel (x : Fin 1 → Fin 2) (a : Fin 2) : ℝ :=
  if x 0 = a then 0 else 1

/-- Unfolding equation for `Papers.arxiv_2601_06674.twoCycleOrderOneKernel`. -/
theorem twoCycleOrderOneKernel_def (x : Fin 1 → Fin 2) (a : Fin 2) :
    twoCycleOrderOneKernel x a = if x 0 = a then 0 else 1 := by
  unfold twoCycleOrderOneKernel
  rfl

/-- `twoCycleOrderOneKernel` is a valid first-order Markov transition kernel on `Fin 2`. -/
theorem isOrderMarkovKernel_twoCycleOrderOneKernel :
    IsOrderMarkovKernel twoCycleOrderOneKernel := by
  rw [isOrderMarkovKernel_def]
  refine ⟨fun x a ↦ ?_, fun x ↦ ?_⟩
  · rw [twoCycleOrderOneKernel_def]
    split_ifs <;> norm_num
  · rw [Fin.sum_univ_two, twoCycleOrderOneKernel_def, twoCycleOrderOneKernel_def]
    rcases Fin.exists_fin_two.mp ⟨x 0, rfl⟩ with h | h <;> simp [h]

/-- The reduced transition matrix of `twoCycleOrderOneKernel` is irreducible. -/
theorem isIrreducible_reducedMatrix_twoCycleOrderOneKernel :
    (reducedMatrix twoCycleOrderOneKernel).IsIrreducible := by
  rw [isIrreducible_iff_forall_boolReaches
    (reducedMatrix_mem_rowStochastic isOrderMarkovKernel_twoCycleOrderOneKernel)]
  let e0 : Fin 1 → Fin 2 := fun _ ↦ 0
  let e1 : Fin 1 → Fin 2 := fun _ ↦ 1
  have h01 : BoolReaches (boolSupport (reducedMatrix twoCycleOrderOneKernel)) e0 e1 := by
    refine boolReaches_of_eq_one ((boolSupport_eq_one_iff _ _ _).mpr ?_)
    have hsh : shiftAppend e0 (1 : Fin 2) = e1 := by
      funext j
      fin_cases j
      exact shiftAppend_apply_last (le_rfl : 1 ≤ 1) e0 1
    rw [← hsh, reducedMatrix_shiftAppend (le_rfl : 1 ≤ 1), twoCycleOrderOneKernel_def]
    norm_num [e0]
  have h10 : BoolReaches (boolSupport (reducedMatrix twoCycleOrderOneKernel)) e1 e0 := by
    refine boolReaches_of_eq_one ((boolSupport_eq_one_iff _ _ _).mpr ?_)
    have hsh : shiftAppend e1 (0 : Fin 2) = e0 := by
      funext j
      fin_cases j
      exact shiftAppend_apply_last (le_rfl : 1 ≤ 1) e1 0
    rw [← hsh, reducedMatrix_shiftAppend (le_rfl : 1 ≤ 1), twoCycleOrderOneKernel_def]
    norm_num [e1]
  have hcases : ∀ x : Fin 1 → Fin 2, x = e0 ∨ x = e1 := fun x ↦ by
    rcases Fin.exists_fin_two.mp ⟨x 0, rfl⟩ with h | h
    · left; funext j; fin_cases j; exact h
    · right; funext j; fin_cases j; exact h
  intro x y
  rcases hcases x with rfl | rfl <;> rcases hcases y with rfl | rfl
  · exact BoolReaches.refl _
  · exact h01
  · exact h10
  · exact BoolReaches.refl _

/-- `twoCycleOrderOneKernel` has skeleton order `1`. -/
theorem skeletonOrder_twoCycleOrderOneKernel :
    skeletonOrder twoCycleOrderOneKernel = 1 := by
  have h1 := one_le_skeletonOrder (le_rfl : 1 ≤ 1) twoCycleOrderOneKernel
  have h2 := skeletonOrder_le_order twoCycleOrderOneKernel
  omega

/-- At the boundary order $m = 1$, irreducibility and `skeletonOrder p = 1` do not imply strict
positivity of all transition probabilities `p x a`. -/
theorem not_forall_pos_of_isIrreducible_of_skeletonOrder_eq_one :
    ¬ ∀ {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {m : ℕ}
        {p : (Fin m → A) → A → ℝ},
        1 ≤ m → IsOrderMarkovKernel p → (reducedMatrix p).IsIrreducible →
          skeletonOrder p = 1 → ∀ x a, 0 < p x a := by
  intro hall
  have hpos := hall (le_rfl : 1 ≤ 1) isOrderMarkovKernel_twoCycleOrderOneKernel
    isIrreducible_reducedMatrix_twoCycleOrderOneKernel skeletonOrder_twoCycleOrderOneKernel
    (fun _ ↦ (0 : Fin 2)) (0 : Fin 2)
  rw [twoCycleOrderOneKernel_def] at hpos
  simp at hpos

/-- Second-order ($m = 2$) Markov kernel on `Fin 2` deterministically repeating the last symbol
`x 1`, witnessing a reducible higher-order chain with skeleton order $K = 1$. -/
def reducibleOrderOneSkeletonKernel (x : Fin 2 → Fin 2) (a : Fin 2) : ℝ :=
  if a = x 1 then 1 else 0

/-- Unfolding equation for `Papers.arxiv_2601_06674.reducibleOrderOneSkeletonKernel`. -/
theorem reducibleOrderOneSkeletonKernel_def (x : Fin 2 → Fin 2) (a : Fin 2) :
    reducibleOrderOneSkeletonKernel x a = if a = x 1 then 1 else 0 := by
  unfold reducibleOrderOneSkeletonKernel
  rfl

/-- `reducibleOrderOneSkeletonKernel` is a valid second-order Markov transition kernel on
`Fin 2`. -/
theorem isOrderMarkovKernel_reducibleOrderOneSkeletonKernel :
    IsOrderMarkovKernel reducibleOrderOneSkeletonKernel := by
  rw [isOrderMarkovKernel_def]
  refine ⟨fun x a ↦ ?_, fun x ↦ ?_⟩
  · rw [reducibleOrderOneSkeletonKernel_def]
    split_ifs <;> norm_num
  · rw [Fin.sum_univ_two, reducibleOrderOneSkeletonKernel_def, reducibleOrderOneSkeletonKernel_def]
    rcases Fin.exists_fin_two.mp ⟨x 1, rfl⟩ with h | h <;> simp [h]

/-- `reducibleOrderOneSkeletonKernel` has skeleton order `1` because each transition depends only
on the length-`1` suffix `x 1`. -/
theorem skeletonOrder_reducibleOrderOneSkeletonKernel :
    skeletonOrder reducibleOrderOneSkeletonKernel = 1 := by
  rw [skeletonOrder_eq_one_iff (by decide : 1 ≤ 2)
    isOrderMarkovKernel_reducibleOrderOneSkeletonKernel.nonneg]
  intro x a
  rw [isSuffixDetermined_def]
  refine ⟨by decide, ?_⟩
  have hval : ∀ y : Fin (2 - 1) → Fin 2,
      joinSuffix (by decide : 1 ≤ 2) y (suffixWord (by decide : 1 ≤ 2) x) 1 = x 1 := by
    intro y
    have hsuf := congrFun
      (suffixWord_joinSuffix (by decide : 1 ≤ 2) y (suffixWord (by decide : 1 ≤ 2) x)) 0
    rw [suffixWord_apply, suffixWord_apply] at hsuf
    exact hsuf
  by_cases ha : a = x 1
  · refine Or.inr fun y ↦ ?_
    rw [reducibleOrderOneSkeletonKernel_def, hval y]
    simp only [ha, ↓reduceIte]
    norm_num
  · refine Or.inl fun y ↦ ?_
    rw [reducibleOrderOneSkeletonKernel_def, hval y]
    simp only [ha, ↓reduceIte]

/-- Although `skeletonOrder reducibleOrderOneSkeletonKernel = 1`, its reduced matrix
`reducedMatrix reducibleOrderOneSkeletonKernel` is not irreducible. -/
theorem not_isIrreducible_reducedMatrix_reducibleOrderOneSkeletonKernel :
    ¬ (reducedMatrix reducibleOrderOneSkeletonKernel).IsIrreducible := by
  rw [isIrreducible_iff_forall_boolReaches
    (reducedMatrix_mem_rowStochastic isOrderMarkovKernel_reducibleOrderOneSkeletonKernel)]
  intro hall
  let z0 : Fin 2 → Fin 2 := fun _ ↦ 0
  let z1 : Fin 2 → Fin 2 := fun _ ↦ 1
  have hclosed : IsBoolClosedSet
      (boolSupport (reducedMatrix reducibleOrderOneSkeletonKernel)) {z0} := by
    rw [isBoolClosedSet_iff_one_step]
    intro x hx y hy
    rw [Set.mem_singleton_iff] at hx hy
    subst hx
    by_contra hne
    have hpos := (boolSupport_eq_one_iff _ _ _).mp (BoolSemifield.ne_zero_iff_eq_one.mp hne)
    obtain ⟨a, hsh, hpa⟩ :=
      (reducedMatrix_pos_iff (by decide : 1 ≤ 2)
        isOrderMarkovKernel_reducibleOrderOneSkeletonKernel.nonneg z0 y).mp hpos
    rw [reducibleOrderOneSkeletonKernel_def] at hpa
    have ha0 : a = 0 := by
      by_contra hne0
      have hne' : a ≠ z0 1 := hne0
      simp only [hne', ↓reduceIte, lt_self_iff_false] at hpa
    subst ha0
    refine hy ?_
    rw [← hsh]
    funext j
    fin_cases j
    · exact shiftAppend_apply_lt z0 0 0 (by decide)
    · exact shiftAppend_apply_last (by decide : 1 ≤ 2) z0 0
  have hz1 : z1 ∈ ({z0} : Set (Fin 2 → Fin 2)) :=
    (isBoolClosedSet_iff_forall_reaches _ _).mp hclosed z0 rfl z1 (hall z0 z1)
  have h01 : (1 : Fin 2) = 0 := congrFun (Set.mem_singleton_iff.mp hz1) 0
  exact absurd h01 (by decide)

/-- Having `skeletonOrder p = 1` alone does not imply irreducibility of `reducedMatrix p` even
for $m \ge 2$. -/
theorem not_forall_isIrreducible_of_skeletonOrder_eq_one :
    ¬ ∀ {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {m : ℕ}
        {p : (Fin m → A) → A → ℝ},
        2 ≤ m → IsOrderMarkovKernel p →
          skeletonOrder p = 1 → (reducedMatrix p).IsIrreducible := by
  intro hall
  exact not_isIrreducible_reducedMatrix_reducibleOrderOneSkeletonKernel
    (hall (le_rfl : 2 ≤ 2) isOrderMarkovKernel_reducibleOrderOneSkeletonKernel
      skeletonOrder_reducibleOrderOneSkeletonKernel)

/-- If the skeleton `skeleton p` contains a word `w` of length strictly less than `m` for which
some prefix `z : Fin (m - w.length) → A` and symbol `a : A` satisfy
`p (joinListSuffix w hlt.le z) a = 0`, then `reducedMatrix p` is not irreducible. -/
theorem not_isIrreducible_reducedMatrix_of_mem_skeleton_lt
    {A : Type*} [Fintype A] [DecidableEq A] {m : ℕ}
    {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p)
    {w : List A} (hw : w ∈ skeleton p) (hlt : w.length < m)
    {a : A} {z : Fin (m - w.length) → A} (hpz : p (joinListSuffix w hlt.le z) a = 0) :
    ¬ (reducedMatrix p).IsIrreducible := by
  have hm : 1 ≤ m := by omega
  obtain ⟨hlen, hzero | hpos⟩ := dichotomy_of_mem_skeleton hm hp.nonneg hw a
  · let u := shiftAppend (joinListSuffix w hlt.le z) a
    have hcol_zero : ∀ x : Fin m → A, ¬ 0 < reducedMatrix p x u := by
      intro x hpos_xu
      obtain ⟨b, hsh, hpxb⟩ := (reducedMatrix_pos_iff hm hp.nonneg x u).mp hpos_xu
      have hba : b = a := by
        have hlast := congrFun hsh ⟨m - 1, by omega⟩
        dsimp only [u] at hlast
        rwa [shiftAppend_apply_last hm x b, shiftAppend_apply_last hm _ a] at hlast
      subst b
      have hsuf_eq : suffixWord hlt.le x = w.get := by
        funext j
        rw [suffixWord_apply]
        let idx : Fin m := ⟨m - w.length + j.1 - 1, by omega⟩
        have hidx_lt : idx.1 + 1 < m := by dsimp [idx]; omega
        have hidx_succ : (⟨idx.1 + 1, hidx_lt⟩ : Fin m) = ⟨m - w.length + j.1, by omega⟩ :=
          Fin.ext (by dsimp [idx]; omega)
        have hval := congrFun hsh idx
        dsimp only [u] at hval
        rw [shiftAppend_apply_lt x a idx hidx_lt,
          shiftAppend_apply_lt (joinListSuffix w hlt.le z) a idx hidx_lt, hidx_succ] at hval
        rw [hval, ← suffixWord_apply hlt.le (joinListSuffix w hlt.le z) j,
          joinListSuffix_def, suffixWord_joinSuffix]
      have hx_decomp : x = joinListSuffix w hlen (prefixWord (Nat.sub_le m w.length) x) := by
        calc
          x = joinSuffix hlt.le (prefixWord (Nat.sub_le m w.length) x) (suffixWord hlt.le x) :=
            (joinSuffix_prefixWord_suffixWord hlt.le x).symm
          _ = joinSuffix hlt.le (prefixWord (Nat.sub_le m w.length) x) w.get := by rw [hsuf_eq]
          _ = joinListSuffix w hlen (prefixWord (Nat.sub_le m w.length) x) := by
            rw [joinListSuffix_def]
      have hx_zero : p x a = 0 := hx_decomp ▸ hzero (prefixWord (Nat.sub_le m w.length) x)
      linarith
    intro hirr
    have hPnn := reducedMatrix_nonneg hp.nonneg
    obtain ⟨n, hn_pos, huu_pos⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hPnn).mp hirr u u
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn_pos).symm
    rw [hn_eq, pow_succ, Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg
      (fun x _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hPnn (n - 1) u x) (hPnn x u))] at huu_pos
    obtain ⟨x, _, hxu⟩ := huu_pos
    exact hcol_zero x (pos_of_mul_pos_right hxu (Matrix.pow_apply_nonneg hPnn (n - 1) u x))
  · linarith [hpos z, hpz]

/-- Proposition 3 with explicit full skeleton-order hypothesis `skeletonOrder p = m`: if
`w ∈ skeleton p` has length strictly less than `m` and `p (joinListSuffix w hlt.le z) a = 0` for
some `z` and `a`, then `reducedMatrix p` is not irreducible. -/
theorem not_isIrreducible_reducedMatrix_of_skeletonOrder_eq_of_mem_skeleton_lt
    {A : Type*} [Fintype A] [DecidableEq A] {m : ℕ}
    {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p) (hK : skeletonOrder p = m)
    {w : List A} (hw : w ∈ skeleton p) (hlt : w.length < m)
    {a : A} {z : Fin (m - w.length) → A} (hpz : p (joinListSuffix w hlt.le z) a = 0) :
    ¬ (reducedMatrix p).IsIrreducible := by
  have hltK : w.length < skeletonOrder p := hK.symm ▸ hlt
  exact not_isIrreducible_reducedMatrix_of_mem_skeleton_lt hp hw (hK ▸ hltK) hpz

/-- Canonical Markov-kernel formulation of Proposition 3: if `w ∈ skeleton p` has length strictly
less than `m` and `p (joinListSuffix w hlt.le z) a = 0` for some `z` and `a`, then
`reducedKernel p hp` is not irreducible with respect to `Measure.count`. -/
theorem not_isIrreducible_reducedKernel_of_mem_skeleton_lt
    {A : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p)
    {w : List A} (hw : w ∈ skeleton p) (hlt : w.length < m)
    {a : A} {z : Fin (m - w.length) → A} (hpz : p (joinListSuffix w hlt.le z) a = 0) :
    ¬ ProbabilityTheory.Kernel.IsIrreducible Measure.count (reducedKernel p hp) := by
  rw [reducedKernel_eq_rowStochasticToKernel hp,
    rowStochasticToKernel_isIrreducible_iff (reducedMatrix p) (reducedMatrix_mem_rowStochastic hp)]
  exact not_isIrreducible_reducedMatrix_of_mem_skeleton_lt hp hw hlt hpz

/-- An $m$-th order Markov kernel `p` is essentially irreducible if and only if the matrix sum
`∑ n ∈ Finset.Icc 1 (Fintype.card A ^ m), reducedMatrix p ^ n` has a column with strictly positive
entries. -/
theorem isEssentiallyIrreducibleOrder_iff_exists_col_pos
    {A : Type*} [Fintype A] [DecidableEq A] {m : ℕ}
    {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p) :
    IsEssentiallyIrreducibleOrder p ↔
      ∃ y : Fin m → A,
        ∀ x : Fin m → A,
          0 < (∑ n ∈ Finset.Icc 1 (Fintype.card A ^ m), reducedMatrix p ^ n) x y := by
  rw [isEssentiallyIrreducibleOrder_def,
    existsUnique_closedClass_boolSupport_iff_exists_col_pos
      (reducedMatrix_mem_rowStochastic hp),
    Fintype.card_fun, Fintype.card_fin]

end IrreducibilityCriteria

end Papers.arxiv_2601_06674
