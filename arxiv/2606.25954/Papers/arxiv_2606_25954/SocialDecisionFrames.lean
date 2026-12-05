module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence S. Moss, Arthur Paul Pedersen,
   "Measurable Majorities Are Not Finitely Axiomatizable", arXiv:2606.25954 (v1),
   https://arxiv.org/abs/2606.25954. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Sub.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Social Decision Frames, Coherence, and Bipolar Indicators

Formalizes Sections 2 and 3 of Lawrence S. Moss and Arthur Paul Pedersen,
*Measurable Majorities Are Not Finitely Axiomatizable* (`arXiv:2606.25954v1`), together with
finitely additive probability representability (measurability) of finite social decision frames.

## Main declarations

* `Papers.arxiv_2606_25954.SocialDecisionFrame`: Finite social decision frame $(W, \mathcal{M})$.
* `Papers.arxiv_2606_25954.SocialDecisionFrame.ties`: Family $\mathcal{H}$ of exact-tie subsets.
* `Papers.arxiv_2606_25954.SocialDecisionFrame.IsStandard`: Standard majority frame condition.
* `Papers.arxiv_2606_25954.SocialDecisionFrame.IsMaximal`: Maximal standard frame condition.
* `Papers.arxiv_2606_25954.IsPerfectlyBalanced`: Perfectly balanced sequence of subsets.
* `Papers.arxiv_2606_25954.SocialDecisionFrame.IsCoherent`: Coherence condition on frames.
* `Papers.arxiv_2606_25954.SocialDecisionFrame.IsIncoherenceIndex`: Minimal coherence-violation
  length.
* `Papers.arxiv_2606_25954.bipolarVec`: Bipolar indicator vector $\mathbf{x}_A \in \{-1,1\}^W$.
* `Papers.arxiv_2606_25954.middleLayerBipolar`: Zero-sum middle-layer bipolar vectors $X$.
* `Papers.arxiv_2606_25954.SocialDecisionFrame.IsMeasurable`: Finitely additive rational
  probability representability of a social decision frame.

## Source correspondence

* Section 2, `\label{def:maximal_frame}`: `SocialDecisionFrame.IsStandard`,
  `SocialDecisionFrame.IsMaximal`, `SocialDecisionFrame.IsMaximal.ties_eq_empty`
* Section 2, `\label{def:balanced}`: `IsPerfectlyBalanced`
* Section 2, `\label{def:coherence}`: `SocialDecisionFrame.ViolatesCoherence`,
  `SocialDecisionFrame.IsCoherent`, `SocialDecisionFrame.IsIncoherenceIndex`
* Section 3, `\label{eq:affine}`: `bipolarVec`, `bipolarVec_eq_two_mul_sub_one`,
  `isPerfectlyBalanced_iff_sum_bipolarVec_eq_zero`, `middleLayerBipolar`,
  `middleLayerEquivBipolar`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_25954

/-- A finite social decision frame $\mathscr{M} = (W, \mathcal{M})$ over a finite universe of
voters $W$, where `majority` specifies the subsets forming a strict majority. -/
@[ext]
structure SocialDecisionFrame (W : Type*) [Fintype W] where
  /-- The designated family $\mathcal{M} \subseteq 2^W$ of strict-majority voting blocs. -/
  majority : Set (Finset W)

section Indicators

variable {W : Type*}

/-- The standard binary indicator vector $\mathbf{1}_A \in \mathbb{Q}^W$ of a subset
$A \subseteq W$. -/
noncomputable def binaryIndicator (A : Finset W) : W → ℚ :=
  fun v ↦ by classical exact if v ∈ A then 1 else 0

@[simp]
theorem binaryIndicator_apply_of_mem {A : Finset W} {v : W} (hv : v ∈ A) :
    binaryIndicator A v = 1 := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ absurd hv h

@[simp]
theorem binaryIndicator_apply_of_notMem {A : Finset W} {v : W} (hv : v ∉ A) :
    binaryIndicator A v = 0 := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hv

theorem sum_binaryIndicator [Fintype W] (A : Finset W) :
    ∑ v : W, binaryIndicator A v = (A.card : ℚ) := by
  rw [← Finset.sum_subset (Finset.subset_univ A)]
  · calc ∑ v ∈ A, binaryIndicator A v
        = ∑ _v ∈ A, (1 : ℚ) := Finset.sum_congr rfl fun _ hv ↦ binaryIndicator_apply_of_mem hv
      _ = (A.card : ℚ) := by simp
  · intro v _ hv
    rw [binaryIndicator_apply_of_notMem hv]

/-- A finite sequence of subsets $A_1, \dots, A_m \subseteq W$ is *perfectly balanced* if
$\sum_{i=1}^m \mathbf{1}_{A_i} = \frac{m}{2} \mathbf{1}_W$ in $\mathbb{Q}^W$. -/
def IsPerfectlyBalanced {m : ℕ} (A : Fin m → Finset W) : Prop :=
  ∑ i : Fin m, binaryIndicator (A i) = ((m : ℚ) / 2) • (1 : W → ℚ)

theorem isPerfectlyBalanced_iff_apply {m : ℕ} (A : Fin m → Finset W) :
    IsPerfectlyBalanced A ↔ ∀ v : W, ∑ i : Fin m, binaryIndicator (A i) v = (m : ℚ) / 2 := by
  simp [IsPerfectlyBalanced, funext_iff, Finset.sum_apply]

/-- The bipolar indicator vector $\mathbf{x}_A \in \{-1, 1\}^W \subset \mathbb{Q}^W$, taking
value $1$ on $v \in A$ and $-1$ on $v \notin A$. -/
noncomputable def bipolarVec (A : Finset W) : W → ℚ :=
  fun v ↦ by classical exact if v ∈ A then 1 else -1

@[simp]
theorem bipolarVec_apply_of_mem {A : Finset W} {v : W} (hv : v ∈ A) :
    bipolarVec A v = 1 := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ absurd hv h

@[simp]
theorem bipolarVec_apply_of_notMem {A : Finset W} {v : W} (hv : v ∉ A) :
    bipolarVec A v = -1 := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hv

/-- Affine relation $\mathbf{x}_A = 2 \mathbf{1}_A - \mathbf{1}_W$ between bipolar and binary
indicator vectors. -/
theorem bipolarVec_eq_two_mul_sub_one (A : Finset W) :
    bipolarVec A = (2 : ℚ) • binaryIndicator A - (1 : W → ℚ) := by
  ext v
  by_cases hv : v ∈ A
  · simp [hv]
    norm_num
  · simp [hv]

/-- Complementary subsets correspond to antipodal vectors: $\mathbf{x}_{W \setminus A} =
-\mathbf{x}_A$. -/
theorem bipolarVec_compl [Fintype W] [DecidableEq W] (A : Finset W) :
    bipolarVec Aᶜ = -bipolarVec A := by
  ext v
  by_cases hv : v ∈ A
  · have hvc : v ∉ Aᶜ := by simp [hv]
    simp [hv, hvc]
  · have hvc : v ∈ Aᶜ := by simp [hv]
    simp [hv, hvc]

theorem bipolarVec_injective : Function.Injective (bipolarVec (W := W)) := by
  intro A B hAB
  ext v
  have hv := congr_fun hAB v
  by_cases hA : v ∈ A <;> by_cases hB : v ∈ B <;> simp [hA, hB] at hv ⊢
  · norm_num at hv
  · norm_num at hv

theorem sum_bipolarVec_eq [Fintype W] (A : Finset W) :
    ∑ v : W, bipolarVec A v = 2 * (A.card : ℚ) - (Fintype.card W : ℚ) := by
  have h1 : ∀ v : W, bipolarVec A v = 2 * binaryIndicator A v - 1 := by
    intro v
    by_cases hv : v ∈ A
    · simp [hv]
      norm_num
    · simp [hv]
  simp_rw [h1]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_binaryIndicator]
  simp

/-- A sequence $A_1, \dots, A_m \subseteq W$ is perfectly balanced if and only if its bipolar
indicator vectors sum to zero in $\mathbb{Q}^W$. -/
theorem isPerfectlyBalanced_iff_sum_bipolarVec_eq_zero {m : ℕ} (A : Fin m → Finset W) :
    IsPerfectlyBalanced A ↔ ∑ i : Fin m, bipolarVec (A i) = 0 := by
  rw [isPerfectlyBalanced_iff_apply, funext_iff]
  simp only [Pi.zero_apply]
  have hPoint : ∀ v : W,
      (∑ i : Fin m, bipolarVec (A i)) v =
        2 * (∑ i : Fin m, binaryIndicator (A i) v) - (m : ℚ) := by
    intro v
    simp [Finset.sum_apply, bipolarVec_eq_two_mul_sub_one, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
  refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · rw [hPoint v, h v]
    ring
  · have hv := h v
    rw [hPoint v] at hv
    linarith

/-- The set $X \subset \{-1, 1\}^W$ of bipolar indicator vectors whose components sum to zero,
encoding the middle layer of subsets of size $|W|/2$. -/
def middleLayerBipolar (W : Type*) [Fintype W] : Set (W → ℚ) :=
  {x : W → ℚ | (∀ v : W, x v = 1 ∨ x v = -1) ∧ ∑ v : W, x v = 0}

theorem bipolarVec_mem_middleLayerBipolar_iff [Fintype W] (A : Finset W) :
    bipolarVec A ∈ middleLayerBipolar W ↔ 2 * A.card = Fintype.card W := by
  simp only [middleLayerBipolar, Set.mem_ofPred_eq, sum_bipolarVec_eq, sub_eq_zero]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨fun v ↦ ?_, by exact_mod_cast h⟩⟩
  · exact_mod_cast h
  · by_cases hv : v ∈ A <;> simp [hv]

/-- Explicit bijection between subsets $A \subseteq W$ with $2|A| = |W|$ and zero-sum bipolar
vectors in $X$. -/
noncomputable def middleLayerEquivBipolar (W : Type*) [Fintype W] :
    {A : Finset W // 2 * A.card = Fintype.card W} ≃ middleLayerBipolar W where
  toFun A := ⟨bipolarVec A.1, (bipolarVec_mem_middleLayerBipolar_iff A.1).2 A.2⟩
  invFun x := by
    classical
    refine ⟨Finset.univ.filter fun v : W ↦ x.1 v = 1, ?_⟩
    have hx := x.2
    have hId : ∀ v : W, x.1 v = 2 * (if x.1 v = 1 then (1 : ℚ) else 0) - 1 := by
      intro v
      rcases hx.1 v with h1 | h2
      · rw [h1]
        norm_num
      · rw [h2]
        norm_num
    have hSum : ∑ v : W, x.1 v =
        2 * ((Finset.univ.filter fun v : W ↦ x.1 v = 1).card : ℚ) - (Fintype.card W : ℚ) := by
      conv_lhs => arg 2; ext v; rw [hId v]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hFilt :
          ∑ v : W, (if x.1 v = 1 then (1 : ℚ) else 0) =
            ((Finset.univ.filter fun v : W ↦ x.1 v = 1).card : ℚ) := by
        rw [← Finset.sum_filter]
        simp
      rw [hFilt]
      simp
    rw [hx.2] at hSum
    have hEq : 2 * ((Finset.univ.filter fun v : W ↦ x.1 v = 1).card : ℚ) =
        (Fintype.card W : ℚ) :=
      (sub_eq_zero.mp hSum.symm)
    exact_mod_cast hEq
  left_inv A := by
    classical
    ext v
    by_cases hv : v ∈ A.1
    · simp [hv]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, bipolarVec_apply_of_notMem hv, hv,
        iff_false]
      norm_num
  right_inv x := by
    classical
    ext v
    dsimp only
    rcases x.2.1 v with h1 | h2
    · simp [h1]
    · have hne : ¬ (x.1 v = 1) := by
        rw [h2]
        norm_num
      have hnot : v ∉ Finset.univ.filter (fun v : W ↦ x.1 v = 1) := by simp [hne]
      rw [bipolarVec_apply_of_notMem hnot, h2]

end Indicators

section FrameDefs

variable {W : Type*} [Fintype W]

/-- The family $\mathcal{H} = \{A \subseteq W : A \notin \mathcal{M} \text{ and }
W \setminus A \notin \mathcal{M}\}$ of exact ties in a social decision frame. -/
def SocialDecisionFrame.ties [DecidableEq W] (F : SocialDecisionFrame W) : Set (Finset W) :=
  {A : Finset W | A ∉ F.majority ∧ Aᶜ ∉ F.majority}

@[simp]
theorem SocialDecisionFrame.mem_ties_iff [DecidableEq W] (F : SocialDecisionFrame W)
    (A : Finset W) : A ∈ F.ties ↔ A ∉ F.majority ∧ Aᶜ ∉ F.majority :=
  Iff.rfl

/-- A social decision frame $\mathscr{M} = (W, \mathcal{M})$ with $|W| = 2n$ even is *standard*
if every subset of size $> n$ belongs to $\mathcal{M}$ and every member of $\mathcal{M}$ has
size $\ge n$. -/
def SocialDecisionFrame.IsStandard (F : SocialDecisionFrame W) : Prop :=
  Even (Fintype.card W) ∧
    (∀ A : Finset W, Fintype.card W / 2 < A.card → A ∈ F.majority) ∧
    (∀ A : Finset W, A ∈ F.majority → Fintype.card W / 2 ≤ A.card)

/-- A standard frame $\mathscr{M} = (W, \mathcal{M})$ with $|W| = 2n$ is *maximal* if for every
subset $A \subseteq W$ of size $n$, exactly one of $A$ and $W \setminus A$ belongs to
$\mathcal{M}$. -/
def SocialDecisionFrame.IsMaximal [DecidableEq W] (F : SocialDecisionFrame W) : Prop :=
  F.IsStandard ∧
    ∀ A : Finset W, A.card = Fintype.card W / 2 → Xor (A ∈ F.majority) (Aᶜ ∈ F.majority)

/-- In a maximal standard frame, there are no exact ties: $\mathcal{H} = \emptyset$. -/
theorem SocialDecisionFrame.IsMaximal.ties_eq_empty [DecidableEq W]
    {F : SocialDecisionFrame W} (hF : F.IsMaximal) : F.ties = ∅ := by
  ext A
  simp only [SocialDecisionFrame.mem_ties_iff, Set.mem_empty_iff_false, iff_false, not_and,
    not_not]
  intro hA
  by_contra hAc
  obtain ⟨⟨hEven, hGt, _⟩, hHalf⟩ := hF
  obtain ⟨n, hn⟩ := hEven
  have hHalfCard : Fintype.card W / 2 = n := by omega
  have hLe1 : A.card ≤ n := by
    by_contra h
    push Not at h
    exact hA (hGt A (by omega))
  have hLe2 : Aᶜ.card ≤ n := by
    by_contra h
    push Not at h
    exact hAc (hGt Aᶜ (by omega))
  have hSum : A.card + Aᶜ.card = Fintype.card W := Finset.card_add_card_compl A
  have hCardEq : A.card = Fintype.card W / 2 := by omega
  rcases hHalf A hCardEq with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hA h1
  · exact hAc h1

/-- A sequence $A_1, \dots, A_m \subseteq W$ ($m \ge 1$) violates the coherence criterion of
frame $\mathscr{M} = (W, \mathcal{M})$ if each $A_i \in \mathcal{M} \cup \mathcal{H}$ and
$\sum_{i=1}^m \mathbf{1}_{A_i} \le \frac{m}{2} \mathbf{1}_W$ pointwise, while either some
$A_i \notin \mathcal{H}$ or $\sum_{i=1}^m \mathbf{1}_{A_i} \ne \frac{m}{2} \mathbf{1}_W$. -/
def SocialDecisionFrame.ViolatesCoherence [DecidableEq W] (F : SocialDecisionFrame W)
    {m : ℕ} (_hm : 0 < m) (A : Fin m → Finset W) : Prop :=
  (∀ i : Fin m, A i ∈ F.majority ∪ F.ties) ∧
    (∀ v : W, ∑ i : Fin m, binaryIndicator (A i) v ≤ (m : ℚ) / 2) ∧
    ¬ ((∀ i : Fin m, A i ∈ F.ties) ∧ IsPerfectlyBalanced A)

/-- A social decision frame $\mathscr{M} = (W, \mathcal{M})$ is *coherent* if no non-empty
sequence of subsets violates coherence. -/
def SocialDecisionFrame.IsCoherent [DecidableEq W] (F : SocialDecisionFrame W) : Prop :=
  ∀ (m : ℕ) (hm : 0 < m) (A : Fin m → Finset W), ¬ F.ViolatesCoherence hm A

/-- A positive integer $m$ is the *incoherence index* of $\mathscr{M}$ if there exists a
coherence-violating sequence of length $m$, and no shorter non-empty sequence violates
coherence. -/
def SocialDecisionFrame.IsIncoherenceIndex [DecidableEq W] (F : SocialDecisionFrame W)
    (m : ℕ) : Prop :=
  ∃ (hm : 0 < m), (∃ A : Fin m → Finset W, F.ViolatesCoherence hm A) ∧
    ∀ (m' : ℕ) (hm' : 0 < m'), m' < m → ∀ A' : Fin m' → Finset W, ¬ F.ViolatesCoherence hm' A'

/-- In a maximal standard frame, a non-empty sequence of majority sets violates coherence if and
only if it satisfies the pointwise coverage upper bound $\sum_{i=1}^m \mathbf{1}_{A_i}(v) \le m/2$,
which forces every set to have size $|W|/2$ and the sequence to be perfectly balanced. -/
theorem SocialDecisionFrame.IsMaximal.violatesCoherence_iff_balanced [DecidableEq W]
    {F : SocialDecisionFrame W} (hF : F.IsMaximal) {m : ℕ} (hm : 0 < m)
    (A : Fin m → Finset W) :
    F.ViolatesCoherence hm A ↔
      (∀ i : Fin m, A i ∈ F.majority) ∧ IsPerfectlyBalanced A := by
  have hTies : F.ties = ∅ := hF.ties_eq_empty
  constructor
  · rintro ⟨hMem, hBound, _⟩
    have hMaj : ∀ i : Fin m, A i ∈ F.majority := by
      intro i
      have hi := hMem i
      rw [hTies, Set.union_empty] at hi
      exact hi
    refine ⟨hMaj, (isPerfectlyBalanced_iff_apply A).2 fun v ↦ ?_⟩
    obtain ⟨⟨n, hn⟩, _, hGe⟩ := hF.1
    have hn2 : Fintype.card W = 2 * n := by omega
    have hHalf : Fintype.card W / 2 = n := by omega
    have hCardGe : ∀ i : Fin m, (n : ℚ) ≤ ((A i).card : ℚ) := by
      intro i
      exact_mod_cast (hHalf ▸ hGe (A i) (hMaj i))
    have hSum1 :
        ∑ v' : W, ∑ i : Fin m, binaryIndicator (A i) v' ≤
          ∑ _v' : W, ((m : ℚ) / 2) :=
      Finset.sum_le_sum fun v' _ ↦ hBound v'
    have hSwap :
        ∑ v' : W, ∑ i : Fin m, binaryIndicator (A i) v' =
          ∑ i : Fin m, ((A i).card : ℚ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ sum_binaryIndicator (A i)
    have hCardSumGe : (m : ℚ) * (n : ℚ) ≤ ∑ i : Fin m, ((A i).card : ℚ) := by
      calc (m : ℚ) * (n : ℚ)
          = ∑ _i : Fin m, (n : ℚ) := by simp
        _ ≤ ∑ i : Fin m, ((A i).card : ℚ) := Finset.sum_le_sum fun i _ ↦ hCardGe i
    have hW : (Fintype.card W : ℚ) = 2 * (n : ℚ) := by exact_mod_cast hn2
    have hCardSumLe : ∑ i : Fin m, ((A i).card : ℚ) ≤ (m : ℚ) * (n : ℚ) := by
      calc ∑ i : Fin m, ((A i).card : ℚ)
          ≤ ∑ _v' : W, ((m : ℚ) / 2) := hSwap ▸ hSum1
        _ = (Fintype.card W : ℚ) * ((m : ℚ) / 2) := by simp
        _ = (m : ℚ) * (n : ℚ) := by
            rw [hW]
            ring
    have hEqAll : ∀ v' ∈ (Finset.univ : Finset W),
        ∑ i : Fin m, binaryIndicator (A i) v' = (m : ℚ) / 2 := by
      rw [← Finset.sum_eq_sum_iff_of_le (fun v' _ ↦ hBound v')]
      calc ∑ v' : W, ∑ i : Fin m, binaryIndicator (A i) v'
          = ∑ i : Fin m, ((A i).card : ℚ) := hSwap
        _ = (m : ℚ) * (n : ℚ) := le_antisymm hCardSumLe hCardSumGe
        _ = ∑ _v' : W, ((m : ℚ) / 2) := by
            simp [hW]
            ring
    exact hEqAll v (Finset.mem_univ v)
  · rintro ⟨hMaj, hBal⟩
    refine ⟨fun i ↦ Or.inl (hMaj i),
      fun v ↦ le_of_eq ((isPerfectlyBalanced_iff_apply A).1 hBal v), ?_⟩
    rintro ⟨hInTies, _⟩
    have h0 : A ⟨0, hm⟩ ∈ F.ties := hInTies ⟨0, hm⟩
    rw [hTies] at h0
    exact h0

/-- A finite social decision frame $\mathscr{M} = (W, \mathcal{M})$ is *measurable* if there
exists a finitely additive probability measure $\mu$ on $W$ such that $A \in \mathcal{M}$ if and
only if $\mu(A) > 1/2$. -/
def SocialDecisionFrame.IsMeasurable (F : SocialDecisionFrame W) : Prop :=
  ∃ μ : W → ℚ, (∀ v : W, 0 ≤ μ v) ∧ (∑ v : W, μ v = 1) ∧
    ∀ A : Finset W, A ∈ F.majority ↔ (1 : ℚ) / 2 < ∑ v ∈ A, μ v

/-- No measurable social decision frame admits a non-empty perfectly balanced sequence drawn
from its majority family $\mathcal{M}$. -/
theorem SocialDecisionFrame.IsMeasurable.not_exists_balanced_in_majority
    {F : SocialDecisionFrame W} (hM : F.IsMeasurable) {m : ℕ} (hm : 0 < m)
    (A : Fin m → Finset W) (hA : ∀ i : Fin m, A i ∈ F.majority) :
    ¬ IsPerfectlyBalanced A := by
  intro hBal
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨μ, _, hProb, hRep⟩ := hM
  have hGtHalf : ∀ i : Fin m, (1 : ℚ) / 2 < ∑ v ∈ A i, μ v :=
    fun i ↦ (hRep (A i)).1 (hA i)
  have hSumGt : (m : ℚ) / 2 < ∑ i : Fin m, ∑ v ∈ A i, μ v := by
    calc (m : ℚ) / 2
        = ∑ _i : Fin m, ((1 : ℚ) / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ < ∑ i : Fin m, ∑ v ∈ A i, μ v :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hGtHalf i
  have hRewrite :
      ∑ i : Fin m, ∑ v ∈ A i, μ v =
        ∑ v : W, μ v * ∑ i : Fin m, binaryIndicator (A i) v := by
    have hInner : ∀ i : Fin m, ∑ v ∈ A i, μ v = ∑ v : W, μ v * binaryIndicator (A i) v := by
      intro i
      rw [← Finset.sum_subset (Finset.subset_univ (A i))]
      · refine Finset.sum_congr rfl fun v hv ↦ by rw [binaryIndicator_apply_of_mem hv, mul_one]
      · intro v _ hv
        exact mul_eq_zero_of_right _ (binaryIndicator_apply_of_notMem hv)
    simp_rw [hInner, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hSumEq : ∑ v : W, μ v * ∑ i : Fin m, binaryIndicator (A i) v = (m : ℚ) / 2 := by
    have hBalApply := (isPerfectlyBalanced_iff_apply A).1 hBal
    calc ∑ v : W, μ v * ∑ i : Fin m, binaryIndicator (A i) v
        = ∑ v : W, μ v * ((m : ℚ) / 2) := Finset.sum_congr rfl fun v _ ↦ by rw [hBalApply v]
      _ = (∑ v : W, μ v) * ((m : ℚ) / 2) := by rw [← Finset.sum_mul]
      _ = (m : ℚ) / 2 := by rw [hProb, one_mul]
  linarith

end FrameDefs

end Papers.arxiv_2606_25954
