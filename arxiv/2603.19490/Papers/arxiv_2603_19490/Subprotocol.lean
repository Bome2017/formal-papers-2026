module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zach Hunter, Aleksa Milojević, Benny
   Sudakov, Istvan Tomon, "Communication Complexity of Disjointness under Product
   Distributions", arXiv:2603.19490 (v1), https://arxiv.org/abs/2603.19490v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.CommunicationComplexity.Distributional
public import PaperLib.Computability.CommunicationComplexity.ProtocolTree
public import Papers.arxiv_2603_19490.DisjointRectangle

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Terminal Disjointness Tree and Single-Round Nisan–Wigderson Subprotocol

This module formalizes the terminal disjointness communication tree and the single-round
Nisan–Wigderson subprotocol reduction for set disjointness under product distributions:

1. **Terminal disjointness communication tree**: `termDisjTree X` transmits the $|X|$ indicator
   bits of $A \cap X$ from Alice to Bob and uses a single Bob node to decide whether
   $(A \cap X) \cap (B \cap X) = \varnothing$, achieving depth at most $|X| + 1$.
2. **Combinatorial rectangle measure and error**: `rectMeas` and `rectErr` measure the product
   weight and disjointness protocol error on a combinatorial rectangle $\mathcal{U} \times
   \mathcal{V} \subseteq 2^{[n]} \times 2^{[n]}$.
3. **Continuation state and Nisan–Wigderson subprotocol**: `SubState X` records the residual
   families and halved ground set $Y \subseteq X$ ($2|Y| \le |X|$), and `exists_nw_subprotocol`
   constructs a rebalanced deterministic communication tree of depth at most
   $130 \sqrt{|X| \log_2(1/\varepsilon)}$ that either decides disjointness directly or outputs a
   valid continuation state while incurring at most an additive $\varepsilon / (2|X|)$ error term.

## Main declarations

- `Papers.arxiv_2603_19490.termDisjTree`, `Papers.arxiv_2603_19490.termDisjTree_def`,
  `Papers.arxiv_2603_19490.termDisjTree_reachLabel`,
  `Papers.arxiv_2603_19490.termDisjTree_depth_le`.
- `Papers.arxiv_2603_19490.rectMeas`, `Papers.arxiv_2603_19490.rectMeas_def`,
  `Papers.arxiv_2603_19490.rectMeas_nonneg`, `Papers.arxiv_2603_19490.rectMeas_univ`.
- `Papers.arxiv_2603_19490.rectErr`, `Papers.arxiv_2603_19490.rectErr_def`,
  `Papers.arxiv_2603_19490.rectErr_nonneg`, `Papers.arxiv_2603_19490.rectErr_le_rectMeas`,
  `Papers.arxiv_2603_19490.rectErr_univ`.
- `Papers.arxiv_2603_19490.SubState`.
- `Papers.arxiv_2603_19490.exists_nw_subprotocol`.

## Source correspondence

- `main.tex` (`arXiv:2603.19490v1`), Section 3
  (`\label{sec:reduction}`, lines 215–244):
  - Terminal protocol on a small ground set $X$ (line 224): `termDisjTree`.
  - Subprotocol specification, low-probability filtering, iterative disjoint rectangle extraction,
    leaf-count bound, and Kushilevitz–Nisan rebalancing (lines 222–243): `SubState` and
    `exists_nw_subprotocol`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open CommunicationComplexity (CommTree)

namespace Papers.arxiv_2603_19490

/-! ### Terminal disjointness communication tree -/

/-- Exact deterministic communication tree deciding disjointness of `A ∩ X` and `B ∩ X` by
having Alice transmit the `X.card` membership bits of `A` on `X` followed by a single Bob decision
node. -/
def termDisjTree {n : ℕ} (X : Finset (Fin n)) :
    CommTree (Finset (Fin n)) (Finset (Fin n)) Bool :=
  CommTree.ofAliceBits X.card
    (fun A i ↦ decide ((X.equivFin.symm i).1 ∈ A))
    (fun bs ↦
      let A' : Finset (Fin n) :=
        (Finset.univ.filter (fun i : Fin X.card ↦ bs i = true)).map
          ⟨fun i ↦ (X.equivFin.symm i).1,
            fun _ _ h ↦ X.equivFin.symm.injective (Subtype.ext h)⟩
      .bob (fun B ↦ decide (Disjoint A' (B ∩ X))) (.leaf false) (.leaf true))

/-- Definitional unfolding of `termDisjTree`. -/
lemma termDisjTree_def {n : ℕ} (X : Finset (Fin n)) :
    termDisjTree X =
      CommTree.ofAliceBits X.card
        (fun A i ↦ decide ((X.equivFin.symm i).1 ∈ A))
        (fun bs ↦
          let A' : Finset (Fin n) :=
            (Finset.univ.filter (fun i : Fin X.card ↦ bs i = true)).map
              ⟨fun i ↦ (X.equivFin.symm i).1,
                fun _ _ h ↦ X.equivFin.symm.injective (Subtype.ext h)⟩
          .bob (fun B ↦ decide (Disjoint A' (B ∩ X))) (.leaf false) (.leaf true)) := by
  rfl

/-- Reaching the leaf of `termDisjTree X` on `(A, B)` decides whether `A ∩ X` and `B ∩ X` are
disjoint. -/
@[simp, grind =]
theorem termDisjTree_reachLabel {n : ℕ} (X A B : Finset (Fin n)) :
    (termDisjTree X).reachLabel A B = decide (Disjoint (A ∩ X) (B ∩ X)) := by
  rw [termDisjTree_def, CommTree.reachLabel_ofAliceBits]
  have hrecon :
      ((Finset.univ.filter (fun i : Fin X.card ↦
        decide ((X.equivFin.symm i).1 ∈ A) = true)).map
          ⟨fun i ↦ (X.equivFin.symm i).1,
            fun _ _ h ↦ X.equivFin.symm.injective (Subtype.ext h)⟩) = A ∩ X := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      decide_eq_true_eq, Finset.mem_inter]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact ⟨hi, (X.equivFin.symm i).2⟩
    · rintro ⟨hxA, hxX⟩
      refine ⟨X.equivFin ⟨x, hxX⟩, ?_,
        congrArg Subtype.val (X.equivFin.symm_apply_apply ⟨x, hxX⟩)⟩
      rw [Equiv.symm_apply_apply]; exact hxA
  dsimp only
  rw [hrecon, CommTree.reachLabel_bob, CommTree.reachLabel_leaf, CommTree.reachLabel_leaf]
  cases decide (Disjoint (A ∩ X) (B ∩ X)) <;> rfl

/-- The communication depth of `termDisjTree X` is at most `X.card + 1`. -/
theorem termDisjTree_depth_le {n : ℕ} (X : Finset (Fin n)) :
    (termDisjTree X).depth ≤ X.card + 1 := by
  rw [termDisjTree_def]
  refine CommTree.depth_ofAliceBits_le (d := 1) fun bs ↦ ?_
  simp

/-! ### Rectangle measure and error helpers -/

/-- Product distribution weight `(μA × μB)(𝒰 × 𝒱)` of a combinatorial rectangle `𝒰 × 𝒱`. -/
def rectMeas {n : ℕ} (μA μB : PMF (Finset (Fin n))) (𝒰 𝒱 : Finset (Finset (Fin n))) : ℝ :=
  (∑ A ∈ 𝒰, (μA A).toReal) * (∑ B ∈ 𝒱, (μB B).toReal)

/-- Definitional unfolding of `rectMeas`. -/
lemma rectMeas_def {n : ℕ} (μA μB : PMF (Finset (Fin n))) (𝒰 𝒱 : Finset (Finset (Fin n))) :
    rectMeas μA μB 𝒰 𝒱 = (∑ A ∈ 𝒰, (μA A).toReal) * (∑ B ∈ 𝒱, (μB B).toReal) := by
  rfl

/-- Rectangle measure is always non-negative. -/
theorem rectMeas_nonneg {n : ℕ} (μA μB : PMF (Finset (Fin n)))
    (𝒰 𝒱 : Finset (Finset (Fin n))) :
    0 ≤ rectMeas μA μB 𝒰 𝒱 := by
  rw [rectMeas_def]
  exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

/-- The full power-set rectangle has product measure `1`. -/
@[simp]
theorem rectMeas_univ {n : ℕ} (μA μB : PMF (Finset (Fin n))) :
    rectMeas μA μB Finset.univ Finset.univ = 1 := by
  rw [rectMeas_def, PMF.sum_toReal_eq_one, PMF.sum_toReal_eq_one, mul_one]

/-- Total product-measure error of a Boolean communication tree `T` for set disjointness
restricted to a combinatorial rectangle `𝒰 × 𝒱`. -/
def rectErr {n : ℕ} (μA μB : PMF (Finset (Fin n))) (𝒰 𝒱 : Finset (Finset (Fin n)))
    (T : CommTree (Finset (Fin n)) (Finset (Fin n)) Bool) : ℝ :=
  ∑ A ∈ 𝒰, ∑ B ∈ 𝒱,
    if T.reachLabel A B = CommunicationComplexity.disjFn n (A, B) then 0
    else (μA A).toReal * (μB B).toReal

/-- Definitional unfolding of `rectErr`. -/
lemma rectErr_def {n : ℕ} (μA μB : PMF (Finset (Fin n))) (𝒰 𝒱 : Finset (Finset (Fin n)))
    (T : CommTree (Finset (Fin n)) (Finset (Fin n)) Bool) :
    rectErr μA μB 𝒰 𝒱 T =
      ∑ A ∈ 𝒰, ∑ B ∈ 𝒱,
        if T.reachLabel A B = CommunicationComplexity.disjFn n (A, B) then 0
        else (μA A).toReal * (μB B).toReal := by
  rfl

/-- Rectangle error is always non-negative. -/
theorem rectErr_nonneg {n : ℕ} (μA μB : PMF (Finset (Fin n)))
    (𝒰 𝒱 : Finset (Finset (Fin n)))
    (T : CommTree (Finset (Fin n)) (Finset (Fin n)) Bool) :
    0 ≤ rectErr μA μB 𝒰 𝒱 T := by
  rw [rectErr_def]
  refine Finset.sum_nonneg fun A _ ↦ Finset.sum_nonneg fun B _ ↦ ?_
  split_ifs <;> positivity

/-- Rectangle error is at most the rectangle measure `rectMeas μA μB 𝒰 𝒱`. -/
theorem rectErr_le_rectMeas {n : ℕ} (μA μB : PMF (Finset (Fin n)))
    (𝒰 𝒱 : Finset (Finset (Fin n)))
    (T : CommTree (Finset (Fin n)) (Finset (Fin n)) Bool) :
    rectErr μA μB 𝒰 𝒱 T ≤ rectMeas μA μB 𝒰 𝒱 := by
  rw [rectErr_def, rectMeas_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun A _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun B _ ↦ ?_
  split_ifs <;> first | positivity | exact le_rfl

/-- On the full rectangle `Finset.univ × Finset.univ`, `rectErr` coincides with the
distributional communication-tree error `distTreeError (μA.prod μB) T (disjFn n)`. -/
theorem rectErr_univ {n : ℕ} (μA μB : PMF (Finset (Fin n)))
    (T : CommTree (Finset (Fin n)) (Finset (Fin n)) Bool) :
    rectErr μA μB Finset.univ Finset.univ T =
      CommunicationComplexity.distTreeError (μA.prod μB) T (CommunicationComplexity.disjFn n) := by
  rw [rectErr_def, CommunicationComplexity.distTreeError_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
  rw [PMF.prod_apply, ENNReal.toReal_mul]

private lemma rectMeas_filter_left {n : ℕ} (μA μB : PMF (Finset (Fin n)))
    (𝒰 𝒱 : Finset (Finset (Fin n))) (p : Finset (Fin n) → Bool) :
    rectMeas μA μB (𝒰.filter (fun A ↦ p A = false)) 𝒱 +
      rectMeas μA μB (𝒰.filter (fun A ↦ p A = true)) 𝒱 = rectMeas μA μB 𝒰 𝒱 := by
  simp only [rectMeas_def, ← add_mul]
  congr 1
  have hnot : (𝒰.filter (fun A ↦ p A = false)) = 𝒰.filter (fun A ↦ ¬ (p A = true)) := by
    ext A; simp [Bool.not_eq_true]
  rw [hnot, add_comm]
  exact Finset.sum_filter_add_sum_filter_not 𝒰 (fun A ↦ p A = true) (fun A ↦ (μA A).toReal)

private lemma rectMeas_filter_right {n : ℕ} (μA μB : PMF (Finset (Fin n)))
    (𝒰 𝒱 : Finset (Finset (Fin n))) (q : Finset (Fin n) → Bool) :
    rectMeas μA μB 𝒰 (𝒱.filter (fun B ↦ q B = false)) +
      rectMeas μA μB 𝒰 (𝒱.filter (fun B ↦ q B = true)) = rectMeas μA μB 𝒰 𝒱 := by
  simp only [rectMeas_def, ← mul_add]
  congr 1
  have hnot : (𝒱.filter (fun B ↦ q B = false)) = 𝒱.filter (fun B ↦ ¬ (q B = true)) := by
    ext B; simp [Bool.not_eq_true]
  rw [hnot, add_comm]
  exact Finset.sum_filter_add_sum_filter_not 𝒱 (fun B ↦ q B = true) (fun B ↦ (μB B).toReal)

private lemma rectErr_alice_filter {n : ℕ} (μA μB : PMF (Finset (Fin n)))
    (𝒰 𝒱 : Finset (Finset (Fin n))) (bit : Finset (Fin n) → Bool)
    (l r : CommTree (Finset (Fin n)) (Finset (Fin n)) Bool) :
    rectErr μA μB 𝒰 𝒱 (.alice bit l r) =
      rectErr μA μB (𝒰.filter (fun A ↦ bit A = false)) 𝒱 l +
        rectErr μA μB (𝒰.filter (fun A ↦ bit A = true)) 𝒱 r := by
  rw [rectErr_def, ← Finset.sum_filter_add_sum_filter_not 𝒰 (fun A ↦ bit A = true)]
  have hnot : (𝒰.filter (fun A ↦ bit A = false)) = 𝒰.filter (fun A ↦ ¬ (bit A = true)) := by
    ext A; simp [Bool.not_eq_true]
  rw [add_comm, hnot, rectErr_def, rectErr_def]
  congr 1
  · refine Finset.sum_congr rfl fun A hA ↦ Finset.sum_congr rfl fun B _ ↦ ?_
    have hbit : bit A = false := Bool.not_eq_true _ ▸ (Finset.mem_filter.mp hA).2
    simp only [CommTree.reachLabel_alice, hbit, Bool.false_eq_true, ↓reduceIte]
  · refine Finset.sum_congr rfl fun A hA ↦ Finset.sum_congr rfl fun B _ ↦ ?_
    have hbit : bit A = true := (Finset.mem_filter.mp hA).2
    simp only [CommTree.reachLabel_alice, hbit, ↓reduceIte]

private lemma rectErr_bob_filter {n : ℕ} (μA μB : PMF (Finset (Fin n)))
    (𝒰 𝒱 : Finset (Finset (Fin n))) (bit : Finset (Fin n) → Bool)
    (l r : CommTree (Finset (Fin n)) (Finset (Fin n)) Bool) :
    rectErr μA μB 𝒰 𝒱 (.bob bit l r) =
      rectErr μA μB 𝒰 (𝒱.filter (fun B ↦ bit B = false)) l +
        rectErr μA μB 𝒰 (𝒱.filter (fun B ↦ bit B = true)) r := by
  have hnot : (𝒱.filter (fun B ↦ bit B = false)) = 𝒱.filter (fun B ↦ ¬ (bit B = true)) := by
    ext B; simp [Bool.not_eq_true]
  rw [rectErr_def, Finset.sum_comm]
  have hsplit :
      (∑ B ∈ 𝒱, ∑ A ∈ 𝒰,
        if (CommTree.bob bit l r).reachLabel A B =
            CommunicationComplexity.disjFn n (A, B) then 0
        else (μA A).toReal * (μB B).toReal) =
      (∑ B ∈ 𝒱.filter (fun B ↦ bit B = true), ∑ A ∈ 𝒰,
        if (CommTree.bob bit l r).reachLabel A B =
            CommunicationComplexity.disjFn n (A, B) then 0
        else (μA A).toReal * (μB B).toReal) +
      (∑ B ∈ 𝒱.filter (fun B ↦ ¬ (bit B = true)), ∑ A ∈ 𝒰,
        if (CommTree.bob bit l r).reachLabel A B =
            CommunicationComplexity.disjFn n (A, B) then 0
        else (μA A).toReal * (μB B).toReal) :=
    (Finset.sum_filter_add_sum_filter_not 𝒱 (fun B ↦ bit B = true) _).symm
  rw [hsplit, add_comm, ← hnot, rectErr_def, rectErr_def, Finset.sum_comm,
    Finset.sum_comm (s := 𝒱.filter (fun B ↦ bit B = true))]
  congr 1
  · refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B hB ↦ ?_
    have hbit : bit B = false := (Finset.mem_filter.mp hB).2
    simp only [CommTree.reachLabel_bob, hbit, Bool.false_eq_true, ↓reduceIte]
  · refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B hB ↦ ?_
    have hbit : bit B = true := (Finset.mem_filter.mp hB).2
    simp only [CommTree.reachLabel_bob, hbit, ↓reduceIte]

/-! ### Continuation state structure -/

/-- Continuation state emitted by a single round of the Nisan–Wigderson subprotocol when the
players restrict to a sub-rectangle `famA × famB` and a halved ground set `ground ⊆ X`. -/
@[ext]
structure SubState {n : ℕ} (X : Finset (Fin n)) where
  /-- Step index at which the subprotocol halted and emitted this continuation state. -/
  step : ℕ
  /-- Restricted family of Alice's input subsets. -/
  famA : Finset (Finset (Fin n))
  /-- Restricted family of Bob's input subsets. -/
  famB : Finset (Finset (Fin n))
  /-- Residual active ground set known to both players. -/
  ground : Finset (Fin n)
  /-- Inclusion of the residual ground set in `X`. -/
  ground_subset : ground ⊆ X
  /-- Halving bound `2 * ground.card ≤ X.card` on the residual ground set size. -/
  two_mul_card_le : 2 * ground.card ≤ X.card

/-! ### Coordinate projection, lifting, and conditional pushforward distributions -/

private def projX {n : ℕ} (X : Finset (Fin n)) (A : Finset (Fin n)) :
    Finset (Fin X.card) :=
  Finset.univ.filter (fun i : Fin X.card ↦ (X.equivFin.symm i).1 ∈ A)

private def liftX {n : ℕ} (X : Finset (Fin n)) (S : Finset (Fin X.card)) :
    Finset (Fin n) :=
  S.map ⟨fun i : Fin X.card ↦ (X.equivFin.symm i).1,
    fun _ _ h ↦ X.equivFin.symm.injective (Subtype.ext h)⟩

private lemma liftX_subset {n : ℕ} (X : Finset (Fin n)) (S : Finset (Fin X.card)) :
    liftX X S ⊆ X := by
  intro x hx
  rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
  exact (X.equivFin.symm i).2

private lemma liftX_projX {n : ℕ} (X A : Finset (Fin n)) :
    liftX X (projX X A) = A ∩ X := by
  ext x
  simp only [liftX, projX, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_inter]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨hi, (X.equivFin.symm i).2⟩
  · rintro ⟨hxA, hxX⟩
    refine ⟨X.equivFin ⟨x, hxX⟩, ?_,
      congrArg Subtype.val (X.equivFin.symm_apply_apply ⟨x, hxX⟩)⟩
    rw [Equiv.symm_apply_apply]
    exact hxA

private lemma mem_projX_of_mem {n : ℕ} (X A : Finset (Fin n)) {x : Fin n}
    (hxA : x ∈ A) (hxX : x ∈ X) :
    X.equivFin ⟨x, hxX⟩ ∈ projX X A := by
  simp [projX, hxA]

private lemma disjoint_inter_iff_disjoint_projX {n : ℕ} (X A B : Finset (Fin n)) :
    Disjoint (A ∩ X) (B ∩ X) ↔ Disjoint (projX X A) (projX X B) := by
  rw [Finset.disjoint_left, Finset.disjoint_left]
  constructor
  · intro h i hiA hiB
    have hA : (X.equivFin.symm i).1 ∈ A := (Finset.mem_filter.mp hiA).2
    have hB : (X.equivFin.symm i).1 ∈ B := (Finset.mem_filter.mp hiB).2
    have hX : (X.equivFin.symm i).1 ∈ X := (X.equivFin.symm i).2
    exact h (Finset.mem_inter.mpr ⟨hA, hX⟩) (Finset.mem_inter.mpr ⟨hB, hX⟩)
  · intro h x hxA hxB
    rcases Finset.mem_inter.mp hxA with ⟨hA, hX⟩
    rcases Finset.mem_inter.mp hxB with ⟨hB, _⟩
    exact h (mem_projX_of_mem X A hA hX) (mem_projX_of_mem X B hB hX)

private lemma disjoint_iff_disjoint_projX {n : ℕ} (X : Finset (Fin n))
    {A B : Finset (Fin n)} (hAB : Disjoint (A \ X) (B \ X)) :
    Disjoint A B ↔ Disjoint (projX X A) (projX X B) := by
  rw [← disjoint_inter_iff_disjoint_projX, Finset.disjoint_left, Finset.disjoint_left]
  constructor
  · intro h x hxA hxB
    exact h (Finset.mem_inter.mp hxA).1 (Finset.mem_inter.mp hxB).1
  · intro h x hxA hxB
    by_cases hxX : x ∈ X
    · exact h (Finset.mem_inter.mpr ⟨hxA, hxX⟩) (Finset.mem_inter.mpr ⟨hxB, hxX⟩)
    · exact Finset.disjoint_left.mp hAB
        (Finset.mem_sdiff.mpr ⟨hxA, hxX⟩) (Finset.mem_sdiff.mpr ⟨hxB, hxX⟩)

private lemma union_card_le_of_cross_disjoint {n : ℕ} (X : Finset (Fin n))
    (ℱ 𝒢 : Finset (Finset (Fin X.card)))
    (hFG : ∀ S ∈ ℱ, ∀ T ∈ 𝒢, Disjoint S T) :
    (liftX X (ℱ.biUnion id)).card + (liftX X (𝒢.biUnion id)).card ≤ X.card := by
  have hdisj : Disjoint (liftX X (ℱ.biUnion id)) (liftX X (𝒢.biUnion id)) := by
    rw [Finset.disjoint_left]
    intro x hxU hxV
    rcases Finset.mem_map.mp hxU with ⟨i, hi, rfl⟩
    rcases Finset.mem_map.mp hxV with ⟨j, hj, heq⟩
    have hij : i = j := X.equivFin.symm.injective (Subtype.ext heq.symm)
    subst hij
    rcases Finset.mem_biUnion.mp hi with ⟨S, hS, hiS⟩
    rcases Finset.mem_biUnion.mp hj with ⟨T, hT, hiT⟩
    exact Finset.disjoint_left.mp (hFG S hS T hT) hiS hiT
  rw [← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card (Finset.union_subset (liftX_subset X _) (liftX_subset X _))

private lemma disjoint_sdiff_liftX_left {n : ℕ} (X : Finset (Fin n))
    {ℱ₁ : Finset (Finset (Fin X.card))} {A B : Finset (Fin n)}
    (hAB : Disjoint (A \ X) (B \ X)) (hA : projX X A ∈ ℱ₁) :
    Disjoint (A \ liftX X (ℱ₁.biUnion id)) (B \ liftX X (ℱ₁.biUnion id)) := by
  rw [Finset.disjoint_left]
  intro x hxA hxB
  rcases Finset.mem_sdiff.mp hxA with ⟨hA_mem, hnotU⟩
  rcases Finset.mem_sdiff.mp hxB with ⟨hB_mem, _⟩
  by_cases hxX : x ∈ X
  · apply hnotU
    have hx_inter : x ∈ liftX X (projX X A) := by
      rw [liftX_projX]
      exact Finset.mem_inter.mpr ⟨hA_mem, hxX⟩
    rcases Finset.mem_map.mp hx_inter with ⟨i, hi, rfl⟩
    exact Finset.mem_map.mpr ⟨i, Finset.mem_biUnion.mpr ⟨projX X A, hA, hi⟩, rfl⟩
  · exact Finset.disjoint_left.mp hAB
      (Finset.mem_sdiff.mpr ⟨hA_mem, hxX⟩) (Finset.mem_sdiff.mpr ⟨hB_mem, hxX⟩)

private lemma disjoint_sdiff_liftX_right {n : ℕ} (X : Finset (Fin n))
    {𝒢₁ : Finset (Finset (Fin X.card))} {A B : Finset (Fin n)}
    (hAB : Disjoint (A \ X) (B \ X)) (hB : projX X B ∈ 𝒢₁) :
    Disjoint (A \ liftX X (𝒢₁.biUnion id)) (B \ liftX X (𝒢₁.biUnion id)) :=
  (disjoint_sdiff_liftX_left X hAB.symm hB).symm

private def liftFam {n : ℕ} (X : Finset (Fin n)) (𝒰 : Finset (Finset (Fin n)))
    (ℱ : Finset (Finset (Fin X.card))) : Finset (Finset (Fin n)) :=
  𝒰.filter (fun A ↦ projX X A ∈ ℱ)

private lemma liftFam_subset {n : ℕ} (X : Finset (Fin n)) (𝒰 : Finset (Finset (Fin n)))
    (ℱ : Finset (Finset (Fin X.card))) :
    liftFam X 𝒰 ℱ ⊆ 𝒰 :=
  Finset.filter_subset _ _

private noncomputable def condPMF {α : Type*} [Fintype α] [DecidableEq α]
    (μ : PMF α) (S : Finset α) (hS : 0 < ∑ a ∈ S, (μ a).toReal) : PMF α :=
  let Z : ℝ := ∑ a ∈ S, (μ a).toReal
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (if a ∈ S then (μ a).toReal / Z else 0)) (by
    have hnonneg : ∀ a : α, 0 ≤ if a ∈ S then (μ a).toReal / Z else 0 := by
      intro a
      split_ifs
      · exact div_nonneg ENNReal.toReal_nonneg hS.le
      · exact le_rfl
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hnonneg a)]
    have hsum : (∑ a : α, if a ∈ S then (μ a).toReal / Z else 0) = 1 := by
      rw [← Finset.sum_filter]
      have hfilt : Finset.univ.filter (fun a ↦ a ∈ S) = S := by ext a; simp
      rw [hfilt, ← Finset.sum_div, div_self hS.ne']
    rw [hsum, ENNReal.ofReal_one])

private lemma condPMF_toReal {α : Type*} [Fintype α] [DecidableEq α]
    (μ : PMF α) (S : Finset α) (hS : 0 < ∑ a ∈ S, (μ a).toReal) (a : α) :
    (condPMF μ S hS a).toReal =
      if a ∈ S then (μ a).toReal / (∑ x ∈ S, (μ x).toReal) else 0 := by
  dsimp only [condPMF]
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  split_ifs
  · exact div_nonneg ENNReal.toReal_nonneg hS.le
  · exact le_rfl

private noncomputable def pushCondPMF {n : ℕ} (X : Finset (Fin n))
    (μ : PMF (Finset (Fin n))) (𝒰 : Finset (Finset (Fin n)))
    (hμ : 0 < ∑ A ∈ 𝒰, (μ A).toReal) : PMF (Finset (Fin X.card)) :=
  let Z : ℝ := ∑ A ∈ 𝒰, (μ A).toReal
  let w : Finset (Fin X.card) → ℝ :=
    fun S ↦ ∑ A ∈ 𝒰, if projX X A = S then (μ A).toReal else 0
  PMF.ofFintype (fun S ↦ ENNReal.ofReal (w S / Z)) (by
    have hw_nonneg : ∀ S, 0 ≤ w S / Z := fun S ↦
      div_nonneg (Finset.sum_nonneg fun A _ ↦ by split_ifs <;> positivity) hμ.le
    rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ ↦ hw_nonneg S)]
    have hsum : (∑ S : Finset (Fin X.card), w S / Z) = 1 := by
      rw [← Finset.sum_div]
      have hw_sum : ∑ S : Finset (Fin X.card), w S = Z := by
        dsimp only [w, Z]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun A _ ↦ ?_
        simp
      rw [hw_sum, div_self hμ.ne']
    rw [hsum, ENNReal.ofReal_one])

private lemma pushCondPMF_toReal {n : ℕ} (X : Finset (Fin n))
    (μ : PMF (Finset (Fin n))) (𝒰 : Finset (Finset (Fin n)))
    (hμ : 0 < ∑ A ∈ 𝒰, (μ A).toReal) (S : Finset (Fin X.card)) :
    (pushCondPMF X μ 𝒰 hμ S).toReal =
      (∑ A ∈ 𝒰, if projX X A = S then (μ A).toReal else 0) / (∑ A ∈ 𝒰, (μ A).toReal) := by
  dsimp only [pushCondPMF]
  rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  exact div_nonneg (Finset.sum_nonneg fun A _ ↦ by split_ifs <;> positivity) hμ.le

private lemma sum_liftFam_fiber {n : ℕ} (X : Finset (Fin n)) (𝒰 : Finset (Finset (Fin n)))
    (ℱ : Finset (Finset (Fin X.card))) (f : Finset (Fin n) → ℝ) :
    (∑ A ∈ liftFam X 𝒰 ℱ, f A) =
      ∑ S ∈ ℱ, ∑ A ∈ 𝒰 with projX X A = S, f A := by
  dsimp only [liftFam]
  rw [← Finset.sum_fiberwise_of_maps_to (g := projX X)
    (fun A hA ↦ (Finset.mem_filter.mp hA).2)]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  congr 1
  ext A
  simp only [Finset.mem_filter]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ hS⟩, h.2⟩⟩

private lemma sum_liftFam_toReal {n : ℕ} (X : Finset (Fin n))
    (μ : PMF (Finset (Fin n))) (𝒰 : Finset (Finset (Fin n)))
    (hμ : 0 < ∑ A ∈ 𝒰, (μ A).toReal) (ℱ : Finset (Finset (Fin X.card))) :
    (∑ A ∈ liftFam X 𝒰 ℱ, (μ A).toReal) =
      (∑ A ∈ 𝒰, (μ A).toReal) * ∑ S ∈ ℱ, (pushCondPMF X μ 𝒰 hμ S).toReal := by
  rw [sum_liftFam_fiber, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [pushCondPMF_toReal, Finset.sum_filter, mul_div_cancel₀ _ hμ.ne']

private lemma sum_liftFam_disjoint_toReal {n : ℕ} (X : Finset (Fin n))
    (μA μB : PMF (Finset (Fin n))) (𝒰 𝒱 : Finset (Finset (Fin n)))
    (hμA : 0 < ∑ A ∈ 𝒰, (μA A).toReal) (hμB : 0 < ∑ B ∈ 𝒱, (μB B).toReal)
    (hdisj : ∀ A ∈ 𝒰, ∀ B ∈ 𝒱, Disjoint (A \ X) (B \ X))
    (ℱ 𝒢 : Finset (Finset (Fin X.card))) :
    (∑ A ∈ liftFam X 𝒰 ℱ, ∑ B ∈ liftFam X 𝒱 𝒢,
      if Disjoint A B then (μA A).toReal * (μB B).toReal else 0) =
    ((∑ A ∈ 𝒰, (μA A).toReal) * (∑ B ∈ 𝒱, (μB B).toReal)) *
      (∑ S ∈ ℱ, ∑ T ∈ 𝒢,
        if Disjoint S T then
          (pushCondPMF X μA 𝒰 hμA S).toReal * (pushCondPMF X μB 𝒱 hμB T).toReal
        else 0) := by
  set ZA := ∑ A ∈ 𝒰, (μA A).toReal
  set ZB := ∑ B ∈ 𝒱, (μB B).toReal
  rw [sum_liftFam_fiber, Finset.mul_sum _ _ _]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp_rw [sum_liftFam_fiber]
  rw [Finset.sum_comm, Finset.mul_sum _ _ _]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hfiber :
      (∑ A ∈ 𝒰 with projX X A = S, ∑ B ∈ 𝒱 with projX X B = T,
        if Disjoint A B then (μA A).toReal * (μB B).toReal else 0) =
      if Disjoint S T then
        (∑ A ∈ 𝒰 with projX X A = S, (μA A).toReal) *
          (∑ B ∈ 𝒱 with projX X B = T, (μB B).toReal)
      else 0 := by
    by_cases hST : Disjoint S T
    · simp only [hST, ↓reduceIte]
      symm
      rw [Finset.sum_mul _ _ _]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      rw [Finset.mul_sum _ _ _]
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      rcases Finset.mem_filter.mp hA with ⟨hA𝒰, rfl⟩
      rcases Finset.mem_filter.mp hB with ⟨hB𝒱, rfl⟩
      simp only [(disjoint_iff_disjoint_projX X (hdisj A hA𝒰 B hB𝒱)).mpr hST, ↓reduceIte]
    · simp only [hST, ↓reduceIte]
      refine Finset.sum_eq_zero fun A hA ↦ Finset.sum_eq_zero fun B hB ↦ ?_
      rcases Finset.mem_filter.mp hA with ⟨hA𝒰, rfl⟩
      rcases Finset.mem_filter.mp hB with ⟨hB𝒱, rfl⟩
      have hAB : ¬ Disjoint A B :=
        fun hd ↦ hST ((disjoint_iff_disjoint_projX X (hdisj A hA𝒰 B hB𝒱)).mp hd)
      simp [hAB]
  rw [hfiber, pushCondPMF_toReal, pushCondPMF_toReal, Finset.sum_filter, Finset.sum_filter]
  split_ifs
  · field_simp [hμA.ne', hμB.ne']; ring
  · simp


/-! ### Quantitative parameter and step-count bounds -/

private lemma card_X_bounds {m : ℕ} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (hX : 4 * Real.logb 2 (1 / ε) < (m : ℝ)) :
    5 ≤ m ∧ 1 < Real.logb 2 (1 / ε) ∧ (2 : ℝ) ^ (-(m : ℤ)) < ε / 2 ∧ ε / 2 < 1 / 2 := by
  have h2 : (2 : ℝ) < 1 / ε := by
    have h := one_div_lt_one_div_of_lt hε₀ hε₁
    linarith [show (1 : ℝ) / (1 / 2) = 2 by norm_num]
  have hL1 : 1 < Real.logb 2 (1 / ε) :=
    (Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)).symm.trans_lt
      (Real.logb_lt_logb (by norm_num) (by norm_num) h2)
  have hm4 : 4 < m := Nat.cast_lt.mp (by linarith : (4 : ℝ) < (m : ℝ))
  have h2L : (2 : ℝ) ^ (-Real.logb 2 (1 / ε)) = ε := by
    rw [Real.rpow_neg (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.mpr hε₀), one_div, inv_inv]
  have hhalf_eq : ε / 2 = (2 : ℝ) ^ (-(Real.logb 2 (1 / ε) + 1)) := by
    calc ε / 2
        = (2 : ℝ) ^ (-Real.logb 2 (1 / ε)) * (2 : ℝ) ^ (-1 : ℝ) := by
          rw [h2L, div_eq_mul_inv, Real.rpow_neg_one]
      _ = (2 : ℝ) ^ (-Real.logb 2 (1 / ε) + (-1 : ℝ)) :=
          (Real.rpow_add (by norm_num) _ _).symm
      _ = (2 : ℝ) ^ (-(Real.logb 2 (1 / ε) + 1)) := by ring_nf
  have hpow : (2 : ℝ) ^ (-(m : ℤ)) < ε / 2 := by
    rw [hhalf_eq, ← Real.rpow_intCast]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    push_cast
    linarith
  exact ⟨by omega, hL1, hpow, by linarith⟩

private lemma two_mul_le_two_pow_pred {m : ℕ} (hm : 5 ≤ m) : 2 * m ≤ 2 ^ (m - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hpow : 2 ≤ 2 ^ (k + 4) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : k + 5 - 1 = k + 4 := by omega
    have h2 : k + 1 + 5 - 1 = (k + 4) + 1 := by omega
    rw [h1] at ih
    rw [h2, pow_succ]
    omega

private lemma exp_neg_le_two_rpow_neg {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ (2 : ℝ) ^ (-x) := by
  have hlog2 : Real.log 2 ≤ 1 :=
    (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have h2pow : (2 : ℝ) ^ x ≤ Real.exp x := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    exact Real.exp_le_exp.mpr (by nlinarith)
  rw [Real.rpow_neg (by norm_num), Real.exp_neg]
  exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) x) h2pow

private lemma six_sq_le_two_pow_six_mul {k : ℕ} (hk : 1 ≤ k) :
    6 * (k + 1) ^ 2 ≤ 2 ^ (6 * k) := by
  have hk_pow : ∀ j : ℕ, j + 1 ≤ 2 ^ j := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [pow_succ]
      omega
  have hsq : (k + 1) ^ 2 ≤ 2 ^ (2 * k) := by
    calc (k + 1) ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left (hk_pow k) 2
      _ = 2 ^ (k * 2) := (pow_mul 2 k 2).symm
      _ = 2 ^ (2 * k) := by rw [mul_comm]
  have h6 : 6 ≤ 2 ^ (4 * k) := by
    calc 6 ≤ 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (4 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 6 * (k + 1) ^ 2 ≤ 2 ^ (4 * k) * 2 ^ (2 * k) := Nat.mul_le_mul h6 hsq
    _ = 2 ^ (4 * k + 2 * k) := (pow_add 2 _ _).symm
    _ = 2 ^ (6 * k) := by ring_nf

private lemma step_count_decay_bound {m t : ℕ} {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (hX : 4 * Real.logb 2 (1 / ε) < (m : ℝ))
    (ht : (2 : ℝ) ^ (15 * Real.sqrt ((m : ℝ) * Real.logb 2 (1 / ε))) ≤ (t : ℝ)) :
    let δ := (2 : ℝ) ^ (-6 * Real.sqrt ((m : ℝ) * Real.logb 2 (1 / (ε / 2))))
    0 ≤ δ ∧ δ ≤ 1 ∧ (1 - δ) ^ t ≤ ε ^ 2 / (2 : ℝ) ^ (4 * m) := by
  dsimp only
  obtain ⟨hm5, hL1, _, _⟩ := card_X_bounds hε₀ hε₁ hX
  set L := Real.logb 2 (1 / ε)
  set L' := Real.logb 2 (1 / (ε / 2))
  set S := Real.sqrt ((m : ℝ) * L)
  set S' := Real.sqrt ((m : ℝ) * L')
  set δ := (2 : ℝ) ^ (-6 * S')
  have hδ0 : 0 ≤ δ := Real.rpow_nonneg (by norm_num) _
  have hS'0 : 0 ≤ S' := Real.sqrt_nonneg _
  have hδ1 : δ ≤ 1 := by
    calc δ ≤ (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 := Real.rpow_zero 2
  have h2L : (2 : ℝ) ^ (-L) = ε := by
    rw [Real.rpow_neg (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.mpr hε₀), one_div, inv_inv]
  have hL'_eq : L' = 1 + L := by
    have hpow : (2 : ℝ) ^ (1 + L) = 1 / (ε / 2) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one,
        Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.mpr hε₀)]
      field_simp
    dsimp only [L']
    rw [← hpow, Real.logb_rpow (by norm_num) (by norm_num)]
  have hS'_le : 6 * S' ≤ 9 * S := by
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hL0 : 0 ≤ L := by linarith
    have hmul : (m : ℝ) * L' ≤ 2 * ((m : ℝ) * L) := by
      rw [hL'_eq]
      nlinarith
    have hsqrt : S' ≤ Real.sqrt 2 * S := by
      calc S' ≤ Real.sqrt (2 * ((m : ℝ) * L)) := Real.sqrt_le_sqrt hmul
        _ = Real.sqrt 2 * S := Real.sqrt_mul (by norm_num) _
    have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hS0 : 0 ≤ S := Real.sqrt_nonneg _
    nlinarith
  have hδ_ge : (2 : ℝ) ^ (-9 * S) ≤ δ :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hδt : (2 : ℝ) ^ (6 * S) ≤ δ * (t : ℝ) := by
    calc (2 : ℝ) ^ (6 * S)
        = (2 : ℝ) ^ (-9 * S + 15 * S) := by ring_nf
      _ = (2 : ℝ) ^ (-9 * S) * (2 : ℝ) ^ (15 * S) := Real.rpow_add (by norm_num) _ _
      _ ≤ δ * (t : ℝ) := mul_le_mul hδ_ge ht (Real.rpow_nonneg (by norm_num) _) hδ0
  have hexp_le : (1 - δ) ^ t ≤ Real.exp (-(2 : ℝ) ^ (6 * S)) := by
    have h1 : 1 - δ ≤ Real.exp (-δ) := by
      linarith [Real.add_one_le_exp (-δ)]
    calc (1 - δ) ^ t ≤ (Real.exp (-δ)) ^ t := pow_le_pow_left₀ (by linarith) h1 t
      _ = Real.exp ((t : ℝ) * (-δ)) := (Real.exp_nat_mul (-δ) t).symm
      _ ≤ Real.exp (-(2 : ℝ) ^ (6 * S)) := Real.exp_le_exp.mpr (by linarith)
  have hdom : 2 * L + 4 * (m : ℝ) ≤ (2 : ℝ) ^ (6 * S) := by
    set k := Nat.floor (Real.sqrt (m : ℝ))
    have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 4 ≤ m)
    have hk2 : 2 ≤ k := by
      have h2le : (2 : ℝ) ≤ Real.sqrt (m : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        exact Real.sqrt_le_sqrt (by linarith)
      exact Nat.le_floor h2le
    have hm_lt : m < (k + 1) ^ 2 := by
      have hlt : Real.sqrt (m : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hsq : (m : ℝ) < ((k : ℝ) + 1) ^ 2 := by
        calc (m : ℝ) = (Real.sqrt (m : ℝ)) ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg m)).symm
          _ < ((k : ℝ) + 1) ^ 2 := sq_lt_sq.mpr (by
              rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity)]
              exact hlt)
      exact_mod_cast hsq
    have h6m : 2 * L + 4 * (m : ℝ) ≤ 6 * (((k + 1) ^ 2 : ℕ) : ℝ) := by
      have hm_le : (m : ℝ) ≤ (((k + 1) ^ 2 : ℕ) : ℝ) := Nat.cast_le.mpr hm_lt.le
      linarith
    have hpow_nat : (6 * (((k + 1) ^ 2 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (6 * (k : ℝ)) := by
      have hnat : 6 * (k + 1) ^ 2 ≤ 2 ^ (6 * k) := six_sq_le_two_pow_six_mul (by omega)
      have hcast : (6 : ℝ) * (((k + 1) ^ 2 : ℕ) : ℝ) ≤ ((2 ^ (6 * k) : ℕ) : ℝ) := by
        rw [← Nat.cast_ofNat, ← Nat.cast_mul]
        exact Nat.cast_le.mpr hnat
      have hrhs_pow : ((2 ^ (6 * k) : ℕ) : ℝ) = (2 : ℝ) ^ (6 * (k : ℝ)) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
      rwa [hrhs_pow] at hcast
    have hk_le_S : (k : ℝ) ≤ S := by
      have hk_le : (k : ℝ) ≤ Real.sqrt (m : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
      have hm_le : (m : ℝ) ≤ (m : ℝ) * L := by nlinarith
      exact hk_le.trans (Real.sqrt_le_sqrt hm_le)
    calc 2 * L + 4 * (m : ℝ) ≤ 6 * (((k + 1) ^ 2 : ℕ) : ℝ) := h6m
      _ ≤ (2 : ℝ) ^ (6 * (k : ℝ)) := hpow_nat
      _ ≤ (2 : ℝ) ^ (6 * S) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hrhs_eq : ε ^ 2 / (2 : ℝ) ^ (4 * m) = (2 : ℝ) ^ (-(2 * L + 4 * (m : ℝ))) := by
    calc ε ^ 2 / (2 : ℝ) ^ (4 * m)
        = ((2 : ℝ) ^ (-L)) ^ 2 * ((2 : ℝ) ^ (4 * m))⁻¹ := by rw [h2L, div_eq_mul_inv]
      _ = (2 : ℝ) ^ (-L * (2 : ℝ)) * (2 : ℝ) ^ (-(4 * (m : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
          push_cast
          rfl
      _ = (2 : ℝ) ^ (-L * (2 : ℝ) + -(4 * (m : ℝ))) := (Real.rpow_add (by norm_num) _ _).symm
      _ = (2 : ℝ) ^ (-(2 * L + 4 * (m : ℝ))) := by ring_nf
  refine ⟨hδ0, hδ1, ?_⟩
  calc (1 - δ) ^ t ≤ Real.exp (-(2 : ℝ) ^ (6 * S)) := hexp_le
    _ ≤ (2 : ℝ) ^ (-(2 : ℝ) ^ (6 * S)) := exp_neg_le_two_rpow_neg (Real.rpow_nonneg (by norm_num) _)
    _ ≤ (2 : ℝ) ^ (-(2 * L + 4 * (m : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    _ = ε ^ 2 / (2 : ℝ) ^ (4 * m) := hrhs_eq.symm

private lemma rebalance_depth_bound {m t : ℕ} {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (hX : 4 * Real.logb 2 (1 / ε) < (m : ℝ))
    (ht : t = Nat.ceil ((2 : ℝ) ^ (15 * Real.sqrt ((m : ℝ) * Real.logb 2 (1 / ε))))) :
    (8 * Nat.log 2 (t + 3) + 2 : ℝ) ≤ 130 * Real.sqrt ((m : ℝ) * Real.logb 2 (1 / ε)) := by
  obtain ⟨hm5, hL1, _, _⟩ := card_X_bounds hε₀ hε₁ hX
  set L := Real.logb 2 (1 / ε)
  set S := Real.sqrt ((m : ℝ) * L)
  have hm4 : (4 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 4 < m)
  have hS2 : 2 < S := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
  have ht_lt : (t : ℝ) < (2 : ℝ) ^ (15 * S) + 1 := by
    rw [ht]
    exact Nat.ceil_lt_add_one (Real.rpow_nonneg (by norm_num) _)
  have h4_le : (4 : ℝ) ≤ (2 : ℝ) ^ (15 * S) := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (15 * S) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have ht3_lt : (t : ℝ) + 3 < (2 : ℝ) ^ (15 * S + 1) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
    linarith
  have hk_lt : (Nat.log 2 (t + 3) : ℝ) < 15 * S + 1 := by
    have hpow_nat : 2 ^ Nat.log 2 (t + 3) ≤ t + 3 :=
      Nat.pow_log_le_self 2 (by omega)
    have hpow_real : (2 : ℝ) ^ (Nat.log 2 (t + 3) : ℝ) ≤ (t : ℝ) + 3 := by
      have hcast : ((2 ^ Nat.log 2 (t + 3) : ℕ) : ℝ) ≤ ((t + 3 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hpow_nat
      push_cast at hcast
      rwa [← Real.rpow_natCast] at hcast
    by_contra hge
    push Not at hge
    have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hge
    linarith
  linarith

/-! ### Iterative rectangle extraction and rebalanced subprotocol -/

private noncomputable def extractStepRect {m : ℕ} (νA νB : PMF (Finset (Fin m))) (ε : ℝ)
    (ℱ 𝒢 : Finset (Finset (Fin m))) :
    Finset (Finset (Fin m)) × Finset (Finset (Fin m)) :=
  if h : ∃ (ℱ' 𝒢' : Finset (Finset (Fin m))),
      ℱ' ⊆ ℱ ∧ 𝒢' ⊆ 𝒢 ∧
      (2 : ℝ) ^ (-6 * Real.sqrt ((m : ℝ) * Real.logb 2 (1 / (ε / 2)))) *
        (∑ S ∈ ℱ, (νA S).toReal) ≤ ∑ S ∈ ℱ', (νA S).toReal ∧
      (2 : ℝ) ^ (-6 * Real.sqrt ((m : ℝ) * Real.logb 2 (1 / (ε / 2)))) *
        (∑ T ∈ 𝒢, (νB T).toReal) ≤ ∑ T ∈ 𝒢', (νB T).toReal ∧
      ∀ S ∈ ℱ', ∀ T ∈ 𝒢', Disjoint S T then
    (h.choose, h.choose_spec.choose)
  else
    (∅, ∅)

private lemma extractStepRect_disjoint {m : ℕ} (νA νB : PMF (Finset (Fin m))) (ε : ℝ)
    (ℱ 𝒢 : Finset (Finset (Fin m))) :
    ∀ S ∈ (extractStepRect νA νB ε ℱ 𝒢).1, ∀ T ∈ (extractStepRect νA νB ε ℱ 𝒢).2, Disjoint S T := by
  dsimp only [extractStepRect]
  split_ifs with h
  · exact h.choose_spec.choose_spec.2.2.2.2
  · intro _ hS
    exact absurd hS (Finset.notMem_empty _)

private lemma exists_step_rect {m : ℕ} (νA νB : PMF (Finset (Fin m))) {ε : ℝ}
    (hε₀ : (2 : ℝ) ^ (-(m : ℤ)) < ε / 2) (hε₁ : ε / 2 < 1 / 2)
    (ℱ 𝒢 : Finset (Finset (Fin m)))
    (hpA : 0 < ∑ S ∈ ℱ, (νA S).toReal) (hpB : 0 < ∑ T ∈ 𝒢, (νB T).toReal)
    (hnot_empty : ¬ ((∑ S ∈ ℱ, ∑ T ∈ 𝒢,
      if Disjoint S T then (νA S).toReal * (νB T).toReal else 0) ≤
      (ε / 2) * ((∑ S ∈ ℱ, (νA S).toReal) * (∑ T ∈ 𝒢, (νB T).toReal)))) :
    ∃ (ℱ' 𝒢' : Finset (Finset (Fin m))),
      ℱ' ⊆ ℱ ∧ 𝒢' ⊆ 𝒢 ∧
      (2 : ℝ) ^ (-6 * Real.sqrt ((m : ℝ) * Real.logb 2 (1 / (ε / 2)))) *
        (∑ S ∈ ℱ, (νA S).toReal) ≤ ∑ S ∈ ℱ', (νA S).toReal ∧
      (2 : ℝ) ^ (-6 * Real.sqrt ((m : ℝ) * Real.logb 2 (1 / (ε / 2)))) *
        (∑ T ∈ 𝒢, (νB T).toReal) ≤ ∑ T ∈ 𝒢', (νB T).toReal ∧
      ∀ S ∈ ℱ', ∀ T ∈ 𝒢', Disjoint S T := by
  set pA := ∑ S ∈ ℱ, (νA S).toReal
  set pB := ∑ T ∈ 𝒢, (νB T).toReal
  set νA' := condPMF νA ℱ hpA
  set νB' := condPMF νB 𝒢 hpB
  have hdisj' : ε / 2 ≤ ∑ S : Finset (Fin m), ∑ T : Finset (Fin m),
      if Disjoint S T then (νA' S).toReal * (νB' T).toReal else 0 := by
    have hsum_eq :
        (∑ S : Finset (Fin m), ∑ T : Finset (Fin m),
          if Disjoint S T then (νA' S).toReal * (νB' T).toReal else 0) =
        (∑ S ∈ ℱ, ∑ T ∈ 𝒢,
          if Disjoint S T then (νA S).toReal * (νB T).toReal else 0) / (pA * pB) := by
      have h1 : ∀ S : Finset (Fin m),
          (∑ T : Finset (Fin m),
            if Disjoint S T then (νA' S).toReal * (νB' T).toReal else 0) =
          if S ∈ ℱ then
            (∑ T ∈ 𝒢, if Disjoint S T then (νA S).toReal * (νB T).toReal else 0) / (pA * pB)
          else 0 := by
        intro S
        by_cases hS : S ∈ ℱ
        · simp only [hS, ↓reduceIte, Finset.sum_div]
          have h2 : ∀ T : Finset (Fin m),
              (if Disjoint S T then (νA' S).toReal * (νB' T).toReal else 0) =
              if T ∈ 𝒢 then
                (if Disjoint S T then (νA S).toReal * (νB T).toReal else 0) / (pA * pB)
              else 0 := by
            intro T
            by_cases hT : T ∈ 𝒢
            · simp only [hT, ↓reduceIte, νA', νB', condPMF_toReal, hS]
              split_ifs
              · ring
              · simp
            · simp [hT, νB', condPMF_toReal]
          simp_rw [h2, ← Finset.sum_filter]
          have hfilt : Finset.univ.filter (fun T ↦ T ∈ 𝒢) = 𝒢 := by ext T; simp
          rw [hfilt]
        · simp only [hS, ↓reduceIte]
          refine Finset.sum_eq_zero fun T _ ↦ ?_
          simp [νA', condPMF_toReal, hS]
      simp_rw [h1, ← Finset.sum_filter, ← Finset.sum_div]
      have hfilt : Finset.univ.filter (fun S ↦ S ∈ ℱ) = ℱ := by ext S; simp
      rw [hfilt]
    rw [hsum_eq]
    exact (le_div_iff₀ (mul_pos hpA hpB)).mpr (not_le.mp hnot_empty).le
  obtain ⟨ℱ₀, 𝒢₀, hℱ₀, h𝒢₀, hFG₀⟩ :=
    exists_disjoint_rectangle_measure_ge m νA' νB' hε₀ hε₁ hdisj'
  refine ⟨ℱ ∩ ℱ₀, 𝒢 ∩ 𝒢₀, Finset.inter_subset_left, Finset.inter_subset_left, ?_, ?_, ?_⟩
  · have hA_eq : ∑ S ∈ ℱ₀, (νA' S).toReal = (∑ S ∈ ℱ ∩ ℱ₀, (νA S).toReal) / pA := by
      have hterm : ∀ S ∈ ℱ₀,
          (νA' S).toReal = if S ∈ ℱ then (νA S).toReal / pA else 0 := fun S _ ↦
        condPMF_toReal νA ℱ hpA S
      have hfilt : ℱ₀.filter (fun S ↦ S ∈ ℱ) = ℱ ∩ ℱ₀ := by
        ext S; simp [Finset.mem_inter, and_comm]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, hfilt, ← Finset.sum_div]
    rw [hA_eq] at hℱ₀
    exact (le_div_iff₀ hpA).mp hℱ₀
  · have hB_eq : ∑ T ∈ 𝒢₀, (νB' T).toReal = (∑ T ∈ 𝒢 ∩ 𝒢₀, (νB T).toReal) / pB := by
      have hterm : ∀ T ∈ 𝒢₀,
          (νB' T).toReal = if T ∈ 𝒢 then (νB T).toReal / pB else 0 := fun T _ ↦
        condPMF_toReal νB 𝒢 hpB T
      have hfilt : 𝒢₀.filter (fun T ↦ T ∈ 𝒢) = 𝒢 ∩ 𝒢₀ := by
        ext T; simp [Finset.mem_inter, and_comm]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, hfilt, ← Finset.sum_div]
    rw [hB_eq] at h𝒢₀
    exact (le_div_iff₀ hpB).mp h𝒢₀
  · intro S hS T hT
    exact hFG₀ S (Finset.mem_inter.mp hS).2 T (Finset.mem_inter.mp hT).2

private lemma extractStepRect_spec {m : ℕ} (νA νB : PMF (Finset (Fin m))) {ε : ℝ}
    (hε₀ : (2 : ℝ) ^ (-(m : ℤ)) < ε / 2) (hε₁ : ε / 2 < 1 / 2)
    (ℱ 𝒢 : Finset (Finset (Fin m)))
    (hpA : 0 < ∑ S ∈ ℱ, (νA S).toReal) (hpB : 0 < ∑ T ∈ 𝒢, (νB T).toReal)
    (hnot_empty : ¬ ((∑ S ∈ ℱ, ∑ T ∈ 𝒢,
      if Disjoint S T then (νA S).toReal * (νB T).toReal else 0) ≤
      (ε / 2) * ((∑ S ∈ ℱ, (νA S).toReal) * (∑ T ∈ 𝒢, (νB T).toReal)))) :
    let R := extractStepRect νA νB ε ℱ 𝒢
    R.1 ⊆ ℱ ∧ R.2 ⊆ 𝒢 ∧
      (2 : ℝ) ^ (-6 * Real.sqrt ((m : ℝ) * Real.logb 2 (1 / (ε / 2)))) *
        (∑ S ∈ ℱ, (νA S).toReal) ≤ ∑ S ∈ R.1, (νA S).toReal ∧
      (2 : ℝ) ^ (-6 * Real.sqrt ((m : ℝ) * Real.logb 2 (1 / (ε / 2)))) *
        (∑ T ∈ 𝒢, (νB T).toReal) ≤ ∑ T ∈ R.2, (νB T).toReal ∧
      ∀ S ∈ R.1, ∀ T ∈ R.2, Disjoint S T := by
  have hex := exists_step_rect νA νB hε₀ hε₁ ℱ 𝒢 hpA hpB hnot_empty
  dsimp only [extractStepRect]
  simp only [hex, ↓reduceDIte]
  exact ⟨hex.choose_spec.choose_spec.1, hex.choose_spec.choose_spec.2.1,
    hex.choose_spec.choose_spec.2.2.1, hex.choose_spec.choose_spec.2.2.2.1,
    hex.choose_spec.choose_spec.2.2.2.2⟩

private noncomputable def buildLoopStep {n : ℕ} (X : Finset (Fin n))
    (𝒰 𝒱 : Finset (Finset (Fin n)))
    (νA νB : PMF (Finset (Fin X.card))) (ε : ℝ)
    (next : ℕ → Finset (Finset (Fin X.card)) → Finset (Finset (Fin X.card)) →
      CommTree (Finset (Fin n)) (Finset (Fin n)) (Bool ⊕ SubState X))
    (stepIdx : ℕ) (ℱ 𝒢 : Finset (Finset (Fin X.card))) :
    CommTree (Finset (Fin n)) (Finset (Fin n)) (Bool ⊕ SubState X) :=
  let pA := ∑ S ∈ ℱ, (νA S).toReal
  let pB := ∑ T ∈ 𝒢, (νB T).toReal
  if hp : 0 < pA ∧ 0 < pB then
    if hemp : (∑ S ∈ ℱ, ∑ T ∈ 𝒢,
        if Disjoint S T then (νA S).toReal * (νB T).toReal else 0) ≤
        (ε / 2) * (pA * pB) then
      .leaf (Sum.inl false)
    else
      let R := extractStepRect νA νB ε ℱ 𝒢
      let U := liftX X (R.1.biUnion id)
      let V := liftX X (R.2.biUnion id)
      if hU : 2 * U.card ≤ X.card then
        .alice (fun A ↦ decide (projX X A ∈ R.1))
          (next (stepIdx + 1) (ℱ \ R.1) 𝒢)
          (.leaf (Sum.inr ⟨stepIdx, liftFam X 𝒰 R.1, liftFam X 𝒱 𝒢, U,
            liftX_subset X _, hU⟩))
      else
        have hV : 2 * V.card ≤ X.card := by
          have hsum := union_card_le_of_cross_disjoint X R.1 R.2
            (extractStepRect_disjoint νA νB ε ℱ 𝒢)
          change U.card + V.card ≤ X.card at hsum
          omega
        .bob (fun B ↦ decide (projX X B ∈ R.2))
          (next (stepIdx + 1) ℱ (𝒢 \ R.2))
          (.leaf (Sum.inr ⟨stepIdx, liftFam X 𝒰 ℱ, liftFam X 𝒱 R.2, V,
            liftX_subset X _, hV⟩))
  else
    .leaf (Sum.inl false)

private noncomputable def buildLoop {n : ℕ} (X : Finset (Fin n))
    (𝒰 𝒱 : Finset (Finset (Fin n)))
    (νA νB : PMF (Finset (Fin X.card))) (ε : ℝ) :
    (rem stepIdx : ℕ) →
    Finset (Finset (Fin X.card)) → Finset (Finset (Fin X.card)) →
    CommTree (Finset (Fin n)) (Finset (Fin n)) (Bool ⊕ SubState X)
  | 0, _, _, _ => .leaf (Sum.inl false)
  | r + 1, stepIdx, ℱ, 𝒢 =>
    buildLoopStep X 𝒰 𝒱 νA νB ε (buildLoop X 𝒰 𝒱 νA νB ε r) stepIdx ℱ 𝒢

private lemma buildLoop_numLeaves {n : ℕ} (X : Finset (Fin n))
    (𝒰 𝒱 : Finset (Finset (Fin n)))
    (νA νB : PMF (Finset (Fin X.card))) (ε : ℝ) :
    ∀ (rem stepIdx : ℕ) (ℱ 𝒢 : Finset (Finset (Fin X.card))),
      (buildLoop X 𝒰 𝒱 νA νB ε rem stepIdx ℱ 𝒢).numLeaves ≤ rem + 1
  | 0, _, _, _ => by simp [buildLoop]
  | r + 1, stepIdx, ℱ, 𝒢 => by
    dsimp only [buildLoop, buildLoopStep]
    split_ifs with hp hemp hU
    · simp
    · simp only [CommTree.numLeaves_alice, CommTree.numLeaves_leaf]
      have ih := buildLoop_numLeaves X 𝒰 𝒱 νA νB ε r (stepIdx + 1)
        (ℱ \ (extractStepRect νA νB ε ℱ 𝒢).1) 𝒢
      omega
    · simp only [CommTree.numLeaves_bob, CommTree.numLeaves_leaf]
      have ih := buildLoop_numLeaves X 𝒰 𝒱 νA νB ε r (stepIdx + 1)
        ℱ (𝒢 \ (extractStepRect νA νB ε ℱ 𝒢).2)
      omega
    · simp

private lemma buildLoop_reachLabel_inr {n : ℕ} (X : Finset (Fin n))
    (𝒰 𝒱 : Finset (Finset (Fin n)))
    (hdisj : ∀ A ∈ 𝒰, ∀ B ∈ 𝒱, Disjoint (A \ X) (B \ X))
    (νA νB : PMF (Finset (Fin X.card))) (ε : ℝ) :
    ∀ (rem stepIdx : ℕ) (ℱ 𝒢 : Finset (Finset (Fin X.card)))
      (A B : Finset (Fin n)) (s : SubState X),
      A ∈ liftFam X 𝒰 ℱ → B ∈ liftFam X 𝒱 𝒢 →
      (buildLoop X 𝒰 𝒱 νA νB ε rem stepIdx ℱ 𝒢).reachLabel A B = Sum.inr s →
      A ∈ s.famA ∧ B ∈ s.famB ∧ s.famA ⊆ 𝒰 ∧ s.famB ⊆ 𝒱 ∧
        (∀ A' ∈ s.famA, ∀ B' ∈ s.famB, Disjoint (A' \ s.ground) (B' \ s.ground))
  | 0, _, _, _, _, _, _, _, _, heval => by simp [buildLoop] at heval
  | r + 1, stepIdx, ℱ, 𝒢, A, B, s, hA, hB, heval => by
    dsimp only [buildLoop, buildLoopStep] at heval
    split_ifs at heval with hp hemp hU
    · simp at heval
    · rw [CommTree.reachLabel_alice] at heval
      by_cases hmem : projX X A ∈ (extractStepRect νA νB ε ℱ 𝒢).1
      · simp only [decide_eq_true hmem, ↓reduceIte, CommTree.reachLabel_leaf,
          Sum.inr.injEq] at heval
        subst heval
        refine ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).1, hmem⟩, hB,
          liftFam_subset X 𝒰 _, liftFam_subset X 𝒱 _, ?_⟩
        intro A' hA' B' hB'
        exact disjoint_sdiff_liftX_left X
          (hdisj A' (liftFam_subset X 𝒰 _ hA') B' (liftFam_subset X 𝒱 _ hB'))
          (Finset.mem_filter.mp hA').2
      · simp only [decide_eq_false hmem, Bool.false_eq_true, ↓reduceIte] at heval
        have hA' : A ∈ liftFam X 𝒰 (ℱ \ (extractStepRect νA νB ε ℱ 𝒢).1) :=
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hA).1,
            Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hA).2, hmem⟩⟩
        exact buildLoop_reachLabel_inr X 𝒰 𝒱 hdisj νA νB ε r (stepIdx + 1)
          (ℱ \ (extractStepRect νA νB ε ℱ 𝒢).1) 𝒢 A B s hA' hB heval
    · rw [CommTree.reachLabel_bob] at heval
      by_cases hmem : projX X B ∈ (extractStepRect νA νB ε ℱ 𝒢).2
      · simp only [decide_eq_true hmem, ↓reduceIte, CommTree.reachLabel_leaf,
          Sum.inr.injEq] at heval
        subst heval
        refine ⟨hA, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hB).1, hmem⟩,
          liftFam_subset X 𝒰 _, liftFam_subset X 𝒱 _, ?_⟩
        intro A' hA' B' hB'
        exact disjoint_sdiff_liftX_right X
          (hdisj A' (liftFam_subset X 𝒰 _ hA') B' (liftFam_subset X 𝒱 _ hB'))
          (Finset.mem_filter.mp hB').2
      · simp only [decide_eq_false hmem, Bool.false_eq_true, ↓reduceIte] at heval
        have hB' : B ∈ liftFam X 𝒱 (𝒢 \ (extractStepRect νA νB ε ℱ 𝒢).2) :=
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hB).1,
            Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hB).2, hmem⟩⟩
        exact buildLoop_reachLabel_inr X 𝒰 𝒱 hdisj νA νB ε r (stepIdx + 1)
          ℱ (𝒢 \ (extractStepRect νA νB ε ℱ 𝒢).2) A B s hA hB' heval
    · simp at heval

private lemma rectErr_alice_step {n : ℕ} (X : Finset (Fin n))
    (μA μB : PMF (Finset (Fin n))) (𝒰 famB : Finset (Finset (Fin n)))
    {ℱ₁ ℱ : Finset (Finset (Fin X.card))} (hsub : ℱ₁ ⊆ ℱ)
    (l r : CommTree (Finset (Fin n)) (Finset (Fin n)) Bool) {θ : ℝ}
    (hl : rectErr μA μB (liftFam X 𝒰 (ℱ \ ℱ₁)) famB l ≤
      θ * rectMeas μA μB (liftFam X 𝒰 (ℱ \ ℱ₁)) famB)
    (hr : rectErr μA μB (liftFam X 𝒰 ℱ₁) famB r ≤
      θ * rectMeas μA μB (liftFam X 𝒰 ℱ₁) famB) :
    rectErr μA μB (liftFam X 𝒰 ℱ) famB
      (.alice (fun A ↦ decide (projX X A ∈ ℱ₁)) l r) ≤
      θ * rectMeas μA μB (liftFam X 𝒰 ℱ) famB := by
  have hff :
      (liftFam X 𝒰 ℱ).filter (fun A ↦ decide (projX X A ∈ ℱ₁) = false) =
        liftFam X 𝒰 (ℱ \ ℱ₁) := by
    ext A; simp only [liftFam, Finset.mem_filter, Finset.mem_sdiff, decide_eq_false_iff_not]; tauto
  have hft :
      (liftFam X 𝒰 ℱ).filter (fun A ↦ decide (projX X A ∈ ℱ₁) = true) =
        liftFam X 𝒰 ℱ₁ := by
    ext A; simp only [liftFam, Finset.mem_filter, decide_eq_true_eq]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, hsub h.2⟩, h.2⟩⟩
  rw [rectErr_alice_filter, hff, hft]
  have hms := rectMeas_filter_left μA μB (liftFam X 𝒰 ℱ) famB (fun A ↦ decide (projX X A ∈ ℱ₁))
  rw [hff, hft] at hms
  calc
    rectErr μA μB (liftFam X 𝒰 (ℱ \ ℱ₁)) famB l + rectErr μA μB (liftFam X 𝒰 ℱ₁) famB r
      ≤ θ * rectMeas μA μB (liftFam X 𝒰 (ℱ \ ℱ₁)) famB +
          θ * rectMeas μA μB (liftFam X 𝒰 ℱ₁) famB := add_le_add hl hr
    _ = θ * (rectMeas μA μB (liftFam X 𝒰 (ℱ \ ℱ₁)) famB +
          rectMeas μA μB (liftFam X 𝒰 ℱ₁) famB) := by ring
    _ = θ * rectMeas μA μB (liftFam X 𝒰 ℱ) famB := by rw [hms]

private lemma rectErr_bob_step {n : ℕ} (X : Finset (Fin n))
    (μA μB : PMF (Finset (Fin n))) (famA 𝒱 : Finset (Finset (Fin n)))
    {𝒢₁ 𝒢 : Finset (Finset (Fin X.card))} (hsub : 𝒢₁ ⊆ 𝒢)
    (l r : CommTree (Finset (Fin n)) (Finset (Fin n)) Bool) {θ : ℝ}
    (hl : rectErr μA μB famA (liftFam X 𝒱 (𝒢 \ 𝒢₁)) l ≤
      θ * rectMeas μA μB famA (liftFam X 𝒱 (𝒢 \ 𝒢₁)))
    (hr : rectErr μA μB famA (liftFam X 𝒱 𝒢₁) r ≤
      θ * rectMeas μA μB famA (liftFam X 𝒱 𝒢₁)) :
    rectErr μA μB famA (liftFam X 𝒱 𝒢)
      (.bob (fun B ↦ decide (projX X B ∈ 𝒢₁)) l r) ≤
      θ * rectMeas μA μB famA (liftFam X 𝒱 𝒢) := by
  have hff :
      (liftFam X 𝒱 𝒢).filter (fun B ↦ decide (projX X B ∈ 𝒢₁) = false) =
        liftFam X 𝒱 (𝒢 \ 𝒢₁) := by
    ext B; simp only [liftFam, Finset.mem_filter, Finset.mem_sdiff, decide_eq_false_iff_not]; tauto
  have hft :
      (liftFam X 𝒱 𝒢).filter (fun B ↦ decide (projX X B ∈ 𝒢₁) = true) =
        liftFam X 𝒱 𝒢₁ := by
    ext B; simp only [liftFam, Finset.mem_filter, decide_eq_true_eq]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, hsub h.2⟩, h.2⟩⟩
  rw [rectErr_bob_filter, hff, hft]
  have hms := rectMeas_filter_right μA μB famA (liftFam X 𝒱 𝒢) (fun B ↦ decide (projX X B ∈ 𝒢₁))
  rw [hff, hft] at hms
  calc
    rectErr μA μB famA (liftFam X 𝒱 (𝒢 \ 𝒢₁)) l + rectErr μA μB famA (liftFam X 𝒱 𝒢₁) r
      ≤ θ * rectMeas μA μB famA (liftFam X 𝒱 (𝒢 \ 𝒢₁)) +
          θ * rectMeas μA μB famA (liftFam X 𝒱 𝒢₁) := add_le_add hl hr
    _ = θ * (rectMeas μA μB famA (liftFam X 𝒱 (𝒢 \ 𝒢₁)) +
          rectMeas μA μB famA (liftFam X 𝒱 𝒢₁)) := by ring
    _ = θ * rectMeas μA μB famA (liftFam X 𝒱 𝒢) := by rw [hms]

private lemma sdiff_prod_le {α β : Type*} [DecidableEq α] (νA : PMF α) (νB : PMF β)
    {ℱ₁ ℱ : Finset α} {𝒢 : Finset β} {δ : ℝ} {k : ℕ}
    (hsub : ℱ₁ ⊆ ℱ) (hδ1 : δ ≤ 1)
    (hδ_le : δ * ∑ S ∈ ℱ, (νA S).toReal ≤ ∑ S ∈ ℱ₁, (νA S).toReal)
    (hmeas : (∑ S ∈ ℱ, (νA S).toReal) * (∑ T ∈ 𝒢, (νB T).toReal) ≤ (1 - δ) ^ k) :
    (∑ S ∈ ℱ \ ℱ₁, (νA S).toReal) * (∑ T ∈ 𝒢, (νB T).toReal) ≤ (1 - δ) ^ (k + 1) := by
  have hsum_sdiff := Finset.sum_sdiff (f := fun S ↦ (νA S).toReal) hsub
  have hle_left : ∑ S ∈ ℱ \ ℱ₁, (νA S).toReal ≤ (1 - δ) * ∑ S ∈ ℱ, (νA S).toReal := by linarith
  have hpB_nn : 0 ≤ ∑ T ∈ 𝒢, (νB T).toReal := Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  calc
    (∑ S ∈ ℱ \ ℱ₁, (νA S).toReal) * (∑ T ∈ 𝒢, (νB T).toReal)
      ≤ ((1 - δ) * ∑ S ∈ ℱ, (νA S).toReal) * (∑ T ∈ 𝒢, (νB T).toReal) :=
        mul_le_mul_of_nonneg_right hle_left hpB_nn
    _ = (1 - δ) * ((∑ S ∈ ℱ, (νA S).toReal) * (∑ T ∈ 𝒢, (νB T).toReal)) := by ring
    _ ≤ (1 - δ) * (1 - δ) ^ k := mul_le_mul_of_nonneg_left hmeas (by linarith)
    _ = (1 - δ) ^ (k + 1) := by rw [pow_succ']

private lemma rectMeas_liftFam_le {n : ℕ} (X : Finset (Fin n))
    (μA μB : PMF (Finset (Fin n))) (𝒰 𝒱 : Finset (Finset (Fin n)))
    (ℱ 𝒢 : Finset (Finset (Fin X.card))) :
    rectMeas μA μB (liftFam X 𝒰 ℱ) (liftFam X 𝒱 𝒢) ≤ rectMeas μA μB 𝒰 𝒱 := by
  rw [rectMeas_def, rectMeas_def]
  exact mul_le_mul
    (Finset.sum_le_sum_of_subset_of_nonneg (liftFam_subset X 𝒰 ℱ)
      fun _ _ _ ↦ ENNReal.toReal_nonneg)
    (Finset.sum_le_sum_of_subset_of_nonneg (liftFam_subset X 𝒱 𝒢)
      fun _ _ _ ↦ ENNReal.toReal_nonneg)
    (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

private lemma buildLoop_rectErr {n : ℕ} (X : Finset (Fin n))
    (μA μB : PMF (Finset (Fin n))) (𝒰 𝒱 : Finset (Finset (Fin n)))
    (hμA : 0 < ∑ A ∈ 𝒰, (μA A).toReal) (hμB : 0 < ∑ B ∈ 𝒱, (μB B).toReal)
    (hdisj : ∀ A ∈ 𝒰, ∀ B ∈ 𝒱, Disjoint (A \ X) (B \ X))
    (νA νB : PMF (Finset (Fin X.card)))
    (hνA_pull : ∀ ℱ, (∑ A ∈ liftFam X 𝒰 ℱ, (μA A).toReal) =
      (∑ A ∈ 𝒰, (μA A).toReal) * ∑ S ∈ ℱ, (νA S).toReal)
    (hνB_pull : ∀ 𝒢, (∑ B ∈ liftFam X 𝒱 𝒢, (μB B).toReal) =
      (∑ B ∈ 𝒱, (μB B).toReal) * ∑ T ∈ 𝒢, (νB T).toReal)
    (hν_disj : ∀ ℱ 𝒢,
      (∑ A ∈ liftFam X 𝒰 ℱ, ∑ B ∈ liftFam X 𝒱 𝒢,
        if Disjoint A B then (μA A).toReal * (μB B).toReal else 0) =
      ((∑ A ∈ 𝒰, (μA A).toReal) * (∑ B ∈ 𝒱, (μB B).toReal)) *
        (∑ S ∈ ℱ, ∑ T ∈ 𝒢, if Disjoint S T then (νA S).toReal * (νB T).toReal else 0))
    {ε θ : ℝ} (hε₀ : (2 : ℝ) ^ (-(X.card : ℤ)) < ε / 2) (hε₁ : ε / 2 < 1 / 2)
    (hθ : ε / 2 ≤ θ)
    (K : SubState X → CommTree (Finset (Fin n)) (Finset (Fin n)) Bool)
    (hK : ∀ s : SubState X, s.famA ⊆ 𝒰 → s.famB ⊆ 𝒱 →
      (∀ A' ∈ s.famA, ∀ B' ∈ s.famB, Disjoint (A' \ s.ground) (B' \ s.ground)) →
      rectErr μA μB s.famA s.famB (K s) ≤ θ * rectMeas μA μB s.famA s.famB)
    (A₀ B₀ : Finset (Finset (Fin X.card)))
    (hA₀ : ∀ S ∈ A₀, ε / (2 : ℝ) ^ (2 * X.card) < (νA S).toReal)
    (hB₀ : ∀ T ∈ B₀, ε / (2 : ℝ) ^ (2 * X.card) < (νB T).toReal)
    (t : ℕ)
    (ht_bound : (1 - (2 : ℝ) ^ (-6 * Real.sqrt ((X.card : ℝ) *
      Real.logb 2 (1 / (ε / 2))))) ^ t ≤ ε ^ 2 / (2 : ℝ) ^ (4 * X.card)) :
    ∀ (rem stepIdx : ℕ) (ℱ 𝒢 : Finset (Finset (Fin X.card))),
      stepIdx + rem = t →
      ℱ ⊆ A₀ → 𝒢 ⊆ B₀ →
      (∑ S ∈ ℱ, (νA S).toReal) * (∑ T ∈ 𝒢, (νB T).toReal) ≤
        (1 - (2 : ℝ) ^ (-6 * Real.sqrt ((X.card : ℝ) * Real.logb 2 (1 / (ε / 2))))) ^ stepIdx →
      rectErr μA μB (liftFam X 𝒰 ℱ) (liftFam X 𝒱 𝒢)
        ((buildLoop X 𝒰 𝒱 νA νB ε rem stepIdx ℱ 𝒢).bind
          (Sum.elim CommTree.leaf K)) ≤
        θ * rectMeas μA μB (liftFam X 𝒰 ℱ) (liftFam X 𝒱 𝒢) := by
  set δ := (2 : ℝ) ^ (-6 * Real.sqrt ((X.card : ℝ) * Real.logb 2 (1 / (ε / 2))))
  set cont := Sum.elim (CommTree.leaf : Bool →
    CommTree (Finset (Fin n)) (Finset (Fin n)) Bool) K
  have hε_pos : 0 < ε := by linarith [lt_trans (zpow_pos (by norm_num) (-(X.card : ℤ))) hε₀]
  have hδ1 : δ ≤ 1 := (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (by have := Real.sqrt_nonneg ((X.card : ℝ) * Real.logb 2 (1 / (ε / 2))); linarith)).trans_eq
    (Real.rpow_zero 2)
  intro rem
  induction rem with
  | zero =>
    intro stepIdx ℱ 𝒢 hrem hℱ h𝒢 hmeas
    have hstep : stepIdx = t := by omega
    subst hstep
    have hle_eps : (∑ S ∈ ℱ, (νA S).toReal) * (∑ T ∈ 𝒢, (νB T).toReal) ≤
        ε ^ 2 / (2 : ℝ) ^ (4 * X.card) :=
      hmeas.trans ht_bound
    have hemp_or : ℱ = ∅ ∨ 𝒢 = ∅ := by
      by_contra hne; push Not at hne
      obtain ⟨S, hS⟩ := hne.1; obtain ⟨T, hT⟩ := hne.2
      have hpos : 0 < ε / (2 : ℝ) ^ (2 * X.card) := by positivity
      have hprod_lt : ε ^ 2 / (2 : ℝ) ^ (4 * X.card) < (νA S).toReal * (νB T).toReal := by
        have heq : ε ^ 2 / (2 : ℝ) ^ (4 * X.card) =
            (ε / (2 : ℝ) ^ (2 * X.card)) * (ε / (2 : ℝ) ^ (2 * X.card)) := by
          rw [div_mul_div_comm, sq, ← pow_add]; ring_nf
        rw [heq]
        exact mul_lt_mul'' (hA₀ S (hℱ hS)) (hB₀ T (h𝒢 hT)) hpos.le hpos.le
      have hprod_le : (νA S).toReal * (νB T).toReal ≤
          (∑ S' ∈ ℱ, (νA S').toReal) * (∑ T' ∈ 𝒢, (νB T').toReal) :=
        mul_le_mul (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) hS)
          (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) hT)
          ENNReal.toReal_nonneg (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
      linarith
    have hmeas0 : rectMeas μA μB (liftFam X 𝒰 ℱ) (liftFam X 𝒱 𝒢) = 0 := by
      rcases hemp_or with rfl | rfl <;> simp [liftFam, rectMeas_def]
    rw [hmeas0, mul_zero]
    exact (rectErr_le_rectMeas μA μB _ _ _).trans hmeas0.le
  | succ r ih =>
    intro stepIdx ℱ 𝒢 hrem hℱ h𝒢 hmeas
    dsimp only [buildLoop, buildLoopStep]
    split_ifs with hp hemp hU
    · rw [CommTree.bind_leaf]
      simp only [cont, Sum.elim_inl]
      have herr_eq :
          rectErr μA μB (liftFam X 𝒰 ℱ) (liftFam X 𝒱 𝒢) (.leaf false) =
            ∑ A ∈ liftFam X 𝒰 ℱ, ∑ B ∈ liftFam X 𝒱 𝒢,
              if Disjoint A B then (μA A).toReal * (μB B).toReal else 0 := by
        rw [rectErr_def]
        refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
        rw [CommTree.reachLabel_leaf, CommunicationComplexity.disjFn_apply]
        by_cases h : Disjoint A B <;> simp [h]
      rw [herr_eq, hν_disj ℱ 𝒢]
      have hrect_eq :
          rectMeas μA μB (liftFam X 𝒰 ℱ) (liftFam X 𝒱 𝒢) =
            ((∑ A ∈ 𝒰, (μA A).toReal) * (∑ B ∈ 𝒱, (μB B).toReal)) *
              ((∑ S ∈ ℱ, (νA S).toReal) * (∑ T ∈ 𝒢, (νB T).toReal)) := by
        rw [rectMeas_def, hνA_pull ℱ, hνB_pull 𝒢]; ring
      calc
        ((∑ A ∈ 𝒰, (μA A).toReal) * (∑ B ∈ 𝒱, (μB B).toReal)) *
            (∑ S ∈ ℱ, ∑ T ∈ 𝒢,
              if Disjoint S T then (νA S).toReal * (νB T).toReal else 0)
          ≤ ((∑ A ∈ 𝒰, (μA A).toReal) * (∑ B ∈ 𝒱, (μB B).toReal)) *
              ((ε / 2) * ((∑ S ∈ ℱ, (νA S).toReal) * (∑ T ∈ 𝒢, (νB T).toReal))) :=
            mul_le_mul_of_nonneg_left hemp (mul_nonneg hμA.le hμB.le)
        _ = (ε / 2) * rectMeas μA μB (liftFam X 𝒰 ℱ) (liftFam X 𝒱 𝒢) := by rw [hrect_eq]; ring
        _ ≤ θ * rectMeas μA μB (liftFam X 𝒰 ℱ) (liftFam X 𝒱 𝒢) :=
            mul_le_mul_of_nonneg_right hθ (rectMeas_nonneg μA μB _ _)
    · have hspec := extractStepRect_spec νA νB hε₀ hε₁ ℱ 𝒢 hp.1 hp.2 hemp
      rw [CommTree.bind_alice, CommTree.bind_leaf]
      simp only [cont, Sum.elim_inr]
      have hmeas_next := sdiff_prod_le νA νB hspec.1 hδ1 hspec.2.2.1 hmeas
      exact rectErr_alice_step X μA μB 𝒰 (liftFam X 𝒱 𝒢) hspec.1 _ _
        (ih (stepIdx + 1) (ℱ \ (extractStepRect νA νB ε ℱ 𝒢).1) 𝒢
          (by omega) (Finset.sdiff_subset.trans hℱ) h𝒢 hmeas_next)
        (hK ⟨stepIdx, liftFam X 𝒰 (extractStepRect νA νB ε ℱ 𝒢).1, liftFam X 𝒱 𝒢,
          liftX X ((extractStepRect νA νB ε ℱ 𝒢).1.biUnion id),
          liftX_subset X _, hU⟩ (liftFam_subset X 𝒰 _) (liftFam_subset X 𝒱 𝒢)
          (fun A' hA' B' hB' ↦ disjoint_sdiff_liftX_left X
            (hdisj A' (liftFam_subset X 𝒰 _ hA') B' (liftFam_subset X 𝒱 𝒢 hB'))
            (Finset.mem_filter.mp hA').2))
    · have hspec := extractStepRect_spec νA νB hε₀ hε₁ ℱ 𝒢 hp.1 hp.2 hemp
      rw [CommTree.bind_bob, CommTree.bind_leaf]
      simp only [cont, Sum.elim_inr]
      have hmeas_next :
          (∑ S ∈ ℱ, (νA S).toReal) *
            (∑ T ∈ 𝒢 \ (extractStepRect νA νB ε ℱ 𝒢).2, (νB T).toReal) ≤
            (1 - δ) ^ (stepIdx + 1) := by
        rw [mul_comm]
        exact sdiff_prod_le νB νA hspec.2.1 hδ1 hspec.2.2.2.1 (by rwa [mul_comm])
      have hV : 2 * (liftX X ((extractStepRect νA νB ε ℱ 𝒢).2.biUnion id)).card ≤ X.card := by
        have hsum := union_card_le_of_cross_disjoint X
          (extractStepRect νA νB ε ℱ 𝒢).1 (extractStepRect νA νB ε ℱ 𝒢).2
          (extractStepRect_disjoint νA νB ε ℱ 𝒢)
        omega
      exact rectErr_bob_step X μA μB (liftFam X 𝒰 ℱ) 𝒱 hspec.2.1 _ _
        (ih (stepIdx + 1) ℱ (𝒢 \ (extractStepRect νA νB ε ℱ 𝒢).2)
          (by omega) hℱ (Finset.sdiff_subset.trans h𝒢) hmeas_next)
        (hK ⟨stepIdx, liftFam X 𝒰 ℱ, liftFam X 𝒱 (extractStepRect νA νB ε ℱ 𝒢).2,
          liftX X ((extractStepRect νA νB ε ℱ 𝒢).2.biUnion id),
          liftX_subset X _, hV⟩ (liftFam_subset X 𝒰 ℱ) (liftFam_subset X 𝒱 _)
          (fun A' hA' B' hB' ↦ disjoint_sdiff_liftX_right X
            (hdisj A' (liftFam_subset X 𝒰 ℱ hA') B' (liftFam_subset X 𝒱 _ hB'))
            (Finset.mem_filter.mp hB').2))
    · rw [CommTree.bind_leaf]
      simp only [cont, Sum.elim_inl]
      have hpA_nonneg : 0 ≤ ∑ S ∈ ℱ, (νA S).toReal :=
        Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
      have hpB_nonneg : 0 ≤ ∑ T ∈ 𝒢, (νB T).toReal :=
        Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
      have hzero : (∑ S ∈ ℱ, (νA S).toReal) * (∑ T ∈ 𝒢, (νB T).toReal) = 0 := by
        by_cases hA0 : 0 < ∑ S ∈ ℱ, (νA S).toReal
        · simp [show ∑ T ∈ 𝒢, (νB T).toReal = 0 by linarith [not_lt.mp fun hlt ↦ hp ⟨hA0, hlt⟩]]
        · simp [show ∑ S ∈ ℱ, (νA S).toReal = 0 by linarith]
      have hmeas0 : rectMeas μA μB (liftFam X 𝒰 ℱ) (liftFam X 𝒱 𝒢) = 0 := by
        rw [rectMeas_def, hνA_pull ℱ, hνB_pull 𝒢]
        calc
          ((∑ A ∈ 𝒰, (μA A).toReal) * ∑ S ∈ ℱ, (νA S).toReal) *
              ((∑ B ∈ 𝒱, (μB B).toReal) * ∑ T ∈ 𝒢, (νB T).toReal)
            = ((∑ A ∈ 𝒰, (μA A).toReal) * (∑ B ∈ 𝒱, (μB B).toReal)) *
                ((∑ S ∈ ℱ, (νA S).toReal) * (∑ T ∈ 𝒢, (νB T).toReal)) := by ring
          _ = 0 := by rw [hzero, mul_zero]
      rw [hmeas0, mul_zero]
      exact (rectErr_le_rectMeas μA μB _ _ _).trans hmeas0.le

private lemma sum_filter_le_two_pow_mul {m : ℕ} (ν : PMF (Finset (Fin m)))
    {ε : ℝ} (hε : 0 < ε) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ (ν S).toReal ≤ ε / (2 : ℝ) ^ (2 * m)),
      (ν S).toReal) ≤ ε / (2 : ℝ) ^ m := by
  set low := Finset.univ.filter (fun S : Finset (Fin m) ↦ (ν S).toReal ≤ ε / (2 : ℝ) ^ (2 * m))
  calc
    ∑ S ∈ low, (ν S).toReal
      ≤ ∑ _S ∈ low, (ε / (2 : ℝ) ^ (2 * m)) :=
        Finset.sum_le_sum fun S hS ↦ (Finset.mem_filter.mp hS).2
    _ = (low.card : ℝ) * (ε / (2 : ℝ) ^ (2 * m)) := by simp
    _ ≤ (2 : ℝ) ^ m * (ε / (2 : ℝ) ^ (2 * m)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hcard : low.card ≤ 2 ^ m := (Finset.card_le_univ _).trans_eq
          (by rw [Fintype.card_finset, Fintype.card_fin])
        exact_mod_cast hcard
    _ = ε / (2 : ℝ) ^ m := by
        rw [mul_div_assoc', two_mul, pow_add, mul_div_mul_left _ _ (by positivity)]

/-- Single-round Nisan–Wigderson subprotocol for set disjointness under product distributions:
given `ε ∈ (0, 1 / 2)` and a ground set `X` with `4 * logb 2 (1 / ε) < X.card` such that
`A \ X` and `B \ X` are disjoint on `𝒰 × 𝒱`, there exists a deterministic communication tree
`T` of depth at most `130 * √(X.card * logb 2 (1 / ε))` that either outputs a Boolean answer
directly or outputs a valid continuation state `s : SubState X` with `2 * s.ground.card ≤ X.card`,
incurring at most an additive `(ε / (2 * X.card)) * rectMeas μA μB 𝒰 𝒱` error relative to any
continuation family `K` of error rate at most `θ ≥ ε / 2`. -/
theorem exists_nw_subprotocol {n : ℕ} (μA μB : PMF (Finset (Fin n)))
    (𝒰 𝒱 : Finset (Finset (Fin n))) (X : Finset (Fin n)) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1 / 2)
    (hX : 4 * Real.logb 2 (1 / ε) < (X.card : ℝ))
    (hμA : 0 < ∑ A ∈ 𝒰, (μA A).toReal)
    (hμB : 0 < ∑ B ∈ 𝒱, (μB B).toReal)
    (hdisj : ∀ A ∈ 𝒰, ∀ B ∈ 𝒱, Disjoint (A \ X) (B \ X)) :
    ∃ T : CommTree (Finset (Fin n)) (Finset (Fin n)) (Bool ⊕ SubState X),
      (T.depth : ℝ) ≤ 130 * Real.sqrt ((X.card : ℝ) * Real.logb 2 (1 / ε)) ∧
      (∀ A ∈ 𝒰, ∀ B ∈ 𝒱, ∀ s : SubState X, T.reachLabel A B = Sum.inr s →
        A ∈ s.famA ∧ B ∈ s.famB ∧ s.famA ⊆ 𝒰 ∧ s.famB ⊆ 𝒱 ∧
        (∀ A' ∈ s.famA, ∀ B' ∈ s.famB, Disjoint (A' \ s.ground) (B' \ s.ground))) ∧
      (∀ (K : SubState X → CommTree (Finset (Fin n)) (Finset (Fin n)) Bool) (θ : ℝ),
        ε / 2 ≤ θ →
        (∀ s : SubState X, s.famA ⊆ 𝒰 → s.famB ⊆ 𝒱 →
          (∀ A' ∈ s.famA, ∀ B' ∈ s.famB, Disjoint (A' \ s.ground) (B' \ s.ground)) →
          rectErr μA μB s.famA s.famB (K s) ≤ θ * rectMeas μA μB s.famA s.famB) →
        rectErr μA μB 𝒰 𝒱 (T.bind (Sum.elim CommTree.leaf K)) ≤
          (θ + ε / (2 * (X.card : ℝ))) * rectMeas μA μB 𝒰 𝒱) := by
  obtain ⟨hm5, _, hε_low, hε_high⟩ := card_X_bounds hε₀ hε₁ hX
  obtain ⟨νA, νB, hνA_pull, hνB_pull, hν_disj⟩ :
      ∃ (νA νB : PMF (Finset (Fin X.card))),
        (∀ ℱ, (∑ A ∈ liftFam X 𝒰 ℱ, (μA A).toReal) =
          (∑ A ∈ 𝒰, (μA A).toReal) * ∑ S ∈ ℱ, (νA S).toReal) ∧
        (∀ 𝒢, (∑ B ∈ liftFam X 𝒱 𝒢, (μB B).toReal) =
          (∑ B ∈ 𝒱, (μB B).toReal) * ∑ T ∈ 𝒢, (νB T).toReal) ∧
        (∀ ℱ 𝒢,
          (∑ A ∈ liftFam X 𝒰 ℱ, ∑ B ∈ liftFam X 𝒱 𝒢,
            if Disjoint A B then (μA A).toReal * (μB B).toReal else 0) =
          ((∑ A ∈ 𝒰, (μA A).toReal) * (∑ B ∈ 𝒱, (μB B).toReal)) *
            (∑ S ∈ ℱ, ∑ T ∈ 𝒢, if Disjoint S T then (νA S).toReal * (νB T).toReal else 0)) :=
    ⟨pushCondPMF X μA 𝒰 hμA, pushCondPMF X μB 𝒱 hμB,
      sum_liftFam_toReal X μA 𝒰 hμA, sum_liftFam_toReal X μB 𝒱 hμB,
      sum_liftFam_disjoint_toReal X μA μB 𝒰 𝒱 hμA hμB hdisj⟩
  let lowA := Finset.univ.filter (fun S : Finset (Fin X.card) ↦
    (νA S).toReal ≤ ε / (2 : ℝ) ^ (2 * X.card))
  let lowB := Finset.univ.filter (fun T : Finset (Fin X.card) ↦
    (νB T).toReal ≤ ε / (2 : ℝ) ^ (2 * X.card))
  let A₀ := Finset.univ.filter (fun S : Finset (Fin X.card) ↦
    ε / (2 : ℝ) ^ (2 * X.card) < (νA S).toReal)
  let B₀ := Finset.univ.filter (fun T : Finset (Fin X.card) ↦
    ε / (2 : ℝ) ^ (2 * X.card) < (νB T).toReal)
  let t := Nat.ceil ((2 : ℝ) ^ (15 * Real.sqrt ((X.card : ℝ) * Real.logb 2 (1 / ε))))
  let loopTree := buildLoop X 𝒰 𝒱 νA νB ε t 0 A₀ B₀
  let rawSubTree : CommTree (Finset (Fin n)) (Finset (Fin n)) (Bool ⊕ SubState X) :=
    .alice (fun A ↦ decide (projX X A ∈ lowA))
      (.bob (fun B ↦ decide (projX X B ∈ lowB)) loopTree (.leaf (Sum.inl false)))
      (.leaf (Sum.inl false))
  refine ⟨rawSubTree.rebalance, ?_, ?_, ?_⟩
  · have hleaves : rawSubTree.numLeaves ≤ t + 3 := by
      dsimp only [rawSubTree, loopTree]
      simp only [CommTree.numLeaves_alice, CommTree.numLeaves_bob, CommTree.numLeaves_leaf]
      have hloop := buildLoop_numLeaves X 𝒰 𝒱 νA νB ε t 0 A₀ B₀
      omega
    have hdepth_real : (rawSubTree.rebalance.depth : ℝ) ≤ (8 * Nat.log 2 (t + 3) + 2 : ℝ) := by
      exact_mod_cast rawSubTree.rebalance_depth_le.trans (by gcongr)
    exact hdepth_real.trans (rebalance_depth_bound hε₀ hε₁ hX rfl)
  · intro A hA B hB s heval
    rw [CommTree.rebalance_reachLabel] at heval
    dsimp only [rawSubTree] at heval
    rw [CommTree.reachLabel_alice] at heval
    by_cases hlowA : projX X A ∈ lowA
    · simp [hlowA] at heval
    · simp only [decide_eq_false hlowA, Bool.false_eq_true, ↓reduceIte,
        CommTree.reachLabel_bob] at heval
      by_cases hlowB : projX X B ∈ lowB
      · simp [hlowB] at heval
      · simp only [decide_eq_false hlowB, Bool.false_eq_true, ↓reduceIte] at heval
        have hA₀ : A ∈ liftFam X 𝒰 A₀ := Finset.mem_filter.mpr
          ⟨hA, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            not_le.mp fun hle ↦ hlowA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)⟩⟩
        have hB₀ : B ∈ liftFam X 𝒱 B₀ := Finset.mem_filter.mpr
          ⟨hB, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            not_le.mp fun hle ↦ hlowB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)⟩⟩
        exact buildLoop_reachLabel_inr X 𝒰 𝒱 hdisj νA νB ε t 0 A₀ B₀ A B s hA₀ hB₀ heval
  · intro K θ hθ hK
    let cont := Sum.elim (CommTree.leaf : Bool →
      CommTree (Finset (Fin n)) (Finset (Fin n)) Bool) K
    have hrebal_err :
        rectErr μA μB 𝒰 𝒱 (rawSubTree.rebalance.bind cont) =
          rectErr μA μB 𝒰 𝒱 (rawSubTree.bind cont) := by
      rw [rectErr_def, rectErr_def]
      refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun B _ ↦ ?_
      simp only [CommTree.reachLabel_bind, CommTree.rebalance_reachLabel]
    rw [hrebal_err]
    have hdecay := step_count_decay_bound hε₀ hε₁ hX
      (Nat.le_ceil ((2 : ℝ) ^ (15 * Real.sqrt ((X.card : ℝ) * Real.logb 2 (1 / ε)))))
    dsimp only at hdecay
    have hloop_err :
        rectErr μA μB (liftFam X 𝒰 A₀) (liftFam X 𝒱 B₀) (loopTree.bind cont) ≤
          θ * rectMeas μA μB (liftFam X 𝒰 A₀) (liftFam X 𝒱 B₀) := by
      refine buildLoop_rectErr X μA μB 𝒰 𝒱 hμA hμB hdisj νA νB hνA_pull hνB_pull hν_disj
        hε_low hε_high hθ K hK A₀ B₀ (fun S hS ↦ (Finset.mem_filter.mp hS).2)
        (fun T hT ↦ (Finset.mem_filter.mp hT).2) t hdecay.2.2 t 0 A₀ B₀
        (zero_add t) Finset.Subset.rfl Finset.Subset.rfl ?_
      simp only [pow_zero]
      have h1 : ∑ S ∈ A₀, (νA S).toReal ≤ 1 :=
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans
          (PMF.sum_toReal_eq_one νA).le
      have h2 : ∑ T ∈ B₀, (νB T).toReal ≤ 1 :=
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg).trans
          (PMF.sum_toReal_eq_one νB).le
      exact (mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
        zero_le_one).trans_eq (one_mul 1)
    have hlowA_sum : (∑ S ∈ lowA, (νA S).toReal) ≤ ε / (2 : ℝ) ^ X.card :=
      sum_filter_le_two_pow_mul νA hε₀
    have hlowB_sum : (∑ T ∈ lowB, (νB T).toReal) ≤ ε / (2 : ℝ) ^ X.card :=
      sum_filter_le_two_pow_mul νB hε₀
    have hfiltA_false : 𝒰.filter (fun A ↦ decide (projX X A ∈ lowA) = false) = liftFam X 𝒰 A₀ := by
      ext A; simp only [liftFam, A₀, lowA, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_false_iff_not, not_le]
    have hfiltA_true : 𝒰.filter (fun A ↦ decide (projX X A ∈ lowA) = true) = liftFam X 𝒰 lowA := by
      ext A; simp only [liftFam, Finset.mem_filter, decide_eq_true_eq]
    have hfiltB_false : 𝒱.filter (fun B ↦ decide (projX X B ∈ lowB) = false) = liftFam X 𝒱 B₀ := by
      ext B; simp only [liftFam, B₀, lowB, Finset.mem_filter, Finset.mem_univ, true_and,
        decide_eq_false_iff_not, not_le]
    have hfiltB_true : 𝒱.filter (fun B ↦ decide (projX X B ∈ lowB) = true) = liftFam X 𝒱 lowB := by
      ext B; simp only [liftFam, Finset.mem_filter, decide_eq_true_eq]
    have hsplit :
        rectErr μA μB 𝒰 𝒱 (rawSubTree.bind cont) =
          rectErr μA μB (liftFam X 𝒰 A₀) (liftFam X 𝒱 B₀) (loopTree.bind cont) +
          rectErr μA μB (liftFam X 𝒰 A₀) (liftFam X 𝒱 lowB) (.leaf false) +
          rectErr μA μB (liftFam X 𝒰 lowA) 𝒱 (.leaf false) := by
      dsimp only [rawSubTree]
      rw [CommTree.bind_alice, CommTree.bind_leaf, CommTree.bind_bob, CommTree.bind_leaf]
      simp only [cont, Sum.elim_inl]
      rw [rectErr_alice_filter, rectErr_bob_filter,
        hfiltA_false, hfiltA_true, hfiltB_false, hfiltB_true]
    have htermA :
        rectErr μA μB (liftFam X 𝒰 lowA) 𝒱 (.leaf false) ≤
          (ε / (2 : ℝ) ^ X.card) * rectMeas μA μB 𝒰 𝒱 := by
      refine (rectErr_le_rectMeas μA μB _ _ _).trans ?_
      rw [rectMeas_def, hνA_pull lowA, rectMeas_def]
      calc
        ((∑ A ∈ 𝒰, (μA A).toReal) * ∑ S ∈ lowA, (νA S).toReal) * (∑ B ∈ 𝒱, (μB B).toReal)
          = (∑ S ∈ lowA, (νA S).toReal) *
              ((∑ A ∈ 𝒰, (μA A).toReal) * (∑ B ∈ 𝒱, (μB B).toReal)) := by ring
        _ ≤ (ε / (2 : ℝ) ^ X.card) * ((∑ A ∈ 𝒰, (μA A).toReal) * (∑ B ∈ 𝒱, (μB B).toReal)) :=
            mul_le_mul_of_nonneg_right hlowA_sum (mul_nonneg hμA.le hμB.le)
    have htermB :
        rectErr μA μB (liftFam X 𝒰 A₀) (liftFam X 𝒱 lowB) (.leaf false) ≤
          (ε / (2 : ℝ) ^ X.card) * rectMeas μA μB 𝒰 𝒱 := by
      refine (rectErr_le_rectMeas μA μB _ _ _).trans ?_
      rw [rectMeas_def, hνB_pull lowB, rectMeas_def]
      have hA_le : ∑ A ∈ liftFam X 𝒰 A₀, (μA A).toReal ≤ ∑ A ∈ 𝒰, (μA A).toReal :=
        Finset.sum_le_sum_of_subset_of_nonneg (liftFam_subset X 𝒰 A₀)
          fun _ _ _ ↦ ENNReal.toReal_nonneg
      calc
        (∑ A ∈ liftFam X 𝒰 A₀, (μA A).toReal) *
            ((∑ B ∈ 𝒱, (μB B).toReal) * ∑ T ∈ lowB, (νB T).toReal)
          ≤ (∑ A ∈ 𝒰, (μA A).toReal) *
              ((∑ B ∈ 𝒱, (μB B).toReal) * (ε / (2 : ℝ) ^ X.card)) :=
            mul_le_mul hA_le (mul_le_mul_of_nonneg_left hlowB_sum hμB.le)
              (mul_nonneg hμB.le (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)) hμA.le
        _ = (ε / (2 : ℝ) ^ X.card) * ((∑ A ∈ 𝒰, (μA A).toReal) * (∑ B ∈ 𝒱, (μB B).toReal)) := by
            ring
    have htermLoop :
        rectErr μA μB (liftFam X 𝒰 A₀) (liftFam X 𝒱 B₀) (loopTree.bind cont) ≤
          θ * rectMeas μA μB 𝒰 𝒱 :=
      hloop_err.trans (mul_le_mul_of_nonneg_left
        (rectMeas_liftFam_le X μA μB 𝒰 𝒱 A₀ B₀) (le_trans (by positivity) hθ))
    have hcoeff : 2 * (ε / (2 : ℝ) ^ X.card) ≤ ε / (2 * (X.card : ℝ)) := by
      have hpow_real : 2 * (X.card : ℝ) ≤ (2 : ℝ) ^ (X.card - 1) := by
        exact_mod_cast two_mul_le_two_pow_pred hm5
      have hsplit_pow : (2 : ℝ) ^ X.card = 2 * (2 : ℝ) ^ (X.card - 1) := by
        conv_lhs => rw [show X.card = (X.card - 1) + 1 by omega, pow_succ']
      calc
        2 * (ε / (2 : ℝ) ^ X.card)
          = 2 * (ε / (2 * (2 : ℝ) ^ (X.card - 1))) := by rw [hsplit_pow]
        _ = ε / (2 : ℝ) ^ (X.card - 1) := by ring
        _ ≤ ε / (2 * (X.card : ℝ)) :=
            div_le_div_of_nonneg_left hε₀.le (by positivity) hpow_real
    rw [hsplit]
    calc
      rectErr μA μB (liftFam X 𝒰 A₀) (liftFam X 𝒱 B₀) (loopTree.bind cont) +
          rectErr μA μB (liftFam X 𝒰 A₀) (liftFam X 𝒱 lowB) (.leaf false) +
          rectErr μA μB (liftFam X 𝒰 lowA) 𝒱 (.leaf false)
        ≤ θ * rectMeas μA μB 𝒰 𝒱 +
            (ε / (2 : ℝ) ^ X.card) * rectMeas μA μB 𝒰 𝒱 +
            (ε / (2 : ℝ) ^ X.card) * rectMeas μA μB 𝒰 𝒱 :=
          add_le_add (add_le_add htermLoop htermB) htermA
      _ = θ * rectMeas μA μB 𝒰 𝒱 +
            (2 * (ε / (2 : ℝ) ^ X.card)) * rectMeas μA μB 𝒰 𝒱 := by ring
      _ ≤ θ * rectMeas μA μB 𝒰 𝒱 +
            (ε / (2 * (X.card : ℝ))) * rectMeas μA μB 𝒰 𝒱 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoeff (rectMeas_nonneg μA μB 𝒰 𝒱))
      _ = (θ + ε / (2 * (X.card : ℝ))) * rectMeas μA μB 𝒰 𝒱 := by ring

end Papers.arxiv_2603_19490
