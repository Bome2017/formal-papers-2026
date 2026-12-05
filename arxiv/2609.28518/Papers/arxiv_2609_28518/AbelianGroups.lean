module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura,
"Cutoff on non-negatively curved chains without symmetric support condition",
arXiv:2609.28518 (v1), https://arxiv.org/abs/2609.28518v1.
Original paper copyright (c) 2026 Kazuki Okamura, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2609_28518.Curvature
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Asymmetric Cayley Random Walks on Finite Abelian Groups

Formalizes multiplicative (`mulCayleyKernel`) and additive (`cayleyKernel`) Cayley random walks
associated with not-necessarily-symmetric generating sets of finite abelian groups, shift
invariance of the diagonal iterated carré du champ (`markovCarreDuChampIter_sub_const_self`), the
iterated carré du champ sum-of-squares identity, counting-measure irreducibility, uniform
stationary distribution, and non-negative Bakry–Émery curvature, together with generating-set
nonemptiness and Pontryagin subgroup character-separation helpers under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_28518.mulCayleyKernel`, `Papers.arxiv_2609_28518.cayleyKernel`,
  `Papers.arxiv_2609_28518.markovCarreDuChampIter_sub_const_self`.
* `Papers.arxiv_2609_28518.markovCarreDuChampIter_mulCayleyKernel_self`,
  `Papers.arxiv_2609_28518.isIrreducible_mulCayleyKernel`,
  `Papers.arxiv_2609_28518.invariant_uniformOn_mulCayleyKernel`,
  `Papers.arxiv_2609_28518.bakryEmeryCurvature_mulCayleyKernel_nonneg`,
  `Papers.arxiv_2609_28518.abelian_mulCayleyKernel`,
  `Papers.arxiv_2609_28518.stationaryDist_mulCayleyKernel`.
* `Papers.arxiv_2609_28518.markovCarreDuChampIter_cayleyKernel_self`,
  `Papers.arxiv_2609_28518.isIrreducible_cayleyKernel`,
  `Papers.arxiv_2609_28518.invariant_uniformOn_cayleyKernel`,
  `Papers.arxiv_2609_28518.bakryEmeryCurvature_cayleyKernel_nonneg`,
  `Papers.arxiv_2609_28518.abelian_cayleyKernel`,
  `Papers.arxiv_2609_28518.stationaryDist_cayleyKernel`.
* `Papers.arxiv_2609_28518.exists_mem_ne_zero_of_closure_eq_top`,
  `Papers.arxiv_2609_28518.nonempty_of_closure_eq_top`,
  `Papers.arxiv_2609_28518.erase_zero_nonempty_of_closure_eq_top`,
  `Papers.arxiv_2609_28518.exists_nontrivial_addChar_eq_one_on_addSubgroup`,
  `Papers.arxiv_2609_28518.isIrreducible_cayleyKernel_of_nontrivial`.

## Source correspondence

* `cutoff_asym_arXiv-v1.tex`, Section 3.1 (`\label{subsec:abelian}`,
  lines 953–1044): `\label{eq:tr-pb-def}`, `\label{eq:abelian-squares}`
  (with `\label{lem:gamma2-formula}` in `Papers.arxiv_2609_28518.Curvature`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_28518

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Filter Set Finset
open scoped BigOperators ENNReal NNReal Topology ProbabilityTheory

/-! ### 1. Multiplicative and additive Cayley random walk kernels -/

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => simp [Finset.sum_insert ha, ih]

section MulCayleyKernel
variable {G : Type*} [CommGroup G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- Multiplicative Cayley random walk kernel $P_S$ on `G` (defaulting to `Kernel.id` on `∅`). -/
def mulCayleyKernel (S : Finset G) : Kernel G G where
  toFun x :=
    if S.Nonempty then (S.card : ℝ≥0∞)⁻¹ • ∑ s ∈ S, Measure.dirac (x * s) else Measure.dirac x
  measurable' := .of_discrete

lemma mulCayleyKernel_def (S : Finset G) :
    (mulCayleyKernel S : G → Measure G) = fun x ↦
      if S.Nonempty then (S.card : ℝ≥0∞)⁻¹ • ∑ s ∈ S, Measure.dirac (x * s)
      else Measure.dirac x := by rfl

@[simp, grind =]
lemma mulCayleyKernel_empty : mulCayleyKernel (∅ : Finset G) = Kernel.id := by
  ext x s hs; simp [mulCayleyKernel_def, Kernel.id_apply]

lemma mulCayleyKernel_apply_of_nonempty {S : Finset G} (hS : S.Nonempty) (x : G) :
    mulCayleyKernel S x = (S.card : ℝ≥0∞)⁻¹ • ∑ s ∈ S, Measure.dirac (x * s) := by
  change (if S.Nonempty then _ else _) = _; rw [ite_eq_left_iff.mpr fun h ↦ absurd hS h]

/-- `mulCayleyKernel S` is a Markov kernel for every `S : Finset G`. -/
instance instIsMarkovKernelMulCayleyKernel (S : Finset G) :
    IsMarkovKernel (mulCayleyKernel S) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  by_cases hS : S.Nonempty
  · rw [mulCayleyKernel_apply_of_nonempty hS, smul_apply, smul_eq_mul, finset_sum_measure_apply]
    simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hS.card_pos.ne') (ENNReal.natCast_ne_top _)
  · change (if S.Nonempty then _ else Measure.dirac x) Set.univ = 1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hS, Measure.dirac_apply_of_mem (Set.mem_univ _)]

/-- Singleton transition probability `(mulCayleyKernel S x) {y}` in `ℝ≥0∞` for nonempty `S`. -/
theorem mulCayleyKernel_apply_singleton_of_nonempty [DecidableEq G] {S : Finset G}
    (hS : S.Nonempty) (x y : G) :
    mulCayleyKernel S x {y} = if x⁻¹ * y ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0 := by
  rw [mulCayleyKernel_apply_of_nonempty hS, smul_apply, smul_eq_mul, finset_sum_measure_apply]
  have hpt : ∀ s : G, Measure.dirac (x * s) ({y} : Set G) = if s = x⁻¹ * y then 1 else 0 :=
    fun s ↦ by
      rw [Measure.dirac_apply' _ (measurableSet_singleton y)]
      by_cases h : x * s = y
      · simp [eq_inv_mul_of_mul_eq h]
      · simp [h, show s ≠ x⁻¹ * y from fun hs ↦ h (by rw [hs, mul_inv_cancel_left])]
  simp_rw [hpt, Finset.sum_ite_eq']; split_ifs <;> simp

@[simp]
lemma mulCayleyKernel_real_singleton_of_nonempty [DecidableEq G] {S : Finset G}
    (hS : S.Nonempty) (x y : G) :
    (mulCayleyKernel S x).real {y} = if x⁻¹ * y ∈ S then (S.card : ℝ)⁻¹ else 0 := by
  rw [Measure.real_def, mulCayleyKernel_apply_singleton_of_nonempty hS]
  split_ifs <;> simp [ENNReal.toReal_inv]

/-- Real transition probability `(mulCayleyKernel S x).real {x * s} = |S|⁻¹` for `s ∈ S`. -/
theorem mulCayleyKernel_real_singleton_mul_of_nonempty {S : Finset G} (hS : S.Nonempty)
    (x : G) {s : G} (hs : s ∈ S) :
    (mulCayleyKernel S x).real {x * s} = (S.card : ℝ)⁻¹ := by
  classical
  rw [mulCayleyKernel_real_singleton_of_nonempty hS, inv_mul_cancel_left,
    ite_eq_left_iff.mpr fun h ↦ absurd hs h]

/-- Outgoing transition sum for `mulCayleyKernel S` on a finite abelian group. -/
theorem sum_mulCayleyKernel_real_singleton_mul [Fintype G] {S : Finset G} (hS : S.Nonempty)
    (x : G) (g : G → ℝ) :
    ∑ y : G, (mulCayleyKernel S x).real {y} * g y = (S.card : ℝ)⁻¹ * ∑ s ∈ S, g (x * s) := by
  classical
  simp_rw [mulCayleyKernel_real_singleton_of_nonempty hS]
  rw [← Fintype.sum_equiv (Equiv.mulLeft x)
    (fun s : G ↦ (if s ∈ S then (S.card : ℝ)⁻¹ else 0) * g (x * s)) _ (fun s ↦ by simp)]
  simp_rw [ite_mul, zero_mul]; rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]

end MulCayleyKernel

section CayleyKernel
variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- Additive Cayley random walk kernel $P_S$ on `G` (defaulting to `Kernel.id` on `∅`). -/
def cayleyKernel (S : Finset G) : Kernel G G where
  toFun x :=
    if S.Nonempty then (S.card : ℝ≥0∞)⁻¹ • ∑ s ∈ S, Measure.dirac (x + s) else Measure.dirac x
  measurable' := .of_discrete

lemma cayleyKernel_def (S : Finset G) :
    (cayleyKernel S : G → Measure G) = fun x ↦
      if S.Nonempty then (S.card : ℝ≥0∞)⁻¹ • ∑ s ∈ S, Measure.dirac (x + s)
      else Measure.dirac x := by rfl

@[simp, grind =]
lemma cayleyKernel_empty : cayleyKernel (∅ : Finset G) = Kernel.id := by
  ext x s hs; simp [cayleyKernel_def, Kernel.id_apply]

lemma cayleyKernel_apply_of_nonempty {S : Finset G} (hS : S.Nonempty) (x : G) :
    cayleyKernel S x = (S.card : ℝ≥0∞)⁻¹ • ∑ s ∈ S, Measure.dirac (x + s) := by
  change (if S.Nonempty then _ else _) = _; rw [ite_eq_left_iff.mpr fun h ↦ absurd hS h]

/-- `cayleyKernel S` is a Markov kernel for every `S : Finset G`. -/
instance instIsMarkovKernelCayleyKernel (S : Finset G) : IsMarkovKernel (cayleyKernel S) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  by_cases hS : S.Nonempty
  · rw [cayleyKernel_apply_of_nonempty hS, smul_apply, smul_eq_mul, finset_sum_measure_apply]
    simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hS.card_pos.ne') (ENNReal.natCast_ne_top _)
  · change (if S.Nonempty then _ else Measure.dirac x) Set.univ = 1
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hS, Measure.dirac_apply_of_mem (Set.mem_univ _)]

/-- Singleton transition probability `(cayleyKernel S x) {y}` in `ℝ≥0∞` for nonempty `S`. -/
theorem cayleyKernel_apply_singleton_of_nonempty [DecidableEq G] {S : Finset G}
    (hS : S.Nonempty) (x y : G) :
    cayleyKernel S x {y} = if y - x ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0 := by
  rw [cayleyKernel_apply_of_nonempty hS, smul_apply, smul_eq_mul, finset_sum_measure_apply]
  have hpt : ∀ s : G, Measure.dirac (x + s) ({y} : Set G) = if s = y - x then 1 else 0 :=
    fun s ↦ by
      rw [Measure.dirac_apply' _ (measurableSet_singleton y)]
      by_cases h : x + s = y
      · simp [eq_sub_of_add_eq' h]
      · simp [h, show s ≠ y - x from fun hs ↦ h (by rw [hs, add_sub_cancel])]
  simp_rw [hpt, Finset.sum_ite_eq']; split_ifs <;> simp

@[simp]
lemma cayleyKernel_real_singleton_of_nonempty [DecidableEq G] {S : Finset G}
    (hS : S.Nonempty) (x y : G) :
    (cayleyKernel S x).real {y} = if y - x ∈ S then (S.card : ℝ)⁻¹ else 0 := by
  rw [Measure.real_def, cayleyKernel_apply_singleton_of_nonempty hS]
  split_ifs <;> simp [ENNReal.toReal_inv]

/-- Real transition probability `(cayleyKernel S x).real {x + s} = |S|⁻¹` for `s ∈ S`. -/
theorem cayleyKernel_real_singleton_add_of_nonempty {S : Finset G} (hS : S.Nonempty)
    (x : G) {s : G} (hs : s ∈ S) :
    (cayleyKernel S x).real {x + s} = (S.card : ℝ)⁻¹ := by
  classical
  rw [cayleyKernel_real_singleton_of_nonempty hS, add_sub_cancel_left,
    ite_eq_left_iff.mpr fun h ↦ absurd hs h]

/-- Outgoing transition sum for `cayleyKernel S` on a finite abelian group. -/
theorem sum_cayleyKernel_real_singleton_mul [Fintype G] {S : Finset G} (hS : S.Nonempty)
    (x : G) (g : G → ℝ) :
    ∑ y : G, (cayleyKernel S x).real {y} * g y = (S.card : ℝ)⁻¹ * ∑ s ∈ S, g (x + s) := by
  classical
  simp_rw [cayleyKernel_real_singleton_of_nonempty hS]
  rw [← Fintype.sum_equiv (Equiv.addLeft x)
    (fun s : G ↦ (if s ∈ S then (S.card : ℝ)⁻¹ else 0) * g (x + s)) _ (fun s ↦ by simp)]
  simp_rw [ite_mul, zero_mul]; rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]

end CayleyKernel

/-! ### 2. Iterated carré du champ squares identity and non-negative Bakry–Émery curvature -/

/-- Shift-invariance of the diagonal iterated carré du champ on a finite discrete state space. -/
theorem markovCarreDuChampIter_sub_const_self {X : Type*} [Finite X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (κ : Kernel X X) [IsMarkovKernel κ] (f : X → ℝ) (c : ℝ) (x : X) :
    markovCarreDuChampIter κ (fun y ↦ f y - c) (fun y ↦ f y - c) x =
      markovCarreDuChampIter κ f f x := by
  have hf : IsBoundedMeasurable f := isBoundedMeasurable_of_discrete f
  have hc : IsBoundedMeasurable (fun _ : X ↦ c) := isBoundedMeasurable_const c
  have hsub : (fun y : X ↦ f y - c) = f - fun _ ↦ c := rfl
  rw [hsub, markovCarreDuChampIter_sub_left κ hf hc (hf.sub hc) x,
    markovCarreDuChampIter_const_left κ c (f - fun _ ↦ c) x, sub_zero,
    markovCarreDuChampIter_sub_right κ hf hf hc x,
    markovCarreDuChampIter_const_right κ f c x, sub_zero]

private lemma markovCarreDuChampIter_id_zero {X : Type*} [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (f : X → ℝ) (x : X) :
    markovCarreDuChampIter (Kernel.id : Kernel X X) f f x = 0 := by
  have hid : markovDiffGenerator (Kernel.id : Kernel X X) f = 0 :=
    funext fun y ↦ markovDiffGenerator_id f y .of_discrete
  rw [markovCarreDuChampIter_self_eq, markovDiffGenerator_id _ _ .of_discrete, hid,
    markovCarreDuChamp_zero_right, mul_zero, sub_zero]

private lemma markovCarreDuChampIter_of_sum_op {X α : Type*} [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (κ : Kernel X X) [IsMarkovKernel κ] {S : Finset α}
    (hS : S.Nonempty) (op : X → α → X) (hcomm : ∀ x s t, op (op x s) t = op (op x t) s)
    (hsum : ∀ (x : X) (g : X → ℝ),
      ∑ y : X, (κ x).real {y} * g y = (S.card : ℝ)⁻¹ * ∑ s ∈ S, g (op x s))
    (f : X → ℝ) (x : X) :
    markovCarreDuChampIter κ f f x =
      (1 / (4 * (S.card : ℝ) ^ 2)) *
        ∑ s ∈ S, ∑ t ∈ S, (f (op (op x s) t) - f (op x s) - f (op x t) + f x) ^ 2 := by
  rw [← markovCarreDuChampIter_sub_const_self κ f (f x) x]
  set g : X → ℝ := fun y ↦ f y - f x
  have h2 := two_mul_markovCarreDuChampIter_eq_of_apply_eq_zero κ (show g x = 0 from sub_self _)
  have hs3 : (∑ y : X, ∑ z : X, (κ x).real {y} * (κ y).real {z} * (g z - 2 * g y) ^ 2) =
      ((S.card : ℝ)⁻¹) ^ 2 * ∑ s ∈ S, ∑ t ∈ S, (g (op (op x s) t) - 2 * g (op x s)) ^ 2 := by
    have hin : ∀ y : X, (∑ z : X, (κ x).real {y} * (κ y).real {z} * (g z - 2 * g y) ^ 2) =
        (κ x).real {y} * ((S.card : ℝ)⁻¹ * ∑ t ∈ S, (g (op y t) - 2 * g y) ^ 2) := fun y ↦ by
      rw [← hsum y (fun z ↦ (g z - 2 * g y) ^ 2), Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hin]; rw [hsum x _, ← Finset.mul_sum]; ring
  rw [hsum x g, hsum x (fun y ↦ (g y) ^ 2), hs3] at h2
  set u : α → ℝ := fun s ↦ g (op x s)
  set w : α → α → ℝ := fun s t ↦ g (op (op x s) t)
  have hsymm : (∑ s ∈ S, ∑ t ∈ S, w s t * u t) = ∑ s ∈ S, ∑ t ∈ S, w s t * u s := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by
      dsimp only [w]; rw [hcomm x t s]
  have hcs : (∑ s ∈ S, ∑ _t ∈ S, (u s) ^ 2) = (S.card : ℝ) * ∑ s ∈ S, (u s) ^ 2 := by
    simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have hct : (∑ _s ∈ S, ∑ t ∈ S, (u t) ^ 2) = (S.card : ℝ) * ∑ s ∈ S, (u s) ^ 2 := by
    rw [Finset.sum_const, nsmul_eq_mul]
  have huu : (∑ s ∈ S, u s * ∑ t ∈ S, u t) = (∑ s ∈ S, u s) ^ 2 := by
    rw [← Finset.sum_mul, sq]
  have hL : (∑ s ∈ S, ∑ t ∈ S, (w s t - 2 * u s) ^ 2) =
      (∑ s ∈ S, ∑ t ∈ S, (w s t) ^ 2) - 4 * (∑ s ∈ S, ∑ t ∈ S, w s t * u s) +
        4 * ((S.card : ℝ) * ∑ s ∈ S, (u s) ^ 2) := by
    simp_rw [show ∀ s t, (w s t - 2 * u s) ^ 2 = (w s t) ^ 2 - 4 * (w s t * u s) + 4 * (u s) ^ 2
      from fun _ _ ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hcs]
  have hR : (∑ s ∈ S, ∑ t ∈ S, (w s t - u s - u t) ^ 2) =
      2 * (∑ s ∈ S, u s) ^ 2 - 2 * (S.card : ℝ) * (∑ s ∈ S, (u s) ^ 2) +
        ∑ s ∈ S, ∑ t ∈ S, (w s t - 2 * u s) ^ 2 := by
    simp_rw [show ∀ s t, (w s t - u s - u t) ^ 2 = (w s t) ^ 2 - 2 * (w s t * u s) -
      2 * (w s t * u t) + (u s) ^ 2 + 2 * (u s * u t) + (u t) ^ 2 from fun _ _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hcs, hct, hL, hsymm, huu]; ring
  have hg_diff : (∑ s ∈ S, ∑ t ∈ S, (w s t - u s - u t) ^ 2) =
      ∑ s ∈ S, ∑ t ∈ S, (f (op (op x s) t) - f (op x s) - f (op x t) + f x) ^ 2 :=
    Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by dsimp only [w, u, g]; ring
  have hd : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have h4 : 4 * (S.card : ℝ) ^ 2 * markovCarreDuChampIter κ g g x =
      ∑ s ∈ S, ∑ t ∈ S, (f (op (op x s) t) - f (op x s) - f (op x t) + f x) ^ 2 := by
    rw [← hg_diff, hR, show 4 * (S.card : ℝ) ^ 2 * markovCarreDuChampIter κ g g x =
      2 * (S.card : ℝ) ^ 2 * (2 * markovCarreDuChampIter κ g g x) by ring, h2]
    dsimp only [u, w]; field_simp [hd]
  rw [← h4]; field_simp [hd]

section MulAbelianTheorem
variable {G : Type*} [Finite G] [CommGroup G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- Sum-of-squares formula for the iterated carré du champ of `mulCayleyKernel S`. -/
theorem markovCarreDuChampIter_mulCayleyKernel_self {S : Finset G} (hS : S.Nonempty)
    (f : G → ℝ) (x : G) :
    markovCarreDuChampIter (mulCayleyKernel S) f f x =
      (1 / (4 * (S.card : ℝ) ^ 2)) *
        ∑ s ∈ S, ∑ t ∈ S, (f (x * s * t) - f (x * s) - f (x * t) + f x) ^ 2 := by
  cases nonempty_fintype G
  exact markovCarreDuChampIter_of_sum_op (mulCayleyKernel S) hS (· * ·)
    (fun x s t ↦ mul_right_comm x s t) (sum_mulCayleyKernel_real_singleton_mul hS) f x

/-- Counting-measure irreducibility of `mulCayleyKernel S` for a nonempty generating set `S`. -/
theorem isIrreducible_mulCayleyKernel {S : Finset G} (hS : S.Nonempty)
    (hgen : Subgroup.closure (S : Set G) = ⊤) :
    IsIrreducible Measure.count (mulCayleyKernel S) := by
  cases nonempty_fintype G; classical
  have hid0 : ∀ x : G, 0 < (mulCayleyKernel S ^ 0) x {x} := fun x ↦ by
    rw [show (mulCayleyKernel S ^ 0 : Kernel G G) = Kernel.id from rfl, Kernel.id_apply]; simp
  have hp : ∀ {g : G}, (∀ x : G, ∃ k : ℕ, 0 < (mulCayleyKernel S ^ k) x {x * g}) →
      ∀ (m : ℕ) (x : G), ∃ k : ℕ, 0 < (mulCayleyKernel S ^ k) x {x * g ^ m} := by
    intro g hg m; induction m with
    | zero => exact fun x ↦ ⟨0, by simpa using hid0 x⟩
    | succ m ih =>
      intro x; obtain ⟨k₁, hk₁⟩ := ih x; obtain ⟨k₂, hk₂⟩ := hg (x * g ^ m)
      rw [mul_assoc, ← pow_succ] at hk₂; exact ⟨k₁ + k₂, pow_add_apply_pos hk₁ hk₂⟩
  let M : Subgroup G :=
    { carrier := {g : G | ∀ x : G, ∃ k : ℕ, 0 < (mulCayleyKernel S ^ k) x {x * g}}
      one_mem' x := ⟨0, by simpa using hid0 x⟩
      mul_mem' {g₁ g₂} hg₁ hg₂ x := by
        obtain ⟨k₁, hk₁⟩ := hg₁ x; obtain ⟨k₂, hk₂⟩ := hg₂ (x * g₁)
        rw [mul_assoc] at hk₂; exact ⟨k₁ + k₂, pow_add_apply_pos hk₁ hk₂⟩
      inv_mem' {g} hg x := by
        have hpow : g ^ (Fintype.card G - 1) = g⁻¹ := mul_right_cancel (b := g) (by
          rw [← pow_succ, Nat.sub_add_cancel Fintype.card_pos, pow_card_eq_one, inv_mul_cancel])
        simpa only [hpow] using hp hg (Fintype.card G - 1) x }
  have hS_sub : (S : Set G) ⊆ M := fun s hs x ↦ ⟨1, by
    rw [pow_one, mulCayleyKernel_apply_singleton_of_nonempty hS, inv_mul_cancel_left,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_coe.mp hs) h]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)⟩
  have hM_top : M = ⊤ := top_unique (hgen ▸ (Subgroup.closure_le M).mpr hS_sub)
  rw [Kernel.isIrreducible_count_iff_forall_reaches]; intro x y
  have hmem : x⁻¹ * y ∈ M := hM_top.symm ▸ Subgroup.mem_top _
  obtain ⟨k, hk⟩ := hmem x; rw [mul_inv_cancel_left] at hk
  exact (Kernel.reaches_def x y).mpr ⟨k, hk⟩

/-- The uniform probability measure on `G` is invariant under `mulCayleyKernel S`. -/
theorem invariant_uniformOn_mulCayleyKernel (S : Finset G) :
    (mulCayleyKernel S).Invariant (uniformOn (Set.univ : Set G)) := by
  cases nonempty_fintype G; classical
  rw [Kernel.invariant_iff_singleton]; intro y; rw [tsum_fintype]
  simp_rw [uniformOn_univ, Measure.count_singleton, one_div, ← Finset.mul_sum]
  suffices hcol : (∑ x : G, mulCayleyKernel S x {y}) = 1 by rw [hcol, mul_one]
  by_cases hS : S.Nonempty
  · simp_rw [mulCayleyKernel_apply_singleton_of_nonempty hS]
    rw [← Fintype.sum_equiv ((Equiv.inv G).trans (Equiv.mulLeft y))
      (fun s : G ↦ if s ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0) _ (fun s ↦ by
        simp [mul_inv_rev, mul_assoc]),
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hS.card_pos.ne') (ENNReal.natCast_ne_top _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, mulCayleyKernel_empty]
    simp [Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton y)]

/-- Non-negative Bakry–Émery curvature of `mulCayleyKernel S` on a finite abelian group. -/
theorem bakryEmeryCurvature_mulCayleyKernel_nonneg (S : Finset G) :
    0 ≤ bakryEmeryCurvature (mulCayleyKernel S) := by
  refine bakryEmeryCurvature_nonneg_of_iter_nonneg (mulCayleyKernel S) fun f x ↦ ?_
  by_cases hS : S.Nonempty
  · rw [markovCarreDuChampIter_mulCayleyKernel_self hS]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, mulCayleyKernel_empty,
      markovCarreDuChampIter_id_zero]

/-- For any nonempty generating set `S` of a finite abelian group `G`, `mulCayleyKernel S` is
irreducible, has uniform stationary distribution, and has non-negative Bakry–Émery curvature. -/
theorem abelian_mulCayleyKernel {S : Finset G} (hS : S.Nonempty)
    (hgen : Subgroup.closure (S : Set G) = ⊤) :
    IsIrreducible Measure.count (mulCayleyKernel S) ∧
      (mulCayleyKernel S).Invariant (uniformOn (Set.univ : Set G)) ∧
      0 ≤ bakryEmeryCurvature (mulCayleyKernel S) :=
  ⟨isIrreducible_mulCayleyKernel hS hgen, invariant_uniformOn_mulCayleyKernel S,
    bakryEmeryCurvature_mulCayleyKernel_nonneg S⟩

end MulAbelianTheorem

@[simp]
theorem stationaryDist_mulCayleyKernel {G : Type*} [Fintype G] [CommGroup G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] (S : Finset G)
    [IsIrreducible Measure.count (mulCayleyKernel S)] :
    stationaryDist (mulCayleyKernel S) = uniformOn (Set.univ : Set G) :=
  (eq_stationaryDist_of_invariant (invariant_uniformOn_mulCayleyKernel S)).symm

section AddAbelianTheorem
variable {G : Type*} [Finite G] [AddCommGroup G] [MeasurableSpace G] [DiscreteMeasurableSpace G]

/-- Sum-of-squares formula for the iterated carré du champ of `cayleyKernel S`. -/
theorem markovCarreDuChampIter_cayleyKernel_self {S : Finset G} (hS : S.Nonempty)
    (f : G → ℝ) (x : G) :
    markovCarreDuChampIter (cayleyKernel S) f f x =
      (1 / (4 * (S.card : ℝ) ^ 2)) *
        ∑ s ∈ S, ∑ t ∈ S, (f (x + s + t) - f (x + s) - f (x + t) + f x) ^ 2 := by
  cases nonempty_fintype G
  exact markovCarreDuChampIter_of_sum_op (cayleyKernel S) hS (· + ·)
    (fun x s t ↦ add_right_comm x s t) (sum_cayleyKernel_real_singleton_mul hS) f x

/-- Counting-measure irreducibility of `cayleyKernel S` for a nonempty generating set `S`. -/
theorem isIrreducible_cayleyKernel {S : Finset G} (hS : S.Nonempty)
    (hgen : AddSubgroup.closure (S : Set G) = ⊤) :
    IsIrreducible Measure.count (cayleyKernel S) := by
  cases nonempty_fintype G; classical
  have hid0 : ∀ x : G, 0 < (cayleyKernel S ^ 0) x {x} := fun x ↦ by
    rw [show (cayleyKernel S ^ 0 : Kernel G G) = Kernel.id from rfl, Kernel.id_apply]; simp
  have hp : ∀ {g : G}, (∀ x : G, ∃ k : ℕ, 0 < (cayleyKernel S ^ k) x {x + g}) →
      ∀ (m : ℕ) (x : G), ∃ k : ℕ, 0 < (cayleyKernel S ^ k) x {x + m • g} := by
    intro g hg m; induction m with
    | zero => exact fun x ↦ ⟨0, by simpa using hid0 x⟩
    | succ m ih =>
      intro x; obtain ⟨k₁, hk₁⟩ := ih x; obtain ⟨k₂, hk₂⟩ := hg (x + m • g)
      rw [add_assoc, ← succ_nsmul] at hk₂; exact ⟨k₁ + k₂, pow_add_apply_pos hk₁ hk₂⟩
  let M : AddSubgroup G :=
    { carrier := {g : G | ∀ x : G, ∃ k : ℕ, 0 < (cayleyKernel S ^ k) x {x + g}}
      zero_mem' x := ⟨0, by simpa using hid0 x⟩
      add_mem' {g₁ g₂} hg₁ hg₂ x := by
        obtain ⟨k₁, hk₁⟩ := hg₁ x; obtain ⟨k₂, hk₂⟩ := hg₂ (x + g₁)
        rw [add_assoc] at hk₂; exact ⟨k₁ + k₂, pow_add_apply_pos hk₁ hk₂⟩
      neg_mem' {g} hg x := by
        have hnsmul : (Fintype.card G - 1) • g = -g := add_right_cancel (b := g) (by
          rw [← succ_nsmul, Nat.sub_add_cancel Fintype.card_pos, card_nsmul_eq_zero,
            neg_add_cancel])
        simpa only [hnsmul] using hp hg (Fintype.card G - 1) x }
  have hS_sub : (S : Set G) ⊆ M := fun s hs x ↦ ⟨1, by
    rw [pow_one, cayleyKernel_apply_singleton_of_nonempty hS, add_sub_cancel_left,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_coe.mp hs) h]
    exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)⟩
  have hM_top : M = ⊤ := top_unique (hgen ▸ (AddSubgroup.closure_le M).mpr hS_sub)
  rw [Kernel.isIrreducible_count_iff_forall_reaches]; intro x y
  have hmem : y - x ∈ M := hM_top.symm ▸ AddSubgroup.mem_top _
  obtain ⟨k, hk⟩ := hmem x; rw [add_sub_cancel] at hk
  exact (Kernel.reaches_def x y).mpr ⟨k, hk⟩

/-- The uniform probability measure on `G` is invariant under `cayleyKernel S`. -/
theorem invariant_uniformOn_cayleyKernel (S : Finset G) :
    (cayleyKernel S).Invariant (uniformOn (Set.univ : Set G)) := by
  cases nonempty_fintype G; classical
  rw [Kernel.invariant_iff_singleton]; intro y; rw [tsum_fintype]
  simp_rw [uniformOn_univ, Measure.count_singleton, one_div, ← Finset.mul_sum]
  suffices hcol : (∑ x : G, cayleyKernel S x {y}) = 1 by rw [hcol, mul_one]
  by_cases hS : S.Nonempty
  · simp_rw [cayleyKernel_apply_singleton_of_nonempty hS]
    rw [← Fintype.sum_equiv (Equiv.subLeft y)
      (fun s : G ↦ if s ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0) _ (fun s ↦ by simp),
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hS.card_pos.ne') (ENNReal.natCast_ne_top _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, cayleyKernel_empty]
    simp [Kernel.id_apply, Measure.dirac_apply' _ (measurableSet_singleton y)]

/-- Non-negative Bakry–Émery curvature of `cayleyKernel S` on a finite additive abelian group. -/
theorem bakryEmeryCurvature_cayleyKernel_nonneg (S : Finset G) :
    0 ≤ bakryEmeryCurvature (cayleyKernel S) := by
  refine bakryEmeryCurvature_nonneg_of_iter_nonneg (cayleyKernel S) fun f x ↦ ?_
  by_cases hS : S.Nonempty
  · rw [markovCarreDuChampIter_cayleyKernel_self hS]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, cayleyKernel_empty,
      markovCarreDuChampIter_id_zero]

/-- For any nonempty generating set `S` of a finite additive abelian group `G`, `cayleyKernel S` is
irreducible, has uniform stationary distribution, and has non-negative Bakry–Émery curvature. -/
theorem abelian_cayleyKernel {S : Finset G} (hS : S.Nonempty)
    (hgen : AddSubgroup.closure (S : Set G) = ⊤) :
    IsIrreducible Measure.count (cayleyKernel S) ∧
      (cayleyKernel S).Invariant (uniformOn (Set.univ : Set G)) ∧
      0 ≤ bakryEmeryCurvature (cayleyKernel S) :=
  ⟨isIrreducible_cayleyKernel hS hgen, invariant_uniformOn_cayleyKernel S,
    bakryEmeryCurvature_cayleyKernel_nonneg S⟩

end AddAbelianTheorem

@[simp]
theorem stationaryDist_cayleyKernel {G : Type*} [Fintype G] [AddCommGroup G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] (S : Finset G)
    [IsIrreducible Measure.count (cayleyKernel S)] :
    stationaryDist (cayleyKernel S) = uniformOn (Set.univ : Set G) :=
  (eq_stationaryDist_of_invariant (invariant_uniformOn_cayleyKernel S)).symm

/-! ### 3. Generating-set nonemptiness and Pontryagin subgroup character separation -/

section GeneratingSetHelpers
variable {G : Type*} [AddCommGroup G]

/-- If `S : Finset G` generates a nontrivial additive abelian group `G`, `S` contains a nonzero
element. -/
theorem exists_mem_ne_zero_of_closure_eq_top [Nontrivial G] {S : Finset G}
    (hgen : AddSubgroup.closure (S : Set G) = ⊤) : ∃ s ∈ S, s ≠ 0 := by
  by_contra! hall
  have htop : (⊤ : AddSubgroup G) ≤ ⊥ := hgen ▸ (AddSubgroup.closure_le ⊥).mpr fun s hs ↦ hall s hs
  obtain ⟨g, hg⟩ := exists_ne (0 : G)
  exact hg (htop (AddSubgroup.mem_top g))

/-- If `S : Finset G` generates a nontrivial additive abelian group `G`, `S` is nonempty. -/
theorem nonempty_of_closure_eq_top [Nontrivial G] {S : Finset G}
    (hgen : AddSubgroup.closure (S : Set G) = ⊤) : S.Nonempty :=
  let ⟨s, hs, _⟩ := exists_mem_ne_zero_of_closure_eq_top hgen; ⟨s, hs⟩

/-- If `S : Finset G` generates a nontrivial additive abelian group `G`, `S.erase 0` is nonempty.
-/
theorem erase_zero_nonempty_of_closure_eq_top [DecidableEq G] [Nontrivial G] {S : Finset G}
    (hgen : AddSubgroup.closure (S : Set G) = ⊤) : (S.erase 0).Nonempty :=
  let ⟨s, hs, hne⟩ := exists_mem_ne_zero_of_closure_eq_top hgen
  ⟨s, Finset.mem_erase.mpr ⟨hne, hs⟩⟩

end GeneratingSetHelpers

/-- Every proper additive subgroup `H ≠ ⊤` of a finite abelian group `G` admits a nontrivial
character `χ : AddChar G ℂ` (`χ ≠ 1`) equal to `1` on `H`. -/
theorem exists_nontrivial_addChar_eq_one_on_addSubgroup {G : Type*} [Finite G] [AddCommGroup G]
    {H : AddSubgroup G} (hH : H ≠ ⊤) : ∃ χ : AddChar G ℂ, χ ≠ 1 ∧ ∀ h ∈ H, χ h = 1 := by
  have hex : ∃ g : G, g ∉ H := by by_contra! hall; exact hH (eq_top_iff.mpr fun g _ ↦ hall g)
  obtain ⟨g, hg⟩ := hex
  have hqg : QuotientAddGroup.mk' H g ≠ 0 := fun h0 ↦ hg ((QuotientAddGroup.eq_zero_iff g).mp h0)
  obtain ⟨ψ, hψ⟩ := AddChar.exists_apply_ne_zero.mpr hqg
  refine ⟨ψ.compAddMonoidHom (QuotientAddGroup.mk' H),
    fun h1 ↦ hψ (by simpa using DFunLike.congr_fun h1 g), fun h hh ↦ ?_⟩
  rw [AddChar.compAddMonoidHom_apply, QuotientAddGroup.mk'_apply,
    (QuotientAddGroup.eq_zero_iff h).mpr hh, AddChar.map_zero_eq_one]

/-- Counting-measure irreducibility of `cayleyKernel S` when `S` generates a nontrivial finite `G`.
-/
theorem isIrreducible_cayleyKernel_of_nontrivial {G : Type*} [Finite G] [AddCommGroup G]
    [Nontrivial G] [MeasurableSpace G] [DiscreteMeasurableSpace G] {S : Finset G}
    (hgen : AddSubgroup.closure (S : Set G) = ⊤) :
    IsIrreducible Measure.count (cayleyKernel S) :=
  isIrreducible_cayleyKernel (nonempty_of_closure_eq_top hgen) hgen

end Papers.arxiv_2609_28518

end
