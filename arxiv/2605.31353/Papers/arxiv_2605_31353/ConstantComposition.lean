module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Geng, Wenyi Zhang, "Sensing with Random
   Signals: The Role of Time Sharing", arXiv:2605.31353 (v1), https://arxiv.org/abs/2605.31353v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_31353.DiscreteDefs
public import PaperLib.InformationTheory.ChannelCapacity.Defs

import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
import PaperLib.Probability.LargeDeviations.Sanov
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Constant-Composition Coding Theorem for Discrete Memoryless Channels

Formalization of the constant-composition coding theorem for discrete memoryless channels from
Sanov's method of types and information-density random coding under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_31353.wordEmpiricalPMF`, `Papers.arxiv_2605_31353.finTypeClass`,
  `Papers.arxiv_2605_31353.isConstantComposition`.
- `Papers.arxiv_2605_31353.tendsto_channelMutualInfo_of_pmfL1Dist`,
  `Papers.arxiv_2605_31353.tendsto_sensRate_of_pmfL1Dist`.
- `Papers.arxiv_2605_31353.exists_constComp_blockCode_of_lt_isConstantComposition`,
  `Papers.arxiv_2605_31353.exists_constComp_blockCode_of_lt`.

## Source correspondence

`full_v1.tex` (`arXiv:2605.31353v1`):
- Appendix B, Subsection A (L726–741): constant-composition DMC achievability with type
  approximations $P_{q,n} \to P_{X|Q=q}$, type class $T(P_{q,n})$, and vanishing block error.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_31353

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory InformationTheory Set

section EmpiricalComposition

/-- Empirical probability mass function $\hat{P}_x$ of a nonempty length-`n` word `x : Fin n → X`
(`1 ≤ n`), induced by pushing forward the uniform law on `Fin n` along `x`. -/
def wordEmpiricalPMF {X : Type*} {n : ℕ} (hn : 1 ≤ n) (x : Fin n → X) : PMF X :=
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  (PMF.uniformFintype (Fin n)).map x

/-- Definitional unfolding of `wordEmpiricalPMF`. -/
lemma wordEmpiricalPMF_def {X : Type*} {n : ℕ} (hn : 1 ≤ n) (x : Fin n → X) :
    wordEmpiricalPMF hn x =
      let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      (PMF.uniformFintype (Fin n)).map x := by rfl

/-- Exact `ENNReal` mass of `a : X` under `wordEmpiricalPMF hn x`. -/
theorem wordEmpiricalPMF_apply_ennreal {X : Type*} [DecidableEq X] {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → X) (a : X) :
    wordEmpiricalPMF hn x a =
      (n : ℝ≥0∞)⁻¹ * ((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ≥0∞) := by
  have _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [wordEmpiricalPMF_def, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformFintype_apply, Fintype.card_fin]
  have heq :
      (∑ i : Fin n, @ite ℝ≥0∞ (a = x i) (Classical.propDecidable _) (n : ℝ≥0∞)⁻¹ 0) =
        ∑ i : Fin n, if x i = a then (n : ℝ≥0∞)⁻¹ else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by simp_rw [eq_comm (a := a)]
  refine (Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> rfl).trans (heq.trans ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Pointwise evaluation of `(wordEmpiricalPMF hn x a).toReal` as normalized coordinate count. -/
@[simp] theorem wordEmpiricalPMF_apply {X : Type*} [DecidableEq X] {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → X) (a : X) :
    (wordEmpiricalPMF hn x a).toReal =
      ((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ) / (n : ℝ) := by
  rw [wordEmpiricalPMF_apply_ennreal, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_inv_mul]

/-- Every symbol occurring in `x` has strictly positive empirical probability under
`wordEmpiricalPMF hn x`. -/
theorem wordEmpiricalPMF_pos_at_coord {X : Type*} {n : ℕ} (hn : 1 ≤ n)
    (x : Fin n → X) (i : Fin n) :
    0 < (wordEmpiricalPMF hn x (x i)).toReal := by
  classical
  rw [wordEmpiricalPMF_apply]
  have hcard : 0 < (Finset.univ.filter fun j : Fin n ↦ x j = x i).card :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  exact div_pos (by exact_mod_cast hcard) (by exact_mod_cast hn)

/-- Type class $T_n(p) = \{x \in X^n : \hat{P}_x = p\}$ for blocklength `1 ≤ n`. -/
def finTypeClass {X : Type*} {n : ℕ} (hn : 1 ≤ n) (p : PMF X) : Set (Fin n → X) :=
  {x : Fin n → X | wordEmpiricalPMF hn x = p}

/-- Definitional unfolding of `finTypeClass`. -/
lemma finTypeClass_def {X : Type*} {n : ℕ} (hn : 1 ≤ n) (p : PMF X) :
    finTypeClass hn p = {x : Fin n → X | wordEmpiricalPMF hn x = p} := by rfl

/-- Membership characterization for `finTypeClass`. -/
@[simp] theorem mem_finTypeClass_iff {X : Type*} {n : ℕ} (hn : 1 ≤ n) (p : PMF X)
    {x : Fin n → X} : x ∈ finTypeClass hn p ↔ wordEmpiricalPMF hn x = p := Iff.rfl

/-- Predicate expressing that every codeword of a block code `C` (`1 ≤ n`) has exact empirical
distribution `p`. -/
def isConstantComposition {X Y : Type*} {n M : ℕ} (hn : 1 ≤ n) (p : PMF X)
    (C : ChannelBlockCode X Y n M) : Prop :=
  ∀ m : Fin M, wordEmpiricalPMF hn (C.encoder m) = p

/-- Definitional unfolding of `isConstantComposition`. -/
lemma isConstantComposition_def {X Y : Type*} {n M : ℕ} (hn : 1 ≤ n) (p : PMF X)
    (C : ChannelBlockCode X Y n M) :
    isConstantComposition hn p C = ∀ m : Fin M, wordEmpiricalPMF hn (C.encoder m) = p := by rfl

/-- Equivalence characterization for `isConstantComposition`. -/
@[simp] theorem isConstantComposition_iff {X Y : Type*} {n M : ℕ} (hn : 1 ≤ n) (p : PMF X)
    (C : ChannelBlockCode X Y n M) :
    isConstantComposition hn p C ↔ ∀ m : Fin M, wordEmpiricalPMF hn (C.encoder m) = p := Iff.rfl

/-- Count-ratio characterization of `isConstantComposition`. -/
theorem isConstantComposition_iff_card_div {X Y : Type*} [DecidableEq X] {n M : ℕ}
    (hn : 1 ≤ n) (p : PMF X) (C : ChannelBlockCode X Y n M) :
    isConstantComposition hn p C ↔
      ∀ (m : Fin M) (x : X),
        ((Finset.univ.filter fun i : Fin n ↦ C.encoder m i = x).card : ℝ) / (n : ℝ) =
          (p x).toReal := by
  refine ⟨fun h m x ↦ by rw [← wordEmpiricalPMF_apply hn (C.encoder m) x, h m], fun h m ↦ ?_⟩
  ext x
  refine (ENNReal.toReal_eq_toReal_iff' ((wordEmpiricalPMF hn (C.encoder m)).apply_ne_top x)
    (p.apply_ne_top x)).mp ?_
  rw [wordEmpiricalPMF_apply]; exact h m x

end EmpiricalComposition

section Continuity

private lemma tendsto_pmf_toReal_of_tendsto_pmfL1Dist {X : Type*} [Fintype X]
    {p_n : ℕ → PMF X} {p : PMF X}
    (hp : Filter.Tendsto (fun n ↦ pmfL1Dist (p_n n) p) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n (x : X) ↦ (p_n n x).toReal) Filter.atTop
      (nhds (fun x : X ↦ (p x).toReal)) := by
  rw [tendsto_pi_nhds]; intro x; rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hp
  rw [Real.norm_eq_abs, pmfL1Dist_def]
  exact Finset.single_le_sum (f := fun a : X ↦ |(p_n n a).toReal - (p a).toReal|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ x)

/-- Continuity of `channelMutualInfo · W` on the simplex under $\ell_1$ convergence. -/
theorem tendsto_channelMutualInfo_of_pmfL1Dist {X Y : Type*} [Fintype X] [Fintype Y]
    {p_n : ℕ → PMF X} {p : PMF X} (W : DiscreteChannel X Y)
    (hp : Filter.Tendsto (fun n ↦ pmfL1Dist (p_n n) p) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ channelMutualInfo (p_n n) W) Filter.atTop
      (nhds (channelMutualInfo p W)) := by
  let Φ : (X → ℝ) → ℝ := fun w ↦
    ((∑ y : Y, Real.negMulLog (∑ x : X, w x * (W x y).toReal)) -
      ∑ x : X, w x * pmfShannonEntropyReal (W x)) / Real.log 2
  have hΦ_cont : Continuous Φ := by dsimp [Φ]; fun_prop
  have hΦ_pmf : ∀ q : PMF X, Φ (fun x ↦ (q x).toReal) = channelMutualInfo q W := fun q ↦ by
    dsimp [Φ]; rw [channelMutualInfo_def, pmfShannonEntropyReal_def]
    simp_rw [← toReal_channelOutputPMF_apply]
  have hlim := (hΦ_cont.tendsto _).comp (tendsto_pmf_toReal_of_tendsto_pmfL1Dist hp)
  rw [hΦ_pmf p] at hlim; exact hlim.congr fun n ↦ hΦ_pmf (p_n n)

/-- Continuity of `sensRate pS Ws ·` on the simplex under $\ell_1$ convergence. -/
theorem tendsto_sensRate_of_pmfL1Dist {X S V : Type*} [Fintype X] [Fintype S] [Fintype V]
    (pS : PMF S) (Ws : DiscreteChannel (X × S) V) {p_n : ℕ → PMF X} {p : PMF X}
    (hp : Filter.Tendsto (fun n ↦ pmfL1Dist (p_n n) p) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n ↦ sensRate pS Ws (p_n n)) Filter.atTop (nhds (sensRate pS Ws p)) := by
  let Ψ : (X → ℝ) → ℝ := fun w ↦
    ((∑ v : V, Real.negMulLog (∑ s : S, (pS s).toReal * ∑ x : X, w x * (Ws (x, s) v).toReal)) -
      ∑ s : S, (pS s).toReal *
        ∑ v : V, Real.negMulLog (∑ x : X, w x * (Ws (x, s) v).toReal)) / Real.log 2
  have hΨ_cont : Continuous Ψ := by dsimp [Ψ]; fun_prop
  have hΨ_pmf : ∀ q : PMF X, Ψ (fun x ↦ (q x).toReal) = sensRate pS Ws q := fun q ↦ by
    dsimp [Ψ]; rw [sensRate_def, channelMutualInfo_def, pmfShannonEntropyReal_def]
    have hsum : ∀ s v, (sensingStateChannel q Ws s v).toReal =
        ∑ x : X, (q x).toReal * (Ws (x, s) v).toReal := fun s v ↦ by
      rw [sensingStateChannel_apply, ENNReal.toReal_sum fun x _ ↦
        ENNReal.mul_ne_top (q.apply_ne_top x) ((Ws (x, s)).apply_ne_top v)]
      exact Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_mul
    have hV : ∀ v : V, (channelOutputPMF pS (sensingStateChannel q Ws) v).toReal =
        ∑ s : S, (pS s).toReal * ∑ x : X, (q x).toReal * (Ws (x, s) v).toReal := fun v ↦ by
      rw [toReal_channelOutputPMF_apply]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [hsum s v]
    have hS : ∀ s : S, pmfShannonEntropyReal (sensingStateChannel q Ws s) =
        ∑ v : V, Real.negMulLog (∑ x : X, (q x).toReal * (Ws (x, s) v).toReal) := fun s ↦ by
      rw [pmfShannonEntropyReal_def]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [hsum s v]
    simp_rw [hV, hS]
  have hlim := (hΨ_cont.tendsto _).comp (tendsto_pmf_toReal_of_tendsto_pmfL1Dist hp)
  rw [hΨ_pmf p] at hlim; exact hlim.congr fun n ↦ hΨ_pmf (p_n n)

end Continuity

section FixedWordChebyshev

private lemma piSplit_toReal_dep {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → PMF α) (i : ι) (a : α) (rest : {k // k ≠ i} → α) :
    (PMF.pi μ ((Equiv.piSplitAt i (fun _ ↦ α)).symm (a, rest))).toReal =
      (μ i a).toReal * (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) rest).toReal := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ α)).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : eqv (a, rest) i = a := by simp [eqv]
  rw [hi]; congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {k : ι // k ≠ i} :=
    { toFun := fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩
      invFun := fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← esub.symm.prod_comp]; refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : eqv (a, rest) k.1 = rest k := by simp [eqv, k.2]
  change (μ k.1 (eqv (a, rest) k.1)).toReal = (μ k.1 (rest k)).toReal; rw [hk]

private lemma sum_pi_eval_mul_dep {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (μ : ι → PMF α) (g : α → ℝ) (i : ι) :
    (∑ w : ι → α, (PMF.pi μ w).toReal * g (w i)) = ∑ a : α, (μ i a).toReal * g a := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ α)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : α) (rest : {k : ι // k ≠ i} → α),
      (PMF.pi μ (eqv (a, rest))).toReal * g (eqv (a, rest) i) =
        ((μ i a).toReal * g a) * (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) rest).toReal :=
    fun a rest ↦ by
      have hi : eqv (a, rest) i = a := by simp [eqv]
      rw [hi, piSplit_toReal_dep μ i a rest]; ring
  simp_rw [hterm, ← Finset.mul_sum,
    (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1)).sum_toReal_eq_one, mul_one]

private lemma sum_pi_pair_mul_dep {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (μ : ι → PMF α) {m m' : ι} (hne : m' ≠ m) (G : α → α → ℝ) :
    (∑ c : ι → α, (PMF.pi μ c).toReal * G (c m) (c m')) =
      ∑ a : α, ∑ b : α, (μ m a).toReal * (μ m' b).toReal * G a b := by
  let eqv1 := (Equiv.piSplitAt m (fun _ ↦ α)).symm
  let j₀ : {j : ι // j ≠ m} := ⟨m', hne⟩
  rw [← eqv1.sum_comp, Fintype.sum_prod_type]
  have hs1 : ∀ (a : α) (rest : {j : ι // j ≠ m} → α),
      (PMF.pi μ (eqv1 (a, rest))).toReal * G (eqv1 (a, rest) m) (eqv1 (a, rest) m') =
        (μ m a).toReal *
          ((PMF.pi (fun j : {j // j ≠ m} ↦ μ j.1) rest).toReal * G a (rest j₀)) :=
    fun a rest ↦ by
      have h1 : eqv1 (a, rest) m = a := by simp [eqv1]
      have h2 : eqv1 (a, rest) m' = rest j₀ := by simp [eqv1, j₀, hne]
      rw [h1, h2, piSplit_toReal_dep μ m a rest]; ring
  simp_rw [hs1, ← Finset.mul_sum]
  let eqv2 := (Equiv.piSplitAt j₀ (fun _ : {j : ι // j ≠ m} ↦ α)).symm
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h2 : (∑ rest : {j : ι // j ≠ m} → α,
      (PMF.pi (fun j : {j // j ≠ m} ↦ μ j.1) rest).toReal * G a (rest j₀)) =
      ∑ b : α, (μ m' b).toReal * G a b := by
    rw [← eqv2.sum_comp, Fintype.sum_prod_type]
    have hs2 : ∀ (b : α) (rest2 : {k // k ≠ j₀} → α),
        (PMF.pi (fun j : {j // j ≠ m} ↦ μ j.1) (eqv2 (b, rest2))).toReal *
            G a (eqv2 (b, rest2) j₀) =
          ((μ m' b).toReal * G a b) *
            (PMF.pi (fun k : {k // k ≠ j₀} ↦ μ k.1.1) rest2).toReal := fun b rest2 ↦ by
      have hj0 : eqv2 (b, rest2) j₀ = b := by simp [eqv2]
      rw [hj0, piSplit_toReal_dep (fun j : {j : ι // j ≠ m} ↦ μ j.1) j₀ b rest2]
      dsimp [j₀]; ring
    simp_rw [hs2, ← Finset.mul_sum,
      (PMF.pi (fun k : {k // k ≠ j₀} ↦ μ k.1.1)).sum_toReal_eq_one, mul_one]
  rw [h2, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma sum_pi_centered_sq_dep {n : ℕ} {α : Type*} [Fintype α]
    (μ : Fin n → PMF α) {g : Fin n → α → ℝ}
    (hmean : ∀ i : Fin n, ∑ a : α, (μ i a).toReal * g i a = 0) :
    (∑ w : Fin n → α, (PMF.pi μ w).toReal * (∑ i : Fin n, g i (w i)) ^ 2) =
      ∑ i : Fin n, ∑ a : α, (μ i a).toReal * (g i a) ^ 2 := by
  have hexp : ∀ w : Fin n → α, (PMF.pi μ w).toReal * (∑ i : Fin n, g i (w i)) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (PMF.pi μ w).toReal * (g i (w i) * g j (w j)) := fun w ↦ by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  have hpair : ∀ j : Fin n,
      (∑ w : Fin n → α, (PMF.pi μ w).toReal * (g i (w i) * g j (w j))) =
        if j = i then ∑ a : α, (μ i a).toReal * (g i a) ^ 2 else 0 := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte, ← sq]; exact sum_pi_eval_mul_dep μ (fun a ↦ (g j a) ^ 2) j
    · simp only [hji, ↓reduceIte]; rw [sum_pi_pair_mul_dep μ hji (fun a b ↦ g i a * g j b)]
      have hfac : ∀ a : α, (∑ b : α, (μ i a).toReal * (μ j b).toReal * (g i a * g j b)) =
          ((μ i a).toReal * g i a) * ∑ b : α, (μ j b).toReal * g j b := fun a ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
      simp_rw [hfac, hmean j, mul_zero, Finset.sum_const_zero]
  simp_rw [hpair]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_word_eq_mul_sum_of_mem {X : Type*} [Fintype X] {n : ℕ} (hn : 1 ≤ n)
    {q : PMF X} {x : Fin n → X} (hx : x ∈ finTypeClass hn q) (f : X → ℝ) :
    (∑ i : Fin n, f (x i)) = (n : ℝ) * ∑ a : X, (q a).toReal * f a := by
  classical
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have huniv : (Finset.univ : Finset (Fin n)) =
      Finset.univ.biUnion fun a : X ↦ Finset.univ.filter fun i : Fin n ↦ x i = a := by
    ext i; simp
  have hdisj : ((Finset.univ : Finset X) : Set X).PairwiseDisjoint
      (fun a : X ↦ Finset.univ.filter fun i : Fin n ↦ x i = a) :=
    fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun i hia hib ↦
      hab ((Finset.mem_filter.mp hia).2.symm.trans (Finset.mem_filter.mp hib).2)
  have hpart : (∑ i : Fin n, f (x i)) =
      ∑ a : X, ∑ _i ∈ Finset.univ.filter (fun i : Fin n ↦ x i = a), f a := by
    conv_lhs => rw [huniv, Finset.sum_biUnion hdisj]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i hi ↦ by
      rw [(Finset.mem_filter.mp hi).2]
  rw [hpart, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← (mem_finTypeClass_iff hn q).mp hx, wordEmpiricalPMF_apply,
    div_eq_inv_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul]

private def condInfoVarBound {X Y : Type*} [Fintype X] [Fintype Y]
    (q : PMF X) (W : DiscreteChannel X Y) : ℝ :=
  ∑ a : X, (q a).toReal * ∑ y : Y, (W a y).toReal * (channelInfoDensity q W (a, y)) ^ 2

private lemma fixedWord_blockInfoDensity_var_le {X Y : Type*} [Fintype X] [Fintype Y]
    {n : ℕ} (hn : 1 ≤ n) {q : PMF X} (W : DiscreteChannel X Y)
    {x : Fin n → X} (hx : x ∈ finTypeClass hn q) :
    (∑ y : Fin n → Y, (dmcExtend n W x y).toReal *
        (blockInfoDensity n q W x y - (n : ℝ) * channelMutualInfo q W) ^ 2) ≤
      (n : ℝ) * condInfoVarBound q W := by
  let meanRow : X → ℝ := fun a ↦ ∑ y : Y, (W a y).toReal * channelInfoDensity q W (a, y)
  let g : Fin n → Y → ℝ := fun i y_i ↦ channelInfoDensity q W (x i, y_i) - meanRow (x i)
  have hmean : ∀ i : Fin n, ∑ y_i : Y, (W (x i) y_i).toReal * g i y_i = 0 := fun i ↦ by
    dsimp [g, meanRow]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      (W (x i)).sum_toReal_eq_one, one_mul, sub_self]
  have hsum_mean : (∑ i : Fin n, meanRow (x i)) = (n : ℝ) * channelMutualInfo q W := by
    rw [sum_word_eq_mul_sum_of_mem hn hx meanRow]; congr 1
    rw [← sum_channelJointPMF_mul_channelInfoDensity q W, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [channelJointPMF_apply, ENNReal.toReal_mul, mul_assoc]
  have hcongr : ∀ y : Fin n → Y,
      (dmcExtend n W x y).toReal *
          (blockInfoDensity n q W x y - (n : ℝ) * channelMutualInfo q W) ^ 2 =
        (PMF.pi (fun i : Fin n ↦ W (x i)) y).toReal * (∑ i : Fin n, g i (y i)) ^ 2 :=
    fun y ↦ by
      rw [dmcExtend_apply, blockInfoDensity_def, ← hsum_mean]; congr 2
      dsimp [g]; rw [Finset.sum_sub_distrib]
  simp_rw [hcongr]; rw [sum_pi_centered_sq_dep (fun i : Fin n ↦ W (x i)) hmean]
  have hrow_le : ∀ i : Fin n,
      (∑ y_i : Y, (W (x i) y_i).toReal * (g i y_i) ^ 2) ≤
        ∑ y_i : Y, (W (x i) y_i).toReal * (channelInfoDensity q W (x i, y_i)) ^ 2 := fun i ↦ by
    have hsq : ∀ y_i : Y, (W (x i) y_i).toReal * (g i y_i) ^ 2 =
        (W (x i) y_i).toReal * (channelInfoDensity q W (x i, y_i)) ^ 2 -
          2 * meanRow (x i) * ((W (x i) y_i).toReal * channelInfoDensity q W (x i, y_i)) +
          (meanRow (x i)) ^ 2 * (W (x i) y_i).toReal := fun y_i ↦ by dsimp [g]; ring
    simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      (W (x i)).sum_toReal_eq_one, mul_one]
    have hmean_eq : (∑ y_i : Y, (W (x i) y_i).toReal * channelInfoDensity q W (x i, y_i)) =
        meanRow (x i) := rfl
    rw [hmean_eq]; nlinarith [sq_nonneg (meanRow (x i))]
  exact (Finset.sum_le_sum fun i _ ↦ hrow_le i).trans_eq <| sum_word_eq_mul_sum_of_mem hn hx
    (fun a ↦ ∑ y_i : Y, (W a y_i).toReal * (channelInfoDensity q W (a, y_i)) ^ 2)

private lemma pos_of_prod_pos_fin {n : ℕ} {u : Fin n → ℝ} (hu : ∀ j, 0 ≤ u j)
    (hprod : 0 < ∏ j : Fin n, u j) (i : Fin n) : 0 < u i :=
  lt_of_le_of_ne (hu i) (Ne.symm fun h0 ↦ hprod.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h0))

private lemma fixedWord_threshold_compl_le {X Y : Type*} [Fintype X] [Fintype Y]
    {n : ℕ} (hn : 1 ≤ n) {q : PMF X} (W : DiscreteChannel X Y) {δ : ℝ} (hδ : 0 < δ)
    {x : Fin n → X} (hx : x ∈ finTypeClass hn q) :
    (∑ y : Fin n → Y,
      (channelThresholdSet n q W ((n : ℝ) * (channelMutualInfo q W - δ)))ᶜ.indicator
        (fun z ↦ (dmcExtend n W z.1 z.2).toReal) (x, y)) ≤
      condInfoVarBound q W / ((n : ℝ) * δ ^ 2) := by
  set τ : ℝ := (n : ℝ) * (channelMutualInfo q W - δ)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnδ_pos : 0 < (n : ℝ) * δ := mul_pos hn_pos hδ
  have hpoint : ∀ y : Fin n → Y,
      (channelThresholdSet n q W τ)ᶜ.indicator (fun z ↦ (dmcExtend n W z.1 z.2).toReal) (x, y) *
          ((n : ℝ) * δ) ^ 2 ≤
        (dmcExtend n W x y).toReal *
          (blockInfoDensity n q W x y - (n : ℝ) * channelMutualInfo q W) ^ 2 := fun y ↦ by
    by_cases hmem : (x, y) ∈ (channelThresholdSet n q W τ)ᶜ
    · rw [Set.indicator_of_mem hmem]
      rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := dmcExtend n W x y)) with hw0 | hw_pos
      · rw [← hw0, zero_mul, zero_mul]
      · have hw_pos_i := pos_of_prod_pos_fin (fun _ ↦ ENNReal.toReal_nonneg)
          (by simpa [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod] using hw_pos)
        have hq_pos : ∀ i : Fin n, 0 < (q (x i)).toReal := fun i ↦ by
          rw [← (mem_finTypeClass_iff hn q).mp hx]; exact wordEmpiricalPMF_pos_at_coord hn x i
        have hout_pos : ∀ i : Fin n, 0 < (channelOutputPMF q W (y i)).toReal := fun i ↦ by
          rw [toReal_channelOutputPMF_apply]
          exact lt_of_lt_of_le (mul_pos (hq_pos i) (hw_pos_i i))
            (Finset.single_le_sum (f := fun x' : X ↦ (q x').toReal * (W x' (y i)).toReal)
              (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
              (Finset.mem_univ (x i)))
        have hqn_pos : 0 < (PMF.pi (fun _ : Fin n ↦ channelOutputPMF q W) y).toReal := by
          rw [PMF.pi_apply, ENNReal.toReal_prod]; exact Finset.prod_pos fun i _ ↦ hout_pos i
        have hratio_le : (dmcExtend n W x y).toReal /
            (PMF.pi (fun _ : Fin n ↦ channelOutputPMF q W) y).toReal ≤ (2 : ℝ) ^ τ :=
          (div_le_iff₀ hqn_pos).mpr (by simpa [mem_channelThresholdSet_iff] using hmem)
        have hbid_eq : blockInfoDensity n q W x y =
            Real.logb 2 ((dmcExtend n W x y).toReal /
              (PMF.pi (fun _ : Fin n ↦ channelOutputPMF q W) y).toReal) := by
          rw [dmcExtend_apply, PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod,
            ENNReal.toReal_prod, ← Finset.prod_div_distrib, Real.logb,
            Real.log_prod fun i _ ↦ (div_pos (hw_pos_i i) (hout_pos i)).ne', Finset.sum_div,
            blockInfoDensity_def]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [channelInfoDensity_def, Real.logb]
        have hbid_le : blockInfoDensity n q W x y ≤ τ := by
          rw [hbid_eq, Real.logb]
          have hlog := Real.log_le_log (div_pos hw_pos hqn_pos) hratio_le
          rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
          exact (div_le_iff₀ hlog2).mpr (by linarith)
        have hdiff : (n : ℝ) * δ ≤
            -(blockInfoDensity n q W x y - (n : ℝ) * channelMutualInfo q W) := by
          dsimp [τ] at hbid_le; linarith
        exact mul_le_mul_of_nonneg_left (by nlinarith [mul_self_le_mul_self hnδ_pos.le hdiff])
          hw_pos.le
    · rw [Set.indicator_of_notMem hmem, zero_mul]
      exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hsum := (Finset.sum_le_sum fun y _ ↦ hpoint y).trans
    (fixedWord_blockInfoDensity_var_le hn W hx)
  rw [← Finset.sum_mul] at hsum; rw [le_div_iff₀ (mul_pos hn_pos (sq_pos_of_pos hδ))]; nlinarith

end FixedWordChebyshev

section SanovTypeClassBounds

private lemma exists_type_l1_le_and_ac {X : Type*} [Fintype X] [Nonempty X]
    (p : PMF X) (m : ℕ) :
    ∃ q : PMF X, (finTypeClass (Nat.succ_pos m) q).Nonempty ∧
      (∀ a : X, p a = 0 → q a = 0) ∧
      pmfL1Dist q p ≤ (Fintype.card X : ℝ) / (m + 1 : ℝ) := by
  classical
  let _ : MeasurableSpace X := ⊤
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  let ν : ProbabilityMeasure X := p.toMeasure.toProbabilityMeasure
  obtain ⟨ν_m, hmem, hac, hl1⟩ :=
    TauCeti.Probability.exists_empiricalTypes_absolutelyContinuous_l1_le ν m
  let q : PMF X := (ν_m : Measure X).toPMF
  have hq_apply : ∀ a : X, q a = (ν_m : Measure X) {a} := fun a ↦ Measure.toPMF_apply _ a
  have hν_apply : ∀ a : X, (ν : Measure X) {a} = p a := fun a ↦ by
    dsimp [ν]; exact PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)
  obtain ⟨x₀, hx₀⟩ := (TauCeti.Probability.mem_empiricalTypes_iff).mp hmem
  have hx₀_mem : x₀ ∈ finTypeClass (Nat.succ_pos m) q := by
    rw [mem_finTypeClass_iff]; ext a
    rw [hq_apply, ← hx₀, wordEmpiricalPMF_apply_ennreal,
      TauCeti.Probability.empiricalMeasureOfFintype_apply (measurableSet_singleton a),
      Fintype.card_fin]
    congr 1; rw [Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : x₀ i = a <;> simp [h]
  refine ⟨q, ⟨x₀, hx₀_mem⟩, fun a ha ↦ ?_, ?_⟩
  · rw [hq_apply]; exact hac (by rw [hν_apply, ha])
  · rw [pmfL1Dist_def]; refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans_le hl1
    rw [hq_apply, Measure.real, Measure.real, hν_apply]

private lemma pi_const_on_finTypeClass {X : Type*} [Finite X] {n : ℕ} (hn : 1 ≤ n)
    (q : PMF X) {x x₀ : Fin n → X} (hx : x ∈ finTypeClass hn q)
    (hx₀ : x₀ ∈ finTypeClass hn q) :
    PMF.pi (fun _ : Fin n ↦ q) x = PMF.pi (fun _ : Fin n ↦ q) x₀ := by
  classical
  cases nonempty_fintype X
  have hprod_cnt : ∀ z : Fin n → X, PMF.pi (fun _ : Fin n ↦ q) z =
      ∏ a : X, q a ^ (Finset.univ.filter fun i : Fin n ↦ z i = a).card := fun z ↦ by
    rw [PMF.pi_apply]
    conv_lhs => rw [show (Finset.univ : Finset (Fin n)) =
      Finset.univ.biUnion fun a : X ↦ Finset.univ.filter fun i : Fin n ↦ z i = a by ext; simp]
    rw [Finset.prod_biUnion fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun i hia hib ↦
      hab ((Finset.mem_filter.mp hia).2.symm.trans (Finset.mem_filter.mp hib).2)]
    exact Finset.prod_congr rfl fun a _ ↦
      (Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]).trans (by simp)
  have hcnt_eq : ∀ a : X, (Finset.univ.filter fun i : Fin n ↦ x i = a).card =
      (Finset.univ.filter fun i : Fin n ↦ x₀ i = a).card := fun a ↦ by
    have h1 := congrArg (fun r : PMF X ↦ (r a).toReal)
      (((mem_finTypeClass_iff hn q).mp hx).trans ((mem_finTypeClass_iff hn q).mp hx₀).symm)
    rw [wordEmpiricalPMF_apply, wordEmpiricalPMF_apply] at h1
    exact_mod_cast (div_left_inj₀ (by positivity : (n : ℝ) ≠ 0)).mp h1
  rw [hprod_cnt x, hprod_cnt x₀]
  exact Finset.prod_congr rfl fun a _ ↦ by rw [hcnt_eq a]

private lemma exists_uniform_finTypeClass_bound {X : Type*} [Fintype X] [Nonempty X]
    {m : ℕ} {q : PMF X} (hne : (finTypeClass (Nat.succ_pos m) q).Nonempty) :
    ∃ u : PMF (Fin (m + 1) → X),
      (∀ x ∈ u.support, x ∈ finTypeClass (Nat.succ_pos m) q) ∧
      (∀ x : Fin (m + 1) → X,
        (u x).toReal ≤
          ((m + 2 : ℝ) ^ Fintype.card X) * (PMF.pi (fun _ : Fin (m + 1) ↦ q) x).toReal) := by
  classical
  let hn : 1 ≤ m + 1 := Nat.succ_pos m
  let T : Finset (Fin (m + 1) → X) := Finset.univ.filter fun x ↦ x ∈ finTypeClass hn q
  have hT_ne : T.Nonempty :=
    let ⟨x₀, hx₀⟩ := hne; ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩⟩
  let u : PMF (Fin (m + 1) → X) :=
    PMF.ofFinset (fun x ↦ if x ∈ T then (T.card : ℝ≥0∞)⁻¹ else 0) T
      (by
        rw [Finset.sum_congr rfl fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h,
          Finset.sum_const, nsmul_eq_mul,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hT_ne.card_pos.ne')
            (ENNReal.natCast_ne_top _)])
      (fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx)
  refine ⟨u, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · have hmem : x ∈ T := by
      by_contra hnot
      rw [PMF.mem_support_iff] at hx
      change (if x ∈ T then (T.card : ℝ≥0∞)⁻¹ else 0) ≠ 0 at hx
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)] at hx; exact hx rfl
    exact (Finset.mem_filter.mp hmem).2
  · by_cases hxT : x ∈ T
    · have hx_tc : x ∈ finTypeClass hn q := (Finset.mem_filter.mp hxT).2
      let _ : MeasurableSpace X := ⊤
      have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
      let ν : ProbabilityMeasure X := q.toMeasure.toProbabilityMeasure
      have hν_apply : ∀ a : X, (ν : Measure X) {a} = q a := fun a ↦
        PMF.toMeasure_apply_singleton q a (measurableSet_singleton a)
      have hemp_eq : ∀ (z : Fin (m + 1) → X) (a : X),
          (TauCeti.Probability.empiricalMeasureOfFintype z : Measure X) {a} =
            wordEmpiricalPMF hn z a := fun z a ↦ by
        rw [TauCeti.Probability.empiricalMeasureOfFintype_apply (measurableSet_singleton a),
          Fintype.card_fin, wordEmpiricalPMF_apply_ennreal]
        congr 1; rw [Finset.card_filter]; push_cast
        exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : z i = a <;> simp [h]
      have htc_eq : TauCeti.Probability.typeClass m ν = (T : Set (Fin (m + 1) → X)) := by
        ext z; rw [TauCeti.Probability.mem_typeClass_iff, Finset.mem_coe, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, mem_finTypeClass_iff]
        rw [← ProbabilityMeasure.toMeasure_injective.eq_iff, PMF.ext_iff]
        exact ⟨fun hz a ↦ by rw [← hemp_eq z a, hz, hν_apply a],
          fun hz ↦ Measure.ext_of_singleton fun a ↦ by rw [hemp_eq z a, hz a, hν_apply a]⟩
      have hν_emp : ν ∈ TauCeti.Probability.empiricalTypes X m := by
        rw [← TauCeti.Probability.typeClass_nonempty_iff, htc_eq]; exact hT_ne
      let mPi : Measure (Fin (m + 1) → X) := Measure.pi fun _ : Fin (m + 1) ↦ (ν : Measure X)
      have hmPi_eq : mPi (TauCeti.Probability.typeClass m ν) =
          (T.card : ℝ≥0∞) * PMF.pi (fun _ : Fin (m + 1) ↦ q) x := by
        rw [htc_eq, ← sum_measure_singleton]
        have hterm : ∀ z ∈ T, mPi {z} = PMF.pi (fun _ : Fin (m + 1) ↦ q) x := fun z hz ↦ by
          have hsing : mPi {z} = PMF.pi (fun _ : Fin (m + 1) ↦ q) z := by
            dsimp [mPi]; rw [Measure.pi_singleton]
            exact (Finset.prod_congr rfl fun i _ ↦ hν_apply (z i)).trans
              (PMF.pi_apply (fun _ : Fin (m + 1) ↦ q) z).symm
          rw [hsing]; exact pi_const_on_finTypeClass hn q (Finset.mem_filter.mp hz).2 hx_tc
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hsanov := TauCeti.Probability.inv_pow_mul_exp_neg_mul_sanovRate_le_pi_typeClass ν hν_emp
      rw [TauCeti.Probability.sanovRate_self] at hsanov
      simp only [EReal.coe_ennreal_zero, mul_zero, EReal.exp_zero, mul_one] at hsanov
      have hmPi_real : ((m + 2 : ℝ) ^ Fintype.card X)⁻¹ ≤
          (T.card : ℝ) * (PMF.pi (fun _ : Fin (m + 1) ↦ q) x).toReal := by
        have htr := ENNReal.toReal_mono (measure_ne_top mPi _) hsanov
        change (((((m + 2 : ℝ≥0∞) ^ Fintype.card X)⁻¹ : ℝ≥0∞)).toReal) ≤
          (mPi (TauCeti.Probability.typeClass m ν)).toReal at htr
        rw [hmPi_eq, ENNReal.toReal_mul, ENNReal.toReal_natCast] at htr
        have hpow : ((((m + 2 : ℝ≥0∞) ^ Fintype.card X)⁻¹ : ℝ≥0∞)).toReal =
            ((m + 2 : ℝ) ^ Fintype.card X)⁻¹ := by
          rw [ENNReal.toReal_inv, ENNReal.toReal_pow,
            show (m + 2 : ℝ≥0∞) = ((m + 2 : ℕ) : ℝ≥0∞) by norm_cast,
            ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_ofNat]
        rwa [hpow] at htr
      have hu_eq : (u x).toReal = (T.card : ℝ)⁻¹ := by
        change (if x ∈ T then (T.card : ℝ≥0∞)⁻¹ else 0).toReal = (T.card : ℝ)⁻¹
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxT h), ENNReal.toReal_inv, ENNReal.toReal_natCast]
      rw [hu_eq]
      have hT_pos : (0 : ℝ) < T.card := by exact_mod_cast hT_ne.card_pos
      have hpow_pos : (0 : ℝ) < (m + 2 : ℝ) ^ Fintype.card X := by positivity
      calc (T.card : ℝ)⁻¹
          = (T.card : ℝ)⁻¹ * (((m + 2 : ℝ) ^ Fintype.card X) *
              ((m + 2 : ℝ) ^ Fintype.card X)⁻¹) := by rw [mul_inv_cancel₀ hpow_pos.ne', mul_one]
        _ ≤ (T.card : ℝ)⁻¹ * (((m + 2 : ℝ) ^ Fintype.card X) *
              ((T.card : ℝ) * (PMF.pi (fun _ : Fin (m + 1) ↦ q) x).toReal)) := by gcongr
        _ = ((m + 2 : ℝ) ^ Fintype.card X) * (PMF.pi (fun _ : Fin (m + 1) ↦ q) x).toReal := by
            field_simp
    · have hu0 : (u x).toReal = 0 := by
        change (if x ∈ T then (T.card : ℝ≥0∞)⁻¹ else 0).toReal = 0
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxT), ENNReal.toReal_zero]
      rw [hu0]; exact mul_nonneg (pow_nonneg (by positivity) _) ENNReal.toReal_nonneg

private def condInfoVarCap {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (W : DiscreteChannel X Y) : ℝ :=
  ∑ a : X, ∑ y : Y,
    if 0 < (p a).toReal ∧ 0 < (W a y).toReal then
      (max (-Real.logb 2 (W a y).toReal) (Real.logb 2 (2 / (p a).toReal))) ^ 2
    else 0

private lemma condInfoVarBound_le_cap {X Y : Type*} [Fintype X] [Fintype Y]
    {p q : PMF X} (W : DiscreteChannel X Y) (hac : ∀ a : X, p a = 0 → q a = 0)
    (hlow : ∀ a : X, 0 < (p a).toReal → (p a).toReal / 2 ≤ (q a).toReal) :
    condInfoVarBound q W ≤ condInfoVarCap p W := by
  dsimp [condInfoVarBound, condInfoVarCap]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun y _ ↦ ?_; rw [← mul_assoc]
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := q a)) with hq0 | hq_pos
  · rw [← hq0, zero_mul, zero_mul]; split_ifs <;> positivity
  rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := W a y)) with hw0 | hw_pos
  · rw [← hw0, mul_zero, zero_mul]; split_ifs <;> positivity
  have hp_pos : 0 < (p a).toReal := ENNReal.toReal_pos (fun h0 ↦ by
    have hq_zero := hac a h0; rw [hq_zero, ENNReal.toReal_zero] at hq_pos; exact lt_irrefl 0 hq_pos)
    (p.apply_ne_top a)
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hp_pos, hw_pos⟩ h]
  have hqa_le_one : (q a).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one a)
  have hway_le_one : (W a y).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((W a).coe_le_one y)
  have hout_ge : (q a).toReal * (W a y).toReal ≤ (channelOutputPMF q W y).toReal := by
    rw [toReal_channelOutputPMF_apply]
    exact Finset.single_le_sum (f := fun x' : X ↦ (q x').toReal * (W x' y).toReal)
      (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (Finset.mem_univ a)
  have hout_pos : 0 < (channelOutputPMF q W y).toReal :=
    lt_of_lt_of_le (mul_pos hq_pos hw_pos) hout_ge
  have hout_le_one : (channelOutputPMF q W y).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((channelOutputPMF q W).coe_le_one y)
  have hratio_low : (W a y).toReal ≤ (W a y).toReal / (channelOutputPMF q W y).toReal :=
    (le_div_iff₀ hout_pos).mpr (mul_le_of_le_one_right hw_pos.le hout_le_one)
  have hratio_high : (W a y).toReal / (channelOutputPMF q W y).toReal ≤ 2 / (p a).toReal := by
    calc (W a y).toReal / (channelOutputPMF q W y).toReal
        ≤ (W a y).toReal / ((q a).toReal * (W a y).toReal) :=
          div_le_div_of_nonneg_left hw_pos.le (mul_pos hq_pos hw_pos) hout_ge
      _ = ((q a).toReal)⁻¹ := by field_simp
      _ ≤ ((p a).toReal / 2)⁻¹ := inv_anti₀ (by positivity) (hlow a hp_pos)
      _ = 2 / (p a).toReal := by ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdens_low : Real.logb 2 (W a y).toReal ≤ channelInfoDensity q W (a, y) := by
    rw [channelInfoDensity_def, Real.logb, Real.logb]
    exact div_le_div_of_nonneg_right (Real.log_le_log hw_pos hratio_low) hlog2.le
  have hdens_high : channelInfoDensity q W (a, y) ≤ Real.logb 2 (2 / (p a).toReal) := by
    rw [channelInfoDensity_def, Real.logb, Real.logb]
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (div_pos hw_pos hout_pos) hratio_high) hlog2.le
  set M : ℝ := max (-Real.logb 2 (W a y).toReal) (Real.logb 2 (2 / (p a).toReal))
  have hM_left : -Real.logb 2 (W a y).toReal ≤ M := le_max_left _ _
  have hM_right : Real.logb 2 (2 / (p a).toReal) ≤ M := le_max_right _ _
  have habs_le : |channelInfoDensity q W (a, y)| ≤ M :=
    abs_le.mpr ⟨by linarith, hdens_high.trans hM_right⟩
  have hsq_le : (channelInfoDensity q W (a, y)) ^ 2 ≤ M ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs_le 2
  have hprod_le_one : (q a).toReal * (W a y).toReal ≤ 1 :=
    (mul_le_mul hqa_le_one hway_le_one ENNReal.toReal_nonneg zero_le_one).trans_eq (one_mul 1)
  exact (mul_le_mul hprod_le_one hsq_le (sq_nonneg _) zero_le_one).trans_eq (one_mul _)

end SanovTypeClassBounds

section ConstantCompositionRandomCoding

private def thresholdBlockCode {X Y : Type*} {n M : ℕ} (hM : 0 < M) (q : PMF X)
    (W : DiscreteChannel X Y) (τ : ℝ) (c : Fin M → (Fin n → X)) :
    ChannelBlockCode X Y n M where
  encoder := c
  decoder y := by
    classical
    exact if h : ∃ m : Fin M, (c m, y) ∈ channelThresholdSet n q W τ ∧
        ∀ m' : Fin M, (c m', y) ∈ channelThresholdSet n q W τ → m' = m
      then h.choose else ⟨0, hM⟩

private lemma exists_mem_support_le_of_pmf_expectation_le {α : Type*} [Fintype α] (μ : PMF α)
    {f : α → ℝ} {B : ℝ} (hle : ∑ a : α, (μ a).toReal * f a ≤ B) :
    ∃ a ∈ μ.support, f a ≤ B := by
  by_contra hall; push Not at hall
  obtain ⟨a₀, ha₀⟩ := μ.support_nonempty
  have ha₀_pos : 0 < (μ a₀).toReal :=
    ENNReal.toReal_pos ((μ.mem_support_iff a₀).mp ha₀) (μ.apply_ne_top a₀)
  have hpoint : ∀ a : α, (μ a).toReal * B ≤ (μ a).toReal * f a := fun a ↦ by
    by_cases ha : a ∈ μ.support
    · exact mul_le_mul_of_nonneg_left (hall a ha).le ENNReal.toReal_nonneg
    · have h0 : μ a = 0 := by simpa [PMF.mem_support_iff] using ha
      simp [h0]
  have hstrict : ∑ a : α, (μ a).toReal * B < ∑ a : α, (μ a).toReal * f a :=
    Finset.sum_lt_sum (fun a _ ↦ hpoint a)
      ⟨a₀, Finset.mem_univ a₀, mul_lt_mul_of_pos_left (hall a₀ ha₀) ha₀_pos⟩
  rw [← Finset.sum_mul, μ.sum_toReal_eq_one, one_mul] at hstrict; linarith

private lemma exists_constComp_blockCode_of_type {X Y : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] (m M : ℕ) (hM : 1 ≤ M) {q : PMF X}
    (hne : (finTypeClass (Nat.succ_pos m) q).Nonempty) (W : DiscreteChannel X Y)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ChannelBlockCode X Y (m + 1) M,
      isConstantComposition (Nat.succ_pos m) q C ∧
      avgBlockError W C ≤
        condInfoVarBound q W / ((m + 1 : ℝ) * δ ^ 2) +
          (M : ℝ) * ((m + 2 : ℝ) ^ (2 * Fintype.card X)) *
            (2 : ℝ) ^ (-((m + 1 : ℝ) * (channelMutualInfo q W - δ))) := by
  classical
  let hn : 1 ≤ m + 1 := Nat.succ_pos m
  have hM_pos : 0 < M := hM
  set n : ℕ := m + 1
  set τ : ℝ := (n : ℝ) * (channelMutualInfo q W - δ)
  set pₙ : PMF (Fin n → X) := PMF.pi fun _ : Fin n ↦ q
  set qₙ : PMF (Fin n → Y) := PMF.pi fun _ : Fin n ↦ channelOutputPMF q W
  obtain ⟨u, hu_supp, hu_le⟩ := exists_uniform_finTypeClass_bound hne
  set codePMF : PMF (Fin M → (Fin n → X)) := PMF.pi fun _ : Fin M ↦ u
  set A := channelThresholdSet n q W τ
  let oneFn : ((Fin n → X) × (Fin n → Y)) → ℝ := fun _ ↦ 1
  set Pmiss : ℝ := condInfoVarBound q W / ((n : ℝ) * δ ^ 2)
  set K : ℝ := (m + 2 : ℝ) ^ Fintype.card X
  have hK_sq : K ^ 2 = (m + 2 : ℝ) ^ (2 * Fintype.card X) := by
    dsimp [K]; rw [← pow_mul, mul_comm (Fintype.card X) 2]
  set C_c := thresholdBlockCode hM_pos q W τ
  have hdec_union : ∀ c m₀ y, (if (C_c c).decoder y ≠ m₀ then (1 : ℝ) else 0) ≤
      Aᶜ.indicator oneFn (c m₀, y) +
        ∑ m' ∈ Finset.univ.erase m₀, A.indicator oneFn (c m', y) := fun c m₀ y ↦ by
    split_ifs with herr
    · by_cases hcmy : (c m₀, y) ∈ A
      · have hex : ∃ m' ∈ Finset.univ.erase m₀, (c m', y) ∈ A := by
          by_contra hno; push Not at hno
          have huniq : ∃ k : Fin M, (c k, y) ∈ A ∧ ∀ m' : Fin M, (c m', y) ∈ A → m' = k :=
            ⟨m₀, hcmy, fun m' hm' ↦ by
              by_contra hne'; exact hno m' (Finset.mem_erase.mpr ⟨hne', Finset.mem_univ m'⟩) hm'⟩
          exact herr ((dite_eq_left huniq).trans (huniq.choose_spec.2 m₀ hcmy).symm)
        obtain ⟨m₁, hm₁_mem, hm₁_A⟩ := hex
        have h1 : (1 : ℝ) ≤ ∑ m' ∈ Finset.univ.erase m₀, A.indicator oneFn (c m', y) :=
          (show (1 : ℝ) = A.indicator oneFn (c m₁, y) by simp [oneFn, hm₁_A]).trans_le <|
            Finset.single_le_sum (f := fun m' : Fin M ↦ A.indicator oneFn (c m', y))
              (fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) hm₁_mem
        linarith [Set.indicator_nonneg (s := Aᶜ) (f := oneFn) (fun _ _ ↦ zero_le_one) (c m₀, y)]
      · have h1 : Aᶜ.indicator oneFn (c m₀, y) = 1 := Set.indicator_of_mem hcmy oneFn
        linarith [Finset.sum_nonneg (s := Finset.univ.erase m₀) fun m' _ ↦
          Set.indicator_nonneg (s := A) (f := oneFn) (fun _ _ ↦ zero_le_one) (c m', y)]
    · exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have hcode_exp : ∀ m₀, (∑ c, (codePMF c).toReal * codeWordError W (C_c c) m₀) ≤
      Pmiss + (M : ℝ) * K ^ 2 * (2 : ℝ) ^ (-τ) := fun m₀ ↦ by
    have hpt : ∀ c, codeWordError W (C_c c) m₀ ≤
        (∑ y, Aᶜ.indicator (fun z ↦ (dmcExtend n W (c m₀) z.2).toReal) (c m₀, y)) +
          ∑ m' ∈ Finset.univ.erase m₀, ∑ y,
            A.indicator (fun _ ↦ (dmcExtend n W (c m₀) y).toReal) (c m', y) := fun c ↦ by
      rw [codeWordError_def, show (C_c c).encoder m₀ = c m₀ from rfl]
      calc (∑ y, if (C_c c).decoder y ≠ m₀ then (dmcExtend n W (c m₀) y).toReal else 0)
          ≤ ∑ y, (dmcExtend n W (c m₀) y).toReal * (Aᶜ.indicator oneFn (c m₀, y) +
              ∑ m' ∈ Finset.univ.erase m₀, A.indicator oneFn (c m', y)) :=
            Finset.sum_le_sum fun y _ ↦ by
              have hmul := mul_le_mul_of_nonneg_left (hdec_union c m₀ y)
                (ENNReal.toReal_nonneg (a := dmcExtend n W (c m₀) y))
              split_ifs at hmul ⊢ <;> linarith
        _ = _ := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1
            · exact Finset.sum_congr rfl fun y _ ↦ by
                by_cases h : (c m₀, y) ∈ Aᶜ <;> simp [oneFn, h]
            · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m' _ ↦
                Finset.sum_congr rfl fun y _ ↦ by by_cases h : (c m', y) ∈ A <;> simp [oneFn, h]
    have hexp_le : (∑ c, (codePMF c).toReal * codeWordError W (C_c c) m₀) ≤
        (∑ c, (codePMF c).toReal *
          ∑ y, Aᶜ.indicator (fun z ↦ (dmcExtend n W (c m₀) z.2).toReal) (c m₀, y)) +
        ∑ m' ∈ Finset.univ.erase m₀, ∑ c, (codePMF c).toReal *
          ∑ y, A.indicator (fun _ ↦ (dmcExtend n W (c m₀) y).toReal) (c m', y) :=
      (Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hpt c) ENNReal.toReal_nonneg).trans_eq
        (by
          simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1; rw [Finset.sum_comm])
    have hterm1 : (∑ c, (codePMF c).toReal *
        ∑ y, Aᶜ.indicator (fun z ↦ (dmcExtend n W (c m₀) z.2).toReal) (c m₀, y)) ≤ Pmiss := by
      rw [show codePMF = PMF.pi (fun _ : Fin M ↦ u) from rfl, sum_pi_eval_mul_dep (fun _ ↦ u)
        (fun x ↦ ∑ y, Aᶜ.indicator (fun z ↦ (dmcExtend n W x z.2).toReal) (x, y)) m₀]
      have hterm_le : ∀ x : Fin n → X,
          (u x).toReal * ∑ y, Aᶜ.indicator (fun z ↦ (dmcExtend n W x z.2).toReal) (x, y) ≤
            (u x).toReal * Pmiss := fun x ↦ by
        by_cases hx : x ∈ u.support
        · exact mul_le_mul_of_nonneg_left
            (fixedWord_threshold_compl_le hn W hδ (hu_supp x hx)) ENNReal.toReal_nonneg
        · have hu0 : u x = 0 := by simpa [PMF.mem_support_iff] using hx
          simp [hu0]
      exact (Finset.sum_le_sum fun x _ ↦ hterm_le x).trans_eq <| by
        rw [← Finset.sum_mul, u.sum_toReal_eq_one, one_mul]
    have hterm2 : ∀ m' ∈ Finset.univ.erase m₀, (∑ c, (codePMF c).toReal *
        ∑ y, A.indicator (fun _ ↦ (dmcExtend n W (c m₀) y).toReal) (c m', y)) ≤
          K ^ 2 * (2 : ℝ) ^ (-τ) := fun m' hm' ↦ by
      rw [show codePMF = PMF.pi (fun _ : Fin M ↦ u) from rfl,
        sum_pi_pair_mul_dep (fun _ ↦ u) (Finset.mem_erase.mp hm').1 (fun xm xm' ↦
          ∑ y, A.indicator (fun _ ↦ (dmcExtend n W xm y).toReal) (xm', y))]
      have hpair_eq : (∑ xm', ∑ xm, (pₙ xm).toReal * (pₙ xm').toReal *
            ∑ y, A.indicator (fun _ ↦ (dmcExtend n W xm y).toReal) (xm', y)) =
          ∑ z, A.indicator (fun z ↦ (pₙ z.1).toReal * (qₙ z.2).toReal) z := by
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun xm' _ ↦ ?_
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hA : (xm', y) ∈ A
        · simp only [hA, Set.indicator_of_mem]
          have hq_y : ∑ xm, (pₙ xm).toReal * (dmcExtend n W xm y).toReal = (qₙ y).toReal := by
            rw [← toReal_channelOutputPMF_apply, channelOutputPMF_pi_dmcExtend]
          rw [← hq_y, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        · simp [hA]
      have hdom_sum : (∑ xm, ∑ xm', (u xm).toReal * (u xm').toReal *
            ∑ y, A.indicator (fun _ ↦ (dmcExtend n W xm y).toReal) (xm', y)) ≤
          K ^ 2 * ∑ xm', ∑ xm, (pₙ xm).toReal * (pₙ xm').toReal *
            ∑ y, A.indicator (fun _ ↦ (dmcExtend n W xm y).toReal) (xm', y) := by
        calc _ ≤ ∑ xm, ∑ xm', K ^ 2 * ((pₙ xm).toReal * (pₙ xm').toReal *
                ∑ y, A.indicator (fun _ ↦ (dmcExtend n W xm y).toReal) (xm', y)) :=
              Finset.sum_le_sum fun xm _ ↦ Finset.sum_le_sum fun xm' _ ↦ by
                have hpos_sum : 0 ≤ ∑ y, A.indicator
                    (fun _ ↦ (dmcExtend n W xm y).toReal) (xm', y) :=
                  Finset.sum_nonneg fun _ _ ↦
                    Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _
                have hmul_le : (u xm).toReal * (u xm').toReal ≤
                    K ^ 2 * ((pₙ xm).toReal * (pₙ xm').toReal) :=
                  (mul_le_mul (hu_le xm) (hu_le xm') ENNReal.toReal_nonneg
                    (mul_nonneg (by positivity) ENNReal.toReal_nonneg)).trans_eq (by ring)
                exact (mul_le_mul_of_nonneg_right hmul_le hpos_sum).trans_eq (by ring)
          _ = _ := by simp_rw [← Finset.mul_sum]; rw [Finset.sum_comm]
      exact hdom_sum.trans <| hpair_eq ▸ mul_le_mul_of_nonneg_left
        (channelThresholdSet_prod_prob_le n q W τ) (sq_nonneg K)
    have hsum2 : (∑ m' ∈ Finset.univ.erase m₀, ∑ c, (codePMF c).toReal *
        ∑ y, A.indicator (fun _ ↦ (dmcExtend n W (c m₀) y).toReal) (c m', y)) ≤
        (M : ℝ) * K ^ 2 * (2 : ℝ) ^ (-τ) := by
      have hcard_le : ((Finset.univ.erase m₀).card : ℝ) ≤ M := by
        exact_mod_cast (Finset.card_le_univ (Finset.univ.erase m₀)).trans_eq (Fintype.card_fin M)
      refine (Finset.sum_le_sum fun m' hm' ↦ hterm2 m' hm').trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right hcard_le (by positivity)
    linarith
  have havg_exp : (∑ c, (codePMF c).toReal * avgBlockError W (C_c c)) ≤
      Pmiss + (M : ℝ) * K ^ 2 * (2 : ℝ) ^ (-τ) := by
    have hc : ∀ c, (codePMF c).toReal * avgBlockError W (C_c c) =
        (∑ m₀, (codePMF c).toReal * codeWordError W (C_c c) m₀) / (M : ℝ) := fun c ↦ by
      rw [avgBlockError_def, ← mul_div_assoc, Finset.mul_sum]
    simp_rw [hc, ← Finset.sum_div]; rw [Finset.sum_comm, div_le_iff₀ (Nat.cast_pos.mpr hM_pos)]
    refine (Finset.sum_le_sum fun m₀ _ ↦ hcode_exp m₀).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  obtain ⟨c₀, hc₀_supp, hc₀⟩ := exists_mem_support_le_of_pmf_expectation_le codePMF havg_exp
  refine ⟨C_c c₀, fun m₀ ↦ ?_, ?_⟩
  · have hpi_ne : PMF.pi (fun _ : Fin M ↦ u) c₀ ≠ 0 := (codePMF.mem_support_iff c₀).mp hc₀_supp
    rw [PMF.pi_apply, Finset.prod_ne_zero_iff] at hpi_ne
    exact (mem_finTypeClass_iff hn q).mp
      (hu_supp (c₀ m₀) ((u.mem_support_iff _).mpr (hpi_ne m₀ (Finset.mem_univ m₀))))
  · rw [← hK_sq]; simpa [Pmiss, τ, n, Nat.cast_add, Nat.cast_one] using hc₀

private lemma tendsto_add_one_pow_mul_pow_zero (k : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) ^ k) * r ^ n) Filter.atTop (nhds 0) := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn; simp [Nat.ne_of_gt hn]
  · set c : ℝ := -Real.log r
    have hc_pos : 0 < c := neg_pos.mpr (Real.log_neg hr_pos hr1)
    have hr_eq : ∀ n : ℕ, r ^ n = Real.exp (-c * (n : ℝ)) := fun n ↦ by
      rw [show r = Real.exp (-c) from by dsimp [c]; rw [neg_neg, Real.exp_log hr_pos],
        ← Real.exp_nat_mul, mul_comm]
    have hconst : Filter.Tendsto
        (fun n : ℕ ↦ ((c⁻¹) ^ k * Real.exp c) * ((c * ((n : ℝ) + 1)) ^ k *
          Real.exp (-(c * ((n : ℝ) + 1)))))
        Filter.atTop (nhds (((c⁻¹) ^ k * Real.exp c) * 0)) :=
      tendsto_const_nhds.mul ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp <|
        Filter.Tendsto.const_mul_atTop hc_pos
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [mul_zero] at hconst
    refine hconst.congr fun n ↦ ?_
    rw [hr_eq n, mul_pow, show -(c * ((n : ℝ) + 1)) = -c + (-c * (n : ℝ)) by ring, Real.exp_add]
    have hcc : (c⁻¹) ^ k * c ^ k = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hc_pos.ne', one_pow]
    have hexp1 : Real.exp c * Real.exp (-c) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc ((c⁻¹) ^ k * Real.exp c) * ((c ^ k * ((n : ℝ) + 1) ^ k) *
          (Real.exp (-c) * Real.exp (-c * (n : ℝ))))
        = ((c⁻¹) ^ k * c ^ k) * (Real.exp c * Real.exp (-c)) *
            (((n : ℝ) + 1) ^ k * Real.exp (-c * (n : ℝ))) := by ring
      _ = ((n : ℝ) + 1) ^ k * Real.exp (-c * (n : ℝ)) := by rw [hcc, hexp1, one_mul, one_mul]

/-- **Constant-composition coding theorem for discrete memoryless channels**: for any input
distribution `p` and rate `0 ≤ R` with `R = 0` or `R < I(p, W)`, there exist blocklength
thresholds and approximating types `p_n n → p` admitting constant-composition `(n, M)` codes with
rate `≥ R` and average block error `≤ ε`. -/
theorem exists_constComp_blockCode_of_lt_isConstantComposition {X Y : Type*} [Fintype X]
    [Nonempty X] [Fintype Y] (p : PMF X) (W : DiscreteChannel X Y) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R = 0 ∨ R < channelMutualInfo p W) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (p_n : ℕ → PMF X),
      1 ≤ N ∧
      Filter.Tendsto (fun n ↦ pmfL1Dist (p_n n) p) Filter.atTop (nhds 0) ∧
      ∀ n, N ≤ n → ∃ (hn : 1 ≤ n) (M : ℕ) (C : ChannelBlockCode X Y n M),
        1 ≤ M ∧ R ≤ Real.logb 2 M / (n : ℝ) ∧ avgBlockError W C ≤ ε ∧
        isConstantComposition hn (p_n n) C := by
  classical
  have hseq_raw : ∀ m : ℕ, ∃ q : PMF X, (finTypeClass (Nat.succ_pos m) q).Nonempty ∧
      (∀ a : X, p a = 0 → q a = 0) ∧
      pmfL1Dist q p ≤ (Fintype.card X : ℝ) / (m + 1 : ℝ) := fun m ↦ exists_type_l1_le_and_ac p m
  choose q_seq hne_seq hac_seq hl1_seq using hseq_raw
  let p_n : ℕ → PMF X := fun n ↦ if n = 0 then p else q_seq (n - 1)
  have hp_l1 : Filter.Tendsto (fun n ↦ pmfL1Dist (p_n n) p) Filter.atTop (nhds 0) := by
    have hrhs : Filter.Tendsto (fun n : ℕ ↦ (Fintype.card X : ℝ) * (1 / (n : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa [mul_zero] using (tendsto_const_nhds (x := (Fintype.card X : ℝ))).mul
        tendsto_one_div_atTop_nhds_zero_nat
    refine squeeze_zero' (Eventually.of_forall fun n ↦ pmfL1Dist_nonneg (p_n n) p) ?_ hrhs
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hpn : p_n (m + 1) = q_seq m := by simp [p_n]
    rw [hpn, mul_one_div]; exact_mod_cast hl1_seq m
  rcases hR with rfl | hR_lt
  · refine ⟨1, p_n, le_rfl, hp_l1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hpn : p_n (m + 1) = q_seq m := by simp [p_n]
    obtain ⟨x₀, hx₀⟩ := hne_seq m
    let C : ChannelBlockCode X Y (m + 1) 1 := { encoder := fun _ ↦ x₀, decoder := fun _ ↦ 0 }
    have herr0 : avgBlockError W C = 0 := by
      rw [avgBlockError_def, Finset.sum_eq_zero fun m₀ _ ↦ by
        rw [codeWordError_def, Finset.sum_eq_zero fun y _ ↦ by
          simp [Subsingleton.elim (C.decoder y) m₀]]]
      simp
    refine ⟨Nat.succ_pos m, 1, C, le_rfl, by simp, herr0.le.trans hε.le, fun _ ↦ ?_⟩
    rw [hpn]; exact (mem_finTypeClass_iff (Nat.succ_pos m) (q_seq m)).mp hx₀
  · set δ : ℝ := (channelMutualInfo p W - R) / 4
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hlow_ev : ∀ᶠ n in Filter.atTop,
        ∀ a : X, 0 < (p a).toReal → (p a).toReal / 2 ≤ (p_n n a).toReal := by
      refine Filter.eventually_all.mpr fun a ↦ ?_
      by_cases hpa : 0 < (p a).toReal
      · have hlim_a := (tendsto_pi_nhds.mp (tendsto_pmf_toReal_of_tendsto_pmfL1Dist hp_l1)) a
        filter_upwards [(tendsto_order.mp hlim_a).1 ((p a).toReal / 2) (by linarith)] with n hn
        exact fun _ ↦ hn.le
      · exact Eventually.of_forall fun _ h ↦ False.elim (hpa h)
    have hmi_ev : ∀ᶠ n in Filter.atTop,
        channelMutualInfo p W - δ ≤ channelMutualInfo (p_n n) W := by
      filter_upwards [(tendsto_order.mp (tendsto_channelMutualInfo_of_pmfL1Dist W hp_l1)).1
        (channelMutualInfo p W - δ) (by linarith)] with n hn
      exact hn.le
    set r : ℝ := (2 : ℝ) ^ (-2 * δ)
    have hr0 : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
    have hr1 : r < 1 := by
      simpa [r] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by linarith : -2 * δ < 0)
    let E : ℕ → ℝ := fun n ↦
      condInfoVarCap p W / ((n : ℝ) * δ ^ 2) +
        2 * (((n + 1 : ℝ) ^ (2 * Fintype.card X)) * r ^ n)
    have hE_lim : Filter.Tendsto E Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ condInfoVarCap p W / ((n : ℝ) * δ ^ 2))
          Filter.atTop (nhds 0) := by
        have h0 : Filter.Tendsto (fun n : ℕ ↦ (condInfoVarCap p W / δ ^ 2) * (1 / (n : ℝ)))
            Filter.atTop (nhds 0) := by
          simpa [one_div] using (tendsto_const_nhds (x := condInfoVarCap p W / δ ^ 2)).mul
            tendsto_one_div_atTop_nhds_zero_nat
        exact h0.congr fun n ↦ by rw [div_mul_div_comm, mul_one, mul_comm (δ ^ 2)]
      have h2 : Filter.Tendsto (fun n : ℕ ↦ 2 * (((n + 1 : ℝ) ^ (2 * Fintype.card X)) * r ^ n))
          Filter.atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
          (tendsto_add_one_pow_mul_pow_zero (2 * Fintype.card X) hr0 hr1)
      simpa [E] using h1.add h2
    have hE_ev : ∀ᶠ n in Filter.atTop, E n ≤ ε :=
      ((tendsto_order.mp hE_lim).2 ε hε).mono fun _ h ↦ h.le
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hlow_ev.and (hmi_ev.and hE_ev))
    refine ⟨max 1 N₀, p_n, le_max_left 1 N₀, hp_l1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨hlow_m, hmi_m, hE_m⟩ := hN₀ (m + 1) ((le_max_right 1 N₀).trans hn)
    have hpn : p_n (m + 1) = q_seq m := by simp [p_n]
    rw [hpn] at hlow_m hmi_m ⊢
    set M : ℕ := max 1 ⌈(2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * R)⌉₊
    have hM1 : 1 ≤ M := le_max_left 1 _
    have hM_rate : R ≤ Real.logb 2 M / ((m + 1 : ℕ) : ℝ) := by
      have hn_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hpow_le : (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * R) ≤ (M : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
      have hlog_le := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) _) hpow_le
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog_le
      have hlogb_le : ((m + 1 : ℕ) : ℝ) * R ≤ Real.logb 2 M := by
        rw [Real.logb]; exact (le_div_iff₀ hlog2).mpr hlog_le
      exact (le_div_iff₀ hn_pos).mpr (by linarith)
    have hM_upper : (M : ℝ) ≤ 2 * (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * R) := by
      have hpow_ge1 : 1 ≤ (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * R) :=
        Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg _) hR0)
      have hceil_lt := Nat.ceil_lt_add_one (by linarith : 0 ≤ (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * R))
      dsimp [M]; rw [Nat.cast_max, Nat.cast_one]; exact max_le (by linarith) (by linarith)
    obtain ⟨C, hC_comp, hC_err⟩ := exists_constComp_blockCode_of_type m M hM1 (hne_seq m) W hδ
    have hmiss_le : condInfoVarBound (q_seq m) W / ((m + 1 : ℝ) * δ ^ 2) ≤
        condInfoVarCap p W / (((m + 1 : ℕ) : ℝ) * δ ^ 2) := by
      have hden : 0 < ((m + 1 : ℕ) : ℝ) * δ ^ 2 := by positivity
      exact_mod_cast div_le_div_of_nonneg_right (condInfoVarBound_le_cap W (hac_seq m) hlow_m)
        hden.le
    have hgamma : R + 2 * δ ≤ channelMutualInfo (q_seq m) W - δ := by
      dsimp [δ] at hmi_m ⊢; linarith
    have hexp_rpow : (2 : ℝ) ^ (-((m + 1 : ℝ) * (channelMutualInfo (q_seq m) W - δ))) ≤
        (2 : ℝ) ^ (-((m + 1 : ℝ) * (R + 2 * δ))) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by
        have : (0 : ℝ) ≤ m + 1 := by positivity
        nlinarith)
    have hM_prod : (M : ℝ) * (2 : ℝ) ^ (-((m + 1 : ℝ) * (R + 2 * δ))) ≤ 2 * r ^ (m + 1) := by
      calc (M : ℝ) * (2 : ℝ) ^ (-((m + 1 : ℝ) * (R + 2 * δ)))
          ≤ (2 * (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * R)) *
              (2 : ℝ) ^ (-((m + 1 : ℝ) * (R + 2 * δ))) :=
            mul_le_mul_of_nonneg_right hM_upper (Real.rpow_nonneg (by norm_num) _)
        _ = 2 * (2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * R + -(((m + 1 : ℕ) : ℝ) * (R + 2 * δ))) := by
            rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; push_cast; ring_nf
        _ = 2 * r ^ (m + 1) := by
            rw [show ((m + 1 : ℕ) : ℝ) * R + -(((m + 1 : ℕ) : ℝ) * (R + 2 * δ)) =
                (-2 * δ) * ((m + 1 : ℕ) : ℝ) by ring,
              Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    have hexp_le : (M : ℝ) * ((m + 2 : ℝ) ^ (2 * Fintype.card X)) *
        (2 : ℝ) ^ (-((m + 1 : ℝ) * (channelMutualInfo (q_seq m) W - δ))) ≤
        2 * ((((m + 1 : ℕ) : ℝ) + 1) ^ (2 * Fintype.card X) * r ^ (m + 1)) := by
      have hpow_nn : 0 ≤ (m + 2 : ℝ) ^ (2 * Fintype.card X) := by positivity
      calc (M : ℝ) * ((m + 2 : ℝ) ^ (2 * Fintype.card X)) *
            (2 : ℝ) ^ (-((m + 1 : ℝ) * (channelMutualInfo (q_seq m) W - δ)))
          = ((m + 2 : ℝ) ^ (2 * Fintype.card X)) *
              ((M : ℝ) * (2 : ℝ) ^ (-((m + 1 : ℝ) * (channelMutualInfo (q_seq m) W - δ)))) := by
            ring
        _ ≤ ((m + 2 : ℝ) ^ (2 * Fintype.card X)) *
              ((M : ℝ) * (2 : ℝ) ^ (-((m + 1 : ℝ) * (R + 2 * δ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hexp_rpow (Nat.cast_nonneg M)) hpow_nn
        _ ≤ ((m + 2 : ℝ) ^ (2 * Fintype.card X)) * (2 * r ^ (m + 1)) :=
            mul_le_mul_of_nonneg_left hM_prod hpow_nn
        _ = 2 * ((((m + 1 : ℕ) : ℝ) + 1) ^ (2 * Fintype.card X) * r ^ (m + 1)) := by
            push_cast; ring
    exact ⟨Nat.succ_pos m, M, C, hM1, hM_rate,
      hC_err.trans ((add_le_add hmiss_le hexp_le).trans hE_m), hC_comp⟩

/-- **Constant-composition coding theorem** with explicit empirical coordinate-count equality:
for any input distribution `p` and rate `0 ≤ R` with `R = 0` or `R < I(p, W)`, there exist `N ≥ 1`
and `p_n n → p` in $\ell_1$ admitting `(n, M)` codes of exact constant composition `p_n n`, rate
`≥ R`, and average block error `≤ ε` for all `n ≥ N`. -/
theorem exists_constComp_blockCode_of_lt {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    [DecidableEq X] (p : PMF X) (W : DiscreteChannel X Y) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R = 0 ∨ R < channelMutualInfo p W) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (p_n : ℕ → PMF X),
      1 ≤ N ∧
      Filter.Tendsto (fun n ↦ pmfL1Dist (p_n n) p) Filter.atTop (nhds 0) ∧
      ∀ n, N ≤ n → ∃ (M : ℕ) (C : ChannelBlockCode X Y n M),
        1 ≤ M ∧ R ≤ Real.logb 2 M / (n : ℝ) ∧ avgBlockError W C ≤ ε ∧
        ∀ (m : Fin M) (x : X),
          ((Finset.univ.filter fun i : Fin n ↦ C.encoder m i = x).card : ℝ) / (n : ℝ) =
            (p_n n x).toReal := by
  obtain ⟨N, p_n, hN, hp_l1, hcode⟩ :=
    exists_constComp_blockCode_of_lt_isConstantComposition p W hR0 hR hε
  refine ⟨N, p_n, hN, hp_l1, fun n hn ↦ ?_⟩
  obtain ⟨hn1, M, C, hM, hrate, herr, hcomp⟩ := hcode n hn
  exact ⟨M, C, hM, hrate, herr, (isConstantComposition_iff_card_div hn1 (p_n n) C).mp hcomp⟩

end ConstantCompositionRandomCoding

end Papers.arxiv_2605_31353

end
