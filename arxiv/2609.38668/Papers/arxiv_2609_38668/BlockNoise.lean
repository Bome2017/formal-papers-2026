module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Rondelli, "Z-Sigil: A Public-Key
   Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice Keys",
   arXiv:2609.38668 (v1), https://arxiv.org/abs/2609.38668. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38668.AugmentedLattice
public import Papers.arxiv_2609_38668.ModuleLwe

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Block Decryption Noise: Averaged Bernstein and Fixed-Key Tail Bounds (`arXiv:2609.38668v1`)

Formalizes Sections 6.2 and 6.3 (Lemma 6.2) of Andrea Rondelli, *"Z-Sigil: A Public-Key
Cryptosystem with Chained Selection over a Fiber Bundle of Module-Lattice Keys"*
(`arXiv:2609.38668v1`):

* **Negacyclic error reindexing**: `negacyclicPartnerEquiv`, `negacyclicSign`,
  `unreducedError_coeff_eq`, `fixedKeyNoiseWeight`, `sum_sq_fixedKeyNoiseWeight`.
* **Product-measure bridge for `finPiPMF`**: `finPiPMF_toMeasure_eq_pi`.
* **Lemma 6.2 (`\label{lem:fixedkey}`, `\eqref{eq:fixedkey}`)**: `encBlockCoinsPMF`,
  `fixedKeyError_expectation`, `fixedKeyError_variance`, `fixedKeyError_tail`.
* **Section 6.2 (`\eqref{eq:var}`, `\eqref{eq:bernstein}`)**: `averagedBlockSamplePMF`,
  `averagedError_expectation`, `averagedError_variance`, `averagedError_variance_default`,
  `averagedError_bernstein`, `averagedError_bernstein_default`.

## Source correspondence

* Section 6.2 (`\eqref{eq:var}`, `\eqref{eq:bernstein}`, lines 614–624):
  `averagedBlockSamplePMF`, `averagedError_expectation`, `averagedError_variance`,
  `averagedError_variance_default`, `averagedError_bernstein`, `averagedError_bernstein_default`.
* Section 6.3, Lemma 6.2 (`\label{lem:fixedkey}`, `\eqref{eq:fixedkey}`, lines 626–634):
  `encBlockCoinsPMF`, `fixedKeyError_expectation`, `fixedKeyError_variance`,
  `fixedKeyError_tail`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2609_38668

/-! ### Discrete measurable and countable instances on `NegacyclicIntRing` -/

/-- Discrete `MeasurableSpace` (`⊤`) on `NegacyclicIntRing n`. -/
instance instMeasurableSpaceNegacyclicIntRing (n : ℕ) :
    MeasurableSpace (NegacyclicIntRing n) := ⊤

/-- `DiscreteMeasurableSpace` instance on `NegacyclicIntRing n`. -/
instance instDiscreteMeasurableSpaceNegacyclicIntRing (n : ℕ) :
    DiscreteMeasurableSpace (NegacyclicIntRing n) := ⟨fun _ ↦ trivial⟩

private def polyToList (p : Polynomial ℤ) : List ℤ :=
  List.ofFn fun i : Fin (p.natDegree + 1) ↦ p.coeff i.val

private lemma polyToList_injective : Function.Injective polyToList := by
  intro p q h
  have hlen : p.natDegree + 1 = q.natDegree + 1 := by
    simpa [polyToList] using congrArg List.length h
  ext m
  by_cases hm : m < p.natDegree + 1
  · have hm' : m < q.natDegree + 1 := by omega
    have hget : (polyToList p)[m]'(by simp [polyToList, hm]) =
        (polyToList q)[m]'(by simp [polyToList, hm']) := by simp [h]
    simpa only [polyToList, List.getElem_ofFn] using hget
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

/-- `NegacyclicIntRing n` is countable for every `n : ℕ`. -/
instance instCountableNegacyclicIntRing (n : ℕ) : Countable (NegacyclicIntRing n) := by
  have : Countable (Polynomial ℤ) := polyToList_injective.countable
  exact (intMk_surjective n).countable

/-! ### Negacyclic index involution and coefficient decomposition of `unreducedError` -/

section NegacyclicReindexing

/-- Self-inverse partner index `σ_c(j) ≡ c - j (mod n)` in negacyclic convolution at output
index `c : Fin n`. -/
def negacyclicPartnerEquiv (n : ℕ) (c : Fin n) : Fin n ≃ Fin n where
  toFun j :=
    if h : j.val ≤ c.val then ⟨c.val - j.val, by have := c.isLt; omega⟩
    else ⟨c.val + n - j.val, by have := c.isLt; have := j.isLt; omega⟩
  invFun j :=
    if h : j.val ≤ c.val then ⟨c.val - j.val, by have := c.isLt; omega⟩
    else ⟨c.val + n - j.val, by have := c.isLt; have := j.isLt; omega⟩
  left_inv j := by
    have hc := c.isLt; have hj := j.isLt
    by_cases h : j.val ≤ c.val
    · have h2 : c.val - j.val ≤ c.val := by omega
      ext; simp [h, h2]; omega
    · have h2 : ¬ c.val + n - j.val ≤ c.val := by omega
      ext; simp [h, h2]; omega
  right_inv j := by
    have hc := c.isLt; have hj := j.isLt
    by_cases h : j.val ≤ c.val
    · have h2 : c.val - j.val ≤ c.val := by omega
      ext; simp [h, h2]; omega
    · have h2 : ¬ c.val + n - j.val ≤ c.val := by omega
      ext; simp [h, h2]; omega

/-- Negacyclic sign `+1` when `j ≤ c` and `-1` when `c < j`. -/
def negacyclicSign {n : ℕ} (c j : Fin n) : ℤ :=
  if j.val ≤ c.val then 1 else -1

/-- Every `negacyclicSign c j` has absolute value `1`. -/
@[simp] theorem abs_cast_negacyclicSign {n : ℕ} (c j : Fin n) :
    |(negacyclicSign c j : ℝ)| = 1 := by
  unfold negacyclicSign; split_ifs <;> norm_num

/-- Every `negacyclicSign c j` squares to `1`. -/
@[simp] theorem sq_negacyclicSign {n : ℕ} (c j : Fin n) :
    (negacyclicSign c j) ^ 2 = 1 := by
  unfold negacyclicSign; split_ifs <;> norm_num

private lemma negacyclicMulMat_apply_eq_sign_partner (n : ℕ) (hn : 1 ≤ n)
    (a : NegacyclicIntRing n) (c j : Fin n) :
    negacyclicMulMat n hn a c j =
      negacyclicSign c j * intCoeffEquiv n hn a (negacyclicPartnerEquiv n c j) := by
  rw [negacyclicMulMat_apply]
  unfold negacyclicSign negacyclicPartnerEquiv
  dsimp only [Equiv.coe_fn_mk]
  by_cases h : j.val ≤ c.val <;> simp [h]

/-- Coefficient `c` of a negacyclic product `a * b` as a signed sum along
`negacyclicPartnerEquiv n c`. -/
theorem intCoeffEquiv_mul_eq_partner_sum (n : ℕ) (hn : 1 ≤ n)
    (a b : NegacyclicIntRing n) (c : Fin n) :
    intCoeffEquiv n hn (a * b) c =
      ∑ j : Fin n, negacyclicSign c j *
        intCoeffEquiv n hn a (negacyclicPartnerEquiv n c j) * intCoeffEquiv n hn b j := by
  rw [← negacyclicMulMat_mulVec n hn a b, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [negacyclicMulMat_apply_eq_sign_partner, mul_assoc]

/-- Exact expansion of coefficient `c` of `unreducedError s_int e_int r_int f_int g_int`
(Section 6.2 & Lemma 6.2). -/
theorem unreducedError_coeff_eq {n k : ℕ} (hn : 1 ≤ n)
    (s_int e_int r_int f_int : Fin k → NegacyclicIntRing n) (g_int : NegacyclicIntRing n)
    (c : Fin n) :
    intCoeffEquiv n hn (unreducedError s_int e_int r_int f_int g_int) c =
      (∑ idx : Fin (k * n),
        negacyclicSign c (finProdFinEquiv.symm idx).2 *
          intCoeffEquiv n hn (e_int (finProdFinEquiv.symm idx).1)
            (negacyclicPartnerEquiv n c (finProdFinEquiv.symm idx).2) *
          vecIntCoeff k n hn r_int idx) -
      (∑ idx : Fin (k * n),
        negacyclicSign c (finProdFinEquiv.symm idx).2 *
          intCoeffEquiv n hn (s_int (finProdFinEquiv.symm idx).1)
            (negacyclicPartnerEquiv n c (finProdFinEquiv.symm idx).2) *
          vecIntCoeff k n hn f_int idx) +
      intCoeffEquiv n hn g_int c := by
  change intCoeffEquiv n hn (vecInner e_int r_int + g_int - vecInner s_int f_int) c = _
  rw [intCoeffEquiv_sub, Pi.sub_apply, intCoeffEquiv_add, Pi.add_apply]
  have hinner : ∀ u v : Fin k → NegacyclicIntRing n,
      intCoeffEquiv n hn (vecInner u v) c =
        ∑ idx : Fin (k * n),
          negacyclicSign c (finProdFinEquiv.symm idx).2 *
            intCoeffEquiv n hn (u (finProdFinEquiv.symm idx).1)
              (negacyclicPartnerEquiv n c (finProdFinEquiv.symm idx).2) *
            vecIntCoeff k n hn v idx := fun u v ↦ by
    rw [vecInner_apply, map_sum, Finset.sum_apply, ← finProdFinEquiv.sum_comp]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [intCoeffEquiv_mul_eq_partner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [vecIntCoeff_apply]
  rw [hinner e_int r_int, hinner s_int f_int]
  ring

end NegacyclicReindexing

/-! ### Measure bridge: `(finPiPMF q).toMeasure = Measure.pi` on countable spaces -/

section FinPiMeasureBridge

private lemma pmf_prod_toMeasure_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : PMF α) (Q : PMF β) :
    (P.bind fun a ↦ Q.map fun b ↦ (a, b)).toMeasure = P.toMeasure.prod Q.toMeasure := by
  symm
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [(P.bind fun a ↦ Q.map fun b ↦ (a, b)).toMeasure_apply (hs.prod ht),
    P.toMeasure_apply hs, Q.toMeasure_apply ht]
  have h1 : ∀ (a : α) (b : β),
      (s ×ˢ t).indicator (P.bind fun a' ↦ Q.map fun b' ↦ (a', b')) (a, b) =
        s.indicator P a * t.indicator Q b := by
    intro a b
    have hmass : (P.bind fun a' ↦ Q.map fun b' ↦ (a', b')) (a, b) = P a * Q b := by
      classical
      rw [PMF.bind_apply, tsum_eq_single a]
      · rw [PMF.map_apply, tsum_eq_single b]
        · simp
        · intro b' hb'; simp [hb'.symm]
      · intro a' ha'
        rw [PMF.map_apply]
        refine mul_eq_zero_of_right _ ((tsum_congr fun b' ↦ ?_).trans tsum_zero)
        simp [show (a, b) ≠ (a', b') from fun h ↦ ha' (Prod.ext_iff.mp h).1.symm]
    by_cases ha : a ∈ s <;> by_cases hb : b ∈ t <;> simp [Set.mem_prod, ha, hb, hmass]
  rw [tsum_prod']
  simp_rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

/-- On a discrete countable type `α`, `(finPiPMF p).toMeasure` equals
`Measure.pi (fun i ↦ (p i).toMeasure)`. -/
theorem finPiPMF_toMeasure_eq_pi {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Countable α] {M : ℕ} (p : Fin M → PMF α) :
    (finPiPMF p).toMeasure = Measure.pi (fun i ↦ (p i).toMeasure) := by
  symm
  refine Measure.pi_eq (μ := fun i ↦ (p i).toMeasure) fun s _ ↦ ?_
  induction M with
  | zero =>
    rw [(finPiPMF p).toMeasure_apply MeasurableSet.of_discrete]
    simp [finPiPMF_apply]
  | succ M ih =>
    rw [(finPiPMF p).toMeasure_apply MeasurableSet.of_discrete]
    let e : α × (Fin M → α) ≃ (Fin (M + 1) → α) :=
      { toFun := fun q ↦ Fin.cons q.1 q.2
        invFun := fun f ↦ (f 0, Fin.tail f)
        left_inv := fun q ↦ by simp
        right_inv := fun f ↦ Fin.cons_self_tail f }
    rw [← e.tsum_eq, tsum_prod', Fin.prod_univ_succ]
    have hrow : ∀ a : α,
        (∑' g : Fin M → α, (Set.univ.pi s).indicator (finPiPMF p) (e (a, g))) =
          (s 0).indicator (p 0) a *
            ∏ i : Fin M, (p i.succ).toMeasure (s i.succ) := fun a ↦ by
      by_cases ha : a ∈ s 0
      · have hpt : ∀ g : Fin M → α,
            (Set.univ.pi s).indicator (finPiPMF p) (e (a, g)) =
              p 0 a * (Set.univ.pi fun i : Fin M ↦ s i.succ).indicator
                (finPiPMF fun i ↦ p i.succ) g := fun g ↦ by
          have hmem : e (a, g) ∈ Set.univ.pi s ↔
              g ∈ Set.univ.pi (fun i : Fin M ↦ s i.succ) := by
            simp only [Set.mem_pi, Set.mem_univ, forall_const, e, Equiv.coe_fn_mk]
            exact ⟨fun h i ↦ by simpa using h i.succ,
              fun h ↦ Fin.cases ha fun i ↦ by simpa using h i⟩
          by_cases hg : g ∈ Set.univ.pi (fun i : Fin M ↦ s i.succ)
          · rw [Set.indicator_of_mem (hmem.2 hg), Set.indicator_of_mem hg,
              finPiPMF_apply, Fin.prod_univ_succ, finPiPMF_apply]; rfl
          · rw [Set.indicator_of_notMem (mt hmem.1 hg), Set.indicator_of_notMem hg, mul_zero]
        simp_rw [hpt]
        rw [ENNReal.tsum_mul_left, Set.indicator_of_mem ha]
        congr 1
        rw [← (finPiPMF fun i ↦ p i.succ).toMeasure_apply MeasurableSet.of_discrete]
        exact ih (fun i ↦ p i.succ) (fun i ↦ s i.succ) (fun _ ↦ MeasurableSet.of_discrete)
      · have hpt : ∀ g : Fin M → α,
            (Set.univ.pi s).indicator (finPiPMF p) (e (a, g)) = 0 := fun g ↦
          Set.indicator_of_notMem (fun h ↦ ha (by simpa [e] using h 0 (Set.mem_univ 0))) _
        simp_rw [hpt, tsum_zero, Set.indicator_of_notMem ha, zero_mul]
    simp_rw [hrow, ENNReal.tsum_mul_right]
    congr 1
    rw [(p 0).toMeasure_apply MeasurableSet.of_discrete]

end FinPiMeasureBridge

/-! ### Lemma 6.2 (`lem:fixedkey`, `eq:fixedkey`): Fixed-key noise variance and tail -/

section FixedKeyTail

/-- Fresh per-block encryption coins `(r, f, g)` with independent coefficientwise `CBD_η`
distributions (`r, f ∈ R^k`, `g ∈ R`). -/
def encBlockCoinsPMF (n k η : ℕ) (hn : 1 ≤ n) :
    PMF ((Fin k → NegacyclicIntRing n) × (Fin k → NegacyclicIntRing n) × NegacyclicIntRing n) :=
  (cbdVecPMF n k η hn).bind fun r ↦
    (cbdVecPMF n k η hn).bind fun f ↦
      (cbdPolyPMF n η hn).map fun g ↦ (r, f, g)

/-- Definitional expansion of `encBlockCoinsPMF`. -/
theorem encBlockCoinsPMF_def (n k η : ℕ) (hn : 1 ≤ n) :
    encBlockCoinsPMF n k η hn =
      (cbdVecPMF n k η hn).bind fun r ↦
        (cbdVecPMF n k η hn).bind fun f ↦
          (cbdPolyPMF n η hn).map fun g ↦ (r, f, g) := by rfl

private def vecIntCoeffEquiv (k n : ℕ) (hn : 1 ≤ n) :
    (Fin (k * n) → ℤ) ≃ (Fin k → NegacyclicIntRing n) where
  toFun w p := (intCoeffEquiv n hn).symm fun j ↦ w (finProdFinEquiv (p, j))
  invFun := vecIntCoeff k n hn
  left_inv w := by
    ext idx
    rw [vecIntCoeff_apply, intCoeffEquiv_apply_symm, finProdFinEquiv.apply_symm_apply]
  right_inv v := by
    ext p
    apply (intCoeffEquiv n hn).injective
    ext j
    rw [intCoeffEquiv_apply_symm]
    simp [vecIntCoeff_apply]

/-- Flattened `(k * n + k * n + n)` integer-coefficient equivalence for block coins `(r, f, g)`. -/
def blockCoinsCoeffEquiv (n k : ℕ) (hn : 1 ≤ n) :
    (Fin ((k * n + k * n) + n) → ℤ) ≃
      (Fin k → NegacyclicIntRing n) × (Fin k → NegacyclicIntRing n) × NegacyclicIntRing n where
  toFun ω :=
    (vecIntCoeffEquiv k n hn (fun a ↦ ω (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl a))))),
     vecIntCoeffEquiv k n hn (fun a ↦ ω (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr a))))),
     (intCoeffEquiv n hn).symm (fun j ↦ ω (finSumFinEquiv (Sum.inr j))))
  invFun coins idx :=
    match finSumFinEquiv.symm idx with
    | Sum.inl idx2 =>
      match finSumFinEquiv.symm idx2 with
      | Sum.inl a => vecIntCoeff k n hn coins.1 a
      | Sum.inr a => vecIntCoeff k n hn coins.2.1 a
    | Sum.inr j => intCoeffEquiv n hn coins.2.2 j
  left_inv ω := by
    ext idx
    rcases h1 : finSumFinEquiv.symm idx with idx2 | j
    · obtain rfl : idx = finSumFinEquiv (Sum.inl idx2) := (Equiv.symm_apply_eq _).mp h1
      rcases h2 : finSumFinEquiv.symm idx2 with a | a
      · obtain rfl : idx2 = finSumFinEquiv (Sum.inl a) := (Equiv.symm_apply_eq _).mp h2
        simp only [Equiv.symm_apply_apply]
        exact congrFun ((vecIntCoeffEquiv k n hn).left_inv _) a
      · obtain rfl : idx2 = finSumFinEquiv (Sum.inr a) := (Equiv.symm_apply_eq _).mp h2
        simp only [Equiv.symm_apply_apply]
        exact congrFun ((vecIntCoeffEquiv k n hn).left_inv _) a
    · obtain rfl : idx = finSumFinEquiv (Sum.inr j) := (Equiv.symm_apply_eq _).mp h1
      simp only [Equiv.symm_apply_apply, intCoeffEquiv_apply_symm]
  right_inv := by
    rintro ⟨r, f, g⟩
    simp only [Equiv.symm_apply_apply, Prod.mk.injEq]
    exact ⟨(vecIntCoeffEquiv k n hn).right_inv r,
      (vecIntCoeffEquiv k n hn).right_inv f,
      (intCoeffEquiv n hn).symm_apply_apply g⟩

/-- `encBlockCoinsPMF` is the pushforward of `(k * n + k * n) + n` i.i.d. `CBD_η` variables under
`blockCoinsCoeffEquiv`. -/
theorem encBlockCoinsPMF_eq_map_finPiPMF (n k η : ℕ) (hn : 1 ≤ n) :
    encBlockCoinsPMF n k η hn =
      (finPiPMF fun _ : Fin ((k * n + k * n) + n) ↦ cbdPMF η).map
        (blockCoinsCoeffEquiv n k hn) := by
  classical
  ext ⟨r, f, g⟩
  rw [PMF.map_apply, tsum_eq_single ((blockCoinsCoeffEquiv n k hn).symm (r, f, g))]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte]
    rw [encBlockCoinsPMF_def, PMF.bind_apply, tsum_eq_single r]
    · rw [PMF.bind_apply, tsum_eq_single f]
      · rw [PMF.map_apply, tsum_eq_single g]
        · simp only [↓reduceIte, cbdVecPMF_apply, cbdPolyPMF_apply, finPiPMF_apply]
          rw [← finSumFinEquiv.prod_comp, Fintype.prod_sum_type,
            ← finSumFinEquiv.prod_comp, Fintype.prod_sum_type, ← mul_assoc]
          congr 1
          · simp_rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
            congr 1 <;> refine Finset.prod_congr rfl fun p _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
            · dsimp only [blockCoinsCoeffEquiv, Equiv.coe_fn_symm_mk]
              simp only [Equiv.symm_apply_apply, vecIntCoeff_apply]
            · dsimp only [blockCoinsCoeffEquiv, Equiv.coe_fn_symm_mk]
              simp only [Equiv.symm_apply_apply, vecIntCoeff_apply]
          · refine Finset.prod_congr rfl fun j _ ↦ ?_
            dsimp only [blockCoinsCoeffEquiv, Equiv.coe_fn_symm_mk]
            simp only [Equiv.symm_apply_apply]
        · intro g' hg'; simp [hg'.symm]
      · intro f' hf'
        rw [PMF.map_apply]
        refine mul_eq_zero_of_right _ ((tsum_congr fun g' ↦ ?_).trans tsum_zero)
        simp [hf'.symm]
    · intro r' hr'
      rw [PMF.bind_apply]
      refine mul_eq_zero_of_right _ ((tsum_congr fun f' ↦ ?_).trans tsum_zero)
      rw [PMF.map_apply]
      refine mul_eq_zero_of_right _ ((tsum_congr fun g' ↦ ?_).trans tsum_zero)
      simp [hr'.symm]
  · intro w hw
    simp [show (r, f, g) ≠ blockCoinsCoeffEquiv n k hn w from
      fun h ↦ hw (by rw [h]; simp)]

/-- Fixed-key weight vector `w ∈ ℤ^{(kn + kn) + n}` multiplying the `(kn + kn) + n` independent
`CBD_η` coordinates of `(r, f, g)` in output coefficient `c` of `unreducedError` (Lemma 6.2). -/
def fixedKeyNoiseWeight {n k : ℕ} (hn : 1 ≤ n)
    (s_int e_int : Fin k → NegacyclicIntRing n) (c : Fin n)
    (idx : Fin ((k * n + k * n) + n)) : ℤ :=
  match finSumFinEquiv.symm idx with
  | Sum.inl idx2 =>
    match finSumFinEquiv.symm idx2 with
    | Sum.inl a =>
      negacyclicSign c (finProdFinEquiv.symm a).2 *
        intCoeffEquiv n hn (e_int (finProdFinEquiv.symm a).1)
          (negacyclicPartnerEquiv n c (finProdFinEquiv.symm a).2)
    | Sum.inr a =>
      -(negacyclicSign c (finProdFinEquiv.symm a).2 *
        intCoeffEquiv n hn (s_int (finProdFinEquiv.symm a).1)
          (negacyclicPartnerEquiv n c (finProdFinEquiv.symm a).2))
  | Sum.inr j => if j = c then 1 else 0

/-- Definitional expansion of `fixedKeyNoiseWeight`. -/
theorem fixedKeyNoiseWeight_def {n k : ℕ} (hn : 1 ≤ n)
    (s_int e_int : Fin k → NegacyclicIntRing n) (c : Fin n)
    (idx : Fin ((k * n + k * n) + n)) :
    fixedKeyNoiseWeight hn s_int e_int c idx =
      match finSumFinEquiv.symm idx with
      | Sum.inl idx2 =>
        match finSumFinEquiv.symm idx2 with
        | Sum.inl a =>
          negacyclicSign c (finProdFinEquiv.symm a).2 *
            intCoeffEquiv n hn (e_int (finProdFinEquiv.symm a).1)
              (negacyclicPartnerEquiv n c (finProdFinEquiv.symm a).2)
        | Sum.inr a =>
          -(negacyclicSign c (finProdFinEquiv.symm a).2 *
            intCoeffEquiv n hn (s_int (finProdFinEquiv.symm a).1)
              (negacyclicPartnerEquiv n c (finProdFinEquiv.symm a).2))
      | Sum.inr j => if j = c then 1 else 0 := by rfl

/-- Coefficient `c` of `unreducedError` as a linear combination of flattened `(kn + kn) + n`
independent integer coin coordinates under `blockCoinsCoeffEquiv`. -/
theorem unreducedError_blockCoinsCoeffEquiv {n k : ℕ} (hn : 1 ≤ n)
    (s_int e_int : Fin k → NegacyclicIntRing n) (c : Fin n)
    (ω : Fin ((k * n + k * n) + n) → ℤ) :
    let coins := blockCoinsCoeffEquiv n k hn ω
    (intCoeffEquiv n hn (unreducedError s_int e_int coins.1 coins.2.1 coins.2.2) c : ℝ) =
      ∑ idx : Fin ((k * n + k * n) + n),
        (fixedKeyNoiseWeight hn s_int e_int c idx : ℝ) * (ω idx : ℝ) := by
  intro coins
  have hsymm : (blockCoinsCoeffEquiv n k hn).symm coins = ω :=
    (blockCoinsCoeffEquiv n k hn).symm_apply_apply ω
  have hr : ∀ a : Fin (k * n),
      vecIntCoeff k n hn coins.1 a =
        ω (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl a)))) := fun a ↦ by
    have h := congrFun hsymm (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl a))))
    dsimp only [blockCoinsCoeffEquiv, Equiv.coe_fn_symm_mk] at h
    simpa only [Equiv.symm_apply_apply] using h
  have hf : ∀ a : Fin (k * n),
      vecIntCoeff k n hn coins.2.1 a =
        ω (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr a)))) := fun a ↦ by
    have h := congrFun hsymm (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr a))))
    dsimp only [blockCoinsCoeffEquiv, Equiv.coe_fn_symm_mk] at h
    simpa only [Equiv.symm_apply_apply] using h
  have hg : intCoeffEquiv n hn coins.2.2 c = ω (finSumFinEquiv (Sum.inr c)) := by
    have h := congrFun hsymm (finSumFinEquiv (Sum.inr c))
    dsimp only [blockCoinsCoeffEquiv, Equiv.coe_fn_symm_mk] at h
    simpa only [Equiv.symm_apply_apply] using h
  rw [unreducedError_coeff_eq hn s_int e_int coins.1 coins.2.1 coins.2.2 c]
  simp_rw [hr, hf, hg]
  push_cast
  symm
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type,
    ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  have h1 : (∑ a : Fin (k * n),
      (fixedKeyNoiseWeight hn s_int e_int c
        (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl a)))) : ℝ) *
        (ω (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl a)))) : ℝ)) =
      ∑ a : Fin (k * n),
        (negacyclicSign c (finProdFinEquiv.symm a).2 : ℝ) *
          (intCoeffEquiv n hn (e_int (finProdFinEquiv.symm a).1)
            (negacyclicPartnerEquiv n c (finProdFinEquiv.symm a).2) : ℝ) *
          (ω (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl a)))) : ℝ) :=
    Finset.sum_congr rfl fun a _ ↦ by
      dsimp only [fixedKeyNoiseWeight]
      simp only [Equiv.symm_apply_apply]
      push_cast; ring
  have h2 : (∑ a : Fin (k * n),
      (fixedKeyNoiseWeight hn s_int e_int c
        (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr a)))) : ℝ) *
        (ω (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr a)))) : ℝ)) =
      -∑ a : Fin (k * n),
        (negacyclicSign c (finProdFinEquiv.symm a).2 : ℝ) *
          (intCoeffEquiv n hn (s_int (finProdFinEquiv.symm a).1)
            (negacyclicPartnerEquiv n c (finProdFinEquiv.symm a).2) : ℝ) *
          (ω (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr a)))) : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [fixedKeyNoiseWeight]
    simp only [Equiv.symm_apply_apply]
    push_cast; ring
  have h3 : (∑ j : Fin n,
      (fixedKeyNoiseWeight hn s_int e_int c (finSumFinEquiv (Sum.inr j)) : ℝ) *
        (ω (finSumFinEquiv (Sum.inr j)) : ℝ)) =
      (ω (finSumFinEquiv (Sum.inr c)) : ℝ) := by
    have hpt : ∀ j : Fin n,
        (fixedKeyNoiseWeight hn s_int e_int c (finSumFinEquiv (Sum.inr j)) : ℝ) *
          (ω (finSumFinEquiv (Sum.inr j)) : ℝ) =
        if j = c then (ω (finSumFinEquiv (Sum.inr c)) : ℝ) else 0 := fun j ↦ by
      dsimp only [fixedKeyNoiseWeight]
      simp only [Equiv.symm_apply_apply]
      split_ifs with hj <;> simp [hj]
    simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ]
    simp
  rw [h1, h2, h3]
  ring

/-- The squared fixed-key weights sum to `S + 1 = keySqNorm k n hn s_int e_int + 1` (Lemma 6.2
proof, line 633). -/
theorem sum_sq_fixedKeyNoiseWeight {n k : ℕ} (hn : 1 ≤ n)
    (s_int e_int : Fin k → NegacyclicIntRing n) (c : Fin n) :
    ∑ idx : Fin ((k * n + k * n) + n), (fixedKeyNoiseWeight hn s_int e_int c idx : ℝ) ^ 2 =
      (keySqNorm k n hn s_int e_int : ℝ) + 1 := by
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type,
    ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  have hpart : ∀ v : Fin k → NegacyclicIntRing n,
      (∑ a : Fin (k * n),
        ((negacyclicSign c (finProdFinEquiv.symm a).2 *
          intCoeffEquiv n hn (v (finProdFinEquiv.symm a).1)
            (negacyclicPartnerEquiv n c (finProdFinEquiv.symm a).2) : ℤ) : ℝ) ^ 2) =
      ∑ a : Fin (k * n), ((vecIntCoeff k n hn v a).natAbs : ℝ) ^ 2 := fun v ↦ by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
      ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hsimp : (∑ j : Fin n,
        ((negacyclicSign c (finProdFinEquiv.symm (finProdFinEquiv (p, j))).2 *
          intCoeffEquiv n hn (v (finProdFinEquiv.symm (finProdFinEquiv (p, j))).1)
            (negacyclicPartnerEquiv n c
              (finProdFinEquiv.symm (finProdFinEquiv (p, j))).2) : ℤ) : ℝ) ^ 2) =
        ∑ j : Fin n, (intCoeffEquiv n hn (v p) (negacyclicPartnerEquiv n c j) : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Equiv.symm_apply_apply]
      push_cast
      rw [mul_pow, ← sq_abs (negacyclicSign c j : ℝ), abs_cast_negacyclicSign, one_pow, one_mul]
    rw [hsimp, (negacyclicPartnerEquiv n c).sum_comp
      (fun j ↦ (intCoeffEquiv n hn (v p) j : ℝ) ^ 2)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [vecIntCoeff_apply, Equiv.symm_apply_apply]
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
  have he : (∑ a : Fin (k * n),
      (fixedKeyNoiseWeight hn s_int e_int c
        (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inl a)))) : ℝ) ^ 2) =
      ∑ a : Fin (k * n), ((vecIntCoeff k n hn e_int a).natAbs : ℝ) ^ 2 := by
    refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans (hpart e_int)
    dsimp only [fixedKeyNoiseWeight]
    simp only [Equiv.symm_apply_apply]
  have hs : (∑ a : Fin (k * n),
      (fixedKeyNoiseWeight hn s_int e_int c
        (finSumFinEquiv (Sum.inl (finSumFinEquiv (Sum.inr a)))) : ℝ) ^ 2) =
      ∑ a : Fin (k * n), ((vecIntCoeff k n hn s_int a).natAbs : ℝ) ^ 2 := by
    refine (Finset.sum_congr rfl fun a _ ↦ ?_).trans (hpart s_int)
    dsimp only [fixedKeyNoiseWeight]
    simp only [Equiv.symm_apply_apply]
    push_cast; ring
  have hg : (∑ j : Fin n,
      (fixedKeyNoiseWeight hn s_int e_int c (finSumFinEquiv (Sum.inr j)) : ℝ) ^ 2) = 1 := by
    have hpt : ∀ j : Fin n,
        (fixedKeyNoiseWeight hn s_int e_int c (finSumFinEquiv (Sum.inr j)) : ℝ) ^ 2 =
        if j = c then 1 else 0 := fun j ↦ by
      dsimp only [fixedKeyNoiseWeight]
      simp only [Equiv.symm_apply_apply]
      split_ifs <;> norm_num
    simp_rw [hpt, Finset.sum_ite_eq', Finset.mem_univ]
    simp
  rw [he, hs, hg, keySqNorm_def]
  push_cast; ring

/-- Measure-level equality identifying `(encBlockCoinsPMF n k η hn).toMeasure` with the
pushforward of the product `CBD_η` measure on `Fin ((k * n + k * n) + n) → ℤ`. -/
theorem encBlockCoinsPMF_toMeasure_eq_map_pi (n k η : ℕ) (hn : 1 ≤ n) :
    (encBlockCoinsPMF n k η hn).toMeasure =
      (Measure.pi fun _ : Fin ((k * n + k * n) + n) ↦ (cbdPMF η).toMeasure).map
        (blockCoinsCoeffEquiv n k hn) := by
  rw [encBlockCoinsPMF_eq_map_finPiPMF,
    ← PMF.toMeasure_map _ _ Measurable.of_discrete,
    finPiPMF_toMeasure_eq_pi]

/-- Fixed-key decryption error has expectation `0` under `encBlockCoinsPMF` (Lemma 6.2). -/
theorem fixedKeyError_expectation {n k : ℕ} (hn : 1 ≤ n) (η : ℕ)
    (s_int e_int : Fin k → NegacyclicIntRing n) (c : Fin n) :
    ∫ coins, (intCoeffEquiv n hn (unreducedError s_int e_int coins.1 coins.2.1 coins.2.2) c : ℝ)
      ∂(encBlockCoinsPMF n k η hn).toMeasure = 0 := by
  rw [encBlockCoinsPMF_toMeasure_eq_map_pi,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  simp_rw [unreducedError_blockCoinsCoeffEquiv hn s_int e_int c]
  exact weightedCbdSum_expectation ((k * n + k * n) + n) η (fixedKeyNoiseWeight hn s_int e_int c)

/-- Lemma 6.2 (`\label{lem:fixedkey}`, `\eqref{eq:fixedkey}`): conditional on fixed integer
representatives `s_int, e_int`, the decryption error `δ_c` has variance `(η / 2) * (S + 1)`. -/
theorem fixedKeyError_variance {n k : ℕ} (hn : 1 ≤ n) (η : ℕ)
    (s_int e_int : Fin k → NegacyclicIntRing n) (c : Fin n) :
    Var[fun coins ↦
        (intCoeffEquiv n hn (unreducedError s_int e_int coins.1 coins.2.1 coins.2.2) c : ℝ);
      (encBlockCoinsPMF n k η hn).toMeasure] =
      ((η : ℝ) / 2) * ((keySqNorm k n hn s_int e_int : ℝ) + 1) := by
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable,
    fixedKeyError_expectation hn η s_int e_int c]
  simp only [sub_zero]
  rw [encBlockCoinsPMF_toMeasure_eq_map_pi,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  simp_rw [unreducedError_blockCoinsCoeffEquiv hn s_int e_int c]
  rw [weightedCbdSum_variance, sum_sq_fixedKeyNoiseWeight]

/-- Lemma 6.2 (`\label{lem:fixedkey}`, `\eqref{eq:fixedkey}`): conditional on fixed integer
representatives `s_int, e_int`, for any `0 ≤ a`,
`Pr(|δ_c| ≥ a | s_int, e_int) ≤ 2 * exp (-a^2 / (η * (S + 1)))`. -/
theorem fixedKeyError_tail {n k : ℕ} (hn : 1 ≤ n) (η : ℕ)
    (s_int e_int : Fin k → NegacyclicIntRing n) (c : Fin n) {a : ℝ} (ha : 0 ≤ a) :
    (encBlockCoinsPMF n k η hn).toMeasure.real
        {coins | a ≤ |(intCoeffEquiv n hn
          (unreducedError s_int e_int coins.1 coins.2.1 coins.2.2) c : ℝ)|} ≤
      2 * Real.exp (-a ^ 2 / ((η : ℝ) * ((keySqNorm k n hn s_int e_int : ℝ) + 1))) := by
  rw [encBlockCoinsPMF_toMeasure_eq_map_pi,
    Measure.real, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    ← Measure.real]
  simp_rw [Set.preimage_ofPred_eq, unreducedError_blockCoinsCoeffEquiv hn s_int e_int c]
  refine (weightedCbdSum_tail ((k * n + k * n) + n) η
    (fixedKeyNoiseWeight hn s_int e_int c) ha).trans_eq ?_
  rw [sum_sq_fixedKeyNoiseWeight]

end FixedKeyTail

/-! ### Section 6.2 (`eq:var`, `eq:bernstein`): Averaged error variance and Bernstein bound -/

section AveragedBernstein

/-- Joint distribution of `(s_t, e_t)` and fresh encryption coins `(r, f, g)` for one block at a
fixed fibre `t` (Section 6.2). -/
def averagedBlockSamplePMF (n k η : ℕ) (hn : 1 ≤ n) :
    PMF ((Fin k → NegacyclicIntRing n) × (Fin k → NegacyclicIntRing n) ×
      (Fin k → NegacyclicIntRing n) × (Fin k → NegacyclicIntRing n) × NegacyclicIntRing n) :=
  (cbdVecPMF n k η hn).bind fun s_int ↦
    (cbdVecPMF n k η hn).bind fun e_int ↦
      (encBlockCoinsPMF n k η hn).map fun coins ↦
        (s_int, e_int, coins.1, coins.2.1, coins.2.2)

/-- Definitional expansion of `averagedBlockSamplePMF`. -/
theorem averagedBlockSamplePMF_def (n k η : ℕ) (hn : 1 ≤ n) :
    averagedBlockSamplePMF n k η hn =
      (cbdVecPMF n k η hn).bind fun s_int ↦
        (cbdVecPMF n k η hn).bind fun e_int ↦
          (encBlockCoinsPMF n k η hn).map fun coins ↦
            (s_int, e_int, coins.1, coins.2.1, coins.2.2) := by rfl

private def averagedErrorSign {n k : ℕ} (c : Fin n) (idx : Fin (k * n + k * n)) : ℝ :=
  match finSumFinEquiv.symm idx with
  | Sum.inl a => (negacyclicSign c (finProdFinEquiv.symm a).2 : ℝ)
  | Sum.inr a => -(negacyclicSign c (finProdFinEquiv.symm a).2 : ℝ)

private lemma abs_averagedErrorSign {n k : ℕ} (c : Fin n) (idx : Fin (k * n + k * n)) :
    |averagedErrorSign c idx| = 1 := by
  unfold averagedErrorSign
  rcases finSumFinEquiv.symm idx with a | a <;> simp

private def averagedErrorExtract {n k : ℕ} (hn : 1 ≤ n) (c : Fin n)
    (samp : (Fin k → NegacyclicIntRing n) × (Fin k → NegacyclicIntRing n) ×
      (Fin k → NegacyclicIntRing n) × (Fin k → NegacyclicIntRing n) × NegacyclicIntRing n) :
    (Fin (k * n + k * n) → ℤ × ℤ) × ℤ :=
  (fun idx ↦
    match finSumFinEquiv.symm idx with
    | Sum.inl a =>
      let pj := finProdFinEquiv.symm a
      (intCoeffEquiv n hn (samp.2.1 pj.1) (negacyclicPartnerEquiv n c pj.2),
       vecIntCoeff k n hn samp.2.2.1 a)
    | Sum.inr a =>
      let pj := finProdFinEquiv.symm a
      (intCoeffEquiv n hn (samp.1 pj.1) (negacyclicPartnerEquiv n c pj.2),
       vecIntCoeff k n hn samp.2.2.2.1 a),
   intCoeffEquiv n hn samp.2.2.2.2 c)

private lemma unreducedError_eq_cbdInnerPlusSingle {n k : ℕ} (hn : 1 ≤ n) (c : Fin n)
    (samp : (Fin k → NegacyclicIntRing n) × (Fin k → NegacyclicIntRing n) ×
      (Fin k → NegacyclicIntRing n) × (Fin k → NegacyclicIntRing n) × NegacyclicIntRing n) :
    (intCoeffEquiv n hn
        (unreducedError samp.1 samp.2.1 samp.2.2.1 samp.2.2.2.1 samp.2.2.2.2) c : ℝ) =
      cbdInnerPlusSingle (averagedErrorSign c) (averagedErrorExtract hn c samp) := by
  rw [unreducedError_coeff_eq hn, cbdInnerPlusSingle_def,
    ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  push_cast
  have h1 : (∑ a : Fin (k * n),
      averagedErrorSign c (finSumFinEquiv (Sum.inl a)) *
        (((averagedErrorExtract hn c samp).1 (finSumFinEquiv (Sum.inl a))).1 : ℝ) *
        (((averagedErrorExtract hn c samp).1 (finSumFinEquiv (Sum.inl a))).2 : ℝ)) =
      ∑ a : Fin (k * n),
        (negacyclicSign c (finProdFinEquiv.symm a).2 : ℝ) *
          (intCoeffEquiv n hn (samp.2.1 (finProdFinEquiv.symm a).1)
            (negacyclicPartnerEquiv n c (finProdFinEquiv.symm a).2) : ℝ) *
          (vecIntCoeff k n hn samp.2.2.1 a : ℝ) :=
    Finset.sum_congr rfl fun a _ ↦ by simp [averagedErrorSign, averagedErrorExtract]
  have h2 : (∑ a : Fin (k * n),
      averagedErrorSign c (finSumFinEquiv (Sum.inr a)) *
        (((averagedErrorExtract hn c samp).1 (finSumFinEquiv (Sum.inr a))).1 : ℝ) *
        (((averagedErrorExtract hn c samp).1 (finSumFinEquiv (Sum.inr a))).2 : ℝ)) =
      -∑ a : Fin (k * n),
        (negacyclicSign c (finProdFinEquiv.symm a).2 : ℝ) *
          (intCoeffEquiv n hn (samp.1 (finProdFinEquiv.symm a).1)
            (negacyclicPartnerEquiv n c (finProdFinEquiv.symm a).2) : ℝ) *
          (vecIntCoeff k n hn samp.2.2.2.1 a : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [averagedErrorSign, averagedErrorExtract]
    simp only [Equiv.symm_apply_apply]
    ring
  rw [h1, h2]
  simp [averagedErrorExtract]
  ring

private lemma cbdPolyPMF_map_eval (n η : ℕ) (hn : 1 ≤ n) (c : Fin n) :
    (cbdPolyPMF n η hn).map (fun g ↦ intCoeffEquiv n hn g c) = cbdPMF η := by
  classical
  have hdef : cbdPolyPMF n η hn =
      (finPiPMF fun _ : Fin n ↦ cbdPMF η).map (intCoeffEquiv n hn).symm := rfl
  rw [hdef, PMF.map_comp]
  have hcomp : (fun g ↦ intCoeffEquiv n hn g c) ∘ (intCoeffEquiv n hn).symm =
      fun f : Fin n → ℤ ↦ f c := by ext f; simp
  rw [hcomp]
  let eswap : (Fin n → ℤ) ≃ (Fin n → ℤ) :=
    Equiv.piCongrLeft' (fun _ ↦ ℤ) (Equiv.swap (⟨0, hn⟩ : Fin n) c)
  have hpi : (finPiPMF fun _ : Fin n ↦ cbdPMF η).map eswap =
      finPiPMF fun _ : Fin n ↦ cbdPMF η := by
    ext f
    rw [PMF.map_apply, tsum_eq_single (eswap.symm f)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, finPiPMF_apply]
      exact Fintype.prod_equiv (Equiv.swap (⟨0, hn⟩ : Fin n) c).symm _ _ fun j ↦ by simp [eswap]
    · intro f' hf'; simp [show f ≠ eswap f' from fun h ↦ hf' (by rw [h]; simp)]
  rw [← hpi, PMF.map_comp]
  have hev : (fun f : Fin n → ℤ ↦ f c) ∘ eswap =
      (fun g : Fin 1 → ℤ ↦ g 0) ∘ (fun f : Fin n → ℤ ↦ fun i : Fin 1 ↦ f (Fin.castLE hn i)) := by
    ext f
    have h0 : Fin.castLE hn (0 : Fin 1) = ⟨0, hn⟩ := rfl
    simp [eswap, h0]
  rw [hev, ← PMF.map_comp, finPiPMF_map_castLE hn]
  ext z
  rw [PMF.map_apply, tsum_eq_single (fun _ : Fin 1 ↦ z)]
  · simp [finPiPMF_apply]
  · intro g hg
    simp [show z ≠ g 0 from fun h ↦ hg (by ext i; rw [Subsingleton.elim i 0, h])]

private lemma averagedBlockSamplePMF_map_extract (n k η : ℕ) (hn : 1 ≤ n) (c : Fin n) :
    (averagedBlockSamplePMF n k η hn).map (averagedErrorExtract hn c) =
      (finPiPMF fun _ : Fin (k * n + k * n) ↦
        (cbdPMF η).bind fun x ↦ (cbdPMF η).map fun y ↦ (x, y)).bind fun pairs ↦
          (cbdPMF η).map fun z ↦ (pairs, z) := by
  classical
  let pairPMF : PMF (ℤ × ℤ) := (cbdPMF η).bind fun x ↦ (cbdPMF η).map fun y ↦ (x, y)
  have hpair_apply : ∀ pq : ℤ × ℤ, pairPMF pq = cbdPMF η pq.1 * cbdPMF η pq.2 := by
    rintro ⟨x, y⟩
    rw [PMF.bind_apply, tsum_eq_single x]
    · rw [PMF.map_apply, tsum_eq_single y]
      · simp
      · intro y' hy'; simp [hy'.symm]
    · intro x' hx'
      rw [PMF.map_apply]
      refine mul_eq_zero_of_right _ ((tsum_congr fun y' ↦ ?_).trans tsum_zero)
      simp [show (x, y) ≠ (x', y') from fun h ↦ hx' (Prod.ext_iff.mp h).1.symm]
  let partnerVecEquiv : (Fin k → NegacyclicIntRing n) ≃ (Fin (k * n) → ℤ) :=
    { toFun := fun v a ↦
        let pj := finProdFinEquiv.symm a
        intCoeffEquiv n hn (v pj.1) (negacyclicPartnerEquiv n c pj.2)
      invFun := fun w p ↦ (intCoeffEquiv n hn).symm fun j ↦
        w (finProdFinEquiv (p, (negacyclicPartnerEquiv n c).symm j))
      left_inv := fun v ↦ by
        ext p; apply (intCoeffEquiv n hn).injective; ext j
        simp
      right_inv := fun w ↦ by
        ext a
        simp only [intCoeffEquiv_apply_symm, Equiv.symm_apply_apply]
        exact congrArg w (finProdFinEquiv.apply_symm_apply a) }
  let rawVecEquiv : (Fin k → NegacyclicIntRing n) ≃ (Fin (k * n) → ℤ) :=
    (vecIntCoeffEquiv k n hn).symm
  have hpart_pmf : (cbdVecPMF n k η hn).map partnerVecEquiv =
      finPiPMF fun _ : Fin (k * n) ↦ cbdPMF η := by
    ext w
    rw [PMF.map_apply, tsum_eq_single (partnerVecEquiv.symm w)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, cbdVecPMF_apply, cbdPolyPMF_apply,
        finPiPMF_apply, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [← (negacyclicPartnerEquiv n c).prod_comp]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp [partnerVecEquiv]
    · intro v hv; simp [show w ≠ partnerVecEquiv v from fun h ↦ hv (by rw [h]; simp)]
  have hraw_pmf : (cbdVecPMF n k η hn).map rawVecEquiv =
      finPiPMF fun _ : Fin (k * n) ↦ cbdPMF η := by
    ext w
    rw [PMF.map_apply, tsum_eq_single (rawVecEquiv.symm w)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, cbdVecPMF_apply, cbdPolyPMF_apply,
        finPiPMF_apply, ← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun p _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
      simp [rawVecEquiv, vecIntCoeffEquiv]
    · intro v hv; simp [show w ≠ rawVecEquiv v from fun h ↦ hv (by rw [h]; simp)]
  let pack4 : ((Fin (k * n) → ℤ) × (Fin (k * n) → ℤ) × (Fin (k * n) → ℤ) × (Fin (k * n) → ℤ)) ≃
      (Fin (k * n + k * n) → ℤ × ℤ) :=
    { toFun := fun q idx ↦
        match finSumFinEquiv.symm idx with
        | Sum.inl a => (q.2.1 a, q.2.2.1 a)
        | Sum.inr a => (q.1 a, q.2.2.2 a)
      invFun := fun pairs ↦
        (fun a ↦ (pairs (finSumFinEquiv (Sum.inr a))).1,
         fun a ↦ (pairs (finSumFinEquiv (Sum.inl a))).1,
         fun a ↦ (pairs (finSumFinEquiv (Sum.inl a))).2,
         fun a ↦ (pairs (finSumFinEquiv (Sum.inr a))).2)
      left_inv := fun ⟨sW, eW, rW, fW⟩ ↦ by
        dsimp only
        simp only [Equiv.symm_apply_apply]
      right_inv := fun pairs ↦ by
        funext idx
        rcases h : finSumFinEquiv.symm idx with a | a <;>
        · obtain rfl : idx = finSumFinEquiv _ := (Equiv.symm_apply_eq _).mp h
          dsimp only
          simp only [Equiv.symm_apply_apply] }
  have hexpr : (averagedBlockSamplePMF n k η hn).map (averagedErrorExtract hn c) =
      (((cbdVecPMF n k η hn).map partnerVecEquiv).bind fun sW ↦
        ((cbdVecPMF n k η hn).map partnerVecEquiv).bind fun eW ↦
          ((cbdVecPMF n k η hn).map rawVecEquiv).bind fun rW ↦
            ((cbdVecPMF n k η hn).map rawVecEquiv).map fun fW ↦
              pack4 (sW, eW, rW, fW)).bind fun pairs ↦
        ((cbdPolyPMF n η hn).map (fun g ↦ intCoeffEquiv n hn g c)).map fun gc ↦ (pairs, gc) := by
    simp only [averagedBlockSamplePMF, encBlockCoinsPMF_def, PMF.map_bind, PMF.bind_map,
      PMF.bind_bind, PMF.map_comp, Function.comp_def]
    congr
  rw [hexpr, hpart_pmf, hraw_pmf, cbdPolyPMF_map_eval]
  congr 1
  ext pairs
  obtain ⟨⟨sW₀, eW₀, rW₀, fW₀⟩, rfl⟩ := pack4.surjective pairs
  have hneq : ∀ sW eW rW fW,
      pack4 (sW₀, eW₀, rW₀, fW₀) = pack4 (sW, eW, rW, fW) ↔
        sW = sW₀ ∧ eW = eW₀ ∧ rW = rW₀ ∧ fW = fW₀ := fun sW eW rW fW ↦ by
    rw [pack4.apply_eq_iff_eq]
    simp [eq_comm]
  rw [PMF.bind_apply, tsum_eq_single sW₀]
  · rw [PMF.bind_apply, tsum_eq_single eW₀]
    · rw [PMF.bind_apply, tsum_eq_single rW₀]
      · rw [PMF.map_apply, tsum_eq_single fW₀]
        · simp only [↓reduceIte, finPiPMF_apply]
          change _ = ∏ i : Fin (k * n + k * n), pairPMF (pack4 (sW₀, eW₀, rW₀, fW₀) i)
          simp_rw [hpair_apply]
          rw [← finSumFinEquiv.prod_comp, Fintype.prod_sum_type,
            Finset.prod_mul_distrib, Finset.prod_mul_distrib]
          dsimp only [pack4, Equiv.coe_fn_mk]
          simp only [Equiv.symm_apply_apply]
          ac_rfl
        · intro fW hfW; simp [hneq, hfW]
      · intro rW hrW
        rw [PMF.map_apply]
        refine mul_eq_zero_of_right _ ((tsum_congr fun fW ↦ ?_).trans tsum_zero)
        simp [hneq, hrW]
    · intro eW heW
      rw [PMF.bind_apply]
      refine mul_eq_zero_of_right _ ((tsum_congr fun rW ↦ ?_).trans tsum_zero)
      rw [PMF.map_apply]
      refine mul_eq_zero_of_right _ ((tsum_congr fun fW ↦ ?_).trans tsum_zero)
      simp [hneq, heW]
  · intro sW hsW
    rw [PMF.bind_apply]
    refine mul_eq_zero_of_right _ ((tsum_congr fun eW ↦ ?_).trans tsum_zero)
    rw [PMF.bind_apply]
    refine mul_eq_zero_of_right _ ((tsum_congr fun rW ↦ ?_).trans tsum_zero)
    rw [PMF.map_apply]
    refine mul_eq_zero_of_right _ ((tsum_congr fun fW ↦ ?_).trans tsum_zero)
    simp [hneq, hsW]

private lemma averagedBlockSamplePMF_toMeasure_map_extract (n k η : ℕ) (hn : 1 ≤ n) (c : Fin n) :
    ((averagedBlockSamplePMF n k η hn).toMeasure).map (averagedErrorExtract hn c) =
      (Measure.pi fun _ : Fin (k * n + k * n) ↦
        (cbdPMF η).toMeasure.prod (cbdPMF η).toMeasure).prod
        (cbdPMF η).toMeasure := by
  rw [PMF.toMeasure_map _ _ Measurable.of_discrete, averagedBlockSamplePMF_map_extract,
    pmf_prod_toMeasure_eq, finPiPMF_toMeasure_eq_pi]
  simp_rw [pmf_prod_toMeasure_eq (cbdPMF η) (cbdPMF η)]

/-- Section 6.2 (`\eqref{eq:var}`): expectation `𝔼[δ_c] = 0` under independent `CBD_η` key and
encryption samples. -/
theorem averagedError_expectation {n k : ℕ} (hn : 1 ≤ n) (η : ℕ) (c : Fin n) :
    ∫ samp, (intCoeffEquiv n hn
        (unreducedError samp.1 samp.2.1 samp.2.2.1 samp.2.2.2.1 samp.2.2.2.2) c : ℝ)
      ∂(averagedBlockSamplePMF n k η hn).toMeasure = 0 := by
  simp_rw [unreducedError_eq_cbdInnerPlusSingle (k := k) hn c]
  rw [← integral_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable,
    averagedBlockSamplePMF_toMeasure_map_extract]
  exact cbdInnerPlusSingle_expectation (k * n + k * n) η (averagedErrorSign c)

/-- Section 6.2 (`\eqref{eq:var}`): variance `Var(δ_c) = k * n * η^2 / 2 + η / 2` under
independent `CBD_η` key and encryption samples. -/
theorem averagedError_variance {n k : ℕ} (hn : 1 ≤ n) (η : ℕ) (c : Fin n) :
    Var[fun samp ↦ (intCoeffEquiv n hn
        (unreducedError samp.1 samp.2.1 samp.2.2.1 samp.2.2.2.1 samp.2.2.2.2) c : ℝ);
      (averagedBlockSamplePMF n k η hn).toMeasure] =
      (k : ℝ) * (n : ℝ) * (η : ℝ) ^ 2 / 2 + (η : ℝ) / 2 := by
  rw [variance_eq_integral Measurable.of_discrete.aemeasurable,
    averagedError_expectation hn η c]
  simp only [sub_zero]
  simp_rw [unreducedError_eq_cbdInnerPlusSingle (k := k) hn c]
  have hmap := integral_map (μ := (averagedBlockSamplePMF n k η hn).toMeasure)
    (φ := averagedErrorExtract (k := k) hn c) Measurable.of_discrete.aemeasurable
    (f := fun ω ↦ cbdInnerPlusSingle (averagedErrorSign c) ω ^ 2)
    Measurable.of_discrete.aestronglyMeasurable
  rw [← hmap, averagedBlockSamplePMF_toMeasure_map_extract,
    cbdInnerPlusSingle_variance (k * n + k * n) η (averagedErrorSign c) (abs_averagedErrorSign c)]
  push_cast; ring

/-- At default parameters `n = 256, k = 3, η = 2`, `Var(δ_c) = 1537` (`\eqref{eq:var}`). -/
theorem averagedError_variance_default (c : Fin defaultN) :
    Var[fun samp ↦ (intCoeffEquiv defaultN (by decide)
        (unreducedError samp.1 samp.2.1 samp.2.2.1 samp.2.2.2.1 samp.2.2.2.2) c : ℝ);
      (averagedBlockSamplePMF defaultN defaultK defaultEta (by decide)).toMeasure] = 1537 := by
  rw [averagedError_variance (n := defaultN) (k := defaultK) (by decide) defaultEta c]
  norm_num

/-- Section 6.2 (`\eqref{eq:bernstein}`): two-sided Bernstein bound on `|δ_c|` for `1 ≤ η` and
`0 ≤ a`:
`Pr(|δ_c| ≥ a) ≤ 2 * exp (-a^2 / (2 * (k * n * η^2 / 2 + η / 2 + η^2 * a / 3)))`. -/
theorem averagedError_bernstein {n k η : ℕ} (hn : 1 ≤ n) (hη : 1 ≤ η) (c : Fin n)
    {a : ℝ} (ha : 0 ≤ a) :
    (averagedBlockSamplePMF n k η hn).toMeasure.real
        {samp | a ≤ |(intCoeffEquiv n hn
          (unreducedError samp.1 samp.2.1 samp.2.2.1 samp.2.2.2.1 samp.2.2.2.2) c : ℝ)|} ≤
      2 * Real.exp (-a ^ 2 /
        (2 * ((k : ℝ) * (n : ℝ) * (η : ℝ) ^ 2 / 2 + (η : ℝ) / 2 + ((η : ℝ) ^ 2 * a) / 3))) := by
  simp_rw [unreducedError_eq_cbdInnerPlusSingle (k := k) hn c]
  have hpre : {samp | a ≤ |cbdInnerPlusSingle (averagedErrorSign (k := k) c)
      (averagedErrorExtract (k := k) hn c samp)|} =
      averagedErrorExtract (k := k) hn c ⁻¹'
        {ω | a ≤ |cbdInnerPlusSingle (averagedErrorSign (k := k) c) ω|} := rfl
  rw [hpre, Measure.real,
    ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    ← Measure.real, averagedBlockSamplePMF_toMeasure_map_extract]
  refine (cbdInnerPlusSingle_bernstein (k * n + k * n) η hη (averagedErrorSign c)
    (abs_averagedErrorSign c) ha).trans_eq ?_
  congr 2; push_cast; ring

/-- Specialization of `\eqref{eq:bernstein}` at `n = 256, k = 3, η = 2` and `a = 832`. -/
theorem averagedError_bernstein_default (c : Fin defaultN) :
    (averagedBlockSamplePMF defaultN defaultK defaultEta (by decide)).toMeasure.real
        {samp | (832 : ℝ) ≤ |(intCoeffEquiv defaultN (by decide)
          (unreducedError samp.1 samp.2.1 samp.2.2.1 samp.2.2.2.1 samp.2.2.2.2) c : ℝ)|} ≤
      2 * Real.exp (-(832 : ℝ) ^ 2 / (2 * (1537 + 4 * 832 / 3))) := by
  refine (averagedError_bernstein (n := defaultN) (k := defaultK) (η := defaultEta)
    (by decide) (by decide) c (by norm_num)).trans_eq ?_
  norm_num

end AveragedBernstein

end Papers.arxiv_2609_38668
