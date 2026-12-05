module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Abedi, Ahmed Badawy, Amr Mohamed,
   "Communication Security via Temporal Dependency", arXiv:2607.24578,
   https://arxiv.org/abs/2607.24578. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2607.24578/README.md.
-/

public import Papers.arxiv_2607_24578.RankFunctions
public import Papers.arxiv_2607_24578.StateChaining
public import Papers.arxiv_2607_24578.IntentionalInterference

/-!
# Finite-Horizon Block Probability Space and Bob's Marginal Decoding Event

Formalizes the finite $T'$-slot stochastic RLNC block probability space, Bob's and Eve's
cumulative received row spaces, reusable Bernoulli-splitting and finite-field matrix-rank counting
lemmas, Bob's exact marginal decoding probability (`blockProb_bobDecodeEvent`), and strict
positivity of `bobJointRankPmf` for Mohsen Abedi, Ahmed Badawy, and Amr Mohamed,
*Communication Security via Temporal Dependency* (`arXiv:2607.24578v1`), proved under standard Lean
axioms. The joint Appendix D asynchronization factorization lives in
`Papers.arxiv-2607.24578.AsynchronizationProbability`.

## Main declarations

* `bernoulliPatternWeight`, `blockOutcomeWeight`, `blockProb`, `blockProb_eq_sum_ite`,
  `bernoulliPatternWeight_nonneg`, `sum_bernoulliPatternWeight_eq_one`,
  `blockOutcomeWeight_nonneg`, `blockProb_nonneg`, `blockProb_mono`, `blockProb_fst`,
  `blockProb_snd_fst`, `blockProb_snd_snd`, `blockProb_inter_three`, `blockProb_univ`: finite
  $T'$-slot block probability space with mutually independent i.i.d. $\mathrm{Bern}(P_{\mathrm{B}})$
  Bob receptions, i.i.d. $\mathrm{Bern}(P_{\mathrm{E}})$ Eve receptions, and uniform
  $\mathbb{F}_2^{T' \times N}$ coding matrices.
* `bobSlotSet`, `bobRowSpace`, `eveSlotSet`, `eveRowSpace`, `bobDecodeEvent`,
  `bobRowSpace_eq_span`, `eveRowSpace_eq_span`, `eveRowSpace_eq_range_subtype`: cumulative slot
  sets, row spaces, span characterizations, and Bob's exact $(T, M)$ full-rank decoding event.
* `sum_bernoulli_by_card`, `sum_bernoulli_split_union`, `sum_bernoulli_split_three`,
  `sum_singleton_bool_eq_range_two`, `sum_indicator_const`, `card_matrix_fin_zmod_two`,
  `range_vecMulLinear_eq_span_rows`, `range_submatrix_finset_eq_span`,
  `rank_submatrix_finset_eq_finrank_span`, `cast_natCard_rank_eq_mul_rankProbPsi`,
  `cast_natCard_rank_and_submatrix_eq`, `natCard_notMem_range_vecMulLinear`,
  `blockProb_bobEvent_eq_sum`: Bernoulli partition and finite-field matrix rank counting helpers.
* `blockProb_bobDecodeEvent`, `bobJointRankPmf_pos`: exact marginal probability
  $\mathbb{P}(\mathcal{E}_{\mathrm{B}}(T, M)) = f_{\mathrm{B}, M}^{\mathrm{exact}}(T, M)$ for
  $1 \le N \le T \le T'$ and $M \in [N, T]$, and strict positivity for $P_{\mathrm{B}} \in (0, 1)$.

## Source correspondence

* Section IV, Theorem 2 (`\label{Lemma:P_async}`, `\label{eq:theorem_fBM_G}`) & Appendices C–D
  (`\label{appendix:Helper function}`, `\label{appendix:P_asy}`, `\label{eq:Pasy_exact_G}`,
  `\label{eq:fBM_G}`, `\label{eq:rank_B_prev_G}`): `bernoulliPatternWeight`, `blockOutcomeWeight`,
  `blockProb`, `bobSlotSet`, `bobRowSpace`, `eveSlotSet`, `eveRowSpace`, `bobDecodeEvent`,
  `blockProb_bobDecodeEvent`, `bobJointRankPmf_pos`.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_24578

open Finset Function Matrix
open scoped BigOperators

/-! ### 1. Finite-Horizon Joint Block Stochastic Model and Decoding Events -/

section BlockStochasticModel

/-- Product Bernoulli($p$) probability weight $\prod_{i < m} p^{\mathbf{1}_{\xi(i)}}(1 - p)^
{1 - \mathbf{1}_{\xi(i)}}$ of a reception pattern $\xi : \mathrm{Fin}\,m \to \mathrm{Bool}$. -/
def bernoulliPatternWeight (p : ℝ) {m : ℕ} (ξ : Fin m → Bool) : ℝ :=
  ∏ i : Fin m, if ξ i then p else 1 - p

/-- Definitional unfolding of `bernoulliPatternWeight`. -/
theorem bernoulliPatternWeight_def (p : ℝ) {m : ℕ} (ξ : Fin m → Bool) :
    bernoulliPatternWeight p ξ = ∏ i : Fin m, if ξ i then p else 1 - p := (rfl)

/-- Joint probability mass weight of an outcome $(\xi_{\mathrm{B}}, \xi_{\mathrm{E}}, A)$ over a
$T'$-slot block with mutually independent i.i.d. $\mathrm{Bern}(P_{\mathrm{B}})$ Bob receptions,
i.i.d. $\mathrm{Bern}(P_{\mathrm{E}})$ Eve receptions, and uniform $\mathbb{F}_2^{T' \times N}$
coding matrix $A$. -/
def blockOutcomeWeight (N T' : ℕ) (pB pE : ℝ)
    (ω : (Fin T' → Bool) × (Fin T' → Bool) × Matrix (Fin T') (Fin N) (ZMod 2)) : ℝ :=
  bernoulliPatternWeight pB ω.1 * bernoulliPatternWeight pE ω.2.1 * ((2 : ℝ) ^ (T' * N))⁻¹

/-- Definitional unfolding of `blockOutcomeWeight`. -/
theorem blockOutcomeWeight_def (N T' : ℕ) (pB pE : ℝ)
    (ω : (Fin T' → Bool) × (Fin T' → Bool) × Matrix (Fin T') (Fin N) (ZMod 2)) :
    blockOutcomeWeight N T' pB pE ω =
      bernoulliPatternWeight pB ω.1 * bernoulliPatternWeight pE ω.2.1 *
        ((2 : ℝ) ^ (T' * N))⁻¹ := (rfl)

/-- Finite weighted probability of a block event $E$ under the $T'$-slot joint RLNC law. -/
def blockProb (N T' : ℕ) (pB pE : ℝ)
    (E : Set ((Fin T' → Bool) × (Fin T' → Bool) × Matrix (Fin T') (Fin N) (ZMod 2))) : ℝ :=
  ∑ ω : (Fin T' → Bool) × (Fin T' → Bool) × Matrix (Fin T') (Fin N) (ZMod 2),
    E.indicator (blockOutcomeWeight N T' pB pE) ω

/-- Definitional unfolding of `blockProb`. -/
theorem blockProb_def (N T' : ℕ) (pB pE : ℝ)
    (E : Set ((Fin T' → Bool) × (Fin T' → Bool) × Matrix (Fin T') (Fin N) (ZMod 2))) :
    blockProb N T' pB pE E =
      ∑ ω : (Fin T' → Bool) × (Fin T' → Bool) × Matrix (Fin T') (Fin N) (ZMod 2),
        E.indicator (blockOutcomeWeight N T' pB pE) ω := (rfl)

/-- Conditional-sum rewrite of `blockProb` for any decidable event predicate. -/
theorem blockProb_eq_sum_ite (N T' : ℕ) (pB pE : ℝ)
    (P : ((Fin T' → Bool) × (Fin T' → Bool) × Matrix (Fin T') (Fin N) (ZMod 2)) → Prop)
    [DecidablePred P] :
    blockProb N T' pB pE {ω | P ω} =
      ∑ ω : (Fin T' → Bool) × (Fin T' → Bool) × Matrix (Fin T') (Fin N) (ZMod 2),
        if P ω then blockOutcomeWeight N T' pB pE ω else 0 := by
  rw [blockProb_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases h : P ω <;> simp [h]

/-- Nonnegativity of `bernoulliPatternWeight p ξ` for $p \in [0, 1]$. -/
theorem bernoulliPatternWeight_nonneg {p : ℝ} (hp : p ∈ Set.Icc 0 1) {m : ℕ} (ξ : Fin m → Bool) :
    0 ≤ bernoulliPatternWeight p ξ := by
  rw [bernoulliPatternWeight_def]
  refine Finset.prod_nonneg fun i _ ↦ ?_
  cases ξ i <;> simp [hp.1, sub_nonneg.mpr hp.2]

/-- Exact normalization $\sum_{\xi} \mathrm{bernoulliPatternWeight}(p, \xi) = 1$. -/
@[simp] theorem sum_bernoulliPatternWeight_eq_one (p : ℝ) (m : ℕ) :
    (∑ ξ : Fin m → Bool, bernoulliPatternWeight p ξ) = 1 := by
  simp_rw [bernoulliPatternWeight_def]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (b : Bool) ↦ if b then p else 1 - p)]
  refine Finset.prod_eq_one fun _ _ ↦ ?_
  rw [Fintype.sum_bool]
  simp

/-- Exact cardinality $2^{mN}$ of binary $m \times N$ matrices over $\mathbb{F}_2$. -/
theorem card_matrix_fin_zmod_two (m N : ℕ) :
    Fintype.card (Matrix (Fin m) (Fin N) (ZMod 2)) = 2 ^ (m * N) := by
  change Fintype.card (Fin m → Fin N → ZMod 2) = 2 ^ (m * N)
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card,
    ← pow_mul, mul_comm]

private lemma sum_uniform_matrix_weight_eq_one (m N : ℕ) :
    (∑ _A : Matrix (Fin m) (Fin N) (ZMod 2), ((2 : ℝ) ^ (m * N))⁻¹) = 1 := by
  rw [Finset.sum_const, Finset.card_univ, card_matrix_fin_zmod_two, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

/-- Nonnegativity of `blockOutcomeWeight` whenever $P_{\mathrm{B}}, P_{\mathrm{E}} \in [0, 1]$. -/
theorem blockOutcomeWeight_nonneg {N T' : ℕ} {pB pE : ℝ}
    (hpB : pB ∈ Set.Icc 0 1) (hpE : pE ∈ Set.Icc 0 1)
    (ω : (Fin T' → Bool) × (Fin T' → Bool) × Matrix (Fin T') (Fin N) (ZMod 2)) :
    0 ≤ blockOutcomeWeight N T' pB pE ω := by
  rw [blockOutcomeWeight_def]
  exact mul_nonneg (mul_nonneg (bernoulliPatternWeight_nonneg hpB ω.1)
    (bernoulliPatternWeight_nonneg hpE ω.2.1)) (inv_nonneg.mpr (by positivity))

/-- Nonnegativity of `blockProb` whenever $P_{\mathrm{B}}, P_{\mathrm{E}} \in [0, 1]$. -/
theorem blockProb_nonneg {N T' : ℕ} {pB pE : ℝ} (hpB : pB ∈ Set.Icc 0 1) (hpE : pE ∈ Set.Icc 0 1)
    (E : Set ((Fin T' → Bool) × (Fin T' → Bool) × Matrix (Fin T') (Fin N) (ZMod 2))) :
    0 ≤ blockProb N T' pB pE E := by
  rw [blockProb_def]
  exact Finset.sum_nonneg fun ω _ ↦ Set.indicator_apply_nonneg fun _ ↦
    blockOutcomeWeight_nonneg hpB hpE ω

/-- Monotonicity of `blockProb` in the event $E_1 \subseteq E_2$ for
$P_{\mathrm{B}}, P_{\mathrm{E}} \in [0, 1]$. -/
theorem blockProb_mono {N T' : ℕ} {pB pE : ℝ} (hpB : pB ∈ Set.Icc 0 1) (hpE : pE ∈ Set.Icc 0 1)
    {E₁ E₂ : Set ((Fin T' → Bool) × (Fin T' → Bool) × Matrix (Fin T') (Fin N) (ZMod 2))}
    (hsub : E₁ ⊆ E₂) :
    blockProb N T' pB pE E₁ ≤ blockProb N T' pB pE E₂ := by
  rw [blockProb_def, blockProb_def]
  exact Finset.sum_le_sum fun ω _ ↦ Set.indicator_le_indicator_of_subset hsub
    (fun w ↦ blockOutcomeWeight_nonneg hpB hpE w) ω

private lemma blockProb_prod_indicator (N T' : ℕ) (pB pE : ℝ)
    (EB : Set (Fin T' → Bool)) (EE : Set (Fin T' → Bool))
    (EA : Set (Matrix (Fin T') (Fin N) (ZMod 2))) :
    blockProb N T' pB pE {ω | ω.1 ∈ EB ∧ ω.2.1 ∈ EE ∧ ω.2.2 ∈ EA} =
      (∑ ξB : Fin T' → Bool, EB.indicator (bernoulliPatternWeight pB) ξB) *
        (∑ ξE : Fin T' → Bool, EE.indicator (bernoulliPatternWeight pE) ξE) *
        (∑ A : Matrix (Fin T') (Fin N) (ZMod 2),
          EA.indicator (fun _ ↦ ((2 : ℝ) ^ (T' * N))⁻¹) A) := by
  rw [blockProb_def, Fintype.sum_prod_type, mul_assoc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ξB _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξE _ ↦ ?_
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  by_cases hB : ξB ∈ EB <;> by_cases hE : ξE ∈ EE <;> by_cases hA : A ∈ EA <;>
    simp [hB, hE, hA, blockOutcomeWeight_def, mul_assoc]

/-- Bob-reception marginal of `blockProb`. -/
theorem blockProb_fst (N T' : ℕ) (pB pE : ℝ) (EB : Set (Fin T' → Bool)) :
    blockProb N T' pB pE {ω | ω.1 ∈ EB} =
      ∑ ξB : Fin T' → Bool, EB.indicator (bernoulliPatternWeight pB) ξB := by
  have heq : {ω : (Fin T' → Bool) × (Fin T' → Bool) × Matrix (Fin T') (Fin N) (ZMod 2) |
      ω.1 ∈ EB} = {ω | ω.1 ∈ EB ∧ ω.2.1 ∈ Set.univ ∧ ω.2.2 ∈ Set.univ} := by ext ω; simp
  rw [heq, blockProb_prod_indicator]
  simp only [Set.indicator_univ, sum_bernoulliPatternWeight_eq_one, mul_one,
    sum_uniform_matrix_weight_eq_one]

/-- Eve-reception marginal of `blockProb`. -/
theorem blockProb_snd_fst (N T' : ℕ) (pB pE : ℝ) (EE : Set (Fin T' → Bool)) :
    blockProb N T' pB pE {ω | ω.2.1 ∈ EE} =
      ∑ ξE : Fin T' → Bool, EE.indicator (bernoulliPatternWeight pE) ξE := by
  have heq : {ω : (Fin T' → Bool) × (Fin T' → Bool) × Matrix (Fin T') (Fin N) (ZMod 2) |
      ω.2.1 ∈ EE} = {ω | ω.1 ∈ Set.univ ∧ ω.2.1 ∈ EE ∧ ω.2.2 ∈ Set.univ} := by ext ω; simp
  rw [heq, blockProb_prod_indicator]
  simp only [Set.indicator_univ, sum_bernoulliPatternWeight_eq_one, one_mul,
    sum_uniform_matrix_weight_eq_one, mul_one]

/-- Coding-matrix uniform marginal of `blockProb`. -/
theorem blockProb_snd_snd (N T' : ℕ) (pB pE : ℝ)
    (EA : Set (Matrix (Fin T') (Fin N) (ZMod 2))) :
    blockProb N T' pB pE {ω | ω.2.2 ∈ EA} =
      ∑ A : Matrix (Fin T') (Fin N) (ZMod 2),
        EA.indicator (fun _ ↦ ((2 : ℝ) ^ (T' * N))⁻¹) A := by
  have heq : {ω : (Fin T' → Bool) × (Fin T' → Bool) × Matrix (Fin T') (Fin N) (ZMod 2) |
      ω.2.2 ∈ EA} = {ω | ω.1 ∈ Set.univ ∧ ω.2.1 ∈ Set.univ ∧ ω.2.2 ∈ EA} := by ext ω; simp
  rw [heq, blockProb_prod_indicator]
  simp

/-- Mutual independence of $\xi_{\mathrm{B}}$, $\xi_{\mathrm{E}}$, and $A$ under `blockProb`. -/
theorem blockProb_inter_three (N T' : ℕ) (pB pE : ℝ)
    (EB : Set (Fin T' → Bool)) (EE : Set (Fin T' → Bool))
    (EA : Set (Matrix (Fin T') (Fin N) (ZMod 2))) :
    blockProb N T' pB pE {ω | ω.1 ∈ EB ∧ ω.2.1 ∈ EE ∧ ω.2.2 ∈ EA} =
      blockProb N T' pB pE {ω | ω.1 ∈ EB} *
        blockProb N T' pB pE {ω | ω.2.1 ∈ EE} *
        blockProb N T' pB pE {ω | ω.2.2 ∈ EA} := by
  rw [blockProb_prod_indicator, blockProb_fst, blockProb_snd_fst, blockProb_snd_snd]

/-- Unit total mass of the $T'$-slot block probability space. -/
@[simp] theorem blockProb_univ (N T' : ℕ) (pB pE : ℝ) :
    blockProb N T' pB pE Set.univ = 1 := by
  have heq :
      (Set.univ : Set ((Fin T' → Bool) × (Fin T' → Bool) × Matrix (Fin T') (Fin N) (ZMod 2))) =
        {ω | ω.1 ∈ Set.univ} := by ext ω; simp
  rw [heq, blockProb_fst]
  simp

/-- Slot indices strictly prior to $t$ at which Bob successfully receives a packet. -/
def bobSlotSet {T' : ℕ} (ξB : Fin T' → Bool) (t : ℕ) : Finset (Fin T') :=
  Finset.univ.filter fun i : Fin T' ↦ (i : ℕ) < t ∧ ξB i = true

/-- Definitional unfolding of `bobSlotSet`. -/
theorem bobSlotSet_def {T' : ℕ} (ξB : Fin T' → Bool) (t : ℕ) :
    bobSlotSet ξB t = Finset.univ.filter fun i : Fin T' ↦ (i : ℕ) < t ∧ ξB i = true := (rfl)

/-- Membership criterion for `bobSlotSet`. -/
@[simp, grind =] theorem mem_bobSlotSet {T' : ℕ} (ξB : Fin T' → Bool) (t : ℕ) (i : Fin T') :
    i ∈ bobSlotSet ξB t ↔ (i : ℕ) < t ∧ ξB i = true := by
  rw [bobSlotSet_def, Finset.mem_filter]
  simp

/-- Bob's cumulative row space after the first $t$ slots `{0, ..., t - 1}` of the block. -/
def bobRowSpace {N T' : ℕ} (ξB : Fin T' → Bool) (A : Matrix (Fin T') (Fin N) (ZMod 2))
    (t : ℕ) : Submodule (ZMod 2) (Fin N → ZMod 2) :=
  LinearMap.range (A.submatrix (fun i : bobSlotSet ξB t ↦ (i : Fin T')) id).vecMulLinear

/-- Definitional unfolding of `bobRowSpace`. -/
theorem bobRowSpace_def {N T' : ℕ} (ξB : Fin T' → Bool) (A : Matrix (Fin T') (Fin N) (ZMod 2))
    (t : ℕ) :
    bobRowSpace ξB A t =
      LinearMap.range
        (A.submatrix (fun i : bobSlotSet ξB t ↦ (i : Fin T')) id).vecMulLinear := (rfl)

/-- Slot indices across the entire $T'$-slot block at which Eve successfully receives a packet. -/
def eveSlotSet {T' : ℕ} (ξE : Fin T' → Bool) : Finset (Fin T') :=
  Finset.univ.filter fun i : Fin T' ↦ ξE i = true

/-- Definitional unfolding of `eveSlotSet`. -/
theorem eveSlotSet_def {T' : ℕ} (ξE : Fin T' → Bool) :
    eveSlotSet ξE = Finset.univ.filter fun i : Fin T' ↦ ξE i = true := (rfl)

/-- Membership criterion for `eveSlotSet`. -/
@[simp, grind =] theorem mem_eveSlotSet {T' : ℕ} (ξE : Fin T' → Bool) (i : Fin T') :
    i ∈ eveSlotSet ξE ↔ ξE i = true := by
  rw [eveSlotSet_def, Finset.mem_filter]
  simp

/-- Eve's final decoding row space at block termination slot $T'$. -/
def eveRowSpace {N T' : ℕ} (ξE : Fin T' → Bool) (A : Matrix (Fin T') (Fin N) (ZMod 2)) :
    Submodule (ZMod 2) (Fin N → ZMod 2) :=
  LinearMap.range (A.submatrix (fun i : eveSlotSet ξE ↦ (i : Fin T')) id).vecMulLinear

/-- Definitional unfolding of `eveRowSpace`. -/
theorem eveRowSpace_def {N T' : ℕ} (ξE : Fin T' → Bool) (A : Matrix (Fin T') (Fin N) (ZMod 2)) :
    eveRowSpace ξE A =
      LinearMap.range (A.submatrix (fun i : eveSlotSet ξE ↦ (i : Fin T')) id).vecMulLinear := (rfl)

/-- Row-space range of `B.vecMulLinear` equals the $\mathbb{F}_2$-span of the rows of $B$. -/
theorem range_vecMulLinear_eq_span_rows {m : Type*} [Fintype m] {N : ℕ}
    (B : Matrix m (Fin N) (ZMod 2)) :
    LinearMap.range B.vecMulLinear = Submodule.span (ZMod 2) (Set.range fun i : m ↦ B i) := by
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    change u ᵥ* B ∈ _
    rw [Matrix.vecMul_eq_sum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    classical
    refine ⟨Pi.single i 1, ?_⟩
    ext j
    simp [Matrix.vecMul, dotProduct, Pi.single_apply]

/-- Row-space range of the submatrix of $A$ restricted to $S$ equals the span of $A$'s rows on
$S$. -/
theorem range_submatrix_finset_eq_span {N T' : ℕ} (S : Finset (Fin T'))
    (A : Matrix (Fin T') (Fin N) (ZMod 2)) :
    LinearMap.range (A.submatrix (fun i : S ↦ (i : Fin T')) id).vecMulLinear =
      Submodule.span (ZMod 2) (A.row '' (S : Set (Fin T'))) := by
  rw [range_vecMulLinear_eq_span_rows]
  congr 1
  ext v
  have hrow : ∀ i : S, A.submatrix (fun j : S ↦ (j : Fin T')) id i = A.row i.1 := fun _ ↦ rfl
  simp only [Set.mem_range, hrow, Subtype.exists]
  exact ⟨fun ⟨i, hi, hAi⟩ ↦ ⟨i, Finset.mem_coe.mpr hi, hAi⟩,
    fun ⟨i, hi, hAi⟩ ↦ ⟨i, Finset.mem_coe.mp hi, hAi⟩⟩

/-- Matrix rank of the row submatrix $A|_S$ equals the $\mathbb{F}_2$-dimension of the span of
$A$'s rows indexed by $S$. -/
theorem rank_submatrix_finset_eq_finrank_span {N T' : ℕ} (S : Finset (Fin T'))
    (A : Matrix (Fin T') (Fin N) (ZMod 2)) :
    (A.submatrix (fun i : S ↦ (i : Fin T')) id).rank =
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (A.row '' (S : Set (Fin T')))) := by
  rw [← Matrix.finrank_range_vecMulLinear, range_submatrix_finset_eq_span]

/-- Span characterization of Bob's cumulative row space at slot $t$: spanned by
$\{A_i \mid i < t \land \xi_{\mathrm{B}}(i) = \mathrm{true}\}$. -/
theorem bobRowSpace_eq_span {N T' : ℕ} (ξB : Fin T' → Bool)
    (A : Matrix (Fin T') (Fin N) (ZMod 2)) (t : ℕ) :
    bobRowSpace ξB A t =
      Submodule.span (ZMod 2) {v | ∃ i : Fin T', (i : ℕ) < t ∧ ξB i = true ∧ A i = v} := by
  rw [bobRowSpace_def, range_submatrix_finset_eq_span]
  congr 1
  ext v
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_coe, mem_bobSlotSet] at hi
    exact ⟨i, hi.1, hi.2, rfl⟩
  · rintro ⟨i, hi1, hi2, rfl⟩
    exact ⟨i, Finset.mem_coe.mpr ((mem_bobSlotSet ξB t i).mpr ⟨hi1, hi2⟩), rfl⟩

/-- Span characterization of Eve's final row space at $T'$: spanned by
$\{A_i \mid \xi_{\mathrm{E}}(i) = \mathrm{true}\}$. -/
theorem eveRowSpace_eq_span {N T' : ℕ} (ξE : Fin T' → Bool)
    (A : Matrix (Fin T') (Fin N) (ZMod 2)) :
    eveRowSpace ξE A =
      Submodule.span (ZMod 2) {v | ∃ i : Fin T', ξE i = true ∧ A i = v} := by
  rw [eveRowSpace_def, range_submatrix_finset_eq_span]
  congr 1
  ext v
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.mem_coe, mem_eveSlotSet] at hi
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, Finset.mem_coe.mpr ((mem_eveSlotSet ξE i).mpr hi), rfl⟩

/-- Subtype-submatrix characterization of Eve's final row space at $T'$. -/
theorem eveRowSpace_eq_range_subtype {N T' : ℕ} (ξE : Fin T' → Bool)
    (A : Matrix (Fin T') (Fin N) (ZMod 2)) :
    eveRowSpace ξE A =
      LinearMap.range
        (A.submatrix (fun i : {i : Fin T' // ξE i = true} ↦ i.1) id).vecMulLinear := by
  rw [eveRowSpace_eq_span, range_vecMulLinear_eq_span_rows]
  congr 1
  ext v
  have hrow : ∀ i : {i : Fin T' // ξE i = true},
      A.submatrix (fun j : {i : Fin T' // ξE i = true} ↦ j.1) id i = A i.1 := fun _ ↦ rfl
  simp only [Set.mem_ofPred_eq, Set.mem_range, hrow, Subtype.exists]
  exact ⟨fun ⟨i, hi, hAi⟩ ↦ ⟨i, hi, hAi⟩, fun ⟨i, hi, hAi⟩ ↦ ⟨i, hi, hAi⟩⟩

/-- Bob's exact $(T, M)$ full-rank decoding event ($1 \le T \le T'$): Bob receives $M - 1$ packets
in `{0, ..., T - 2}` spanning an $(N - 1)$-dimensional subspace, receives packet $T - 1$, and
$A_{T - 1}$ lies outside his prior cumulative row space so his rank first reaches $N$ at $T$. -/
def bobDecodeEvent {N T' : ℕ} (T M : ℕ)
    (ξB : Fin T' → Bool) (A : Matrix (Fin T') (Fin N) (ZMod 2)) : Prop :=
  if hT : 1 ≤ T ∧ T ≤ T' then
    (bobSlotSet ξB (T - 1)).card = M - 1 ∧
      (A.submatrix (fun i : bobSlotSet ξB (T - 1) ↦ (i : Fin T')) id).rank = N - 1 ∧
      ξB ⟨T - 1, by omega⟩ = true ∧
      A ⟨T - 1, by omega⟩ ∉ bobRowSpace ξB A (T - 1)
  else False

/-- Definitional unfolding of `bobDecodeEvent`. -/
theorem bobDecodeEvent_def {N T' : ℕ} (T M : ℕ)
    (ξB : Fin T' → Bool) (A : Matrix (Fin T') (Fin N) (ZMod 2)) :
    bobDecodeEvent T M ξB A =
      if hT : 1 ≤ T ∧ T ≤ T' then
        (bobSlotSet ξB (T - 1)).card = M - 1 ∧
          (A.submatrix (fun i : bobSlotSet ξB (T - 1) ↦ (i : Fin T')) id).rank = N - 1 ∧
          ξB ⟨T - 1, by omega⟩ = true ∧
          A ⟨T - 1, by omega⟩ ∉ bobRowSpace ξB A (T - 1)
      else False := (rfl)

end BlockStochasticModel

/-! ### 2. Bernoulli Splitting, Rank-Counting Helpers, and Marginal Decoding Identity -/

section BernoulliAndRankHelpers

/-- Collapses a product Bernoulli expectation over `α → Bool` depending only on the number of
`true` entries into a binomial sum over $k \in \{0, \dots, |\alpha|\}$. -/
theorem sum_bernoulli_by_card {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) (g : ℕ → ℝ) :
    (∑ ξ : α → Bool,
        (∏ i : α, if ξ i then p else 1 - p) *
          g (Finset.univ.filter fun i : α ↦ ξ i = true).card) =
      ∑ k ∈ Finset.range (Fintype.card α + 1),
        ((Fintype.card α).choose k : ℝ) * p ^ k * (1 - p) ^ (Fintype.card α - k) * g k := by
  classical
  let e : (α → Bool) ≃ Finset α :=
    { toFun := fun ξ ↦ Finset.univ.filter fun i ↦ ξ i = true
      invFun := fun I i ↦ decide (i ∈ I)
      left_inv := fun ξ ↦ by ext i; cases h : ξ i <;> simp [h]
      right_inv := fun I ↦ by ext i; simp }
  rw [Fintype.sum_equiv e _ (fun I ↦ (∏ i : α, if decide (i ∈ I) then p else 1 - p) * g I.card)]
  · have hprod_I : ∀ I : Finset α,
        (∏ i : α, if decide (i ∈ I) then p else 1 - p) =
          p ^ I.card * (1 - p) ^ (Fintype.card α - I.card) := by
      intro I
      rw [← Finset.prod_sdiff (Finset.subset_univ I)]
      have h1 : (∏ i ∈ Finset.univ \ I, if decide (i ∈ I) then p else 1 - p) =
          (1 - p) ^ (Fintype.card α - I.card) := by
        have hc : (∏ i ∈ Finset.univ \ I, if decide (i ∈ I) then p else 1 - p) =
            ∏ _i ∈ Finset.univ \ I, (1 - p) :=
          Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_sdiff.mp hi).2]
        rw [hc, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ I),
          Finset.card_univ]
      have h2 : (∏ i ∈ I, if decide (i ∈ I) then p else 1 - p) = p ^ I.card := by
        have hc : (∏ i ∈ I, if decide (i ∈ I) then p else 1 - p) = ∏ _i ∈ I, p :=
          Finset.prod_congr rfl fun i hi ↦ by simp [hi]
        rw [hc, Finset.prod_const]
      rw [h1, h2, mul_comm]
    simp_rw [hprod_I]
    have huniv : (Finset.univ : Finset (Finset α)) =
        (Finset.range (Fintype.card α + 1)).biUnion
          (fun k ↦ (Finset.univ : Finset α).powersetCard k) := by
      ext I
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, true_iff]
      exact ⟨I.card, Nat.lt_succ_of_le (I.card_le_univ), rfl⟩
    change ∑ I ∈ (Finset.univ : Finset (Finset α)), _ = _
    rw [huniv, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hconst :
          (∑ I ∈ (Finset.univ : Finset α).powersetCard k,
              p ^ I.card * (1 - p) ^ (Fintype.card α - I.card) * g I.card) =
            ∑ _I ∈ (Finset.univ : Finset α).powersetCard k,
              p ^ k * (1 - p) ^ (Fintype.card α - k) * g k := by
        refine Finset.sum_congr rfl fun I hI ↦ ?_
        rw [(Finset.mem_powersetCard.mp hI).2]
      rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
      ring
    · intro k₁ _ k₂ _ hne
      exact Finset.disjoint_left.mpr fun I h₁ h₂ ↦
        hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)
  · intro ξ
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      cases h : ξ i <;> simp [e, h]

private def splitPiFinset {α β : Type*} [DecidableEq α] (S : Finset α) :
    (α → β) ≃ (S → β) × ({i : α // i ∉ S} → β) where
  toFun f := (fun i ↦ f i.1, fun i ↦ f i.1)
  invFun p i := if h : i ∈ S then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
  left_inv f := by ext i; by_cases h : i ∈ S <;> simp [h]
  right_inv p := by
    rcases p with ⟨p₁, p₂⟩
    ext ⟨i, hi⟩ <;> simp [hi]

private lemma prod_splitPiFinset {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α)
    (w : α → ℝ) :
    (∏ i : α, w i) = (∏ i : S, w i.1) * (∏ i : {i : α // i ∉ S}, w i.1) := by
  rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
  congr 1
  · exact (Finset.prod_attach S w).symm
  · refine Finset.prod_bij (fun i hi ↦ ⟨i, (Finset.mem_sdiff.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congr_arg Subtype.val h)
      (fun ⟨i, hi⟩ _ ↦ ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩)
      (fun _ _ ↦ rfl)

/-- Evaluates the finite sum of a constant indicator `{x | P x}.indicator (fun _ ↦ c)` as
`(Nat.card {x // P x} : ℝ) * c`. -/
theorem sum_indicator_const {α : Type*} [Fintype α] (P : α → Prop) (c : ℝ) :
    (∑ x : α, {x | P x}.indicator (fun _ ↦ c) x) = (Nat.card {x : α // P x} : ℝ) * c := by
  classical
  have hind : (fun x : α ↦ {x | P x}.indicator (fun _ ↦ c) x) =
      fun x : α ↦ if P x then c else 0 := by
    ext x
    by_cases hx : P x <;> simp [hx]
  simp_rw [hind, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma sum_bernoulli_split_two {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (p : ℝ) (g : (S → Bool) → ℝ) :
    (∑ ξ : α → Bool, (∏ i : α, if ξ i then p else 1 - p) * g (fun i : S ↦ ξ i.1)) =
      ∑ ξS : S → Bool, (∏ i : S, if ξS i then p else 1 - p) * g ξS := by
  rw [Fintype.sum_equiv (splitPiFinset S) _
    (fun q ↦ (∏ i : S, if q.1 i then p else 1 - p) *
      (∏ i : {i : α // i ∉ S}, if q.2 i then p else 1 - p) * g q.1)]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ξS _ ↦ ?_
    have hmul :
        (∑ ξC : {i : α // i ∉ S} → Bool,
            (∏ i : S, if ξS i then p else 1 - p) *
              (∏ i : {i : α // i ∉ S}, if ξC i then p else 1 - p) * g ξS) =
          ((∏ i : S, if ξS i then p else 1 - p) * g ξS) *
            ∑ ξC : {i : α // i ∉ S} → Bool,
              ∏ i : {i : α // i ∉ S}, if ξC i then p else 1 - p := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ξC _ ↦ ?_
      ring
    rw [hmul]
    let eC : ({i : α // i ∉ S} → Bool) ≃ (Fin (Fintype.card {i : α // i ∉ S}) → Bool) :=
      Equiv.piCongrLeft' (fun _ ↦ Bool) (Fintype.equivFin {i : α // i ∉ S})
    have hsumC : (∑ ξC : {i : α // i ∉ S} → Bool,
        ∏ i : {i : α // i ∉ S}, if ξC i then p else 1 - p) = 1 := by
      rw [Fintype.sum_equiv eC _
        (fun η : Fin (Fintype.card {i : α // i ∉ S}) → Bool ↦ ∏ i, if η i then p else 1 - p)]
      · simpa [bernoulliPatternWeight_def] using sum_bernoulliPatternWeight_eq_one p _
      · intro ξC
        simpa [eC] using (Fintype.prod_equiv (Fintype.equivFin {i : α // i ∉ S})
          (fun i ↦ if ξC i then p else 1 - p)
          (fun j ↦ if eC ξC j then p else 1 - p) (fun i ↦ by simp [eC]))
    rw [hsumC, mul_one]
  · intro ξ
    rw [prod_splitPiFinset S]
    rfl

/-- Evaluates a single-coordinate Bernoulli sum over `({t₀} : Finset α) → Bool` as a sum over
`z ∈ Finset.range 2`. -/
theorem sum_singleton_bool_eq_range_two {α : Type*} [DecidableEq α] (t₀ : α) (p : ℝ)
    (f : (({t₀} : Finset α) → Bool) → ℝ) :
    (∑ ξ : ({t₀} : Finset α) → Bool,
        (∏ i : ({t₀} : Finset α), if ξ i then p else 1 - p) * f ξ) =
      ∑ z ∈ Finset.range 2, p ^ z * (1 - p) ^ (1 - z) * f (fun _ ↦ decide (z = 1)) := by
  let e : (({t₀} : Finset α) → Bool) ≃ Bool :=
    { toFun := fun ξ ↦ ξ ⟨t₀, Finset.mem_singleton_self t₀⟩
      invFun := fun b _ ↦ b
      left_inv := fun ξ ↦ by
        ext ⟨i, hi⟩
        have heq : (⟨i, hi⟩ : ({t₀} : Finset α)) = ⟨t₀, Finset.mem_singleton_self t₀⟩ :=
          Subtype.ext (Finset.mem_singleton.mp hi)
        rw [heq]
      right_inv := fun _ ↦ rfl }
  rw [Fintype.sum_equiv e _ (fun b ↦ (if b then p else 1 - p) * f (fun _ ↦ b))]
  · rw [Fintype.sum_bool, Finset.sum_range_succ, Finset.sum_range_one]
    simp [add_comm]
  · intro ξ
    have hdef : (default : ({t₀} : Finset α)) = ⟨t₀, Finset.mem_singleton_self t₀⟩ :=
      Subtype.ext (Finset.mem_singleton.mp (default : ({t₀} : Finset α)).2)
    have hξ : (fun _ : ({t₀} : Finset α) ↦ ξ ⟨t₀, Finset.mem_singleton_self t₀⟩) = ξ := by
      ext ⟨i, hi⟩
      have heq : (⟨i, hi⟩ : ({t₀} : Finset α)) = ⟨t₀, Finset.mem_singleton_self t₀⟩ :=
        Subtype.ext (Finset.mem_singleton.mp hi)
      rw [heq]
    simp [e, hdef, hξ]

private def piBoolEquiv {X Y : Type*} (e : X ≃ Y) : (X → Bool) ≃ (Y → Bool) where
  toFun f y := f (e.symm y)
  invFun g x := g (e x)
  left_inv f := by ext x; simp
  right_inv g := by ext y; simp

private lemma sum_bernoulli_split_union_coe {α : Type*} [DecidableEq α]
    (A B : Finset α) (hdisj : Disjoint A B) (p : ℝ)
    (g : (A → Bool) → (B → Bool) → ℝ) :
    (∑ ξS : (A ∪ B : Finset α) → Bool,
        (∏ i : (A ∪ B : Finset α), if ξS i then p else 1 - p) *
          g (fun i : A ↦ ξS ⟨i.1, Finset.mem_union_left B i.2⟩)
            (fun i : B ↦ ξS ⟨i.1, Finset.mem_union_right A i.2⟩)) =
      ∑ ξA : A → Bool, (∏ i : A, if ξA i then p else 1 - p) *
        ∑ ξB : B → Bool, (∏ i : B, if ξB i then p else 1 - p) * g ξA ξB := by
  let embA : A ↪ (A ∪ B : Finset α) :=
    ⟨fun i : A ↦ (⟨i.1, Finset.mem_union_left B i.2⟩ : (A ∪ B : Finset α)),
      fun _ _ h ↦ Subtype.ext (congr_arg (fun x : (A ∪ B : Finset α) ↦ (x : α)) h)⟩
  let A' : Finset (A ∪ B : Finset α) := A.attach.map embA
  let eA : A ≃ A' :=
    { toFun := fun i ↦ ⟨embA i, Finset.mem_map.mpr ⟨i, Finset.mem_attach A i, rfl⟩⟩
      invFun := fun i ↦ ⟨i.1.1, by
        rcases Finset.mem_map.mp i.2 with ⟨j, _, hj⟩
        exact (congr_arg Subtype.val hj) ▸ j.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  let eB : B ≃ {j : (A ∪ B : Finset α) // j ∉ A'} :=
    { toFun := fun i ↦ ⟨⟨i.1, Finset.mem_union_right A i.2⟩, by
        simp only [A', embA, Finset.mem_map, Finset.mem_attach, true_and, not_exists]
        intro j hji
        exact Finset.disjoint_left.mp hdisj j.2
          ((congr_arg (fun x : (A ∪ B : Finset α) ↦ (x : α)) hji) ▸ i.2)⟩
      invFun := fun j ↦ ⟨j.1.1, by
        rcases Finset.mem_union.mp j.1.2 with hA | hB
        · exfalso
          apply j.2
          exact Finset.mem_map.mpr ⟨⟨j.1.1, hA⟩, Finset.mem_attach A _, rfl⟩
        · exact hB⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }
  rw [Fintype.sum_equiv (splitPiFinset A') _
    (fun q ↦ (∏ i : A', if q.1 i then p else 1 - p) *
      (∏ i : {j : (A ∪ B : Finset α) // j ∉ A'}, if q.2 i then p else 1 - p) *
      g (fun i : A ↦ q.1 (eA i)) (fun i : B ↦ q.2 (eB i)))]
  · rw [Fintype.sum_prod_type]
    refine Fintype.sum_equiv (piBoolEquiv eA).symm _
      (fun ξA : A → Bool ↦ (∏ i : A, if ξA i then p else 1 - p) *
        ∑ ξB : B → Bool, (∏ i : B, if ξB i then p else 1 - p) * g ξA ξB) fun ξA' ↦ ?_
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (piBoolEquiv eB).symm _
      (fun ξB : B → Bool ↦
        (∏ i : A, if (piBoolEquiv eA).symm ξA' i then p else 1 - p) *
          ((∏ i : B, if ξB i then p else 1 - p) * g ((piBoolEquiv eA).symm ξA') ξB))
      fun ξB' ↦ ?_
    have hpA : (∏ i : A', if ξA' i then p else 1 - p) =
        ∏ i : A, if ξA' (eA i) then p else 1 - p :=
      (Fintype.prod_equiv eA (fun i ↦ if ξA' (eA i) then p else 1 - p)
        (fun i ↦ if ξA' i then p else 1 - p) (fun _ ↦ rfl)).symm
    have hpB : (∏ i : {j : (A ∪ B : Finset α) // j ∉ A'}, if ξB' i then p else 1 - p) =
        ∏ i : B, if ξB' (eB i) then p else 1 - p :=
      (Fintype.prod_equiv eB (fun i ↦ if ξB' (eB i) then p else 1 - p)
        (fun i ↦ if ξB' i then p else 1 - p) (fun _ ↦ rfl)).symm
    dsimp only [piBoolEquiv, Equiv.coe_fn_symm_mk]
    rw [hpA, hpB, mul_assoc]
    rfl
  · intro η
    rw [prod_splitPiFinset A']
    rfl

/-- Marginalizes a product Bernoulli expectation over `α → Bool` onto two disjoint finsets
$A$ and $B$. -/
theorem sum_bernoulli_split_union {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Finset α) (hdisj : Disjoint A B) (p : ℝ)
    (g : (A → Bool) → (B → Bool) → ℝ) :
    (∑ ξ : α → Bool, (∏ i : α, if ξ i then p else 1 - p) *
        g (fun i : A ↦ ξ i.1) (fun i : B ↦ ξ i.1)) =
      ∑ ξA : A → Bool, (∏ i : A, if ξA i then p else 1 - p) *
        ∑ ξB : B → Bool, (∏ i : B, if ξB i then p else 1 - p) * g ξA ξB :=
  (sum_bernoulli_split_two (A ∪ B) p
    (fun η ↦ g (fun i : A ↦ η ⟨i.1, Finset.mem_union_left B i.2⟩)
      (fun i : B ↦ η ⟨i.1, Finset.mem_union_right A i.2⟩))).trans
    (sum_bernoulli_split_union_coe A B hdisj p g)

/-- Marginalizes a product Bernoulli expectation over `α → Bool` onto a distinguished coordinate
$t_0 \in \alpha$ and two disjoint finsets $S_1, S_2 \subseteq \alpha \setminus \{t_0\}$. -/
theorem sum_bernoulli_split_three {α : Type*} [Fintype α] [DecidableEq α]
    (S₁ S₂ : Finset α) (hdisj : Disjoint S₁ S₂) (t₀ : α) (ht₁ : t₀ ∉ S₁) (ht₂ : t₀ ∉ S₂)
    (p : ℝ) (g : Bool → (S₁ → Bool) → (S₂ → Bool) → ℝ) :
    (∑ ξ : α → Bool, (∏ i : α, if ξ i then p else 1 - p) *
        g (ξ t₀) (fun i : S₁ ↦ ξ i.1) (fun i : S₂ ↦ ξ i.1)) =
      ∑ z ∈ Finset.range 2,
        p ^ z * (1 - p) ^ (1 - z) *
        ∑ ξ₁ : S₁ → Bool, (∏ i : S₁, if ξ₁ i then p else 1 - p) *
        ∑ ξ₂ : S₂ → Bool, (∏ i : S₂, if ξ₂ i then p else 1 - p) *
          g (decide (z = 1)) ξ₁ ξ₂ := by
  have hdisj0 : Disjoint ({t₀} : Finset α) (S₁ ∪ S₂) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_union]
    tauto
  rw [sum_bernoulli_split_union ({t₀} : Finset α) (S₁ ∪ S₂) hdisj0 p
    (fun ξ0 ξ12 ↦ g (ξ0 ⟨t₀, Finset.mem_singleton_self t₀⟩)
      (fun i : S₁ ↦ ξ12 ⟨i.1, Finset.mem_union_left S₂ i.2⟩)
      (fun i : S₂ ↦ ξ12 ⟨i.1, Finset.mem_union_right S₁ i.2⟩))]
  refine (sum_singleton_bool_eq_range_two t₀ p _).trans ?_
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  congr 1
  exact sum_bernoulli_split_union_coe S₁ S₂ hdisj p (fun ξ₁ ξ₂ ↦ g (decide (z = 1)) ξ₁ ξ₂)

/-- Expresses the real-cast cardinality of rank-$r$ matrices in $\mathbb{F}_2^{m \times n}$ as
$2^{mn} \Psi(m, n, r)$. -/
theorem cast_natCard_rank_eq_mul_rankProbPsi (m n r : ℕ) :
    (Nat.card { W : Matrix (Fin m) (Fin n) (ZMod 2) // W.rank = r } : ℝ) =
      (2 : ℝ) ^ (m * n) * rankProbPsi m n r := by
  rw [rankProbPsi_def, ← rankCountPhi_eq_natCard_rank, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul]

/-- Expresses the real-cast cardinality of rank-$R$ matrices in $\mathbb{F}_2^{m \times N}$
whose $S$-row submatrix has rank $r_{\mathrm{sub}}$ as
$2^{mN} \Psi(m, N, R) \Theta(m, N, R, |S|, r_{\mathrm{sub}})$ whenever $R \le m, N$. -/
theorem cast_natCard_rank_and_submatrix_eq {m N R : ℕ} (hm : R ≤ m) (hN : R ≤ N)
    (S : Finset (Fin m)) (rSub : ℕ) :
    (Nat.card { A : Matrix (Fin m) (Fin N) (ZMod 2) //
        A.rank = R ∧ (A.submatrix (fun i : S ↦ (i : Fin m)) id).rank = rSub } : ℝ) =
      (2 : ℝ) ^ (m * N) * rankProbPsi m N R * submatrixRankTheta m N R S.card rSub := by
  have hpos : (Nat.card { A : Matrix (Fin m) (Fin N) (ZMod 2) // A.rank = R } : ℝ) ≠ 0 := by
    rw [← rankCountPhi_eq_natCard_rank]
    exact (rankCountPhi_pos hm hN).ne'
  rw [← submatrixRankTheta_eq_cond_card S rSub, ← cast_natCard_rank_eq_mul_rankProbPsi]
  exact (mul_div_cancel₀ _ hpos).symm

/-- Counts the vectors $v \in \mathbb{F}_2^N$ lying outside the row space of a matrix
$B \in \mathbb{F}_2^{m \times N}$: exactly $2^N - 2^{\mathrm{rk}(B)}$. -/
theorem natCard_notMem_range_vecMulLinear {m : Type*} [Fintype m] {N : ℕ}
    (B : Matrix m (Fin N) (ZMod 2)) :
    Nat.card { v : Fin N → ZMod 2 // v ∉ LinearMap.range B.vecMulLinear } =
      2 ^ N - 2 ^ B.rank := by
  classical
  let U := LinearMap.range B.vecMulLinear
  have hvec : Fintype.card (Fin N → ZMod 2) = 2 ^ N := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hU : Fintype.card U = 2 ^ B.rank := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := U), ZMod.card,
      Matrix.finrank_range_vecMulLinear]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (· ∈ U), hvec]
  have hU_eq : Fintype.card {v : Fin N → ZMod 2 // v ∈ U} = Fintype.card U := rfl
  rw [hU_eq, hU]

/-- Marginalizes `blockProb` over $\xi_{\mathrm{E}}$ for any event depending only on
$\xi_{\mathrm{B}}$ and $A$. -/
theorem blockProb_bobEvent_eq_sum (N T' : ℕ) (pB pE : ℝ)
    (P : (Fin T' → Bool) → Matrix (Fin T') (Fin N) (ZMod 2) → Prop) :
    blockProb N T' pB pE { ω | P ω.1 ω.2.2 } =
      ∑ ξB : Fin T' → Bool, bernoulliPatternWeight pB ξB *
        ((Nat.card { A : Matrix (Fin T') (Fin N) (ZMod 2) // P ξB A } : ℝ) *
          ((2 : ℝ) ^ (T' * N))⁻¹) := by
  classical
  rw [blockProb_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ξB _ ↦ ?_
  rw [Fintype.sum_prod_type]
  have hinnerE : ∀ ξE : Fin T' → Bool,
      (∑ A : Matrix (Fin T') (Fin N) (ZMod 2),
        { ω : (Fin T' → Bool) × (Fin T' → Bool) × Matrix (Fin T') (Fin N) (ZMod 2) |
            P ω.1 ω.2.2 }.indicator
          (blockOutcomeWeight N T' pB pE) (ξB, ξE, A)) =
        bernoulliPatternWeight pB ξB * bernoulliPatternWeight pE ξE *
          ((Nat.card { A : Matrix (Fin T') (Fin N) (ZMod 2) // P ξB A } : ℝ) *
            ((2 : ℝ) ^ (T' * N))⁻¹) := by
    intro ξE
    rw [← sum_indicator_const (fun A ↦ P ξB A) (((2 : ℝ) ^ (T' * N))⁻¹)]
    have hmul := Finset.mul_sum Finset.univ
      (fun A : Matrix (Fin T') (Fin N) (ZMod 2) ↦
        { A : Matrix (Fin T') (Fin N) (ZMod 2) | P ξB A }.indicator
          (fun _ ↦ ((2 : ℝ) ^ (T' * N))⁻¹) A)
      (bernoulliPatternWeight pB ξB * bernoulliPatternWeight pE ξE)
    rw [hmul]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hA : P ξB A <;> simp [hA, blockOutcomeWeight_def, mul_assoc]
  simp_rw [hinnerE]
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_bernoulliPatternWeight_eq_one, mul_one]

private def rowThreeEquiv {T' : ℕ} (S : Finset (Fin T')) (t₀ : Fin T') (ht₀ : t₀ ∉ S) :
    (Fin S.card ⊕ Unit) ⊕ Fin (T' - (S.card + 1)) ≃ Fin T' := by
  let e₁ : Fin S.card ≃ S := (Finset.equivFin S).symm
  have hcompl : Fintype.card {i : Fin T' // i ∉ insert t₀ S} = T' - (S.card + 1) := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe,
      Finset.card_insert_of_notMem ht₀]
  let e₃ : Fin (T' - (S.card + 1)) ≃ {i : Fin T' // i ∉ insert t₀ S} :=
    (Fintype.equivFinOfCardEq hcompl).symm
  exact
    { toFun := fun x ↦ match x with
        | Sum.inl (Sum.inl i) => (e₁ i).1
        | Sum.inl (Sum.inr ()) => t₀
        | Sum.inr j => (e₃ j).1
      invFun := fun i ↦
        if hi : i ∈ S then Sum.inl (Sum.inl (e₁.symm ⟨i, hi⟩))
        else if ht : i = t₀ then Sum.inl (Sum.inr ())
        else Sum.inr (e₃.symm ⟨i, by simp [hi, ht]⟩)
      left_inv := fun x ↦ by
        rcases x with (i | ⟨⟩) | j
        · simp [e₁]
        · simp [ht₀]
        · have hj : (e₃ j).1 ∉ insert t₀ S := (e₃ j).2
          simp only [Finset.mem_insert, not_or] at hj
          simp [hj.1, hj.2]
      right_inv := fun i ↦ by
        by_cases hi : i ∈ S
        · simp [hi]
        · by_cases ht : i = t₀
          · subst ht; simp [ht₀]
          · simp [hi, ht] }

private lemma range_submatrix_equiv_eq {N T' : ℕ} (S : Finset (Fin T'))
    (A : Matrix (Fin T') (Fin N) (ZMod 2)) :
    LinearMap.range
        (A.submatrix (fun i : Fin S.card ↦ ((Finset.equivFin S).symm i).1) id).vecMulLinear =
      LinearMap.range (A.submatrix (fun i : S ↦ (i : Fin T')) id).vecMulLinear := by
  rw [range_vecMulLinear_eq_span_rows, range_vecMulLinear_eq_span_rows]
  congr 1
  ext v
  simp only [Set.mem_range]
  let e := (Finset.equivFin S).symm
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨j, hj⟩ ↦ ⟨e.symm j, ?_⟩⟩
  change A (e (e.symm j)).1 = v
  rw [e.apply_symm_apply]
  exact hj

private lemma bobDecode_matrix_card {N T T' M : ℕ} (hN : 1 ≤ N) (hNT : N ≤ T) (hTT' : T ≤ T')
    (hM : M ∈ Finset.Icc N T) {ξB : Fin T' → Bool}
    (hcard : (bobSlotSet ξB (T - 1)).card = M - 1)
    (ht₀ : ξB ⟨T - 1, by omega⟩ = true) :
    Nat.card { A : Matrix (Fin T') (Fin N) (ZMod 2) // bobDecodeEvent T M ξB A } =
      Nat.card { A₁ : Matrix (Fin (M - 1)) (Fin N) (ZMod 2) // A₁.rank = N - 1 } *
        2 ^ (N - 1) * 2 ^ ((T' - M) * N) := by
  classical
  have hNM : N ≤ M := (Finset.mem_Icc.mp hM).1
  have hMT : M ≤ T := (Finset.mem_Icc.mp hM).2
  have hT1 : 1 ≤ T := le_trans hN hNT
  let t₀ : Fin T' := ⟨T - 1, by omega⟩
  let S : Finset (Fin T') := bobSlotSet ξB (T - 1)
  have ht₀S : t₀ ∉ S := by
    simp [S, t₀]
  let eRow := rowThreeEquiv S t₀ ht₀S
  let e₁ : Fin S.card ≃ S := (Finset.equivFin S).symm
  have hrow1 : ∀ (A : Matrix (Fin T') (Fin N) (ZMod 2)),
      (A.submatrix (fun i : Fin S.card ↦ (e₁ i).1) id).rank =
        (A.submatrix (fun i : S ↦ (i : Fin T')) id).rank := fun A ↦ by
    have hcomp : A.submatrix (fun i : Fin S.card ↦ (e₁ i).1) id =
        (A.submatrix (fun i : S ↦ (i : Fin T')) id).submatrix e₁ (Equiv.refl (Fin N)) := by
      ext i j; rfl
    rw [hcomp, Matrix.rank_submatrix]
  have hdec_iff : ∀ A : Matrix (Fin T') (Fin N) (ZMod 2),
      bobDecodeEvent T M ξB A ↔
        (A.submatrix (fun i : Fin S.card ↦ (e₁ i).1) id).rank = N - 1 ∧
          A t₀ ∉ LinearMap.range (A.submatrix (fun i : Fin S.card ↦ (e₁ i).1) id).vecMulLinear := by
    intro A
    rw [bobDecodeEvent_def, dite_eq_left_of_eq_true (eq_true ⟨hT1, hTT'⟩), hrow1 A,
      range_submatrix_equiv_eq, ← bobRowSpace_def]
    refine ⟨fun ⟨_, hr, _, hv⟩ ↦ ⟨hr, hv⟩, fun ⟨hr, hv⟩ ↦ ⟨hcard, hr, ht₀, hv⟩⟩
  let bij : { A : Matrix (Fin T') (Fin N) (ZMod 2) // bobDecodeEvent T M ξB A } ≃
      ((A₁ : { A₁ : Matrix (Fin S.card) (Fin N) (ZMod 2) // A₁.rank = N - 1 }) ×
        { v : Fin N → ZMod 2 // v ∉ LinearMap.range A₁.1.vecMulLinear }) ×
      Matrix (Fin (T' - (S.card + 1))) (Fin N) (ZMod 2) :=
    { toFun := fun A ↦
        let A₁ : Matrix (Fin S.card) (Fin N) (ZMod 2) :=
          A.1.submatrix (fun i : Fin S.card ↦ (e₁ i).1) id
        let hA := (hdec_iff A.1).mp A.2
        (⟨⟨A₁, hA.1⟩, ⟨A.1 t₀, hA.2⟩⟩,
          A.1.submatrix (fun j ↦ eRow (Sum.inr j)) id)
      invFun := fun p ↦
        let A : Matrix (Fin T') (Fin N) (ZMod 2) := Matrix.of fun r c ↦
          match eRow.symm r with
          | Sum.inl (Sum.inl i) => p.1.1.1 i c
          | Sum.inl (Sum.inr ()) => p.1.2.1 c
          | Sum.inr j => p.2 j c
        ⟨A, (hdec_iff A).mpr (by
          have hA₁ : A.submatrix (fun i : Fin S.card ↦ (e₁ i).1) id = p.1.1.1 := by
            ext i c
            have hsymm : eRow.symm (e₁ i).1 = Sum.inl (Sum.inl i) := by
              change eRow.symm (eRow (Sum.inl (Sum.inl i))) = Sum.inl (Sum.inl i)
              exact eRow.symm_apply_apply _
            simp [A, Matrix.submatrix_apply, hsymm]
          have hAt₀ : A t₀ = p.1.2.1 := by
            ext c
            have hsymm : eRow.symm t₀ = Sum.inl (Sum.inr ()) := by
              change eRow.symm (eRow (Sum.inl (Sum.inr ()))) = Sum.inl (Sum.inr ())
              exact eRow.symm_apply_apply _
            simp [A, hsymm]
          rw [hA₁, hAt₀]
          exact ⟨p.1.1.2, p.1.2.2⟩)⟩
      left_inv := fun A ↦ Subtype.ext <| by
        ext r c
        have hsymm : ∀ x, eRow (eRow.symm x) = x := eRow.apply_symm_apply
        cases h : eRow.symm r with
        | inl ab =>
          cases ab with
          | inl i =>
            have hr : r = (e₁ i).1 := (hsymm r).symm.trans (congr_arg eRow h)
            subst hr
            simp [h]
          | inr u =>
            cases u
            have hr : r = t₀ := (hsymm r).symm.trans (congr_arg eRow h)
            subst hr
            simp [h]
        | inr j =>
          have hr : r = eRow (Sum.inr j) := (hsymm r).symm.trans (congr_arg eRow h)
          subst hr
          simp [h]
      right_inv := fun p ↦ by
        rcases p with ⟨⟨⟨A₁, hA₁⟩, ⟨v, hv⟩⟩, A₃⟩
        ext
        · simp only [Matrix.submatrix_apply, id_eq]
          have hsymm : ∀ i : Fin S.card, eRow.symm (e₁ i).1 = Sum.inl (Sum.inl i) := fun i ↦
            eRow.symm_apply_apply (Sum.inl (Sum.inl i))
          simp [hsymm]
        · have hsymm : eRow.symm t₀ = Sum.inl (Sum.inr ()) :=
            eRow.symm_apply_apply (Sum.inl (Sum.inr ()))
          simp [hsymm]
        · simp only [Matrix.submatrix_apply, id_eq]
          have hsymm : ∀ j, eRow.symm (eRow (Sum.inr j)) = Sum.inr j := fun j ↦
            eRow.symm_apply_apply (Sum.inr j)
          simp [hsymm] }
  rw [Nat.card_congr bij, Nat.card_prod]
  have h1 :
      Nat.card ((A₁ : { A₁ : Matrix (Fin S.card) (Fin N) (ZMod 2) // A₁.rank = N - 1 }) ×
          { v : Fin N → ZMod 2 // v ∉ LinearMap.range A₁.1.vecMulLinear }) =
        Nat.card { A₁ : Matrix (Fin (M - 1)) (Fin N) (ZMod 2) // A₁.rank = N - 1 } *
          2 ^ (N - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    have hconst :
        (∑ A₁ : { A₁ : Matrix (Fin S.card) (Fin N) (ZMod 2) // A₁.rank = N - 1 },
            Fintype.card { v : Fin N → ZMod 2 // v ∉ LinearMap.range A₁.1.vecMulLinear }) =
          ∑ _A₁ : { A₁ : Matrix (Fin S.card) (Fin N) (ZMod 2) // A₁.rank = N - 1 },
            2 ^ (N - 1) := by
      refine Finset.sum_congr rfl fun A₁ _ ↦ ?_
      rw [← Nat.card_eq_fintype_card, natCard_notMem_range_vecMulLinear, A₁.2]
      have h2N : 2 ^ N = 2 ^ (N - 1) + 2 ^ (N - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hN, pow_succ, mul_two]
      rw [h2N, Nat.add_sub_cancel]
    rw [hconst, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      hcard]
  have hScard : S.card = M - 1 := hcard
  have hS1 : S.card + 1 = M := by omega
  have h3 : Nat.card (Matrix (Fin (T' - (S.card + 1))) (Fin N) (ZMod 2)) = 2 ^ ((T' - M) * N) := by
    rw [hS1, Nat.card_eq_fintype_card, card_matrix_fin_zmod_two]
  rw [h1, h3]

/-- Exact finite-horizon marginal probability of Bob's $(T, M)$ full-rank decoding event under
the $T'$-slot block model:
$\mathbb{P}(\mathcal{E}_{\mathrm{B}}(T, M)) = f_{\mathrm{B}, M}^{\mathrm{exact}}(T, M)$
whenever $1 \le N \le T \le T'$ and $M \in [N, T]$. -/
theorem blockProb_bobDecodeEvent {N T T' M : ℕ} (hN : 1 ≤ N) (hNT : N ≤ T) (hTT' : T ≤ T')
    (pB pE : ℝ) (hM : M ∈ Finset.Icc N T) :
    blockProb N T' pB pE { ω | bobDecodeEvent T M ω.1 ω.2.2 } =
      bobJointRankPmf N pB T M := by
  classical
  have hNM : N ≤ M := (Finset.mem_Icc.mp hM).1
  have hMT : M ≤ T := (Finset.mem_Icc.mp hM).2
  have hT1 : 1 ≤ T := le_trans hN hNT
  let t₀ : Fin T' := ⟨T - 1, by omega⟩
  let SPre : Finset (Fin T') := Finset.univ.filter fun i : Fin T' ↦ (i : ℕ) < T - 1
  have ht₀SPre : t₀ ∉ SPre := by simp [SPre, t₀]
  have hSPre_card : SPre.card = T - 1 := by
    have hbij : SPre = Finset.map
        ⟨fun i : Fin (T - 1) ↦ ⟨i.1, by omega⟩,
          fun _ _ h ↦ Fin.ext (congr_arg (fun x : Fin T' ↦ (x : ℕ)) h)⟩ Finset.univ := by
      ext i
      simp only [SPre, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.exists_iff]
      exact ⟨fun hi ↦ ⟨i.1, hi, rfl⟩, fun ⟨a, ha, hai⟩ ↦ hai ▸ ha⟩
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [blockProb_bobEvent_eq_sum]
  have hslot_eq : ∀ ξB : Fin T' → Bool,
      bobSlotSet ξB (T - 1) =
        (Finset.univ.filter fun i : SPre ↦ ξB i.1 = true).map
          ⟨Subtype.val, Subtype.val_injective⟩ := by
    intro ξB
    ext i
    simp only [mem_bobSlotSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Subtype.exists]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨i, ?_, h2, rfl⟩, fun ⟨j, hj1, hj2, hji⟩ ↦ hji ▸ ⟨?_, hj2⟩⟩
    · simpa [SPre] using h1
    · simpa [SPre] using hj1
  have hcard_eq : ∀ ξB : Fin T' → Bool,
      (bobSlotSet ξB (T - 1)).card = (Finset.univ.filter fun i : SPre ↦ ξB i.1 = true).card :=
    fun ξB ↦ by rw [hslot_eq ξB, Finset.card_map]
  have hevent_factor : ∀ ξB : Fin T' → Bool,
      ((Nat.card { A : Matrix (Fin T') (Fin N) (ZMod 2) // bobDecodeEvent T M ξB A } : ℝ) *
          ((2 : ℝ) ^ (T' * N))⁻¹) =
        if ξB t₀ = true ∧ (Finset.univ.filter fun i : SPre ↦ ξB i.1 = true).card = M - 1 then
          rankProbPsi (M - 1) N (N - 1) / 2
        else 0 := by
    intro ξB
    by_cases hcond : ξB t₀ = true ∧ (Finset.univ.filter fun i : SPre ↦ ξB i.1 = true).card = M - 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond))]
      have hcb : (bobSlotSet ξB (T - 1)).card = M - 1 := (hcard_eq ξB).trans hcond.2
      rw [bobDecode_matrix_card hN hNT hTT' hM hcb hcond.1]
      push_cast
      rw [cast_natCard_rank_eq_mul_rankProbPsi]
      have hexp : ((M - 1) * N + (N - 1) + (T' - M) * N : ℕ) + 1 = T' * N := by
        have h1 : (M - 1) * N + (T' - M) * N = (T' - 1) * N := by
          rw [← add_mul]
          congr 1
          omega
        have h2 : (T' - 1) * N + N = T' * N := by
          have h1T' : 1 ≤ T' := by omega
          conv_rhs => rw [← Nat.sub_add_cancel h1T', add_mul, one_mul]
        omega
      have hpow : (2 : ℝ) ^ ((M - 1) * N) * (2 : ℝ) ^ (N - 1) * (2 : ℝ) ^ ((T' - M) * N) *
          ((2 : ℝ) ^ (T' * N))⁻¹ = (2 : ℝ)⁻¹ := by
        rw [← pow_add, ← pow_add, ← div_eq_mul_inv, div_eq_iff (by positivity)]
        have h2eq : (2 : ℝ)⁻¹ * (2 : ℝ) ^ (T' * N) * 2 = (2 : ℝ) ^ (T' * N) := by ring
        apply mul_right_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
        rw [← pow_succ, hexp, h2eq]
      calc (2 : ℝ) ^ ((M - 1) * N) * rankProbPsi (M - 1) N (N - 1) * (2 : ℝ) ^ (N - 1) *
            (2 : ℝ) ^ ((T' - M) * N) * ((2 : ℝ) ^ (T' * N))⁻¹
          = rankProbPsi (M - 1) N (N - 1) *
              ((2 : ℝ) ^ ((M - 1) * N) * (2 : ℝ) ^ (N - 1) * (2 : ℝ) ^ ((T' - M) * N) *
                ((2 : ℝ) ^ (T' * N))⁻¹) := by ring
        _ = rankProbPsi (M - 1) N (N - 1) * (2 : ℝ)⁻¹ := by rw [hpow]
        _ = rankProbPsi (M - 1) N (N - 1) / 2 := by rw [div_eq_mul_inv]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hcond h))]
      have hempty :
          IsEmpty { A : Matrix (Fin T') (Fin N) (ZMod 2) // bobDecodeEvent T M ξB A } := by
        refine ⟨fun ⟨A, hA⟩ ↦ hcond ?_⟩
        rw [bobDecodeEvent_def, dite_eq_left_of_eq_true (eq_true ⟨hT1, hTT'⟩)] at hA
        exact ⟨hA.2.2.1, (hcard_eq ξB).symm.trans hA.1⟩
      rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_mul]
  simp_rw [hevent_factor]
  have hdisj : Disjoint ({t₀} : Finset (Fin T')) SPre := by
    rw [Finset.disjoint_singleton_left]
    exact ht₀SPre
  have hsumB := sum_bernoulli_split_union ({t₀} : Finset (Fin T')) SPre hdisj pB
    (fun ξ0 ξPre ↦
      if ξ0 ⟨t₀, Finset.mem_singleton_self t₀⟩ = true ∧
          (Finset.univ.filter fun i : SPre ↦ ξPre i = true).card = M - 1 then
        rankProbPsi (M - 1) N (N - 1) / 2
      else 0)
  simp_rw [bernoulliPatternWeight_def]
  rw [hsumB]
  have ht0_eval : ∀ ξPre : SPre → Bool,
      (∑ ξ0 : ({t₀} : Finset (Fin T')) → Bool,
          (∏ i : ({t₀} : Finset (Fin T')), if ξ0 i then pB else 1 - pB) *
            if ξ0 ⟨t₀, Finset.mem_singleton_self t₀⟩ = true ∧
                (Finset.univ.filter fun i : SPre ↦ ξPre i = true).card = M - 1 then
              rankProbPsi (M - 1) N (N - 1) / 2
            else 0) =
        pB * if (Finset.univ.filter fun i : SPre ↦ ξPre i = true).card = M - 1 then
            rankProbPsi (M - 1) N (N - 1) / 2 else 0 := by
    intro ξPre
    rw [sum_singleton_bool_eq_range_two t₀ pB _, Finset.sum_range_succ, Finset.sum_range_one]
    by_cases hcard : (SPre.attach.filter fun i : SPre ↦ ξPre i = true).card = M - 1 <;>
      simp [hcard]
  have hswap :
      (∑ ξ0 : ({t₀} : Finset (Fin T')) → Bool,
          (∏ i : ({t₀} : Finset (Fin T')), if ξ0 i then pB else 1 - pB) *
            ∑ ξPre : SPre → Bool,
              (∏ i : SPre, if ξPre i then pB else 1 - pB) *
                if ξ0 ⟨t₀, Finset.mem_singleton_self t₀⟩ = true ∧
                    (Finset.univ.filter fun i : SPre ↦ ξPre i = true).card = M - 1 then
                  rankProbPsi (M - 1) N (N - 1) / 2
                else 0) =
        ∑ ξPre : SPre → Bool,
          (∏ i : SPre, if ξPre i then pB else 1 - pB) *
            ∑ ξ0 : ({t₀} : Finset (Fin T')) → Bool,
              (∏ i : ({t₀} : Finset (Fin T')), if ξ0 i then pB else 1 - pB) *
                if ξ0 ⟨t₀, Finset.mem_singleton_self t₀⟩ = true ∧
                    (Finset.univ.filter fun i : SPre ↦ ξPre i = true).card = M - 1 then
                  rankProbPsi (M - 1) N (N - 1) / 2
                else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξPre _ ↦ Finset.sum_congr rfl fun ξ0 _ ↦ ?_
    ring
  rw [hswap]
  simp_rw [ht0_eval]
  have hbern := sum_bernoulli_by_card (α := SPre) pB
    (fun k ↦ pB * if k = M - 1 then rankProbPsi (M - 1) N (N - 1) / 2 else 0)
  rw [hbern, Fintype.card_coe, hSPre_card]
  have hmem : M - 1 ∈ Finset.range (T - 1 + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single (M - 1)]
  · simp only [↓reduceIte, bobJointRankPmf_def]
    have hsub : T - 1 - (M - 1) = T - M := by omega
    rw [hsub]
    ring
  · intro k _ hk
    simp [hk]
  · intro hnot
    exact False.elim (hnot hmem)

/-- Strict positivity of `bobJointRankPmf N pB T M` whenever $1 \le N \le M \le T$ and
$P_{\mathrm{B}} \in (0, 1)$. -/
theorem bobJointRankPmf_pos {N T M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) (hMT : M ≤ T)
    {pB : ℝ} (hpB : pB ∈ Set.Ioo 0 1) :
    0 < bobJointRankPmf N pB T M := by
  rw [bobJointRankPmf_def, rankProbPsi_def]
  have hPsi : 0 < ((2 : ℝ) ^ ((M - 1) * N))⁻¹ * rankCountPhi (M - 1) N (N - 1) :=
    mul_pos (inv_pos.mpr (by positivity)) (rankCountPhi_pos (by omega) (by omega))
  have hchoose : 0 < ((T - 1).choose (M - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hMT 1)
  have h1pB : 0 < 1 - pB := sub_pos.mpr hpB.2
  have hbinom : 0 < ((T - 1).choose (M - 1) : ℝ) * pB ^ (M - 1) * (1 - pB) ^ (T - M) :=
    mul_pos (mul_pos hchoose (pow_pos hpB.1 _)) (pow_pos h1pB _)
  exact mul_pos (mul_pos hPsi hbinom) (div_pos hpB.1 (by norm_num))

end BernoulliAndRankHelpers

end Papers.arxiv_2607_24578

end
