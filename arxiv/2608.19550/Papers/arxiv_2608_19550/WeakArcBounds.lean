module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geertrui Van de Voorde, Ferdinando Zullo,
   "Weak arcs and applications to the DNA-based storage access problem", arXiv:2608.19550 (v1),
   https://arxiv.org/abs/2608.19550. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2608_19550.Defs

/-!
# Upper Bounds on Weak Arcs and Probabilistic Existence of Balanced Quasi-Arcs

Formalization of the upper bound on weak arcs in $\mathrm{PG}(n, F)$, its sharpness construction,
and the probabilistic existence of balanced quasi-arcs under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_19550.nonzeroZeroSumCount`,
  `Papers.arxiv_2608_19550.ncard_nonzeroZeroSum_mul_card_eq_int`,
  `Papers.arxiv_2608_19550.ncard_nonzeroZeroSum_eq`: count of nowhere-zero tuples satisfying a
  homogeneous linear relation over a finite field $F$, proved independent of the nonzero
  coefficients and equal to $((q - 1)^{s+1} + (-1)^{s+1}(q - 1)) / q$.
* `Papers.arxiv_2608_19550.generalHyperplanesThrough`,
  `Papers.arxiv_2608_19550.generalHyperplanesThroughCount`,
  `Papers.arxiv_2608_19550.ncard_generalHyperplanesThrough_eq`,
  `Papers.arxiv_2608_19550.ncard_generalHyperplanesThrough_ge`: count of general hyperplanes
  through a point $Q \in \mathrm{PG}(n, F)$ of support size $j$, specializations for
  $j \in \{1, 2, 3\}$, and minimization at $j = 3$ for $2 \le n$ and $2 \le j \le n + 1$.
* `Papers.arxiv_2608_19550.ncard_le_of_isWeakArc_pg`,
  `Papers.arxiv_2608_19550.ncard_le_of_isWeakArc`,
  `Papers.arxiv_2608_19550.exists_isWeakArc_ncard_eq_upper_bound`: upper bound
  $|S| \le n q + (n + 1)$ for weak arcs in $\mathrm{PG}(n, F)$ with $2 \le n$ and $n + 3 \le q$
  (both in standard coordinates and for arbitrary projectively independent frames), together with
  attainment via $n$ lines through $P_0$ plus $\{P_1, \dots, P_n\}$ for $3 \le q$.
* `Papers.arxiv_2608_19550.allEdgeInteriors`, `Papers.arxiv_2608_19550.badEdgeSubsets`,
  `Papers.arxiv_2608_19550.ncard_badEdgeSubsets_le`,
  `Papers.arxiv_2608_19550.probabilisticConst`,
  `Papers.arxiv_2608_19550.probabilisticEdgeSampleSize`,
  `Papers.arxiv_2608_19550.exists_isBalancedQuasiArc_of_le_probabilisticBound`: bound on
  general-hyperplane $(n+1)$-tuples in edge interiors and existence of balanced quasi-arcs for
  $1 \le a \le \lceil k / 2 \rceil$.

## Source correspondence

Citing `arxivversion19Aug.tex` (`arXiv:2608.19550v1`):

* Section 2.1.1: Lemma  (`nonzeroZeroSumCount`,
  `ncard_nonzeroZeroSum_eq`), Lemma  (`generalHyperplanesThroughCount`,
  `ncard_generalHyperplanesThrough_eq`), Corollary
  (`generalHyperplanesThroughCount_ge_three`, `ncard_generalHyperplanesThrough_ge`), Theorem
   (`ncard_le_of_isWeakArc_pg`, `ncard_le_of_isWeakArc`), and the
  sharpness attainment construction (`exists_isWeakArc_ncard_eq_upper_bound`).
* Section 2.1.2: Lemma  (`allEdgeInteriors`, `badEdgeSubsets`,
  `ncard_badEdgeSubsets_le`) and Proposition  (`probabilisticConst`,
  `probabilisticEdgeSampleSize`, `exists_isBalancedQuasiArc_of_le_probabilisticBound`).
-/

public section

namespace Papers.arxiv_2608_19550

/-! ### Nonzero Linear Relations Over Finite Fields -/

section NonzeroZeroSum

/-- The number $((q - 1)^k + (-1)^k (q - 1)) / q$ of $k$-tuples of nonzero elements in
$\mathbb{F}_q$ summing to $0$. -/
def nonzeroZeroSumCount (q k : ℕ) : ℚ :=
  (((q : ℚ) - 1) ^ k + (-1 : ℚ) ^ k * ((q : ℚ) - 1)) / (q : ℚ)

/-- Explicit unfolding of `nonzeroZeroSumCount`. -/
theorem nonzeroZeroSumCount_def (q k : ℕ) :
    nonzeroZeroSumCount q k =
      (((q : ℚ) - 1) ^ k + (-1 : ℚ) ^ k * ((q : ℚ) - 1)) / (q : ℚ) := by rfl

private noncomputable def zeroSumUnitsFinset (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    Finset (Fin k → Fˣ) := (Set.toFinite {c : Fin k → Fˣ | ∑ i, (c i : F) = 0}).toFinset

private lemma mem_zeroSumUnitsFinset_iff {F : Type*} [Field F] [Fintype F] {k : ℕ}
    {c : Fin k → Fˣ} : c ∈ zeroSumUnitsFinset F k ↔ ∑ i, (c i : F) = 0 := by
  simp [zeroSumUnitsFinset]

private lemma card_zeroSumUnitsFinset_zero (F : Type*) [Field F] [Fintype F] :
    (zeroSumUnitsFinset F 0).card = 1 :=
  Finset.card_eq_one.mpr ⟨Fin.elim0, by
    ext c; simp only [mem_zeroSumUnitsFinset_iff, Fin.sum_univ_zero, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim c Fin.elim0⟩

private lemma card_zeroSumUnitsFinset_succ (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    (zeroSumUnitsFinset F (k + 1)).card =
      (Fintype.card F - 1) ^ k - (zeroSumUnitsFinset F k).card := by
  classical
  rw [← show (Finset.univ \ zeroSumUnitsFinset F k).card =
      (Fintype.card F - 1) ^ k - (zeroSumUnitsFinset F k).card by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_units]]
  refine Finset.card_bij (fun c _ ↦ Fin.init c) ?_ ?_ ?_
  · intro c hc; rw [Finset.mem_sdiff]; refine ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
    rw [mem_zeroSumUnitsFinset_iff] at hc hmem; rw [Fin.sum_univ_castSucc] at hc
    have hinit : (∑ i : Fin k, (Fin.init c i : F)) = ∑ i : Fin k, (c i.castSucc : F) := rfl
    rw [← hinit, hmem, zero_add] at hc; exact (c (Fin.last k)).ne_zero hc
  · intro c₁ hc₁ c₂ hc₂ hinit
    rw [mem_zeroSumUnitsFinset_iff] at hc₁ hc₂; rw [Fin.sum_univ_castSucc] at hc₁ hc₂
    ext i; induction i using Fin.lastCases with
    | cast j => exact congr_arg Units.val (congr_fun hinit j)
    | last =>
      have hsum1 : (∑ j : Fin k, (c₁ j.castSucc : F)) = ∑ j : Fin k, (c₂ j.castSucc : F) :=
        Finset.sum_congr rfl fun j _ ↦ congr_arg Units.val (congr_fun hinit j)
      rw [eq_neg_of_add_eq_zero_right hc₁, eq_neg_of_add_eq_zero_right hc₂, hsum1]
  · intro d hd; rw [Finset.mem_sdiff, mem_zeroSumUnitsFinset_iff] at hd
    let s : F := ∑ i : Fin k, (d i : F)
    let c : Fin (k + 1) → Fˣ := Fin.snoc d (Units.mk0 (-s) (neg_ne_zero.mpr hd.2))
    refine ⟨c, ?_, funext fun i ↦ by simp [c, Fin.init]⟩
    rw [mem_zeroSumUnitsFinset_iff, Fin.sum_univ_castSucc,
      show (∑ i : Fin k, (c i.castSucc : F)) = s from Finset.sum_congr rfl fun i _ ↦ by simp [c],
      show (c (Fin.last k) : F) = -s by simp [c]]
    exact add_neg_cancel s

private lemma card_zeroSumUnitsFinset_mul_int (F : Type*) [Field F] [Fintype F] (k : ℕ) :
    ((zeroSumUnitsFinset F k).card : ℤ) * (Fintype.card F : ℤ) =
      ((Fintype.card F : ℤ) - 1) ^ k + (-1 : ℤ) ^ k * ((Fintype.card F : ℤ) - 1) := by
  classical
  induction k with
  | zero => rw [card_zeroSumUnitsFinset_zero]; ring
  | succ k ih =>
    have hle : (zeroSumUnitsFinset F k).card ≤ (Fintype.card F - 1) ^ k := by
      simpa [Fintype.card_fun, Fintype.card_fin, Fintype.card_units] using
        Finset.card_le_univ (zeroSumUnitsFinset F k)
    rw [card_zeroSumUnitsFinset_succ, Nat.cast_sub hle, Nat.cast_pow,
      Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos), Nat.cast_one, sub_mul, ih]; ring

private noncomputable def weightedZeroSumFinset {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (b : Fin k → Fˣ) : Finset (Fin k → Fˣ) :=
  (Set.toFinite {a : Fin k → Fˣ | ∑ i, (a i : F) * (b i : F) = 0}).toFinset

private lemma card_weightedZeroSum_eq_card_zeroSumUnits {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (b : Fin k → Fˣ) : (weightedZeroSumFinset b).card = (zeroSumUnitsFinset F k).card := by
  refine Finset.card_bij (fun a _ i ↦ a i * b i) (fun a ha ↦ ?_) (fun a₁ _ a₂ _ heq ↦ ?_)
    (fun c hc ↦ ?_)
  · simp only [weightedZeroSumFinset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at ha
    rw [mem_zeroSumUnitsFinset_iff]; simpa [Units.val_mul] using ha
  · ext i; exact congr_arg Units.val (mul_right_cancel (congr_fun heq i))
  · rw [mem_zeroSumUnitsFinset_iff] at hc
    refine ⟨fun i ↦ c i * (b i)⁻¹, ?_, funext fun i ↦ by rw [mul_assoc, inv_mul_cancel, mul_one]⟩
    simp only [weightedZeroSumFinset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Units.val_mul,
      Units.val_inv_eq_inv_val]
    simpa [mul_assoc, inv_mul_cancel₀ (b _).ne_zero] using hc

/-- Exact integer equation for the `Finset.card` of nowhere-zero tuples
$a : \mathrm{Fin}(s + 1) \to F^\times$ satisfying $\sum_{i=0}^s a_i b_i = 0$ over a finite field
$F$, showing independence of the nonzero weights $b$. -/
theorem card_nonzeroZeroSum_mul_card_eq_int {s : ℕ} {F : Type*} [Field F] [Fintype F]
    (b : Fin (s + 1) → Fˣ) :
    ((Set.toFinite {a : Fin (s + 1) → Fˣ | ∑ i, (a i : F) * (b i : F) = 0}).toFinset.card : ℤ) *
        (Fintype.card F : ℤ) =
      ((Fintype.card F : ℤ) - 1) ^ (s + 1) + (-1 : ℤ) ^ (s + 1) * ((Fintype.card F : ℤ) - 1) := by
  rw [show (Set.toFinite {a : Fin (s + 1) → Fˣ | ∑ i, (a i : F) * (b i : F) = 0}).toFinset.card =
      (weightedZeroSumFinset b).card by congr 1, card_weightedZeroSum_eq_card_zeroSumUnits b]
  exact card_zeroSumUnitsFinset_mul_int F (s + 1)

/-- `Set.ncard` version of the exact integer equation for the number of nowhere-zero tuples
$a : \mathrm{Fin}(s + 1) \to F^\times$ satisfying $\sum_{i=0}^s a_i b_i = 0$. -/
theorem ncard_nonzeroZeroSum_mul_card_eq_int {s : ℕ} {F : Type*} [Field F] [Fintype F]
    (b : Fin (s + 1) → Fˣ) :
    (Set.ncard {a : Fin (s + 1) → Fˣ | ∑ i, (a i : F) * (b i : F) = 0} : ℤ) *
        (Fintype.card F : ℤ) =
      ((Fintype.card F : ℤ) - 1) ^ (s + 1) + (-1 : ℤ) ^ (s + 1) * ((Fintype.card F : ℤ) - 1) := by
  have hcoe : ((weightedZeroSumFinset b : Finset (Fin (s + 1) → Fˣ)) : Set (Fin (s + 1) → Fˣ)) =
      {a : Fin (s + 1) → Fˣ | ∑ i, (a i : F) * (b i : F) = 0} := by
    ext a; simp [weightedZeroSumFinset]
  rw [← hcoe, Set.ncard_coe_finset, card_weightedZeroSum_eq_card_zeroSumUnits b]
  exact card_zeroSumUnitsFinset_mul_int F (s + 1)

/-- Rational formula for the `Set.ncard` of nowhere-zero tuples
$a : \mathrm{Fin}(s + 1) \to F^\times$ satisfying $\sum_{i=0}^s a_i b_i = 0$ over a finite field
$F$, proving it is independent of $b$ and equals
$\bigl((q - 1)^{s+1} + (-1)^{s+1}(q - 1)\bigr) / q$. -/
theorem ncard_nonzeroZeroSum_eq {s : ℕ} {F : Type*} [Field F] [Fintype F]
    (b : Fin (s + 1) → Fˣ) :
    (Set.ncard {a : Fin (s + 1) → Fˣ | ∑ i, (a i : F) * (b i : F) = 0} : ℚ) =
      (((Fintype.card F : ℚ) - 1) ^ (s + 1) +
        (-1 : ℚ) ^ (s + 1) * ((Fintype.card F : ℚ) - 1)) / (Fintype.card F : ℚ) :=
  eq_div_of_mul_eq (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (by simpa using congrArg (Int.cast (R := ℚ)) (ncard_nonzeroZeroSum_mul_card_eq_int b))

/-- Rational formula for the `Finset.card` of nowhere-zero tuples
$a : \mathrm{Fin}(s + 1) \to F^\times$ satisfying $\sum_{i=0}^s a_i b_i = 0$. -/
theorem card_nonzeroZeroSum_eq {s : ℕ} {F : Type*} [Field F] [Fintype F]
    (b : Fin (s + 1) → Fˣ) :
    ((Set.toFinite {a : Fin (s + 1) → Fˣ | ∑ i, (a i : F) * (b i : F) = 0}).toFinset.card : ℚ) =
      nonzeroZeroSumCount (Fintype.card F) (s + 1) := by
  rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, nonzeroZeroSumCount_def]
  exact ncard_nonzeroZeroSum_eq b

/-- Correspondence between `ncard_nonzeroZeroSum_eq` and `nonzeroZeroSumCount`. -/
theorem ncard_nonzeroZeroSum_eq_count {s : ℕ} {F : Type*} [Field F] [Fintype F]
    (b : Fin (s + 1) → Fˣ) :
    (Set.ncard {a : Fin (s + 1) → Fˣ | ∑ i, (a i : F) * (b i : F) = 0} : ℚ) =
      nonzeroZeroSumCount (Fintype.card F) (s + 1) :=
  (ncard_nonzeroZeroSum_eq b).trans (nonzeroZeroSumCount_def (Fintype.card F) (s + 1)).symm

end NonzeroZeroSum

/-! ### General Hyperplanes Through a Point and Support-Size Minimization -/

section GeneralHyperplanesThrough

/-- The set of general hyperplanes in $\mathrm{PG}(n, F)$ (with respect to the standard
fundamental points) that contain the point $Q$. -/
def generalHyperplanesThrough {n : ℕ} {F : Type*} [Field F] (Q : PG n F) :
    Set (Projectivization.Subspace F (Fin (n + 1) → F)) :=
  {H | IsGeneralHyperplane (fundamentalPoint n F) H ∧ Q ∈ H}

/-- Explicit unfolding of `generalHyperplanesThrough`. -/
theorem generalHyperplanesThrough_def {n : ℕ} {F : Type*} [Field F] (Q : PG n F) :
    generalHyperplanesThrough Q =
      {H | IsGeneralHyperplane (fundamentalPoint n F) H ∧ Q ∈ H} := by rfl

@[grind =]
theorem mem_generalHyperplanesThrough_iff {n : ℕ} {F : Type*} [Field F] {Q : PG n F}
    {H : Projectivization.Subspace F (Fin (n + 1) → F)} :
    H ∈ generalHyperplanesThrough Q ↔
      IsGeneralHyperplane (fundamentalPoint n F) H ∧ Q ∈ H := by rfl

/-- The rational formula $((q - 1)^n + (-1)^j (q - 1)^{n + 1 - j}) / q$ for the number of
general hyperplanes through a point of support size $j$ in $\mathrm{PG}(n, q)$. -/
def generalHyperplanesThroughCount (n q j : ℕ) : ℚ :=
  (((q : ℚ) - 1) ^ n + (-1 : ℚ) ^ j * ((q : ℚ) - 1) ^ (n + 1 - j)) / (q : ℚ)

/-- Explicit unfolding of `generalHyperplanesThroughCount`. -/
theorem generalHyperplanesThroughCount_def (n q j : ℕ) :
    generalHyperplanesThroughCount n q j =
      (((q : ℚ) - 1) ^ n + (-1 : ℚ) ^ j * ((q : ℚ) - 1) ^ (n + 1 - j)) / (q : ℚ) := by rfl

private noncomputable def unitsEquivProdOfGeneralHyperplanes {n : ℕ} {F : Type*} [Field F]
    (Q : PG n F) :
    {a : Fin (n + 1) → Fˣ // ∑ i ∈ pointSupport Q, (a i : F) * Q.rep i = 0} ≃
      generalHyperplanesThrough Q × Fˣ := by
  let f : {a : Fin (n + 1) → Fˣ // ∑ i ∈ pointSupport Q, (a i : F) * Q.rep i = 0} →
      generalHyperplanesThrough Q × Fˣ := fun ⟨a, ha⟩ ↦
    (⟨coordHyperplane (fun i ↦ (a i : F)), (isGeneralHyperplane_fundamentalPoint_iff _).mpr
      ⟨a, rfl⟩, mem_coordHyperplane_iff_sum_pointSupport.mpr ha⟩, a 0)
  let g : generalHyperplanesThrough Q × Fˣ →
      {a : Fin (n + 1) → Fˣ // ∑ i ∈ pointSupport Q, (a i : F) * Q.rep i = 0} :=
    fun ⟨⟨H, hH, hQ⟩, c⟩ ↦
    let a₀ := ((isGeneralHyperplane_fundamentalPoint_iff H).mp hH).choose
    have ha₀ : H = coordHyperplane (fun i ↦ (a₀ i : F)) :=
      ((isGeneralHyperplane_fundamentalPoint_iff H).mp hH).choose_spec
    ⟨fun i ↦ c * (a₀ 0)⁻¹ * a₀ i, by
      have hsum := mem_coordHyperplane_iff_sum_pointSupport.mp (ha₀ ▸ hQ)
      rw [show (∑ i ∈ pointSupport Q, ((c * (a₀ 0)⁻¹ * a₀ i : Fˣ) : F) * Q.rep i) =
          (c * (a₀ 0)⁻¹ : Fˣ) * ∑ i ∈ pointSupport Q, (a₀ i : F) * Q.rep i by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [mul_assoc],
        hsum, mul_zero]⟩
  refine ⟨f, g, fun ⟨a, _⟩ ↦ Subtype.ext (funext fun i ↦ ?_), fun ⟨⟨H, hH, hQ⟩, c⟩ ↦ ?_⟩
  · dsimp only [f, g]
    let H := coordHyperplane (fun i ↦ (a i : F))
    have hH : IsGeneralHyperplane (fundamentalPoint n F) H :=
      (isGeneralHyperplane_fundamentalPoint_iff _).mpr ⟨a, rfl⟩
    let a₀ := ((isGeneralHyperplane_fundamentalPoint_iff H).mp hH).choose
    have ha₀ : H = coordHyperplane (fun i ↦ (a₀ i : F)) :=
      ((isGeneralHyperplane_fundamentalPoint_iff H).mp hH).choose_spec
    obtain ⟨t, ht⟩ := coordHyperplane_eq_coordHyperplane_iff.mp ha₀
    have hta : ∀ k, (t : F) * (a k : F) = (a₀ k : F) := fun k ↦ by
      simpa [Units.smul_def] using congr_fun ht k
    apply Units.ext; change ((a 0 * (a₀ 0)⁻¹ * a₀ i : Fˣ) : F) = (a i : F)
    simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    rw [← hta 0, ← hta i]; field_simp [(a 0).ne_zero, t.ne_zero]
  · refine Prod.ext (Subtype.ext ?_) (Units.ext ?_)
    · dsimp only [f, g]; let a₀ := ((isGeneralHyperplane_fundamentalPoint_iff H).mp hH).choose
      have ha₀ : H = coordHyperplane (fun i ↦ (a₀ i : F)) :=
        ((isGeneralHyperplane_fundamentalPoint_iff H).mp hH).choose_spec
      change coordHyperplane (fun i ↦ ((c * (a₀ 0)⁻¹ * a₀ i : Fˣ) : F)) = H
      rw [ha₀, coordHyperplane_eq_coordHyperplane_iff]
      refine ⟨(c * (a₀ 0)⁻¹)⁻¹, funext fun i ↦ ?_⟩
      simp only [Pi.smul_apply, Units.smul_def, smul_eq_mul, Units.val_mul,
        Units.val_inv_eq_inv_val]
      field_simp [c.ne_zero, (a₀ 0).ne_zero]
    · dsimp only [f, g]; let a₀ := ((isGeneralHyperplane_fundamentalPoint_iff H).mp hH).choose
      change ((c * (a₀ 0)⁻¹ * a₀ 0 : Fˣ) : F) = (c : F)
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]
      rw [mul_assoc, inv_mul_cancel₀ (a₀ 0).ne_zero, mul_one]

/-- Over a finite field $F$ of order $q$, the number of general hyperplanes through
$Q \in \mathrm{PG}(n, F)$ with support size $j = j(Q)$ equals
$((q - 1)^n + (-1)^j (q - 1)^{n + 1 - j}) / q$. -/
theorem ncard_generalHyperplanesThrough_eq {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (Q : PG n F) :
    (Set.ncard (generalHyperplanesThrough Q) : ℚ) =
      generalHyperplanesThroughCount n (Fintype.card F) (supportSize Q) := by
  classical
  let J := pointSupport Q; let j := supportSize Q; let s := j - 1
  have hj_pos : 1 ≤ j := one_le_supportSize Q
  have hj_le : j ≤ n + 1 := supportSize_le Q
  have hs1 : s + 1 = j := Nat.sub_add_cancel hj_pos
  have eJ : J ≃ Fin (s + 1) :=
    Fintype.equivFinOfCardEq (show Fintype.card J = s + 1 by
      rw [Fintype.card_coe]; exact (supportSize_def Q).symm.trans hs1.symm)
  let b : Fin (s + 1) → Fˣ := fun k ↦
    Units.mk0 (Q.rep (eJ.symm k).1) (mem_pointSupport_iff.mp (eJ.symm k).2)
  let Z : Set (Fin (s + 1) → Fˣ) := {a | ∑ k, (a k : F) * (b k : F) = 0}
  let A : Set (Fin (n + 1) → Fˣ) := {a | ∑ i ∈ J, (a i : F) * Q.rep i = 0}
  have eSplit : A ≃ Z × ({i : Fin (n + 1) // i ∉ J} → Fˣ) :=
    { toFun := fun ⟨a, ha⟩ ↦
        (⟨fun k ↦ a (eJ.symm k).1, by
          change ∑ k, (a (eJ.symm k).1 : F) * (b k : F) = 0
          rw [Fintype.sum_equiv eJ.symm _ (fun i : J ↦ (a i.1 : F) * Q.rep i.1)
              (fun k ↦ by simp [b]),
            Finset.sum_coe_sort J (fun i ↦ (a i : F) * Q.rep i)]; exact ha⟩, fun i ↦ a i.1)
      invFun := fun ⟨⟨aJ, haJ⟩, aC⟩ ↦
        ⟨fun i ↦ if hi : i ∈ J then aJ (eJ ⟨i, hi⟩) else aC ⟨i, hi⟩, by
          change ∑ i ∈ J, ((if hi : i ∈ J then aJ (eJ ⟨i, hi⟩) else aC ⟨i, hi⟩ : Fˣ) : F) *
            Q.rep i = 0
          rw [← Finset.sum_coe_sort J, Finset.sum_congr rfl (fun (i : J) _ ↦ by
              rw [dite_eq_left i.2] :
            ∀ i : J, _ → ((if hi : i.1 ∈ J then aJ (eJ ⟨i.1, hi⟩) else aC ⟨i.1, hi⟩ : Fˣ) : F) *
              Q.rep i.1 = (aJ (eJ i) : F) * Q.rep i.1),
            Fintype.sum_equiv eJ _ (fun k ↦ (aJ k : F) * (b k : F)) fun i ↦ by
              simp [b, eJ.symm_apply_apply]]
          exact haJ⟩
      left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (funext fun i ↦ by by_cases hi : i ∈ J <;> simp [hi])
      right_inv := fun ⟨⟨aJ, _⟩, aC⟩ ↦ Prod.ext (Subtype.ext (funext fun k ↦ by
        dsimp only; rw [dite_eq_left (eJ.symm k).2]; simp)) (funext fun k ↦ by
        dsimp only; have hk : ¬ k.1 ∈ J := k.2; simp [hk]) }
  have hcard_prod : Set.ncard (generalHyperplanesThrough Q) * (Fintype.card F - 1) =
      Set.ncard Z * (Fintype.card F - 1) ^ (n + 1 - j) := by
    have hnat : Nat.card (generalHyperplanesThrough Q) * Nat.card Fˣ =
        Nat.card Z * Nat.card ({i : Fin (n + 1) // i ∉ J} → Fˣ) := by
      rw [← Nat.card_prod, ← Nat.card_prod]
      exact (Nat.card_congr (unitsEquivProdOfGeneralHyperplanes Q)).symm.trans
        (Nat.card_congr eSplit)
    change Nat.card (generalHyperplanesThrough Q) * (Fintype.card F - 1) =
      Nat.card Z * (Fintype.card F - 1) ^ (n + 1 - j)
    rw [Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units,
      Nat.card_eq_fintype_card (α := ({i : Fin (n + 1) // i ∉ J} → Fˣ)), Fintype.card_fun,
      Fintype.card_units, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe,
      ← supportSize_def Q] at hnat
    exact hnat
  have hq_gt : 1 < Fintype.card F := Fintype.one_lt_card
  have hqm1_ne : ((Fintype.card F : ℚ) - 1) ≠ 0 := by
    have : (2 : ℚ) ≤ (Fintype.card F : ℚ) := by exact_mod_cast hq_gt
    linarith
  have hq_ne : (Fintype.card F : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcast := congrArg (Nat.cast (R := ℚ)) hcard_prod
  push_cast at hcast
  rw [Nat.cast_sub (Nat.le_of_lt hq_gt), Nat.cast_one, ncard_nonzeroZeroSum_eq b, hs1] at hcast
  refine mul_right_cancel₀ hqm1_ne ?_; rw [hcast, generalHyperplanesThroughCount_def]
  have hpow : ((Fintype.card F : ℚ) - 1) ^ (n + 1 - j) * ((Fintype.card F : ℚ) - 1) ^ j =
      ((Fintype.card F : ℚ) - 1) ^ (n + 1) := by rw [← pow_add, Nat.sub_add_cancel hj_le]
  have hpow2 : ((Fintype.card F : ℚ) - 1) ^ (n + 1) =
      ((Fintype.card F : ℚ) - 1) ^ n * ((Fintype.card F : ℚ) - 1) := pow_succ _ n
  field_simp [hq_ne]
  calc
    (((Fintype.card F : ℚ) - 1) ^ j + ((Fintype.card F : ℚ) - 1) * (-1 : ℚ) ^ j) *
        ((Fintype.card F : ℚ) - 1) ^ (n + 1 - j)
      = ((Fintype.card F : ℚ) - 1) ^ (n + 1 - j) * ((Fintype.card F : ℚ) - 1) ^ j +
          (-1 : ℚ) ^ j * (((Fintype.card F : ℚ) - 1) ^ (n + 1 - j) *
            ((Fintype.card F : ℚ) - 1)) := by ring
    _ = ((Fintype.card F : ℚ) - 1) * (((Fintype.card F : ℚ) - 1) ^ n +
          (-1 : ℚ) ^ j * ((Fintype.card F : ℚ) - 1) ^ (n + 1 - j)) := by rw [hpow, hpow2]; ring

/-- Explicit-set specialization of `ncard_generalHyperplanesThrough_eq` given `supportSize Q = j`.
-/
theorem ncard_generalHyperplanes_mem_eq {n j : ℕ} {F : Type*} [Field F] [Fintype F]
    {Q : PG n F} (hj : supportSize Q = j) :
    (Set.ncard {H : Projectivization.Subspace F (Fin (n + 1) → F) |
      IsGeneralHyperplane (fundamentalPoint n F) H ∧ Q ∈ H} : ℚ) =
      (((Fintype.card F : ℚ) - 1) ^ n +
        (-1 : ℚ) ^ j * ((Fintype.card F : ℚ) - 1) ^ (n + 1 - j)) / (Fintype.card F : ℚ) := by
  rw [← generalHyperplanesThrough_def, ncard_generalHyperplanesThrough_eq Q, hj,
    generalHyperplanesThroughCount_def]

/-- Specialization of `generalHyperplanesThroughCount` at $j = 1$: $f_1 = 0$. -/
theorem generalHyperplanesThroughCount_one (n q : ℕ) :
    generalHyperplanesThroughCount n q 1 = 0 := by
  rw [generalHyperplanesThroughCount_def]; simp

/-- Specialization of `generalHyperplanesThroughCount` at $j = 2$ for $1 \le n$ and $q \neq 0$:
$f_2 = (q - 1)^{n - 1}$. -/
theorem generalHyperplanesThroughCount_two {n q : ℕ} (hn : 1 ≤ n) (hq : q ≠ 0) :
    generalHyperplanesThroughCount n q 2 = ((q : ℚ) - 1) ^ (n - 1) := by
  rw [generalHyperplanesThroughCount_def, show n + 1 - 2 = n - 1 by omega,
    show ((q : ℚ) - 1) ^ n = ((q : ℚ) - 1) ^ (n - 1) * ((q : ℚ) - 1) by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]]
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  field_simp [hq0]; ring

/-- Specialization of `generalHyperplanesThroughCount` at $j = 3$ for $2 \le n$ and $q \neq 0$:
$f_3 = (q - 1)^{n - 2}(q - 2)$. -/
theorem generalHyperplanesThroughCount_three {n q : ℕ} (hn : 2 ≤ n) (hq : q ≠ 0) :
    generalHyperplanesThroughCount n q 3 = ((q : ℚ) - 1) ^ (n - 2) * ((q : ℚ) - 2) := by
  rw [generalHyperplanesThroughCount_def, show n + 1 - 3 = n - 2 by omega,
    show ((q : ℚ) - 1) ^ n = ((q : ℚ) - 1) ^ (n - 2) * ((q : ℚ) - 1) ^ 2 by
      conv_lhs => rw [show n = (n - 2) + 2 from (Nat.sub_add_cancel hn).symm, pow_add]]
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  field_simp [hq0]; ring

/-- No general hyperplane contains a point of support size $1$ (a fundamental point). -/
theorem ncard_generalHyperplanesThrough_of_supportSize_eq_one {n : ℕ} {F : Type*} [Field F]
    {Q : PG n F} (hQ : supportSize Q = 1) :
    Set.ncard (generalHyperplanesThrough Q) = 0 := by
  obtain ⟨i, rfl⟩ := supportSize_eq_one_iff.mp hQ
  have hempty : generalHyperplanesThrough (fundamentalPoint n F i) = ∅ := by
    ext H; simp only [mem_generalHyperplanesThrough_iff, Set.mem_empty_iff_false, iff_false,
      not_and]; exact fun hH ↦ hH.2 i
  rw [hempty, Set.ncard_empty]

/-- For $1 \le n$, any point $Q \in \mathrm{PG}(n, F)$ of support size $2$ lies on exactly
$(|F| - 1)^{n - 1}$ general hyperplanes. -/
theorem ncard_generalHyperplanesThrough_of_supportSize_eq_two {n : ℕ} {F : Type*} [Field F]
    [Fintype F] (hn : 1 ≤ n) {Q : PG n F} (hQ : supportSize Q = 2) :
    Set.ncard (generalHyperplanesThrough Q) = (Fintype.card F - 1) ^ (n - 1) := by
  have h := ncard_generalHyperplanesThrough_eq Q
  rw [hQ, generalHyperplanesThroughCount_two hn Fintype.card_ne_zero] at h
  exact Nat.cast_injective <| h.trans (by
    rw [Nat.cast_pow, Nat.cast_sub (Nat.le_of_lt Fintype.one_lt_card), Nat.cast_one])

/-- For $2 \le n$, any point $Q \in \mathrm{PG}(n, F)$ of support size $3$ lies on exactly
$(|F| - 1)^{n - 2}(|F| - 2)$ general hyperplanes. -/
theorem ncard_generalHyperplanesThrough_of_supportSize_eq_three {n : ℕ} {F : Type*} [Field F]
    [Fintype F] (hn : 2 ≤ n) {Q : PG n F} (hQ : supportSize Q = 3) :
    Set.ncard (generalHyperplanesThrough Q) =
      (Fintype.card F - 1) ^ (n - 2) * (Fintype.card F - 2) := by
  have h := ncard_generalHyperplanesThrough_eq Q
  rw [hQ, generalHyperplanesThroughCount_three hn Fintype.card_ne_zero] at h
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  exact Nat.cast_injective <| h.trans (by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ Fintype.card F),
      Nat.cast_sub hq2]; norm_num)

/-- Rational-formula lower bound: for $2 \le n$, $2 \le q$, and $j \in [2, n + 1]$,
$(q - 1)^{n - 2}(q - 2) \le \mathrm{generalHyperplanesThroughCount}(n, q, j)$. -/
theorem generalHyperplanesThroughCount_ge_three {n q j : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q)
    (hj : j ∈ Set.Icc 2 (n + 1)) :
    ((q : ℚ) - 1) ^ (n - 2) * ((q : ℚ) - 2) ≤ generalHyperplanesThroughCount n q j := by
  rw [← generalHyperplanesThroughCount_three hn (by omega : q ≠ 0),
    generalHyperplanesThroughCount_def, generalHyperplanesThroughCount_def]
  refine div_le_div_of_nonneg_right ?_ (by positivity : (0 : ℚ) ≤ (q : ℚ))
  have hr1 : (1 : ℚ) ≤ (q : ℚ) - 1 := by
    have : (2 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
    linarith
  have hr0 : (0 : ℚ) ≤ (q : ℚ) - 1 := by linarith
  rw [show n + 1 - 3 = n - 2 by omega, show (-1 : ℚ) ^ 3 = -1 by norm_num]
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show (-1 : ℚ) ^ (m + m) = 1 by rw [← two_mul]; simp]
    linarith [pow_nonneg hr0 (n - 2), pow_nonneg hr0 (n + 1 - (m + m))]
  · have hj_ge2 : 2 ≤ 2 * m + 1 := hj.1
    rw [show (-1 : ℚ) ^ (2 * m + 1) = -1 by simp [pow_add]]
    linarith [pow_le_pow_right₀ hr1 (show n + 1 - (2 * m + 1) ≤ n - 2 by omega)]

/-- Geometric cardinality lower bound: for $2 \le n$ and any non-fundamental point
$Q \in \mathrm{PG}(n, F)$ ($2 \le j(Q)$), the number of general hyperplanes through $Q$ is at
least $(|F| - 1)^{n - 2}(|F| - 2)$. -/
theorem ncard_generalHyperplanesThrough_ge {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (hn : 2 ≤ n) {Q : PG n F} (hQ : 2 ≤ supportSize Q) :
    (Fintype.card F - 1) ^ (n - 2) * (Fintype.card F - 2) ≤
      Set.ncard {H : Projectivization.Subspace F (Fin (n + 1) → F) |
        IsGeneralHyperplane (fundamentalPoint n F) H ∧ Q ∈ H} := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hrat := generalHyperplanesThroughCount_ge_three hn hq2 ⟨hQ, supportSize_le Q⟩
  rw [← ncard_generalHyperplanesThrough_eq Q, generalHyperplanesThrough_def] at hrat
  rw [show ((Fintype.card F : ℚ) - 1) ^ (n - 2) * ((Fintype.card F : ℚ) - 2) =
      ((((Fintype.card F - 1) ^ (n - 2) * (Fintype.card F - 2) : ℕ) : ℚ)) by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ Fintype.card F),
      Nat.cast_sub hq2]; norm_num] at hrat
  exact Nat.cast_le.mp hrat

end GeneralHyperplanesThrough

/-! ### Upper Bound on the Size of Weak Arcs and Sharpness Construction -/

section UpperBoundAndSharpness

private lemma finite_subspace_pg (n : ℕ) (F : Type*) [Field F] [Finite F] :
    Finite (Projectivization.Subspace F (Fin (n + 1) → F)) :=
  Finite.of_injective
    (fun H : Projectivization.Subspace F (Fin (n + 1) → F) ↦ (H.submodule : Set (Fin (n + 1) → F)))
    (SetLike.coe_injective.comp Projectivization.Subspace.submodule.injective)

private lemma finite_pg (n : ℕ) (F : Type*) [Field F] [Finite F] : Finite (PG n F) :=
  Finite.of_surjective (fun v : {v : Fin (n + 1) → F // v ≠ 0} ↦ Projectivization.mk F v.1 v.2)
    fun p ↦ ⟨⟨p.rep, p.rep_ne_zero⟩, p.mk_rep⟩

private lemma sum_mul_pi_single {n : ℕ} {F : Type*} [Semiring F]
    (a : Fin (n + 1) → F) (i : Fin (n + 1)) (c : F) :
    ∑ k : Fin (n + 1), a k * (c * (Pi.single i (1 : F) : Fin (n + 1) → F) k) = a i * c := by
  rw [Finset.sum_eq_single i] <;> simp (config := { contextual := true })

/-- Upper bound on the cardinality of a finite-set weak arc in $\mathrm{PG}(n, F)$ with respect
to the standard fundamental points when $2 \le n$ and $n + 3 \le |F|$:
$|S| \le n |F| + (n + 1)$. -/
theorem card_le_of_isWeakArc_pg {n : ℕ} {F : Type*} [Field F] [Fintype F]
    {S : Finset (PG n F)} (hn : 2 ≤ n) (hq : n + 3 ≤ Fintype.card F)
    (hS : IsWeakArc (fundamentalPoint n F) (S : Set (PG n F))) :
    S.card ≤ n * Fintype.card F + (n + 1) := by
  classical
  have : Finite (Projectivization.Subspace F (Fin (n + 1) → F)) := finite_subspace_pg n F
  let GH := (Set.toFinite {H : Projectivization.Subspace F (Fin (n + 1) → F) |
    IsGeneralHyperplane (fundamentalPoint n F) H}).toFinset
  have hGH_card : GH.card = (Fintype.card F - 1) ^ n := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; exact ncard_generalHyperplanes n
  have hdouble : (∑ Q ∈ S, (GH.filter (fun H ↦ Q ∈ H)).card) =
      ∑ H ∈ GH, (S.filter (fun Q ↦ Q ∈ H)).card := by
    simp_rw [Finset.card_filter]; exact Finset.sum_comm
  have hupper : ∑ H ∈ GH, (S.filter (fun Q ↦ Q ∈ H)).card ≤ (Fintype.card F - 1) ^ n * n :=
    (Finset.sum_le_sum fun H hH ↦ by
      simpa using isWeakArc_coe_finset_iff.mp hS H ((Set.Finite.mem_toFinset _).mp hH)
        (S.filter (fun Q ↦ Q ∈ H)) (Finset.filter_subset _ S) fun Q hQ ↦
          (Finset.mem_filter.mp hQ).2).trans (by rw [Finset.sum_const, smul_eq_mul, hGH_card])
  let S₁ := S.filter (fun Q ↦ supportSize Q = 1)
  let S₂ := S.filter (fun Q ↦ 2 ≤ supportSize Q)
  have hpart : S.card = S₁.card + S₂.card := by
    have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun Q h1 h2 ↦ by
      simp only [S₁, S₂, Finset.mem_filter] at h1 h2; omega
    have hunion : S₁ ∪ S₂ = S := by
      ext Q; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h, fun hQ ↦ ?_⟩
      rcases eq_or_lt_of_le (one_le_supportSize Q) with h | h
      · exact Or.inl ⟨hQ, h.symm⟩
      · exact Or.inr ⟨hQ, h⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hS₁_le : S₁.card ≤ n + 1 :=
    (Finset.card_le_card fun Q hQ ↦ by
      obtain ⟨i, rfl⟩ := supportSize_eq_one_iff.mp (Finset.mem_filter.mp hQ).2
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)).trans
        (Finset.card_image_le.trans (by simp))
  have hS₂_lower : S₂.card * ((Fintype.card F - 1) ^ (n - 2) * (Fintype.card F - 2)) ≤
      ∑ Q ∈ S, (GH.filter (fun H ↦ Q ∈ H)).card := by
    have hterm2 : ∀ Q ∈ S₂, (Fintype.card F - 1) ^ (n - 2) * (Fintype.card F - 2) ≤
        (GH.filter (fun H ↦ Q ∈ H)).card := fun Q hQ ↦ by
      have hcoe : ((GH.filter (fun H ↦ Q ∈ H) : Finset _) :
            Set (Projectivization.Subspace F (Fin (n + 1) → F))) =
          {H | IsGeneralHyperplane (fundamentalPoint n F) H ∧ Q ∈ H} := by ext H; simp [GH]
      rw [← Set.ncard_coe_finset, hcoe]
      exact ncard_generalHyperplanesThrough_ge hn (Finset.mem_filter.mp hQ).2
    calc
      S₂.card * ((Fintype.card F - 1) ^ (n - 2) * (Fintype.card F - 2))
        = ∑ _Q ∈ S₂, (Fintype.card F - 1) ^ (n - 2) * (Fintype.card F - 2) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ Q ∈ S₂, (GH.filter (fun H ↦ Q ∈ H)).card := Finset.sum_le_sum hterm2
      _ ≤ ∑ Q ∈ S, (GH.filter (fun H ↦ Q ∈ H)).card :=
            Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)
  have hS₂_le : S₂.card ≤ n * Fintype.card F := by
    let q := Fintype.card F; have hq_ge : n + 3 ≤ q := hq
    have hpow_nat : (q - 1) ^ n = (q - 1) ^ (n - 2) * (q - 1) ^ 2 := by
      conv_lhs => rw [show n = (n - 2) + 2 from (Nat.sub_add_cancel hn).symm, pow_add]
    have hcomb' : S₂.card * (q - 2) * (q - 1) ^ (n - 2) ≤ (q - 1) ^ 2 * n * (q - 1) ^ (n - 2) :=
      calc
        S₂.card * (q - 2) * (q - 1) ^ (n - 2) = S₂.card * ((q - 1) ^ (n - 2) * (q - 2)) := by ring
        _ ≤ (q - 1) ^ n * n := hS₂_lower.trans (hdouble ▸ hupper)
        _ = (q - 1) ^ 2 * n * (q - 1) ^ (n - 2) := by rw [hpow_nat]; ring
    have hcancel := Nat.le_of_mul_le_mul_right hcomb' (pow_pos (by omega) _)
    have hz : (S₂.card : ℤ) * ((q : ℤ) - 2) ≤ ((q : ℤ) - 1) ^ 2 * (n : ℤ) := by
      simpa [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub (by omega : 2 ≤ q)] using
        Nat.cast_le (α := ℤ).mpr hcancel
    by_contra hgt; have hgt' : ¬ S₂.card ≤ n * q := hgt
    have hge : (n * q + 1 : ℤ) ≤ (S₂.card : ℤ) := by exact_mod_cast (by omega : n * q + 1 ≤ S₂.card)
    have h1 := mul_le_mul_of_nonneg_right hge (by omega : (0 : ℤ) ≤ (q : ℤ) - 2)
    have hid : (n * q + 1 : ℤ) * ((q : ℤ) - 2) - ((q : ℤ) - 1) ^ 2 * (n : ℤ) =
        (q : ℤ) - 2 - (n : ℤ) := by ring
    linarith [show (n : ℤ) < (q : ℤ) - 2 by omega]
  omega

/-- Upper bound on the cardinality of any weak arc $S \subseteq \mathrm{PG}(n, F)$ with respect
to the standard fundamental points when $2 \le n$ and $n + 3 \le |F|$:
$|S| \le n |F| + (n + 1)$. -/
theorem ncard_le_of_isWeakArc_pg {n : ℕ} {F : Type*} [Field F] [Fintype F]
    {S : Set (PG n F)} (hn : 2 ≤ n) (hq : n + 3 ≤ Fintype.card F)
    (hS : IsWeakArc (fundamentalPoint n F) S) :
    Set.ncard S ≤ n * Fintype.card F + (n + 1) := by
  have : Finite (PG n F) := finite_pg n F
  let Sfin := (Set.toFinite S).toFinset
  have hcoe : (Sfin : Set (PG n F)) = S := Set.Finite.coe_toFinset _
  rw [← hcoe, Set.ncard_coe_finset]; exact card_le_of_isWeakArc_pg hn hq (hcoe.symm ▸ hS)

private lemma isWeakArc_mapEquiv_of {F V W ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [Fintype ι] (e : V ≃ₗ[F] W)
    {P : ι → Projectivization F V} {S : Set (Projectivization F V)} (hS : IsWeakArc P S) :
    IsWeakArc (Projectivization.mapEquiv e ∘ P) (Projectivization.mapEquiv e '' S) := by
  rw [isWeakArc_iff]; intro H' hH'
  let H := Projectivization.Subspace.comap e.toLinearMap e.injective H'
  have hinter : (H' : Set (Projectivization F W)) ∩ (Projectivization.mapEquiv e '' S) =
      Projectivization.mapEquiv e '' ((H : Set (Projectivization F V)) ∩ S) := by
    ext y; simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_image]; constructor
    · rintro ⟨hyH', x, hxS, rfl⟩
      exact ⟨x, ⟨(Projectivization.Subspace.mem_comap_iff e.toLinearMap e.injective H').mpr
        (by simpa [Projectivization.mapEquiv_apply] using hyH'), hxS⟩, rfl⟩
    · rintro ⟨x, ⟨hxH, hxS⟩, rfl⟩
      exact ⟨by simpa [Projectivization.mapEquiv_apply] using
        (Projectivization.Subspace.mem_comap_iff e.toLinearMap e.injective H').mp hxH, x, hxS, rfl⟩
  have hH_comap := (isGeneralHyperplane_comap_iff e (P := P) (H := H')).mpr hH'
  rw [hinter, Set.ncard_image_of_injective _ (Projectivization.mapEquiv e).injective]
  exact ⟨(hS H hH_comap).1.image _, (hS H hH_comap).2⟩

/-- Transport of `IsWeakArc` along a linear isomorphism $e : V \simeq_F W$. -/
theorem isWeakArc_mapEquiv_iff {F V W ι : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [Fintype ι] (e : V ≃ₗ[F] W)
    (P : ι → Projectivization F V) (S : Set (Projectivization F V)) :
    IsWeakArc (Projectivization.mapEquiv e ∘ P) (Projectivization.mapEquiv e '' S) ↔
      IsWeakArc P S := by
  refine ⟨fun h ↦ ?_, isWeakArc_mapEquiv_of e⟩
  have hsym := isWeakArc_mapEquiv_of e.symm h
  rw [show Projectivization.mapEquiv e.symm ∘ (Projectivization.mapEquiv e ∘ P) = P from
      funext fun i ↦ (Projectivization.mapEquiv e).symm_apply_apply (P i),
    show Projectivization.mapEquiv e.symm '' (Projectivization.mapEquiv e '' S) = S from by
      ext y; simp only [Set.mem_image]; refine ⟨?_, fun hy ↦ ⟨Projectivization.mapEquiv e y,
        ⟨y, hy, rfl⟩, (Projectivization.mapEquiv e).symm_apply_apply y⟩⟩
      rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      simpa only [← Projectivization.mapEquiv_symm, Equiv.symm_apply_apply] using hx] at hsym
  exact hsym

/-- Coordinate-free upper bound on the size of a weak arc $S \subseteq \mathrm{PG}(n, F)$ with
respect to any projectively independent $(n + 1)$-tuple $P : \mathrm{Fin}(n + 1) \to
\mathrm{PG}(n, F)$ when $2 \le n$ and $n + 3 \le |F|$. -/
theorem ncard_le_of_isWeakArc {n : ℕ} {F : Type*} [Field F] [Fintype F]
    {P : Fin (n + 1) → PG n F} {S : Set (PG n F)} (hn : 2 ≤ n) (hq : n + 3 ≤ Fintype.card F)
    (hP : Projectivization.Independent P) (hS : IsWeakArc P S) :
    Set.ncard S ≤ n * Fintype.card F + (n + 1) := by
  let b₁ := Pi.basisFun F (Fin (n + 1))
  let b₂ := basisOfLinearIndependentOfCardEqFinrank (Projectivization.independent_iff.mp hP)
    (by simp)
  let e : (Fin (n + 1) → F) ≃ₗ[F] (Fin (n + 1) → F) := b₁.equiv b₂ (Equiv.refl _)
  have heP : Projectivization.mapEquiv e ∘ fundamentalPoint n F = P := by
    ext i; rw [Function.comp_apply, fundamentalPoint_def, Projectivization.mapEquiv_mk]
    have he_eq : e (Pi.single i (1 : F)) = (P i).rep := by
      rw [← Pi.basisFun_apply F (Fin (n + 1)) i]; change e (b₁ i) = (P i).rep
      rw [b₁.equiv_apply i b₂ (Equiv.refl _)]
      exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i
    conv_rhs => rw [← (P i).mk_rep]
    rw [Projectivization.mk_eq_mk_iff']; exact ⟨1, by rw [one_smul, he_eq]⟩
  let S₀ : Set (PG n F) := Projectivization.mapEquiv e.symm '' S
  have hS_img : Projectivization.mapEquiv e '' S₀ = S := by
    ext y; simp only [S₀, Set.mem_image]; refine ⟨?_, fun hy ↦ ⟨Projectivization.mapEquiv e.symm y,
      ⟨y, hy, rfl⟩, (Projectivization.mapEquiv e).apply_symm_apply y⟩⟩
    rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    simpa only [← Projectivization.mapEquiv_symm, Equiv.apply_symm_apply] using hx
  rw [← hS_img, Set.ncard_image_of_injective _ (Projectivization.mapEquiv e).injective]
  exact ncard_le_of_isWeakArc_pg hn hq
    ((isWeakArc_mapEquiv_iff e (fundamentalPoint n F) S₀).mp (by rwa [heP, hS_img]))

/-- Explicit $n$-line sharpness construction for the weak-arc upper bound: for $2 \le n$ and any
finite field $F$ of order $|F| \ge 3$, there exist $n$ distinct projective lines $\ell_k$ through
$P_0$ avoiding all other fundamental points $P_i$ ($i \neq 0$) such that
$S = \bigl(\bigcup_k \ell_k\bigr) \cup \{P_i \mid i \neq 0\}$ is a weak arc of exact cardinality
$n |F| + (n + 1)$ meeting every general hyperplane in exactly $n$ points. -/
theorem exists_lines_isWeakArc_ncard_eq_upper_bound (n : ℕ) (F : Type*) [Field F] [Fintype F]
    (hn : 2 ≤ n) (hq : 3 ≤ Fintype.card F) :
    ∃ (ℓ : Fin n → Projectivization.Subspace F (Fin (n + 1) → F)),
      Function.Injective ℓ ∧
      (∀ k : Fin n, IsProjectiveLine (ℓ k) ∧ fundamentalPoint n F 0 ∈ ℓ k ∧
        ∀ i : Fin (n + 1), i ≠ 0 → fundamentalPoint n F i ∉ ℓ k) ∧
      let S : Set (PG n F) := (⋃ k : Fin n, (ℓ k : Set (PG n F))) ∪
        {Q : PG n F | ∃ i : Fin (n + 1), i ≠ 0 ∧ Q = fundamentalPoint n F i}
      IsWeakArc (fundamentalPoint n F) S ∧ Set.ncard S = n * Fintype.card F + (n + 1) ∧
      ∀ H : Projectivization.Subspace F (Fin (n + 1) → F),
        IsGeneralHyperplane (fundamentalPoint n F) H →
          Set.ncard ((H : Set (PG n F)) ∩ S) = n := by
  classical
  obtain ⟨α, hα0, hα1⟩ : ∃ α : F, α ≠ 0 ∧ α ≠ 1 := by
    by_contra hnone; push Not at hnone
    have hsub : (Finset.univ : Finset F) ⊆ ({0, 1} : Finset F) := fun x _ ↦ by
      by_cases hx0 : x = 0
      · simp [hx0]
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (hnone x hx0))
    have hcard := (Finset.card_le_card hsub).trans
      (Finset.card_le_two : ({0, 1} : Finset F).card ≤ 2)
    rw [Finset.card_univ] at hcard; omega
  let i₁ : Fin (n + 1) := ⟨1, by omega⟩; let i₂ : Fin (n + 1) := ⟨2, by omega⟩
  have hi₀₁ : (0 : Fin (n + 1)) ≠ i₁ := by simp [i₁, Fin.ext_iff]
  have hi₀₂ : (0 : Fin (n + 1)) ≠ i₂ := by simp [i₂, Fin.ext_iff]
  have hi₁₂ : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  let w : Fin n → (Fin (n + 1) → F) := fun k ↦
    if k.1 = 0 then Pi.single i₁ (1 : F) + Pi.single i₂ (1 : F)
    else Pi.single k.succ (1 : F) + α • Pi.single i₁ (1 : F)
  have hw0 : ∀ k : Fin n, w k 0 = 0 := fun k ↦ by
    by_cases hk : k.1 = 0
    · simp [w, hk, hi₀₁.symm, hi₀₂.symm]
    · simp [w, hk, (Fin.succ_ne_zero k).symm, hi₀₁.symm]
  have hw_i1 : ∀ k : Fin n, w k i₁ ≠ 0 := fun k ↦ by
    by_cases hk : k.1 = 0
    · simp [w, hk, hi₁₂]
    · have hk1 : i₁ ≠ k.succ := by simp [i₁, Fin.ext_iff]; omega
      simp [w, hk, hk1, hα0]
  have hw_big : ∀ k : Fin n, 2 ≤ k.1 →
      w k k.succ = 1 ∧ ∀ k' : Fin n, k' ≠ k → w k' k.succ = 0 := fun k hk2 ↦ by
    have hne1 : k.succ ≠ i₁ := by simp [i₁, Fin.ext_iff]; omega
    have hne2 : k.succ ≠ i₂ := by simp [i₂, Fin.ext_iff]; omega
    refine ⟨by simp [w, show k.1 ≠ 0 by omega, hne1.symm], fun k' hkne ↦ ?_⟩
    by_cases hk'0 : k'.1 = 0
    · simp [w, hk'0, hne1.symm, hne2.symm]
    · have hsucc : k.succ ≠ k'.succ := fun h ↦ hkne (Fin.succ_injective _ h.symm)
      simp [w, hk'0, hsucc, hne1.symm]
  let lineVec : Fin n → F → (Fin (n + 1) → F) := fun k c ↦
    c • (Pi.single (0 : Fin (n + 1)) (1 : F) : Fin (n + 1) → F) + w k
  have hlineVec_ne : ∀ k : Fin n, ∀ c : F, lineVec k c ≠ 0 := fun k c h0 ↦
    hw_i1 k (by simpa [lineVec, hi₀₁.symm] using congr_fun h0 i₁)
  let linePt : Fin n → F → PG n F := fun k c ↦ Projectivization.mk F (lineVec k c) (hlineVec_ne k c)
  have hlinePt_inj : ∀ {k₁ k₂ : Fin n} {c₁ c₂ : F},
      linePt k₁ c₁ = linePt k₂ c₂ → k₁ = k₂ ∧ c₁ = c₂ := fun {k₁ k₂ c₁ c₂} heq ↦ by
    obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp heq
    have ht_w : ∀ j : Fin (n + 1), j ≠ 0 → (t : F) * w k₂ j = w k₁ j := fun j hj0 ↦ by
      simpa [lineVec, hj0] using congr_fun ht j
    have hwk : k₁ = k₂ := by
      by_contra hkne
      by_cases hk2 : 2 ≤ k₂.1
      · have hj := ht_w k₂.succ (Fin.succ_ne_zero k₂)
        rw [(hw_big k₂ hk2).1, (hw_big k₂ hk2).2 k₁ hkne, mul_one] at hj
        have hi1 := ht_w i₁ hi₀₁.symm; rw [hj, zero_mul] at hi1; exact hw_i1 k₁ hi1.symm
      · by_cases hk1 : 2 ≤ k₁.1
        · have hj := ht_w k₁.succ (Fin.succ_ne_zero k₁)
          rw [(hw_big k₁ hk1).2 k₂ (Ne.symm hkne), (hw_big k₁ hk1).1, mul_zero] at hj
          exact one_ne_zero hj.symm
        · have hne_val : k₁.1 ≠ k₂.1 := fun h ↦ hkne (Fin.ext h)
          rcases (by omega : (k₁.1 = 0 ∧ k₂.1 = 1) ∨ (k₁.1 = 1 ∧ k₂.1 = 0)) with
            ⟨h10, h21⟩ | ⟨h11, h20⟩
          · have hk20 : k₂.1 ≠ 0 := by omega
            have hk2s : k₂.succ = i₂ := Fin.ext (by simp [i₂, h21])
            have ht1 : (t : F) = 1 := by
              simpa [w, hk20, hk2s, h10, hi₁₂, hi₁₂.symm] using ht_w i₂ hi₀₂.symm
            have h2i1 : w k₂ i₁ = α := by simp [w, hk20, hk2s, hi₁₂]
            have h1i1 : w k₁ i₁ = 1 := by simp [w, h10, hi₁₂]
            have hi1 := ht_w i₁ hi₀₁.symm; rw [ht1, one_mul, h2i1, h1i1] at hi1; exact hα1 hi1
          · have hk10 : k₁.1 ≠ 0 := by omega
            have hk1s : k₁.succ = i₂ := Fin.ext (by simp [i₂, h11])
            have ht1 : (t : F) = 1 := by
              simpa [w, h20, hk10, hk1s, hi₁₂, hi₁₂.symm] using ht_w i₂ hi₀₂.symm
            have h2i1 : w k₂ i₁ = 1 := by simp [w, h20, hi₁₂]
            have h1i1 : w k₁ i₁ = α := by simp [w, hk10, hk1s, hi₁₂]
            have hi1 := ht_w i₁ hi₀₁.symm; rw [ht1, one_mul, h2i1, h1i1] at hi1; exact hα1 hi1.symm
    subst hwk
    have ht1 : t = 1 := mul_right_cancel₀ (hw_i1 k₁) (by simpa using ht_w i₁ hi₀₁.symm)
    have h0 : (t : F) * c₂ = c₁ := by simpa [lineVec, hw0] using congr_fun ht 0
    rw [ht1, one_mul] at h0; exact ⟨rfl, h0.symm⟩
  have hlinePt_supp : ∀ k : Fin n, ∀ c : F, 2 ≤ supportSize (linePt k c) := fun k c ↦ by
    have hi1_mem : i₁ ∈ pointSupport (linePt k c) :=
      (mem_pointSupport_mk_iff (hlineVec_ne k c) i₁).mpr
        (by simpa [lineVec, hi₀₁.symm] using hw_i1 k)
    have hpair_le : ∀ {j : Fin (n + 1)}, i₁ ≠ j → j ∈ pointSupport (linePt k c) →
        2 ≤ supportSize (linePt k c) := fun {j} hij hj ↦ by
      have hsub : ({i₁, j} : Finset (Fin (n + 1))) ⊆ pointSupport (linePt k c) := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact hi1_mem
        · rw [Finset.mem_singleton.mp hx2]; exact hj
      simpa [supportSize_def, Finset.card_pair hij] using Finset.card_le_card hsub
    by_cases hk : k.1 = 0
    · exact hpair_le hi₁₂ ((mem_pointSupport_mk_iff (hlineVec_ne k c) i₂).mpr
        (by simp [lineVec, w, hk, hi₀₂.symm, hi₁₂]))
    · have hk1 : i₁ ≠ k.succ := by simp [i₁, Fin.ext_iff]; omega
      exact hpair_le hk1 ((mem_pointSupport_mk_iff (hlineVec_ne k c) k.succ).mpr
        (by simp [lineVec, w, hk, hk1.symm]))
  have hlinePt_not_fund : ∀ (k : Fin n) (c : F) (i : Fin (n + 1)),
      linePt k c ≠ fundamentalPoint n F i := fun k c i h ↦ by
    have h1 := supportSize_fundamentalPoint n F i; have h2 := hlinePt_supp k c
    rw [← h] at h1; omega
  let ℓ : Fin n → Projectivization.Subspace F (Fin (n + 1) → F) := fun k ↦
    Projectivization.joinLine (fundamentalPoint n F 0) (linePt k 0)
  have hℓ_carrier : ∀ k : Fin n,
      (ℓ k : Set (PG n F)) = insert (fundamentalPoint n F 0) (Set.range (linePt k)) := fun k ↦ by
    ext Q; simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_range]; constructor
    · intro hQ
      have hmem := (Projectivization.Subspace.mem_submodule_iff (ℓ k) Q.rep_ne_zero).mpr
        (Q.mk_rep.symm ▸ hQ)
      rw [Projectivization.submodule_joinLine, Projectivization.submodule_eq,
        Projectivization.submodule_eq, Submodule.mem_sup] at hmem
      obtain ⟨_, hu, _, hv, huv⟩ := hmem
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
      obtain ⟨c₀, hc₀⟩ := Projectivization.exists_smul_eq_mk_rep F
        (Pi.single (0 : Fin (n + 1)) (1 : F) : Fin (n + 1) → F) (pi_single_one_ne_zero 0)
      obtain ⟨cₖ, hcₖ⟩ := Projectivization.exists_smul_eq_mk_rep F (lineVec k 0) (hlineVec_ne k 0)
      have hrep : Q.rep = (a * (c₀ : F)) • Pi.single (0 : Fin (n + 1)) (1 : F) +
          (b * (cₖ : F)) • lineVec k 0 := by
        rw [← huv, fundamentalPoint_def, ← hc₀, ← hcₖ]; simp [Units.smul_def, smul_smul]
      by_cases hbc : b * (cₖ : F) = 0
      · left; rw [hbc, zero_smul, add_zero] at hrep
        rw [← Q.mk_rep, fundamentalPoint_def, Projectivization.mk_eq_mk_iff']
        exact ⟨a * (c₀ : F), hrep.symm⟩
      · right; refine ⟨(b * (cₖ : F))⁻¹ * (a * (c₀ : F)), ?_⟩
        rw [← Q.mk_rep, Projectivization.mk_eq_mk_iff']; refine ⟨(b * (cₖ : F))⁻¹, ?_⟩
        rw [hrep, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hbc, one_smul]
        simp [lineVec, zero_smul, zero_add]
    · rintro (rfl | ⟨c, rfl⟩)
      · exact Projectivization.mem_joinLine_left _ _
      · rw [← Projectivization.Subspace.mem_submodule_iff _ (hlineVec_ne k c),
          Projectivization.submodule_joinLine, fundamentalPoint_def,
          Projectivization.submodule_mk, Projectivization.submodule_mk,
          show lineVec k c = c • (Pi.single (0 : Fin (n + 1)) (1 : F) : Fin (n + 1) → F) +
            (1 : F) • lineVec k 0 by simp [lineVec, zero_smul, zero_add, one_smul]]
        exact Submodule.add_mem_sup (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _))
          (Submodule.smul_mem _ 1 (Submodule.mem_span_singleton_self _))
  have hℓ_inj : Function.Injective ℓ := fun k₁ k₂ h ↦ by
    have hmem : linePt k₁ 0 ∈ (ℓ k₂ : Set (PG n F)) := by
      rw [← h, hℓ_carrier k₁]; exact Or.inr ⟨0, rfl⟩
    rw [hℓ_carrier k₂] at hmem
    rcases hmem with h0 | ⟨_, hc⟩
    · exact absurd h0 (hlinePt_not_fund k₁ 0 0)
    · exact (hlinePt_inj hc.symm).1
  have hℓ_props : ∀ k : Fin n, IsProjectiveLine (ℓ k) ∧ fundamentalPoint n F 0 ∈ ℓ k ∧
      ∀ i : Fin (n + 1), i ≠ 0 → fundamentalPoint n F i ∉ ℓ k := fun k ↦ by
    refine ⟨isProjectiveLine_joinLine_iff.mpr (hlinePt_not_fund k 0 0).symm,
      Projectivization.mem_joinLine_left _ _, fun i hi0 hmem ↦ ?_⟩
    have hmem' : fundamentalPoint n F i ∈ (ℓ k : Set (PG n F)) := hmem
    rw [hℓ_carrier k] at hmem'
    rcases hmem' with h0 | ⟨c, hc⟩
    · exact hi0 (fundamentalPoint_inj.mp h0)
    · exact hlinePt_not_fund k c i hc
  let S : Set (PG n F) := (⋃ k : Fin n, (ℓ k : Set (PG n F))) ∪
    {Q : PG n F | ∃ i : Fin (n + 1), i ≠ 0 ∧ Q = fundamentalPoint n F i}
  have hS_eq : S = Set.range (fundamentalPoint n F) ∪ ⋃ k : Fin n, Set.range (linePt k) := by
    ext Q; simp only [S, Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_range,
      SetLike.mem_coe]; constructor
    · rintro (⟨k, hk⟩ | ⟨i, _, rfl⟩)
      · change Q ∈ (ℓ k : Set (PG n F)) at hk; rw [hℓ_carrier k] at hk
        rcases hk with rfl | ⟨c, rfl⟩
        · exact Or.inl ⟨0, rfl⟩
        · exact Or.inr ⟨k, c, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨k, c, rfl⟩)
      · by_cases hi0 : i = 0
        · subst hi0; exact Or.inl ⟨⟨0, by omega⟩, (hℓ_props ⟨0, by omega⟩).2.1⟩
        · exact Or.inr ⟨i, hi0, rfl⟩
      · refine Or.inl ⟨k, SetLike.mem_coe.mp ?_⟩; rw [hℓ_carrier k]; exact Or.inr ⟨c, rfl⟩
  have hS_disj :
      Disjoint (Set.range (fundamentalPoint n F)) (⋃ k : Fin n, Set.range (linePt k)) := by
    rw [Set.disjoint_left]; rintro _ ⟨i, rfl⟩ hx
    obtain ⟨k, c, hkc⟩ := by simpa only [Set.mem_iUnion, Set.mem_range] using hx
    exact hlinePt_not_fund k c i hkc
  have hncard_lines : Set.ncard (⋃ k : Fin n, Set.range (linePt k)) = n * Fintype.card F := by
    have himg : (⋃ k : Fin n, Set.range (linePt k)) =
        Set.range (fun p : Fin n × F ↦ linePt p.1 p.2) := by
      ext x; simp only [Set.mem_iUnion, Set.mem_range, Prod.exists]
    rw [himg, Set.ncard_range_of_injective (fun ⟨k₁, c₁⟩ ⟨k₂, c₂⟩ h ↦
        let ⟨hk, hc⟩ := hlinePt_inj h; Prod.ext hk hc),
      Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
  have hncard_S : Set.ncard S = n * Fintype.card F + (n + 1) := by
    have : Finite (PG n F) := finite_pg n F
    rw [hS_eq, Set.ncard_union_eq hS_disj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_range_of_injective (injective_fundamentalPoint n F), Nat.card_fin, hncard_lines]
    omega
  have hinter_eq : ∀ H : Projectivization.Subspace F (Fin (n + 1) → F),
      IsGeneralHyperplane (fundamentalPoint n F) H → Set.ncard ((H : Set (PG n F)) ∩ S) = n := by
    intro H hH; obtain ⟨a, rfl⟩ := (isGeneralHyperplane_fundamentalPoint_iff H).mp hH
    let cH : Fin n → F := fun k ↦ -(a 0 : F)⁻¹ * ∑ i : Fin (n + 1), (a i : F) * w k i
    have hpt_mem : ∀ (k : Fin n) (c : F),
        linePt k c ∈ coordHyperplane (fun i ↦ (a i : F)) ↔ c = cH k := fun k c ↦ by
      rw [mem_coordHyperplane_mk_iff]
      have hterm : ∀ i : Fin (n + 1), (a i : F) * lineVec k c i =
          (a i : F) * (c * (Pi.single (0 : Fin (n + 1)) (1 : F) : Fin (n + 1) → F) i) +
            (a i : F) * w k i := fun i ↦ by
        dsimp only [lineVec]; rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib,
        sum_mul_pi_single (fun i ↦ (a i : F)) 0 c]; constructor
      · intro heq
        have hc := congr_arg (fun z : F ↦ (a 0 : F)⁻¹ * z) (eq_neg_of_add_eq_zero_left heq)
        rw [← mul_assoc, inv_mul_cancel₀ (a 0).ne_zero, one_mul] at hc; simpa [cH] using hc
      · rintro rfl
        rw [show (a 0 : F) * cH k = -∑ i : Fin (n + 1), (a i : F) * w k i by
          dsimp only [cH]; field_simp [(a 0).ne_zero], neg_add_cancel]
    have hinter_set : ((coordHyperplane (fun i ↦ (a i : F)) : Set (PG n F)) ∩ S) =
        Set.range (fun k : Fin n ↦ linePt k (cH k)) := by
      ext Q; rw [hS_eq]
      simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_range, Set.mem_union, Set.mem_iUnion]
      refine ⟨?_, fun ⟨k, hk⟩ ↦ hk ▸ ⟨(hpt_mem k (cH k)).mpr rfl, Or.inr ⟨k, cH k, rfl⟩⟩⟩
      rintro ⟨hQ, ⟨i, rfl⟩ | ⟨k, c, rfl⟩⟩
      · exact absurd hQ ((fundamentalPoint_mem_coordHyperplane_iff i).not.mpr (a i).ne_zero)
      · exact ⟨k, ((hpt_mem k c).mp hQ) ▸ rfl⟩
    rw [hinter_set, Set.ncard_range_of_injective (fun k₁ k₂ hk ↦ (hlinePt_inj hk).1), Nat.card_fin]
  have : Finite (PG n F) := finite_pg n F
  refine ⟨ℓ, hℓ_inj, hℓ_props, fun H hH ↦ ⟨Set.toFinite _, ?_⟩, hncard_S, hinter_eq⟩
  rw [hinter_eq H hH]; simp

/-- Sharpness attainment for the weak-arc upper bound: for $2 \le n$ and any finite field $F$
of order $|F| \ge 3$, there exists a weak arc $S \subseteq \mathrm{PG}(n, F)$ of exact
cardinality $n |F| + (n + 1)$ meeting every general hyperplane in exactly $n$ points. -/
theorem exists_isWeakArc_ncard_eq_upper_bound (n : ℕ) (F : Type*) [Field F] [Fintype F]
    (hn : 2 ≤ n) (hq : 3 ≤ Fintype.card F) :
    ∃ S : Set (PG n F),
      IsWeakArc (fundamentalPoint n F) S ∧
      Set.ncard S = n * Fintype.card F + (n + 1) ∧
      ∀ H : Projectivization.Subspace F (Fin (n + 1) → F),
        IsGeneralHyperplane (fundamentalPoint n F) H →
          Set.ncard ((H : Set (PG n F)) ∩ S) = n := by
  obtain ⟨ℓ, _, _, hwa, hcard, hinter⟩ :=
    exists_lines_isWeakArc_ncard_eq_upper_bound n F hn hq
  exact ⟨_, hwa, hcard, hinter⟩

end UpperBoundAndSharpness

/-! ### Probabilistic Construction of Balanced Quasi-Arcs -/

section ProbabilisticQuasiArcs

/-- The set $V$ of all non-fundamental points lying on the edges of the fundamental simplex in
$\mathrm{PG}(n, F)$. -/
def allEdgeInteriors (n : ℕ) (F : Type*) [Field F] : Set (PG n F) :=
  simplexEdges (fundamentalPoint n F) \ Set.range (fundamentalPoint n F)

/-- Explicit unfolding of `allEdgeInteriors`. -/
theorem allEdgeInteriors_def (n : ℕ) (F : Type*) [Field F] :
    allEdgeInteriors n F =
      simplexEdges (fundamentalPoint n F) \ Set.range (fundamentalPoint n F) := by rfl

/-- A point lies in `allEdgeInteriors n F` if and only if it lies in the open edge interior
`edgeInterior (fundamentalPoint n F) i j` for some $i < j$. -/
theorem mem_allEdgeInteriors_iff {n : ℕ} {F : Type*} [Field F] {x : PG n F} :
    x ∈ allEdgeInteriors n F ↔
      ∃ i j : Fin (n + 1), i < j ∧ x ∈ edgeInterior (fundamentalPoint n F) i j := by
  rw [allEdgeInteriors_def, Set.mem_sdiff, mem_simplexEdges_iff]; constructor
  · rintro ⟨⟨i, j, hij, hline⟩, hnotP⟩
    have hxij := mem_edgeInterior_iff.mpr
      ⟨hline, fun h ↦ hnotP ⟨i, h.symm⟩, fun h ↦ hnotP ⟨j, h.symm⟩⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j, hlt, hxij⟩
    · exact ⟨j, i, hgt, (edgeInterior_comm (fundamentalPoint n F) i j) ▸ hxij⟩
  · rintro ⟨i, j, hij, hxij⟩
    exact ⟨⟨i, j, hij.ne, (mem_edgeInterior_iff.mp hxij).1⟩,
      Set.disjoint_left.mp (disjoint_edgeInterior_range (independent_fundamentalPoint n F)) hxij⟩

private abbrev SimplexEdge (n : ℕ) : Type := {p : Fin (n + 1) × Fin (n + 1) // p.1 < p.2}

private lemma simplexEdge_pair_ne {n : ℕ} {e₁ e₂ : SimplexEdge n} (hne : e₁ ≠ e₂) :
    ({e₁.1.1, e₁.1.2} : Set (Fin (n + 1))) ≠ {e₂.1.1, e₂.1.2} := fun heq ↦ hne <| Subtype.ext <| by
  have h1 : e₁.1.1 = e₂.1.1 ∨ e₁.1.1 = e₂.1.2 := by
    have h : e₁.1.1 ∈ ({e₂.1.1, e₂.1.2} : Set (Fin (n + 1))) := heq ▸ Set.mem_insert e₁.1.1 _
    simpa using h
  have h2 : e₁.1.2 = e₂.1.1 ∨ e₁.1.2 = e₂.1.2 := by
    have h : e₁.1.2 ∈ ({e₂.1.1, e₂.1.2} : Set (Fin (n + 1))) :=
      heq ▸ Set.mem_insert_of_mem e₁.1.1 (Set.mem_singleton e₁.1.2)
    simpa using h
  rcases h1 with h1a | h1b <;> rcases h2 with h2a | h2b
  · exact absurd (h1a.trans h2a.symm) e₁.2.ne
  · exact Prod.ext h1a h2b
  · exact absurd (lt_trans (h2a ▸ e₁.2) (h1b ▸ e₂.2)) (lt_irrefl _)
  · exact absurd (h1b.trans h2b.symm) e₁.2.ne

private lemma card_simplexEdge (n : ℕ) : Fintype.card (SimplexEdge n) = (n + 1).choose 2 := by
  let P2 := (Finset.univ : Finset (Fin (n + 1))).powersetCard 2
  have hlt_minmax : ∀ s : P2,
      let hne : s.1.Nonempty :=
        Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp s.2).2]; decide)
      s.1.min' hne < s.1.max' hne := fun s ↦ by
    have hcard : s.1.card = 2 := (Finset.mem_powersetCard.mp s.2).2
    have hne : s.1.Nonempty := Finset.card_pos.mp (by omega)
    refine lt_of_le_of_ne (Finset.min'_le _ _ (Finset.max'_mem s.1 hne)) fun heq ↦ ?_
    have hle := Finset.card_le_card (fun x hx ↦ Finset.mem_singleton.mpr <|
      le_antisymm ((Finset.le_max' s.1 x hx).trans heq.symm.le) (Finset.min'_le s.1 x hx))
    rw [Finset.card_singleton, hcard] at hle; omega
  let e : SimplexEdge n ≃ P2 :=
    { toFun := fun p ↦ ⟨{p.1.1, p.1.2},
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair p.2.ne⟩⟩
      invFun := fun s ↦
        let hne : s.1.Nonempty :=
          Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp s.2).2]; decide)
        ⟨(s.1.min' hne, s.1.max' hne), hlt_minmax s⟩
      left_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ Subtype.ext <| Prod.ext
        (le_antisymm (Finset.min'_le _ _ (by simp))
          (Finset.le_min' _ (Finset.insert_nonempty i {j}) _ fun x hx ↦ by
            rcases Finset.mem_insert.mp hx with rfl | h2
            · exact le_rfl
            · rw [Finset.mem_singleton.mp h2]; exact hij.le))
        (le_antisymm (Finset.max'_le _ (Finset.insert_nonempty i {j}) _ fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | h2
          · exact hij.le
          · rw [Finset.mem_singleton.mp h2]) (Finset.le_max' _ _ (by simp)))
      right_inv := fun ⟨s, hs⟩ ↦ Subtype.ext <| by
        have hne : s.Nonempty :=
          Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hs).2]; decide)
        exact Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr
          ⟨Finset.min'_mem s hne, Finset.singleton_subset_iff.mpr (Finset.max'_mem s hne)⟩)
          (by rw [Finset.card_pair (hlt_minmax ⟨s, hs⟩).ne, (Finset.mem_powersetCard.mp hs).2]) }
  rw [Fintype.card_congr e, Fintype.card_coe]; dsimp only [P2]
  rw [Finset.card_powersetCard, Finset.card_fin]

/-- Every general hyperplane $H$ meets each open edge interior
`edgeInterior (fundamentalPoint n F) i j` ($i \neq j$) in a unique point. -/
theorem existsUnique_inter_edgeInterior {n : ℕ} {F : Type*} [Field F]
    {H : Projectivization.Subspace F (Fin (n + 1) → F)}
    (hH : IsGeneralHyperplane (fundamentalPoint n F) H) {i j : Fin (n + 1)} (hij : i ≠ j) :
    ∃! Q : PG n F, Q ∈ (H : Set (PG n F)) ∩ edgeInterior (fundamentalPoint n F) i j := by
  obtain ⟨a, rfl⟩ := (isGeneralHyperplane_fundamentalPoint_iff H).mp hH
  let c : F := -(a j : F)⁻¹ * (a i : F)
  have hc0 : c ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (a j).ne_zero)) (a i).ne_zero
  let v : Fin (n + 1) → F := Pi.single i (1 : F) + c • Pi.single j (1 : F)
  have hv_i : v i = 1 := by simp [v, Pi.single_eq_of_ne hij]
  have hv_j : v j = c := by simp [v, Pi.single_eq_of_ne hij.symm]
  have hv0 : v ≠ 0 := fun h0 ↦ one_ne_zero (hv_i ▸ congr_fun h0 i)
  let Q₀ : PG n F := Projectivization.mk F v hv0
  have hQ₀_H : Q₀ ∈ coordHyperplane (fun k ↦ (a k : F)) := by
    rw [mem_coordHyperplane_mk_iff]
    have hterm : ∀ k : Fin (n + 1), (a k : F) * v k =
        (a k : F) * (1 * (Pi.single i (1 : F) : Fin (n + 1) → F) k) +
          (a k : F) * (c * (Pi.single j (1 : F) : Fin (n + 1) → F) k) := fun k ↦ by
      dsimp only [v]; rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, mul_add]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_add_distrib,
      sum_mul_pi_single (fun k ↦ (a k : F)) i 1, sum_mul_pi_single (fun k ↦ (a k : F)) j c,
      mul_one, show (a j : F) * c = -(a i : F) by dsimp only [c]; field_simp [(a j).ne_zero],
      add_neg_cancel]
  have hQ₀_edge : Q₀ ∈ edgeInterior (fundamentalPoint n F) i j := by
    rw [mem_edgeInterior_iff]; refine ⟨?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← Projectivization.Subspace.mem_submodule_iff _ hv0, Projectivization.submodule_joinLine,
        fundamentalPoint_def, fundamentalPoint_def, Projectivization.submodule_mk,
        Projectivization.submodule_mk]
      exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
        (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _))
    · have hj1 : j ∈ pointSupport Q₀ :=
        (mem_pointSupport_mk_iff hv0 j).mpr (by rw [hv_j]; exact hc0)
      rw [h, pointSupport_fundamentalPoint, Finset.mem_singleton] at hj1; exact hij hj1.symm
    · have hi1 : i ∈ pointSupport Q₀ :=
        (mem_pointSupport_mk_iff hv0 i).mpr (by rw [hv_i]; exact one_ne_zero)
      rw [h, pointSupport_fundamentalPoint, Finset.mem_singleton] at hi1; exact hij hi1
  refine ⟨Q₀, ⟨hQ₀_H, hQ₀_edge⟩, fun Q ⟨hQH, hQedge⟩ ↦ ?_⟩
  have hmem := (Projectivization.Subspace.mem_submodule_iff
    (Projectivization.joinLine (fundamentalPoint n F i) (fundamentalPoint n F j)) Q.rep_ne_zero).mpr
    (Q.mk_rep.symm ▸ (mem_edgeInterior_iff.mp hQedge).1)
  rw [Projectivization.submodule_joinLine, Projectivization.submodule_eq,
    Projectivization.submodule_eq, Submodule.mem_sup] at hmem
  obtain ⟨_, hu, _, hv', huv⟩ := hmem
  obtain ⟨α', rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨β', rfl⟩ := Submodule.mem_span_singleton.mp hv'
  obtain ⟨cᵢ, hcᵢ⟩ := Projectivization.exists_smul_eq_mk_rep F
    (Pi.single i (1 : F) : Fin (n + 1) → F) (pi_single_one_ne_zero i)
  obtain ⟨cⱼ, hcⱼ⟩ := Projectivization.exists_smul_eq_mk_rep F
    (Pi.single j (1 : F) : Fin (n + 1) → F) (pi_single_one_ne_zero j)
  let α := α' * (cᵢ : F); let β := β' * (cⱼ : F)
  have hrep : Q.rep = α • Pi.single i (1 : F) + β • Pi.single j (1 : F) := by
    rw [← huv, fundamentalPoint_def, fundamentalPoint_def, ← hcᵢ, ← hcⱼ]
    simp [α, β, Units.smul_def, smul_smul]
  have hQH' : ∑ k : Fin (n + 1), (a k : F) * Q.rep k = 0 := mem_coordHyperplane_iff.mp hQH
  have htermQ : ∀ k : Fin (n + 1), (a k : F) * Q.rep k =
      (a k : F) * (α * (Pi.single i (1 : F) : Fin (n + 1) → F) k) +
        (a k : F) * (β * (Pi.single j (1 : F) : Fin (n + 1) → F) k) := fun k ↦ by
    rw [hrep, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_add]
  rw [Finset.sum_congr rfl fun k _ ↦ htermQ k, Finset.sum_add_distrib,
    sum_mul_pi_single (fun k ↦ (a k : F)) i α, sum_mul_pi_single (fun k ↦ (a k : F)) j β] at hQH'
  have hβ : β = c * α := by
    have h2 := congr_arg (fun z : F ↦ (a j : F)⁻¹ * z) (eq_neg_of_add_eq_zero_right hQH')
    rw [← mul_assoc, inv_mul_cancel₀ (a j).ne_zero, one_mul] at h2; rw [h2]; dsimp only [c]; ring
  rw [← Q.mk_rep, Projectivization.mk_eq_mk_iff']
  exact ⟨α, by dsimp only [v]; rw [hrep, hβ, smul_add, smul_smul, mul_comm α c]⟩

/-- Every general hyperplane $H$ meets `edgeInterior (fundamentalPoint n F) i j` ($i \neq j$)
in exactly $1$ point. -/
theorem ncard_inter_edgeInterior_eq_one {n : ℕ} {F : Type*} [Field F]
    {H : Projectivization.Subspace F (Fin (n + 1) → F)}
    (hH : IsGeneralHyperplane (fundamentalPoint n F) H) {i j : Fin (n + 1)} (hij : i ≠ j) :
    Set.ncard ((H : Set (PG n F)) ∩ edgeInterior (fundamentalPoint n F) i j) = 1 :=
  Set.ncard_eq_one.mpr <| by
    obtain ⟨Q, hQ, huniq⟩ := existsUnique_inter_edgeInterior hH hij
    exact ⟨Q, Set.ext fun x ↦ ⟨fun hx ↦ huniq x hx, fun hx ↦ hx ▸ hQ⟩⟩

/-- Every general hyperplane $H$ meets `allEdgeInteriors n F` in exactly $\binom{n + 1}{2}$
points. -/
theorem ncard_inter_allEdgeInteriors_eq_choose {n : ℕ} {F : Type*} [Field F]
    {H : Projectivization.Subspace F (Fin (n + 1) → F)}
    (hH : IsGeneralHyperplane (fundamentalPoint n F) H) :
    Set.ncard ((H : Set (PG n F)) ∩ allEdgeInteriors n F) = (n + 1).choose 2 := by
  let pt : SimplexEdge n → PG n F := fun e ↦ (existsUnique_inter_edgeInterior hH e.2.ne).choose
  have hpt : ∀ e : SimplexEdge n,
      pt e ∈ (H : Set (PG n F)) ∩ edgeInterior (fundamentalPoint n F) e.1.1 e.1.2 :=
    fun e ↦ (existsUnique_inter_edgeInterior hH e.2.ne).choose_spec.1
  have hinj : Function.Injective pt := fun e₁ e₂ h ↦ by
    by_contra hne; exact Set.disjoint_left.mp (disjoint_edgeInterior_of_ne
      (independent_fundamentalPoint n F) e₁.2.ne e₂.2.ne (simplexEdge_pair_ne hne))
      (hpt e₁).2 (h ▸ (hpt e₂).2)
  rw [show (H : Set (PG n F)) ∩ allEdgeInteriors n F = Set.range pt from by
    ext x; simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_allEdgeInteriors_iff, Set.mem_range]
    refine ⟨fun ⟨hxH, i, j, hij, hxedge⟩ ↦ ⟨⟨(i, j), hij⟩,
      ((existsUnique_inter_edgeInterior hH hij.ne).choose_spec.2 x ⟨hxH, hxedge⟩).symm⟩,
      fun ⟨e, hx⟩ ↦ hx ▸ ⟨(hpt e).1, e.1.1, e.1.2, e.2, (hpt e).2⟩⟩,
    Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, card_simplexEdge]

/-- The set of $(n + 1)$-element subsets $T$ of `allEdgeInteriors n F` that lie on at least one
general hyperplane in $\mathrm{PG}(n, F)$. -/
def badEdgeSubsets (n : ℕ) (F : Type*) [Field F] : Set (Finset (PG n F)) :=
  {T : Finset (PG n F) | T.card = n + 1 ∧ (T : Set (PG n F)) ⊆ allEdgeInteriors n F ∧
    ∃ H : Projectivization.Subspace F (Fin (n + 1) → F),
      IsGeneralHyperplane (fundamentalPoint n F) H ∧ ∀ x ∈ T, x ∈ H}

/-- Explicit unfolding of `badEdgeSubsets`. -/
theorem badEdgeSubsets_def (n : ℕ) (F : Type*) [Field F] :
    badEdgeSubsets n F =
      {T : Finset (PG n F) | T.card = n + 1 ∧ (T : Set (PG n F)) ⊆ allEdgeInteriors n F ∧
        ∃ H : Projectivization.Subspace F (Fin (n + 1) → F),
          IsGeneralHyperplane (fundamentalPoint n F) H ∧ ∀ x ∈ T, x ∈ H} := by rfl

/-- Membership characterization for `badEdgeSubsets`. -/
theorem mem_badEdgeSubsets_iff {n : ℕ} {F : Type*} [Field F] {T : Finset (PG n F)} :
    T ∈ badEdgeSubsets n F ↔
      T.card = n + 1 ∧ (T : Set (PG n F)) ⊆ allEdgeInteriors n F ∧
        ∃ H : Projectivization.Subspace F (Fin (n + 1) → F),
          IsGeneralHyperplane (fundamentalPoint n F) H ∧ ∀ x ∈ T, x ∈ H := by rfl

/-- Upper bound on the number of $(n + 1)$-subsets of `allEdgeInteriors n F` lying on a general
hyperplane: $B \le (|F| - 1)^n \binom{\binom{n+1}{2}}{n+1}$. -/
theorem ncard_badEdgeSubsets_le (n : ℕ) (F : Type*) [Field F] [Fintype F] :
    Set.ncard (badEdgeSubsets n F) ≤
      (Fintype.card F - 1) ^ n * ((n + 1).choose 2).choose (n + 1) := by
  classical
  have : Finite (Projectivization.Subspace F (Fin (n + 1) → F)) := finite_subspace_pg n F
  have : Finite (PG n F) := finite_pg n F
  let GH := (Set.toFinite {H : Projectivization.Subspace F (Fin (n + 1) → F) |
    IsGeneralHyperplane (fundamentalPoint n F) H}).toFinset
  let onH : Projectivization.Subspace F (Fin (n + 1) → F) → Finset (PG n F) := fun H ↦
    (Set.toFinite ((H : Set (PG n F)) ∩ allEdgeInteriors n F)).toFinset
  have hsub : (Set.toFinite (badEdgeSubsets n F)).toFinset ⊆
      GH.biUnion (fun H ↦ (onH H).powersetCard (n + 1)) := fun T hT ↦ by
    rcases (Set.Finite.mem_toFinset _).mp hT with ⟨hcard, hsubV, H, hH, hTH⟩
    exact Finset.mem_biUnion.mpr ⟨H, (Set.Finite.mem_toFinset _).mpr hH,
      Finset.mem_powersetCard.mpr ⟨fun x hx ↦
        (Set.Finite.mem_toFinset _).mpr ⟨hTH x hx, hsubV (Finset.mem_coe.mpr hx)⟩, hcard⟩⟩
  rw [← Set.Finite.coe_toFinset (Set.toFinite (badEdgeSubsets n F)), Set.ncard_coe_finset]
  exact (Finset.card_le_card hsub).trans <| Finset.card_biUnion_le.trans_eq <|
    (show ∑ H ∈ GH, ((onH H).powersetCard (n + 1)).card =
        ∑ _H ∈ GH, ((n + 1).choose 2).choose (n + 1) from Finset.sum_congr rfl fun H hH ↦ by
      rw [Finset.card_powersetCard, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset,
        ncard_inter_allEdgeInteriors_eq_choose ((Set.Finite.mem_toFinset _).mp hH)]).trans <| by
      rw [Finset.sum_const, smul_eq_mul, ← Set.ncard_coe_finset, Set.Finite.coe_toFinset,
        ncard_generalHyperplanes n]

/-- The probabilistic threshold constant $c_n = \frac{1}{2} \bigl(2 \binom{\binom{n+1}{2}}{n+1}
\bigr)^{-1/n}$. -/
noncomputable def probabilisticConst (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (2 * (((n + 1).choose 2).choose (n + 1) : ℝ)) ^ (-(1 / (n : ℝ)))

/-- Explicit unfolding of `probabilisticConst`. -/
theorem probabilisticConst_def (n : ℕ) :
    probabilisticConst n =
      (1 / 2 : ℝ) * (2 * (((n + 1).choose 2).choose (n + 1) : ℝ)) ^ (-(1 / (n : ℝ))) := by rfl

/-- The per-edge sample size $k = \lfloor 2 c_n (q - 1)^{1/n} \rfloor$ used in the probabilistic
construction of balanced quasi-arcs in $\mathrm{PG}(n, q)$. -/
noncomputable def probabilisticEdgeSampleSize (n q : ℕ) : ℕ :=
  ⌊2 * probabilisticConst n * ((q - 1 : ℕ) : ℝ) ^ (1 / (n : ℝ))⌋₊

/-- Explicit unfolding of `probabilisticEdgeSampleSize`. -/
theorem probabilisticEdgeSampleSize_def (n q : ℕ) :
    probabilisticEdgeSampleSize n q =
      ⌊2 * probabilisticConst n * ((q - 1 : ℕ) : ℝ) ^ (1 / (n : ℝ))⌋₊ := by rfl

private lemma add_one_le_choose_two {n : ℕ} (hn : 2 ≤ n) : n + 1 ≤ (n + 1).choose 2 := by
  rw [Nat.choose_two_right (n + 1)]
  exact Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr (Nat.mul_le_mul_left (n + 1) hn)

private lemma choose_choose_pos {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ ((n + 1).choose 2).choose (n + 1) := by
  simpa [Nat.choose_self] using Nat.choose_le_choose (n + 1) (add_one_le_choose_two hn)

private lemma two_mul_choose_mul_sample_pow_le {n q : ℕ} (hn : 2 ≤ n) :
    2 * ((n + 1).choose 2).choose (n + 1) * (probabilisticEdgeSampleSize n q) ^ n ≤ q - 1 := by
  let M : ℕ := ((n + 1).choose 2).choose (n + 1); have hM1 : 1 ≤ M := choose_choose_pos hn
  have hM_pos : (0 : ℝ) < (2 * M : ℝ) := by exact_mod_cast (by omega : 0 < 2 * M)
  have hq_nn : (0 : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hx_eq : 2 * probabilisticConst n * ((q - 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)) =
      (2 * (M : ℝ)) ^ (-(1 / (n : ℝ))) * ((q - 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)) := by
    rw [probabilisticConst_def]
    change 2 * ((1 / 2 : ℝ) * (2 * (M : ℝ)) ^ (-(1 / (n : ℝ)))) *
      ((q - 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)) = _; ring
  have hx_nn : 0 ≤ 2 * probabilisticConst n * ((q - 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)) := by
    rw [hx_eq]; exact mul_nonneg (Real.rpow_nonneg hM_pos.le _) (Real.rpow_nonneg hq_nn _)
  have hk_le : (probabilisticEdgeSampleSize n q : ℝ) ≤
      (2 * (M : ℝ)) ^ (-(1 / (n : ℝ))) * ((q - 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)) := by
    rw [← hx_eq, probabilisticEdgeSampleSize_def]; exact Nat.floor_le hx_nn
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le n
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show ((2 * (M : ℝ)) ^ (-(1 / (n : ℝ))) * ((q - 1 : ℕ) : ℝ) ^ (1 / (n : ℝ))) ^ n =
      ((q - 1 : ℕ) : ℝ) / (2 * (M : ℝ)) by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le,
      ← Real.rpow_mul hq_nn, show -(1 / (n : ℝ)) * (n : ℝ) = -1 by field_simp [hn_ne],
      show (1 / (n : ℝ)) * (n : ℝ) = 1 by field_simp [hn_ne],
      Real.rpow_neg_one, Real.rpow_one, div_eq_inv_mul]] at hpow
  exact Nat.cast_le.mp (show ((2 * M * (probabilisticEdgeSampleSize n q) ^ n : ℕ) : ℝ) ≤
    ((q - 1 : ℕ) : ℝ) by push_cast; exact (le_div_iff₀' hM_pos).mp hpow)

private lemma ceil_half_eq_nat_div (k : ℕ) : Int.ceil ((k : ℝ) / 2) = (((k + 1) / 2 : ℕ) : ℤ) := by
  rw [Int.ceil_eq_iff]; have hdiv : 2 * (k / 2) + k % 2 = k := Nat.div_add_mod k 2
  set m : ℕ := k / 2
  rcases Nat.mod_two_eq_zero_or_one k with hm | hm
  · have hkr : (k : ℝ) = 2 * (m : ℝ) := by exact_mod_cast (by omega : k = 2 * m)
    rw [show (k + 1) / 2 = m by omega, hkr]; constructor <;> push_cast <;> linarith
  · have hkr : (k : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast (by omega : k = 2 * m + 1)
    rw [show (k + 1) / 2 = m + 1 by omega, hkr]; constructor <;> push_cast <;> linarith

private lemma card_powersetCard_mem_eq {α : Type*} [DecidableEq α] (s : Finset α) {x : α}
    (hx : x ∈ s) {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card {A : (s.powersetCard k : Finset (Finset α)) // x ∈ A.1} =
      (s.card - 1).choose (k - 1) := by
  have eErase : {A : (s.powersetCard k : Finset (Finset α)) // x ∈ A.1} ≃
      {B : Finset α // B ∈ (s.erase x).powersetCard (k - 1)} :=
    { toFun := fun ⟨⟨A, hA1⟩, hA2⟩ ↦ ⟨A.erase x, Finset.mem_powersetCard.mpr
        ⟨Finset.erase_subset_erase x (Finset.mem_powersetCard.mp hA1).1, by
          rw [Finset.card_erase_of_mem hA2, (Finset.mem_powersetCard.mp hA1).2]⟩⟩
      invFun := fun ⟨B, hB⟩ ↦
        have hBsub := (Finset.mem_powersetCard.mp hB).1
        have hxB : x ∉ B := fun h ↦ (Finset.mem_erase.mp (hBsub h)).1 rfl
        ⟨⟨insert x B, Finset.mem_powersetCard.mpr
          ⟨Finset.insert_subset_iff.mpr ⟨hx, hBsub.trans (Finset.erase_subset x s)⟩, by
            rw [Finset.card_insert_of_notMem hxB, (Finset.mem_powersetCard.mp hB).2,
              Nat.sub_add_cancel hk]⟩⟩, Finset.mem_insert_self x B⟩
      left_inv := fun ⟨⟨_, _⟩, hA2⟩ ↦ Subtype.ext (Subtype.ext (Finset.insert_erase hA2))
      right_inv := fun ⟨B, hB⟩ ↦ Subtype.ext <| Finset.erase_insert fun h ↦
        (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hB).1 h)).1 rfl }
  rw [Fintype.card_congr eErase, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_erase_of_mem hx]

private lemma card_badEdgeSubset_fiber {n k : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq (PG n F)] (hn : 2 ≤ n) (hk_pos : 1 ≤ k)
    (edgeFin : SimplexEdge n → Finset (PG n F))
    (hedge_mem : ∀ {e : SimplexEdge n} {x : PG n F},
      x ∈ edgeFin e ↔ x ∈ edgeInterior (fundamentalPoint n F) e.1.1 e.1.2)
    (hedge_card : ∀ e : SimplexEdge n, (edgeFin e).card = Fintype.card F - 1)
    (hedge_disj : ∀ {e₁ e₂ : SimplexEdge n}, e₁ ≠ e₂ → Disjoint (edgeFin e₁) (edgeFin e₂))
    {T : Finset (PG n F)} (hT : T ∈ badEdgeSubsets n F) :
    (Finset.univ.filter (fun R : (e : SimplexEdge n) →
        {A : Finset (PG n F) // A ∈ (edgeFin e).powersetCard k} ↦
      T ⊆ Finset.univ.biUnion fun e ↦ (R e).1)).card =
      ((Fintype.card F - 2).choose (k - 1)) ^ (n + 1) *
        ((Fintype.card F - 1).choose k) ^ ((n + 1).choose 2 - (n + 1)) := by
  classical
  let q := Fintype.card F; let m := (n + 1).choose 2
  let Choice := (e : SimplexEdge n) → {A : Finset (PG n F) // A ∈ (edgeFin e).powersetCard k}
  rcases mem_badEdgeSubsets_iff.mp hT with ⟨hT_card, hT_V, H, hH, hT_H⟩
  have he0 : SimplexEdge n := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩
  let edgeOf : PG n F → SimplexEdge n := fun x ↦
    if hx : ∃ e : SimplexEdge n, x ∈ edgeFin e then hx.choose else he0
  have hedgeOf_spec : ∀ x ∈ T, x ∈ edgeFin (edgeOf x) := fun x hx ↦ by
    obtain ⟨i, j, hij, hxedge⟩ := mem_allEdgeInteriors_iff.mp (hT_V (Finset.mem_coe.mpr hx))
    have hex : ∃ e : SimplexEdge n, x ∈ edgeFin e := ⟨⟨(i, j), hij⟩, hedge_mem.mpr hxedge⟩
    dsimp only [edgeOf]; rw [dite_eq_left hex]; exact hex.choose_spec
  have hedgeOf_inj : Set.InjOn edgeOf T := fun x hx y hy heq ↦ by
    let e := edgeOf x
    have hy_mem : y ∈ edgeFin e := by dsimp only [e]; rw [heq]; exact hedgeOf_spec y hy
    obtain ⟨_, _, huniq⟩ := existsUnique_inter_edgeInterior hH e.2.ne
    exact (huniq x ⟨hT_H x hx, hedge_mem.mp (hedgeOf_spec x hx)⟩).trans
      (huniq y ⟨hT_H y hy, hedge_mem.mp hy_mem⟩).symm
  let ET := T.image edgeOf
  have hET_card : ET.card = n + 1 := (Finset.card_image_of_injOn hedgeOf_inj).trans hT_card
  let xOf : {e : SimplexEdge n // e ∈ ET} → PG n F := fun e ↦ (Finset.mem_image.mp e.2).choose
  have hxOf_in : ∀ e : {e : SimplexEdge n // e ∈ ET}, xOf e ∈ edgeFin e.1 := fun e ↦ by
    have hspec := (Finset.mem_image.mp e.2).choose_spec
    have h := hedgeOf_spec (xOf e) hspec.1; rwa [show edgeOf (xOf e) = e.1 from hspec.2] at h
  have hsub_iff : ∀ R : Choice, T ⊆ (Finset.univ.biUnion fun e ↦ (R e).1) ↔
      ∀ e : {e : SimplexEdge n // e ∈ ET}, xOf e ∈ (R e.1).1 := fun R ↦ by
    refine ⟨fun hsub e ↦ ?_, fun hmem x hxT ↦ ?_⟩
    · obtain ⟨e', _, hxe'⟩ := Finset.mem_biUnion.mp (hsub (Finset.mem_image.mp e.2).choose_spec.1)
      have heq : e' = e.1 := by
        by_contra hne; exact Finset.disjoint_left.mp (hedge_disj hne)
          ((Finset.mem_powersetCard.mp (R e').2).1 hxe') (hxOf_in e)
      exact heq ▸ hxe'
    · have heET : edgeOf x ∈ ET := Finset.mem_image_of_mem edgeOf hxT
      have hspec := (Finset.mem_image.mp heET).choose_spec
      rw [hedgeOf_inj hxT hspec.1 hspec.2.symm]
      exact Finset.mem_biUnion.mpr ⟨edgeOf x, Finset.mem_univ _, hmem ⟨edgeOf x, heET⟩⟩
  let RHS1 := (e : {e : SimplexEdge n // e ∈ ET}) →
    {A : ((edgeFin e.1).powersetCard k : Finset (Finset (PG n F))) // xOf e ∈ A.1}
  let RHS2 := (e : {e : SimplexEdge n // e ∉ ET}) →
    {A : Finset (PG n F) // A ∈ (edgeFin e.1).powersetCard k}
  have eProd : {R : Choice // T ⊆ Finset.univ.biUnion fun e ↦ (R e).1} ≃ RHS1 × RHS2 :=
    { toFun := fun ⟨R, hR⟩ ↦ (fun e ↦ ⟨R e.1, (hsub_iff R).mp hR e⟩, fun e ↦ R e.1)
      invFun := fun ⟨f1, f2⟩ ↦
        ⟨fun e ↦ if he : e ∈ ET then (f1 ⟨e, he⟩).1 else f2 ⟨e, he⟩,
          (hsub_iff _).mpr fun e ↦ by dsimp only; rw [dite_eq_left e.2]; exact (f1 e).2⟩
      left_inv := fun ⟨R, _⟩ ↦ Subtype.ext (funext fun e ↦ by by_cases he : e ∈ ET <;> simp [he])
      right_inv := fun ⟨f1, f2⟩ ↦ Prod.ext (funext fun e ↦ Subtype.ext (by
        dsimp only; rw [dite_eq_left e.2])) (funext fun e ↦ by
        dsimp only; have he : ¬ e.1 ∈ ET := e.2; simp [he]) }
  rw [← Fintype.card_subtype, Fintype.card_congr eProd, Fintype.card_prod,
    show Fintype.card RHS1 = ((q - 2).choose (k - 1)) ^ (n + 1) by
      rw [Fintype.card_pi]; simp_rw [show ∀ e : {e : SimplexEdge n // e ∈ ET}, Fintype.card
          {A : ((edgeFin e.1).powersetCard k : Finset (Finset (PG n F))) // xOf e ∈ A.1} =
            (q - 2).choose (k - 1) from fun e ↦ by
          rw [card_powersetCard_mem_eq (edgeFin e.1) (hxOf_in e) hk_pos, hedge_card e.1,
            show q - 1 - 1 = q - 2 by omega],
        Finset.prod_const, Finset.card_univ, Fintype.card_coe, hET_card],
    show Fintype.card RHS2 = ((q - 1).choose k) ^ (m - (n + 1)) by
      rw [Fintype.card_pi]; simp_rw [show ∀ e : {e : SimplexEdge n // e ∉ ET},
          Fintype.card {A : Finset (PG n F) // A ∈ (edgeFin e.1).powersetCard k} =
            (q - 1).choose k from fun e ↦ by
          rw [Fintype.card_coe, Finset.card_powersetCard, hedge_card e.1],
        Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
        Fintype.card_coe, card_simplexEdge, hET_card]; rfl]

/-- Probabilistic existence of balanced quasi-arcs (natural-number ceiling form): for every
finite field $F$ of order $q$, $n \ge 2$, and every integer $1 \le a \le \lceil k / 2 \rceil$
(where $k = \mathrm{probabilisticEdgeSampleSize}(n, q)$), $\mathrm{PG}(n, F)$ contains a
balanced quasi-arc of parameter $a$. -/
theorem exists_isBalancedQuasiArc_of_le_probabilisticBound {n a : ℕ} {F : Type*} [Field F]
    [Fintype F] (hn : 2 ≤ n) (ha1 : 1 ≤ a)
    (hak : a ≤ (probabilisticEdgeSampleSize n (Fintype.card F) + 1) / 2) :
    ∃ S : Set (PG n F), IsBalancedQuasiArc (fundamentalPoint n F) a S := by
  classical
  have : Finite (PG n F) := finite_pg n F
  let q := Fintype.card F; let k := probabilisticEdgeSampleSize n q
  let m := (n + 1).choose 2; let M := m.choose (n + 1)
  have hM1 : 1 ≤ M := choose_choose_pos hn
  have hak' : a ≤ (k + 1) / 2 := hak
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq] at hak'; omega
  have hkn_le : 2 * M * k ^ n ≤ q - 1 := two_mul_choose_mul_sample_pow_le hn
  have hk_le_q : k ≤ q - 1 := (Nat.le_self_pow (by omega) k).trans
    (Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega)) hkn_le)
  let edgeFin : SimplexEdge n → Finset (PG n F) := fun e ↦
    (Set.toFinite (edgeInterior (fundamentalPoint n F) e.1.1 e.1.2)).toFinset
  have hedge_card : ∀ e : SimplexEdge n, (edgeFin e).card = q - 1 := fun e ↦ by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact ncard_edgeInterior (independent_fundamentalPoint n F) e.2.ne
  have hedge_disj : ∀ {e₁ e₂ : SimplexEdge n}, e₁ ≠ e₂ → Disjoint (edgeFin e₁) (edgeFin e₂) :=
    fun {e₁ e₂} hne ↦ Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      rw [Set.Finite.mem_toFinset] at hx1 hx2
      exact Set.disjoint_left.mp (disjoint_edgeInterior_of_ne (independent_fundamentalPoint n F)
        e₁.2.ne e₂.2.ne (simplexEdge_pair_ne hne)) hx1 hx2
  let Choice := (e : SimplexEdge n) → {A : Finset (PG n F) // A ∈ (edgeFin e).powersetCard k}
  let unionR : Choice → Finset (PG n F) := fun R ↦ Finset.univ.biUnion fun e ↦ (R e).1
  let BadFin := (Set.toFinite (badEdgeSubsets n F)).toFinset
  let badCount : Choice → ℕ := fun R ↦ (BadFin.filter (fun T ↦ T ⊆ unionR R)).card
  have hchoice_card : Fintype.card Choice = ((q - 1).choose k) ^ m := by
    rw [Fintype.card_pi]; simp_rw [show ∀ e : SimplexEdge n, Fintype.card
        {A : Finset (PG n F) // A ∈ (edgeFin e).powersetCard k} = (q - 1).choose k from fun e ↦ by
      rw [Fintype.card_coe, Finset.card_powersetCard, hedge_card e],
      Finset.prod_const, Finset.card_univ, card_simplexEdge]; rfl
  have hchoice_pos : 0 < Fintype.card Choice := by
    rw [hchoice_card]; exact pow_pos (Nat.choose_pos hk_le_q) _
  have hBadFin_card : BadFin.card ≤ (q - 1) ^ n * M := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]; exact ncard_badEdgeSubsets_le n F
  have hsum_eq : (∑ R : Choice, badCount R) =
      BadFin.card * ((q - 2).choose (k - 1)) ^ (n + 1) * ((q - 1).choose k) ^ (m - (n + 1)) := by
    rw [show (∑ R : Choice, badCount R) =
        ∑ T ∈ BadFin, (Finset.univ.filter (fun R : Choice ↦ T ⊆ unionR R)).card by
      simp only [badCount, Finset.card_filter]; exact Finset.sum_comm,
      Finset.sum_congr rfl fun T hT ↦ card_badEdgeSubset_fiber hn hk_pos edgeFin
        (fun {_ _} ↦ Set.Finite.mem_toFinset _) hedge_card hedge_disj
        ((Set.Finite.mem_toFinset _).mp hT), Finset.sum_const, smul_eq_mul, mul_assoc]
  have hchoose_rel : (q - 1) * (q - 2).choose (k - 1) = k * (q - 1).choose k := by
    have h := Nat.add_one_mul_choose_eq (q - 2) (k - 1)
    rw [show q - 2 + 1 = q - 1 by have := Fintype.one_lt_card (α := F); omega,
      show k - 1 + 1 = k by omega, Nat.mul_comm _ k] at h; exact h
  have hmul_sum : 2 * (q - 1) ^ (n + 1) * (∑ R : Choice, badCount R) ≤
      (q - 1) ^ (n + 1) * k * Fintype.card Choice := calc
    2 * (q - 1) ^ (n + 1) * (∑ R : Choice, badCount R)
      = 2 * BadFin.card * ((q - 1) * (q - 2).choose (k - 1)) ^ (n + 1) *
          ((q - 1).choose k) ^ (m - (n + 1)) := by rw [hsum_eq, mul_pow]; ring
    _ = 2 * BadFin.card * k ^ (n + 1) * Fintype.card Choice := by
          rw [hchoose_rel, mul_pow, hchoice_card, show ((q - 1).choose k) ^ m =
            ((q - 1).choose k) ^ (n + 1) * ((q - 1).choose k) ^ (m - (n + 1)) by
            rw [← pow_add, Nat.add_sub_of_le (add_one_le_choose_two hn)]]; ring
    _ ≤ 2 * ((q - 1) ^ n * M) * k ^ (n + 1) * Fintype.card Choice := by gcongr
    _ = (q - 1) ^ n * (2 * M * k ^ n) * k * Fintype.card Choice := by rw [pow_succ]; ring
    _ ≤ (q - 1) ^ n * (q - 1) * k * Fintype.card Choice := by gcongr
    _ = (q - 1) ^ (n + 1) * k * Fintype.card Choice := by rw [pow_succ]
  have hq_gt : 1 < q := Fintype.one_lt_card
  have hsum_le : 2 * ∑ R : Choice, badCount R ≤ k * Fintype.card Choice :=
    Nat.le_of_mul_le_mul_left (by linarith [hmul_sum]) (pow_pos (by omega) _)
  obtain ⟨R, hR_bad⟩ : ∃ R : Choice, badCount R ≤ k / 2 := by
    by_contra hnone; push Not at hnone
    have h1 : k * Fintype.card Choice < ∑ _R : Choice, (k + 1) := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm]; nlinarith [hchoice_pos]
    have h2 : ∑ _R : Choice, (k + 1) ≤ 2 * ∑ R : Choice, badCount R := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun R _ ↦ by have hR := hnone R; omega
    omega
  let BadR := BadFin.filter (fun T ↦ T ⊆ unionR R)
  have hBadR_ne : ∀ T ∈ BadR, T.Nonempty := fun T hT ↦ Finset.card_pos.mp <| by
    have hT' := ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hT).1).1; omega
  let delPt : Finset (PG n F) → PG n F := fun T ↦
    if hT : T.Nonempty then hT.choose else fundamentalPoint n F 0
  have hdelPt_mem : ∀ T ∈ BadR, delPt T ∈ T := fun T hT ↦ by
    dsimp only [delPt]; rw [dite_eq_left (hBadR_ne T hT)]; exact (hBadR_ne T hT).choose_spec
  let D := BadR.image delPt; have hD_card : D.card ≤ k / 2 := Finset.card_image_le.trans hR_bad
  have htrim : ∀ e : SimplexEdge n, ∃ A : Finset (PG n F),
      A ⊆ (R e).1 \ D ∧ A.card = a := fun e ↦ Finset.exists_subset_card_eq <| by
    have hRe_card : (R e).1.card = k := (Finset.mem_powersetCard.mp (R e).2).2
    have := Finset.card_sdiff_add_card_inter (R e).1 D
    have hinter : ((R e).1 ∩ D).card ≤ D.card := Finset.card_le_card Finset.inter_subset_right
    omega
  choose A_trim hA_sub hA_card using htrim
  let S' : Set (PG n F) := ⋃ e : SimplexEdge n, (A_trim e : Set (PG n F))
  let S : Set (PG n F) := S' ∪ Set.range (fundamentalPoint n F)
  have hS'_sub_V : S' ⊆ allEdgeInteriors n F := fun x hx ↦ by
    obtain ⟨e, hxe⟩ := by simpa only [S', Set.mem_iUnion, Finset.mem_coe] using hx
    exact mem_allEdgeInteriors_iff.mpr ⟨e.1.1, e.1.2, e.2, (Set.Finite.mem_toFinset _).mp
      ((Finset.mem_powersetCard.mp (R e).2).1 (Finset.sdiff_subset (hA_sub e hxe)))⟩
  have hS'_wa : IsWeakArc (fundamentalPoint n F) S' := by
    rw [isWeakArc_iff]; intro H hH
    have hfin : ((H : Set (PG n F)) ∩ S').Finite := Set.toFinite _
    refine ⟨hfin, ?_⟩
    by_contra hgt
    have hcard_gt : n + 1 ≤ hfin.toFinset.card := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      change ¬ Set.ncard ((H : Set (PG n F)) ∩ S') ≤ Fintype.card (Fin (n + 1)) - 1 at hgt
      simp only [Fintype.card_fin] at hgt; omega
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hcard_gt
    have hT_inter : ∀ x ∈ T, x ∈ H ∧ x ∈ S' := fun x hx ↦
      (Set.Finite.mem_toFinset hfin).mp (hT_sub hx)
    have hT_BadR : T ∈ BadR := Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr <|
      mem_badEdgeSubsets_iff.mpr ⟨hT_card,
        fun x hx ↦ hS'_sub_V (hT_inter x (Finset.mem_coe.mp hx)).2,
        H, hH, fun x hx ↦ (hT_inter x hx).1⟩, fun x hx ↦ by
      obtain ⟨e, hxe⟩ := by
        simpa only [S', Set.mem_iUnion, Finset.mem_coe] using (hT_inter x hx).2
      exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, Finset.sdiff_subset (hA_sub e hxe)⟩⟩
    obtain ⟨e, hdel_e⟩ := by
      simpa only [S', Set.mem_iUnion, Finset.mem_coe] using
        (hT_inter (delPt T) (hdelPt_mem T hT_BadR)).2
    exact (Finset.mem_sdiff.mp (hA_sub e hdel_e)).2 (Finset.mem_image_of_mem delPt hT_BadR)
  refine ⟨S, isWeakArc_union_range_iff.mpr hS'_wa, fun i ↦ Or.inr ⟨i, rfl⟩,
    fun x hx ↦ ?_, fun i j hij ↦ ⟨Set.toFinite _, ?_⟩⟩
  · rcases hx with hxS' | ⟨i, rfl⟩
    · exact (hS'_sub_V hxS').1
    · let j : Fin (n + 1) := if i = 0 then ⟨1, by omega⟩ else 0
      exact mem_simplexEdges_iff.mpr ⟨i, j, by by_cases hi : i = 0 <;> simp [j, hi, Fin.ext_iff],
        Projectivization.mem_joinLine_left _ _⟩
  · have hinter_edge : ∀ i' j' : Fin (n + 1), i' < j' →
        Set.ncard (S ∩ edgeInterior (fundamentalPoint n F) i' j') = a := fun i' j' hij' ↦ by
      let e₀ : SimplexEdge n := ⟨(i', j'), hij'⟩
      rw [show S ∩ edgeInterior (fundamentalPoint n F) i' j' = (A_trim e₀ : Set (PG n F)) from by
          ext x; simp only [S, S', Set.mem_inter_iff, Set.mem_union, Set.mem_iUnion, Set.mem_range,
            Finset.mem_coe]; constructor
          · rintro ⟨(⟨e, hxe⟩ | ⟨k, rfl⟩), hxedge⟩
            · have he_eq : e = e₀ := by
                by_contra hne; exact Finset.disjoint_left.mp (hedge_disj hne)
                  ((Finset.mem_powersetCard.mp (R e).2).1 (Finset.sdiff_subset (hA_sub e hxe)))
                  ((Set.Finite.mem_toFinset _).mpr hxedge)
              exact he_eq ▸ hxe
            · exact absurd hxedge (Set.disjoint_right.mp
                (disjoint_edgeInterior_range (independent_fundamentalPoint n F)) ⟨k, rfl⟩)
          · intro hxe₀; exact ⟨Or.inl ⟨e₀, hxe₀⟩, (Set.Finite.mem_toFinset _).mp
              ((Finset.mem_powersetCard.mp (R e₀).2).1 (Finset.sdiff_subset (hA_sub e₀ hxe₀)))⟩,
        Set.ncard_coe_finset, hA_card e₀]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hinter_edge i j hlt
    · rw [edgeInterior_comm]; exact hinter_edge j i hgt

/-- Probabilistic existence of balanced quasi-arcs (explicit `Int.ceil` form matching
$1 \le a \le \lceil k / 2 \rceil$): for every finite field $F$ of order $q$, $n \ge 2$, and
$1 \le a$ with $a \le \lceil k / 2 \rceil$ (where $k = \mathrm{probabilisticEdgeSampleSize}(n, q)$),
$\mathrm{PG}(n, F)$ contains a balanced quasi-arc of parameter $a$. -/
theorem exists_isBalancedQuasiArc_of_le_ceil_probabilisticBound {n a : ℕ} {F : Type*} [Field F]
    [Fintype F] (hn : 2 ≤ n) (ha1 : 1 ≤ a)
    (hak : (a : ℤ) ≤ ⌈(probabilisticEdgeSampleSize n (Fintype.card F) : ℝ) / 2⌉) :
    ∃ S : Set (PG n F), IsBalancedQuasiArc (fundamentalPoint n F) a S := by
  rw [ceil_half_eq_nat_div] at hak
  exact exists_isBalancedQuasiArc_of_le_probabilisticBound hn ha1 (Int.ofNat_le.mp hak)

/-- Non-vacuity of the probabilistic parameter range: whenever $n \ge 2$ and
$2 \binom{\binom{n+1}{2}}{n+1} \le |F| - 1$, we have
$1 \le \lceil \mathrm{probabilisticEdgeSampleSize}(n, |F|) / 2 \rceil$, so the hypothesis range
$1 \le a \le \lceil k / 2 \rceil$ is genuinely nonempty. -/
theorem one_le_probabilisticEdgeSampleSize_half {n : ℕ} {F : Type*} [Fintype F]
    (hn : 2 ≤ n) (hq : 2 * ((n + 1).choose 2).choose (n + 1) ≤ Fintype.card F - 1) :
    1 ≤ (probabilisticEdgeSampleSize n (Fintype.card F) + 1) / 2 := by
  let M : ℕ := ((n + 1).choose 2).choose (n + 1); have hM1 : 1 ≤ M := choose_choose_pos hn
  have hM_pos : (0 : ℝ) < (2 * M : ℝ) := by exact_mod_cast (by omega : 0 < 2 * M)
  have hq_nn : (0 : ℝ) ≤ ((Fintype.card F - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hk1 : 1 ≤ probabilisticEdgeSampleSize n (Fintype.card F) := by
    rw [probabilisticEdgeSampleSize_def, Nat.one_le_floor_iff,
      show 2 * probabilisticConst n * ((Fintype.card F - 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)) =
          (((Fintype.card F - 1 : ℕ) : ℝ) / (2 * (M : ℝ))) ^ (1 / (n : ℝ)) by
        rw [probabilisticConst_def]
        change 2 * ((1 / 2 : ℝ) * (2 * (M : ℝ)) ^ (-(1 / (n : ℝ)))) * _ = _
        rw [show ((Fintype.card F - 1 : ℕ) : ℝ) / (2 * (M : ℝ)) =
            ((Fintype.card F - 1 : ℕ) : ℝ) * (2 * (M : ℝ))⁻¹ from div_eq_mul_inv _ _,
          Real.mul_rpow hq_nn (inv_nonneg.mpr hM_pos.le),
          ← Real.rpow_neg_one (2 * (M : ℝ)), ← Real.rpow_mul hM_pos.le,
          show (-1 : ℝ) * (1 / (n : ℝ)) = -(1 / (n : ℝ)) by ring]; ring]
    exact Real.one_le_rpow (by rw [le_div_iff₀ hM_pos, one_mul]; exact_mod_cast hq) (by positivity)
  omega

/-- Concrete non-vacuity corollary: in $\mathrm{PG}(n, F)$ with $n \ge 2$ and
$|F| - 1 \ge 2 \binom{\binom{n+1}{2}}{n+1}$ (for example $n = 2$ over $\mathbb{F}_3$), a balanced
quasi-arc of parameter $1$ exists. -/
theorem exists_isBalancedQuasiArc_one_of_le {n : ℕ} {F : Type*} [Field F] [Fintype F]
    (hn : 2 ≤ n) (hq : 2 * ((n + 1).choose 2).choose (n + 1) ≤ Fintype.card F - 1) :
    ∃ S : Set (PG n F), IsBalancedQuasiArc (fundamentalPoint n F) 1 S :=
  exists_isBalancedQuasiArc_of_le_probabilisticBound hn le_rfl
    (one_le_probabilisticEdgeSampleSize_half hn hq)

end ProbabilisticQuasiArcs

end Papers.arxiv_2608_19550
