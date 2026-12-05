module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Mantovanelli, "Prime-Exponent
   Transition Geometry and Divisor Barriers Between Consecutive Highly Composite Numbers",
   arXiv:2608.17045, https://arxiv.org/abs/2608.17045. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2608_17045.Basic

import Mathlib.Data.Fin.VecNotation
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith

/-!
# Prime Layers, Superior-Threshold Spectrum, and Release Scheduling

This module formalizes the prime-layer decomposition, superior-threshold spectrum, prefix resource
identities, adjacent insertion-before-deletion exchange theorem, adjacent insertion-eager normal
form, and deterministic slope–release greedy scheduler `(G1)–(G2)` with its nonrecord
counterexample from Marco Mantovanelli, *Prime-Exponent Transition Geometry and Divisor Barriers
Between Consecutive Highly Composite Numbers* (`arXiv:2608.17045`), under standard Lean axioms.
(The generic discrete resource-balancing counterexample of Appendix D is formalized separately in
`Papers.arxiv_2608_17045.GenericScheduling`.)

## Main declarations

- `layerWeight`, `layerEntropy`, `layerSlope`, `primeLayers`, `log_eq_sum_primeLayers_layerWeight`,
  `log_card_divisors_eq_sum_primeLayers_layerEntropy`, `traversedSignedLayers`, `deletedLayers`,
  `insertedLayers`, `IsExponentGeodesic.layer_decomposition`.
- `superiorObjective`, `superiorProfileExp`, `superiorProfileExp_eq_floor_of_ne`,
  `existsUnique_maximizer_superiorObjective`, `superiorObjective_mul_prime_eq_of_tie`.
- `pathStepSign`, `pathStepPrime`, `pathStepLayer`, `pathStepLayerIndex`,
  `IsExponentGeodesic.log_getElem_div_eq_sum`,
  `IsExponentGeodesic.log_card_divisors_getElem_div_eq_sum`,
  `isAdmissibleGeodesic_iff_prefix_sum_le`, `IsAdmissibleGeodesic.exchange_del_ins`,
  `IsInsertionEager`, `delInsInversions`, `exists_isInsertionEager_optimalGeodesicCap`.
- `greedyFeasibleInsertions`, `greedyAvailableDeletions`, `greedyInsGe`, `selectGreedyIns`,
  `greedyStep`, `greedyGeodesic`, `isAdmissibleGeodesic_greedyGeodesic`,
  `greedy_counterexample`.

## Source correspondence

Section 7 of
`hcn_transition_geometry.tex`: `\label{eq:layer-data}`, and `\label{prop:greedy-counterexample}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_17045

/-! ### The Exact Prime-Layer Spectrum and Layer Decomposition -/

/-- Logarithmic size weight $w_{p, j} = \log p$ of a prime layer `(p, j)`. -/
noncomputable def layerWeight (p : ℕ) : ℝ := Real.log (p : ℝ)
theorem layerWeight_def (p : ℕ) : layerWeight p = Real.log (p : ℝ) := rfl
@[simp, grind =] theorem layerWeight_one : layerWeight 1 = 0 := by simp [layerWeight_def]
theorem layerWeight_pos {p : ℕ} (hp : p.Prime) : 0 < layerWeight p :=
  Real.log_pos (by exact_mod_cast hp.one_lt)
theorem layerWeight_lt_layerWeight {p q : ℕ} (hp : 0 < p) (hpq : p < q) :
    layerWeight p < layerWeight q := Real.log_lt_log (by positivity) (by exact_mod_cast hpq)

/-- Logarithmic divisor-entropy increment $s_{p, j} = \log \frac{j + 1}{j}$ at height `j`. -/
noncomputable def layerEntropy (j : ℕ) : ℝ := Real.log (((j : ℝ) + 1) / (j : ℝ))
theorem layerEntropy_def (j : ℕ) : layerEntropy j = Real.log (((j : ℝ) + 1) / (j : ℝ)) := rfl

theorem layerEntropy_pos {j : ℕ} (hj : 1 ≤ j) : 0 < layerEntropy j := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  exact Real.log_pos ((one_lt_div hj_pos).mpr (by linarith))

theorem layerEntropy_lt_layerEntropy {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) :
    layerEntropy j < layerEntropy i := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hij_cast : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  refine Real.log_lt_log (by positivity) ?_
  rw [add_div, add_div, div_self hj_pos.ne', div_self hi_pos.ne']
  linarith [one_div_lt_one_div_of_lt hi_pos hij_cast]

theorem layerEntropy_strictAntiOn : StrictAntiOn layerEntropy (Set.Ici 1) :=
  fun _ hi _ _ hij ↦ layerEntropy_lt_layerEntropy hi hij

/-- Telescoping sum $\sum_{j=1}^a \log \frac{j + 1}{j} = \log(a + 1)$ along a prime stack. -/
theorem sum_Icc_layerEntropy (a : ℕ) :
    ∑ j ∈ Finset.Icc 1 a, layerEntropy j = Real.log ((a : ℝ) + 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ a + 1), ih, layerEntropy_def]
    have ha1 : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have ha2 : (0 : ℝ) < (a : ℝ) + 1 + 1 := by positivity
    push_cast; rw [← Real.log_mul ha1.ne' (div_pos ha2 ha1).ne', mul_div_cancel₀ _ ha1.ne']

/-- Local entropy-to-weight slope $\rho_{p, j} = s_{p, j} / w_{p, j}$ of prime layer `(p, j)`. -/
noncomputable def layerSlope (p j : ℕ) : ℝ := layerEntropy j / layerWeight p
theorem layerSlope_def (p j : ℕ) : layerSlope p j = layerEntropy j / layerWeight p := rfl
theorem layerSlope_pos {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) : 0 < layerSlope p j :=
  div_pos (layerEntropy_pos hj) (layerWeight_pos hp)
theorem layerSlope_lt_layerSlope {p i j : ℕ} (hp : p.Prime) (hi : 1 ≤ i) (hij : i < j) :
    layerSlope p j < layerSlope p i :=
  div_lt_div_of_pos_right (layerEntropy_lt_layerEntropy hi hij) (layerWeight_pos hp)
theorem layerSlope_strictAntiOn {p : ℕ} (hp : p.Prime) :
    StrictAntiOn (layerSlope p) (Set.Ici 1) :=
  fun _ hi _ _ hij ↦ layerSlope_lt_layerSlope hp hi hij
theorem layerSlope_lt_layerSlope_of_prime_lt {p q j : ℕ} (hp : p.Prime)
    (hpq : p < q) (hj : 1 ≤ j) : layerSlope q j < layerSlope p j :=
  div_lt_div_of_pos_left (layerEntropy_pos hj) (layerWeight_pos hp)
    (layerWeight_lt_layerWeight hp.pos hpq)

/-- Finite set $\Lambda(n) = \{(p, j) : p \text{ prime},\, 1 \le j \le v_p(n)\}$ of prime-exponent
layers of `n` (empty when `n = 0` or `n = 1`). -/
def primeLayers (n : ℕ) : Finset (ℕ × ℕ) :=
  n.primeFactors.biUnion fun p ↦
    (Finset.Icc 1 (n.factorization p)).map ⟨fun j ↦ (p, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
theorem primeLayers_def (n : ℕ) :
    primeLayers n = n.primeFactors.biUnion fun p ↦
      (Finset.Icc 1 (n.factorization p)).map ⟨fun j ↦ (p, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := rfl

@[simp, grind =] theorem mem_primeLayers_iff {n : ℕ} {x : ℕ × ℕ} :
    x ∈ primeLayers n ↔ n ≠ 0 ∧ x.1.Prime ∧ 1 ≤ x.2 ∧ x.2 ≤ n.factorization x.1 := by
  rcases x with ⟨p, j⟩
  simp only [primeLayers_def, Finset.mem_biUnion, Finset.mem_map, Finset.mem_Icc]
  refine ⟨fun ⟨q, hq, k, ⟨hk1, hk2⟩, heq⟩ ↦ ?_, fun ⟨_, _, hj1, hj2⟩ ↦ ?_⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨(Nat.mem_primeFactors.mp hq).2.2, Nat.prime_of_mem_primeFactors hq, hk1, hk2⟩
  · refine ⟨p, ?_, j, ⟨hj1, hj2⟩, rfl⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega

@[simp, grind =] theorem primeLayers_zero : primeLayers 0 = ∅ := by simp [primeLayers_def]
@[simp, grind =] theorem primeLayers_one : primeLayers 1 = ∅ := by simp [primeLayers_def]

theorem primeLayers_gcd {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    primeLayers (Nat.gcd m n) = primeLayers m ∩ primeLayers n := by
  ext ⟨p, j⟩
  rw [mem_primeLayers_iff, Finset.mem_inter, mem_primeLayers_iff, mem_primeLayers_iff,
    and_iff_right (Nat.gcd_ne_zero_left hm), and_iff_right hm, and_iff_right hn]
  dsimp; rw [Nat.factorization_gcd hm hn, Finsupp.inf_apply, le_inf_iff]; tauto

theorem primeLayers_inj {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (heq : primeLayers m = primeLayers n) : m = n := by
  refine Nat.eq_of_factorization_eq hm hn fun p ↦ ?_
  by_cases hp : p.Prime
  · have hmem : ∀ j, 1 ≤ j → (j ≤ m.factorization p ↔ j ≤ n.factorization p) := fun j hj ↦ by
      simpa [hm, hn, hp, hj] using Finset.ext_iff.mp heq (p, j)
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := (hmem (n.factorization p) (by omega)).mpr le_rfl; omega
    · have := (hmem (m.factorization p) (by omega)).mp le_rfl; omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma primeLayers_disjoint (n : ℕ) :
    (n.primeFactors : Set ℕ).PairwiseDisjoint fun p ↦
      (Finset.Icc 1 (n.factorization p)).map ⟨fun j ↦ (p, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
  intro p _ q _ hpq; change Disjoint _ _; rw [Finset.disjoint_left]
  intro x hxp hxq; rw [Finset.mem_map] at hxp hxq
  obtain ⟨_, _, rfl⟩ := hxp; obtain ⟨_, _, h2⟩ := hxq; exact hpq (Prod.mk.inj h2).1.symm

/-- Exact logarithmic size decomposition $\log n = \sum_{(p, j) \in \Lambda(n)} w_{p, j}$. -/
theorem log_eq_sum_primeLayers_layerWeight {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) = ∑ x ∈ primeLayers n, layerWeight x.1 := by
  have hn0 : n ≠ 0 := by omega
  rw [primeLayers_def, Finset.sum_biUnion (primeLayers_disjoint n)]
  have hrhs : (∑ p ∈ n.primeFactors,
      ∑ x ∈ (Finset.Icc 1 (n.factorization p)).map
        ⟨fun j ↦ (p, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩, layerWeight x.1) =
      ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_map]; change (∑ _ ∈ Finset.Icc 1 (n.factorization p), Real.log (p : ℝ)) = _
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hn_prod : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
    Nat.prod_primeFactors_pow_factorization hn0
  rw [hrhs]; conv_lhs => rw [hn_prod, Nat.cast_prod]
  rw [Real.log_prod fun p hp ↦ by
    exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [Nat.cast_pow, Real.log_pow]

/-- Exact divisor-entropy decomposition $\log d(n) = \sum_{(p, j) \in \Lambda(n)} s_{p, j}$. -/
theorem log_card_divisors_eq_sum_primeLayers_layerEntropy {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n.divisors.card : ℝ) = ∑ x ∈ primeLayers n, layerEntropy x.2 := by
  have hn0 : n ≠ 0 := by omega
  rw [primeLayers_def, Finset.sum_biUnion (primeLayers_disjoint n)]
  have hrhs : (∑ p ∈ n.primeFactors,
      ∑ x ∈ (Finset.Icc 1 (n.factorization p)).map
        ⟨fun j ↦ (p, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩, layerEntropy x.2) =
      ∑ p ∈ n.primeFactors, Real.log ((n.factorization p : ℝ) + 1) :=
    Finset.sum_congr rfl fun p _ ↦ by rw [Finset.sum_map]; exact sum_Icc_layerEntropy _
  rw [hrhs, Nat.card_divisors hn0, Nat.cast_prod, Real.log_prod fun _ _ ↦ by positivity]
  exact Finset.sum_congr rfl fun p _ ↦ by push_cast; rfl

theorem card_primeLayers_sdiff_gcd_left {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (primeLayers m \ primeLayers (Nat.gcd m n)).card = deletionDist m n := by
  rw [primeLayers_gcd hm.ne' hn.ne', Finset.sdiff_inter_self_left]
  have hexp : primeLayers m \ primeLayers n = m.primeFactors.biUnion fun p ↦
      (Finset.Icc (n.factorization p + 1) (m.factorization p)).map
        ⟨fun j ↦ (p, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
    ext ⟨p, j⟩
    rw [Finset.mem_sdiff, mem_primeLayers_iff, mem_primeLayers_iff,
      and_iff_right hm.ne', and_iff_right hn.ne', Finset.mem_biUnion]; dsimp
    refine ⟨fun ⟨⟨hp, hj1, hj2⟩, hnot⟩ ↦ ?_, fun ⟨q, hq, hmem⟩ ↦ ?_⟩
    · have hgt : n.factorization p < j := by
        by_contra hle; exact hnot ⟨hp, hj1, Nat.le_of_not_lt hle⟩
      refine ⟨p, ?_, Finset.mem_map.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, hj2⟩, rfl⟩⟩
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
    · obtain ⟨k, hk, heq⟩ := Finset.mem_map.mp hmem; obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rw [Finset.mem_Icc] at hk
      exact ⟨⟨Nat.prime_of_mem_primeFactors hq, by omega, hk.2⟩, fun ⟨_, _, hle⟩ ↦ by omega⟩
  have hdisj : (m.primeFactors : Set ℕ).PairwiseDisjoint fun p ↦
      (Finset.Icc (n.factorization p + 1) (m.factorization p)).map
        ⟨fun j ↦ (p, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
    intro p _ q _ hpq; change Disjoint _ _; rw [Finset.disjoint_left]
    intro x hxp hxq; rw [Finset.mem_map] at hxp hxq
    obtain ⟨_, _, rfl⟩ := hxp; obtain ⟨_, _, h2⟩ := hxq; exact hpq (Prod.mk.inj h2).1.symm
  rw [hexp, Finset.card_biUnion hdisj, deletionDist_eq_sum_primeFactors]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [Finset.card_map, Nat.card_Icc]; omega

theorem card_primeLayers_sdiff_gcd_right {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (primeLayers n \ primeLayers (Nat.gcd m n)).card = insertionDist m n := by
  rw [Nat.gcd_comm, card_primeLayers_sdiff_gcd_left hn hm, insertionDist_eq_deletionDist_swap]

/-! ### Signed Step Data Along Exponent-Lattice Geodesics -/

/-- Sign $\varepsilon \in \{1, -1, 0\}$ of a directed step `(u, v)`. -/
def stepSign (u v : ℕ) : ℤ := if u < v then 1 else if v < u then -1 else 0
theorem stepSign_def (u v : ℕ) : stepSign u v = if u < v then 1 else if v < u then -1 else 0 := rfl

/-- Prime coordinate $p$ modified by an elementary step `(u, v)`. -/
def stepPrime (u v : ℕ) : ℕ := if u < v then v / u else u / v
theorem stepPrime_def (u v : ℕ) : stepPrime u v = if u < v then v / u else u / v := rfl

/-- Prime-exponent layer `(p, j)` traversed by an elementary step `(u, v)`. -/
def stepLayer (u v : ℕ) : ℕ × ℕ :=
  if u < v then (v / u, v.factorization (v / u)) else (u / v, u.factorization (u / v))
theorem stepLayer_def (u v : ℕ) :
    stepLayer u v =
      if u < v then (v / u, v.factorization (v / u)) else (u / v, u.factorization (u / v)) := rfl
@[simp, grind =] theorem stepLayer_fst (u v : ℕ) : (stepLayer u v).1 = stepPrime u v := by
  simp only [stepLayer_def, stepPrime_def]; split_ifs <;> rfl

theorem IsPrimeStep.step_spec {u v : ℕ} (h : IsPrimeStep u v) :
    (stepPrime u v).Prime ∧ 1 ≤ (stepLayer u v).2 ∧
      ((u < v ∧ stepSign u v = 1 ∧ v = u * stepPrime u v ∧
          stepLayer u v = (stepPrime u v, v.factorization (stepPrime u v))) ∨
        (v < u ∧ stepSign u v = -1 ∧ u = v * stepPrime u v ∧
          stepLayer u v = (stepPrime u v, u.factorization (stepPrime u v)))) := by
  rw [isPrimeStep_iff] at h; rcases h with ⟨hu, hv, p, hp, rfl | rfl⟩
  · have hlt : u < u * p := lt_mul_of_one_lt_right hu hp.one_lt
    have hfac : (u * p).factorization p = u.factorization p + 1 := by
      rw [Nat.factorization_mul hu.ne' hp.ne_zero, hp.factorization]; simp
    simp [stepPrime_def, stepLayer_def, stepSign_def, hlt, Nat.mul_div_cancel_left p hu, hp, hfac]
  · have hlt : v < v * p := lt_mul_of_one_lt_right hv hp.one_lt
    have hfac : (v * p).factorization p = v.factorization p + 1 := by
      rw [Nat.factorization_mul hv.ne' hp.ne_zero, hp.factorization]; simp
    simp [stepPrime_def, stepLayer_def, stepSign_def, hlt, Nat.lt_asymm hlt,
      Nat.mul_div_cancel_left p hv, hp, hfac]

/-- Ordered list of signed layers `(ε_r, (p_r, j_r))` traversed along a vertex path `γ`. -/
def traversedSignedLayers : List ℕ → List (ℤ × (ℕ × ℕ))
  | [] => []
  | [_] => []
  | u :: v :: rest => (stepSign u v, stepLayer u v) :: traversedSignedLayers (v :: rest)
@[simp, grind =] theorem traversedSignedLayers_nil : traversedSignedLayers [] = [] := rfl
@[simp, grind =] theorem traversedSignedLayers_singleton (z : ℕ) :
    traversedSignedLayers [z] = [] := rfl
@[simp, grind =] theorem traversedSignedLayers_cons_cons (u v : ℕ) (rest : List ℕ) :
    traversedSignedLayers (u :: v :: rest) =
      (stepSign u v, stepLayer u v) :: traversedSignedLayers (v :: rest) := rfl
theorem length_traversedSignedLayers (γ : List ℕ) :
    (traversedSignedLayers γ).length = γ.length - 1 := by
  induction γ with | nil => rfl | cons u rest ih => cases rest with | nil => rfl | cons _ _ =>
    simp [ih]

/-- Ordered list of deleted prime layers `(p, u.factorization p)` along a vertex path `γ`. -/
def deletedLayers : List ℕ → List (ℕ × ℕ)
  | [] => []
  | [_] => []
  | u :: v :: rest =>
    if v < u then stepLayer u v :: deletedLayers (v :: rest) else deletedLayers (v :: rest)
@[simp, grind =] theorem deletedLayers_nil : deletedLayers [] = [] := rfl
@[simp, grind =] theorem deletedLayers_singleton (z : ℕ) : deletedLayers [z] = [] := rfl
@[simp, grind =] theorem deletedLayers_cons_cons (u v : ℕ) (rest : List ℕ) :
    deletedLayers (u :: v :: rest) =
      if v < u then stepLayer u v :: deletedLayers (v :: rest) else deletedLayers (v :: rest) := rfl

/-- Ordered list of inserted prime layers `(p, v.factorization p)` along a vertex path `γ`. -/
def insertedLayers : List ℕ → List (ℕ × ℕ)
  | [] => []
  | [_] => []
  | u :: v :: rest =>
    if u < v then stepLayer u v :: insertedLayers (v :: rest) else insertedLayers (v :: rest)
@[simp, grind =] theorem insertedLayers_nil : insertedLayers [] = [] := rfl
@[simp, grind =] theorem insertedLayers_singleton (z : ℕ) : insertedLayers [z] = [] := rfl
@[simp, grind =] theorem insertedLayers_cons_cons (u v : ℕ) (rest : List ℕ) :
    insertedLayers (u :: v :: rest) =
      if u < v then stepLayer u v :: insertedLayers (v :: rest)
      else insertedLayers (v :: rest) := rfl

theorem deletedLayers_eq_filterMap_traversedSignedLayers (γ : List ℕ) :
    deletedLayers γ =
      (traversedSignedLayers γ).filterMap (fun s ↦ if s.1 = -1 then some s.2 else none) := by
  induction γ with | nil => rfl | cons u rest ih => cases rest with | nil => rfl | cons v tl =>
    simp only [deletedLayers_cons_cons, traversedSignedLayers_cons_cons, List.filterMap_cons,
      stepSign_def, ih]; split_ifs <;> simp_all; omega

theorem insertedLayers_eq_filterMap_traversedSignedLayers (γ : List ℕ) :
    insertedLayers γ =
      (traversedSignedLayers γ).filterMap (fun s ↦ if s.1 = 1 then some s.2 else none) := by
  induction γ with | nil => rfl | cons u rest ih => cases rest with | nil => rfl | cons v tl =>
    simp only [insertedLayers_cons_cons, traversedSignedLayers_cons_cons, List.filterMap_cons,
      stepSign_def, ih]; split_ifs <;> simp_all

private lemma primeLayers_mul_prime {u p : ℕ} (hu : 0 < u) (hp : p.Prime) :
    (u * p).factorization p = u.factorization p + 1 ∧
      (p, u.factorization p + 1) ∉ primeLayers u ∧
      primeLayers (u * p) = insert (p, u.factorization p + 1) (primeLayers u) := by
  have hup_ne : u * p ≠ 0 := (mul_pos hu hp.pos).ne'
  have hfac_p : (u * p).factorization p = u.factorization p + 1 := by
    rw [Nat.factorization_mul hu.ne' hp.ne_zero, hp.factorization]; simp
  refine ⟨hfac_p, by simp [mem_primeLayers_iff], ?_⟩
  ext ⟨q, j⟩
  rw [mem_primeLayers_iff, Finset.mem_insert, mem_primeLayers_iff, Prod.mk.injEq,
    and_iff_right hup_ne, and_iff_right hu.ne']; dsimp
  by_cases hqp : q = p
  · subst hqp; rw [hfac_p]; refine ⟨fun ⟨_, hj1, hj2⟩ ↦ ?_, fun h ↦ ?_⟩
    · exact (eq_or_lt_of_le hj2).elim (fun h ↦ Or.inl ⟨rfl, h⟩) fun _ ↦ Or.inr ⟨hp, hj1, by omega⟩
    · rcases h with ⟨_, rfl⟩ | ⟨_, hj1, _⟩ <;> [exact ⟨hp, by omega, le_rfl⟩;
        exact ⟨hp, hj1, by omega⟩]
  · have hfac_q : (u * p).factorization q = u.factorization q := by
      rw [Nat.factorization_mul hu.ne' hp.ne_zero, hp.factorization]; simp [hqp]
    simp [hqp, hfac_q]

/-- Exact geodesic layer-traversal decomposition along any directed exponent-lattice geodesic `γ`
from `m` to `n`. -/
theorem IsExponentGeodesic.layer_decomposition {m n : ℕ} {γ : List ℕ}
    (hγ : IsExponentGeodesic m n γ) :
    (deletedLayers γ).Nodup ∧
      (deletedLayers γ).toFinset = primeLayers m \ primeLayers (Nat.gcd m n) ∧
      (deletedLayers γ).length = deletionDist m n ∧ (insertedLayers γ).Nodup ∧
      (insertedLayers γ).toFinset = primeLayers n \ primeLayers (Nat.gcd m n) ∧
      (insertedLayers γ).length = insertionDist m n := by
  have hsdiff_l {u : ℕ} (hu : 0 < u) (hn : 0 < n) :
      primeLayers u \ primeLayers (Nat.gcd u n) = primeLayers u \ primeLayers n := by
    rw [primeLayers_gcd hu.ne' hn.ne', Finset.sdiff_inter_self_left]
  have hsdiff_r {u : ℕ} (hu : 0 < u) (hn : 0 < n) :
      primeLayers n \ primeLayers (Nat.gcd u n) = primeLayers n \ primeLayers u := by
    rw [primeLayers_gcd hu.ne' hn.ne', Finset.sdiff_inter_self_right]
  have hmain : ∀ {u : ℕ} {l : List ℕ}, IsExponentGeodesic u n l →
      (deletedLayers l).Nodup ∧ (deletedLayers l).toFinset = primeLayers u \ primeLayers n ∧
        (insertedLayers l).Nodup ∧ (insertedLayers l).toFinset = primeLayers n \ primeLayers u := by
    intro u l; induction l generalizing u with
    | nil => intro hl; exact absurd rfl hl.ne_nil
    | cons a rest ih =>
      intro hl
      have hau : a = u := Option.some.inj (by simpa using hl.head?_eq); subst hau
      cases rest with
      | nil => obtain ⟨_, rfl, _⟩ := isExponentGeodesic_singleton_iff.mp hl; simp
      | cons v tl =>
        have hmo_ch := List.isChain_cons_cons.mp hl.isChain_monotone
        obtain ⟨hd_nd, hd_set, hi_nd, hi_set⟩ := ih (isExponentGeodesic_iff_chain_monotone.mpr
          ⟨hmo_ch.1.2.1, hl.pos_right, rfl, by simpa using hl.getLast?_eq, hmo_ch.2⟩)
        have hmo := hmo_ch.1; rw [isMonotoneStep_iff] at hmo
        rcases hmo with ⟨ha, hv, p, hp, ⟨rfl, hlt⟩ | ⟨rfl, hlt⟩⟩
        · obtain ⟨hfac_p, hx_not_a, hpl_mul⟩ := primeLayers_mul_prime ha hp
          have hah_lt : a < a * p := lt_mul_of_one_lt_right ha hp.one_lt
          have hnlt : ¬ a * p < a := Nat.lt_asymm hah_lt
          have hsl : stepLayer a (a * p) = (p, a.factorization p + 1) := by
            simp [stepLayer_def, hah_lt, Nat.mul_div_cancel_left p ha, hfac_p]
          have hx_mem_n : (p, a.factorization p + 1) ∈ primeLayers n := by
            simp only [mem_primeLayers_iff]; exact ⟨hl.pos_right.ne', hp, by omega, by omega⟩
          have hdel_eq : primeLayers (a * p) \ primeLayers n = primeLayers a \ primeLayers n := by
            rw [hpl_mul, Finset.insert_sdiff_of_mem _ hx_mem_n]
          have hins_eq : primeLayers n \ primeLayers a =
              insert (p, a.factorization p + 1) (primeLayers n \ primeLayers (a * p)) := by
            ext y; rw [hpl_mul, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_sdiff,
              Finset.mem_insert]
            by_cases hy : y = (p, a.factorization p + 1)
            · subst hy; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨hx_mem_n, hx_not_a⟩⟩
            · simp [hy]
          have hnot_mem_list : (p, a.factorization p + 1) ∉ insertedLayers (a * p :: tl) := by
            rw [← List.mem_toFinset, hi_set, hpl_mul]; simp
          simp only [deletedLayers_cons_cons, insertedLayers_cons_cons, hnlt, hah_lt, ↓reduceIte,
            hsl]
          exact ⟨hd_nd, hd_set.trans hdel_eq, List.nodup_cons.mpr ⟨hnot_mem_list, hi_nd⟩,
            by rw [List.toFinset_cons, hi_set, hins_eq]⟩
        · obtain ⟨hfac_p, hx_not_v, hpl_mul⟩ := primeLayers_mul_prime hv hp
          have hvp_lt : v < v * p := lt_mul_of_one_lt_right hv hp.one_lt
          have hnlt : ¬ v * p < v := Nat.lt_asymm hvp_lt
          have hsl : stepLayer (v * p) v = (p, v.factorization p + 1) := by
            simp [stepLayer_def, hnlt, Nat.mul_div_cancel_left p hv, hfac_p]
          have hx_not_n : (p, v.factorization p + 1) ∉ primeLayers n := by
            rw [hfac_p] at hlt; simp only [mem_primeLayers_iff]; omega
          have hins_eq : primeLayers n \ primeLayers v = primeLayers n \ primeLayers (v * p) := by
            ext y; rw [hpl_mul, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_insert]
            by_cases hy : y = (p, v.factorization p + 1) <;> [subst hy; skip] <;> simp_all
          have hdel_eq : primeLayers (v * p) \ primeLayers n =
              insert (p, v.factorization p + 1) (primeLayers v \ primeLayers n) := by
            rw [hpl_mul, Finset.insert_sdiff_of_notMem _ hx_not_n]
          have hnot_mem_list : (p, v.factorization p + 1) ∉ deletedLayers (v :: tl) := by
            rw [← List.mem_toFinset, hd_set]; simp [Finset.mem_sdiff, hx_not_v]
          simp only [deletedLayers_cons_cons, insertedLayers_cons_cons, hvp_lt, hnlt, ↓reduceIte,
            hsl]
          exact ⟨List.nodup_cons.mpr ⟨hnot_mem_list, hd_nd⟩,
            by rw [List.toFinset_cons, hd_set, hdel_eq], hi_nd, hi_set.trans hins_eq⟩
  obtain ⟨hd_nd, hd_set, hi_nd, hi_set⟩ := hmain hγ
  rw [← hsdiff_l hγ.pos_left hγ.pos_right] at hd_set
  rw [← hsdiff_r hγ.pos_left hγ.pos_right] at hi_set
  exact ⟨hd_nd, hd_set, by rw [← List.toFinset_card_of_nodup hd_nd, hd_set,
      card_primeLayers_sdiff_gcd_left hγ.pos_left hγ.pos_right], hi_nd, hi_set,
    by rw [← List.toFinset_card_of_nodup hi_nd, hi_set,
      card_primeLayers_sdiff_gcd_right hγ.pos_left hγ.pos_right]⟩

theorem IsExponentGeodesic.deletedLayers_nodup {m n : ℕ} {γ : List ℕ}
    (hγ : IsExponentGeodesic m n γ) : (deletedLayers γ).Nodup := hγ.layer_decomposition.1
theorem IsExponentGeodesic.deletedLayers_toFinset {m n : ℕ} {γ : List ℕ}
    (hγ : IsExponentGeodesic m n γ) :
    (deletedLayers γ).toFinset = primeLayers m \ primeLayers (Nat.gcd m n) :=
  hγ.layer_decomposition.2.1
theorem IsExponentGeodesic.deletedLayers_length {m n : ℕ} {γ : List ℕ}
    (hγ : IsExponentGeodesic m n γ) : (deletedLayers γ).length = deletionDist m n :=
  hγ.layer_decomposition.2.2.1
theorem IsExponentGeodesic.insertedLayers_nodup {m n : ℕ} {γ : List ℕ}
    (hγ : IsExponentGeodesic m n γ) : (insertedLayers γ).Nodup := hγ.layer_decomposition.2.2.2.1
theorem IsExponentGeodesic.insertedLayers_toFinset {m n : ℕ} {γ : List ℕ}
    (hγ : IsExponentGeodesic m n γ) :
    (insertedLayers γ).toFinset = primeLayers n \ primeLayers (Nat.gcd m n) :=
  hγ.layer_decomposition.2.2.2.2.1
theorem IsExponentGeodesic.insertedLayers_length {m n : ℕ} {γ : List ℕ}
    (hγ : IsExponentGeodesic m n γ) : (insertedLayers γ).length = insertionDist m n :=
  hγ.layer_decomposition.2.2.2.2.2
theorem IsExponentGeodesic.traversedSignedLayers_length {m n : ℕ} {γ : List ℕ}
    (hγ : IsExponentGeodesic m n γ) :
    (traversedSignedLayers γ).length = geodesicLength m n := by
  rw [length_traversedSignedLayers, hγ.length_eq, Nat.add_sub_cancel]

/-! ### Superior-Threshold Spectrum -/

/-- Superior highly composite objective functional $\Phi_\lambda(n) = \log d(n) - \lambda \log n$.
-/
noncomputable def superiorObjective (lam : ℝ) (n : ℕ) : ℝ :=
  Real.log (n.divisors.card : ℝ) - lam * Real.log (n : ℝ)
theorem superiorObjective_def (lam : ℝ) (n : ℕ) :
    superiorObjective lam n = Real.log (n.divisors.card : ℝ) - lam * Real.log (n : ℝ) := rfl
@[simp, grind =] theorem superiorObjective_one (lam : ℝ) : superiorObjective lam 1 = 0 := by
  simp [superiorObjective_def]
theorem superiorObjective_eq_sum_primeLayers {lam : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    superiorObjective lam n = ∑ x ∈ primeLayers n, (layerEntropy x.2 - lam * layerWeight x.1) := by
  rw [superiorObjective_def, log_card_divisors_eq_sum_primeLayers_layerEntropy hn,
    log_eq_sum_primeLayers_layerWeight hn, Finset.mul_sum, ← Finset.sum_sub_distrib]

private lemma exp_layerSlope_setup {lam : ℝ} {p j : ℕ} (hlam : 0 < lam) (hp : p.Prime)
    (hj : 1 ≤ j) :
    (0 : ℝ) < (j : ℝ) ∧ (0 : ℝ) < (p : ℝ) ^ lam - 1 ∧ 0 < layerWeight p ∧
      Real.exp (lam * layerWeight p) = (p : ℝ) ^ lam ∧
      Real.exp (layerEntropy j) = 1 + 1 / (j : ℝ) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  refine ⟨hj_pos, sub_pos.mpr (Real.one_lt_rpow hp1 hlam), layerWeight_pos hp, ?_, ?_⟩
  · rw [Real.rpow_def_of_pos hp_pos, layerWeight_def, mul_comm]
  · rw [layerEntropy_def, Real.exp_log (by positivity), add_div, div_self hj_pos.ne']

theorem lt_layerSlope_iff_lt_inv_rpow_sub_one {lam : ℝ} {p j : ℕ} (hlam : 0 < lam)
    (hp : p.Prime) (hj : 1 ≤ j) :
    lam < layerSlope p j ↔ (j : ℝ) < 1 / ((p : ℝ) ^ lam - 1) := by
  obtain ⟨hj_pos, hsub_pos, hw_pos, hexp_p, hexp_j⟩ := exp_layerSlope_setup hlam hp hj
  rw [layerSlope_def, lt_div_iff₀ hw_pos, ← Real.exp_lt_exp, hexp_p, hexp_j]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : ((p : ℝ) ^ lam - 1) * (j : ℝ) < 1 := (lt_div_iff₀ hj_pos).mp (by linarith)
    exact (lt_div_iff₀ hsub_pos).mpr (by linarith)
  · have h1 : (j : ℝ) * ((p : ℝ) ^ lam - 1) < 1 := (lt_div_iff₀ hsub_pos).mp h
    have h2 : (p : ℝ) ^ lam - 1 < 1 / (j : ℝ) := (lt_div_iff₀ hj_pos).mpr (by linarith)
    linarith

theorem layerSlope_eq_iff_eq_inv_rpow_sub_one {lam : ℝ} {p j : ℕ} (hlam : 0 < lam)
    (hp : p.Prime) (hj : 1 ≤ j) :
    layerSlope p j = lam ↔ (j : ℝ) = 1 / ((p : ℝ) ^ lam - 1) := by
  obtain ⟨hj_pos, hsub_pos, hw_pos, hexp_p, hexp_j⟩ := exp_layerSlope_setup hlam hp hj
  rw [layerSlope_def, div_eq_iff hw_pos.ne', ← Real.exp_injective.eq_iff, hexp_j, hexp_p]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h2 : 1 = ((p : ℝ) ^ lam - 1) * (j : ℝ) := (div_eq_iff hj_pos.ne').mp (by linarith)
    exact (eq_div_iff hsub_pos.ne').mpr (by linarith)
  · have h1 : (j : ℝ) * ((p : ℝ) ^ lam - 1) = 1 := (eq_div_iff hsub_pos.ne').mp h
    have h2 : 1 / (j : ℝ) = (p : ℝ) ^ lam - 1 := (div_eq_iff hj_pos.ne').mpr (by linarith)
    linarith

theorem finite_setOf_lt_layerSlope {lam : ℝ} {p : ℕ} (hlam : 0 < lam) (hp : p.Prime) :
    {j : ℕ | 1 ≤ j ∧ lam < layerSlope p j}.Finite :=
  (Finset.Icc 1 ⌊1 / ((p : ℝ) ^ lam - 1)⌋₊).finite_toSet.subset fun _ hj ↦
    Finset.mem_coe.mpr (Finset.mem_Icc.mpr
      ⟨hj.1, Nat.le_floor ((lt_layerSlope_iff_lt_inv_rpow_sub_one hlam hp hj.1).mp hj.2).le⟩)

/-- Superior exponent profile $a_p(\lambda) = \#\{j \ge 1 : \rho_{p, j} > \lambda\}$. -/
noncomputable def superiorProfileExp (lam : ℝ) (p : ℕ) : ℕ :=
  {j : ℕ | 1 ≤ j ∧ lam < layerSlope p j}.ncard
theorem superiorProfileExp_def (lam : ℝ) (p : ℕ) :
    superiorProfileExp lam p = {j : ℕ | 1 ≤ j ∧ lam < layerSlope p j}.ncard := rfl

/-- Away from a critical tie at prime `p`, $a_p(\lambda) = \lfloor 1 / (p^\lambda - 1) \rfloor$. -/
theorem superiorProfileExp_eq_floor_of_ne {lam : ℝ} {p : ℕ} (hlam : 0 < lam) (hp : p.Prime)
    (htie : ∀ j, 1 ≤ j → layerSlope p j ≠ lam) :
    superiorProfileExp lam p = ⌊1 / ((p : ℝ) ^ lam - 1)⌋₊ := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hsub_pos : (0 : ℝ) < (p : ℝ) ^ lam - 1 := sub_pos.mpr (Real.one_lt_rpow hp1 hlam)
  have hset : {j : ℕ | 1 ≤ j ∧ lam < layerSlope p j} =
      (Finset.Icc 1 ⌊1 / ((p : ℝ) ^ lam - 1)⌋₊ : Set ℕ) := by
    ext j; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc]
    refine ⟨fun ⟨hj1, hlt⟩ ↦ ⟨hj1, Nat.le_floor
      ((lt_layerSlope_iff_lt_inv_rpow_sub_one hlam hp hj1).mp hlt).le⟩, fun ⟨hj1, hj2⟩ ↦ ⟨hj1, ?_⟩⟩
    rw [lt_layerSlope_iff_lt_inv_rpow_sub_one hlam hp hj1]
    exact lt_of_le_of_ne ((Nat.le_floor_iff (by positivity)).mp hj2) fun heq ↦
      htie j hj1 ((layerSlope_eq_iff_eq_inv_rpow_sub_one hlam hp hj1).mpr heq)
  rw [superiorProfileExp_def, hset, Set.ncard_coe_finset, Nat.card_Icc]; omega

/-- Away from all critical ties, $\Phi_\lambda$ attains a strict global maximum over `n ≥ 1` at a
unique positive integer `N` with $v_p(N) = a_p(\lambda) = \lfloor 1 / (p^\lambda - 1) \rfloor$. -/
theorem existsUnique_maximizer_superiorObjective {lam : ℝ} (hlam : 0 < lam)
    (htie : ∀ p, p.Prime → ∀ j, 1 ≤ j → layerSlope p j ≠ lam) :
    ∃! N : ℕ, 1 ≤ N ∧ (∀ n, 1 ≤ n → n ≠ N → superiorObjective lam n < superiorObjective lam N) ∧
      ∀ p, p.Prime → N.factorization p = superiorProfileExp lam p ∧
        superiorProfileExp lam p = ⌊1 / ((p : ℝ) ^ lam - 1)⌋₊ := by
  set B := ⌊(2 : ℝ) ^ (1 / lam)⌋₊; set P := (Finset.Icc 1 B).filter Nat.Prime
  set N := ∏ p ∈ P, p ^ superiorProfileExp lam p
  have hN_pos : 0 < N := Finset.prod_pos fun p hp ↦
    pow_pos (Finset.mem_filter.mp hp).2.pos (superiorProfileExp lam p)
  have hbound : ∀ p, p.Prime → superiorProfileExp lam p ≠ 0 → p ≤ B := fun p hp hne ↦ by
    rw [superiorProfileExp_eq_floor_of_ne hlam hp (htie p hp)] at hne
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hsub_pos : (0 : ℝ) < (p : ℝ) ^ lam - 1 := sub_pos.mpr (Real.one_lt_rpow hp1 hlam)
    have hsub_le : (p : ℝ) ^ lam - 1 ≤ 1 :=
      (one_le_div hsub_pos).mp ((Nat.one_le_floor_iff _).mp (by omega))
    refine Nat.le_floor ?_
    calc (p : ℝ) = ((p : ℝ) ^ lam) ^ (1 / lam) := by
          rw [← Real.rpow_mul hp_pos.le, mul_one_div_cancel hlam.ne', Real.rpow_one]
      _ ≤ (2 : ℝ) ^ (1 / lam) := Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
  have hN_fac : ∀ p, p.Prime → N.factorization p = superiorProfileExp lam p := fun p hp ↦ by
    rw [Nat.factorization_prod_apply fun q hq ↦
      pow_ne_zero _ (Finset.mem_filter.mp hq).2.ne_zero]
    by_cases hpP : p ∈ P
    · rw [Finset.sum_eq_single p]
      · rw [hp.factorization_pow, Finsupp.single_eq_same]
      · exact fun q hq hqp ↦ by
          rw [(Finset.mem_filter.mp hq).2.factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
      · exact fun hnot ↦ absurd hpP hnot
    · rw [Finset.sum_eq_zero fun q hq ↦ by
        have hqp : q ≠ p := fun heq ↦ hpP (heq ▸ hq)
        rw [(Finset.mem_filter.mp hq).2.factorization_pow, Finsupp.single_eq_of_ne hqp.symm]]
      by_contra hne
      exact hpP (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hbound p hp (Ne.symm hne)⟩, hp⟩)
  have hlayer_N : ∀ x : ℕ × ℕ, x ∈ primeLayers N ↔
      x.1.Prime ∧ 1 ≤ x.2 ∧ 0 < layerEntropy x.2 - lam * layerWeight x.1 := fun ⟨p, j⟩ ↦ by
    rw [mem_primeLayers_iff, and_iff_right hN_pos.ne']
    refine and_congr_right fun hp ↦ and_congr_right fun hj1 ↦ ?_
    rw [hN_fac p hp, superiorProfileExp_eq_floor_of_ne hlam hp (htie p hp)]
    have hpos_iff : 0 < layerEntropy j - lam * layerWeight p ↔ lam < layerSlope p j := by
      rw [sub_pos, layerSlope_def, lt_div_iff₀ (layerWeight_pos hp)]
    rw [hpos_iff, lt_layerSlope_iff_lt_inv_rpow_sub_one hlam hp hj1]
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hsub_pos : (0 : ℝ) < (p : ℝ) ^ lam - 1 := sub_pos.mpr (Real.one_lt_rpow hp1 hlam)
    exact ⟨fun hj2 ↦ lt_of_le_of_ne ((Nat.le_floor_iff (by positivity)).mp hj2) fun heq ↦
      htie p hp j hj1 ((layerSlope_eq_iff_eq_inv_rpow_sub_one hlam hp hj1).mpr heq),
      fun hlt ↦ Nat.le_floor hlt.le⟩
  have hmax : ∀ n, 1 ≤ n → n ≠ N → superiorObjective lam n < superiorObjective lam N := by
    intro n hn hne
    have hpl_ne : primeLayers n ≠ primeLayers N :=
      fun heq ↦ hne (primeLayers_inj (by omega) hN_pos.ne' heq)
    set Δ : ℕ × ℕ → ℝ := fun x ↦ layerEntropy x.2 - lam * layerWeight x.1
    have hsum_n : superiorObjective lam n =
        (∑ x ∈ primeLayers n \ primeLayers N, Δ x) + ∑ x ∈ primeLayers n ∩ primeLayers N, Δ x := by
      rw [superiorObjective_eq_sum_primeLayers hn,
        ← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
    have hsum_N : superiorObjective lam N =
        (∑ x ∈ primeLayers N \ primeLayers n, Δ x) + ∑ x ∈ primeLayers n ∩ primeLayers N, Δ x := by
      rw [superiorObjective_eq_sum_primeLayers hN_pos, Finset.inter_comm,
        ← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
    have hpos_A : ∀ x ∈ primeLayers N \ primeLayers n, 0 < Δ x :=
      fun x hx ↦ ((hlayer_N x).mp (Finset.mem_sdiff.mp hx).1).2.2
    have hneg_B : ∀ x ∈ primeLayers n \ primeLayers N, Δ x < 0 := fun x hx ↦ by
      obtain ⟨hxn, hxN⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨_, hp, hj1, _⟩ := mem_primeLayers_iff.mp hxn
      refine lt_of_le_of_ne (le_of_not_gt fun hgt ↦ hxN ((hlayer_N x).mpr ⟨hp, hj1, hgt⟩))
        fun heq ↦ htie x.1 hp x.2 hj1 ?_
      rw [layerSlope_def, div_eq_iff (layerWeight_pos hp).ne']; linarith [heq]
    have hnonempty : (primeLayers N \ primeLayers n).Nonempty ∨
        (primeLayers n \ primeLayers N).Nonempty := by
      by_contra! hboth
      rw [Finset.sdiff_eq_empty_iff_subset, Finset.sdiff_eq_empty_iff_subset] at hboth
      exact hpl_ne (Finset.Subset.antisymm hboth.2 hboth.1)
    rcases hnonempty with hA | hB
    · linarith [Finset.sum_pos hpos_A hA,
        Finset.sum_nonpos (s := primeLayers n \ primeLayers N) fun x hx ↦ (hneg_B x hx).le]
    · have h2 : 0 < ∑ x ∈ primeLayers n \ primeLayers N, (-Δ x) :=
        Finset.sum_pos (fun x hx ↦ neg_pos.mpr (hneg_B x hx)) hB
      rw [Finset.sum_neg_distrib] at h2
      linarith [Finset.sum_nonneg (s := primeLayers N \ primeLayers n) fun x hx ↦ (hpos_A x hx).le]
  refine ⟨N, ⟨hN_pos, hmax, fun p hp ↦ ⟨hN_fac p hp,
    superiorProfileExp_eq_floor_of_ne hlam hp (htie p hp)⟩⟩, fun M ⟨hM_ge, hM_max, _⟩ ↦ ?_⟩
  by_contra hMN; exact lt_asymm (hmax M hM_ge hMN) (hM_max N hN_pos (Ne.symm hMN))

/-- At a critical tie $\lambda = \rho_{p, j}$, the boundary layer `(p, j)` has zero
$\Phi_\lambda$-increment. -/
theorem layerEntropy_sub_mul_layerWeight_eq_zero_of_tie {lam : ℝ} {p j : ℕ} (hp : p.Prime)
    (htie : lam = layerSlope p j) : layerEntropy j - lam * layerWeight p = 0 := by
  rw [htie, layerSlope_def, div_mul_cancel₀ _ (layerWeight_pos hp).ne', sub_self]

/-- At a critical tie $\lambda = \rho_{p, j}$, adjoining or omitting `(p, j)` on `m` with
`m.factorization p = j - 1` leaves $\Phi_\lambda$ unchanged. -/
theorem superiorObjective_mul_prime_eq_of_tie {lam : ℝ} {p j m : ℕ} (hp : p.Prime) (hj : 1 ≤ j)
    (htie : lam = layerSlope p j) (hm : 1 ≤ m) (hfac : m.factorization p = j - 1) :
    superiorObjective lam (m * p) = superiorObjective lam m := by
  obtain ⟨_, hnot_mem, hpl_mul⟩ := primeLayers_mul_prime hm hp
  have hj_eq : m.factorization p + 1 = j := by omega
  rw [hj_eq] at hnot_mem hpl_mul
  rw [superiorObjective_eq_sum_primeLayers (mul_pos hm hp.pos),
    superiorObjective_eq_sum_primeLayers hm, hpl_mul, Finset.sum_insert hnot_mem,
    layerEntropy_sub_mul_layerWeight_eq_zero_of_tie hp htie, zero_add]

/-! ### Prefix Resource Identities, Local Exchange, and Insertion-Eager Normal Form -/

/-- Real step sign $\varepsilon_r \in \{1, -1, 0\}$ at step index `r` along a vertex path `γ`. -/
def pathStepSign (γ : List ℕ) (r : ℕ) : ℝ :=
  if h : r + 1 < γ.length then (stepSign γ[r] γ[r + 1] : ℝ) else 0
theorem pathStepSign_def (γ : List ℕ) (r : ℕ) :
    pathStepSign γ r = if h : r + 1 < γ.length then (stepSign γ[r] γ[r + 1] : ℝ) else 0 := rfl

/-- Prime coordinate $p_r$ modified at step index `r` along a vertex path `γ`. -/
def pathStepPrime (γ : List ℕ) (r : ℕ) : ℕ :=
  if h : r + 1 < γ.length then stepPrime γ[r] γ[r + 1] else 0
theorem pathStepPrime_def (γ : List ℕ) (r : ℕ) :
    pathStepPrime γ r = if h : r + 1 < γ.length then stepPrime γ[r] γ[r + 1] else 0 := rfl

/-- Layer `(p_r, j_r)` traversed at step index `r` along a vertex path `γ`. -/
def pathStepLayer (γ : List ℕ) (r : ℕ) : ℕ × ℕ :=
  if h : r + 1 < γ.length then stepLayer γ[r] γ[r + 1] else (0, 0)
theorem pathStepLayer_def (γ : List ℕ) (r : ℕ) :
    pathStepLayer γ r = if h : r + 1 < γ.length then stepLayer γ[r] γ[r + 1] else (0, 0) := rfl

/-- Layer height $j_r$ traversed at step index `r` along a vertex path `γ`. -/
def pathStepLayerIndex (γ : List ℕ) (r : ℕ) : ℕ := (pathStepLayer γ r).2
theorem pathStepLayerIndex_def (γ : List ℕ) (r : ℕ) :
    pathStepLayerIndex γ r = (pathStepLayer γ r).2 := rfl

private lemma card_divisors_mul_prime_relation {u p : ℕ} (hu : 0 < u) (hp : p.Prime) :
    (u * p).divisors.card * (u.factorization p + 1) =
      u.divisors.card * (u.factorization p + 2) := by
  set S := insert p u.primeFactors
  have hu_sub : u.primeFactors ⊆ S := Finset.subset_insert p _
  have hup_sub : (u * p).primeFactors ⊆ S := fun q hq ↦ by
    have hq_prime := Nat.prime_of_mem_primeFactors hq
    rcases hq_prime.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hq) with hdvd | hdvd
    · exact Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨hq_prime, hdvd, hu.ne'⟩)
    · exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq_prime hp).mp hdvd))
  have hpS : p ∈ S := Finset.mem_insert_self p _
  have hprod_eq : ∏ q ∈ S.erase p, ((u * p).factorization q + 1) =
      ∏ q ∈ S.erase p, (u.factorization q + 1) :=
    Finset.prod_congr rfl fun q hq ↦ by
      rw [Nat.factorization_mul hu.ne' hp.ne_zero, hp.factorization]
      simp [(Finset.mem_erase.mp hq).1]
  have hfac_p : (u * p).factorization p = u.factorization p + 1 := by
    rw [Nat.factorization_mul hu.ne' hp.ne_zero, hp.factorization]; simp
  rw [card_divisors_eq_prod_of_subset (mul_pos hu hp.pos).ne' hup_sub,
    card_divisors_eq_prod_of_subset hu.ne' hu_sub,
    ← Finset.mul_prod_erase S _ hpS, ← Finset.mul_prod_erase S _ hpS, hprod_eq, hfac_p]; ring

private lemma IsPrimeStep.log_div_eq {u v : ℕ} (h : IsPrimeStep u v) :
    Real.log ((v : ℝ) / (u : ℝ)) = (stepSign u v : ℝ) * layerWeight (stepPrime u v) ∧
      Real.log ((v.divisors.card : ℝ) / (u.divisors.card : ℝ)) =
        (stepSign u v : ℝ) * layerEntropy (stepLayer u v).2 := by
  have hu := h.1; have hv := h.2.1
  have hu_d_pos : (0 : ℝ) < (u.divisors.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hu.ne'⟩)
  obtain ⟨hp, _, ⟨_, hsgn, hmul, hsl⟩ | ⟨_, hsgn, hmul, hsl⟩⟩ := h.step_spec
  · set p := stepPrime u v
    have hfac_p : v.factorization p = u.factorization p + 1 := by
      rw [hmul, Nat.factorization_mul hu.ne' hp.ne_zero, hp.factorization]; simp
    have hd_rel := card_divisors_mul_prime_relation hu hp; rw [← hmul] at hd_rel
    have hquot : (v.divisors.card : ℝ) / (u.divisors.card : ℝ) =
        (((v.factorization p : ℝ) + 1) / (v.factorization p : ℝ)) := by
      have hd_cast : (v.divisors.card : ℝ) * ((u.factorization p : ℝ) + 1) =
          (u.divisors.card : ℝ) * ((u.factorization p : ℝ) + 2) := by exact_mod_cast hd_rel
      rw [hfac_p]; push_cast; rw [div_eq_div_iff hu_d_pos.ne' (by positivity)]; linarith
    exact ⟨by rw [hsgn, hmul, Nat.cast_mul, mul_div_cancel_left₀ _ (by positivity),
      layerWeight_def]; simp, by rw [hsgn, hsl, hquot, layerEntropy_def]; simp⟩
  · set p := stepPrime u v
    have hfac_p : u.factorization p = v.factorization p + 1 := by
      rw [hmul, Nat.factorization_mul hv.ne' hp.ne_zero, hp.factorization]; simp
    have hd_rel := card_divisors_mul_prime_relation hv hp; rw [← hmul] at hd_rel
    have hquot : (v.divisors.card : ℝ) / (u.divisors.card : ℝ) =
        (((u.factorization p : ℝ) + 1) / (u.factorization p : ℝ))⁻¹ := by
      have hd_cast : (u.divisors.card : ℝ) * ((v.factorization p : ℝ) + 1) =
          (v.divisors.card : ℝ) * ((v.factorization p : ℝ) + 2) := by exact_mod_cast hd_rel
      rw [inv_div, hfac_p]; push_cast; rw [div_eq_div_iff hu_d_pos.ne' (by positivity)]; linarith
    have hv_div : (v : ℝ) / (u : ℝ) = ((p : ℝ))⁻¹ := by
      rw [hmul, Nat.cast_mul, div_mul_eq_div_div, div_self (by positivity), one_div]
    exact ⟨by rw [hsgn, hv_div, Real.log_inv, layerWeight_def]; simp,
      by rw [hsgn, hsl, hquot, Real.log_inv, layerEntropy_def]; simp⟩

private lemma IsExponentGeodesic.getElem_zero_eq {m n : ℕ} {γ : List ℕ}
    (hγ : IsExponentGeodesic m n γ) : γ[0]'(by rw [hγ.length_eq]; omega) = m := by
  cases γ with | nil => exact absurd rfl hγ.ne_nil | cons _ _ => simpa using hγ.head?_eq

/-- Exact prefix logarithmic-size identity $\log(z_k / m) = \sum_{r < k} \varepsilon_r w_{p_r}$. -/
theorem IsExponentGeodesic.log_getElem_div_eq_sum {m n : ℕ} {γ : List ℕ}
    (hγ : IsExponentGeodesic m n γ) (k : ℕ) (hk : k ≤ geodesicLength m n) :
    Real.log ((γ[k]'(by rw [hγ.length_eq]; omega) : ℝ) / (m : ℝ)) =
      ∑ r ∈ Finset.range k, pathStepSign γ r * layerWeight (pathStepPrime γ r) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hγ.pos_left
  induction k with
  | zero => simp [hγ.getElem_zero_eq, div_self hm_pos.ne']
  | succ k ih =>
    have hk1_lt : k + 1 < γ.length := by rw [hγ.length_eq]; omega
    have hstep : IsPrimeStep γ[k] γ[k + 1] :=
      List.isChain_iff_getElem.mp hγ.isChain_primeStep k (by omega)
    have hzk_pos : (0 : ℝ) < (γ[k] : ℝ) := by exact_mod_cast hstep.1
    have hzk1_pos : (0 : ℝ) < (γ[k + 1] : ℝ) := by exact_mod_cast hstep.2.1
    have hmul : (γ[k + 1] : ℝ) / (m : ℝ) =
        ((γ[k] : ℝ) / (m : ℝ)) * ((γ[k + 1] : ℝ) / (γ[k] : ℝ)) := by
      field_simp [hm_pos.ne', hzk_pos.ne']
    rw [Finset.sum_range_succ, ← ih (by omega), hmul,
      Real.log_mul (div_pos hzk_pos hm_pos).ne' (div_pos hzk1_pos hzk_pos).ne', hstep.log_div_eq.1]
    simp [pathStepSign_def, pathStepPrime_def, hk1_lt]

/-- Exact prefix divisor-entropy identity
$\log(d(z_k) / d(m)) = \sum_{r < k} \varepsilon_r s_{j_r}$. -/
theorem IsExponentGeodesic.log_card_divisors_getElem_div_eq_sum {m n : ℕ} {γ : List ℕ}
    (hγ : IsExponentGeodesic m n γ) (k : ℕ) (hk : k ≤ geodesicLength m n) :
    Real.log (((γ[k]'(by rw [hγ.length_eq]; omega)).divisors.card : ℝ) / (m.divisors.card : ℝ)) =
      ∑ r ∈ Finset.range k, pathStepSign γ r * layerEntropy (pathStepLayerIndex γ r) := by
  have hm_d_pos : (0 : ℝ) < (m.divisors.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hγ.pos_left.ne'⟩)
  induction k with
  | zero => simp [hγ.getElem_zero_eq, div_self hm_d_pos.ne']
  | succ k ih =>
    have hk1_lt : k + 1 < γ.length := by rw [hγ.length_eq]; omega
    have hstep : IsPrimeStep γ[k] γ[k + 1] :=
      List.isChain_iff_getElem.mp hγ.isChain_primeStep k (by omega)
    have hzk_d_pos : (0 : ℝ) < (γ[k].divisors.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hstep.1.ne'⟩)
    have hzk1_d_pos : (0 : ℝ) < (γ[k + 1].divisors.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hstep.2.1.ne'⟩)
    have hmul : (γ[k + 1].divisors.card : ℝ) / (m.divisors.card : ℝ) =
        ((γ[k].divisors.card : ℝ) / (m.divisors.card : ℝ)) *
          ((γ[k + 1].divisors.card : ℝ) / (γ[k].divisors.card : ℝ)) := by
      field_simp [hm_d_pos.ne', hzk_d_pos.ne']
    rw [Finset.sum_range_succ, ← ih (by omega), hmul,
      Real.log_mul (div_pos hzk_d_pos hm_d_pos).ne' (div_pos hzk1_d_pos hzk_d_pos).ne',
      hstep.log_div_eq.2]
    simp [pathStepSign_def, pathStepLayerIndex_def, pathStepLayer_def, hk1_lt]

/-- Prefix-weight characterization of ceiling admissibility: `γ` is `X`-admissible from `m` to `n`
iff it is a geodesic and every prefix weight sum is at most $\log(X / m)$. -/
theorem isAdmissibleGeodesic_iff_prefix_sum_le {X m n : ℕ} {γ : List ℕ}
    (hm : 0 < m) (hX : 0 < X) :
    IsAdmissibleGeodesic X m n γ ↔ IsExponentGeodesic m n γ ∧
      ∀ k ≤ geodesicLength m n,
        ∑ r ∈ Finset.range k, pathStepSign γ r * layerWeight (pathStepPrime γ r) ≤
          Real.log ((X : ℝ) / (m : ℝ)) := by
  rw [isAdmissibleGeodesic_iff]; refine and_congr_right fun hγ ↦ ?_
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  refine ⟨fun hadm k hk ↦ ?_, fun hpref z hz ↦ ?_⟩
  · rw [← hγ.log_getElem_div_eq_sum k hk]
    have hzk_lt : k < γ.length := by rw [hγ.length_eq]; omega
    exact Real.log_le_log (div_pos (by exact_mod_cast hγ.pos_of_mem (List.getElem_mem hzk_lt))
      hm_pos) (div_le_div_of_nonneg_right (by exact_mod_cast hadm _ (List.getElem_mem hzk_lt))
        hm_pos.le)
  · obtain ⟨k, hk_lt, rfl⟩ := List.getElem_of_mem hz
    have hk : k ≤ geodesicLength m n := by have := hγ.length_eq; omega
    have hlog := hpref k hk; rw [← hγ.log_getElem_div_eq_sum k hk] at hlog
    have hdiv_le := (Real.log_le_log_iff
      (div_pos (by exact_mod_cast hγ.pos_of_mem hz) hm_pos) (div_pos hX_pos hm_pos)).mp hlog
    exact_mod_cast (div_le_div_iff_of_pos_right hm_pos).mp hdiv_le

/-- Specialization of `isAdmissibleGeodesic_iff_prefix_sum_le` to consecutive HCNs `H < H'`. -/
theorem IsConsecutiveHCN.isAdmissibleGeodesic_iff_prefix_sum_le {H H' : ℕ}
    (h : IsConsecutiveHCN H H') {γ : List ℕ} :
    IsAdmissibleGeodesic H' H H' γ ↔ IsExponentGeodesic H H' γ ∧
      ∀ k ≤ geodesicLength H H',
        ∑ r ∈ Finset.range k, pathStepSign γ r * layerWeight (pathStepPrime γ r) ≤
          Real.log ((H' : ℝ) / (H : ℝ)) :=
  Papers.arxiv_2608_17045.isAdmissibleGeodesic_iff_prefix_sum_le h.pos_left h.pos_right

private lemma card_divisors_lt_mul_prime {u p : ℕ} (hu : 0 < u) (hp : p.Prime) :
    u.divisors.card < (u * p).divisors.card := by
  have hd_rel := card_divisors_mul_prime_relation hu hp
  have hu_d_pos : 0 < u.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hu.ne'⟩
  nlinarith

/-- Local insertion-before-deletion exchange theorem: swapping an adjacent deletion `p` and
insertion `q` when `γ[i] * q ≤ X` yields an `X`-admissible geodesic with `p ≠ q`, strictly
larger 3-vertex divisor bottleneck, and `geodesicCap γ ≤ geodesicCap γ'`. -/
theorem IsAdmissibleGeodesic.exchange_del_ins {X m n : ℕ} {γ : List ℕ}
    (hγ : IsAdmissibleGeodesic X m n γ) {i p q : ℕ} (hi : i + 2 < γ.length)
    (hp : p.Prime) (hq : q.Prime) (hdel : γ[i]'(by omega) = γ[i + 1]'(by omega) * p)
    (hins : γ[i + 2]'hi = γ[i + 1]'(by omega) * q) (hfeas : γ[i]'(by omega) * q ≤ X) :
    p ≠ q ∧ IsAdmissibleGeodesic X m n (γ.set (i + 1) (γ[i]'(by omega) * q)) ∧
      min (γ[i]'(by omega)).divisors.card
          (min (γ[i + 1]'(by omega)).divisors.card (γ[i + 2]'hi).divisors.card) <
        min (γ[i]'(by omega)).divisors.card
          (min ((γ[i]'(by omega) * q).divisors.card) (γ[i + 2]'hi).divisors.card) ∧
      geodesicCap γ ≤ geodesicCap (γ.set (i + 1) (γ[i]'(by omega) * q)) := by
  rw [isAdmissibleGeodesic_iff] at hγ; obtain ⟨hgeo, hadm⟩ := hγ
  have hv_pos : 0 < γ[i + 1]'(by omega) := hgeo.pos_of_mem (List.getElem_mem (by omega))
  have hu_pos : 0 < γ[i]'(by omega) := hgeo.pos_of_mem (List.getElem_mem (by omega))
  have hw_pos : 0 < γ[i + 2]'hi := hgeo.pos_of_mem (List.getElem_mem hi)
  have hpq : p ≠ q := fun heq ↦ by
    subst heq; have hinj := List.nodup_iff_injective_getElem.mp hgeo.nodup
    have hidx : (⟨i, by omega⟩ : Fin γ.length) = ⟨i + 2, hi⟩ := hinj (hdel.trans hins.symm)
    simp at hidx
  set w' := γ[i]'(by omega) * q; set γ' := γ.set (i + 1) w'
  have hlen' : γ'.length = γ.length := List.length_set
  have hhead' : γ'.head? = some m := by
    cases hγ_eq : γ with
    | nil => simp [hγ_eq] at hi
    | cons a rest => have hh := hgeo.head?_eq; rw [hγ_eq] at hh; simpa [γ', hγ_eq] using hh
  have hne' : γ' ≠ [] := fun hnil ↦ by simp [hnil] at hhead'
  have hlast' : γ'.getLast? = some n := by
    rw [List.getLast?_eq_some_getLast hne', List.getLast_eq_getElem]
    have hlast_γ : γ[γ.length - 1]'(by omega) = n := Option.some.inj (by
      rw [← List.getLast_eq_getElem hgeo.ne_nil, ← List.getLast?_eq_some_getLast hgeo.ne_nil,
        hgeo.getLast?_eq])
    simp only [γ', hlen', List.getElem_set]; rw [ite_eq_right_iff.mpr (by omega), hlast_γ]
  have hchain' : γ'.IsChain IsPrimeStep := by
    rw [List.isChain_iff_getElem]; intro k hk; rw [hlen'] at hk
    by_cases hki : k = i
    · subst hki; simp only [γ', List.getElem_set, ↓reduceIte]; rw [ite_eq_right_iff.mpr (by omega)]
      exact ⟨hu_pos, mul_pos hu_pos hq.pos, q, hq, Or.inl rfl⟩
    · by_cases hki1 : k = i + 1
      · subst hki1; simp only [γ', List.getElem_set, ↓reduceIte]
        rw [ite_eq_right_iff.mpr (by omega)]
        refine ⟨mul_pos hu_pos hq.pos, hw_pos, p, hp, Or.inr ?_⟩
        calc w' = (γ[i + 1]'(by omega) * p) * q := by rw [← hdel]
          _ = (γ[i + 1]'(by omega) * q) * p := by ring
          _ = (γ[i + 2]'hi) * p := by rw [← hins]
      · simp only [γ', List.getElem_set]
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
        exact List.isChain_iff_getElem.mp hgeo.isChain_primeStep k hk
  have hadm' : IsAdmissibleGeodesic X m n γ' := by
    rw [isAdmissibleGeodesic_iff]
    refine ⟨isExponentGeodesic_iff.mpr ⟨hgeo.pos_left, hgeo.pos_right, hhead', hlast', hchain',
      hlen'.trans hgeo.length_eq⟩, fun z hz ↦ ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    simp only [γ', List.getElem_set]; split_ifs
    · exact hfeas
    · exact hadm _ (List.getElem_mem (hlen' ▸ hk))
  have hd_u : (γ[i + 1]'(by omega)).divisors.card < (γ[i]'(by omega)).divisors.card := by
    rw [hdel]; exact card_divisors_lt_mul_prime hv_pos hp
  have hd_w : (γ[i + 1]'(by omega)).divisors.card < (γ[i + 2]'hi).divisors.card := by
    rw [hins]; exact card_divisors_lt_mul_prime hv_pos hq
  have hd_w' : (γ[i]'(by omega)).divisors.card < w'.divisors.card :=
    card_divisors_lt_mul_prime hu_pos hq
  have hcap : geodesicCap γ ≤ geodesicCap γ' := by
    rw [le_geodesicCap_iff hne']; intro z hz; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    simp only [γ', List.getElem_set]; split_ifs
    · exact (geodesicCap_le_of_mem (List.getElem_mem (by omega : i < γ.length))).trans hd_w'.le
    · exact geodesicCap_le_of_mem (List.getElem_mem (hlen' ▸ hk))
  exact ⟨hpq, hadm', by omega, hcap⟩

/-- A vertex path `γ` is adjacent insertion-eager under ceiling `X` if no adjacent deletion
`γ[i] = γ[i + 1] * p` followed by insertion `γ[i + 2] = γ[i + 1] * q` satisfies `γ[i] * q ≤ X`. -/
def IsInsertionEager (X : ℕ) (γ : List ℕ) : Prop :=
  ∀ (i : ℕ) (hi : i + 2 < γ.length) (p q : ℕ), p.Prime → q.Prime →
    γ[i]'(by omega) = γ[i + 1]'(by omega) * p →
    γ[i + 2]'hi = γ[i + 1]'(by omega) * q → ¬ (γ[i]'(by omega) * q ≤ X)
theorem isInsertionEager_def (X : ℕ) (γ : List ℕ) : IsInsertionEager X γ =
    ∀ (i : ℕ) (hi : i + 2 < γ.length) (p q : ℕ), p.Prime → q.Prime →
      γ[i]'(by omega) = γ[i + 1]'(by omega) * p →
      γ[i + 2]'hi = γ[i + 1]'(by omega) * q → ¬ (γ[i]'(by omega) * q ≤ X) := rfl
@[simp, grind =] theorem isInsertionEager_iff {X : ℕ} {γ : List ℕ} : IsInsertionEager X γ ↔
    ∀ (i : ℕ) (hi : i + 2 < γ.length) (p q : ℕ), p.Prime → q.Prime →
      γ[i]'(by omega) = γ[i + 1]'(by omega) * p →
      γ[i + 2]'hi = γ[i + 1]'(by omega) * q → ¬ (γ[i]'(by omega) * q ≤ X) := Iff.rfl

/-- Deletion–insertion inversion count $\mathrm{Inv}(\gamma)$ of a vertex path `γ`. -/
def delInsInversions (γ : List ℕ) : ℕ :=
  ((Finset.range (γ.length - 1) ×ˢ Finset.range (γ.length - 1)).filter fun uv ↦
    uv.1 < uv.2 ∧ γ.getD (uv.1 + 1) 0 < γ.getD uv.1 0 ∧
      γ.getD uv.2 0 < γ.getD (uv.2 + 1) 0).card
theorem delInsInversions_def (γ : List ℕ) : delInsInversions γ =
    ((Finset.range (γ.length - 1) ×ˢ Finset.range (γ.length - 1)).filter fun uv ↦
      uv.1 < uv.2 ∧ γ.getD (uv.1 + 1) 0 < γ.getD uv.1 0 ∧
        γ.getD uv.2 0 < γ.getD (uv.2 + 1) 0).card := rfl

private lemma hstep_swap_cmp {γ γ' : List ℕ} {i L w' : ℕ}
    (hL : L = γ.length - 1) (hi : i + 2 < γ.length)
    (hget' : ∀ r (hr : r < γ.length),
      γ'.getD r 0 = if i + 1 = r then w' else γ[r]'hr)
    (hget : ∀ r (hr : r < γ.length), γ.getD r 0 = γ[r]'hr)
    (h1 : γ[i + 1]'(by omega) < γ[i]'(by omega)) (h2 : γ[i + 1]'(by omega) < γ[i + 2]'hi)
    (h3 : γ[i]'(by omega) < w') (h4 : γ[i + 2]'hi < w') (r : ℕ) (hr : r < L) :
    (γ'.getD (r + 1) 0 < γ'.getD r 0 ↔
        γ.getD (Equiv.swap i (i + 1) r + 1) 0 < γ.getD (Equiv.swap i (i + 1) r) 0) ∧
      (γ'.getD r 0 < γ'.getD (r + 1) 0 ↔
        γ.getD (Equiv.swap i (i + 1) r) 0 < γ.getD (Equiv.swap i (i + 1) r + 1) 0) := by
  have hidx2 : ∀ (h : i + 1 + 1 < γ.length), γ[i + 1 + 1]'h = γ[i + 2]'hi := fun _ ↦ rfl
  by_cases hri : r = i
  · rw [hri, Equiv.swap_apply_left, hget' _ (by omega), hget' _ (by omega), hget _ (by omega),
      hget _ (by omega), hidx2]; split_ifs <;> omega
  · by_cases hri1 : r = i + 1
    · rw [hri1, Equiv.swap_apply_right, hget' _ (by omega), hget' _ (by omega), hget _ (by omega),
        hget _ (by omega), hidx2]; split_ifs <;> omega
    · rw [Equiv.swap_apply_of_ne_of_ne hri hri1, hget' _ (by omega), hget' _ (by omega),
        hget _ (by omega), hget _ (by omega)]; split_ifs <;> omega

/-- Swapping an adjacent deletion and insertion strictly decreases `delInsInversions` by `1`. -/
theorem delInsInversions_exchange_succ {γ : List ℕ} {i p q : ℕ} (hi : i + 2 < γ.length)
    (hpos : 0 < γ[i + 1]'(by omega)) (hp : p.Prime) (hq : q.Prime)
    (hdel : γ[i]'(by omega) = γ[i + 1]'(by omega) * p)
    (hins : γ[i + 2]'hi = γ[i + 1]'(by omega) * q) :
    delInsInversions (γ.set (i + 1) (γ[i]'(by omega) * q)) + 1 = delInsInversions γ := by
  set w' := γ[i]'(by omega) * q; set γ' := γ.set (i + 1) w'; set L := γ.length - 1
  have hlen' : γ'.length - 1 = L := by simp [γ', L]
  have hdel_lt : γ[i + 1]'(by omega) < γ[i]'(by omega) :=
    hdel ▸ lt_mul_of_one_lt_right hpos hp.one_lt
  have hins_lt : γ[i + 1]'(by omega) < γ[i + 2]'hi :=
    hins ▸ lt_mul_of_one_lt_right hpos hq.one_lt
  have hw'_u : γ[i]'(by omega) < w' :=
    lt_mul_of_one_lt_right (by rw [hdel]; exact mul_pos hpos hp.pos) hq.one_lt
  have hw'_w : γ[i + 2]'hi < w' := by
    have hweq : w' = (γ[i + 2]'hi) * p := by
      calc w' = (γ[i + 1]'(by omega) * p) * q := by rw [← hdel]
        _ = (γ[i + 1]'(by omega) * q) * p := by ring
        _ = (γ[i + 2]'hi) * p := by rw [← hins]
    exact hweq ▸ lt_mul_of_one_lt_right (by rw [hins]; exact mul_pos hpos hq.pos) hp.one_lt
  set τ := Equiv.swap i (i + 1)
  have hgetD_γ : ∀ r (hr : r < γ.length), γ.getD r 0 = γ[r]'hr := fun r hr ↦ by
    simp [List.getD_eq_getElem?_getD, hr]
  have hgetD_γ' : ∀ r (hr : r < γ.length),
      γ'.getD r 0 = if i + 1 = r then w' else γ[r]'hr := by
    intro r hr; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [γ', hr])]
    simp [γ', List.getElem_set]
  have hcmp := hstep_swap_cmp rfl hi hgetD_γ' hgetD_γ hdel_lt hins_lt hw'_u hw'_w
  have hτ_mono {a b : ℕ} (ha : a < L) (hb : b < L) (hab : a < b) (hne : ¬ (a = i ∧ b = i + 1)) :
      τ a < L ∧ τ b < L ∧ τ a < τ b := by
    dsimp [τ]; by_cases ha1 : a = i <;> by_cases ha2 : a = i + 1 <;>
      by_cases hb1 : b = i <;> by_cases hb2 : b = i + 1 <;>
      simp [Equiv.swap_apply_def, ha1, ha2, hb1, hb2] <;> omega
  set S' := (Finset.range L ×ˢ Finset.range L).filter fun uv ↦
    uv.1 < uv.2 ∧ γ'.getD (uv.1 + 1) 0 < γ'.getD uv.1 0 ∧ γ'.getD uv.2 0 < γ'.getD (uv.2 + 1) 0
  set S := (Finset.range L ×ˢ Finset.range L).filter fun uv ↦
    uv.1 < uv.2 ∧ γ.getD (uv.1 + 1) 0 < γ.getD uv.1 0 ∧ γ.getD uv.2 0 < γ.getD (uv.2 + 1) 0
  have hmem_pair : (i, i + 1) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    rw [hgetD_γ _ (by omega), hgetD_γ _ (by omega), hgetD_γ _ hi]
    exact ⟨⟨by omega, by omega⟩, by omega, hdel_lt, hins_lt⟩
  have hmap_eq : S.erase (i, i + 1) =
      S'.map ⟨fun uv ↦ (τ uv.1, τ uv.2), fun a b hab ↦ Prod.ext
        (τ.injective (Prod.mk.inj hab).1) (τ.injective (Prod.mk.inj hab).2)⟩ := by
    ext ⟨u, v⟩; rw [Finset.mem_erase, Finset.mem_map]; refine ⟨?_, ?_⟩
    · rintro ⟨hne, huv_S⟩
      refine ⟨(τ u, τ v), ?_, Prod.ext (Equiv.swap_apply_self _ _ _) (Equiv.swap_apply_self _ _ _)⟩
      simp only [S, S', Finset.mem_filter, Finset.mem_product, Finset.mem_range] at huv_S ⊢
      obtain ⟨⟨huL, hvL⟩, huv_lt, hdu, hiv⟩ := huv_S
      obtain ⟨hτuL, hτvL, hτ_lt⟩ := hτ_mono huL hvL huv_lt (fun h ↦ hne (Prod.ext h.1 h.2))
      rw [(hcmp (τ u) hτuL).1, (hcmp (τ v) hτvL).2, Equiv.swap_apply_self, Equiv.swap_apply_self]
      exact ⟨⟨hτuL, hτvL⟩, hτ_lt, hdu, hiv⟩
    · rintro ⟨⟨a, b⟩, hab_S', hab_eq⟩
      have ha_eq : τ a = u := (Prod.mk.inj hab_eq).1; have hb_eq : τ b = v := (Prod.mk.inj hab_eq).2
      subst ha_eq hb_eq
      simp only [S, S', Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab_S' ⊢
      obtain ⟨⟨haL, hbL⟩, hab_lt, hda, hib⟩ := hab_S'
      have ha_ne_i : a ≠ i := fun hai ↦ by
        subst hai; rw [hgetD_γ' _ (by omega), hgetD_γ' _ (by omega)] at hda
        split_ifs at hda <;> omega
      obtain ⟨hτaL, hτbL, hτ_lt⟩ := hτ_mono haL hbL hab_lt (fun h ↦ ha_ne_i h.1)
      have hne_pair : (τ a, τ b) ≠ (i, i + 1) := fun heq ↦ by
        have hb : b = i := by simpa [τ] using congr_arg τ (Prod.mk.inj heq).2
        have ha : a = i + 1 := by simpa [τ] using congr_arg τ (Prod.mk.inj heq).1
        omega
      rw [(hcmp a haL).1] at hda; rw [(hcmp b hbL).2] at hib
      exact ⟨hne_pair, ⟨hτaL, hτbL⟩, hτ_lt, hda, hib⟩
  have hcard_erase := Finset.card_erase_add_one hmem_pair
  rw [hmap_eq, Finset.card_map] at hcard_erase
  simpa [delInsInversions_def, S, S', hlen'] using hcard_erase

/-- Adjacent insertion-eager normal form: for `0 < m`, `0 < n`, and `max m n ≤ X`, an optimal
`X`-admissible geodesic attaining `optimalGeodesicCap X m n` exists that is insertion-eager. -/
theorem exists_isInsertionEager_optimalGeodesicCap {X m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hX : max m n ≤ X) :
    ∃ γ ∈ admissibleGeodesics X m n,
      geodesicCap γ = optimalGeodesicCap X m n ∧ IsInsertionEager X γ := by
  obtain ⟨γ₀, hγ₀_mem, hγ₀_cap⟩ :=
    exists_mem_admissibleGeodesics_geodesicCap_eq (admissibleGeodesics_nonempty hm hn hX)
  set M := (admissibleGeodesics X m n).filter (fun γ ↦ geodesicCap γ = optimalGeodesicCap X m n)
  obtain ⟨γ, hγM, hmin⟩ := Finset.exists_min_image M delInsInversions
    ⟨γ₀, Finset.mem_filter.mpr ⟨hγ₀_mem, hγ₀_cap⟩⟩
  obtain ⟨hγ_adm_mem, hγ_cap⟩ := Finset.mem_filter.mp hγM
  refine ⟨γ, hγ_adm_mem, hγ_cap, ?_⟩
  by_contra hnot; rw [isInsertionEager_iff] at hnot; push Not at hnot
  obtain ⟨i, hi, p, q, hp, hq, hdel, hins, hfeas⟩ := hnot
  have hγ_adm := mem_admissibleGeodesics.mp hγ_adm_mem
  obtain ⟨_, hγ'_adm, _, hcap_le⟩ := hγ_adm.exchange_del_ins hi hp hq hdel hins hfeas
  have hγ'_cap : geodesicCap (γ.set (i + 1) (γ[i]'(by omega) * q)) = optimalGeodesicCap X m n :=
    le_antisymm (geodesicCap_le_optimalGeodesicCap hγ'_adm) (hγ_cap ▸ hcap_le)
  have hinv := delInsInversions_exchange_succ hi
    (hγ_adm.1.pos_of_mem (List.getElem_mem (by omega))) hp hq hdel hins
  have hle_inv := hmin _ (Finset.mem_filter.mpr ⟨mem_admissibleGeodesics.mpr hγ'_adm, hγ'_cap⟩)
  omega

/-! ### Deterministic Greedy Slope–Release Scheduler `(G1)–(G2)` -/

/-- Candidate primes for a ceiling-feasible required insertion at `z` toward `n` under `X`. -/
def greedyFeasibleInsertions (X z n : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun p ↦ z.factorization p < n.factorization p ∧ z * p ≤ X
theorem greedyFeasibleInsertions_def (X z n : ℕ) : greedyFeasibleInsertions X z n =
    n.primeFactors.filter fun p ↦ z.factorization p < n.factorization p ∧ z * p ≤ X := rfl
@[simp, grind =] theorem mem_greedyFeasibleInsertions_iff {X z n p : ℕ} :
    p ∈ greedyFeasibleInsertions X z n ↔ z.factorization p < n.factorization p ∧ z * p ≤ X := by
  rw [greedyFeasibleInsertions_def, Finset.mem_filter, ← Nat.support_factorization,
    Finsupp.mem_support_iff]
  exact ⟨fun h ↦ h.2, fun ⟨hlt, hle⟩ ↦ ⟨by omega, hlt, hle⟩⟩

/-- Candidate primes for a required deletion at state `z` toward `n`. -/
def greedyAvailableDeletions (z n : ℕ) : Finset ℕ :=
  z.primeFactors.filter fun p ↦ n.factorization p < z.factorization p
theorem greedyAvailableDeletions_def (z n : ℕ) : greedyAvailableDeletions z n =
    z.primeFactors.filter fun p ↦ n.factorization p < z.factorization p := rfl
@[simp, grind =] theorem mem_greedyAvailableDeletions_iff {z n p : ℕ} :
    p ∈ greedyAvailableDeletions z n ↔ n.factorization p < z.factorization p := by
  rw [greedyAvailableDeletions_def, Finset.mem_filter, ← Nat.support_factorization,
    Finsupp.mem_support_iff]
  exact ⟨fun h ↦ h.2, fun hlt ↦ ⟨by omega, hlt⟩⟩

/-- Non-strict preference relation `(G1)` at `z`: larger slope `layerSlope p (v_p(z) + 1)` with
ties broken by smaller prime `p`. -/
def greedyInsGe (z p q : ℕ) : Prop :=
  layerSlope q (z.factorization q + 1) < layerSlope p (z.factorization p + 1) ∨
    (layerSlope p (z.factorization p + 1) = layerSlope q (z.factorization q + 1) ∧ p ≤ q)
theorem greedyInsGe_def (z p q : ℕ) : greedyInsGe z p q =
    (layerSlope q (z.factorization q + 1) < layerSlope p (z.factorization p + 1) ∨
      (layerSlope p (z.factorization p + 1) = layerSlope q (z.factorization q + 1) ∧
        p ≤ q)) := rfl
theorem greedyInsGe_refl (z p : ℕ) : greedyInsGe z p p := Or.inr ⟨rfl, le_rfl⟩
theorem greedyInsGe_antisymm {z p q : ℕ} (h1 : greedyInsGe z p q) (h2 : greedyInsGe z q p) :
    p = q := by
  rcases h1 with h1 | ⟨h1, hpq⟩ <;> rcases h2 with h2 | ⟨h2, hqp⟩ <;> linarith
theorem greedyInsGe_trans {z p q r : ℕ} (h1 : greedyInsGe z p q) (h2 : greedyInsGe z q r) :
    greedyInsGe z p r := by
  rcases h1 with h1 | ⟨h1, hpq⟩ <;> rcases h2 with h2 | ⟨h2, hqr⟩
  · exact Or.inl (h2.trans h1)
  · exact Or.inl (h2 ▸ h1)
  · exact Or.inl (h1.symm ▸ h2)
  · exact Or.inr ⟨h1.trans h2, hpq.trans hqr⟩
theorem greedyInsGe_total (z p q : ℕ) : greedyInsGe z p q ∨ greedyInsGe z q p := by
  rcases lt_trichotomy (layerSlope p (z.factorization p + 1))
      (layerSlope q (z.factorization q + 1)) with hlt | heq | hgt
  · exact Or.inr (Or.inl hlt)
  · exact (le_total p q).elim (fun h ↦ Or.inl (Or.inr ⟨heq, h⟩))
      fun h ↦ Or.inr (Or.inr ⟨heq.symm, h⟩)
  · exact Or.inl (Or.inl hgt)

/-- Unique `(G1)`-optimal prime in `S` (equal to `0` on `∅`). -/
noncomputable def selectGreedyIns (z : ℕ) (S : Finset ℕ) : ℕ :=
  (@Finset.filter ℕ (fun p ↦ ∀ q ∈ S, greedyInsGe z p q) (Classical.decPred _) S).sup id
theorem selectGreedyIns_def (z : ℕ) (S : Finset ℕ) : selectGreedyIns z S =
    (@Finset.filter ℕ (fun p ↦ ∀ q ∈ S, greedyInsGe z p q) (Classical.decPred _) S).sup id := rfl

theorem selectGreedyIns_spec {z : ℕ} {S : Finset ℕ} (hS : S.Nonempty) :
    selectGreedyIns z S ∈ S ∧ ∀ q ∈ S, greedyInsGe z (selectGreedyIns z S) q := by
  classical
  have hex : ∃ p ∈ S, ∀ q ∈ S, greedyInsGe z p q := by
    induction S using Finset.induction with
    | empty => simp at hS
    | insert a s _ ih =>
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact ⟨a, Finset.mem_singleton_self a, fun _ hq ↦
          (Finset.mem_singleton.mp hq) ▸ greedyInsGe_refl z a⟩
      · obtain ⟨p₀, hp₀_mem, hp₀_best⟩ := ih hs
        rcases greedyInsGe_total z a p₀ with hap | hpa
        · exact ⟨a, Finset.mem_insert_self a s, fun q hq ↦
            (Finset.mem_insert.mp hq).elim (fun h ↦ h ▸ greedyInsGe_refl z a)
              fun hqs ↦ greedyInsGe_trans hap (hp₀_best q hqs)⟩
        · exact ⟨p₀, Finset.mem_insert_of_mem hp₀_mem, fun q hq ↦
            (Finset.mem_insert.mp hq).elim (fun h ↦ h ▸ hpa) (hp₀_best q)⟩
  obtain ⟨p, hpS, hp_best⟩ := hex
  have hfilt : (@Finset.filter ℕ (fun r ↦ ∀ q ∈ S, greedyInsGe z r q)
      (Classical.decPred _) S) = {p} := by
    ext r; rw [@Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hrS, hr_best⟩ ↦ greedyInsGe_antisymm (hr_best p hpS) (hp_best r hrS),
      fun hrp ↦ hrp ▸ ⟨hpS, hp_best⟩⟩
  rw [selectGreedyIns_def, hfilt, Finset.sup_singleton, id_eq]; exact ⟨hpS, hp_best⟩

theorem selectGreedyIns_eq_iff {z : ℕ} {S : Finset ℕ} {p : ℕ} (hp : p ∈ S) :
    selectGreedyIns z S = p ↔ ∀ q ∈ S, greedyInsGe z p q := by
  obtain ⟨hmem, hbest⟩ := selectGreedyIns_spec ⟨p, hp⟩
  exact ⟨fun heq ↦ heq ▸ hbest, fun hp_best ↦ greedyInsGe_antisymm (hbest p hp) (hp_best _ hmem)⟩

@[simp, grind =] theorem selectGreedyIns_singleton (z p : ℕ) : selectGreedyIns z {p} = p :=
  (selectGreedyIns_eq_iff (Finset.mem_singleton_self p)).mpr fun _ hq ↦
    (Finset.mem_singleton.mp hq) ▸ greedyInsGe_refl z p

/-- Single transition step of `(G1)–(G2)` toward `n` under ceiling `X`. -/
noncomputable def greedyStep (X n z : ℕ) : ℕ :=
  if (greedyFeasibleInsertions X z n).Nonempty then
    z * selectGreedyIns z (greedyFeasibleInsertions X z n)
  else if hdel : (greedyAvailableDeletions z n).Nonempty then
    z / (greedyAvailableDeletions z n).max' hdel
  else z
theorem greedyStep_def (X n z : ℕ) : greedyStep X n z =
    if (greedyFeasibleInsertions X z n).Nonempty then
      z * selectGreedyIns z (greedyFeasibleInsertions X z n)
    else if hdel : (greedyAvailableDeletions z n).Nonempty then
      z / (greedyAvailableDeletions z n).max' hdel
    else z := rfl
theorem greedyStep_of_ins_nonempty {X n z : ℕ} (h : (greedyFeasibleInsertions X z n).Nonempty) :
    greedyStep X n z = z * selectGreedyIns z (greedyFeasibleInsertions X z n) := by
  simp [greedyStep_def, h]
theorem greedyStep_of_ins_empty_of_del_nonempty {X n z : ℕ}
    (hins : greedyFeasibleInsertions X z n = ∅)
    (hdel : (greedyAvailableDeletions z n).Nonempty) :
    greedyStep X n z = z / (greedyAvailableDeletions z n).max' hdel := by
  simp [greedyStep_def, hins, hdel]

/-- Auxiliary `k`-step trajectory of `greedyStep X n` starting from `z`. -/
noncomputable def greedyGeodesicAux (X n : ℕ) : ℕ → ℕ → List ℕ
  | 0, z => [z]
  | k + 1, z => z :: greedyGeodesicAux X n k (greedyStep X n z)
@[simp, grind =] theorem greedyGeodesicAux_zero (X n z : ℕ) : greedyGeodesicAux X n 0 z = [z] := rfl
@[simp, grind =] theorem greedyGeodesicAux_succ (X n k z : ℕ) :
    greedyGeodesicAux X n (k + 1) z = z :: greedyGeodesicAux X n k (greedyStep X n z) := rfl

/-- Full path produced by `(G1)–(G2)` from `m` to `n` under ceiling `X`. -/
noncomputable def greedyGeodesic (X m n : ℕ) : List ℕ :=
  greedyGeodesicAux X n (geodesicLength m n) m
theorem greedyGeodesic_def (X m n : ℕ) :
    greedyGeodesic X m n = greedyGeodesicAux X n (geodesicLength m n) m := rfl
@[simp, grind =] theorem greedyGeodesic_self (X n : ℕ) : greedyGeodesic X n n = [n] := by
  simp [greedyGeodesic_def]

private lemma greedyStep_progress {X z n : ℕ} (hz : 0 < z) (hn : 0 < n)
    (hzX : z ≤ X) (hnX : n ≤ X) (hne : z ≠ n) :
    0 < greedyStep X n z ∧ greedyStep X n z ≤ X ∧
      IsMonotoneStep n z (greedyStep X n z) ∧
      geodesicLength z n = geodesicLength (greedyStep X n z) n + 1 := by
  by_cases hins : (greedyFeasibleInsertions X z n).Nonempty
  · rw [greedyStep_of_ins_nonempty hins]
    set p := selectGreedyIns z (greedyFeasibleInsertions X z n)
    have hp_mem : p ∈ greedyFeasibleInsertions X z n := (selectGreedyIns_spec hins).1
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter p hp_mem)
    obtain ⟨hlt, hleX⟩ := mem_greedyFeasibleInsertions_iff.mp hp_mem
    have hmo : IsMonotoneStep n z (z * p) :=
      isMonotoneStep_iff.mpr ⟨hz, mul_pos hz hp_prime.pos, p, hp_prime, Or.inl ⟨rfl, hlt⟩⟩
    exact ⟨mul_pos hz hp_prime.pos, hleX, hmo,
      hmo.isPrimeStep.geodesicLength_le_succ_and_eq_iff.2.mpr hmo⟩
  · have hins_eq : greedyFeasibleInsertions X z n = ∅ := Finset.not_nonempty_iff_eq_empty.mp hins
    have hdel : (greedyAvailableDeletions z n).Nonempty := by
      by_contra hdel_empty
      have hdel_eq : greedyAvailableDeletions z n = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hdel_empty
      have hfac_le : z.factorization ≤ n.factorization := fun q ↦ by
        by_contra! hgt
        exact Finset.notMem_empty q (hdel_eq ▸ mem_greedyAvailableDeletions_iff.mpr hgt)
      have hdvd : z ∣ n := (Nat.factorization_le_iff_dvd hz.ne' hn.ne').mp hfac_le
      have hnot_le : ¬ n.factorization ≤ z.factorization := fun hle ↦
        hne (Nat.dvd_antisymm hdvd ((Nat.factorization_le_iff_dvd hn.ne' hz.ne').mp hle))
      rw [Finsupp.le_def] at hnot_le; push Not at hnot_le; obtain ⟨p, hlt⟩ := hnot_le
      have hp_prime : p.Prime := by
        by_contra hnp; simp [Nat.factorization_eq_zero_of_not_prime _ hnp] at hlt
      have hzp_dvd : z * p ∣ n := by
        rw [← Nat.factorization_le_iff_dvd (mul_pos hz hp_prime.pos).ne' hn.ne', Finsupp.le_def]
        intro q; rw [Nat.factorization_mul hz.ne' hp_prime.ne_zero, hp_prime.factorization]
        change z.factorization q + Finsupp.single p 1 q ≤ n.factorization q
        by_cases hqp : q = p
        · subst hqp; rw [Finsupp.single_eq_same]; omega
        · rw [Finsupp.single_eq_of_ne hqp, add_zero]; exact hfac_le q
      exact Finset.notMem_empty p
        (hins_eq ▸ mem_greedyFeasibleInsertions_iff.mpr ⟨hlt, (Nat.le_of_dvd hn hzp_dvd).trans hnX⟩)
    rw [greedyStep_of_ins_empty_of_del_nonempty hins_eq hdel]
    set p := (greedyAvailableDeletions z n).max' hdel
    have hp_mem : p ∈ greedyAvailableDeletions z n := Finset.max'_mem _ hdel
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_filter p hp_mem)
    have hlt : n.factorization p < z.factorization p := mem_greedyAvailableDeletions_iff.mp hp_mem
    have hmul : z / p * p = z :=
      Nat.div_mul_cancel ((hp_prime.dvd_iff_one_le_factorization hz.ne').mpr (by omega))
    have hzp_pos : 0 < z / p := Nat.pos_of_ne_zero fun h0 ↦ hz.ne' (by rw [← hmul, h0, zero_mul])
    have hmo : IsMonotoneStep n z (z / p) :=
      isMonotoneStep_iff.mpr ⟨hz, hzp_pos, p, hp_prime, Or.inr ⟨hmul.symm, hlt⟩⟩
    exact ⟨hzp_pos, (Nat.div_le_self z p).trans hzX, hmo,
      hmo.isPrimeStep.geodesicLength_le_succ_and_eq_iff.2.mpr hmo⟩

theorem greedyGeodesic_of_ne {X m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hX : max m n ≤ X)
    (hne : m ≠ n) : greedyGeodesic X m n = m :: greedyGeodesic X (greedyStep X n m) n := by
  obtain ⟨_, _, _, hlen⟩ := greedyStep_progress hm hn ((le_max_left m n).trans hX)
    ((le_max_right m n).trans hX) hne
  rw [greedyGeodesic_def, hlen, greedyGeodesicAux_succ, ← greedyGeodesic_def]

/-- Fundamental soundness of `(G1)–(G2)`: for `0 < m`, `0 < n`, `max m n ≤ X`,
`greedyGeodesic X m n` is an `X`-admissible directed exponent-lattice geodesic from `m` to `n`. -/
theorem isAdmissibleGeodesic_greedyGeodesic {X m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hX : max m n ≤ X) : IsAdmissibleGeodesic X m n (greedyGeodesic X m n) := by
  have haux : ∀ k : ℕ, ∀ z : ℕ, 0 < z → z ≤ X → geodesicLength z n = k →
      IsAdmissibleGeodesic X z n (greedyGeodesicAux X n k z) := by
    intro k; induction k with
    | zero =>
      intro z hz hzX hk; have hzn : z = n := (geodesicLength_eq_zero_iff hz hn).mp hk; subst hzn
      rw [greedyGeodesicAux_zero, isAdmissibleGeodesic_iff]
      exact ⟨isExponentGeodesic_singleton_iff.mpr ⟨hz, rfl, rfl⟩, by simp [hzX]⟩
    | succ k ih =>
      intro z hz hzX hk; have hne : z ≠ n := fun heq ↦ by subst heq; simp at hk
      obtain ⟨hz'_pos, hz'_le, hmo, hlen⟩ :=
        greedyStep_progress hz hn hzX ((le_max_right m n).trans hX) hne
      have hrec := ih (greedyStep X n z) hz'_pos hz'_le (by omega)
      rw [isAdmissibleGeodesic_iff] at hrec ⊢
      rw [greedyGeodesicAux_succ, isExponentGeodesic_iff_chain_monotone]
      refine ⟨⟨hz, hn, rfl,
        by rw [List.getLast?_cons_of_ne_nil hrec.1.ne_nil, hrec.1.getLast?_eq], ?_⟩,
        fun w hw ↦ (List.mem_cons.mp hw).elim (fun h ↦ h ▸ hzX) (hrec.2 w)⟩
      cases h_eq : greedyGeodesicAux X n k (greedyStep X n z) with
      | nil => exact absurd h_eq hrec.1.ne_nil
      | cons a tl =>
        have ha : a = greedyStep X n z := Option.some.inj (by simpa [h_eq] using hrec.1.head?_eq)
        subst ha; exact List.isChain_cons_cons.mpr ⟨hmo, h_eq ▸ hrec.1.isChain_monotone⟩
  exact haux (geodesicLength m n) m hm ((le_max_left m n).trans hX) rfl

theorem IsConsecutiveHCN.isAdmissibleGeodesic_greedyGeodesic {H H' : ℕ}
    (h : IsConsecutiveHCN H H') : IsAdmissibleGeodesic H' H H' (greedyGeodesic H' H H') :=
  Papers.arxiv_2608_17045.isAdmissibleGeodesic_greedyGeodesic h.pos_left h.pos_right
    (max_le h.lt.le le_rfl)

private lemma fourPrime_spec (e₂ e₃ e₅ e₇ : ℕ) :
    (2 ^ e₂ * 3 ^ e₃ * 5 ^ e₅ * 7 ^ e₇).divisors.card =
        (e₂ + 1) * (e₃ + 1) * (e₅ + 1) * (e₇ + 1) ∧
      (2 ^ e₂ * 3 ^ e₃ * 5 ^ e₅ * 7 ^ e₇).factorization =
        Finsupp.single 2 e₂ + Finsupp.single 3 e₃ + Finsupp.single 5 e₅ +
          Finsupp.single 7 e₇ := by
  set p : Fin 4 → ℕ := ![2, 3, 5, 7]; set e : Fin 4 → ℕ := ![e₂, e₃, e₅, e₇]
  have hp_prime : ∀ i, (p i).Prime := fun i ↦ by fin_cases i <;> decide
  have hp_inj : Function.Injective p := fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp [p] at h ⊢
  have hnat : boxStateNat p e e 0 = 2 ^ e₂ * 3 ^ e₃ * 5 ^ e₅ * 7 ^ e₇ := by
    rw [boxStateNat_zero, Fin.prod_univ_four]; simp [p, e]
  have hdiv : boxStateDiv e e 0 = (e₂ + 1) * (e₃ + 1) * (e₅ + 1) * (e₇ + 1) := by
    rw [boxStateDiv_def, boxExp_zero, Fin.prod_univ_four]; simp [e]
  have hd_eq : (boxStateNat p e e 0).divisors.card = boxStateDiv e e 0 :=
    (boxStateDiv_eq_card_divisors (a := e) (b := e) (r := 0) hp_prime hp_inj).symm
  rw [hnat, hdiv] at hd_eq
  have h2 : (2 : ℕ).Prime := by decide
  have h3 : (3 : ℕ).Prime := by decide
  have h5 : (5 : ℕ).Prime := by decide
  have h7 : (7 : ℕ).Prime := by decide
  exact ⟨hd_eq, by rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity),
    h2.factorization_pow, h3.factorization_pow, h5.factorization_pow, h7.factorization_pow]⟩

private lemma fourPrime_fac_apply (e₂ e₃ e₅ e₇ q : ℕ) :
    ((Finsupp.single 2 e₂ + Finsupp.single 3 e₃ + Finsupp.single 5 e₅ +
        Finsupp.single 7 e₇ : ℕ →₀ ℕ) q) =
      if q = 2 then e₂ else if q = 3 then e₃ else if q = 5 then e₅ else if q = 7 then e₇
      else 0 := by
  simp only [Finsupp.coe_add, Pi.add_apply]
  rcases eq_or_ne q 2 with rfl | h2; · simp
  · rcases eq_or_ne q 3 with rfl | h3; · simp
    · rcases eq_or_ne q 5 with rfl | h5; · simp
      · rcases eq_or_ne q 7 with rfl | h7 <;> simp [*]

/-- Nonrecord counterexample to `(G1)–(G2)` between `34020000` and `111132000`:
`optimalGeodesicCap 111132000 34020000 111132000 = 300`, whereas
`geodesicCap (greedyGeodesic 111132000 34020000 111132000) = 288`. -/
theorem greedy_counterexample :
    34020000 = 2 ^ 5 * 3 ^ 5 * 5 ^ 4 * 7 ∧ 111132000 = 2 ^ 5 * 3 ^ 4 * 5 ^ 3 * 7 ^ 3 ∧
      (34020000 : ℕ).divisors.card = 360 ∧ (111132000 : ℕ).divisors.card = 480 ∧
      optimalGeodesicCap 111132000 34020000 111132000 = 300 ∧
      geodesicCap (greedyGeodesic 111132000 34020000 111132000) = 288 := by
  obtain ⟨hdm, hfm⟩ := (by norm_num : (34020000 : ℕ) = 2^5*3^5*5^4*7^1) ▸ fourPrime_spec 5 5 4 1
  obtain ⟨hdn, hfn⟩ := (by norm_num : (111132000 : ℕ) = 2^5*3^4*5^3*7^3) ▸ fourPrime_spec 5 4 3 3
  obtain ⟨hdz1, hfz1⟩ := (by norm_num : (6804000 : ℕ) = 2^5*3^5*5^3*7^1) ▸ fourPrime_spec 5 5 3 1
  obtain ⟨hdz2, hfz2⟩ := (by norm_num : (47628000 : ℕ) = 2^5*3^5*5^3*7^2) ▸ fourPrime_spec 5 5 3 2
  obtain ⟨hdz3, hfz3⟩ := (by norm_num : (15876000 : ℕ) = 2^5*3^4*5^3*7^2) ▸ fourPrime_spec 5 4 3 2
  obtain ⟨hdw1, _⟩ := (by norm_num : (11340000 : ℕ) = 2^5*3^4*5^4*7^1) ▸ fourPrime_spec 5 4 4 1
  obtain ⟨hdw2, _⟩ := (by norm_num : (79380000 : ℕ) = 2^5*3^4*5^4*7^2) ▸ fourPrime_spec 5 4 4 2
  have hlen_mn : geodesicLength 34020000 111132000 = 4 := by
    have hsub : (34020000 : ℕ).primeFactors ∪ (111132000 : ℕ).primeFactors ⊆ {2, 3, 5, 7} := by
      intro q hq; rcases Finset.mem_union.mp hq with hq | hq <;>
        rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hq
      · rw [hfm, fourPrime_fac_apply] at hq; split_ifs at hq <;> simp_all
      · rw [hfn, fourPrime_fac_apply] at hq; split_ifs at hq <;> simp_all
    rw [geodesicLength_eq_sum_dist_of_subset hsub]; simp [hfm, hfn, Nat.dist]
  have hp3 : (3 : ℕ).Prime := by decide
  have hp5 : (5 : ℕ).Prime := by decide
  have hp7 : (7 : ℕ).Prime := by decide
  have hopt_path : IsAdmissibleGeodesic 111132000 34020000 111132000
      [34020000, 11340000, 79380000, 15876000, 111132000] := by
    rw [isAdmissibleGeodesic_iff, isExponentGeodesic_iff]
    refine ⟨⟨by norm_num, by norm_num, rfl, rfl, ?_, by simp [hlen_mn]⟩, by simp⟩
    simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, isPrimeStep_iff]
    exact ⟨⟨by norm_num, by norm_num, 3, hp3, Or.inr (by norm_num)⟩,
      ⟨by norm_num, by norm_num, 7, hp7, Or.inl (by norm_num)⟩,
      ⟨by norm_num, by norm_num, 5, hp5, Or.inr (by norm_num)⟩,
      ⟨by norm_num, by norm_num, 7, hp7, Or.inl (by norm_num)⟩⟩
  have hopt_ge : 300 ≤ optimalGeodesicCap 111132000 34020000 111132000 :=
    (by simp [hdm, hdw1, hdw2, hdz3, hdn] :
      geodesicCap [34020000, 11340000, 79380000, 15876000, 111132000] = 300) ▸
      geodesicCap_le_optimalGeodesicCap hopt_path
  have hopt_le : optimalGeodesicCap 111132000 34020000 111132000 ≤ 300 := by
    rw [optimalGeodesicCap_le_iff]; intro γ hγ; rw [isAdmissibleGeodesic_iff] at hγ
    obtain ⟨hgeo, hadm⟩ := hγ; have hlen : γ.length = 5 := by rw [hgeo.length_eq, hlen_mn]
    cases γ with | nil => simp at hlen | cons a rest =>
      cases rest with | nil => simp at hlen | cons v tl =>
        have ha : a = 34020000 := Option.some.inj (by simpa using hgeo.head?_eq); subst ha
        have hmo := (List.isChain_cons_cons.mp hgeo.isChain_monotone).1
        have hv_le := hadm v (List.mem_cons_of_mem _ List.mem_cons_self)
        rw [isMonotoneStep_iff] at hmo
        rcases hmo with ⟨_, _, q, _, ⟨rfl, hlt⟩ | ⟨hdiv, hlt⟩⟩ <;>
          rw [hfm, hfn, fourPrime_fac_apply, fourPrime_fac_apply] at hlt
        · have hq7 : q = 7 := by split_ifs at hlt <;> simp_all
          subst hq7; omega
        · have hq35 : q = 3 ∨ q = 5 := by split_ifs at hlt <;> simp_all
          have hmem_v : v ∈ (34020000 :: v :: tl) := List.mem_cons_of_mem _ List.mem_cons_self
          rcases hq35 with rfl | rfl
          · have hv_eq : v = 11340000 := by omega
            exact (geodesicCap_le_of_mem hmem_v).trans (by rw [hv_eq, hdw1])
          · have hv_eq : v = 6804000 := by omega
            have hd_v : v.divisors.card = 288 := by rw [hv_eq, hdz1]
            exact (geodesicCap_le_of_mem hmem_v).trans (by omega)
  have hins_calc {z e₂ e₃ e₅ e₇ : ℕ}
      (hfz : z.factorization = Finsupp.single 2 e₂ + Finsupp.single 3 e₃ +
        Finsupp.single 5 e₅ + Finsupp.single 7 e₇)
      (he : e₂ = 5 ∧ 4 ≤ e₃ ∧ 3 ≤ e₅ ∧ e₇ < 3) :
      greedyFeasibleInsertions 111132000 z 111132000 = if z * 7 ≤ 111132000 then {7} else ∅ := by
    ext q; rw [mem_greedyFeasibleInsertions_iff, hfz, hfn, fourPrime_fac_apply, fourPrime_fac_apply]
    split_ifs <;> simp_all
  have hdel_calc {z e₂ e₃ e₅ e₇ : ℕ}
      (hfz : z.factorization = Finsupp.single 2 e₂ + Finsupp.single 3 e₃ +
        Finsupp.single 5 e₅ + Finsupp.single 7 e₇) (he : e₂ = 5 ∧ e₇ ≤ 3) :
      greedyAvailableDeletions z 111132000 =
        {q ∈ ({3, 5} : Finset ℕ) | (if q = 3 then 4 < e₃ else 3 < e₅)} := by
    ext q; rw [mem_greedyAvailableDeletions_iff, Finset.mem_filter, hfz, hfn,
      fourPrime_fac_apply, fourPrime_fac_apply]
    split_ifs <;> simp_all
  have hs0 : greedyStep 111132000 111132000 34020000 = 6804000 := by
    have hi0 : greedyFeasibleInsertions 111132000 34020000 111132000 = ∅ := by
      rw [hins_calc hfm ⟨rfl, by omega, by omega, by omega⟩]; norm_num
    have hd0 : greedyAvailableDeletions 34020000 111132000 = {3, 5} := by
      rw [hdel_calc hfm ⟨rfl, by omega⟩]; decide
    have hne0 : (greedyAvailableDeletions 34020000 111132000).Nonempty := by simp [hd0]
    rw [greedyStep_of_ins_empty_of_del_nonempty hi0 hne0,
      le_antisymm (Finset.max'_le _ _ _ fun x hx ↦ by rw [hd0] at hx; simp at hx; omega)
        (Finset.le_max' _ 5 (by simp [hd0]))]
  have hs1 : greedyStep 111132000 111132000 6804000 = 47628000 := by
    have hi1 : greedyFeasibleInsertions 111132000 6804000 111132000 = {7} := by
      rw [hins_calc hfz1 ⟨rfl, by omega, by omega, by omega⟩]; norm_num
    rw [greedyStep_of_ins_nonempty (by simp [hi1]), hi1, selectGreedyIns_singleton]
  have hs2 : greedyStep 111132000 111132000 47628000 = 15876000 := by
    have hi2 : greedyFeasibleInsertions 111132000 47628000 111132000 = ∅ := by
      rw [hins_calc hfz2 ⟨rfl, by omega, by omega, by omega⟩]; norm_num
    have hd2 : greedyAvailableDeletions 47628000 111132000 = {3} := by
      rw [hdel_calc hfz2 ⟨rfl, by omega⟩]; decide
    have hne2 : (greedyAvailableDeletions 47628000 111132000).Nonempty := by simp [hd2]
    rw [greedyStep_of_ins_empty_of_del_nonempty hi2 hne2]; simp_rw [hd2]; rw [Finset.max'_singleton]
  have hs3 : greedyStep 111132000 111132000 15876000 = 111132000 := by
    have hi3 : greedyFeasibleInsertions 111132000 15876000 111132000 = {7} := by
      rw [hins_calc hfz3 ⟨rfl, by omega, by omega, by omega⟩]; norm_num
    rw [greedyStep_of_ins_nonempty (by simp [hi3]), hi3, selectGreedyIns_singleton]
  have hgr_path : greedyGeodesic 111132000 34020000 111132000 =
      [34020000, 6804000, 47628000, 15876000, 111132000] := by
    rw [greedyGeodesic_of_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num), hs0,
      greedyGeodesic_of_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num), hs1,
      greedyGeodesic_of_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num), hs2,
      greedyGeodesic_of_ne (by norm_num) (by norm_num) (by norm_num) (by norm_num), hs3,
      greedyGeodesic_self]
  refine ⟨by norm_num, by norm_num, by omega, by omega, le_antisymm hopt_le hopt_ge, ?_⟩
  rw [hgr_path]; simp [hdm, hdz1, hdz2, hdz3, hdn]

end Papers.arxiv_2608_17045
