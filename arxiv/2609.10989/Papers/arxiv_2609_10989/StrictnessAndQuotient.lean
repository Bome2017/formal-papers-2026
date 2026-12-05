module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anamika Singh, Abhay Kumar Singh, "Data
   Protection in Function-Correcting Symbol-Pair Codes: Redundancy Bounds and Protection
   Profiles", arXiv:2609.10989 (v1), https://arxiv.org/abs/2609.10989. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10989.AlphaDistanceGraph

/-!
# Tradeoff Frontier, Strictness Transfer, Nested Subcodes, and Quotient Bounds

Formalization of the second half of Section 5 (`\label{sec:invariants}`) of Anamika Singh and
Abhay Kumar Singh, *"Data Protection in Function-Correcting Symbol-Pair Codes: Redundancy Bounds
and Protection Profiles"* (`arXiv:2609.10989v1`):

1. **Tradeoff frontier and Hamming–pair comparisons**: `linearCode_pair_tradeoff_achievable`,
   `linearCode_pair_tradeoff_impossible`, `linearCode_pair_tradeoff`,
   `pairGenProfile_le_hammingGenProfile_sub_one`, `hammingGenProfile_le_pairGenProfile_two_mul`,
   `disconnectionThreshold_sandwich` (with sharpness witnesses
   `disconnectionThreshold_sandwich_lower_witness` and
   `disconnectionThreshold_sandwich_upper_witness`), and `strictness_transfer_hamming_to_pair`.
2. **Nested subcode characterization and quotient bounds**:
   `pairGenSpan_subcode_of_servesAsPairFCSPC`, `exists_subcode_of_servesAsPairFCSPC`,
   `servesAsPairFCSPC_iff_exists_subcode`, `optRedundancyPair_le_sub_of_systematic_subcode`
   (with `counterexample_prop_nested`), `linearCode_redundancy_quotient_bound`, and
   `optRedundancyPair_ge_max_minLengthPairConst` (with `counterexample_thm_quotient_bound`).

## Main declarations

* `Papers.«arxiv-2609.10989».linearCode_pair_tradeoff_achievable`,
  `Papers.«arxiv-2609.10989».linearCode_pair_tradeoff_impossible`,
  `Papers.«arxiv-2609.10989».linearCode_pair_tradeoff`.
* `Papers.«arxiv-2609.10989».pairGenProfile_le_hammingGenProfile_sub_one`,
  `Papers.«arxiv-2609.10989».hammingGenProfile_le_pairGenProfile_two_mul`,
  `Papers.«arxiv-2609.10989».disconnectionThreshold_sandwich`,
  `Papers.«arxiv-2609.10989».disconnectionThreshold_sandwich_lower_witness`,
  `Papers.«arxiv-2609.10989».disconnectionThreshold_sandwich_upper_witness`,
  `Papers.«arxiv-2609.10989».strictness_transfer_hamming_to_pair`.
* `Papers.«arxiv-2609.10989».pairGenSpan_subcode_of_servesAsPairFCSPC`,
  `Papers.«arxiv-2609.10989».exists_subcode_of_servesAsPairFCSPC`,
  `Papers.«arxiv-2609.10989».servesAsPairFCSPC_iff_exists_subcode`,
  `Papers.«arxiv-2609.10989».optRedundancyPair_le_sub_of_systematic_subcode`,
  `Papers.«arxiv-2609.10989».counterexample_prop_nested`,
  `Papers.«arxiv-2609.10989».linearCode_redundancy_quotient_bound`,
  `Papers.«arxiv-2609.10989».optRedundancyPair_ge_max_minLengthPairConst`,
  `Papers.«arxiv-2609.10989».counterexample_thm_quotient_bound`.

## Source correspondence

* `\label{thm:pair-tradeoff}`: `linearCode_pair_tradeoff_achievable`,
  `linearCode_pair_tradeoff_impossible`, `linearCode_pair_tradeoff`.
* `\label{prop:gamma-ham-pair}`: `pairGenProfile_le_hammingGenProfile_sub_one`,
  `hammingGenProfile_le_pairGenProfile_two_mul`.
* `\label{cor:threshold-sandwich}`: `disconnectionThreshold_sandwich`,
  `disconnectionThreshold_sandwich_lower_witness`,
  `disconnectionThreshold_sandwich_upper_witness`.
* `\label{cor:strictness-transfer}`: `strictness_transfer_hamming_to_pair`.
* `\label{prop:nested}`: `pairGenSpan_subcode_of_servesAsPairFCSPC`,
  `exists_subcode_of_servesAsPairFCSPC`, `servesAsPairFCSPC_iff_exists_subcode`,
  `optRedundancyPair_le_sub_of_systematic_subcode`, `counterexample_prop_nested`.
* `\label{thm:quotient-bound}`: `linearCode_redundancy_quotient_bound`,
  `optRedundancyPair_ge_max_minLengthPairConst`, `counterexample_thm_quotient_bound`.

## Formalization Notes

* `prop:nested` (`arXiv:2609.10989v1`): `r_p^f(k, d_d, d_f) ≤ min { n - k : ∃ H ⊊ C ... }`
  requires `C` to admit a systematic encoding `c` with `f` constant on `{x | c x ∈ H}`-cosets
  (`counterexample_prop_nested`; repaired in `optRedundancyPair_le_sub_of_systematic_subcode`).
* `thm:quotient-bound` (`arXiv:2609.10989v1`): for a linear `[n, k]_p` code `C` serving as a
  strict `(f : d_d, d_f)_p`-FCSPC with `γ = γ_C^p(d_f - 1)`, the quotient argument bounds `n - k`,
  whereas `r_p^f(k, d_d, d_f)` can be smaller when `|Im(f)| < q^{k - γ}`
  (`counterexample_thm_quotient_bound`; repaired in `linearCode_redundancy_quotient_bound` and
  `optRedundancyPair_ge_max_minLengthPairConst`).
-/

@[expose] public section

namespace Papers.arxiv_2609_10989

open TauCeti Finset

/-! ### 1. Tradeoff Theorem, Metric Comparison, Threshold Sandwich, and Strictness Transfer -/

section TradeoffAndComparison

private def prefixSum {E : ℕ} (m : Fin E → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => prefixSum m j + if h : j < E then m ⟨j, h⟩ else 0

private lemma prefixSum_mono {E : ℕ} (m : Fin E → ℕ) {a b : ℕ} (hab : a ≤ b) :
    prefixSum m a ≤ prefixSum m b := by
  induction b with
  | zero => obtain rfl : a = 0 := Nat.le_zero.mp hab; exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (Nat.le_add_right _ _)

private lemma prefixSum_eq_sum {E : ℕ} (m : Fin E → ℕ) : prefixSum m E = ∑ i : Fin E, m i := by
  induction E with
  | zero => rfl
  | succ E ih =>
    rw [prefixSum, dite_eq_left_of_eq_true (eq_true (Nat.lt_succ_self E)), Fin.sum_univ_castSucc]
    have hcast : ∀ k ≤ E, prefixSum (fun i : Fin E ↦ m i.castSucc) k = prefixSum m k := by
      intro k hk; induction k with
      | zero => rfl
      | succ k ihk =>
        rw [prefixSum, prefixSum, ihk (by omega),
          dite_eq_left_of_eq_true (eq_true (by omega : k < E)),
          dite_eq_left_of_eq_true (eq_true (by omega : k < E + 1))]; rfl
    rw [← hcast E le_rfl, ih (fun i : Fin E ↦ m i.castSucc)]; rfl

private lemma exists_prefixSum_interval {E : ℕ} (m : Fin E → ℕ) {t : ℕ} (ht : t < prefixSum m E) :
    ∃ i : Fin E, prefixSum m i.1 ≤ t ∧ t < prefixSum m (i.1 + 1) := by
  have hE : 0 < E := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp [prefixSum] at ht
  let S : Finset (Fin E) := Finset.univ.filter fun i : Fin E ↦ prefixSum m i.1 ≤ t
  have hS : S.Nonempty := ⟨⟨0, hE⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [prefixSum]⟩⟩
  obtain ⟨i, hi_mem, hi_max⟩ := Finset.exists_max_image S Fin.val hS
  refine ⟨i, (Finset.mem_filter.mp hi_mem).2, ?_⟩
  by_contra hge; have hle : prefixSum m (i.1 + 1) ≤ t := by omega
  by_cases hiE : i.1 + 1 < E
  · have hmax : i.1 + 1 ≤ i.1 :=
      hi_max ⟨i.1 + 1, hiE⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    omega
  · have heq : i.1 + 1 = E := by omega
    rw [heq] at hle; omega

/-- Achievability direction of the strict-protection tradeoff (`\label{thm:pair-tradeoff}`): if
`minPairDist C < d_f` and every fibre of `f` has cardinality divisible by
`q ^ pairGenProfile C (d_f - 1)`, then `C` serves as an `(f : d_p(C), d_f)_p`-FCSPC. -/
theorem linearCode_pair_tradeoff_achievable {n : ℕ} {F β : Type*} [Field F] [Fintype F]
    [DecidableEq F] (C : LinearCode F (Fin n)) {f : (Fin (Module.finrank F C) → F) → β}
    {d_f : ℕ} (hd : minPairDist (C : Set (Fin n → F)) < d_f)
    (hdiv : ∀ a ∈ Set.range f,
      Fintype.card F ^ pairGenProfile C (d_f - 1) ∣
        Nat.card {x : Fin (Module.finrank F C) → F // f x = a}) :
    ServesAsPairFCSPC (C : Set (Fin n → F)) f (minPairDist (C : Set (Fin n → F))) d_f := by
  classical
  let k := Module.finrank F C; let q := Fintype.card F; let γ := pairGenProfile C (d_f - 1)
  by_cases hC : C = ⊥
  · have hk0 : k = 0 := by simp [k, hC]
    refine ⟨fun _ ↦ 0, ⟨fun _ _ _ ↦ by ext i; exact Fin.elim0 (Fin.cast hk0 i),
      fun ⟨u, hu⟩ ↦ ⟨fun i ↦ Fin.elim0 (Fin.cast hk0 i),
        Subtype.ext ((Submodule.mem_bot F).mp (hC ▸ hu)).symm⟩⟩,
      fun _ _ hne ↦ absurd (by ext i; exact Fin.elim0 (Fin.cast hk0 i)) hne,
      fun _ _ hne ↦ absurd (congrArg f (by ext i; exact Fin.elim0 (Fin.cast hk0 i))) hne⟩
  · let E := Nat.card (Set.range f)
    have : Finite (Set.range f) :=
      Finite.of_surjective (fun x ↦ ⟨f x, x, rfl⟩) (fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩)
    obtain ⟨a⟩ := Finite.card_eq.mp (show Nat.card (Fin E) = Nat.card (Set.range f) by simp [E])
    let S := q ^ γ; have hS_pos : 0 < S := pow_pos Fintype.card_pos _
    have hm_ex : ∀ i : Fin E, ∃ m : ℕ, Nat.card {x : Fin k → F // f x = (a i).1} = m * S :=
      fun i ↦ by obtain ⟨m, hm⟩ := hdiv (a i).1 (a i).2; exact ⟨m, by rw [hm, mul_comm]⟩
    choose m hm using hm_ex
    have hsum_fib : (∑ i : Fin E, Nat.card {x : Fin k → F // f x = (a i).1}) = q ^ k := by
      have hbij : (Σ i : Fin E, {x : Fin k → F // f x = (a i).1}) ≃ (Fin k → F) :=
        { toFun := fun ⟨_, x⟩ ↦ x.1
          invFun := fun x ↦ ⟨a.symm ⟨f x, x, rfl⟩,
            ⟨x, (congrArg Subtype.val (a.apply_symm_apply ⟨f x, x, rfl⟩)).symm⟩⟩
          left_inv := fun ⟨i, x, hx⟩ ↦ by
            obtain rfl : a.symm ⟨f x, x, rfl⟩ = i := a.injective (Subtype.ext
              ((congrArg Subtype.val (a.apply_symm_apply ⟨f x, x, rfl⟩)).trans hx))
            rfl
          right_inv := fun _ ↦ rfl }
      have hcard_fn : Nat.card (Fin k → F) = q ^ k := by
        rw [Nat.card_fun]; simp only [Nat.card_eq_fintype_card, Fintype.card_fin, q]
      rw [← hcard_fn, ← Nat.card_congr hbij, Nat.card_sigma]
    have hM_eq : prefixSum m E = q ^ (k - γ) := by
      rw [prefixSum_eq_sum]
      have h1 : (∑ i : Fin E, m i) * S = q ^ k := by
        rw [← hsum_fib, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ (hm i).symm
      have h2 : q ^ (k - γ) * S = q ^ k := by
        dsimp only [S]; rw [← pow_add, Nat.sub_add_cancel (pairGenProfile_le_finrank C (d_f - 1))]
      exact Nat.eq_of_mul_eq_mul_right hS_pos (h1.trans h2.symm)
    let G := alphaPairGraph (C : Set (Fin n → F)) (d_f - 1)
    have : Finite C := Nat.finite_of_card_ne_zero
      (by rw [natCard_module_eq_pow_finrank (F := F) (V := C)]; positivity)
    have : Finite G.ConnectedComponent :=
      Finite.of_surjective G.connectedComponentMk Quot.mk_surjective
    let eComp : G.ConnectedComponent ≃ Fin (prefixSum m E) := Finite.equivFinOfCardEq
      (by rw [hM_eq]; exact natCard_connectedComponents_alphaPairGraph C (d_f - 1))
    let B : Fin E → Set C := fun i ↦
      {u : C | prefixSum m i.1 ≤ (eComp (G.connectedComponentMk u)).1 ∧
        (eComp (G.connectedComponentMk u)).1 < prefixSum m (i.1 + 1)}
    refine servesAsPairFCSPC_of_component_partition rfl hd a B ?_ ?_ ?_ ?_
    · intro i j hij; rw [Set.disjoint_left]; intro u hui huj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hmono : prefixSum m (i.1 + 1) ≤ prefixSum m j.1 :=
          prefixSum_mono m (Nat.succ_le_of_lt hlt)
        change prefixSum m i.1 ≤ _ ∧ _ < prefixSum m (i.1 + 1) at hui
        change prefixSum m j.1 ≤ _ ∧ _ < prefixSum m (j.1 + 1) at huj; omega
      · have hmono : prefixSum m (j.1 + 1) ≤ prefixSum m i.1 :=
          prefixSum_mono m (Nat.succ_le_of_lt hgt)
        change prefixSum m i.1 ≤ _ ∧ _ < prefixSum m (i.1 + 1) at hui
        change prefixSum m j.1 ≤ _ ∧ _ < prefixSum m (j.1 + 1) at huj; omega
    · rw [Set.eq_univ_iff_forall]; intro u
      obtain ⟨i, hi⟩ := exists_prefixSum_interval m (eComp (G.connectedComponentMk u)).2
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    · intro i u v hreach hu
      have heq : G.connectedComponentMk u = G.connectedComponentMk v :=
        SimpleGraph.ConnectedComponent.eq.mpr hreach
      change prefixSum m i.1 ≤ (eComp (G.connectedComponentMk v)).1 ∧
        (eComp (G.connectedComponentMk v)).1 < prefixSum m (i.1 + 1)
      rw [← heq]; exact hu
    · intro i
      have hlt_fn : ∀ t : Fin (m i), prefixSum m i.1 + t.1 < prefixSum m E := fun t ↦ by
        have hmono : prefixSum m (i.1 + 1) ≤ prefixSum m E :=
          prefixSum_mono m (Nat.succ_le_of_lt i.2)
        have ht : t.1 < m i := t.2
        have hstep : prefixSum m (i.1 + 1) = prefixSum m i.1 + m i := by
          rw [prefixSum, dite_eq_left_of_eq_true (eq_true i.2)]
        omega
      let Si : Set G.ConnectedComponent :=
        {comp : G.ConnectedComponent | prefixSum m i.1 ≤ (eComp comp).1 ∧
          (eComp comp).1 < prefixSum m (i.1 + 1)}
      have hB_eqv : B i ≃ Σ comp : Si, comp.1.supp :=
        { toFun := fun ⟨u, hu⟩ ↦ ⟨⟨G.connectedComponentMk u, hu⟩, ⟨u, rfl⟩⟩
          invFun := fun ⟨⟨comp, hcomp⟩, ⟨u, hu⟩⟩ ↦ ⟨u, by
            change u ∈ comp.supp at hu; rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hu
            change prefixSum m i.1 ≤ (eComp (G.connectedComponentMk u)).1 ∧
              (eComp (G.connectedComponentMk u)).1 < prefixSum m (i.1 + 1)
            rw [hu]; exact hcomp⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨⟨comp, _⟩, ⟨u, hu⟩⟩ ↦ by
            have hu' : G.connectedComponentMk u = comp :=
              (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hu
            cases hu'
            rfl }
      have hSi_eqv : Si ≃ Fin (m i) :=
        { toFun := fun ⟨comp, _, _⟩ ↦ ⟨(eComp comp).1 - prefixSum m i.1, by
            have hstep : prefixSum m (i.1 + 1) = prefixSum m i.1 + m i := by
              rw [prefixSum, dite_eq_left_of_eq_true (eq_true i.2)]
            omega⟩
          invFun := fun t ↦ ⟨eComp.symm ⟨prefixSum m i.1 + t.1, hlt_fn t⟩, by
            change prefixSum m i.1 ≤ (eComp (eComp.symm _)).1 ∧
              (eComp (eComp.symm _)).1 < prefixSum m (i.1 + 1)
            rw [eComp.apply_symm_apply]
            have hstep : prefixSum m (i.1 + 1) = prefixSum m i.1 + m i := by
              rw [prefixSum, dite_eq_left_of_eq_true (eq_true i.2)]
            have ht : t.1 < m i := t.2
            exact ⟨Nat.le_add_right _ _, by dsimp only; omega⟩⟩
          left_inv := fun ⟨comp, h1, h2⟩ ↦ Subtype.ext (eComp.injective (Fin.ext (by
            have hidx_lt : prefixSum m i.1 + ((eComp comp).1 - prefixSum m i.1) <
                prefixSum m E := by
              have hmono : prefixSum m (i.1 + 1) ≤ prefixSum m E :=
                prefixSum_mono m (Nat.succ_le_of_lt i.2)
              omega
            change (eComp (eComp.symm ⟨prefixSum m i.1 + ((eComp comp).1 - prefixSum m i.1),
              hidx_lt⟩)).1 = (eComp comp).1
            rw [eComp.apply_symm_apply]; dsimp only; omega)))
          right_inv := fun t ↦ Fin.ext (by
            change (eComp (eComp.symm ⟨prefixSum m i.1 + t.1, hlt_fn t⟩)).1 - prefixSum m i.1 = t.1
            rw [eComp.apply_symm_apply]; dsimp only; omega) }
      have : Finite Si := Finite.of_equiv (Fin (m i)) hSi_eqv.symm
      have : ∀ comp : Si, Finite comp.1.supp := fun _ ↦ Subtype.finite
      rw [Nat.card_congr hB_eqv, Nat.card_sigma]
      have hsum_eq : (∑ comp : Si, Nat.card comp.1.supp) = m i * S := by
        have hconst : ∀ comp : Si, Nat.card comp.1.supp = S :=
          fun comp ↦ natCard_connectedComponent_alphaPairGraph C (d_f - 1) comp.1
        simp_rw [hconst, Finset.sum_const, smul_eq_mul, Finset.card_univ,
          ← Nat.card_eq_fintype_card, Nat.card_congr hSi_eqv, Nat.card_eq_fintype_card,
          Fintype.card_fin]
      rw [hsum_eq, hm i]

/-- Impossibility direction of the strict-protection tradeoff (`\label{thm:pair-tradeoff}`): if `f`
is non-constant and `disconnectionThreshold C + 1 < d_f`, then `C` cannot serve as an
`(f : d_d, d_f)_p`-FCSPC. -/
theorem linearCode_pair_tradeoff_impossible {n : ℕ} {F β : Type*} [Field F] [DecidableEq F]
    (C : LinearCode F (Fin n)) {f : (Fin (Module.finrank F C) → F) → β}
    {d_d d_f : ℕ} (hnc : ∃ x₁ x₂ : Fin (Module.finrank F C) → F, f x₁ ≠ f x₂)
    (hthresh : disconnectionThreshold C + 1 < d_f) :
    ¬ ServesAsPairFCSPC (C : Set (Fin n → F)) f d_d d_f := by
  obtain ⟨x₁, x₂, hne⟩ := hnc
  have hC : C ≠ ⊥ := fun hbot ↦
    hne (congrArg f (by ext i; exact Fin.elim0 (Fin.cast (by simp [hbot]) i)))
  have hprof : pairGenProfile C (d_f - 1) = Module.finrank F C :=
    (disconnectionThreshold_lt_iff hC (d_f - 1)).mp (by omega)
  have hconn : (alphaPairGraph (C : Set (Fin n → F)) (d_f - 1)).Connected := by
    by_contra hnot
    have hlt := (not_connected_alphaPairGraph_iff C (d_f - 1)).2.mp
      ((not_connected_alphaPairGraph_iff C (d_f - 1)).1.mp hnot)
    omega
  exact not_strict_fcspc_of_connected hconn ⟨x₁, x₂, hne⟩ (by omega)

/-- **Strict-protection tradeoff theorem** (`\label{thm:pair-tradeoff}`): complete characterization
of strict protection parameters `(d_d, d_f)` for a linear code `C` with `d_d = d_p(C)`. -/
theorem linearCode_pair_tradeoff {n : ℕ} {F β : Type*} [Field F] [Fintype F] [DecidableEq F]
    (C : LinearCode F (Fin n)) :
    (∀ (f : (Fin (Module.finrank F C) → F) → β) (d_f : ℕ),
      minPairDist (C : Set (Fin n → F)) < d_f →
      d_f ≤ disconnectionThreshold C + 1 →
      Nat.card (Set.range f) ≤
        Fintype.card F ^ (Module.finrank F C - pairGenProfile C (d_f - 1)) →
      (∀ a ∈ Set.range f,
        Fintype.card F ^ pairGenProfile C (d_f - 1) ∣
          Nat.card {x : Fin (Module.finrank F C) → F // f x = a}) →
      ServesAsPairFCSPC (C : Set (Fin n → F)) f (minPairDist (C : Set (Fin n → F))) d_f) ∧
    (∀ (f : (Fin (Module.finrank F C) → F) → β) (d_d d_f : ℕ),
      (∃ x₁ x₂ : Fin (Module.finrank F C) → F, f x₁ ≠ f x₂) →
      disconnectionThreshold C + 1 < d_f →
      ¬ ServesAsPairFCSPC (C : Set (Fin n → F)) f d_d d_f) :=
  ⟨fun _ _ hd _ _ hdiv ↦ linearCode_pair_tradeoff_achievable C hd hdiv,
   fun _ _ _ hnc hth ↦ linearCode_pair_tradeoff_impossible C hnc hth⟩

/-- Pair-to-Hamming generation profile inequality (`\label{prop:gamma-ham-pair}`): for `α ≤ n - 1`,
`γ_C^p(α) ≤ γ_C^H(α - 1)`. -/
theorem pairGenProfile_le_hammingGenProfile_sub_one {n : ℕ} {F : Type*} [DivisionRing F]
    [DecidableEq F] (C : LinearCode F (Fin n)) {α : ℕ} (hα : α ≤ n - 1) :
    pairGenProfile C α ≤ hammingGenProfile C (α - 1) := by
  rcases Nat.eq_zero_or_pos α with rfl | hα_pos
  · simp
  · rw [pairGenProfile_def, hammingGenProfile_def]
    refine Submodule.finrank_mono (Submodule.span_mono fun c hc ↦ ?_)
    rw [mem_pairGenSet] at hc; rw [mem_hammingGenSet]
    have hc0 : c.1 ≠ 0 := (bSymbolWeight_pos_iff (by omega)).mp hc.1
    have hH_pos : 0 < hammingNorm c.1 := Nat.pos_of_ne_zero (hammingNorm_ne_zero_iff.mpr hc0)
    have hH_lt : hammingNorm c.1 < n := by
      by_contra hge
      have hle := hammingNorm_le_card_fintype (x := c.1); simp only [Fintype.card_fin] at hle
      have heq : hammingDist c.1 0 = n := by rw [hammingDist_zero_right]; omega
      have hP := bSymbolDist_eq_of_hammingDist_eq heq; rw [bSymbolDist_zero_right] at hP; omega
    have hcb := hammingDist_add_one_le_bSymbolDist (x := c.1) (y := 0)
      (by simpa using hH_pos) (by simpa using hH_lt)
    rw [hammingDist_zero_right, bSymbolDist_zero_right] at hcb; exact ⟨hH_pos, by omega⟩

/-- Hamming-to-pair generation profile inequality (`\label{prop:gamma-ham-pair}`):
`γ_C^H(β) ≤ γ_C^p(2 * β)`. -/
theorem hammingGenProfile_le_pairGenProfile_two_mul {n : ℕ} {F : Type*} [DivisionRing F]
    [DecidableEq F] (C : LinearCode F (Fin n)) (β : ℕ) :
    hammingGenProfile C β ≤ pairGenProfile C (2 * β) := by
  rw [hammingGenProfile_def, pairGenProfile_def]
  refine Submodule.finrank_mono (Submodule.span_mono fun c hc ↦ ?_)
  rw [mem_hammingGenSet] at hc; rw [mem_pairGenSet]
  have hc0 : c.1 ≠ 0 := hammingNorm_ne_zero_iff.mp (Nat.ne_of_gt hc.1)
  have hcb := bSymbolDist_le_two_mul_hammingDist c.1 0
  rw [bSymbolDist_zero_right, hammingDist_zero_right] at hcb
  exact ⟨(bSymbolWeight_pos_iff (by omega)).mpr hc0, by omega⟩

/-- **Threshold sandwich corollary** (`\label{cor:threshold-sandwich}`): for `C ≠ ⊥` with
`α_H^*(C) + 1 ≤ n - 1`, `α_H^*(C) + 1 ≤ α_p^*(C) ≤ 2 * α_H^*(C) + 1`. -/
theorem disconnectionThreshold_sandwich {n : ℕ} {F : Type*} [DivisionRing F] [DecidableEq F]
    {C : LinearCode F (Fin n)} (hC : C ≠ ⊥)
    (hle : hammingDisconnectionThreshold C + 1 ≤ n - 1) :
    hammingDisconnectionThreshold C + 1 ≤ disconnectionThreshold C ∧
      disconnectionThreshold C ≤ 2 * hammingDisconnectionThreshold C + 1 := by
  constructor
  · rw [le_disconnectionThreshold_iff hC]
    have h1 := pairGenProfile_le_hammingGenProfile_sub_one C hle
    have h2 : hammingGenProfile C (hammingDisconnectionThreshold C) < Module.finrank F C :=
      (le_hammingDisconnectionThreshold_iff hC _).mp le_rfl
    simpa using h1.trans_lt h2
  · have hlt : disconnectionThreshold C < 2 * (hammingDisconnectionThreshold C + 1) := by
      rw [disconnectionThreshold_lt_iff hC]
      refine le_antisymm (pairGenProfile_le_finrank C _) ?_
      have h1 : hammingGenProfile C (hammingDisconnectionThreshold C + 1) = Module.finrank F C :=
        (hammingDisconnectionThreshold_lt_iff hC _).mp (Nat.lt_succ_self _)
      have h2 := hammingGenProfile_le_pairGenProfile_two_mul C (hammingDisconnectionThreshold C + 1)
      omega
    omega

private lemma span_singleton_threshold_aux {n : ℕ} {F : Type*} [DivisionRing F]
    (w : (Fin n → F) → ℕ) (hw0 : w 0 = 0) (hw : ∀ {a : F}, a ≠ 0 → ∀ z, w (a • z) = w z)
    {v : Fin n → F} (hv : v ≠ 0) (hw_pos : 0 < w v)
    (hle_iff : ∀ α, α ≤ sSup {β : ℕ | Module.finrank F
      (Submodule.span F {c : Submodule.span F {v} | 0 < w c.1 ∧ w c.1 ≤ β}) <
      Module.finrank F (Submodule.span F {v})} ↔
      Module.finrank F (Submodule.span F {c : Submodule.span F {v} | 0 < w c.1 ∧ w c.1 ≤ α}) <
        Module.finrank F (Submodule.span F {v}))
    (hlt_iff : ∀ α, sSup {β : ℕ | Module.finrank F
      (Submodule.span F {c : Submodule.span F {v} | 0 < w c.1 ∧ w c.1 ≤ β}) <
      Module.finrank F (Submodule.span F {v})} < α ↔
      Module.finrank F (Submodule.span F {c : Submodule.span F {v} | 0 < w c.1 ∧ w c.1 ≤ α}) =
        Module.finrank F (Submodule.span F {v})) :
    sSup {β : ℕ | Module.finrank F
      (Submodule.span F {c : Submodule.span F {v} | 0 < w c.1 ∧ w c.1 ≤ β}) <
      Module.finrank F (Submodule.span F {v})} = w v - 1 := by
  have hdim : Module.finrank F (Submodule.span F {v}) = 1 := finrank_span_singleton hv
  have hlt : sSup {β : ℕ | Module.finrank F
      (Submodule.span F {c : Submodule.span F {v} | 0 < w c.1 ∧ w c.1 ≤ β}) <
      Module.finrank F (Submodule.span F {v})} < w v := by
    rw [hlt_iff, hdim]
    have hspan : Submodule.span F {c : Submodule.span F {v} | 0 < w c.1 ∧ w c.1 ≤ w v} = ⊤ := by
      rw [eq_top_iff]; intro u _; obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp u.2
      rw [show u = a • ⟨v, Submodule.subset_span (Set.mem_singleton v)⟩ from Subtype.ext ha.symm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨hw_pos, le_rfl⟩)
    rw [hspan, finrank_top, hdim]
  have hge : w v - 1 ≤ sSup {β : ℕ | Module.finrank F
      (Submodule.span F {c : Submodule.span F {v} | 0 < w c.1 ∧ w c.1 ≤ β}) <
      Module.finrank F (Submodule.span F {v})} := by
    rw [hle_iff, hdim]
    have hempty : {c : Submodule.span F {v} | 0 < w c.1 ∧ w c.1 ≤ w v - 1} = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro hu_pos; obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp u.2
      have ha0 : a ≠ 0 := fun h ↦ by
        rw [h, zero_smul] at ha; rw [← ha, hw0] at hu_pos; exact lt_irrefl 0 hu_pos
      rw [← ha, hw ha0 v]; omega
    rw [hempty, Submodule.span_empty, finrank_bot]; omega
  omega

private lemma disconnectionThreshold_span_singleton {n : ℕ} {F : Type*} [DivisionRing F]
    [DecidableEq F] {v : Fin n → F} (hv : v ≠ 0) :
    disconnectionThreshold (Submodule.span F {v}) = bSymbolWeight 2 v - 1 := by
  let C : LinearCode F (Fin n) := Submodule.span F {v}
  have hC : C ≠ ⊥ := fun hbot ↦ hv ((Submodule.mem_bot F).mp
    (hbot ▸ Submodule.subset_span (Set.mem_singleton v)))
  exact span_singleton_threshold_aux (bSymbolWeight 2) (bSymbolWeight_zero 2 n)
    (fun ha z ↦ bSymbolWeight_smul_eq_of_ne_zero ha z) hv
    ((bSymbolWeight_pos_iff (by omega)).mpr hv)
    (le_disconnectionThreshold_iff hC) (disconnectionThreshold_lt_iff hC)

private lemma hammingDisconnectionThreshold_span_singleton {n : ℕ} {F : Type*} [DivisionRing F]
    [DecidableEq F] {v : Fin n → F} (hv : v ≠ 0) :
    hammingDisconnectionThreshold (Submodule.span F {v}) = hammingNorm v - 1 := by
  let C : LinearCode F (Fin n) := Submodule.span F {v}
  have hC : C ≠ ⊥ := fun hbot ↦ hv ((Submodule.mem_bot F).mp
    (hbot ▸ Submodule.subset_span (Set.mem_singleton v)))
  exact span_singleton_threshold_aux hammingNorm hammingNorm_zero
    (fun ha z ↦ by rw [hammingNorm, hammingNorm]; congr 1; ext i; simp [ha]) hv
    (Nat.pos_of_ne_zero (hammingNorm_ne_zero_iff.mpr hv))
    (le_hammingDisconnectionThreshold_iff hC) (hammingDisconnectionThreshold_lt_iff hC)

/-- Lower-bound sharpness witness for `cor:threshold-sandwich`. -/
theorem disconnectionThreshold_sandwich_lower_witness :
    let C : LinearCode (ZMod 2) (Fin 4) := Submodule.span (ZMod 2) {![1, 1, 1, 0]}
    C ≠ ⊥ ∧ hammingDisconnectionThreshold C + 1 ≤ 4 - 1 ∧
      disconnectionThreshold C = hammingDisconnectionThreshold C + 1 := by
  intro C; have hv : (![1, 1, 1, 0] : Fin 4 → ZMod 2) ≠ 0 := by decide
  have hC : C ≠ ⊥ := fun hbot ↦ hv ((Submodule.mem_bot (ZMod 2)).mp
    (hbot ▸ Submodule.subset_span (Set.mem_singleton _)))
  have hP : disconnectionThreshold C = 3 := by
    dsimp only [C]
    rw [disconnectionThreshold_span_singleton hv, ← symbolPairWeight_eq_bSymbolWeight]
    decide
  have hH : hammingDisconnectionThreshold C = 2 := by
    dsimp only [C]; rw [hammingDisconnectionThreshold_span_singleton hv]; decide
  exact ⟨hC, by omega, by omega⟩

/-- Upper-bound sharpness witness for `cor:threshold-sandwich`. -/
theorem disconnectionThreshold_sandwich_upper_witness :
    let C : LinearCode (ZMod 2) (Fin 6) := Submodule.span (ZMod 2) {![1, 0, 1, 0, 0, 0]}
    C ≠ ⊥ ∧ hammingDisconnectionThreshold C + 1 ≤ 6 - 1 ∧
      disconnectionThreshold C = 2 * hammingDisconnectionThreshold C + 1 := by
  intro C; have hv : (![1, 0, 1, 0, 0, 0] : Fin 6 → ZMod 2) ≠ 0 := by decide
  have hC : C ≠ ⊥ := fun hbot ↦ hv ((Submodule.mem_bot (ZMod 2)).mp
    (hbot ▸ Submodule.subset_span (Set.mem_singleton _)))
  have hP : disconnectionThreshold C = 3 := by
    dsimp only [C]
    rw [disconnectionThreshold_span_singleton hv, ← symbolPairWeight_eq_bSymbolWeight]
    decide
  have hH : hammingDisconnectionThreshold C = 1 := by
    dsimp only [C]; rw [hammingDisconnectionThreshold_span_singleton hv]; decide
  exact ⟨hC, by omega, by omega⟩

/-- **Strictness transfer corollary** (`\label{cor:strictness-transfer}`): if `C` serves as a
strict `(f : d_d, d_f)_H`-FCC-DP with `d_f ≤ n - 1`, then `C` serves as a strict
`(f : d_d, d_f + 1)_p`-FCSPC and `q^{dim C - γ_C^p(d_f)} ≥ q^{dim C - γ_C^H(d_f - 1)}`. -/
theorem strictness_transfer_hamming_to_pair {n : ℕ} {F β : Type*} [Field F] [Fintype F]
    [DecidableEq F] (C : LinearCode F (Fin n)) {f : (Fin (Module.finrank F C) → F) → β}
    {d_d d_f : ℕ} (hH : ServesAsHammingFCC (C : Set (Fin n → F)) f d_d d_f)
    (hstrict : d_d < d_f) (hdf : d_f ≤ n - 1) :
    ServesAsPairFCSPC (C : Set (Fin n → F)) f d_d (d_f + 1) ∧
      Fintype.card F ^ (Module.finrank F C - hammingGenProfile C (d_f - 1)) ≤
        Fintype.card F ^ (Module.finrank F C - pairGenProfile C d_f) := by
  obtain ⟨c, hbij, hd, hf⟩ := hH
  refine ⟨⟨c, hbij, fun x₁ x₂ hne ↦ (hd x₁ x₂ hne).trans (hammingDist_le_bSymbolDist _ _),
    fun x₁ x₂ hne ↦ ?_⟩, ?_⟩
  · have hdist := hf x₁ x₂ hne; have hpos : 0 < hammingDist (c x₁).1 (c x₂).1 := by omega
    rcases eq_or_lt_of_le (hammingDist_le_card_fintype (x := (c x₁).1) (y := (c x₂).1)) with
        heq | hlt
    · simp only [Fintype.card_fin] at heq; rw [bSymbolDist_eq_of_hammingDist_eq heq]; omega
    · simp only [Fintype.card_fin] at hlt
      have hcb := hammingDist_add_one_le_bSymbolDist hpos hlt; omega
  · exact Nat.pow_le_pow_right Fintype.card_pos
      (Nat.sub_le_sub_left (pairGenProfile_le_hammingGenProfile_sub_one C hdf) _)

end TradeoffAndComparison

/-! ### 2. Nested Subcode Characterization, Quotient Bound, and Counterexamples -/

section NestedSubcodeAndQuotientBound

/-- Explicit nested-subcode witness (`\label{prop:nested}`): if a linear code `C ⊆ F_q^n` serves
as a strict `(f : d_d, d_f)_p`-FCSPC (`d_d < d_f`) for a non-constant `f` into any codomain `β`,
then the generated subcode `H = (Submodule.span F (pairGenSet C (d_f - 1))).map C.subtype`
satisfies `H < C`, `d_d ≤ minPairDist C`, and `d_f ≤ bSymbolWeight 2 v` for all `v ∈ C \ H`. -/
theorem pairGenSpan_subcode_of_servesAsPairFCSPC {n : ℕ} {F β : Type*} [Field F]
    [DecidableEq F] (C : LinearCode F (Fin n)) {f : (Fin (Module.finrank F C) → F) → β}
    {d_d d_f : ℕ} (hstrict : d_d < d_f)
    (hnc : ∃ x₁ x₂ : Fin (Module.finrank F C) → F, f x₁ ≠ f x₂)
    (hserv : ServesAsPairFCSPC (C : Set (Fin n → F)) f d_d d_f) :
    let H : LinearCode F (Fin n) := (Submodule.span F (pairGenSet C (d_f - 1))).map C.subtype
    H < C ∧
      d_d ≤ minPairDist (C : Set (Fin n → F)) ∧
      ∀ v ∈ C, v ∉ H → d_f ≤ bSymbolWeight 2 v := by
  intro H
  obtain ⟨c, hbij, hd, hf⟩ := hserv; obtain ⟨x₁, x₂, hne⟩ := hnc
  have hC : C ≠ ⊥ := fun hbot ↦
    hne (congrArg f (by ext i; exact Fin.elim0 (Fin.cast (by simp [hbot]) i)))
  obtain ⟨u₀, hu₀C, hu₀0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  have hmin : d_d ≤ minPairDist (C : Set (Fin n → F)) := by
    rw [minPairDist_eq_bSymbolMinDist, le_bSymbolMinDist_iff ⟨u₀, hu₀C, 0, C.zero_mem, hu₀0⟩]
    intro u hu v hv huv
    obtain ⟨y₁, hy₁⟩ := hbij.surjective ⟨u, hu⟩; obtain ⟨y₂, hy₂⟩ := hbij.surjective ⟨v, hv⟩
    have hd12 := hd y₁ y₂ (fun h ↦ huv (congrArg Subtype.val (hy₁.symm.trans (h ▸ hy₂))))
    rw [hy₁, hy₂] at hd12; exact hd12
  let Hsub : Submodule F C := Submodule.span F (pairGenSet C (d_f - 1))
  have hHsub_lt : Hsub < ⊤ := (not_connected_alphaPairGraph_iff C (d_f - 1)).1.mp
    (fun hconn ↦ not_strict_fcspc_of_connected hconn ⟨x₁, x₂, hne⟩ (by omega) ⟨c, hbij, hd, hf⟩)
  have hH_lt : H < C := by
    refine lt_of_le_of_ne (Submodule.map_subtype_le C Hsub) fun heq ↦ hHsub_lt.ne ?_
    rw [eq_top_iff]; intro u _
    have huH : u.1 ∈ H := by rw [heq]; exact u.2
    obtain ⟨w, hw, hwu⟩ := Submodule.mem_map.mp huH
    have hwu' : w = u := Subtype.ext hwu
    rw [← hwu']; exact hw
  refine ⟨hH_lt, hmin, fun v hv hvH ↦ ?_⟩
  by_contra hlt
  have hv0 : v ≠ 0 := fun h ↦ hvH (h ▸ H.zero_mem)
  have hv_mem : (⟨v, hv⟩ : C) ∈ pairGenSet C (d_f - 1) := by
    rw [mem_pairGenSet]
    exact ⟨(bSymbolWeight_pos_iff (by omega)).mpr hv0, by dsimp only; omega⟩
  exact hvH (Submodule.mem_map.mpr ⟨⟨v, hv⟩, Submodule.subset_span hv_mem, rfl⟩)

/-- Existential nested-subcode forward direction (`\label{prop:nested}`) for an arbitrary
codomain `β`. -/
theorem exists_subcode_of_servesAsPairFCSPC {n : ℕ} {F β : Type*} [Field F]
    [DecidableEq F] (C : LinearCode F (Fin n)) {f : (Fin (Module.finrank F C) → F) → β}
    {d_d d_f : ℕ} (hstrict : d_d < d_f)
    (hnc : ∃ x₁ x₂ : Fin (Module.finrank F C) → F, f x₁ ≠ f x₂)
    (hserv : ServesAsPairFCSPC (C : Set (Fin n → F)) f d_d d_f) :
    ∃ H : LinearCode F (Fin n), H < C ∧
      d_d ≤ minPairDist (C : Set (Fin n → F)) ∧
      ∀ v ∈ C, v ∉ H → d_f ≤ bSymbolWeight 2 v :=
  ⟨(Submodule.span F (pairGenSet C (d_f - 1))).map C.subtype,
    pairGenSpan_subcode_of_servesAsPairFCSPC C hstrict hnc hserv⟩

private def finEraseEquiv {k : ℕ} (idx0 : Fin k) : Fin k ≃ Unit ⊕ Fin (k - 1) where
  toFun i := if h : i = idx0 then Sum.inl () else
    Sum.inr ⟨if i.1 < idx0.1 then i.1 else i.1 - 1, by
      have hi := i.2; have hne : i.1 ≠ idx0.1 := fun heq ↦ h (Fin.ext heq); split_ifs <;> omega⟩
  invFun s := match s with
    | Sum.inl () => idx0
    | Sum.inr j => ⟨if j.1 < idx0.1 then j.1 else j.1 + 1, by have hj := j.2; split_ifs <;> omega⟩
  left_inv i := by
    dsimp only; by_cases h : i = idx0
    · subst h; simp
    · have hne : i.1 ≠ idx0.1 := fun heq ↦ h (Fin.ext heq)
      rw [dite_eq_right_of_eq_false (eq_false h)]; ext; dsimp only; split_ifs <;> omega
  right_inv s := by
    rcases s with ⟨⟩ | j
    · simp
    · rcases lt_or_ge j.1 idx0.1 with hlt | hge
      · have hne' : (⟨if j.1 < idx0.1 then j.1 else j.1 + 1,
            by have := j.2; split_ifs <;> omega⟩ : Fin k) ≠ idx0 := by
          intro h
          have hv := congrArg Fin.val h
          dsimp only at hv
          split_ifs at hv <;> omega
        dsimp only
        rw [dite_eq_right_of_eq_false (eq_false hne')]
        congr 1; ext; dsimp only
        simp [hlt]
      · have hne' : (⟨if j.1 < idx0.1 then j.1 else j.1 + 1,
            by have := j.2; split_ifs <;> omega⟩ : Fin k) ≠ idx0 := by
          intro h
          have hv := congrArg Fin.val h
          dsimp only at hv
          split_ifs at hv <;> omega
        dsimp only
        rw [dite_eq_right_of_eq_false (eq_false hne')]
        congr 1; ext; dsimp only
        simp [Nat.not_lt.mpr hge]
        omega

private lemma finEraseEquiv_self {k : ℕ} (idx0 : Fin k) :
    finEraseEquiv idx0 idx0 = Sum.inl () := by
  dsimp [finEraseEquiv]
  rw [dite_eq_left_of_eq_true (eq_true rfl)]

/-- **Nested-subcode equivalence** (`\label{prop:nested}`): a linear code `C ⊆ F_q^n` of dimension
`k` serves as a strict `(f : d_d, d_f)_p`-FCSPC (`d_d < d_f`) for some non-constant `f` into some
codomain `β : Type v` iff there is a proper subcode `H < C` with `d_p(C) ≥ d_d` and `w_p(v) ≥ d_f`
for every `v ∈ C \ H`. -/
theorem servesAsPairFCSPC_iff_exists_subcode.{u, v} {n : ℕ} {F : Type u} [Field F] [Finite F]
    [DecidableEq F] (C : LinearCode F (Fin n)) {d_d d_f : ℕ} (hstrict : d_d < d_f) :
    (∃ (β : Type v) (f : (Fin (Module.finrank F C) → F) → β),
      (∃ x₁ x₂ : Fin (Module.finrank F C) → F, f x₁ ≠ f x₂) ∧
      ServesAsPairFCSPC (C : Set (Fin n → F)) f d_d d_f) ↔
    (∃ H : LinearCode F (Fin n), H < C ∧
      d_d ≤ minPairDist (C : Set (Fin n → F)) ∧
      ∀ v ∈ C, v ∉ H → d_f ≤ bSymbolWeight 2 v) := by
  let _ := Fintype.ofFinite F
  refine ⟨fun ⟨_, f, hnc, hserv⟩ ↦ exists_subcode_of_servesAsPairFCSPC C hstrict hnc hserv,
    fun ⟨H, hHC, hmin, hwt⟩ ↦ ?_⟩
  let k := Module.finrank F C; let γ := pairGenProfile C (d_f - 1)
  have hsub_le : (Submodule.span F (pairGenSet C (d_f - 1))).map C.subtype ≤ H := by
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    intro u hu; rw [mem_pairGenSet] at hu; change u.1 ∈ H
    by_contra huH; have := hwt u.1 u.2 huH; omega
  have hγ_lt : γ < k := by
    have hmap := (Submodule.equivMapOfInjective C.subtype Subtype.val_injective
      (Submodule.span F (pairGenSet C (d_f - 1)))).finrank_eq
    have h1 : γ ≤ Module.finrank F H := by
      change Module.finrank F (Submodule.span F (pairGenSet C (d_f - 1))) ≤ Module.finrank F H
      rw [hmap]; exact Submodule.finrank_mono hsub_le
    exact h1.trans_lt (Submodule.finrank_lt_finrank_of_lt hHC)
  let idx0 : Fin k := ⟨γ, hγ_lt⟩
  let eF : F ≃ Fin (Fintype.card F) := Fintype.equivFin F
  let f : (Fin k → F) → ULift.{v} (Fin (Fintype.card F)) := fun x ↦ ULift.up (eF (x idx0))
  have hdiv : ∀ a ∈ Set.range f,
      Fintype.card F ^ γ ∣ Nat.card {x : Fin k → F // f x = a} := fun a _ ↦ by
    let eFin := finEraseEquiv idx0
    let eFib : {x : Fin k → F // f x = a} ≃ (Fin (k - 1) → F) :=
      { toFun := fun ⟨x, _⟩ j ↦ x (eFin.symm (Sum.inr j))
        invFun := fun y ↦ ⟨fun i ↦ match eFin i with
          | Sum.inl () => eF.symm a.down | Sum.inr j => y j, by
            dsimp only [f]
            rw [show eFin idx0 = Sum.inl () from finEraseEquiv_self idx0]
            simp⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          ext i; dsimp only
          rcases h : eFin i with ⟨⟩ | j
          · obtain rfl : i = idx0 := eFin.injective (h.trans (finEraseEquiv_self idx0).symm)
            have hx' : eF (x idx0) = a.down := congrArg ULift.down hx
            exact eF.symm_apply_eq.mpr hx'.symm
          · exact congrArg x (eFin.symm_apply_eq.mpr h.symm)
        right_inv := fun y ↦ by ext j; simp }
    rw [Nat.card_congr eFib, Nat.card_fun, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_fin]
    exact pow_dvd_pow _ (by omega)
  have hnc : ∃ x₁ x₂ : Fin k → F, f x₁ ≠ f x₂ :=
    ⟨0, fun i ↦ if i = idx0 then 1 else 0, by simp [f]⟩
  rcases lt_or_ge (minPairDist (C : Set (Fin n → F))) d_f with hmin_lt | hmin_ge
  · exact ⟨ULift.{v} (Fin (Fintype.card F)), f, hnc,
      (linearCode_pair_tradeoff_achievable C hmin_lt hdiv).mono_dd hmin⟩
  · let eC : (Fin k → F) ≃ₗ[F] C := (Module.finBasis F C).equivFun.symm
    refine ⟨ULift.{v} (Fin (Fintype.card F)), f, hnc, ⟨eC, eC.bijective, fun x₁ x₂ hne ↦ ?_,
      fun x₁ x₂ hne ↦ ?_⟩⟩
    · exact hmin.trans (bSymbolMinDist_le (b := 2) (eC x₁).2 (eC x₂).2
        (Subtype.val_injective.ne (eC.injective.ne hne)))
    · exact hmin_ge.trans (bSymbolMinDist_le (b := 2) (eC x₁).2 (eC x₂).2
        (Subtype.val_injective.ne (eC.injective.ne fun h ↦ hne (congrArg f h))))

private lemma bSymbolDist_comp_finCongr {m n : ℕ} (h : m = n) {F : Type*} [DecidableEq F]
    (x y : Fin n → F) :
    bSymbolDist 2 (x ∘ ⇑(finCongr h)) (y ∘ ⇑(finCongr h)) = bSymbolDist 2 x y := by
  subst h; rfl

/-- **Repaired nested-subcode redundancy upper bound** (`\label{prop:nested}`): if `C ≤ F_q^n` is a
linear code admitting a systematic encoding `c : (Fin k → F) → (Fin n → F)` (`k ≤ n`) and a subcode
`H : LinearCode F (Fin n)` with `d_p(C) ≥ d_d`, `w_p(v) ≥ d_f` for all `v ∈ C \ H`, and `f`
constant on `{x | c x ∈ H}`-cosets, then `optRedundancyPair F f d_d d_f ≤ n - k`. -/
theorem optRedundancyPair_le_sub_of_systematic_subcode {n k d_d d_f : ℕ} {F β : Type*} [Field F]
    [DecidableEq F] (C H : LinearCode F (Fin n)) (hk : k ≤ n)
    (c : (Fin k → F) → (Fin n → F))
    (hsys : ∀ x (i : Fin k), c x ⟨i.1, i.2.trans_le hk⟩ = x i)
    (hrange : Set.range c = C)
    (hdd : d_d ≤ minPairDist (C : Set (Fin n → F)))
    (hdf : ∀ v ∈ C, v ∉ H → d_f ≤ bSymbolWeight 2 v)
    (f : (Fin k → F) → β) (hf : ∀ x₁ x₂, c x₁ - c x₂ ∈ H → f x₁ = f x₂) :
    optRedundancyPair F f d_d d_f ≤ n - k := by
  let enc : (Fin k → F) → (Fin (k + (n - k)) → F) :=
    fun x ↦ c x ∘ ⇑(finCongr (Nat.add_sub_of_le hk))
  refine optRedundancyPair_le (enc := enc) ⟨fun x i ↦ hsys x i, fun x₁ x₂ hne ↦ ?_,
    fun x₁ x₂ hne ↦ ?_⟩
  · rw [bSymbolDist_comp_finCongr]
    have hcine : c x₁ ≠ c x₂ := fun heq ↦ hne (by
      ext i; exact (hsys x₁ i).symm.trans ((congrFun heq ⟨i.1, i.2.trans_le hk⟩).trans (hsys x₂ i)))
    exact hdd.trans (bSymbolMinDist_le (b := 2) (hrange ▸ ⟨x₁, rfl⟩) (hrange ▸ ⟨x₂, rfl⟩) hcine)
  · rw [bSymbolDist_comp_finCongr, bSymbolDist_eq_bSymbolWeight_sub]
    have hc1 : c x₁ ∈ C := by rw [← SetLike.mem_coe, ← hrange]; exact ⟨x₁, rfl⟩
    have hc2 : c x₂ ∈ C := by rw [← SetLike.mem_coe, ← hrange]; exact ⟨x₂, rfl⟩
    exact hdf (c x₁ - c x₂) (C.sub_mem hc1 hc2) (fun hmem ↦ hne (hf x₁ x₂ hmem))

/-- **Compiling counterexample to the unguarded redundancy inequality of `prop:nested`**
(`arXiv:2609.10989v1`): the systematic linear `[6, 3, 2]_2` code `C` and proper subcode `H < C`
satisfy `w_p(v) ≥ 6` for all `v ∈ C \ H` and `C` serves as a non-systematic strict
`(f : 2, 6)_p`-FCSPC for `f(x) = x 0` (whose fibres have size `4 = |H|`), yet
`optRedundancyPair (ZMod 2) f 2 6 ≥ 4 > 6 - 3`. -/
theorem counterexample_prop_nested :
    let c : (Fin 3 → ZMod 2) → (Fin 6 → ZMod 2) := fun x ↦ ![x 0, x 1, x 2, x 1, 0, x 1]
    let C : LinearCode (ZMod 2) (Fin 6) :=
      Matrix.generatedBy (![![1, 0, 0, 0, 0, 0],
        ![0, 1, 0, 1, 0, 1],
        ![0, 0, 1, 0, 0, 0]] : Matrix (Fin 3) (Fin 6) (ZMod 2))
    let H : LinearCode (ZMod 2) (Fin 6) :=
      Matrix.generatedBy (![![1, 0, 0, 0, 0, 0],
        ![0, 0, 1, 0, 0, 0]] : Matrix (Fin 2) (Fin 6) (ZMod 2))
    let f : (Fin 3 → ZMod 2) → ZMod 2 := fun x ↦ x 0
    (∀ x (i : Fin 3), c x ⟨i.1, by omega⟩ = x i) ∧
      Set.range c = C ∧
      (H : Set (Fin 6 → ZMod 2)) = {v | ∃ x : Fin 3 → ZMod 2, x 1 = 0 ∧ c x = v} ∧
      Module.finrank (ZMod 2) C = 3 ∧ H < C ∧
      minPairDist (C : Set (Fin 6 → ZMod 2)) = 2 ∧
      (∀ v ∈ C, v ∉ H → 6 ≤ bSymbolWeight 2 v) ∧
      (∃ x₁ x₂ : Fin 3 → ZMod 2, f x₁ ≠ f x₂) ∧
      ServesAsPairFCSPC (C : Set (Fin 6 → ZMod 2)) f 2 6 ∧
      4 ≤ optRedundancyPair (ZMod 2) f 2 6 ∧
      ¬ (optRedundancyPair (ZMod 2) f 2 6 ≤ 6 - 3) := by
  intro c C H f
  have hsys : ∀ x (i : Fin 3), c x ⟨i.1, by omega⟩ = x i := fun x i ↦ by fin_cases i <;> rfl
  have hinj_c : Function.Injective c := fun x y hxy ↦ funext fun i ↦ by
    fin_cases i
    · exact congrFun hxy 0
    · exact congrFun hxy 1
    · exact congrFun hxy 2
  obtain ⟨hrange', hdim'⟩ := sysGeneratedCode_dim
    (![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 1, 0, 1],
       ![0, 0, 1, 0, 0, 0]] : Matrix (Fin 3) (Fin 6) (ZMod 2)) c
    (fun x ↦ by ext i; fin_cases i <;> simp [c, Matrix.vecMul, dotProduct, Fin.sum_univ_three])
    (fun x y ↦ by ext i; fin_cases i <;> rfl)
    (fun r x ↦ by ext i; fin_cases i <;> rfl) hinj_c
  have hrange : Set.range c = C := hrange'
  have hdim : Module.finrank (ZMod 2) C = 3 := hdim'
  let cH : (Fin 2 → ZMod 2) → (Fin 6 → ZMod 2) := fun a ↦ ![a 0, 0, a 1, 0, 0, 0]
  have hrangeH : Set.range cH = H :=
    range_eq_generatedBy (![![1, 0, 0, 0, 0, 0],
      ![0, 0, 1, 0, 0, 0]] : Matrix (Fin 2) (Fin 6) (ZMod 2)) cH
      (fun a ↦ by ext i; fin_cases i <;> simp [cH, Matrix.vecMul, dotProduct, Fin.sum_univ_two])
  have hHset : (H : Set (Fin 6 → ZMod 2)) = {v | ∃ x : Fin 3 → ZMod 2, x 1 = 0 ∧ c x = v} := by
    rw [← hrangeH]; ext v; constructor
    · rintro ⟨a, rfl⟩; exact ⟨![a 0, 0, a 1], rfl, by ext i; fin_cases i <;> rfl⟩
    · rintro ⟨x, hx1, rfl⟩; exact ⟨![x 0, x 2], by ext i; fin_cases i <;> simp [c, cH, hx1]⟩
  have hHC : H < C := by
    refine lt_of_le_of_ne (fun v hv ↦ ?_) (fun heq ↦ ?_)
    · rw [← SetLike.mem_coe, hHset] at hv; obtain ⟨x, -, rfl⟩ := hv
      rw [← SetLike.mem_coe, ← hrange]; exact ⟨x, rfl⟩
    · have hmem : c ![0, 1, 0] ∈ (H : Set (Fin 6 → ZMod 2)) := by
        rw [heq, ← hrange]; exact ⟨![0, 1, 0], rfl⟩
      rw [hHset] at hmem; obtain ⟨x, hx1, hx⟩ := hmem
      have h1 : x 1 = 1 := by simpa [c] using congrFun hx 1
      rw [hx1] at h1; exact absurd h1 (by decide)
  have hmin : minPairDist (C : Set (Fin 6 → ZMod 2)) = 2 :=
    minPairDist_eq_of_encoding C c (by ext i; fin_cases i <;> rfl) hrange
      ![1, 0, 0] (by decide) (by decide) (by decide)
  have hwt_out : ∀ v ∈ C, v ∉ H → 6 ≤ bSymbolWeight 2 v := fun v hv hvH ↦ by
    obtain ⟨x, rfl⟩ := (Set.ext_iff.mp hrange v).mpr hv
    have hx1 : x 1 ≠ 0 := fun h ↦ hvH (by rw [← SetLike.mem_coe, hHset]; exact ⟨x, h, rfl⟩)
    rw [← symbolPairWeight_eq_bSymbolWeight]
    exact (by decide : ∀ y : Fin 3 → ZMod 2, y 1 ≠ 0 → 6 ≤ symbolPairWeight (c y)) x hx1
  have hnc : ∃ x₁ x₂ : Fin 3 → ZMod 2, f x₁ ≠ f x₂ := ⟨![0, 0, 0], ![1, 0, 0], by decide⟩
  have hserv : ServesAsPairFCSPC (C : Set (Fin 6 → ZMod 2)) f 2 6 := by
    let swap : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2) := fun x ↦ ![x 1, x 0, x 2]
    let c' : (Fin 3 → ZMod 2) → (Fin 6 → ZMod 2) := fun x ↦ c (swap x)
    rw [servesAsPairFCSPC_iff_exists_inj_range]
    refine ⟨c', fun x y hxy ↦ ?_, ?_, ?_, ?_⟩
    · have hsw := hinj_c hxy
      ext i; fin_cases i
      · exact congrFun hsw 1
      · exact congrFun hsw 0
      · exact congrFun hsw 2
    · rw [← hrange]; ext v; constructor
      · rintro ⟨x, rfl⟩; exact ⟨swap x, rfl⟩
      · rintro ⟨x, rfl⟩
        exact ⟨swap x, by change c (swap (swap x)) = c x; congr 1; ext i; fin_cases i <;> rfl⟩
    · intro x₁ x₂ hne
      rw [← symbolPairDist_eq_bSymbolDist]
      exact (by decide : ∀ a b : Fin 3 → ZMod 2, a ≠ b → 2 ≤ symbolPairDist (c' a) (c' b)) x₁ x₂ hne
    · intro x₁ x₂ hne
      rw [← symbolPairDist_eq_bSymbolDist]
      exact (by decide : ∀ a b : Fin 3 → ZMod 2, f a ≠ f b → 6 ≤ symbolPairDist (c' a) (c' b))
        x₁ x₂ hne
  have hopt : 4 ≤ optRedundancyPair (ZMod 2) f 2 6 := by
    obtain ⟨enc, henc⟩ := exists_isFCSPCDP_eq (F := ZMod 2) f 2 6
    let r := optRedundancyPair (ZMod 2) f 2 6; change IsFCSPCDP f 2 6 enc at henc
    let x₁ : Fin 3 → ZMod 2 := ![0, 0, 0]; let x₂ : Fin 3 → ZMod 2 := ![1, 0, 0]
    have hdist : 6 ≤ bSymbolDist 2 (enc x₁) (enc x₂) := henc.2.2 x₁ x₂ (by decide)
    by_cases hr0 : r = 0
    · have := bSymbolDist_le 2 (enc x₁) (enc x₂); omega
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0; have : NeZero (3 + r) := ⟨by omega⟩
      have hread1 : bSymbolRead 2 (3 + r) (enc x₁) ⟨1, by omega⟩ =
          bSymbolRead 2 (3 + r) (enc x₂) ⟨1, by omega⟩ := by
        ext j; rw [bSymbolRead_apply_val, bSymbolRead_apply_val]; fin_cases j
        · have hidx : (⟨(1 + 0) % (3 + r), Nat.mod_lt _ (by omega)⟩ : Fin (3 + r)) =
              Fin.castAdd r ⟨1, by omega⟩ :=
            Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < 3 + r)])
          rw [hidx, henc.1 x₁, henc.1 x₂]; rfl
        · have hidx : (⟨(1 + 1) % (3 + r), Nat.mod_lt _ (by omega)⟩ : Fin (3 + r)) =
              Fin.castAdd r ⟨2, by omega⟩ :=
            Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 2 < 3 + r)])
          rw [hidx, henc.1 x₁, henc.1 x₂]; rfl
      have hsub : (Finset.univ.filter fun i : Fin (3 + r) ↦
          bSymbolRead 2 (3 + r) (enc x₁) i ≠ bSymbolRead 2 (3 + r) (enc x₂) i) ⊆
          Finset.univ.erase ⟨1, by omega⟩ := fun i hi ↦
        Finset.mem_erase.mpr ⟨fun h1 ↦ (Finset.mem_filter.mp hi).2 (h1 ▸ hread1), Finset.mem_univ i⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hcard
      change bSymbolDist 2 (enc x₁) (enc x₂) ≤ 3 + r - 1 at hcard; omega
  exact ⟨hsys, hrange, hHset, hdim, hHC, hmin, hwt_out, hnc, hserv, hopt, by omega⟩

/-- **Repaired quotient bound on linear-code redundancy** (`\label{thm:quotient-bound}`): for a
linear `[n, k]_p` code `C` serving as a strict `(f : d_d, d_f)_p`-FCSPC with
`γ = γ_C^p(d_f - 1)`, `max (N_p(q^k, d_d)) (N_p(q^{k - γ}, d_f)) - k ≤ n - k`. -/
theorem linearCode_redundancy_quotient_bound {n : ℕ} {F β : Type*} [Field F] [Fintype F]
    [DecidableEq F] (C : LinearCode F (Fin n)) {f : (Fin (Module.finrank F C) → F) → β}
    {d_d d_f : ℕ} (hserv : ServesAsPairFCSPC (C : Set (Fin n → F)) f d_d d_f) :
    max (minLengthPairConst F (Fintype.card F ^ Module.finrank F C) d_d)
      (minLengthPairConst F
        (Fintype.card F ^ (Module.finrank F C - pairGenProfile C (d_f - 1))) d_f) -
        Module.finrank F C ≤ n - Module.finrank F C := by
  classical
  let k := Module.finrank F C; let q := Fintype.card F; let γ := pairGenProfile C (d_f - 1)
  obtain ⟨c, hbij, hd, -⟩ := hserv
  have hcard_fn : Nat.card (Fin k → F) = q ^ k := by
    rw [Nat.card_fun]; simp only [Nat.card_eq_fintype_card, Fintype.card_fin, q]
  have h1 : minLengthPairConst F (q ^ k) d_d ≤ n := by
    obtain ⟨e⟩ := Finite.card_eq.mp (show Nat.card (Fin (q ^ k)) = Nat.card (Fin k → F) by
      rw [hcard_fn, Nat.card_eq_fintype_card, Fintype.card_fin])
    exact minLengthPairConst_le (p := fun i ↦ (c (e i)).1)
      ⟨fun _ _ hij ↦ e.injective (hbij.injective (Subtype.ext hij)),
       fun _ _ hij ↦ hd (e _) (e _) (e.injective.ne hij)⟩
  have h2 : minLengthPairConst F (q ^ (k - γ)) d_f ≤ n := by
    rcases Nat.eq_zero_or_pos d_f with rfl | hdf_pos
    · have hle : q ^ (k - γ) ≤ q ^ k := Nat.pow_le_pow_right Fintype.card_pos (Nat.sub_le k γ)
      obtain ⟨e⟩ := Finite.card_eq.mp (show Nat.card (Fin (q ^ k)) = Nat.card (Fin k → F) by
        rw [hcard_fn, Nat.card_eq_fintype_card, Fintype.card_fin])
      refine minLengthPairConst_le (p := fun i : Fin (q ^ (k - γ)) ↦
        (c (e ⟨i.1, i.2.trans_le hle⟩)).1) ⟨fun i j hij ↦ ?_, fun _ _ _ ↦ Nat.zero_le _⟩
      have heq : (⟨i.1, i.2.trans_le hle⟩ : Fin (q ^ k)) = ⟨j.1, j.2.trans_le hle⟩ :=
        e.injective (hbij.injective (Subtype.ext hij))
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · let H : Submodule F C := Submodule.span F (pairGenSet C (d_f - 1))
      have : Finite C := Nat.finite_of_card_ne_zero
        (by rw [natCard_module_eq_pow_finrank (F := F) (V := C)]; positivity)
      let G := alphaPairGraph (C : Set (Fin n → F)) (d_f - 1)
      let qEquiv : G.ConnectedComponent ≃ (C ⧸ H) :=
        { toFun := Quot.lift (fun u : C ↦ Submodule.Quotient.mk u) fun u v hreach ↦
            (Submodule.Quotient.eq (p := H)).mpr
              ((reachable_alphaPairGraph_iff C (d_f - 1) u v).mp hreach)
          invFun := Quotient.lift (fun u : C ↦ G.connectedComponentMk u) fun u v huv ↦
            SimpleGraph.ConnectedComponent.eq.mpr
              ((reachable_alphaPairGraph_iff C (d_f - 1) u v).mpr
                ((Submodule.quotientRel_def H).mp huv))
          left_inv := fun comp ↦ SimpleGraph.ConnectedComponent.ind (fun _ ↦ rfl) comp
          right_inv := fun qv ↦ Quotient.inductionOn qv (fun _ ↦ rfl) }
      have hquot_card : Nat.card (C ⧸ H) = q ^ (k - γ) := by
        rw [← Nat.card_congr qEquiv]; exact natCard_connectedComponents_alphaPairGraph C (d_f - 1)
      have : Finite (C ⧸ H) :=
        Nat.finite_of_card_ne_zero (by rw [hquot_card]; exact pow_ne_zero _ Fintype.card_ne_zero)
      obtain ⟨e⟩ := Finite.card_eq.mp (show Nat.card (Fin (q ^ (k - γ))) = Nat.card (C ⧸ H) by
        rw [hquot_card, Nat.card_eq_fintype_card, Fintype.card_fin])
      let rep : Fin (q ^ (k - γ)) → C := fun i ↦ Quotient.out (e i)
      have hdiff : ∀ i j : Fin (q ^ (k - γ)), i ≠ j → rep i - rep j ∉ H := fun i j hij hmem ↦ by
        have heq : Submodule.Quotient.mk (rep i) = Submodule.Quotient.mk (rep j) :=
          (Submodule.Quotient.eq (p := H)).mpr hmem
        change Quotient.mk (Submodule.quotientRel H) (Quotient.out (e i)) =
          Quotient.mk (Submodule.quotientRel H) (Quotient.out (e j)) at heq
        rw [Quotient.out_eq, Quotient.out_eq] at heq; exact hij (e.injective heq)
      refine minLengthPairConst_le (p := fun i ↦ (rep i).1) ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
      · by_contra hne
        exact hdiff i j hne ((Subtype.ext (sub_eq_zero.mpr hij) : rep i - rep j = 0) ▸ H.zero_mem)
      · have hnotH : rep i - rep j ∉ H := hdiff i j hij
        have hne0 : (rep i - rep j).1 ≠ 0 :=
          fun h ↦ hnotH ((Subtype.ext h : rep i - rep j = 0) ▸ H.zero_mem)
        rw [bSymbolDist_eq_bSymbolWeight_sub]; change d_f ≤ bSymbolWeight 2 (rep i - rep j).1
        by_contra hlt
        exact hnotH (Submodule.subset_span ⟨(bSymbolWeight_pos_iff (by omega)).mpr hne0, by omega⟩)
  exact Nat.sub_le_sub_right (max_le h1 h2) k

/-- **Image-cardinality quotient lower bound on `optRedundancyPair`**:
`max (N_p(q^k, d_d)) (N_p(|Im(f)|, d_f)) - k ≤ optRedundancyPair F f d_d d_f`. -/
theorem optRedundancyPair_ge_max_minLengthPairConst {k : ℕ} {F β : Type*} [Fintype F]
    [DecidableEq F] (f : (Fin k → F) → β) (d_d d_f : ℕ) :
    max (minLengthPairConst F (Fintype.card F ^ k) d_d)
      (minLengthPairConst F (Nat.card (Set.range f)) d_f) - k ≤
      optRedundancyPair F f d_d d_f := by
  classical
  let r := optRedundancyPair F f d_d d_f
  obtain ⟨enc, henc⟩ := exists_isFCSPCDP_eq f d_d d_f
  change IsFCSPCDP f d_d d_f enc at henc
  have h1 : minLengthPairConst F (Fintype.card F ^ k) d_d ≤ k + r := by
    obtain ⟨e⟩ := Finite.card_eq.mp
      (show Nat.card (Fin (Fintype.card F ^ k)) = Nat.card (Fin k → F) by
        rw [Nat.card_fun]; simp only [Nat.card_eq_fintype_card, Fintype.card_fin])
    exact minLengthPairConst_le (p := fun i ↦ enc (e i))
      ⟨fun _ _ hij ↦ e.injective (henc.1.injective hij),
       fun _ _ hij ↦ henc.2.1 (e _) (e _) (e.injective.ne hij)⟩
  have h2 : minLengthPairConst F (Nat.card (Set.range f)) d_f ≤ k + r := by
    let M := Nat.card (Set.range f)
    have : Finite (Set.range f) :=
      Finite.of_surjective (fun x ↦ ⟨f x, x, rfl⟩) (fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩)
    obtain ⟨e⟩ := Finite.card_eq.mp (show Nat.card (Fin M) = Nat.card (Set.range f) by simp [M])
    choose x hx using fun i : Fin M ↦ (e i).2
    refine minLengthPairConst_le (p := fun i ↦ enc (x i)) ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · by_contra hne
      have hfx : f (x i) = f (x j) := congrArg f (henc.1.injective hij)
      rw [hx i, hx j] at hfx; exact hne (e.injective (Subtype.ext hfx))
    · have hfx : f (x i) ≠ f (x j) := by
        rw [hx i, hx j]
        exact fun h ↦ hij (e.injective (Subtype.ext h))
      exact henc.2.2 (x i) (x j) hfx
  exact (Nat.sub_le_sub_right (max_le h1 h2) k).trans_eq (Nat.add_sub_cancel_left k r)

private lemma plotkin_pair_bound_eight {r d : ℕ} {p : Fin 8 → (Fin r → ZMod 2)}
    (hp : IsPairDistCode d p) : 56 * d ≤ r * 48 := by
  have hlow : 56 * d ≤ ∑ i : Fin 8, ∑ j : Fin 8, bSymbolDist 2 (p i) (p j) := by
    have h56 : (∑ i : Fin 8, ∑ j : Fin 8, if i = j then 0 else d) = 56 * d := by
      have hinner (i : Fin 8) : (∑ j : Fin 8, if i = j then 0 else d) = 7 * d := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hzero : (if i = i then (0 : ℕ) else d) = 0 := by simp
        have hrest : ∑ j ∈ (Finset.univ : Finset (Fin 8)).erase i,
            (if i = j then (0 : ℕ) else d) = 7 * d := by
          rw [Finset.sum_congr rfl fun j hj ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.mem_erase.mp hj).1]
          simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
        rw [hzero, zero_add, hrest]
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      ring
    rw [← h56]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with hij
    · exact Nat.zero_le _
    · exact hp.2 i j hij
  have hsum_eq : (∑ i : Fin 8, ∑ j : Fin 8, bSymbolDist 2 (p i) (p j)) =
      ∑ t : Fin r, (64 - ∑ a : Fin 2 → ZMod 2,
        (Finset.univ.filter fun i : Fin 8 ↦ bSymbolRead 2 r (p i) t = a).card ^ 2) := by
    have h1 : (∑ i : Fin 8, ∑ j : Fin 8, bSymbolDist 2 (p i) (p j)) =
        ∑ t : Fin r, ∑ i : Fin 8, ∑ j : Fin 8,
          if bSymbolRead 2 r (p i) t ≠ bSymbolRead 2 r (p j) t then (1 : ℕ) else 0 := by
      calc (∑ i : Fin 8, ∑ j : Fin 8, bSymbolDist 2 (p i) (p j))
          = ∑ i : Fin 8, ∑ j : Fin 8, ∑ t : Fin r,
              if bSymbolRead 2 r (p i) t ≠ bSymbolRead 2 r (p j) t then (1 : ℕ) else 0 := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [bSymbolDist_def, hammingDist, Finset.card_filter]
        _ = ∑ i : Fin 8, ∑ t : Fin r, ∑ j : Fin 8,
              if bSymbolRead 2 r (p i) t ≠ bSymbolRead 2 r (p j) t then (1 : ℕ) else 0 :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [h1]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    let cnt : (Fin 2 → ZMod 2) → ℕ := fun a ↦
      (Finset.univ.filter fun i : Fin 8 ↦ bSymbolRead 2 r (p i) t = a).card
    have htot : (∑ i : Fin 8, ∑ j : Fin 8,
          if bSymbolRead 2 r (p i) t ≠ bSymbolRead 2 r (p j) t then (1 : ℕ) else 0) +
        ∑ a : Fin 2 → ZMod 2, cnt a ^ 2 = 64 := by
      have hsq : ∑ a : Fin 2 → ZMod 2, cnt a ^ 2 =
          ∑ i : Fin 8, ∑ j : Fin 8,
            if bSymbolRead 2 r (p i) t = bSymbolRead 2 r (p j) t then (1 : ℕ) else 0 := by
        calc ∑ a : Fin 2 → ZMod 2, cnt a ^ 2
            = ∑ a : Fin 2 → ZMod 2,
                (∑ i : Fin 8, if bSymbolRead 2 r (p i) t = a then 1 else 0) *
                (∑ j : Fin 8, if bSymbolRead 2 r (p j) t = a then 1 else 0) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              dsimp only [cnt]
              rw [sq, Finset.card_filter]
          _ = ∑ a : Fin 2 → ZMod 2, ∑ i : Fin 8, ∑ j : Fin 8,
                (if bSymbolRead 2 r (p i) t = a then 1 else 0) *
                (if bSymbolRead 2 r (p j) t = a then 1 else 0) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
          _ = ∑ i : Fin 8, ∑ j : Fin 8, ∑ a : Fin 2 → ZMod 2,
                (if bSymbolRead 2 r (p i) t = a then 1 else 0) *
                (if bSymbolRead 2 r (p j) t = a then 1 else 0) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              by_cases hij : bSymbolRead 2 r (p i) t = bSymbolRead 2 r (p j) t
              · simp [hij]
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
                refine Finset.sum_eq_zero fun a _ ↦ ?_
                by_cases hi : bSymbolRead 2 r (p i) t = a
                · subst hi; simp [Ne.symm hij]
                · simp [hi]
      rw [hsq, ← Finset.sum_add_distrib]
      have h1' (i : Fin 8) : (∑ j : Fin 8,
          ((if bSymbolRead 2 r (p i) t ≠ bSymbolRead 2 r (p j) t then (1 : ℕ) else 0) +
           (if bSymbolRead 2 r (p i) t = bSymbolRead 2 r (p j) t then (1 : ℕ) else 0))) = 8 := by
        have hterm (j : Fin 8) :
            (if bSymbolRead 2 r (p i) t ≠ bSymbolRead 2 r (p j) t then (1 : ℕ) else 0) +
            (if bSymbolRead 2 r (p i) t = bSymbolRead 2 r (p j) t then (1 : ℕ) else 0) = 1 := by
          by_cases h : bSymbolRead 2 r (p i) t = bSymbolRead 2 r (p j) t <;> simp [h]
        simp_rw [hterm]
        simp
      simp_rw [← Finset.sum_add_distrib, h1']
      norm_num
    dsimp only [cnt] at htot
    omega
  have hpt (t : Fin r) : 64 - ∑ a : Fin 2 → ZMod 2,
      (Finset.univ.filter fun i : Fin 8 ↦ bSymbolRead 2 r (p i) t = a).card ^ 2 ≤ 48 := by
    let cnt : (Fin 2 → ZMod 2) → ℕ := fun a ↦
      (Finset.univ.filter fun i : Fin 8 ↦ bSymbolRead 2 r (p i) t = a).card
    have hsum_cnt : ∑ a : Fin 2 → ZMod 2, cnt a = 8 := by
      simp_rw [cnt, Finset.card_filter]; rw [Finset.sum_comm]; simp
    have hquad (a : Fin 2 → ZMod 2) : (4 : ℤ) * (cnt a : ℤ) - 4 ≤ (cnt a : ℤ) ^ 2 := by
      nlinarith [sq_nonneg ((cnt a : ℤ) - 2)]
    have hsumZ : (16 : ℤ) ≤ ∑ a : Fin 2 → ZMod 2, (cnt a : ℤ) ^ 2 := by
      have h0 : ∑ a : Fin 2 → ZMod 2, ((4 : ℤ) * (cnt a : ℤ) - 4) = 16 := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ]
        have hcard : Fintype.card (Fin 2 → ZMod 2) = 4 := by decide
        have hcast : ∑ a : Fin 2 → ZMod 2, (cnt a : ℤ) = 8 := by exact_mod_cast hsum_cnt
        rw [hcard, hcast, nsmul_eq_mul]
        norm_num
      calc (16 : ℤ) = ∑ a : Fin 2 → ZMod 2, ((4 : ℤ) * (cnt a : ℤ) - 4) := h0.symm
        _ ≤ ∑ a : Fin 2 → ZMod 2, (cnt a : ℤ) ^ 2 := Finset.sum_le_sum fun a _ ↦ hquad a
    have h16 : 16 ≤ ∑ a : Fin 2 → ZMod 2, cnt a ^ 2 := by exact_mod_cast hsumZ
    change 64 - ∑ a : Fin 2 → ZMod 2, cnt a ^ 2 ≤ 48
    omega
  have hup : ∑ i : Fin 8, ∑ j : Fin 8, bSymbolDist 2 (p i) (p j) ≤ r * 48 := by
    rw [hsum_eq]
    calc ∑ t : Fin r, (64 - ∑ a : Fin 2 → ZMod 2,
            (Finset.univ.filter fun i : Fin 8 ↦ bSymbolRead 2 r (p i) t = a).card ^ 2)
        ≤ ∑ _t : Fin r, 48 := Finset.sum_le_sum fun t _ ↦ hpt t
      _ = r * 48 := by simp
  omega

private lemma bSymbolWeight_ge_fourteen_of_periodic {v : Fin 25 → ZMod 2} {t₀ : ℕ}
    (ht₀ : 4 ≤ t₀ ∧ t₀ ≤ 6) (hv : ∀ j : Fin 7, v ⟨t₀ + 3 * j.1, by omega⟩ ≠ 0) :
    14 ≤ bSymbolWeight 2 v := by
  let g : Fin 7 × Bool → Fin 25 := fun ⟨j, b⟩ ↦
    ⟨match b with | true => t₀ + 3 * j.1 | false => t₀ - 1 + 3 * j.1, by
      have hj := j.2; cases b <;> dsimp <;> omega⟩
  have hginj : Function.Injective g := fun ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ h ↦ by
    cases b₁ <;> cases b₂ <;> simp only [g, Fin.mk.injEq] at h
    · exact congrArg (·, false) (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg (·, true) (Fin.ext (by omega))
  have hmem : ∀ p : Fin 7 × Bool, bSymbolRead 2 25 v (g p) ≠ 0 := fun ⟨j, b⟩ heq ↦ by
    cases b
    · have h1 := congrFun heq 1
      rw [bSymbolRead_apply_val] at h1
      have hidx : (⟨((g (j, false)).1 + (1 : Fin 2).1) % 25, Nat.mod_lt _ (by omega)⟩ : Fin 25) =
          ⟨t₀ + 3 * j.1, by have := j.2; omega⟩ := by
        ext; dsimp only [g, Fin.val_one]
        have hj := j.2
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hidx] at h1
      exact hv j h1
    · have h0 := congrFun heq 0
      rw [bSymbolRead_apply_val] at h0
      have hidx : (⟨((g (j, true)).1 + (0 : Fin 2).1) % 25, Nat.mod_lt _ (by omega)⟩ : Fin 25) =
          ⟨t₀ + 3 * j.1, by have := j.2; omega⟩ := by
        ext; dsimp only [g, Fin.val_zero]
        have hj := j.2
        rw [add_zero, Nat.mod_eq_of_lt (by omega)]
      rw [hidx] at h0
      exact hv j h0
  rw [bSymbolWeight_def, hammingNorm]
  have hsub : Finset.univ.image g ⊆ Finset.univ.filter fun t : Fin 25 ↦ bSymbolRead 2 25 v t ≠ 0 :=
    fun t ht ↦ by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem p⟩
  calc 14 = Fintype.card (Fin 7 × Bool) := by decide
    _ = (Finset.univ.image g).card := by
      rw [Finset.card_image_of_injective _ hginj, Finset.card_univ]
    _ ≤ _ := Finset.card_le_card hsub

/-- **Compiling counterexample to the unguarded redundancy lower bound of `thm:quotient-bound`**
(`arXiv:2609.10989v1`): taking `q = 2`, `k = 4`, `n = 25`, `d_d = 2`, `d_f = 13`, and `f(x) = x 0`,
the systematic linear `[25, 4, 2]_2` code `c(x) = (x 0, x 1, x 2, x 3, (x 0, x 2, x 3)^7)` has
`d_p(C) = 2 = d_d < 13 = d_f`, serves as a strict `(f : 2, 13)_p`-FCSPC with in-domain
`α = d_f - 1 = 12 ∈ [d_p(C), n]` and `γ = pairGenProfile C 12 = 1`, yielding
`minLengthPairConst (ZMod 2) (2 ^ (4 - 1)) 13 - 4 ≥ 12 > 11 ≥ optRedundancyPair (ZMod 2) f 2 13`. -/
theorem counterexample_thm_quotient_bound :
    let c : (Fin 4 → ZMod 2) → (Fin 25 → ZMod 2) := fun x i ↦
      if h : i.1 < 4 then x ⟨i.1, h⟩
      else match (i.1 - 4) % 3 with
        | 0 => x 0
        | 1 => x 2
        | _ => x 3
    let G : Matrix (Fin 4) (Fin 25) (ZMod 2) := Matrix.of fun r i ↦ c (Pi.single r 1) i
    let C : LinearCode (ZMod 2) (Fin 25) := Matrix.generatedBy G
    let f : (Fin 4 → ZMod 2) → ZMod 2 := fun x ↦ x 0
    (∀ x (i : Fin 4), c x ⟨i.1, by omega⟩ = x i) ∧
      Set.range c = C ∧ Module.finrank (ZMod 2) C = 4 ∧
      minPairDist (C : Set (Fin 25 → ZMod 2)) = 2 ∧
      ServesAsPairFCSPC (C : Set (Fin 25 → ZMod 2)) f 2 13 ∧
      pairGenProfile C 12 = 1 ∧ optRedundancyPair (ZMod 2) f 2 13 ≤ 11 ∧
      12 ≤ minLengthPairConst (ZMod 2) (2 ^ (4 - pairGenProfile C 12)) 13 - 4 ∧
      ¬ (minLengthPairConst (ZMod 2) (2 ^ (4 - pairGenProfile C 12)) 13 - 4 ≤
        optRedundancyPair (ZMod 2) f 2 13) := by
  intro c G C f
  have hsys : ∀ x (i : Fin 4), c x ⟨i.1, by omega⟩ = x i := fun x i ↦ by
    dsimp only [c]; rw [dite_eq_left_of_eq_true (eq_true i.2)]
  have hinj_c : Function.Injective c := fun x y hxy ↦ funext fun i ↦ by
    have hi := congrFun hxy ⟨i.1, by omega⟩
    rwa [hsys x i, hsys y i] at hi
  have hc_add : ∀ x y, c (x + y) = c x + c y := fun x y ↦ funext fun i ↦ by
    dsimp only [c, Pi.add_apply]; split_ifs with h
    · rfl
    · split <;> rfl
  have hc_smul : ∀ (a : ZMod 2) x, c (a • x) = a • c x := fun a x ↦ funext fun i ↦ by
    dsimp only [c, Pi.smul_apply]; split_ifs with h
    · rfl
    · split <;> rfl
  have hc_vecMul : ∀ x, Matrix.vecMul x G = c x := fun x ↦ funext fun i ↦ by
    change ∑ r : Fin 4, x r * c (Pi.single r 1) i = c x i
    rw [Fin.sum_univ_four]
    dsimp only [c]
    by_cases hi : i.1 < 4
    · simp only [hi, ↓reduceDIte]
      have hi' : (⟨i.1, hi⟩ : Fin 4) = 0 ∨ (⟨i.1, hi⟩ : Fin 4) = 1 ∨
          (⟨i.1, hi⟩ : Fin 4) = 2 ∨ (⟨i.1, hi⟩ : Fin 4) = 3 := by
        have h : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by omega
        rcases h with h0 | h1 | h2 | h3
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Or.inl (Fin.ext h1))
        · exact Or.inr (Or.inr (Or.inl (Fin.ext h2)))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext h3)))
      rcases hi' with h | h | h | h <;> simp [h]
    · simp only [hi, ↓reduceDIte]
      have hm : (i.1 - 4) % 3 = 0 ∨ (i.1 - 4) % 3 = 1 ∨ (i.1 - 4) % 3 = 2 := by omega
      rcases hm with h | h | h <;> simp [h]
  obtain ⟨hrange', hdim'⟩ := sysGeneratedCode_dim G c hc_vecMul hc_add hc_smul hinj_c
  have hrange : Set.range c = C := hrange'
  have hdim : Module.finrank (ZMod 2) C = 4 := hdim'
  have hwt_big : ∀ x : Fin 4 → ZMod 2, x 0 ≠ 0 ∨ x 2 ≠ 0 ∨ x 3 ≠ 0 →
      14 ≤ bSymbolWeight 2 (c x) := fun x hnz ↦ by
    rcases hnz with hx0 | hx2 | hx3
    · refine bSymbolWeight_ge_fourteen_of_periodic (t₀ := 4) ⟨by omega, by omega⟩ fun j ↦ ?_
      dsimp only [c]; rw [dite_eq_right_of_eq_false (eq_false (by omega))]
      have hmod : (4 + 3 * j.1 - 4) % 3 = 0 := by omega
      simpa [hmod] using hx0
    · refine bSymbolWeight_ge_fourteen_of_periodic (t₀ := 5) ⟨by omega, by omega⟩ fun j ↦ ?_
      dsimp only [c]; rw [dite_eq_right_of_eq_false (eq_false (by omega))]
      have hmod : (5 + 3 * j.1 - 4) % 3 = 1 := by omega
      simpa [hmod] using hx2
    · refine bSymbolWeight_ge_fourteen_of_periodic (t₀ := 6) ⟨by omega, by omega⟩ fun j ↦ ?_
      dsimp only [c]; rw [dite_eq_right_of_eq_false (eq_false (by omega))]
      have hmod : (6 + 3 * j.1 - 4) % 3 = 2 := by omega
      simpa [hmod] using hx3
  let e1 : Fin 4 → ZMod 2 := ![0, 1, 0, 0]
  have hce1_eq : ∀ i : Fin 25, c e1 i = if i.1 = 1 then 1 else 0 := fun i ↦ by
    dsimp only [c, e1]
    by_cases hi : i.1 < 4
    · rw [dite_eq_left_of_eq_true (eq_true hi)]
      have : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by omega
      rcases this with h | h | h | h <;> simp [h]
    · rw [dite_eq_right_of_eq_false (eq_false hi)]
      have hne1 : i.1 ≠ 1 := by omega
      have hm : (i.1 - 4) % 3 = 0 ∨ (i.1 - 4) % 3 = 1 ∨ (i.1 - 4) % 3 = 2 := by omega
      rcases hm with h | h | h <;> simp [h, hne1]
  have hwt_e1 : bSymbolWeight 2 (c e1) = 2 := by
    rw [bSymbolWeight_def, hammingNorm]
    have hfilt : (Finset.univ.filter fun t : Fin 25 ↦ bSymbolRead 2 25 (c e1) t ≠ 0) =
        {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, ne_eq]
      constructor
      · intro hne
        by_contra hnot
        push Not at hnot
        apply hne; ext j; rw [bSymbolRead_apply_val, hce1_eq]
        fin_cases j <;> simp only [add_zero, Pi.zero_apply]
        · have ht1 : t.1 ≠ 1 := fun h ↦ hnot.2 (Fin.ext h)
          simp [Nat.mod_eq_of_lt t.2, ht1]
        · have ht0 : t.1 ≠ 0 := fun h ↦ hnot.1 (Fin.ext h)
          have hmod1 : (t.1 + 1) % 25 ≠ 1 := by have := t.2; omega
          simp [hmod1]
      · rintro (rfl | rfl) h0
        · have h1 := congrFun h0 1
          rw [bSymbolRead_apply_val, hce1_eq] at h1; simp at h1
        · have h1 := congrFun h0 0
          rw [bSymbolRead_apply_val, hce1_eq] at h1; simp at h1
    rw [hfilt]; decide
  have hz2_one : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  have hwt_ge2 : ∀ x : Fin 4 → ZMod 2, x ≠ 0 → 2 ≤ bSymbolWeight 2 (c x) := fun x hx0 ↦ by
    by_cases h023 : x 0 ≠ 0 ∨ x 2 ≠ 0 ∨ x 3 ≠ 0
    · exact (by omega : 2 ≤ 14).trans (hwt_big x h023)
    · push Not at h023
      have hx1 : x 1 = 1 := hz2_one (x 1) fun h1 ↦ hx0 (funext fun i ↦ by
        fin_cases i <;> [exact h023.1; exact h1; exact h023.2.1; exact h023.2.2])
      have hxeq : x = e1 := funext fun i ↦ by
        fin_cases i <;> [exact h023.1; exact hx1; exact h023.2.1; exact h023.2.2]
      rw [hxeq, hwt_e1]
  have hc0 : c 0 = 0 := by
    ext i; dsimp only [c]; split_ifs
    · rfl
    · split <;> rfl
  have hmin : minPairDist (C : Set (Fin 25 → ZMod 2)) = 2 := by
    rw [minPairDist_eq_bSymbolMinDist]
    refine le_antisymm ?_ ?_
    · have hmem1 : c e1 ∈ (C : Set (Fin 25 → ZMod 2)) := hrange ▸ ⟨e1, rfl⟩
      have hmem0 : (0 : Fin 25 → ZMod 2) ∈ (C : Set (Fin 25 → ZMod 2)) := C.zero_mem
      have hne : c e1 ≠ 0 := fun h ↦ by
        have := congrFun h 1; rw [hce1_eq] at this; simp at this
      have hle := bSymbolMinDist_le (b := 2) hmem1 hmem0 hne
      rwa [bSymbolDist_zero_right, hwt_e1] at hle
    · rw [le_bSymbolMinDist_iff ⟨c e1, hrange ▸ ⟨e1, rfl⟩, 0, C.zero_mem, fun h ↦ by
        have := congrFun h 1; rw [hce1_eq] at this; simp at this⟩]
      intro u hu v hv huv
      obtain ⟨x, rfl⟩ := (Set.ext_iff.mp hrange u).mpr hu
      obtain ⟨y, rfl⟩ := (Set.ext_iff.mp hrange v).mpr hv
      have hxy : x - y ≠ 0 := sub_ne_zero.mpr (fun h ↦ huv (congrArg c h))
      have hcsub : c (x - y) = c x - c y := by
        have := hc_add (x - y) y; rw [sub_add_cancel] at this; exact eq_sub_of_add_eq this.symm
      rw [bSymbolDist_eq_bSymbolWeight_sub, ← hcsub]
      exact hwt_ge2 (x - y) hxy
  have hserv : ServesAsPairFCSPC (C : Set (Fin 25 → ZMod 2)) f 2 13 := by
    rw [servesAsPairFCSPC_iff_exists_inj_range]
    refine ⟨c, hinj_c, hrange, fun x₁ x₂ hne ↦ ?_, fun x₁ x₂ hne ↦ ?_⟩
    · have hcsub : c (x₁ - x₂) = c x₁ - c x₂ := by
        have := hc_add (x₁ - x₂) x₂; rw [sub_add_cancel] at this; exact eq_sub_of_add_eq this.symm
      rw [bSymbolDist_eq_bSymbolWeight_sub, ← hcsub]
      exact hwt_ge2 (x₁ - x₂) (sub_ne_zero.mpr hne)
    · have hcsub : c (x₁ - x₂) = c x₁ - c x₂ := by
        have := hc_add (x₁ - x₂) x₂; rw [sub_add_cancel] at this; exact eq_sub_of_add_eq this.symm
      rw [bSymbolDist_eq_bSymbolWeight_sub, ← hcsub]
      exact (by omega : 13 ≤ 14).trans (hwt_big (x₁ - x₂) (Or.inl (sub_ne_zero.mpr hne)))
  have hprof12 : pairGenProfile C 12 = 1 := by
    have he1C : c e1 ∈ C := by rw [← SetLike.mem_coe, ← hrange]; exact ⟨e1, rfl⟩
    have hset : pairGenSet C 12 = {⟨c e1, he1C⟩} := by
      ext ⟨v, hvC⟩
      simp only [mem_pairGenSet, Set.mem_singleton_iff, Subtype.mk.injEq]
      constructor
      · rintro ⟨hpos, hle⟩
        obtain ⟨x, rfl⟩ := (Set.ext_iff.mp hrange v).mpr hvC
        have hx0 : x ≠ 0 := fun h ↦ by
          rw [h, hc0] at hpos; simp at hpos
        by_cases h023 : x 0 ≠ 0 ∨ x 2 ≠ 0 ∨ x 3 ≠ 0
        · have := hwt_big x h023; omega
        · push Not at h023
          have hx1 : x 1 = 1 := hz2_one (x 1) fun h1 ↦ hx0 (funext fun i ↦ by
            fin_cases i <;> [exact h023.1; exact h1; exact h023.2.1; exact h023.2.2])
          have hxeq : x = e1 := funext fun i ↦ by
            fin_cases i <;> [exact h023.1; exact hx1; exact h023.2.1; exact h023.2.2]
          rw [hxeq]
      · rintro rfl; rw [hwt_e1]; omega
    rw [pairGenProfile_def, hset]
    exact finrank_span_singleton fun h ↦ by
      have h1 := congrFun (congrArg Subtype.val h) 1
      dsimp only [Submodule.coe_zero, Pi.zero_apply] at h1
      rw [hce1_eq] at h1; simp at h1
  have hopt_le : optRedundancyPair (ZMod 2) f 2 13 ≤ 11 := by
    let enc : (Fin 4 → ZMod 2) → (Fin (4 + 11) → ZMod 2) := fun x i ↦
      if h : i.1 < 4 then x ⟨i.1, h⟩ else x 0
    refine optRedundancyPair_le (enc := enc) ⟨fun x i ↦ by
      simp only [enc, Fin.val_castAdd, i.2, ↓reduceDIte, Fin.eta], fun x y hxy ↦ ?_,
      fun x y hxy ↦ ?_⟩
    · have henc_ne : enc x ≠ enc y := fun h ↦ hxy (funext fun i ↦ by
        have hi := congrFun h (Fin.castAdd 11 i)
        simpa only [enc, Fin.val_castAdd, i.2, ↓reduceDIte, Fin.eta] using hi)
      have hpos : 0 < hammingDist (enc x) (enc y) :=
        Nat.pos_of_ne_zero (hammingDist_ne_zero.mpr henc_ne)
      rcases eq_or_lt_of_le (hammingDist_le_card_fintype (x := enc x) (y := enc y)) with hfull | hlt
      · simp only [Fintype.card_fin] at hfull
        rw [bSymbolDist_eq_of_hammingDist_eq hfull]; omega
      · simp only [Fintype.card_fin] at hlt
        have := hammingDist_add_one_le_bSymbolDist hpos hlt; omega
    · rw [bSymbolDist_def, hammingDist]
      have hsub : (Finset.univ : Finset (Fin 15)) \ {⟨1, by omega⟩, ⟨2, by omega⟩} ⊆
          Finset.univ.filter fun t : Fin 15 ↦
            bSymbolRead 2 15 (enc x) t ≠ bSymbolRead 2 15 (enc y) t := fun t ht ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
          true_and, not_or] at ht
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun heq ↦ ?_⟩
        have ht1 : t.1 ≠ 1 := fun h ↦ ht.1 (Fin.ext h)
        have ht2 : t.1 ≠ 2 := fun h ↦ ht.2 (Fin.ext h)
        by_cases ht0 : t.1 = 0
        · have h0 := congrFun heq 0
          rw [bSymbolRead_apply_val, bSymbolRead_apply_val] at h0
          have hm0 : (t.1 + (0 : Fin 2).1) % 15 = 0 := by simp [ht0]
          simp only [enc, hm0, Nat.zero_lt_succ, ↓reduceDIte] at h0
          exact hxy h0
        · by_cases ht3 : t.1 = 3
          · have h1 := congrFun heq 1
            rw [bSymbolRead_apply_val, bSymbolRead_apply_val] at h1
            have hm4 : (t.1 + (1 : Fin 2).1) % 15 = 4 := by simp [ht3]
            simp only [enc, hm4, show ¬ (4 < 4) from by omega, ↓reduceDIte] at h1
            exact hxy h1
          · have h0 := congrFun heq 0
            rw [bSymbolRead_apply_val, bSymbolRead_apply_val] at h0
            have hge4 : ¬ ((t.1 + (0 : Fin 2).1) % 15 < 4) := by
              have := t.2; simp only [Fin.val_zero, add_zero, Nat.mod_eq_of_lt this]; omega
            simp only [enc, hge4, ↓reduceDIte] at h0
            exact hxy h0
      have hcard :
          ((Finset.univ : Finset (Fin 15)) \ {⟨1, by omega⟩, ⟨2, by omega⟩}).card = 13 := by
        decide
      exact hcard ▸ Finset.card_le_card hsub
  have hN_ge : 12 ≤ minLengthPairConst (ZMod 2) (2 ^ (4 - pairGenProfile C 12)) 13 - 4 := by
    rw [hprof12]
    obtain ⟨p, hp⟩ := exists_isPairDistCode_eq (F := ZMod 2) (2 ^ (4 - 1)) 13
    have hpl := plotkin_pair_bound_eight hp
    omega
  exact ⟨hsys, hrange, hdim, hmin, hserv, hprof12, hopt_le, hN_ge, by omega⟩

end NestedSubcodeAndQuotientBound

end Papers.arxiv_2609_10989
