module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daksh Pandey, "Cryptanalysis of the
   Legendre Pseudorandom Function over Extension Fields", arXiv:2604.04833 (v3),
   https://arxiv.org/abs/2604.04833. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2604_04833.ActiveAttack

/-!
# Query and Time Complexity of Active Geometric Key Recovery

This module formalizes the query-complexity and search-complexity guarantees of Subsection 4.2 of
Daksh Pandey's *Cryptanalysis of the Legendre Pseudorandom Function over Extension Fields*
(`arXiv:2604.04833v3`, `main.tex`), proving the
$\mathcal{O}(p^r/M)$ complexity of active geometric table-collision key recovery together with
non-degenerate intended-domain witnesses over
$\mathbb{F}_9 = \mathbb{F}_3[x]/(x^2 + 1)$ under standard Lean axioms.

## Main declarations

- **Hitting reference exponents and cardinality lower bound**:
  `activeHitExponents`, `mem_activeHitExponents`, `activeHitExponents_sound`,
  `card_activeHitExponents_ge`.
- **Expected, truncated, pigeonhole, and strided complexity**:
  `activeKeyRecovery_expected_operations`, `activeKeyRecovery_partial_sum_le`,
  `activeKeyRecovery_pigeonhole_search`, `activeKeyRecovery_strided_search`.
- **Non-degenerate $\mathbb{F}_9 = \mathbb{F}_3[x]/(x^2 + 1)$ witnesses**:
  `isPrimitiveRoot_extGen_add_one_F9`, `key_F9_not_mem_primeSubfield`, `key_F9_ne_zero`,
  `activeAttack_F9_witness`, `activeAttack_F9_collision_witness`,
  `activeAttack_F9_boundary_collision_witness`, `activeAttack_F9_expected_operations_witness`.

## Source correspondence

- `main.tex` (Subsection 4.2, `arXiv:2604.04833v3`):
  - Theorem (`\label{thm:active}`, "Active Key Recovery"): `activeHitExponents`,
    `activeHitExponents_sound`, `card_activeHitExponents_ge`,
    `activeKeyRecovery_expected_operations`, `activeKeyRecovery_partial_sum_le`,
    `activeKeyRecovery_pigeonhole_search`, `activeKeyRecovery_strided_search`.
  - Concrete $\mathbb{F}_{3^2}$ instantiation: `isPrimitiveRoot_extGen_add_one_F9`,
    `activeAttack_F9_witness`, `activeAttack_F9_collision_witness`,
    `activeAttack_F9_boundary_collision_witness`,
    `activeAttack_F9_expected_operations_witness`.
-/

public section

open Polynomial

namespace Papers.arxiv_2604_04833

open scoped Papers.arxiv_2604_04833

/-! ### 1. Hitting Exponents and $\mathcal{O}(p^r / M)$ Complexity Bounds -/

section ActiveComplexityBounds

/-- The set $S_{\mathrm{hit}} \subseteq \mathrm{Fin}(p^r - 1)$ of reference exponents $m$
arising from non-zero contiguous $U$-bit target windows within the $M$ chosen geometric queries
$1 \leq i \leq M$. -/
noncomputable def activeHitExponents {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] (r : ℕ) (g K : ExtField p I) (U M : ℕ) :
    Finset (Fin (p ^ r - 1)) := by
  classical
  exact Finset.univ.filter fun m : Fin (p ^ r - 1) ↦
    I.natDegree = r ∧ K ≠ 0 ∧ 0 < U ∧
      ∃ i ∈ Finset.Icc 1 M, i + U ≤ M + 1 ∧
        (∀ t : Fin U, g ^ (i + (t : ℕ)) + K ≠ 0) ∧ g ^ (m : ℕ) * K = g ^ i

/-- Membership characterization of `activeHitExponents`. -/
@[simp]
theorem mem_activeHitExponents {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] (r : ℕ) (g K : ExtField p I) (U M : ℕ)
    (m : Fin (p ^ r - 1)) :
    m ∈ activeHitExponents I r g K U M ↔
      I.natDegree = r ∧ K ≠ 0 ∧ 0 < U ∧
        ∃ i ∈ Finset.Icc 1 M, i + U ≤ M + 1 ∧
          (∀ t : Fin U, g ^ (i + (t : ℕ)) + K ≠ 0) ∧ g ^ (m : ℕ) * K = g ^ i := by
  classical
  unfold activeHitExponents
  simp

private theorem pow_mod_eq_pow {F : Type*} [CommMonoid F] {g : F} {N : ℕ}
    (hg : IsPrimitiveRoot g N) (s : ℕ) :
    g ^ (s % N) = g ^ s := by
  simpa only [geomQuery_def] using geomQuery_mod_of_isPrimitiveRoot hg s

private theorem mod_eq_of_pow_eq {F : Type*} [CommMonoid F] {g : F} {N : ℕ}
    (hg : IsPrimitiveRoot g N) (hN : 0 < N) {a b : ℕ} (h : g ^ a = g ^ b) :
    a % N = b % N :=
  hg.pow_inj (Nat.mod_lt a hN) (Nat.mod_lt b hN)
    ((pow_mod_eq_pow hg a).trans (h.trans (pow_mod_eq_pow hg b).symm))

private theorem mod_injOn_Icc_one {N : ℕ} :
    Set.InjOn (fun i : ℕ ↦ i % N) (Finset.Icc 1 N) := by
  intro a ha b hb hab
  dsimp only at hab
  simp only [Finset.coe_Icc, Set.mem_Icc] at ha hb
  rcases lt_or_eq_of_le ha.2 with ha_lt | rfl <;>
    rcases lt_or_eq_of_le hb.2 with hb_lt | rfl
  · rwa [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hab
  · rw [Nat.mod_self, Nat.mod_eq_of_lt ha_lt] at hab; omega
  · rw [Nat.mod_self, Nat.mod_eq_of_lt hb_lt] at hab; omega
  · rfl

private theorem card_activeHitExponents_nat_bound {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]}
    [Fact (Irreducible I)] {r : ℕ} (hr : I.natDegree = r)
    {g : ExtField p I} (hg : IsPrimitiveRoot g (p ^ r - 1))
    {K : ExtField p I} (hK : K ≠ 0)
    {U M : ℕ} (hU : 0 < U) (hUM : 3 * U ≤ M) (hM : M ≤ p ^ r - 1) :
    M + 3 ≤ 3 * (activeHitExponents I r g K U M).card := by
  classical
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hr_pos : 0 < r := hr ▸ (Fact.out : Irreducible I).natDegree_pos
  have hpr : 2 ≤ p ^ r := le_trans hp (Nat.le_self_pow hr_pos.ne' p)
  have hN_pos : 0 < p ^ r - 1 := by omega
  have hg' : IsPrimitiveRoot g (Fintype.card (ExtField p I) - 1) := by
    rwa [card_extField (Fact.out : Irreducible I) hr]
  obtain ⟨j, ⟨_, hj_eq⟩, _⟩ := existsUnique_discreteLog_inv hg' hK
  let goodIdx : Finset ℕ :=
    (Finset.Icc 1 (M - U + 1)).filter fun i ↦ ∀ t : Fin U, g ^ (i + (t : ℕ)) + K ≠ 0
  let badIdx : Finset ℕ :=
    (Finset.Icc 1 (M - U + 1)).filter fun i ↦ ¬ ∀ t : Fin U, g ^ (i + (t : ℕ)) + K ≠ 0
  have hbad_le : badIdx.card ≤ U := by
    by_cases hne : badIdx.Nonempty
    · obtain ⟨i₀, hi₀⟩ := hne
      simp only [badIdx, Finset.mem_filter, Finset.mem_Icc, not_forall, not_not] at hi₀
      rcases hi₀ with ⟨⟨hi₀_ge, hi₀_le⟩, ⟨t₀, ht₀⟩⟩
      let s₀ : ℕ := i₀ + (t₀ : ℕ)
      have hs₀_mem : s₀ ∈ Finset.Icc 1 (p ^ r - 1) := by
        have := t₀.isLt; rw [Finset.mem_Icc]; omega
      have hsub : badIdx ⊆ Finset.Icc (s₀ + 1 - U) s₀ := by
        intro i hi
        simp only [badIdx, Finset.mem_filter, Finset.mem_Icc, not_forall, not_not] at hi
        rcases hi with ⟨⟨hi_ge, hi_le⟩, ⟨t, ht⟩⟩
        let s : ℕ := i + (t : ℕ)
        have hs_mem : s ∈ Finset.Icc 1 (p ^ r - 1) := by
          have := t.isLt; rw [Finset.mem_Icc]; omega
        have hgs : g ^ s = g ^ s₀ :=
          (eq_neg_of_add_eq_zero_left ht).trans (eq_neg_of_add_eq_zero_left ht₀).symm
        have hs_eq : s = s₀ := mod_injOn_Icc_one hs_mem hs₀_mem (mod_eq_of_pow_eq hg hN_pos hgs)
        have := t.isLt; rw [Finset.mem_Icc]; omega
      exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le U
  have hsum_card : goodIdx.card + badIdx.card = (Finset.Icc 1 (M - U + 1)).card :=
    (Finset.Icc 1 (M - U + 1)).card_filter_add_card_filter_not _
  have hicc_card : (Finset.Icc 1 (M - U + 1)).card = M - U + 1 := by rw [Nat.card_Icc]; omega
  let shift : ℕ → Fin (p ^ r - 1) := fun i ↦ ⟨(i + j) % (p ^ r - 1), Nat.mod_lt _ hN_pos⟩
  have hinj : Set.InjOn shift goodIdx := by
    intro i₁ hi₁ i₂ hi₂ hshift
    have hi₁' : i₁ ∈ Finset.Icc 1 (p ^ r - 1) := by
      have h := (Finset.mem_filter.mp hi₁).1; rw [Finset.mem_Icc] at h ⊢; omega
    have hi₂' : i₂ ∈ Finset.Icc 1 (p ^ r - 1) := by
      have h := (Finset.mem_filter.mp hi₂).1; rw [Finset.mem_Icc] at h ⊢; omega
    have hmodeq : i₁ + j ≡ i₂ + j [MOD p ^ r - 1] := congrArg Fin.val hshift
    exact mod_injOn_Icc_one hi₁' hi₂' (Nat.ModEq.add_right_cancel' j hmodeq)
  have himg_sub : goodIdx.image shift ⊆ activeHitExponents I r g K U M := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
    rcases Finset.mem_filter.mp hi with ⟨hi_icc, hi_nz⟩
    rw [mem_activeHitExponents]
    have hi_bounds := Finset.mem_Icc.mp hi_icc
    refine ⟨hr, hK, hU, i, Finset.mem_Icc.mpr ⟨hi_bounds.1, by omega⟩, by omega, hi_nz, ?_⟩
    change g ^ ((i + j) % (p ^ r - 1)) * K = g ^ i
    rw [pow_mod_eq_pow hg, pow_add, hj_eq, mul_assoc, inv_mul_cancel₀ hK, mul_one]
  have hgood_le_hit : goodIdx.card ≤ (activeHitExponents I r g K U M).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card himg_sub
  omega

/-- Soundness of `activeHitExponents`: every exponent $m \in S_{\mathrm{hit}}$ corresponds to a
non-zero target window starting at some $i \in \{1, \dots, M - U + 1\}$ with
$1 \leq i$ and $i + U - 1 \leq M$ that collides with `refWindow` or its bitwise complement and
algebraically recovers $K$ via `activeKeyRecover`. -/
theorem activeHitExponents_sound {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] {r : ℕ} (hr : I.natDegree = r)
    {g : ExtField p I} (hg : IsPrimitiveRoot g (p ^ r - 1))
    {K : ExtField p I} (hK : K ≠ 0) {U M : ℕ} (hU : 0 < U) (hUM : U ≤ M)
    {m : Fin (p ^ r - 1)} (hm : m ∈ activeHitExponents I r g K U M) :
    ∃ i ∈ Finset.Icc 1 (M - U + 1),
      1 ≤ i ∧ i + U - 1 ≤ M ∧
      (∀ t : Fin U, g ^ (i + (t : ℕ)) + K ≠ 0) ∧
      (geomWindow (ExtField p I) g K U i = refWindow (ExtField p I) g U m.val ∨
        geomWindow (ExtField p I) g K U i =
          bitComplement (refWindow (ExtField p I) g U m.val)) ∧
      activeKeyRecover (ExtField p I) g m.val i = K := by
  rcases (mem_activeHitExponents I r g K U M m).mp hm with
    ⟨_, _, _, i, hi_icc, hi_le, hi_nz, hgm⟩
  have hg' : IsPrimitiveRoot g (Fintype.card (ExtField p I) - 1) := by
    rwa [card_extField (Fact.out : Irreducible I) hr]
  obtain ⟨j, ⟨_, hj_eq⟩, _⟩ := existsUnique_discreteLog_inv hg' hK
  have hN_pos : 0 < Fintype.card (ExtField p I) - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hg_ne : g ≠ 0 := hg'.ne_zero (Nat.ne_of_gt hN_pos)
  have hpow_eq : g ^ (m : ℕ) = g ^ (i + j) := by
    calc
      g ^ (m : ℕ) = (g ^ (m : ℕ) * K) * K⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hK, mul_one]
      _ = g ^ i * g ^ j := by rw [hgm, hj_eq]
      _ = g ^ (i + j) := (pow_add g i j).symm
  have hm_mod : (m : ℕ) ≡ i + j [MOD Fintype.card (ExtField p I) - 1] :=
    mod_eq_of_pow_eq hg' hN_pos hpow_eq
  have hi_bounds := Finset.mem_Icc.mp hi_icc
  refine ⟨i, Finset.mem_Icc.mpr ⟨hi_bounds.1, by omega⟩,
    hi_bounds.1, by omega, hi_nz, ?_, activeKeyRecover_eq_key hg' hK hj_eq hm_mod⟩
  rcases genLegendre_values (ExtField p I) K with hL0 | hL1 | hLm1
  · exact absurd ((genLegendre_eq_zero_iff (ExtField p I) K).mp hL0) hK
  · exact Or.inl (geomWindow_eq_refWindow hg_ne hK hj_eq hL1 U i m.val hm_mod)
  · exact Or.inr
      (geomWindow_eq_bitComplement_refWindow hg_ne hK hj_eq hLm1 U i m.val hm_mod hi_nz)

/-- Lower bound on the number of hitting reference exponents: given $M$ chosen geometric queries
with $0 < U$, $3U \leq M$, and $M \leq p^r - 1$, the set $S_{\mathrm{hit}}$ has cardinality at
least $M / 3$. -/
theorem card_activeHitExponents_ge {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] {r : ℕ} (hr : I.natDegree = r)
    {g : ExtField p I} (hg : IsPrimitiveRoot g (p ^ r - 1))
    {K : ExtField p I} (hK : K ≠ 0)
    {U M : ℕ} (hU : 0 < U) (hUM : 3 * U ≤ M) (hM : M ≤ p ^ r - 1) :
    ((activeHitExponents I r g K U M).card : ℝ) ≥ (M : ℝ) / 3 := by
  have hnat := card_activeHitExponents_nat_bound hr hg hK hU hUM hM
  have hreal : (M : ℝ) ≤ 3 * ((activeHitExponents I r g K U M).card : ℝ) := by
    exact_mod_cast (by omega : M ≤ 3 * (activeHitExponents I r g K U M).card)
  linarith

private lemma activeHit_prob_bounds {p : ℕ} [Fact p.Prime] {I : (ZMod p)[X]}
    [Fact (Irreducible I)] {r : ℕ} (hr : I.natDegree = r)
    {g : ExtField p I} (hg : IsPrimitiveRoot g (p ^ r - 1))
    {K : ExtField p I} (hK : K ≠ 0)
    {U M : ℕ} (hU : 0 < U) (hUM : 3 * U ≤ M) (hM : M ≤ p ^ r - 1) :
    let S := activeHitExponents I r g K U M
    (0 : ℝ) < (S.card : ℝ) ∧
      (0 : ℝ) < (p ^ r : ℝ) - 1 ∧
      (0 : ℝ) < (S.card : ℝ) / ((p ^ r : ℝ) - 1) ∧
      (S.card : ℝ) / ((p ^ r : ℝ) - 1) ≤ 1 := by
  intro S
  have hnat : M + 3 ≤ 3 * S.card := card_activeHitExponents_nat_bound hr hg hK hU hUM hM
  have hM_pos : 0 < M := by omega
  have hS_pos_nat : 0 < S.card := by omega
  have hS_le_nat : S.card ≤ p ^ r - 1 := by simpa using Finset.card_le_univ S
  have hN_pos_nat : 0 < p ^ r - 1 := Nat.lt_of_lt_of_le hM_pos hM
  have hpr_ge : 1 ≤ p ^ r := le_trans (Nat.succ_le_of_lt hN_pos_nat) (Nat.sub_le (p ^ r) 1)
  have hN_cast : ((p ^ r - 1 : ℕ) : ℝ) = (p ^ r : ℝ) - 1 := by
    rw [Nat.cast_sub hpr_ge, Nat.cast_pow, Nat.cast_one]
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_pos_nat
  have hN_pos : (0 : ℝ) < (p ^ r : ℝ) - 1 := hN_cast ▸ Nat.cast_pos.mpr hN_pos_nat
  have hS_le : (S.card : ℝ) ≤ (p ^ r : ℝ) - 1 := hN_cast ▸ Nat.cast_le.mpr hS_le_nat
  exact ⟨hS_pos, hN_pos, div_pos hS_pos hN_pos, (div_le_one hN_pos).mpr hS_le⟩

/-- **Expected Complexity of Active Key Recovery**: under $M$ chosen geometric queries with
$0 < U$, $3U \leq M$, and $M \leq p^r - 1$, the expected number of uniform random reference
queries $\sum_{k=0}^\infty (1 - |S_{\mathrm{hit}}|/(p^r - 1))^k$ equals
$(p^r - 1) / |S_{\mathrm{hit}}|$ and is bounded above by $3 p^r / M$. -/
theorem activeKeyRecovery_expected_operations {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] {r : ℕ} (hr : I.natDegree = r)
    {g : ExtField p I} (hg : IsPrimitiveRoot g (p ^ r - 1))
    {K : ExtField p I} (hK : K ≠ 0)
    {U M : ℕ} (hU : 0 < U) (hUM : 3 * U ≤ M) (hM : M ≤ p ^ r - 1) :
    let S := activeHitExponents I r g K U M
    (∑' k : ℕ, (1 - (S.card : ℝ) / (p ^ r - 1 : ℝ)) ^ k =
      (p ^ r - 1 : ℝ) / (S.card : ℝ)) ∧
    (∑' k : ℕ, (1 - (S.card : ℝ) / (p ^ r - 1 : ℝ)) ^ k ≤
      3 * (p ^ r : ℝ) / (M : ℝ)) := by
  intro S
  rcases activeHit_prob_bounds hr hg hK hU hUM hM with ⟨hS_pos, hN_pos, hq_pos, hq_le⟩
  let q : ℝ := (S.card : ℝ) / ((p ^ r : ℝ) - 1)
  have hα_nonneg : 0 ≤ 1 - q := sub_nonneg.mpr hq_le
  have hα_lt : 1 - q < 1 := sub_lt_self 1 hq_pos
  have htsum : ∑' k : ℕ, (1 - q) ^ k = ((p ^ r : ℝ) - 1) / (S.card : ℝ) := by
    rw [tsum_geometric_of_lt_one hα_nonneg hα_lt, sub_sub_cancel, inv_div]
  refine ⟨htsum, ?_⟩
  rw [htsum]
  have hM_pos_real : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_lb : (M : ℝ) / 3 ≤ (S.card : ℝ) :=
    card_activeHitExponents_ge I hr hg hK hU hUM hM
  have hinv : 1 / (S.card : ℝ) ≤ 3 / (M : ℝ) := by
    rw [div_le_div_iff₀ hS_pos hM_pos_real]
    linarith
  calc
    ((p ^ r : ℝ) - 1) / (S.card : ℝ)
        = ((p ^ r : ℝ) - 1) * (1 / (S.card : ℝ)) := by ring
    _ ≤ ((p ^ r : ℝ) - 1) * (3 / (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hinv (le_of_lt hN_pos)
    _ ≤ (p ^ r : ℝ) * (3 / (M : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 3 * (p ^ r : ℝ) / (M : ℝ) := by ring

/-- Finite partial-sum bound for the expected query cost: for every truncation horizon
$n \in \mathbb{N}$, the $n$-step partial expectation sum is at most $3 p^r / M$. -/
theorem activeKeyRecovery_partial_sum_le {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] {r : ℕ} (hr : I.natDegree = r)
    {g : ExtField p I} (hg : IsPrimitiveRoot g (p ^ r - 1))
    {K : ExtField p I} (hK : K ≠ 0)
    {U M : ℕ} (hU : 0 < U) (hUM : 3 * U ≤ M) (hM : M ≤ p ^ r - 1) (n : ℕ) :
    let S := activeHitExponents I r g K U M
    ∑ k ∈ Finset.range n, (1 - (S.card : ℝ) / (p ^ r - 1 : ℝ)) ^ k ≤
      3 * (p ^ r : ℝ) / (M : ℝ) := by
  intro S
  rcases activeHit_prob_bounds hr hg hK hU hUM hM with ⟨hS_pos, _, hq_pos, hq_le⟩
  let q : ℝ := (S.card : ℝ) / ((p ^ r : ℝ) - 1)
  have hα_nonneg : 0 ≤ 1 - q := sub_nonneg.mpr hq_le
  have hα_ne : 1 - q ≠ 1 := by linarith
  change ∑ k ∈ Finset.range n, (1 - q) ^ k ≤ 3 * (p ^ r : ℝ) / (M : ℝ)
  rw [geom_sum_eq hα_ne, ← neg_div_neg_eq, neg_sub, neg_sub]
  have hpow_nonneg : 0 ≤ (1 - q) ^ n := pow_nonneg hα_nonneg n
  have hle_inv : (1 - (1 - q) ^ n) / (1 - (1 - q)) ≤ ((p ^ r : ℝ) - 1) / (S.card : ℝ) := by
    rw [sub_sub_cancel 1 q, div_le_div_iff₀ hq_pos hS_pos]
    calc
      (1 - (1 - q) ^ n) * (S.card : ℝ)
          ≤ 1 * (S.card : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hS_pos)
      _ = ((p ^ r : ℝ) - 1) * q := by dsimp [q]; field_simp
  have hexp := (activeKeyRecovery_expected_operations I hr hg hK hU hUM hM).1
  have hbound := (activeKeyRecovery_expected_operations I hr hg hK hU hUM hM).2
  change ∑' k : ℕ, (1 - q) ^ k = ((p ^ r : ℝ) - 1) / (S.card : ℝ) at hexp
  change ∑' k : ℕ, (1 - q) ^ k ≤ 3 * (p ^ r : ℝ) / (M : ℝ) at hbound
  exact hle_inv.trans (hexp ▸ hbound)

/-- **Discrete Pigeonhole Bound for Distinct Reference Queries**: any injective sequence of $k$
reference exponents $q : \mathrm{Fin}\,k \to \mathrm{Fin}(p^r - 1)$ with
$(p^r - 1) - \lfloor M / 3 \rfloor < k$ contains a hitting exponent in $S_{\mathrm{hit}}$. -/
theorem activeKeyRecovery_pigeonhole_search {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] {r : ℕ} (hr : I.natDegree = r)
    {g : ExtField p I} (hg : IsPrimitiveRoot g (p ^ r - 1))
    {K : ExtField p I} (hK : K ≠ 0)
    {U M k : ℕ} (hU : 0 < U) (hUM : 3 * U ≤ M) (hM : M ≤ p ^ r - 1)
    (hk : (p ^ r - 1) - M / 3 < k)
    (q : Fin k → Fin (p ^ r - 1)) (hq : Function.Injective q) :
    ∃ idx : Fin k, q idx ∈ activeHitExponents I r g K U M := by
  classical
  have hnat := card_activeHitExponents_nat_bound hr hg hK hU hUM hM
  have hM3 : M / 3 ≤ (activeHitExponents I r g K U M).card := by omega
  by_contra hnone
  push Not at hnone
  have hsub : Finset.univ.image q ⊆ Finset.univ \ activeHitExponents I r g K U M := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨idx, _, rfl⟩
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnone idx⟩
  have hcard1 : (Finset.univ.image q).card = k := by
    rw [Finset.card_image_of_injective Finset.univ hq, Finset.card_fin]
  have hcard2 :
      (Finset.univ \ activeHitExponents I r g K U M).card =
        (p ^ r - 1) - (activeHitExponents I r g K U M).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hle := Finset.card_le_card hsub
  omega

/-- **Deterministic Strided $\mathcal{O}(p^r / M)$ Search**: given $M$ chosen geometric queries
with $0 < U$, $3U \leq M$, and $M \leq p^r - 1$, there exists an explicit deterministic set of
reference exponents $Q \subseteq \mathrm{Fin}(p^r - 1)$ of cardinality
$|Q| \leq 12 (p^r - 1) / M + 1$ that intersects $S_{\mathrm{hit}}$ non-trivially for every
non-zero secret key $K$. -/
theorem activeKeyRecovery_strided_search {p : ℕ} [Fact p.Prime] (I : (ZMod p)[X])
    [Fact (Irreducible I)] {r : ℕ} (hr : I.natDegree = r)
    {g : ExtField p I} (hg : IsPrimitiveRoot g (p ^ r - 1))
    {U M : ℕ} (hU : 0 < U) (hUM : 3 * U ≤ M) (hM : M ≤ p ^ r - 1) :
    ∃ Q : Finset (Fin (p ^ r - 1)),
      Q.card ≤ 12 * (p ^ r - 1) / M + 1 ∧
      ∀ {K : ExtField p I}, K ≠ 0 → (Q ∩ activeHitExponents I r g K U M).Nonempty := by
  classical
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hr_pos : 0 < r := hr ▸ (Fact.out : Irreducible I).natDegree_pos
  have hpr : 2 ≤ p ^ r := le_trans hp (Nat.le_self_pow hr_pos.ne' p)
  have hN_pos : 0 < p ^ r - 1 := by omega
  let step : ℕ := (M + 5) / 6
  have hstep_pos : 0 < step := by dsimp only [step]; omega
  let Q : Finset (Fin (p ^ r - 1)) :=
    (Finset.range (2 * (p ^ r - 1) / step + 1)).image
      fun q ↦ ⟨(q * step) % (p ^ r - 1), Nat.mod_lt _ hN_pos⟩
  refine ⟨Q, ?_, ?_⟩
  · have hcardQ : Q.card ≤ 2 * (p ^ r - 1) / step + 1 :=
      (Finset.card_image_le).trans (le_of_eq (Finset.card_range _))
    have hM_pos : 0 < M := by omega
    have hM6 : M ≤ 6 * step := by dsimp only [step]; omega
    have hdiv : 2 * (p ^ r - 1) / step ≤ 12 * (p ^ r - 1) / M := by
      rw [Nat.le_div_iff_mul_le hM_pos]
      calc
        (2 * (p ^ r - 1) / step) * M
            ≤ (2 * (p ^ r - 1) / step) * (6 * step) := Nat.mul_le_mul_left _ hM6
        _ = 6 * ((2 * (p ^ r - 1) / step) * step) := by ring
        _ ≤ 6 * (2 * (p ^ r - 1)) :=
            Nat.mul_le_mul_left 6 (Nat.div_mul_le_self (2 * (p ^ r - 1)) step)
        _ = 12 * (p ^ r - 1) := by ring
    exact hcardQ.trans (Nat.add_le_add_right hdiv 1)
  · intro K hK
    have hg' : IsPrimitiveRoot g (Fintype.card (ExtField p I) - 1) := by
      rwa [card_extField (Fact.out : Irreducible I) hr]
    obtain ⟨j, ⟨hj_lt, hj_eq⟩, _⟩ := existsUnique_discreteLog_inv hg' hK
    rw [card_extField (Fact.out : Irreducible I) hr] at hj_lt
    have hcont : ∃ u v : ℕ, 1 ≤ u ∧ u ≤ v ∧ v ≤ M - U + 1 ∧ M - 2 * U + 1 ≤ 2 * (v - u + 1) ∧
        ∀ i : ℕ, u ≤ i → i ≤ v → ∀ t : Fin U, g ^ (i + (t : ℕ)) + K ≠ 0 := by
      by_cases hex : ∃ s₀ : ℕ, 1 ≤ s₀ ∧ s₀ ≤ M ∧ g ^ s₀ = -K
      · rcases hex with ⟨s₀, hs₀_ge, hs₀_le, hgs₀⟩
        have hunique_s : ∀ s : ℕ, 1 ≤ s → s ≤ M → g ^ s = -K → s = s₀ := fun s hs1 hsM hgs ↦
          mod_injOn_Icc_one
            (Finset.mem_Icc.mpr ⟨hs1, hsM.trans hM⟩)
            (Finset.mem_Icc.mpr ⟨hs₀_ge, hs₀_le.trans hM⟩)
            (mod_eq_of_pow_eq hg hN_pos (hgs.trans hgs₀.symm))
        have havoid : ∀ i : ℕ, 1 ≤ i → i ≤ M - U + 1 →
            (i + U ≤ s₀ ∨ s₀ + 1 ≤ i) → ∀ t : Fin U, g ^ (i + (t : ℕ)) + K ≠ 0 := by
          intro i _ _ hdisj t hzero
          have := t.isLt
          have := hunique_s (i + (t : ℕ)) (by omega) (by omega) (eq_neg_of_add_eq_zero_left hzero)
          omega
        by_cases hleft : M - 2 * U + 1 ≤ 2 * (s₀ - U)
        · exact ⟨1, s₀ - U, by omega, by omega, by omega, by omega,
            fun i hi1 hiv ↦ havoid i hi1 (by omega) (Or.inl (by omega))⟩
        · exact ⟨s₀ + 1, M - U + 1, by omega, by omega, le_rfl, by omega,
            fun i hi1 hiv ↦ havoid i (by omega) hiv (Or.inr hi1)⟩
      · push Not at hex
        refine ⟨1, M - U + 1, by omega, by omega, le_rfl, by omega, fun i hi1 hiL t hzero ↦ ?_⟩
        have := t.isLt
        exact hex (i + (t : ℕ)) (by omega) (by omega) (eq_neg_of_add_eq_zero_left hzero)
    rcases hcont with ⟨u, v, hu1, huv, hvL, hlen, hgood_uv⟩
    have hvN : v ≤ p ^ r - 1 := by omega
    have hstep_le : step ≤ v - u + 1 := by dsimp only [step]; omega
    let q : ℕ := (u + j + step - 1) / step
    have hqu : u + j ≤ q * step := by
      have hmod := Nat.div_add_mod (u + j + step - 1) step
      have hlt := Nat.mod_lt (u + j + step - 1) hstep_pos
      dsimp only [q]; rw [mul_comm]; omega
    have hqv : q * step ≤ v + j := by
      have hdiv_le : q ≤ (v + j) / step := Nat.div_le_div_right (by omega)
      exact (Nat.mul_le_mul_right step hdiv_le).trans (Nat.div_mul_le_self (v + j) step)
    have hq_range : q ∈ Finset.range (2 * (p ^ r - 1) / step + 1) := by
      rw [Finset.mem_range]
      have hq_le : q ≤ (2 * (p ^ r - 1)) / step :=
        (Nat.le_div_iff_mul_le hstep_pos).mpr (by omega)
      omega
    let m : Fin (p ^ r - 1) := ⟨(q * step) % (p ^ r - 1), Nat.mod_lt _ hN_pos⟩
    refine ⟨m, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hq_range, ?_⟩⟩
    rw [mem_activeHitExponents]
    let i : ℕ := q * step - j
    have hi_eq : i + j = q * step := by dsimp only [i]; omega
    have hi_ge : u ≤ i := by dsimp only [i]; omega
    have hi_le : i ≤ v := by dsimp only [i]; omega
    refine ⟨hr, hK, hU, i, Finset.mem_Icc.mpr ⟨hu1.trans hi_ge, by omega⟩, by omega,
      hgood_uv i hi_ge hi_le, ?_⟩
    change g ^ ((q * step) % (p ^ r - 1)) * K = g ^ i
    rw [pow_mod_eq_pow hg, ← hi_eq, pow_add, hj_eq, mul_assoc, inv_mul_cancel₀ hK, mul_one]

end ActiveComplexityBounds

/-! ### 2. Non-Degenerate Witness over $\mathbb{F}_9 = \mathbb{F}_3[x]/(x^2 + 1)$ -/

section WitnessF9

private theorem extGen_F9_sq :
    (extGen 3 : ExtField 3 (X ^ 2 + 1)) ^ 2 = -1 := by
  have h := extGen_aeval_eq_zero 3 (X ^ 2 + 1 : (ZMod 3)[X])
  simp only [map_add, map_pow, aeval_X, map_one] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem three_F9_eq_zero :
    (3 : ExtField 3 (X ^ 2 + 1)) = 0 := by
  exact_mod_cast CharP.cast_eq_zero (ExtField 3 (X ^ 2 + 1)) 3

private theorem extGen_add_one_F9_sq :
    (extGen 3 + 1 : ExtField 3 (X ^ 2 + 1)) ^ 2 = -(extGen 3) := by
  calc
    (extGen 3 + 1 : ExtField 3 (X ^ 2 + 1)) ^ 2
        = (extGen 3) ^ 2 + 2 * extGen 3 + 1 := by ring
    _ = (3 : ExtField 3 (X ^ 2 + 1)) * extGen 3 - extGen 3 := by rw [extGen_F9_sq]; ring
    _ = -(extGen 3) := by rw [three_F9_eq_zero, zero_mul, zero_sub]

private theorem extGen_add_one_F9_pow_four :
    (extGen 3 + 1 : ExtField 3 (X ^ 2 + 1)) ^ 4 = -1 := by
  calc
    (extGen 3 + 1 : ExtField 3 (X ^ 2 + 1)) ^ 4
        = ((extGen 3 + 1 : ExtField 3 (X ^ 2 + 1)) ^ 2) ^ 2 := by ring
    _ = -1 := by rw [extGen_add_one_F9_sq, neg_sq, extGen_F9_sq]

/-- In $\mathbb{F}_9 = \mathbb{F}_3[x]/(x^2 + 1)$, the element $g = x + 1$ is a primitive
$8$-th root of unity generating $\mathbb{F}_9^\times$. -/
theorem isPrimitiveRoot_extGen_add_one_F9 :
    IsPrimitiveRoot (extGen 3 + 1 : ExtField 3 (X ^ 2 + 1)) (3 ^ 2 - 1) := by
  rw [show (3 ^ 2 - 1 : ℕ) = 8 by decide, IsPrimitiveRoot.iff_def]
  let g : ExtField 3 (X ^ 2 + 1) := extGen 3 + 1
  have hg4 : g ^ 4 = -1 := extGen_add_one_F9_pow_four
  have hg8 : g ^ 8 = 1 := by rw [show g ^ 8 = (g ^ 4) ^ 2 by ring, hg4]; norm_num
  have hchar : ringChar (ExtField 3 (X ^ 2 + 1)) ≠ 2 := by
    rw [ringChar.eq (ExtField 3 (X ^ 2 + 1)) 3]; decide
  have hne : (-1 : ExtField 3 (X ^ 2 + 1)) ≠ 1 :=
    Ring.neg_one_ne_one_of_char_ne_two hchar
  refine ⟨hg8, fun l hl ↦ ?_⟩
  rw [Nat.dvd_iff_mod_eq_zero]
  set k := l % 8
  have hk_lt : k < 8 := Nat.mod_lt l (by decide)
  have hgk : g ^ k = 1 := by
    have hpow : g ^ l = (g ^ 8) ^ (l / 8) * g ^ k := by
      conv_lhs => rw [← Nat.div_add_mod l 8, pow_add, pow_mul]
    rw [hl, hg8, one_pow, one_mul] at hpow
    exact hpow.symm
  have hsmall : ∀ m : ℕ, m ≤ 3 → g ^ m = 1 → m = 0 := by
    intro m hm hgm
    interval_cases m
    · rfl
    · exact absurd (hg4.symm.trans (by rw [show g ^ 4 = (g ^ 1) ^ 4 by ring, hgm, one_pow])) hne
    · exact absurd (hg4.symm.trans (by rw [show g ^ 4 = (g ^ 2) ^ 2 by ring, hgm, one_pow])) hne
    · have hg2 : g ^ 2 = 1 := by
        calc g ^ 2 = g ^ 2 * (g ^ 3) ^ 2 := by rw [hgm, one_pow, mul_one]
          _ = 1 := by rw [show g ^ 2 * (g ^ 3) ^ 2 = g ^ 8 by ring, hg8]
      exact absurd (hg4.symm.trans (by rw [show g ^ 4 = (g ^ 2) ^ 2 by ring, hg2, one_pow])) hne
  by_cases hk3 : k ≤ 3
  · exact hsmall k hk3 hgk
  · by_cases hk4 : k = 4
    · exact absurd (hg4.symm.trans (hk4 ▸ hgk)) hne
    · have hg_rem : g ^ (8 - k) = 1 := by
        have hmul : g ^ k * g ^ (8 - k) = g ^ 8 := by
          rw [← pow_add, show k + (8 - k) = 8 by omega]
        rwa [hgk, one_mul, hg8] at hmul
      exact absurd (hsmall (8 - k) (by omega) hg_rem) (by omega)

/-- The concrete secret key $K = 2x + 1 \in \mathbb{F}_9 = \mathbb{F}_3[x]/(x^2 + 1)$ does not
lie in the prime subfield $\mathbb{F}_3$. -/
theorem key_F9_not_mem_primeSubfield :
    (2 * extGen 3 + 1 : ExtField 3 (X ^ 2 + 1)) ∉
      Set.range (algebraMap (ZMod 3) (ExtField 3 (X ^ 2 + 1))) := by
  rintro ⟨c, hc⟩
  have h1 : extCoeff irreducible_X_sq_add_one_zmod3 natDegree_X_sq_add_one_zmod3
      (2 * extGen 3 + 1 : ExtField 3 (X ^ 2 + 1)) ⟨1, by omega⟩ = (2 : ZMod 3) := by
    rw [show (2 * extGen 3 + 1 : ExtField 3 (X ^ 2 + 1)) = extGen 3 + extGen 3 + 1 by ring,
      extCoeff_add, extCoeff_add,
      extCoeff_extGen irreducible_X_sq_add_one_zmod3 natDegree_X_sq_add_one_zmod3 (by omega),
      extCoeff_one]
    decide
  have h2 : extCoeff irreducible_X_sq_add_one_zmod3 natDegree_X_sq_add_one_zmod3
      (algebraMap (ZMod 3) (ExtField 3 (X ^ 2 + 1)) c) ⟨1, by omega⟩ = 0 := by
    rw [extCoeff_algebraMap]; simp
  rw [← hc, h2] at h1
  revert h1; decide

/-- The concrete non-prime-field secret key $K = 2x + 1 \in \mathbb{F}_9$ is nonzero. -/
theorem key_F9_ne_zero :
    (2 * extGen 3 + 1 : ExtField 3 (X ^ 2 + 1)) ≠ 0 := by
  intro hzero
  exact key_F9_not_mem_primeSubfield ⟨0, by rw [map_zero, hzero]⟩

/-- Concrete active cryptanalysis witness in $\mathbb{F}_9 = \mathbb{F}_3[x]/(x^2 + 1)$: for
primitive generator $g = x + 1$ and non-prime-field key $K = 2x + 1$, $K$ is a quadratic
non-residue with $g^5 = K^{-1}$, the factoring identity holds with shift $j = 5$, and
`activeKeyRecover` recovers $K = 2x + 1$ from collision $(i = 0, m = 5)$. -/
theorem activeAttack_F9_witness :
    let g : ExtField 3 (X ^ 2 + 1) := extGen 3 + 1
    let K : ExtField 3 (X ^ 2 + 1) := 2 * extGen 3 + 1
    g ^ 5 = K⁻¹ ∧
      genLegendre (ExtField 3 (X ^ 2 + 1)) K = -1 ∧
      (∀ i : ℕ, genLegendre (ExtField 3 (X ^ 2 + 1)) (g ^ i + K) =
        -genLegendre (ExtField 3 (X ^ 2 + 1)) (g ^ (i + 5) + 1)) ∧
      activeKeyRecover (ExtField 3 (X ^ 2 + 1)) g 5 0 = K := by
  intro g K
  have hg := isPrimitiveRoot_extGen_add_one_F9
  have hg' : IsPrimitiveRoot g (Fintype.card (ExtField 3 (X ^ 2 + 1)) - 1) := by
    rwa [card_extField_F9]
  have hchar : ringChar (ExtField 3 (X ^ 2 + 1)) ≠ 2 := by
    rw [ringChar.eq (ExtField 3 (X ^ 2 + 1)) 3]; decide
  have hK := key_F9_ne_zero
  have hg3 : g ^ 3 = K := by
    calc
      g ^ 3 = g ^ 2 * g := by ring
      _ = -((extGen 3) ^ 2) - extGen 3 := by rw [extGen_add_one_F9_sq]; ring
      _ = 1 - extGen 3 + (3 : ExtField 3 (X ^ 2 + 1)) * extGen 3 := by
          rw [extGen_F9_sq, three_F9_eq_zero, zero_mul, add_zero, neg_neg]
      _ = K := by dsimp [K]; ring
  have hg8 : g ^ 8 = 1 := by
    have h := hg.pow_eq_one
    rwa [show (3 ^ 2 - 1 : ℕ) = 8 by decide] at h
  have hg5 : g ^ 5 = K⁻¹ := eq_inv_of_mul_eq_one_left
    (by rw [← hg3, ← pow_add, show 5 + 3 = 8 by decide, hg8])
  have hLK : genLegendre (ExtField 3 (X ^ 2 + 1)) K = -1 := by
    rw [← hg3, genLegendre_primitiveRoot_pow hchar hg' 3]; norm_num
  obtain ⟨j, hj_lt, hj_eq, hfac⟩ :=
    factoringIdentity_extField (X ^ 2 + 1) natDegree_X_sq_add_one_zmod3 hg hK
  have hj5 : j = 5 := hg'.pow_inj (by rwa [card_extField_F9])
    (by rw [card_extField_F9]; decide) (hj_eq.trans hg5.symm)
  subst hj5
  refine ⟨hg5, hLK, fun i ↦ ?_, ?_⟩
  · dsimp only [g, K]; rw [hfac i, hLK, neg_one_mul]
  · exact activeKeyRecover_eq_key hg' hK hg5 (by rw [zero_add])

private theorem prfBit_F9_g_pow (n : ℕ) :
    prfBit (ExtField 3 (X ^ 2 + 1)) ((extGen 3 + 1) ^ n) =
      if n % 2 = 0 then 0 else 1 := by
  have hg' : IsPrimitiveRoot (extGen 3 + 1 : ExtField 3 (X ^ 2 + 1))
      (Fintype.card (ExtField 3 (X ^ 2 + 1)) - 1) := by
    simpa [card_extField_F9] using isPrimitiveRoot_extGen_add_one_F9
  have hchar : ringChar (ExtField 3 (X ^ 2 + 1)) ≠ 2 := by
    rw [ringChar.eq (ExtField 3 (X ^ 2 + 1)) 3]; decide
  exact prfBit_primitiveRoot_pow hchar hg' n

private theorem referencePRF_F9_mod8 (m : ℕ) :
    referencePRF (ExtField 3 (X ^ 2 + 1)) (extGen 3 + 1) m =
      ![0, 1, 1, 1, 0, 0, 1, 0] ⟨m % 8, Nat.mod_lt m (by decide)⟩ := by
  let g : ExtField 3 (X ^ 2 + 1) := extGen 3 + 1
  have hg8 : IsPrimitiveRoot g 8 := by
    simpa only [show (3 ^ 2 - 1 : ℕ) = 8 by decide] using isPrimitiveRoot_extGen_add_one_F9
  rw [← referencePRF_mod_of_isPrimitiveRoot (ExtField 3 (X ^ 2 + 1)) hg8 m, referencePRF_def]
  set k := m % 8
  have hk : k < 8 := Nat.mod_lt m (by decide)
  change prfBit (ExtField 3 (X ^ 2 + 1)) (g ^ k + 1) =
    ![0, 1, 1, 1, 0, 0, 1, 0] ⟨k, hk⟩
  have hg2 : g ^ 2 = -(extGen 3) := extGen_add_one_F9_sq
  have hg4 : g ^ 4 = -1 := extGen_add_one_F9_pow_four
  have h3 := three_F9_eq_zero
  have hx2 := extGen_F9_sq
  interval_cases k
  · have h : g ^ 0 + 1 = g ^ 4 := by
      calc g ^ 0 + 1 = (3 : ExtField 3 (X ^ 2 + 1)) - 1 := by ring
        _ = g ^ 4 := by rw [h3, zero_sub, hg4]
    rw [h, prfBit_F9_g_pow]; simp
  · have h : g ^ 1 + 1 = g ^ 7 := by
      calc g ^ 1 + 1 = extGen 3 + 2 - (3 : ExtField 3 (X ^ 2 + 1)) := by
            rw [h3, sub_zero]; dsimp [g]; ring
        _ = g ^ 4 * (g ^ 2 * g) := by rw [hg4, hg2]; dsimp [g]; linear_combination -hx2
        _ = g ^ 7 := by ring
    rw [h, prfBit_F9_g_pow]; simp
  · have h : g ^ 2 + 1 = g ^ 3 := by
      calc g ^ 2 + 1 = -(extGen 3) + 1 := by rw [hg2]
        _ = g ^ 2 * g := by rw [hg2]; dsimp [g]; linear_combination hx2
        _ = g ^ 3 := by ring
    rw [h, prfBit_F9_g_pow]; simp
  · have h : g ^ 3 + 1 = g ^ 5 := by
      calc g ^ 3 + 1 = g ^ 2 * g + 1 - (3 : ExtField 3 (X ^ 2 + 1)) := by
            rw [h3, sub_zero]; ring
        _ = g ^ 4 * g := by rw [hg2, hg4]; dsimp [g]; linear_combination -hx2
        _ = g ^ 5 := by ring
    rw [h, prfBit_F9_g_pow]; simp
  · rw [show g ^ 4 + 1 = 0 by rw [hg4, neg_add_cancel], prfBit_zero]; simp
  · have h : g ^ 5 + 1 = g ^ 2 := by
      calc g ^ 5 + 1 = g ^ 4 * g + 1 := by ring
        _ = g ^ 2 := by rw [hg4, hg2]; dsimp [g]; ring
    rw [h, prfBit_F9_g_pow]; simp
  · have h : g ^ 6 + 1 = g ^ 1 := by
      calc g ^ 6 + 1 = g ^ 4 * g ^ 2 + 1 := by ring
        _ = g ^ 1 := by rw [hg4, hg2]; dsimp [g]; ring
    rw [h, prfBit_F9_g_pow]; simp
  · have h : g ^ 7 + 1 = g ^ 6 := by
      calc g ^ 7 + 1 = g ^ 4 * (g ^ 2 * g) + 1 := by ring
        _ = g ^ 4 * g ^ 2 := by rw [hg4, hg2]; dsimp [g]; linear_combination hx2
        _ = g ^ 6 := by ring
    rw [h, prfBit_F9_g_pow]; simp

/-- Collision-based active key recovery witness in $\mathbb{F}_9 = \mathbb{F}_3[x]/(x^2 + 1)$:
using length-$5$ geometric windows with $g = x + 1$ and $K = 2x + 1$, the window at $i = 0$ is
non-zero, collides via bitwise complement with `refWindow` at $m = 5$, satisfies unconditional
modular unicity modulo $3^2 - 1 = 8$, and recovers $K = 2x + 1$ via
`activeKeyRecovery_collision`. -/
theorem activeAttack_F9_collision_witness :
    let g : ExtField 3 (X ^ 2 + 1) := extGen 3 + 1
    let K : ExtField 3 (X ^ 2 + 1) := 2 * extGen 3 + 1
    (∀ t : Fin 5, g ^ (0 + (t : ℕ)) + K ≠ 0) ∧
      geomWindow (ExtField 3 (X ^ 2 + 1)) g K 5 0 =
        bitComplement (refWindow (ExtField 3 (X ^ 2 + 1)) g 5 5) ∧
      (∀ m' : ℕ,
        (refWindow (ExtField 3 (X ^ 2 + 1)) g 5 m' =
            refWindow (ExtField 3 (X ^ 2 + 1)) g 5 5 ∨
          bitComplement (refWindow (ExtField 3 (X ^ 2 + 1)) g 5 m') =
            refWindow (ExtField 3 (X ^ 2 + 1)) g 5 5) →
          m' ≡ 5 [MOD 3 ^ 2 - 1]) ∧
      activeKeyRecover (ExtField 3 (X ^ 2 + 1)) g 5 0 = K := by
  intro g K
  have hg := isPrimitiveRoot_extGen_add_one_F9
  have hg' : IsPrimitiveRoot g (Fintype.card (ExtField 3 (X ^ 2 + 1)) - 1) := by
    rwa [card_extField_F9]
  have hK := key_F9_ne_zero
  rcases activeAttack_F9_witness with ⟨hg5, hLK, _, _⟩
  have hnonzero : ∀ t : Fin 5, g ^ (0 + (t : ℕ)) + K ≠ 0 := by
    intro t hzero
    have hmul : g ^ (0 + (t : ℕ)) + K = K * (g ^ (0 + (t : ℕ) + 5) + 1) := by
      simpa only [geomQuery_def] using geomQuery_add_key_eq_key_mul g hK hg5 (0 + (t : ℕ))
    rw [hzero, eq_comm, mul_eq_zero] at hmul
    rcases hmul with hK0 | hpow1
    · exact hK hK0
    · have hg8' : IsPrimitiveRoot g 8 := by rwa [show (3 ^ 2 - 1 : ℕ) = 8 by decide] at hg
      have heq_exp : (0 + (t : ℕ) + 5) % 8 = 4 % 8 :=
        mod_eq_of_pow_eq hg8' (by decide)
          ((eq_neg_of_add_eq_zero_left hpow1).trans extGen_add_one_F9_pow_four.symm)
      omega
  have hg_ne : g ≠ 0 := hg'.ne_zero (by rw [card_extField_F9]; decide)
  have hmod5 : 5 ≡ 0 + 5 [MOD Fintype.card (ExtField 3 (X ^ 2 + 1)) - 1] := by rw [zero_add]
  have hcoll : geomWindow (ExtField 3 (X ^ 2 + 1)) g K 5 0 =
      bitComplement (refWindow (ExtField 3 (X ^ 2 + 1)) g 5 5) :=
    geomWindow_eq_bitComplement_refWindow hg_ne hK hg5 hLK 5 0 5 hmod5 hnonzero
  have huniq : ∀ m' : ℕ,
      (refWindow (ExtField 3 (X ^ 2 + 1)) g 5 m' =
          refWindow (ExtField 3 (X ^ 2 + 1)) g 5 5 ∨
        bitComplement (refWindow (ExtField 3 (X ^ 2 + 1)) g 5 m') =
          refWindow (ExtField 3 (X ^ 2 + 1)) g 5 5) → m' ≡ 5 [MOD 3 ^ 2 - 1] := by
    intro m' hwin
    have hfun : ∀ m : ℕ, refWindow (ExtField 3 (X ^ 2 + 1)) g 5 m =
        fun t : Fin 5 ↦ ![0, 1, 1, 1, 0, 0, 1, 0]
          ⟨(m % 8 + (t : ℕ)) % 8, Nat.mod_lt _ (by decide)⟩ := by
      intro m; funext t; rw [refWindow_apply, referencePRF_F9_mod8 (m + (t : ℕ))]
      congr 1; ext; exact (Nat.mod_add_mod m 8 (t : ℕ)).symm
    rw [hfun m', hfun 5, bitComplement_def] at hwin
    set r' := m' % 8
    have hr' : r' < 8 := Nat.mod_lt m' (by decide)
    change r' = 5 % 8
    interval_cases r' <;> revert hwin <;> decide
  have huniq' : ∀ m' : ℕ,
      (refWindow (ExtField 3 (X ^ 2 + 1)) g 5 m' =
          refWindow (ExtField 3 (X ^ 2 + 1)) g 5 5 ∨
        bitComplement (refWindow (ExtField 3 (X ^ 2 + 1)) g 5 m') =
          refWindow (ExtField 3 (X ^ 2 + 1)) g 5 5) →
        m' ≡ 5 [MOD Fintype.card (ExtField 3 (X ^ 2 + 1)) - 1] := by
    rwa [card_extField_F9]
  exact ⟨hnonzero, hcoll, huniq,
    activeKeyRecovery_collision hg' hK hnonzero (Or.inr hcoll) huniq'⟩

/-- Boundary-exponent collision witness in $\mathbb{F}_9 = \mathbb{F}_3[x]/(x^2 + 1)$ at
$m = 3^2 - 1 = 8$: with $U = 4$, $i = 3$, $g = x + 1$, and $K = 2x + 1$, the window at $i = 3$ is
non-zero, collides via bitwise complement with `refWindow` at the upper boundary $m = 8$, satisfies
unconditional modular unicity modulo $8$, and recovers $K$ via
`activeKeyRecovery_collision_extField`. -/
theorem activeAttack_F9_boundary_collision_witness :
    let g : ExtField 3 (X ^ 2 + 1) := extGen 3 + 1
    let K : ExtField 3 (X ^ 2 + 1) := 2 * extGen 3 + 1
    (∀ t : Fin 4, g ^ (3 + (t : ℕ)) + K ≠ 0) ∧
      geomWindow (ExtField 3 (X ^ 2 + 1)) g K 4 3 =
        bitComplement (refWindow (ExtField 3 (X ^ 2 + 1)) g 4 (3 ^ 2 - 1)) ∧
      (∀ m' : ℕ,
        (refWindow (ExtField 3 (X ^ 2 + 1)) g 4 m' =
            refWindow (ExtField 3 (X ^ 2 + 1)) g 4 (3 ^ 2 - 1) ∨
          bitComplement (refWindow (ExtField 3 (X ^ 2 + 1)) g 4 m') =
            refWindow (ExtField 3 (X ^ 2 + 1)) g 4 (3 ^ 2 - 1)) →
          m' ≡ 3 ^ 2 - 1 [MOD 3 ^ 2 - 1]) ∧
      activeKeyRecover (ExtField 3 (X ^ 2 + 1)) g (3 ^ 2 - 1) 3 = K := by
  intro g K
  have hg := isPrimitiveRoot_extGen_add_one_F9
  have hg' : IsPrimitiveRoot g (Fintype.card (ExtField 3 (X ^ 2 + 1)) - 1) := by
    rwa [card_extField_F9]
  have hK := key_F9_ne_zero
  rcases activeAttack_F9_witness with ⟨hg5, hLK, _, _⟩
  have hnonzero : ∀ t : Fin 4, g ^ (3 + (t : ℕ)) + K ≠ 0 := by
    intro t hzero
    have hmul : g ^ (3 + (t : ℕ)) + K = K * (g ^ (3 + (t : ℕ) + 5) + 1) := by
      simpa only [geomQuery_def] using geomQuery_add_key_eq_key_mul g hK hg5 (3 + (t : ℕ))
    rw [hzero, eq_comm, mul_eq_zero] at hmul
    rcases hmul with hK0 | hpow1
    · exact hK hK0
    · have hg8' : IsPrimitiveRoot g 8 := by rwa [show (3 ^ 2 - 1 : ℕ) = 8 by decide] at hg
      have heq_exp : (3 + (t : ℕ) + 5) % 8 = 4 % 8 :=
        mod_eq_of_pow_eq hg8' (by decide)
          ((eq_neg_of_add_eq_zero_left hpow1).trans extGen_add_one_F9_pow_four.symm)
      have := t.isLt
      omega
  have hg_ne : g ≠ 0 := hg'.ne_zero (by rw [card_extField_F9]; decide)
  have hmod8 : 3 ^ 2 - 1 ≡ 3 + 5 [MOD Fintype.card (ExtField 3 (X ^ 2 + 1)) - 1] := rfl
  have hcoll : geomWindow (ExtField 3 (X ^ 2 + 1)) g K 4 3 =
      bitComplement (refWindow (ExtField 3 (X ^ 2 + 1)) g 4 (3 ^ 2 - 1)) :=
    geomWindow_eq_bitComplement_refWindow hg_ne hK hg5 hLK 4 3 (3 ^ 2 - 1) hmod8 hnonzero
  have huniq : ∀ m' : ℕ,
      (refWindow (ExtField 3 (X ^ 2 + 1)) g 4 m' =
          refWindow (ExtField 3 (X ^ 2 + 1)) g 4 (3 ^ 2 - 1) ∨
        bitComplement (refWindow (ExtField 3 (X ^ 2 + 1)) g 4 m') =
          refWindow (ExtField 3 (X ^ 2 + 1)) g 4 (3 ^ 2 - 1)) →
        m' ≡ 3 ^ 2 - 1 [MOD 3 ^ 2 - 1] := by
    intro m' hwin
    have hfun : ∀ m : ℕ, refWindow (ExtField 3 (X ^ 2 + 1)) g 4 m =
        fun t : Fin 4 ↦ ![0, 1, 1, 1, 0, 0, 1, 0]
          ⟨(m % 8 + (t : ℕ)) % 8, Nat.mod_lt _ (by decide)⟩ := by
      intro m; funext t; rw [refWindow_apply, referencePRF_F9_mod8 (m + (t : ℕ))]
      congr 1; ext; exact (Nat.mod_add_mod m 8 (t : ℕ)).symm
    rw [hfun m', hfun (3 ^ 2 - 1), bitComplement_def] at hwin
    set r' := m' % 8
    have hr' : r' < 8 := Nat.mod_lt m' (by decide)
    change r' = (3 ^ 2 - 1) % 8
    interval_cases r' <;> revert hwin <;> decide
  exact ⟨hnonzero, hcoll, huniq,
    activeKeyRecovery_collision_extField (X ^ 2 + 1) natDegree_X_sq_add_one_zmod3
      hg hK hnonzero (Or.inr hcoll) huniq⟩

/-- Complexity witness in $\mathbb{F}_9 = \mathbb{F}_3[x]/(x^2 + 1)$: with $M = 6$ chosen
geometric queries and window length $U = 2$ for $g = x + 1$ and $K = 2x + 1$, the hitting
exponent set has cardinality $\geq 2$ and expected random query count $\leq 3 \cdot 3^2 / 6$. -/
theorem activeAttack_F9_expected_operations_witness :
    let g : ExtField 3 (X ^ 2 + 1) := extGen 3 + 1
    let K : ExtField 3 (X ^ 2 + 1) := 2 * extGen 3 + 1
    let S := activeHitExponents (X ^ 2 + 1) 2 g K 2 6
    (S.card : ℝ) ≥ (6 : ℝ) / 3 ∧
      ∑' k : ℕ, (1 - (S.card : ℝ) / (3 ^ 2 - 1 : ℝ)) ^ k ≤ 3 * (3 ^ 2 : ℝ) / (6 : ℝ) := by
  intro g K S
  refine ⟨card_activeHitExponents_ge (X ^ 2 + 1) natDegree_X_sq_add_one_zmod3
    isPrimitiveRoot_extGen_add_one_F9 key_F9_ne_zero (by decide) (by decide) (by decide), ?_⟩
  exact (activeKeyRecovery_expected_operations (X ^ 2 + 1) natDegree_X_sq_add_one_zmod3
    isPrimitiveRoot_extGen_add_one_F9 key_F9_ne_zero (by decide) (by decide) (by decide)).2

end WitnessF9

end Papers.arxiv_2604_04833
