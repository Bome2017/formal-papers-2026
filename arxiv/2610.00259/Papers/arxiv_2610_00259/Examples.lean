module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Xie, "Derivative and multiplicity loci
   of elementary symmetric polynomials in positive characteristic", arXiv:2610.00259,
   https://arxiv.org/abs/2610.00259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00259.LocalRings

import Mathlib.Algebra.CharZero.Infinite
import Papers.arxiv_2610_00259.FirstOrder
import Papers.arxiv_2610_00259.HigherOrder
import Papers.arxiv_2610_00259.PartitionDim
import Papers.arxiv_2610_00259.TranslationStabilizer

/-!
# Coordinate Components, Extremal Component Counts, and Section 6 Examples

This module completes the geometric component statements of Theorem 1.4 (`thm:local`), the
binomial component counts of Theorem 1.3(2)–(3) (`thm:components`), and the threshold comparison
and concrete examples of Section 6 (`sec:comparison`) of Ying Xie, *Derivative and multiplicity
loci of elementary symmetric polynomials in positive characteristic* (`arXiv:2610.00259`,
`main.tex:163-211, 621-658`):

- **Part A (Theorem 1.4 components)**: If an irreducible Zariski-closed subset $V \subseteq Z$ has
  the same affine Zariski dimension as $Z$, then $V$ is an irreducible component of $Z$.
  Consequently, in each Artinian case of Theorem 1.4 (and in characteristic zero), the coordinate
  subspace $V_S$ ($|S| = d - q - 1$) is an irreducible component of $C_q(e_d)$ or $Z_{q+1}(e_d)$,
  while in each non-Artinian case it lies in the $r$-dimensional extremal component
  `singleLargeBlockSpace K S`.
- **Part B (Theorem 1.3(2)–(3) counts)**: Distinct subsets $S \subseteq [n]$ of cardinality
  $k \le n - 2$ determine distinct single-large-block spaces, giving exact counts
  $\binom{n}{r - 1}$ for $C_q(e_d)$ ($q \ge 2$, $r = d - q < Q$) and $\binom{n}{d - s}$ for
  $Z_s(e_d)$ ($s \ge 3$, $d < Q$).
- **Part C (Section 6 comparison and examples)**: Comparison of the thresholds
  $P_-(d) = p^{\lceil \log_p d \rceil}$ and $P_+(d) = p^{\lfloor \log_p d \rfloor + 1}$, the
  implication $P_+(d) \mid (n - d + 1) \implies n \ge 2d$, Example 1 ($p = 2, d = 2, n = 3$),
  Example 2 ($p = 3, d = 3, n = 5$), and the general prime-power boundary family
  ($d = p^a$, $n = 2d - 1$).
-/

public section

namespace Papers.arxiv_2610_00259

open MvPolynomial

/-! ## Part A: Component Statements for Theorem 1.4 (`thm:local`, `main.tex:199-211`) -/

/-- A Zariski-closed irreducible subset $V$ of a Zariski-closed set $Z$ whose affine Zariski
dimension equals that of $Z$ is an irreducible component of $Z$. -/
theorem mem_affineZariskiIrreducibleComponents_of_affineDim_eq {K : Type*} [Field K]
    {n k : ℕ} {V Z : Set (Fin n → K)}
    (hZ : @IsClosed (Fin n → K) (AlgebraicGeometry.affineZariskiTopology K (Fin n)) Z)
    (hV_closed : @IsClosed (Fin n → K) (AlgebraicGeometry.affineZariskiTopology K (Fin n)) V)
    (hV_irr : @IsIrreducible (Fin n → K) (AlgebraicGeometry.affineZariskiTopology K (Fin n)) V)
    (hVZ : V ⊆ Z)
    (hV_dim : affineDim V = (k : WithBot ℕ∞))
    (hZ_dim : affineDim Z = (k : WithBot ℕ∞)) :
    V ∈ AlgebraicGeometry.affineZariskiIrreducibleComponents Z := by
  let _ : TopologicalSpace (Fin n → K) := AlgebraicGeometry.affineZariskiTopology K (Fin n)
  rw [AlgebraicGeometry.mem_affineZariskiIrreducibleComponents_iff]
  refine ⟨⟨hVZ, hV_irr⟩, fun U hUZ hU_irr hVU => ?_⟩
  let W : Set (Fin n → K) := closure U
  have hWZ : W ⊆ Z := closure_minimal hUZ hZ
  have hVW : V ⊆ W := hVU.trans subset_closure
  have hW_irr : IsIrreducible W := hU_irr.closure
  have hW_le : affineDim W ≤ (k : WithBot ℕ∞) :=
    (Topology.IsEmbedding.inclusion hWZ).isInducing.topologicalKrullDim_le.trans_eq hZ_dim
  have hk_le : (k : WithBot ℕ∞) ≤ affineDim W := by
    have hle := (Topology.IsEmbedding.inclusion hVW).isInducing.topologicalKrullDim_le
    change affineDim V ≤ affineDim W at hle
    rwa [hV_dim] at hle
  have hW_dim : affineDim W = (k : WithBot ℕ∞) := le_antisymm hW_le hk_le
  have hVW_eq : V = W := by
    by_contra hne
    have hlt := strict_lt_affineDim_of_ssubset_closed_irreducible
      (lt_of_le_of_ne hVW hne) hV_closed hV_irr hW_irr hW_dim
    exact (ne_of_lt hlt) hV_dim
  exact subset_closure.trans_eq hVW_eq.symm

/-- Theorem 1.4 (`thm:local`, `main.tex:208`): in characteristic $p > 0$ with $Q \le d - q$,
every coordinate subspace $V_S$ of dimension $d - q - 1$ is an irreducible component of
$C_q(e_d)$. -/
theorem coordSubspace_mem_components_derivLocus_charP_le {K : Type*} [Field K] [Infinite K]
    {p n d q : ℕ} [CharP K p] [Fact p.Prime] {S : Finset (Fin n)}
    (hq : 1 ≤ q) (hqd : q < d) (hdn : d ≤ n) (hScard : S.card = d - q - 1)
    (hQ : paramQ p n d ≤ d - q) :
    coordSubspace K S ∈ AlgebraicGeometry.affineZariskiIrreducibleComponents
      (derivLocus K n d q) := by
  have hdimZ : affineDim (derivLocus K n d q) = ((d - q - 1 : ℕ) : WithBot ℕ∞) := by
    rw [affineDim_derivLocus_charP (by omega) hdn hq (by omega)]
    have hnot : ¬ (d - q < paramQ p n d) := by omega
    simp [hnot]
  exact mem_affineZariskiIrreducibleComponents_of_affineDim_eq
    (isClosed_derivLocus n d q) (isClosed_coordSubspace S) (isIrreducible_coordSubspace S)
    (coordSubspace_subset_derivLocus (by omega))
    (by rw [affineDim_coordSubspace, hScard]) hdimZ

/-- Theorem 1.4 (`thm:local`, `main.tex:208`): in characteristic $p > 0$ with $Q \le d$, every
coordinate subspace $V_S$ of dimension $d - q - 1$ is an irreducible component of
$Z_{q+1}(e_d)$. -/
theorem coordSubspace_mem_components_multLocus_charP_le {K : Type*} [Field K] [Infinite K]
    {p n d q : ℕ} [CharP K p] [Fact p.Prime] {S : Finset (Fin n)}
    (hq : 1 ≤ q) (hqd : q < d) (hdn : d ≤ n) (hScard : S.card = d - q - 1)
    (hQ : paramQ p n d ≤ d) :
    coordSubspace K S ∈ AlgebraicGeometry.affineZariskiIrreducibleComponents
      (multLocus K n d (q + 1)) := by
  have hdimZ : affineDim (multLocus K n d (q + 1)) = ((d - q - 1 : ℕ) : WithBot ℕ∞) := by
    rw [affineDim_multLocus_charP (by omega) hdn (by omega) (by omega)]
    have hnot : ¬ (d < paramQ p n d) := by omega
    have hsub : d - (q + 1) = d - q - 1 := by omega
    simp [hnot, hsub]
  exact mem_affineZariskiIrreducibleComponents_of_affineDim_eq
    (isClosed_multLocus n d (q + 1)) (isClosed_coordSubspace S) (isIrreducible_coordSubspace S)
    (coordSubspace_subset_multLocus (by omega))
    (by rw [affineDim_coordSubspace, hScard]) hdimZ

/-- Theorem 1.4 (`thm:local`, `main.tex:208, 210`): in characteristic zero, every coordinate
subspace $V_S$ of dimension $d - q - 1$ is an irreducible component of $C_q(e_d)$. -/
theorem coordSubspace_mem_components_derivLocus_charZero {K : Type*} [Field K] [CharZero K]
    {n d q : ℕ} {S : Finset (Fin n)}
    (hq : 1 ≤ q) (hqd : q < d) (hdn : d ≤ n) (hScard : S.card = d - q - 1) :
    coordSubspace K S ∈ AlgebraicGeometry.affineZariskiIrreducibleComponents
      (derivLocus K n d q) :=
  mem_affineZariskiIrreducibleComponents_of_affineDim_eq
    (isClosed_derivLocus n d q) (isClosed_coordSubspace S) (isIrreducible_coordSubspace S)
    (coordSubspace_subset_derivLocus (by omega))
    (by rw [affineDim_coordSubspace, hScard])
    (affineDim_derivLocus_charZero (by omega) hdn hq (by omega))

/-- Theorem 1.4 (`thm:local`, `main.tex:208, 210`): in characteristic zero, every coordinate
subspace $V_S$ of dimension $d - q - 1$ is an irreducible component of $Z_{q+1}(e_d)$. -/
theorem coordSubspace_mem_components_multLocus_charZero {K : Type*} [Field K] [CharZero K]
    {n d q : ℕ} {S : Finset (Fin n)}
    (hq : 1 ≤ q) (hqd : q < d) (hdn : d ≤ n) (hScard : S.card = d - q - 1) :
    coordSubspace K S ∈ AlgebraicGeometry.affineZariskiIrreducibleComponents
      (multLocus K n d (q + 1)) :=
  mem_affineZariskiIrreducibleComponents_of_affineDim_eq
    (isClosed_multLocus n d (q + 1)) (isClosed_coordSubspace S) (isIrreducible_coordSubspace S)
    (coordSubspace_subset_multLocus (by omega))
    (by rw [affineDim_coordSubspace, hScard, show d - q - 1 = d - (q + 1) by omega])
    (affineDim_multLocus_charZero (by omega) hdn (by omega) (by omega))

private theorem singleLargeBlockPartition_modEq_one {n d P : ℕ} {S : Finset (Fin n)}
    (hd : 2 ≤ d) (hdn : d ≤ n) (hScard : S.card = d - 2) (hS : S ≠ Finset.univ)
    (hdiv : P ∣ paramL n d) :
    ∀ B ∈ (singleLargeBlockPartition S hS).parts, B.card ≡ 1 [MOD P] := by
  have hπcard : (singleLargeBlockPartition S hS).parts.card = d - 1 := by
    rw [card_parts_singleLargeBlockPartition, hScard]; omega
  obtain ⟨B₀, _, hB₀card, hrest⟩ :=
    (exists_singleLargeBlockSpace_iff_blocks ℚ (r := d - 1) (by omega) (by omega) hπcard).mp
      ⟨S, by omega, partitionSpace_singleLargeBlockPartition ℚ S hS⟩
  intro B hB
  by_cases hBB₀ : B = B₀
  · rw [hBB₀, hB₀card, show n - (d - 1) + 1 = paramL n d + 1 by rw [paramL_def]; omega]
    exact Nat.ModEq.add_right 1 (Nat.modEq_zero_iff_dvd.mpr hdiv)
  · rw [hrest B hB hBB₀]

/-- Theorem 1.4 (`thm:local`, `main.tex:209`): in characteristic $p > 0$ with $d - q < Q$, the
coordinate subspace $V_S$ ($|S| = d - q - 1$) lies in the $(d - q)$-dimensional extremal
irreducible component `singleLargeBlockSpace K S` of $C_q(e_d)$. -/
theorem coordSubspace_subset_extremalComponent_derivLocus_charP_gt {K : Type*} [Field K]
    [Infinite K] {p n d q : ℕ} [CharP K p] [hp : Fact p.Prime] {S : Finset (Fin n)}
    (hq : 1 ≤ q) (hqd : q < d) (hdn : d ≤ n) (hScard : S.card = d - q - 1)
    (hQ : d - q < paramQ p n d) :
    coordSubspace K S ⊆ singleLargeBlockSpace K S ∧
      singleLargeBlockSpace K S ∈
        AlgebraicGeometry.affineZariskiIrreducibleComponents (derivLocus K n d q) ∧
      affineDim (singleLargeBlockSpace K S) = ((d - q : ℕ) : WithBot ℕ∞) := by
  refine ⟨coordSubspace_subset_singleLargeBlockSpace K S, ?_⟩
  by_cases hq1 : q = 1
  · subst hq1
    have hS : S ≠ Finset.univ := fun h => by
      have := congrArg Finset.card h
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    have hdiv : smallestPPowGe p d ∣ paramL n d :=
      (smallestPPowGe_dvd_paramL_iff hp.out n d (by omega)).mpr (by omega)
    exact (mem_extremalComponents_derivLocus_one_iff_charP (K := K) (p := p)
      (by omega) hdn).mpr
      ⟨singleLargeBlockPartition S hS,
        by rw [card_parts_singleLargeBlockPartition, hScard]; omega,
        singleLargeBlockPartition_modEq_one (by omega) hdn hScard hS hdiv,
        (partitionSpace_singleLargeBlockPartition K S hS).symm⟩
  · have hq2 : 2 ≤ q := by omega
    have hdiv : smallestPPowGt p (d - q) ∣ paramL n d :=
      (smallestPPowGt_dvd_paramL_iff hp.out n d (by omega)).mpr hQ
    exact (mem_extremalComponents_derivLocus_iff_charP (K := K) (p := p) hq2 hqd hdn).mpr
      ⟨hdiv, S, hScard, rfl⟩

/-- Theorem 1.4 (`thm:local`, `main.tex:209`): in characteristic $p > 0$ with $d < Q$, the
coordinate subspace $V_S$ ($|S| = d - q - 1$) lies in the $(d - q)$-dimensional extremal
irreducible component `singleLargeBlockSpace K S` of $Z_{q+1}(e_d)$. -/
theorem coordSubspace_subset_extremalComponent_multLocus_charP_gt {K : Type*} [Field K]
    [Infinite K] {p n d q : ℕ} [CharP K p] [hp : Fact p.Prime] {S : Finset (Fin n)}
    (hq : 1 ≤ q) (hqd : q < d) (hdn : d ≤ n) (hScard : S.card = d - q - 1)
    (hQ : d < paramQ p n d) :
    coordSubspace K S ⊆ singleLargeBlockSpace K S ∧
      singleLargeBlockSpace K S ∈
        AlgebraicGeometry.affineZariskiIrreducibleComponents (multLocus K n d (q + 1)) ∧
      affineDim (singleLargeBlockSpace K S) = ((d - q : ℕ) : WithBot ℕ∞) := by
  refine ⟨coordSubspace_subset_singleLargeBlockSpace K S, ?_⟩
  have hdiv : smallestPPowGt p d ∣ paramL n d :=
    (smallestPPowGt_dvd_paramL_iff hp.out n d (by omega)).mpr hQ
  by_cases hq1 : q = 1
  · subst hq1
    have hS : S ≠ Finset.univ := fun h => by
      have := congrArg Finset.card h
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    exact (mem_extremalComponents_multLocus_two_iff_charP (K := K) (p := p)
      (by omega) hdn).mpr
      ⟨singleLargeBlockPartition S hS,
        by rw [card_parts_singleLargeBlockPartition, hScard]; omega,
        singleLargeBlockPartition_modEq_one (by omega) hdn hScard hS hdiv,
        (partitionSpace_singleLargeBlockPartition K S hS).symm⟩
  · have hq2 : 2 ≤ q := by omega
    exact (mem_extremalComponents_multLocus_iff_charP (K := K) (p := p) hq2 hqd hdn).mpr
      ⟨hdiv, S, hScard, rfl⟩

/-! ## Part B: Component Counts for Theorem 1.3(2)–(3) (`thm:components`, `main.tex:185, 188`) -/

/-- Distinct subsets $S_1, S_2 \subseteq [n]$ of the same cardinality $k \le n - 2$ determine
distinct single-large-block spaces. -/
theorem singleLargeBlockSpace_injective_of_card_le {K : Type*} [Field K] {n k : ℕ}
    {S₁ S₂ : Finset (Fin n)} (h1 : S₁.card = k) (h2 : S₂.card = k) (hk : k + 2 ≤ n)
    (heq : singleLargeBlockSpace K S₁ = singleLargeBlockSpace K S₂) : S₁ = S₂ := by
  refine Finset.eq_of_subset_of_card_le (fun i hi₁ => ?_) (by omega)
  by_contra hi₂
  have hcompl_card : S₂ᶜ.card = n - k := by
    rw [Finset.card_compl, Fintype.card_fin, h2]
  have hi_compl : i ∈ S₂ᶜ := Finset.mem_compl.mpr hi₂
  have herase_pos : 0 < (S₂ᶜ.erase i).card := by
    rw [Finset.card_erase_of_mem hi_compl, hcompl_card]
    omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp herase_pos
  have hji : j ≠ i := (Finset.mem_erase.mp hj).1
  have hj₂ : j ∉ S₂ := Finset.mem_compl.mp (Finset.mem_erase.mp hj).2
  let e : Fin n → K := fun m => if m = i then 1 else 0
  have he₁ : e ∈ singleLargeBlockSpace K S₁ := by
    rw [mem_singleLargeBlockSpace_iff]
    intro a ha b hb
    have hai : a ≠ i := fun h => ha (h ▸ hi₁)
    have hbi : b ≠ i := fun h => hb (h ▸ hi₁)
    simp [e, hai, hbi]
  have he₂ : e ∈ singleLargeBlockSpace K S₂ := heq ▸ he₁
  have h10 : e i = e j := (mem_singleLargeBlockSpace_iff.mp he₂) i hi₂ j hj₂
  simp [e, hji] at h10

private theorem natCard_singleLargeBlockSpace_family {K : Type*} [Field K] {n k : ℕ}
    (hk : k + 2 ≤ n) {𝒜 : Set (Set (Fin n → K))}
    (h𝒜 : ∀ T, T ∈ 𝒜 ↔ ∃ S : Finset (Fin n), S.card = k ∧ T = singleLargeBlockSpace K S) :
    Nat.card 𝒜 = n.choose k := by
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  let f : { S : Finset (Fin n) // S ∈ P } → 𝒜 := fun S =>
    ⟨singleLargeBlockSpace K S.1, (h𝒜 _).mpr ⟨S.1, (Finset.mem_powersetCard.mp S.2).2, rfl⟩⟩
  have hf_inj : Function.Injective f := by
    intro S₁ S₂ h
    have heq : singleLargeBlockSpace K S₁.1 = singleLargeBlockSpace K S₂.1 :=
      congrArg Subtype.val h
    exact Subtype.ext (singleLargeBlockSpace_injective_of_card_le
      (Finset.mem_powersetCard.mp S₁.2).2 (Finset.mem_powersetCard.mp S₂.2).2 hk heq)
  have hf_surj : Function.Surjective f := by
    rintro ⟨T, hT⟩
    obtain ⟨S, hScard, rfl⟩ := (h𝒜 T).mp hT
    exact ⟨⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩), Nat.card_eq_fintype_card,
    Fintype.card_coe]
  simp only [P, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Theorem 1.3(2) (`thm:components`, `main.tex:183-185`): for $q \ge 2$, $r = d - q < Q$, the
number of extremal ($r$-dimensional) irreducible components of $C_q(e_d)$ is
$\binom{n}{r - 1}$. -/
theorem natCard_extremalComponents_derivLocus_charP {K : Type*} [Field K] [Infinite K]
    {p n d q : ℕ} [CharP K p] [hp : Fact p.Prime]
    (hq : 2 ≤ q) (hqd : q < d) (hdn : d ≤ n) (hQ : d - q < paramQ p n d) :
    Nat.card { T : Set (Fin n → K) |
        T ∈ AlgebraicGeometry.affineZariskiIrreducibleComponents (derivLocus K n d q) ∧
        affineDim T = ((d - q : ℕ) : WithBot ℕ∞) } = n.choose (d - q - 1) := by
  have hdiv : smallestPPowGt p (d - q) ∣ paramL n d :=
    (smallestPPowGt_dvd_paramL_iff hp.out n d (by omega)).mpr hQ
  refine natCard_singleLargeBlockSpace_family (K := K) (k := d - q - 1) (by omega) fun T => ?_
  rw [Set.mem_ofPred_eq, mem_extremalComponents_derivLocus_iff_charP (p := p) hq hqd hdn]
  exact ⟨fun h => h.2, fun h => ⟨hdiv, h⟩⟩

/-- Theorem 1.3(3) (`thm:components`, `main.tex:186-188`): for $s \ge 3$ and $d < Q$, the number
of extremal ($(d - s + 1)$-dimensional) irreducible components of $Z_s(e_d)$ is
$\binom{n}{d - s}$. -/
theorem natCard_extremalComponents_multLocus_charP {K : Type*} [Field K] [Infinite K]
    {p n d s : ℕ} [CharP K p] [hp : Fact p.Prime]
    (hs : 3 ≤ s) (hsd : s ≤ d) (hdn : d ≤ n) (hQ : d < paramQ p n d) :
    Nat.card { T : Set (Fin n → K) |
        T ∈ AlgebraicGeometry.affineZariskiIrreducibleComponents (multLocus K n d s) ∧
        affineDim T = ((d - s + 1 : ℕ) : WithBot ℕ∞) } = n.choose (d - s) := by
  obtain ⟨q, rfl⟩ : ∃ q, s = q + 1 := ⟨s - 1, by omega⟩
  have hdiv : smallestPPowGt p d ∣ paramL n d :=
    (smallestPPowGt_dvd_paramL_iff hp.out n d (by omega)).mpr hQ
  have hsub1 : d - (q + 1) + 1 = d - q := by omega
  have hsub2 : d - (q + 1) = d - q - 1 := by omega
  rw [hsub1, hsub2]
  refine natCard_singleLargeBlockSpace_family (K := K) (k := d - q - 1) (by omega) fun T => ?_
  rw [Set.mem_ofPred_eq,
    mem_extremalComponents_multLocus_iff_charP (p := p) (by omega) (by omega) hdn]
  exact ⟨fun h => h.2, fun h => ⟨hdiv, h⟩⟩

/-! ## Part C: Section 6 — Threshold Comparison and Concrete Examples (`main.tex:621-658`) -/

/-- When $d \ge 1$ is not a $p$-power, the two thresholds $P_-(d) = p^{\lceil \log_p d \rceil}$
and $P_+(d) = p^{\lfloor \log_p d \rfloor + 1}$ coincide (`main.tex:163, 632-633`). -/
theorem smallestPPowGe_eq_smallestPPowGt_of_not_pow {p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    (hnot : ∀ a : ℕ, d ≠ p ^ a) :
    smallestPPowGe p d = smallestPPowGt p d := by
  apply le_antisymm
  · rw [smallestPPowGt_def, smallestPPowGe_le_pow_iff hp.one_lt, ← smallestPPowGt_def]
    exact (lt_smallestPPowGt hp.one_lt d).le
  · rw [smallestPPowGe_def, smallestPPowGt_le_pow_iff hp.one_lt (by omega)]
    exact lt_of_le_of_ne (smallestPPowGe_def p d ▸ le_smallestPPowGe hp.one_lt d)
      (hnot (Nat.clog p d))

/-- For a $p$-power $d = p^a$, the weak threshold satisfies $P_-(p^a) = p^a$
(`main.tex:163-164`). -/
theorem smallestPPowGe_pow_self {p : ℕ} (hp : p.Prime) (a : ℕ) :
    smallestPPowGe p (p ^ a) = p ^ a :=
  le_antisymm ((smallestPPowGe_le_pow_iff hp.one_lt).mpr le_rfl)
    (le_smallestPPowGe hp.one_lt (p ^ a))

/-- For a $p$-power $d = p^a$, the strict threshold satisfies $P_+(p^a) = p \cdot p^a$
(`main.tex:163-164, 634-635`). -/
theorem smallestPPowGt_pow_self {p : ℕ} (hp : p.Prime) (a : ℕ) :
    smallestPPowGt p (p ^ a) = p * p ^ a := by
  rw [← pow_succ']
  apply le_antisymm
  · exact (smallestPPowGt_le_pow_iff hp.one_lt (Nat.pow_pos hp.pos)).mpr
      (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self a))
  · have hlt : p ^ a < p ^ (Nat.log p (p ^ a) + 1) :=
      smallestPPowGt_def p (p ^ a) ▸ lt_smallestPPowGt hp.one_lt (p ^ a)
    have ha : a < Nat.log p (p ^ a) + 1 := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
    rw [smallestPPowGt_def]
    exact Nat.pow_le_pow_right hp.pos ha

/-- Divisibility $P_+(d) \mid (n - d + 1)$ automatically implies $n \ge 2d$ (`main.tex:633`). -/
theorem two_mul_le_of_smallestPPowGt_dvd {p n d : ℕ} (hp : p.Prime) (hdn : d ≤ n)
    (hdvd : smallestPPowGt p d ∣ paramL n d) : 2 * d ≤ n := by
  have hle : smallestPPowGt p d ≤ paramL n d := Nat.le_of_dvd (paramL_pos n d) hdvd
  have hlt : d < smallestPPowGt p d := lt_smallestPPowGt hp.one_lt d
  rw [paramL_def] at hle
  omega

private theorem paramQ_prime_power_boundary {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : 1 ≤ a) :
    paramL (2 * p ^ a - 1) (p ^ a) = p ^ a ∧ paramQ p (2 * p ^ a - 1) (p ^ a) = p ^ a := by
  have hpa : 2 ≤ p ^ a :=
    le_trans hp.two_le (by simpa using Nat.pow_le_pow_right hp.pos ha)
  have hL : paramL (2 * p ^ a - 1) (p ^ a) = p ^ a := by
    rw [paramL_def]
    omega
  have hQ : paramQ p (2 * p ^ a - 1) (p ^ a) = p ^ a := by
    have hdvd1 : paramQ p (2 * p ^ a - 1) (p ^ a) ∣ p ^ a := by
      have h := paramQ_dvd_paramL p (2 * p ^ a - 1) (p ^ a)
      rwa [hL] at h
    have hle1 : paramQ p (2 * p ^ a - 1) (p ^ a) ≤ p ^ a :=
      Nat.le_of_dvd (Nat.pow_pos hp.pos) hdvd1
    have hle2 : a ≤ padicValNat p (p ^ a) := by
      rw [Nat.padicValNat_def]
      exact (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (Nat.pow_pos hp.pos).ne').mp dvd_rfl
    have hle2' : p ^ a ≤ paramQ p (2 * p ^ a - 1) (p ^ a) := by
      rw [paramQ_def, hL]
      exact Nat.pow_le_pow_right hp.pos hle2
    exact le_antisymm hle1 hle2'
  exact ⟨hL, hQ⟩

/-! ### Example 1: $p = 2, d = 2, n = 3$ (`main.tex:638-647`) -/

/-- Example 1 (`main.tex:638-643`): for $p = 2, d = 2, n = 3$, the gradient of $e_2$ vanishes on
every diagonal point $(a, a, a)$, where $e_2(a, a, a) = a^2$. -/
theorem example_p2_d2_n3_diagonal {K : Type*} [Field K] [CharP K 2] (a : K) :
    (fun _ : Fin 3 => a) ∈ derivLocus K 3 2 1 ∧
      MvPolynomial.eval (fun _ : Fin 3 => a) (MvPolynomial.esymm (Fin 3) K 2) = a ^ 2 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  constructor
  · rw [mem_derivLocus_iff]
    intro I hI
    rw [eval_pderivFinset_esymm_const (by omega), hI]
    simp [h2]
  · have h0 := eval_pderivFinset_esymm_const (A := K) (n := 3) (d := 2) (I := ∅) (by simp) a
    simp only [pderivFinset_empty, Finset.card_empty, Nat.sub_zero] at h0
    rw [h0]
    have h3 : ((Nat.choose 3 2 : ℕ) : K) = 1 := by
      have : (Nat.choose 3 2 : ℕ) = 2 + 1 := by decide
      rw [this, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, h2, zero_add]
    rw [h3, one_mul]

/-- Example 1 (`main.tex:638-643`): for $p = 2, d = 2, n = 3$,
$\dim C_1(e_2) = 1$ and $\dim Z_2(e_2) = 0$. -/
theorem example_p2_d2_n3_dims {K : Type*} [Field K] [IsAlgClosed K] [CharP K 2] :
    affineDim (derivLocus K 3 2 1) = (1 : WithBot ℕ∞) ∧
      affineDim (multLocus K 3 2 2) = (0 : WithBot ℕ∞) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hQ : paramQ 2 3 2 = 2 := by
    simpa using (paramQ_prime_power_boundary Nat.prime_two (a := 1) le_rfl).2
  constructor
  · rw [exact_dimensions_derivLocus_charP (p := 2) (by omega) (by omega) (by omega) (by omega), hQ]
    rfl
  · rw [exact_dimensions_multLocus_charP (p := 2) (by omega) (by omega) (by omega) (by omega), hQ]
    rfl

/-- Example 1 (`main.tex:643`): for $p = 2, d = 2, n = 3$, the multiplicity locus $Z_2(e_2)$ is
supported at the origin $\{0\}$. -/
theorem example_p2_d2_n3_support {K : Type*} [Field K] [CharP K 2] :
    multLocus K 3 2 2 = {0} := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hQ : paramQ 2 3 2 = 2 := by
    simpa using (paramQ_prime_power_boundary Nat.prime_two (a := 1) le_rfl).2
  ext x
  rw [multLocus_def, Set.mem_singleton_iff, MvPolynomial.mem_zeroLocus_iff,
    ← mem_translationStabilizer_iff_mem_zeroLocus_multIdeal (K := K),
    mem_translationStabilizer_iff_charP_le (K := K) (p := 2) (by omega) (by omega) (by omega), hQ]
  constructor
  · rintro ⟨_, hpow⟩
    ext i
    exact sq_eq_zero_iff.mp (hpow i)
  · rintro rfl
    exact ⟨fun _ _ => rfl, fun _ => by simp⟩

/-- Example 1 (`main.tex:644-645`): for $p = 2, d = 2, n = 3$, the coordinate ring of $Z_2(e_2)$
is isomorphic as a $K$-algebra to $K[t]/(t^2)$. -/
theorem example_p2_d2_n3_coordRing {K : Type*} [Field K] [CharP K 2] :
    Nonempty ((MvPolynomial (Fin 3) K ⧸ multIdeal K 3 2 2) ≃ₐ[K]
      (Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K) ^ 2})) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hQ : paramQ 2 (2 + 1) 2 = 2 := by
    simpa using (paramQ_prime_power_boundary Nat.prime_two (a := 1) le_rfl).2
  have e := coordRing_multIdeal_top_equiv_charP_le K (p := 2) (m := 2) (d := 2)
    (by omega) (by omega) (by omega)
  rw [hQ] at e
  exact ⟨e⟩

/-- Example 1 (`main.tex:645-647`): for $p = 2, d = 2, n = 3$, the printed conditions
$n \ge 2d - 1$ and $P_-(d) \mid (n - d + 1)$ hold, yet $\dim Z_2(e_2) = 0$. -/
theorem example_p2_d2_n3_orzel_correction {K : Type*} [Field K] [IsAlgClosed K] [CharP K 2] :
    2 * 2 - 1 ≤ 3 ∧ smallestPPowGe 2 2 ∣ paramL 3 2 ∧
      affineDim (multLocus K 3 2 2) = (0 : WithBot ℕ∞) := by
  refine ⟨by omega, ?_, (example_p2_d2_n3_dims (K := K)).2⟩
  have hge : smallestPPowGe 2 2 = 2 := by
    simpa using smallestPPowGe_pow_self Nat.prime_two 1
  rw [hge, paramL_def]

/-! ### Example 2: $p = 3, d = 3, n = 5$ (`main.tex:649-654`) -/

/-- Example 2 (`main.tex:649-652`): for $p = 3, d = 3, n = 5$,
$\dim C_1(e_3) = 2$ and $\dim Z_2(e_3) = 1$. -/
theorem example_p3_d3_n5_dims {K : Type*} [Field K] [IsAlgClosed K] [CharP K 3] :
    affineDim (derivLocus K 5 3 1) = (2 : WithBot ℕ∞) ∧
      affineDim (multLocus K 5 3 2) = (1 : WithBot ℕ∞) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hQ : paramQ 3 5 3 = 3 := by
    simpa using (paramQ_prime_power_boundary Nat.prime_three (a := 1) le_rfl).2
  constructor
  · rw [exact_dimensions_derivLocus_charP (p := 3) (by omega) (by omega) (by omega) (by omega), hQ]
    rfl
  · rw [exact_dimensions_multLocus_charP (p := 3) (by omega) (by omega) (by omega) (by omega), hQ]
    rfl

/-- Example 2 (`main.tex:649-651`): for $p = 3, d = 3, n = 5$, every first partial derivative of
$e_3$ vanishes on the partition-space point $(a, b, b, b, b)$, while $e_3(a, b, b, b, b) = b^3$. -/
theorem example_p3_d3_n5_partition_point {K : Type*} [Field K] [CharP K 3] (a b : K) :
    let x : Fin 5 → K := fun i => if i = 0 then a else b
    x ∈ derivLocus K 5 3 1 ∧ MvPolynomial.eval x (MvPolynomial.esymm (Fin 5) K 3) = b ^ 3 := by
  intro x
  have hc3 : (3 : Polynomial K) = 0 := CharP.cast_eq_zero (Polynomial K) 3
  have hx : ∀ i : Fin 5, x i = if i = 0 then a else b := fun _ => rfl
  have hpow3 : (1 + Polynomial.C b * Polynomial.X) ^ 3 =
      Polynomial.C 1 + Polynomial.C (b ^ 3) * Polynomial.X ^ 3 := by
    simp only [map_one, map_pow]
    linear_combination (Polynomial.C b * Polynomial.X +
      Polynomial.C b ^ 2 * Polynomial.X ^ 2) * hc3
  have hpow4 : (1 + Polynomial.C b * Polynomial.X) ^ 4 =
      Polynomial.C 1 + Polynomial.C b * Polynomial.X +
        Polynomial.C (b ^ 3) * Polynomial.X ^ 3 + Polynomial.C (b ^ 4) * Polynomial.X ^ 4 := by
    rw [pow_succ', hpow3]
    simp only [map_one, map_pow]
    ring
  have hprod_b : ∀ T : Finset (Fin 5), (0 : Fin 5) ∉ T →
      (∏ i ∈ T, (1 + Polynomial.C (x i) * Polynomial.X)) =
        (1 + Polynomial.C b * Polynomial.X) ^ T.card := by
    intro T h0T
    have hconst : ∀ i ∈ T, (1 + Polynomial.C (x i) * Polynomial.X) =
        1 + Polynomial.C b * Polynomial.X := fun i hi => by
      simp [hx, show i ≠ 0 from fun h => h0T (h ▸ hi)]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
  have heval3 : MvPolynomial.eval x (MvPolynomial.esymm (Fin 5) K 3) = b ^ 3 := by
    rw [← esymmSubset_univ, eval_esymmSubset_eq_coeff_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin 5)),
      hprod_b _ (Finset.notMem_erase 0 _)]
    have hcard : ((Finset.univ : Finset (Fin 5)).erase 0).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [hcard, hpow4]
    simp only [hx, ↓reduceIte]
    have hexpand : (1 + Polynomial.C a * Polynomial.X) *
        (Polynomial.C 1 + Polynomial.C b * Polynomial.X +
          Polynomial.C (b ^ 3) * Polynomial.X ^ 3 + Polynomial.C (b ^ 4) * Polynomial.X ^ 4) =
        Polynomial.C 1 + Polynomial.C (a + b) * Polynomial.X +
          Polynomial.C (a * b) * Polynomial.X ^ 2 + Polynomial.C (b ^ 3) * Polynomial.X ^ 3 +
          Polynomial.C (a * b ^ 3 + b ^ 4) * Polynomial.X ^ 4 +
          Polynomial.C (a * b ^ 4) * Polynomial.X ^ 5 := by
      simp only [map_add, map_mul, map_one, map_pow]; ring
    rw [hexpand]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C]
    norm_num
  refine ⟨?_, heval3⟩
  rw [mem_derivLocus_iff]
  intro I hI
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp hI
  rw [pderivFinset_esymm_of_le (by simp), eval_esymmSubset_eq_coeff_prod]
  by_cases hj0 : j = 0
  · subst hj0
    rw [hprod_b _ (by simp)]
    have hcard : (({0} : Finset (Fin 5))ᶜ).card = 4 := by
      rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
    rw [hcard, hpow4]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C]
    norm_num
  · have h0mem : (0 : Fin 5) ∈ ({j} : Finset (Fin 5))ᶜ := by simp [Ne.symm hj0]
    rw [← Finset.mul_prod_erase _ _ h0mem, hprod_b _ (Finset.notMem_erase 0 _)]
    have hcard : (({j} : Finset (Fin 5))ᶜ.erase 0).card = 3 := by
      rw [Finset.card_erase_of_mem h0mem, Finset.card_compl, Finset.card_singleton,
        Fintype.card_fin]
    rw [hcard, hpow3]
    simp only [hx, ↓reduceIte]
    have hexpand : (1 + Polynomial.C a * Polynomial.X) *
        (Polynomial.C 1 + Polynomial.C (b ^ 3) * Polynomial.X ^ 3) =
        Polynomial.C 1 + Polynomial.C a * Polynomial.X +
          Polynomial.C (b ^ 3) * Polynomial.X ^ 3 +
          Polynomial.C (a * b ^ 3) * Polynomial.X ^ 4 := by
      simp only [map_mul, map_one, map_pow]; ring
    rw [hexpand]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C]
    norm_num

/-- Example 2 (`main.tex:652-653`): for $p = 3, d = 3, n = 5$, every coordinate axis $V_{\{i\}}$
is an irreducible component of $Z_2(e_3)$ with generic multiplicity $3$. -/
theorem example_p3_d3_n5_axis_multiplicity {K : Type*} [Field K] [IsAlgClosed K] [CharP K 3]
    (i : Fin 5) :
    coordSubspace K {i} ∈
        AlgebraicGeometry.affineZariskiIrreducibleComponents (multLocus K 5 3 2) ∧
      Module.length (multLocalRing K 5 3 2 {i} (by simp))
        (multLocalRing K 5 3 2 {i} (by simp)) = (3 : ℕ∞) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hQ : paramQ 3 5 3 = 3 := by
    simpa using (paramQ_prime_power_boundary Nat.prime_three (a := 1) le_rfl).2
  have hcard : ({i} : Finset (Fin 5)).card = 3 - 1 - 1 := by simp
  refine ⟨coordSubspace_mem_components_multLocus_charP_le (p := 3) (q := 1) (d := 3) (n := 5)
    (by omega) (by omega) (by omega) hcard (by omega), ?_⟩
  have hlen := length_localRing_mult_charP_le K (p := 3) Nat.prime_three (q := 1) (d := 3) (n := 5)
    (S := {i}) (by omega) (by omega) (by omega) hcard (by omega)
  rwa [hQ] at hlen

/-! ### General Prime-Power Boundary Family: $d = p^a$, $n = 2d - 1$ (`main.tex:653-654`) -/

/-- General prime-power boundary family (`main.tex:653-654`): for any prime $p$, $a \ge 1$,
$d = p^a$, and $n = 2d - 1$, the dimensions are $\dim C_1(e_d) = d - 1$ and
$\dim Z_2(e_d) = d - 2$. -/
theorem example_prime_power_boundary {K : Type*} [Field K] [IsAlgClosed K] {p : ℕ}
    [CharP K p] [hp : Fact p.Prime] {a : ℕ} (ha : 1 ≤ a) :
    affineDim (derivLocus K (2 * p ^ a - 1) (p ^ a) 1) = ((p ^ a - 1 : ℕ) : WithBot ℕ∞) ∧
      affineDim (multLocus K (2 * p ^ a - 1) (p ^ a) 2) = ((p ^ a - 2 : ℕ) : WithBot ℕ∞) := by
  have hpa : 2 ≤ p ^ a :=
    le_trans hp.out.two_le (by simpa using Nat.pow_le_pow_right hp.out.pos ha)
  have hQ : paramQ p (2 * p ^ a - 1) (p ^ a) = p ^ a :=
    (paramQ_prime_power_boundary hp.out ha).2
  constructor
  · rw [exact_dimensions_derivLocus_charP (p := p) hpa (by omega) le_rfl (by omega), hQ]
    have hlt : p ^ a - 1 < p ^ a := by omega
    simp only [hlt, ↓reduceIte]
    congr 1
    exact_mod_cast (show p ^ a - 1 - 1 + 1 = p ^ a - 1 by omega)
  · rw [exact_dimensions_multLocus_charP (p := p) hpa (by omega) le_rfl hpa, hQ]
    simp

end Papers.arxiv_2610_00259
