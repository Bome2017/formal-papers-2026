module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, "Unit fractions with semiprime
   denominators: an elementary proof of Erdős Problem #306", arXiv:2609.32140,
   https://arxiv.org/abs/2609.32140. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2609_32140.ElementaryTools
public import Papers.arxiv_2609_32140.GraphDefs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Fourier Inversion and Chinese Remainder Table Decomposition

This module formalizes Section 5 (`sec:count`) and Section 6 (`sec:table`) of Shisheng Li,
*Unit fractions with semiprime denominators: an elementary proof of Erdős Problem #306*
(`arXiv:2609.32140`).

## Main declarations

- `graphMod`, `graphMod_def`, `graphMod_pos`, `graphMod_eq_mul_prod`,
  `dvd_graphMod_of_mem_smallSide`, `dvd_graphMod_of_mem_largeSide`,
  `dvd_graphMod_of_mem_edgeSet`, `dvd_graphMod_of_dvd_b`: the product `L` of all prime vertices of
  the bipartite graph and its divisibility properties.
- `fourierCoeff`, `fourierCoeff_def`, `fourierCoeff_zero`, `norm_fourierCoeff_le_one`,
  `fourierCoeff_eq_prod`: the normalized Fourier transform `φ(h)` over the edge set.
- `validSubgraphCount`, `rat_den_eq_one_iff_exists_int`, `validSubgraphCount_def`,
  `validSubgraphCount_pos_iff_exists_subset`, `validSubgraphCount_div_pow_eq`: the count `N` of
  subgraphs with reciprocal sum congruent to `a / b` modulo `1` and its finite-Fourier identity.
- `RowLabels`, `ColLabels`, `card_rowLabels`, `card_colLabels`, `finsetPrimeCrtEquiv`,
  `finsetPrimeCrtEquiv_apply`, `finsetPrimeCrtEquiv_intCast`, `freqCrtEquiv`, `freqCrtEquiv_fst`,
  `freqCrtEquiv_snd`: Chinese remainder coordinates `G_V × G_U` for frequencies modulo `L`.
- `edgePhase`, `edgePhase_def`, `nint_edgePhase_sub_eq`, `nint_div_eq_nint_edgePhase`,
  `abs_cos_pi_mul_div_eq_edgePhase`, `colWeight`, `colWeight_def`, `colWeight_nonneg`,
  `colWeight_le_one`, `colWeight_le_factor`, `colWeight_le_prod_filter`,
  `norm_fourierCoeff_eq_prod_colWeight`, `colWeightSum`, `colWeightSum_def`,
  `colWeightSum_nonneg`, `sum_norm_fourierCoeff_eq`: the `V × U` cosine table, column weights
  `F_u(ξ, ζ_u)`, column sums `S_u(ξ)`, and the column-wise factorization of `∑_h |φ(h)|`.
- `IsCoherentRow`, `isCoherentRow_def`, `exists_two_mul_pow_seven_lt_prod_smallSide`,
  `coherentInt_unique`, `coherentInt`, `coherentInt_spec`, `coherentInt_eq`,
  `exists_mem_freqRange_of_abs_le`, `freqRange_filter_abs_le_eq_Icc`, `caseI_iff_abs_le`,
  `sum_freqRange_split_cases`, `sum_caseII_le`, `sum_caseIII_eq`: coherent row labels and the
  three-case frequency partition into Case I (major arcs) and Cases II and III (minor arcs).

## Source correspondence

- Section 5 (`sec:count`): `graphMod`, `fourierCoeff`, `validSubgraphCount`, and
  `validSubgraphCount_div_pow_eq` formalize `L`, `φ(h)`, `N`, and `\eqref{eq:N}`.
- Section 6.1 (`sec:table`): `RowLabels`, `ColLabels`, `freqCrtEquiv`, `edgePhase`, `colWeight`,
  `colWeightSum`, and `sum_norm_fourierCoeff_eq` formalize `G_V`, `G_U`, `h ↔ (ξ, ζ)`, `φ_{vu}`,
  `F_u(ξ, ζ_u)`, `S_u(ξ)`, and `\eqref{eq:factor}`.
- Section 6.2 (`sec:table`): `IsCoherentRow`, `coherentInt`, `caseI_iff_abs_le`,
  `sum_freqRange_split_cases`, `sum_caseII_le`, and `sum_caseIII_eq` formalize coherent row
  labels `ξ ≡ M` and the three-case frequency partition.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_32140

open Finset

/-! ### Graph modulus and finite-Fourier counting identity -/

/-- The product `L` of all prime vertices in `smallSide b y ∪ largeSide y Y`. -/
def graphMod (b y Y : ℕ) : ℕ :=
  ∏ p ∈ smallSide b y ∪ largeSide y Y, p

/-- Definitional unfolding lemma for `graphMod`. -/
theorem graphMod_def (b y Y : ℕ) :
    graphMod b y Y = ∏ p ∈ smallSide b y ∪ largeSide y Y, p := rfl

private lemma prime_of_mem_union {b y Y p : ℕ}
    (hp : p ∈ smallSide b y ∪ largeSide y Y) : p.Prime := by
  rcases Finset.mem_union.mp hp with h | h
  · exact prime_of_mem_smallSide h
  · exact prime_of_mem_largeSide h

/-- The graph modulus `graphMod b y Y` is strictly positive. -/
theorem graphMod_pos (b y Y : ℕ) : 0 < graphMod b y Y := by
  rw [graphMod_def]
  exact Finset.prod_pos fun p hp ↦ (prime_of_mem_union hp).pos

/-- For `2 ≤ y` and all prime factors of `b` strictly below `y`, `graphMod b y Y` factors as
`(∏ v ∈ smallSide b y, v) * ∏ u ∈ largeSide y Y, u`. -/
theorem graphMod_eq_mul_prod {b y Y : ℕ} (hy : 2 ≤ y) (hb : ∀ r ∈ b.primeFactors, r < y) :
    graphMod b y Y = (∏ v ∈ smallSide b y, v) * ∏ u ∈ largeSide y Y, u := by
  rw [graphMod_def, Finset.prod_union (disjoint_smallSide_largeSide hy hb)]

/-- Every vertex in `smallSide b y` divides `graphMod b y Y`. -/
theorem dvd_graphMod_of_mem_smallSide {b y Y v : ℕ} (hv : v ∈ smallSide b y) :
    v ∣ graphMod b y Y :=
  Finset.dvd_prod_of_mem _ (Finset.mem_union_left _ hv)

/-- Every vertex in `largeSide y Y` divides `graphMod b y Y`. -/
theorem dvd_graphMod_of_mem_largeSide {b y Y u : ℕ} (hu : u ∈ largeSide y Y) :
    u ∣ graphMod b y Y :=
  Finset.dvd_prod_of_mem _ (Finset.mem_union_right _ hu)

/-- For `2 ≤ y` and all prime factors of `b` strictly below `y`, every edge `n ∈ edgeSet b y Y`
divides `graphMod b y Y`. -/
theorem dvd_graphMod_of_mem_edgeSet {b y Y n : ℕ} (hy : 2 ≤ y)
    (hb : ∀ r ∈ b.primeFactors, r < y) (hn : n ∈ edgeSet b y Y) :
    n ∣ graphMod b y Y := by
  rcases mem_edgeSet_iff.mp hn with ⟨v, hv, u, hu, rfl⟩
  have hv_p : v.Prime := prime_of_mem_smallSide hv
  have hu_p : u.Prime := prime_of_mem_largeSide hu
  have hne : v ≠ u := (lt_of_mem_smallSide_of_mem_largeSide hy hb hv hu).ne
  have hcop : Nat.Coprime v u := (Nat.coprime_primes hv_p hu_p).mpr hne
  exact hcop.mul_dvd_of_dvd_of_dvd
    (dvd_graphMod_of_mem_smallSide hv) (dvd_graphMod_of_mem_largeSide hu)

/-- For squarefree `b`, every divisor `d` of `b` divides `graphMod b y Y`. -/
theorem dvd_graphMod_of_dvd_b {b y Y d : ℕ} (hb : Squarefree b) (hd : d ∣ b) :
    d ∣ graphMod b y Y := by
  refine dvd_trans hd ?_
  have hgraph_ne : graphMod b y Y ≠ 0 := (graphMod_pos b y Y).ne'
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hb]
  rw [Nat.prod_primeFactors_dvd_iff hgraph_ne]
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_small : p ∈ smallSide b y := mem_smallSide_iff.mpr (Or.inr (Or.inl hp))
  exact Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_graphMod_of_mem_smallSide hp_small, hgraph_ne⟩

/-- Normalized Fourier coefficient `φ(h) = ∏_{n ∈ A(Y)} (1 + e(h / n)) / 2`. -/
noncomputable def fourierCoeff (b y Y : ℕ) (h : ℤ) : ℂ :=
  ∏ n ∈ edgeSet b y Y, (1 + stdExp ((h : ℝ) / n)) / 2

/-- Definitional unfolding lemma for `fourierCoeff`. -/
theorem fourierCoeff_def (b y Y : ℕ) (h : ℤ) :
    fourierCoeff b y Y h = ∏ n ∈ edgeSet b y Y, (1 + stdExp ((h : ℝ) / n)) / 2 := rfl

/-- At frequency `h = 0`, the Fourier coefficient equals `1`. -/
@[simp]
theorem fourierCoeff_zero (b y Y : ℕ) : fourierCoeff b y Y 0 = 1 := by
  simp [fourierCoeff_def]

/-- Every Fourier coefficient has norm at most `1`. -/
theorem norm_fourierCoeff_le_one (b y Y : ℕ) (h : ℤ) : ‖fourierCoeff b y Y h‖ ≤ 1 := by
  rw [fourierCoeff_def, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun n _ ↦ ?_
  rw [norm_one_add_stdExp_div_two]
  exact Real.abs_cos_le_one _

/-- Product decomposition of `fourierCoeff b y Y h` over `smallSide b y` and `largeSide y Y`. -/
theorem fourierCoeff_eq_prod {b y Y : ℕ} (hy : 2 ≤ y) (hb : ∀ r ∈ b.primeFactors, r < y)
    (h : ℤ) :
    fourierCoeff b y Y h =
      ∏ v ∈ smallSide b y, ∏ u ∈ largeSide y Y,
        (1 + stdExp ((h : ℝ) / ((v : ℝ) * u))) / 2 := by
  have hinj := injOn_mul_smallSide_largeSide (Y := Y) hy hb
  rw [← Finset.coe_product] at hinj
  rw [fourierCoeff_def, edgeSet_def,
    Finset.prod_image (fun p₁ hp₁ p₂ hp₂ heq ↦ hinj hp₁ hp₂ heq), Finset.prod_product]
  refine Finset.prod_congr rfl fun v _ ↦ Finset.prod_congr rfl fun u _ ↦ ?_
  push_cast
  rfl

/-- Number of subgraphs `S ⊆ edgeSet b y Y` whose reciprocal sum is congruent to `a / b` modulo
`1`. -/
def validSubgraphCount (a b y Y : ℕ) : ℕ :=
  ((edgeSet b y Y).powerset.filter
    (fun S : Finset ℕ ↦ ((∑ n ∈ S, (1 : ℚ) / n) - (a : ℚ) / b).den = 1)).card

/-- A rational number has denominator `1` if and only if it equals an integer. -/
theorem rat_den_eq_one_iff_exists_int (q : ℚ) : q.den = 1 ↔ ∃ k : ℤ, q = k :=
  ⟨fun h ↦ ⟨q.num, (Rat.intCast_num_of_den_eq_one h).symm⟩, fun ⟨k, hk⟩ ↦ hk ▸ Rat.den_intCast k⟩

/-- Definitional unfolding lemma for `validSubgraphCount`. -/
theorem validSubgraphCount_def (a b y Y : ℕ) :
    validSubgraphCount a b y Y =
      ((edgeSet b y Y).powerset.filter
        (fun S : Finset ℕ ↦ ((∑ n ∈ S, (1 : ℚ) / n) - (a : ℚ) / b).den = 1)).card := rfl

/-- Positivity of `validSubgraphCount a b y Y` is equivalent to the existence of a subgraph
`S ⊆ edgeSet b y Y` with `(∑ n ∈ S, 1 / n) - a / b ∈ ℤ`. -/
theorem validSubgraphCount_pos_iff_exists_subset (a b y Y : ℕ) :
    0 < validSubgraphCount a b y Y ↔
      ∃ S ⊆ edgeSet b y Y, ∃ k : ℤ, (∑ n ∈ S, (1 : ℚ) / n) - (a : ℚ) / b = k := by
  rw [validSubgraphCount_def, Finset.card_pos]
  constructor
  · rintro ⟨S, hS⟩
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    exact ⟨S, hS.1, (rat_den_eq_one_iff_exists_int _).mp hS.2⟩
  · rintro ⟨S, hS, k, hk⟩
    exact ⟨S, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hS, (rat_den_eq_one_iff_exists_int _).mpr ⟨k, hk⟩⟩⟩

private lemma stdExp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    stdExp (∑ i ∈ s, f i) = ∏ i ∈ s, stdExp (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, stdExp_add, ih]

private lemma exists_int_mul_graphMod_sub_eq {a b y Y : ℕ} (hb : Squarefree b) (hy : 2 ≤ y)
    (hbf : ∀ r ∈ b.primeFactors, r < y) {S : Finset ℕ} (hS : S ⊆ edgeSet b y Y) :
    ∃ m : ℤ, (graphMod b y Y : ℚ) * ((∑ n ∈ S, (1 : ℚ) / n) - (a : ℚ) / b) = m := by
  set L := graphMod b y Y
  obtain ⟨cb, hcb⟩ := dvd_graphMod_of_dvd_b (y := y) (Y := Y) hb dvd_rfl
  have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne_zero
  have hterm : ∀ n ∈ S, ∃ c : ℤ, (L : ℚ) * ((1 : ℚ) / n) = c := by
    intro n hn
    obtain ⟨cn, hcn⟩ := dvd_graphMod_of_mem_edgeSet hy hbf (hS hn)
    rcases mem_edgeSet_iff.mp (hS hn) with ⟨v, hv, u, hu, rfl⟩
    have hvu_ne : ((v * u : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mul_ne_zero (prime_of_mem_smallSide hv).ne_zero
        (prime_of_mem_largeSide hu).ne_zero)
    refine ⟨(cn : ℤ), ?_⟩
    have hL_eq : (L : ℚ) = ((v * u : ℕ) : ℚ) * (cn : ℚ) := by exact_mod_cast hcn
    rw [hL_eq]
    field_simp
    norm_cast
  choose c hc using hterm
  refine ⟨(∑ n ∈ S.attach, c n.1 n.2) - ((a * cb : ℕ) : ℤ), ?_⟩
  rw [mul_sub, Finset.mul_sum, ← Finset.sum_attach S]
  have hsum_eq : (∑ x ∈ S.attach, (L : ℚ) * ((1 : ℚ) / x.1)) =
      ((∑ n ∈ S.attach, c n.1 n.2 : ℤ) : ℚ) := by
    push_cast
    exact Finset.sum_congr rfl fun x _ ↦ hc x.1 x.2
  have hb_eq : (L : ℚ) * ((a : ℚ) / b) = (((a * cb : ℕ) : ℤ) : ℚ) := by
    have hL_eq : (L : ℚ) = (b : ℚ) * (cb : ℚ) := by exact_mod_cast hcb
    rw [hL_eq]
    field_simp
    norm_cast
    ring
  rw [hsum_eq, hb_eq]
  push_cast
  ring

/-- Finite-Fourier identity expressing `validSubgraphCount a b y Y / 2 ^ |edgeSet b y Y|` as an
average over `freqRange (graphMod b y Y)`. -/
theorem validSubgraphCount_div_pow_eq {a b y Y : ℕ} (hb : Squarefree b) (hy : 2 ≤ y)
    (hbf : ∀ r ∈ b.primeFactors, r < y) :
    ((validSubgraphCount a b y Y : ℂ) / (2 : ℂ) ^ (edgeSet b y Y).card) =
      (1 / (graphMod b y Y : ℂ)) *
        ∑ h ∈ freqRange (graphMod b y Y),
          stdExp (-((h : ℝ) * ((a : ℝ) / b))) * fourierCoeff b y Y h := by
  set L := graphMod b y Y
  have hL_pos : 0 < L := graphMod_pos b y Y
  have hL_ne_q : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
  have hL_ne_r : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
  have hL_ne_c : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL_pos.ne'
  have hS_sum : ∀ S ∈ (edgeSet b y Y).powerset,
      ∑ h ∈ freqRange L, stdExp ((h : ℝ) * ((∑ n ∈ S, (1 : ℝ) / n) - (a : ℝ) / b)) =
        if ((∑ n ∈ S, (1 : ℚ) / n) - (a : ℚ) / b).den = 1 then (L : ℂ) else 0 := by
    intro S hS_mem
    have hS : S ⊆ edgeSet b y Y := Finset.mem_powerset.mp hS_mem
    obtain ⟨m, hm⟩ := exists_int_mul_graphMod_sub_eq (a := a) hb hy hbf hS
    have hm_real : (L : ℝ) * ((∑ n ∈ S, (1 : ℝ) / n) - (a : ℝ) / b) = (m : ℝ) := by
      have hcast : (((L : ℚ) * ((∑ n ∈ S, (1 : ℚ) / n) - (a : ℚ) / b) : ℚ) : ℝ) =
          ((m : ℚ) : ℝ) := congrArg Rat.cast hm
      push_cast at hcast
      exact hcast
    have harg : ∀ h : ℤ,
        (h : ℝ) * ((∑ n ∈ S, (1 : ℝ) / n) - (a : ℝ) / b) = (h : ℝ) * m / L := by
      intro h
      calc
        (h : ℝ) * ((∑ n ∈ S, (1 : ℝ) / n) - (a : ℝ) / b)
            = (h : ℝ) * ((L : ℝ) * ((∑ n ∈ S, (1 : ℝ) / n) - (a : ℝ) / b)) / L := by
                field_simp
        _ = (h : ℝ) * m / L := by rw [hm_real]
    have hdvd_iff : ((∑ n ∈ S, (1 : ℚ) / n) - (a : ℚ) / b).den = 1 ↔ (L : ℤ) ∣ m := by
      rw [rat_den_eq_one_iff_exists_int]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have hmk : (m : ℚ) = ((L * k : ℤ) : ℚ) := by
          rw [← hm, hk]
          push_cast
          ring
        exact Int.cast_injective hmk
      · rintro ⟨k, rfl⟩
        refine ⟨k, ?_⟩
        have hmul : (L : ℚ) * ((∑ n ∈ S, (1 : ℚ) / n) - (a : ℚ) / b) = (L : ℚ) * (k : ℚ) := by
          rw [hm]
          push_cast
          ring
        exact mul_left_cancel₀ hL_ne_q hmul
    simp_rw [harg, sum_freqRange_stdExp_eq_ite hL_pos m, hdvd_iff]
  have hdouble :
      (∑ S ∈ (edgeSet b y Y).powerset,
        ∑ h ∈ freqRange L, stdExp ((h : ℝ) * ((∑ n ∈ S, (1 : ℝ) / n) - (a : ℝ) / b))) =
        (validSubgraphCount a b y Y : ℂ) * (L : ℂ) := by
    rw [Finset.sum_congr rfl hS_sum, validSubgraphCount_def, Finset.card_filter,
      Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    split_ifs <;> simp
  have hswap :
      (∑ S ∈ (edgeSet b y Y).powerset,
        ∑ h ∈ freqRange L, stdExp ((h : ℝ) * ((∑ n ∈ S, (1 : ℝ) / n) - (a : ℝ) / b))) =
        (2 : ℂ) ^ (edgeSet b y Y).card *
          ∑ h ∈ freqRange L, stdExp (-((h : ℝ) * (a : ℝ) / b)) * fourierCoeff b y Y h := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hsplit : ∀ S : Finset ℕ,
        stdExp ((h : ℝ) * ((∑ n ∈ S, (1 : ℝ) / n) - (a : ℝ) / b)) =
          stdExp (-((h : ℝ) * (a : ℝ) / b)) * ∏ n ∈ S, stdExp ((h : ℝ) / n) := by
      intro S
      have harg : (h : ℝ) * ((∑ n ∈ S, (1 : ℝ) / n) - (a : ℝ) / b) =
          -((h : ℝ) * (a : ℝ) / b) + ∑ n ∈ S, (h : ℝ) / n := by
        rw [mul_sub, Finset.mul_sum]
        have hsum_div : (∑ x ∈ S, (h : ℝ) * ((1 : ℝ) / x)) = ∑ x ∈ S, (h : ℝ) / x :=
          Finset.sum_congr rfl fun x _ ↦ by ring
        rw [hsum_div]
        ring
      rw [harg, stdExp_add, stdExp_sum]
    simp_rw [hsplit, ← Finset.mul_sum, ← Finset.prod_one_add]
    have hprod_two : ∏ n ∈ edgeSet b y Y, (1 + stdExp ((h : ℝ) / n)) =
        (2 : ℂ) ^ (edgeSet b y Y).card * fourierCoeff b y Y h := by
      rw [fourierCoeff_def, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      ring
    rw [hprod_two]
    ring
  have hmain : (validSubgraphCount a b y Y : ℂ) * (L : ℂ) =
      (2 : ℂ) ^ (edgeSet b y Y).card *
        ∑ h ∈ freqRange L, stdExp (-((h : ℝ) * (a : ℝ) / b)) * fourierCoeff b y Y h :=
    hdouble.symm.trans hswap
  have h2_ne : (2 : ℂ) ^ (edgeSet b y Y).card ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp
  simpa only [mul_div_assoc] using hmain

/-! ### Chinese remainder table coordinates, column weights, and factorization -/

instance instNeZeroSmallSide {b y : ℕ} (v : smallSide b y) : NeZero v.1 :=
  ⟨(prime_of_mem_smallSide v.2).ne_zero⟩

instance instNeZeroLargeSide {y Y : ℕ} (u : largeSide y Y) : NeZero u.1 :=
  ⟨(prime_of_mem_largeSide u.2).ne_zero⟩

/-- Row labels `G_V = ∏_{v ∈ smallSide b y} ZMod v`. -/
abbrev RowLabels (b y : ℕ) : Type :=
  ∀ v : smallSide b y, ZMod v.1

/-- Column labels `G_U = ∏_{u ∈ largeSide y Y} ZMod u`. -/
abbrev ColLabels (y Y : ℕ) : Type :=
  ∀ u : largeSide y Y, ZMod u.1

instance instFintypeRowLabels {b y : ℕ} : Fintype (RowLabels b y) :=
  Pi.instFintype

instance instDecidableEqRowLabels {b y : ℕ} : DecidableEq (RowLabels b y) :=
  Fintype.decidablePiFintype

instance instFintypeColLabels {y Y : ℕ} : Fintype (ColLabels y Y) :=
  Pi.instFintype

instance instDecidableEqColLabels {y Y : ℕ} : DecidableEq (ColLabels y Y) :=
  Fintype.decidablePiFintype

/-- Cardinality of `RowLabels b y` equals `∏ v ∈ smallSide b y, v`. -/
theorem card_rowLabels (b y : ℕ) :
    Fintype.card (RowLabels b y) = ∏ v ∈ smallSide b y, v := by
  change Fintype.card (∀ v : smallSide b y, ZMod v.1) = ∏ v ∈ smallSide b y, v
  rw [Fintype.card_pi]
  simp_rw [ZMod.card]
  exact Finset.prod_coe_sort (smallSide b y) fun v ↦ v

/-- Cardinality of `ColLabels y Y` equals `∏ u ∈ largeSide y Y, u`. -/
theorem card_colLabels (y Y : ℕ) :
    Fintype.card (ColLabels y Y) = ∏ u ∈ largeSide y Y, u := by
  change Fintype.card (∀ u : largeSide y Y, ZMod u.1) = ∏ u ∈ largeSide y Y, u
  rw [Fintype.card_pi]
  simp_rw [ZMod.card]
  exact Finset.prod_coe_sort (largeSide y Y) fun u ↦ u

private lemma modEq_finset_prod_of_forall {a b : ℕ} (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hab : ∀ p ∈ S, a ≡ b [MOD p]) : a ≡ b [MOD ∏ p ∈ S, p] := by
  classical
  induction S using Finset.induction with
  | empty => simp [Nat.modEq_one]
  | insert p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.coprime_prod_right_iff.mpr fun q hq ↦
        (Nat.coprime_primes hp (hs q hq)).mpr (ne_of_mem_of_not_mem hq hps).symm
    rw [Finset.prod_insert hps]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨hab p (Finset.mem_insert_self p s), ih hs fun q hq ↦ hab q (Finset.mem_insert_of_mem hq)⟩

/-- Chinese remainder equivalence between `ZMod (∏ p ∈ S, p)` and `∀ p : S, ZMod p.1` for a
finset `S` of primes. -/
def finsetPrimeCrtEquiv (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ZMod (∏ p ∈ S, p) ≃ (∀ p : S, ZMod p.1) where
  toFun z p := (z.val : ZMod p.1)
  invFun f :=
    let a : ℕ → ℕ := fun p ↦ if hp : p ∈ S then (f ⟨p, hp⟩).val else 0
    let hs_ne : ∀ p ∈ S, p ≠ 0 := fun p hp ↦ (hS p hp).ne_zero
    ((Nat.chineseRemainderOfFinset a id S hs_ne
      (fun p hp q hq hpq ↦ (Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq)).1 :
      ZMod (∏ p ∈ S, p))
  left_inv z := by
    have : NeZero (∏ p ∈ S, p) :=
      ⟨Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hS p hp).ne_zero⟩
    let a : ℕ → ℕ := fun p ↦ if hp : p ∈ S then ((z.val : ZMod p)).val else 0
    let hs_ne : ∀ p ∈ S, p ≠ 0 := fun p hp ↦ (hS p hp).ne_zero
    set c := Nat.chineseRemainderOfFinset a id S hs_ne
      (fun p hp q hq hpq ↦ (Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq)
    have hc_lt : c.1 < ∏ p ∈ S, p :=
      Nat.chineseRemainderOfFinset_lt_prod a id hs_ne
        (fun p hp q hq hpq ↦ (Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq)
    have hc_mod : ∀ p ∈ S, c.1 ≡ z.val [MOD p] := by
      intro p hp
      have h1 : c.1 ≡ a p [MOD p] := c.2 p hp
      have h2 : a p = z.val % p := by
        dsimp only [a]
        rw [dite_eq_left_of_eq_true (eq_true hp), ZMod.val_natCast]
      rw [h2] at h1
      exact h1.trans (Nat.mod_modEq z.val p)
    have hprod_mod : c.1 ≡ z.val [MOD ∏ p ∈ S, p] :=
      modEq_finset_prod_of_forall S hS hc_mod
    have hval_eq : c.1 = z.val := hprod_mod.eq_of_lt_of_lt hc_lt (ZMod.val_lt z)
    dsimp only
    rw [hval_eq, ZMod.natCast_zmod_val]
  right_inv f := by
    have : NeZero (∏ p ∈ S, p) :=
      ⟨Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hS p hp).ne_zero⟩
    have : ∀ p : S, NeZero p.1 := fun p ↦ ⟨(hS p.1 p.2).ne_zero⟩
    let a : ℕ → ℕ := fun p ↦ if hp : p ∈ S then (f ⟨p, hp⟩).val else 0
    let hs_ne : ∀ p ∈ S, p ≠ 0 := fun p hp ↦ (hS p hp).ne_zero
    set c := Nat.chineseRemainderOfFinset a id S hs_ne
      (fun p hp q hq hpq ↦ (Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq)
    have hc_lt : c.1 < ∏ p ∈ S, p :=
      Nat.chineseRemainderOfFinset_lt_prod a id hs_ne
        (fun p hp q hq hpq ↦ (Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq)
    ext p
    dsimp only
    rw [ZMod.val_natCast_of_lt hc_lt]
    have h1 : c.1 ≡ a p.1 [MOD p.1] := c.2 p.1 p.2
    have ha : a p.1 = (f p).val := by
      dsimp only [a]
      rw [dite_eq_left_of_eq_true (eq_true p.2)]
    rw [ha] at h1
    have hcast : (c.1 : ZMod p.1) = ((f p).val : ZMod p.1) :=
      (ZMod.natCast_eq_natCast_iff c.1 (f p).val p.1).mpr h1
    rw [hcast, ZMod.natCast_zmod_val]

/-- Evaluation of `finsetPrimeCrtEquiv` at a prime `p : S`. -/
@[simp]
theorem finsetPrimeCrtEquiv_apply (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (z : ZMod (∏ p ∈ S, p)) (p : S) :
    finsetPrimeCrtEquiv S hS z p = (z.val : ZMod p.1) := rfl

/-- Evaluation of `finsetPrimeCrtEquiv` on an integer cast `(k : ZMod (∏ p ∈ S, p))`. -/
@[simp]
theorem finsetPrimeCrtEquiv_intCast (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (k : ℤ) :
    finsetPrimeCrtEquiv S hS (k : ZMod (∏ p ∈ S, p)) = fun p : S ↦ (k : ZMod p.1) := by
  have : NeZero (∏ p ∈ S, p) :=
    ⟨Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hS p hp).ne_zero⟩
  ext p
  rw [finsetPrimeCrtEquiv_apply]
  set m : ℕ := (k : ZMod (∏ q ∈ S, q)).val
  have hm_eq : ((m : ℤ) : ZMod (∏ q ∈ S, q)) = (k : ZMod (∏ q ∈ S, q)) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hdvd_prod : ((∏ q ∈ S, q : ℕ) : ℤ) ∣ (m : ℤ) - k := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hm_eq, sub_self]
  have hdvd_p : (p.1 : ℤ) ∣ (m : ℤ) - k :=
    dvd_trans (Int.natCast_dvd_natCast.mpr (Finset.dvd_prod_of_mem (fun q ↦ q) p.2)) hdvd_prod
  have hp_eq : ((m : ℤ) : ZMod p.1) = (k : ZMod p.1) := by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hdvd_p
  simpa using hp_eq

/-- Chinese remainder bijection between `freqRange (graphMod b y Y)` and
`RowLabels b y × ColLabels y Y`. -/
def freqCrtEquiv {b y Y : ℕ} (hy : 2 ≤ y) (hb : ∀ r ∈ b.primeFactors, r < y) :
    freqRange (graphMod b y Y) ≃ RowLabels b y × ColLabels y Y :=
  let hS : ∀ p ∈ smallSide b y ∪ largeSide y Y, p.Prime := fun _ hp ↦
    (Finset.mem_union.mp hp).elim prime_of_mem_smallSide prime_of_mem_largeSide
  let piEquiv : (∀ p : ↥(smallSide b y ∪ largeSide y Y), ZMod p.1) ≃
      RowLabels b y × ColLabels y Y :=
    { toFun := fun f ↦
        (fun v : smallSide b y ↦ f ⟨v.1, Finset.mem_union_left _ v.2⟩,
          fun u : largeSide y Y ↦ f ⟨u.1, Finset.mem_union_right _ u.2⟩)
      invFun := fun p q ↦
        if hq : q.1 ∈ smallSide b y then p.1 ⟨q.1, hq⟩
        else p.2 ⟨q.1, (Finset.mem_union.mp q.2).resolve_left hq⟩
      left_inv := fun f ↦ by
        ext q
        dsimp only
        split_ifs <;> rfl
      right_inv := fun p ↦ by
        refine Prod.ext (funext fun v ↦ ?_) (funext fun u ↦ ?_)
        · dsimp only
          rw [dite_eq_left_of_eq_true (eq_true v.2)]
        · dsimp only
          have hu : u.1 ∉ smallSide b y :=
            Finset.disjoint_right.mp (disjoint_smallSide_largeSide hy hb) u.2
          rw [dite_eq_right_of_eq_false (eq_false hu)] }
  (freqRangeEquivZMod (graphMod_pos b y Y)).trans
    ((finsetPrimeCrtEquiv (smallSide b y ∪ largeSide y Y) hS).trans piEquiv)

/-- First projection of `freqCrtEquiv`: row label at `v` equals `(x.1 : ZMod v.1)`. -/
@[simp]
theorem freqCrtEquiv_fst {b y Y : ℕ} (hy : 2 ≤ y) (hb : ∀ r ∈ b.primeFactors, r < y)
    (x : freqRange (graphMod b y Y)) (v : smallSide b y) :
    (freqCrtEquiv hy hb x).1 v = (x.1 : ZMod v.1) := by
  have h1 : (freqCrtEquiv hy hb x).1 v =
      (finsetPrimeCrtEquiv (smallSide b y ∪ largeSide y Y)
        (fun _ hp ↦ (Finset.mem_union.mp hp).elim prime_of_mem_smallSide prime_of_mem_largeSide)
        (freqRangeEquivZMod (graphMod_pos b y Y) x))
        ⟨v.1, Finset.mem_union_left _ v.2⟩ := rfl
  rw [h1, freqRangeEquivZMod_apply]
  change (finsetPrimeCrtEquiv (smallSide b y ∪ largeSide y Y) _
    (x.1 : ZMod (∏ p ∈ smallSide b y ∪ largeSide y Y, p))) ⟨v.1, Finset.mem_union_left _ v.2⟩ =
    (x.1 : ZMod v.1)
  rw [finsetPrimeCrtEquiv_intCast]

/-- Second projection of `freqCrtEquiv`: column label at `u` equals `(x.1 : ZMod u.1)`. -/
@[simp]
theorem freqCrtEquiv_snd {b y Y : ℕ} (hy : 2 ≤ y) (hb : ∀ r ∈ b.primeFactors, r < y)
    (x : freqRange (graphMod b y Y)) (u : largeSide y Y) :
    (freqCrtEquiv hy hb x).2 u = (x.1 : ZMod u.1) := by
  have h1 : (freqCrtEquiv hy hb x).2 u =
      (finsetPrimeCrtEquiv (smallSide b y ∪ largeSide y Y)
        (fun _ hp ↦ (Finset.mem_union.mp hp).elim prime_of_mem_smallSide prime_of_mem_largeSide)
        (freqRangeEquivZMod (graphMod_pos b y Y) x))
        ⟨u.1, Finset.mem_union_right _ u.2⟩ := rfl
  rw [h1, freqRangeEquivZMod_apply]
  change (finsetPrimeCrtEquiv (smallSide b y ∪ largeSide y Y) _
    (x.1 : ZMod (∏ p ∈ smallSide b y ∪ largeSide y Y, p))) ⟨u.1, Finset.mem_union_right _ u.2⟩ =
    (x.1 : ZMod u.1)
  rw [finsetPrimeCrtEquiv_intCast]

/-- Normalized table phase `φ_{vu}(a, c)` indexed by `v : smallSide b y` and `u : largeSide y Y`. -/
noncomputable def edgePhase {b y Y : ℕ} (hy : 2 ≤ y) (hb : ∀ r ∈ b.primeFactors, r < y)
    (v : smallSide b y) (u : largeSide y Y) (a : ZMod v.1) (c : ZMod u.1) : ℝ :=
  tablePhase v.1 u.1 (prime_of_mem_smallSide v.2) (prime_of_mem_largeSide u.2)
    (lt_of_mem_smallSide_of_mem_largeSide hy hb v.2 u.2).ne a c

/-- Definitional unfolding lemma for `edgePhase`. -/
theorem edgePhase_def {b y Y : ℕ} (hy : 2 ≤ y) (hb : ∀ r ∈ b.primeFactors, r < y)
    (v : smallSide b y) (u : largeSide y Y) (a : ZMod v.1) (c : ZMod u.1) :
    edgePhase hy hb v u a c =
      tablePhase v.1 u.1 (prime_of_mem_smallSide v.2) (prime_of_mem_largeSide u.2)
        (lt_of_mem_smallSide_of_mem_largeSide hy hb v.2 u.2).ne a c := rfl

/-- Phase-difference identity when changing the column label `c'` to `c` with fixed row label
`a`. -/
theorem nint_edgePhase_sub_eq {b y Y : ℕ} (hy : 2 ≤ y) (hb : ∀ r ∈ b.primeFactors, r < y)
    (v : smallSide b y) (u : largeSide y Y) (a : ZMod v.1) (c c' : ZMod u.1) (s : ℤ)
    (hs : (s : ZMod u.1) = c - c') :
    nint (edgePhase hy hb v u a c - edgePhase hy hb v u a c') =
      nint ((s : ℝ) * (((v.1 : ZMod u.1)⁻¹).val : ℝ) / u.1) :=
  nint_tablePhase_sub_eq v.1 u.1 (prime_of_mem_smallSide v.2) (prime_of_mem_largeSide u.2)
    (lt_of_mem_smallSide_of_mem_largeSide hy hb v.2 u.2).ne a c c' s hs

/-- Nearest-integer distance of `J / (v * u)` equals `nint (edgePhase hy hb v u a c)`. -/
theorem nint_div_eq_nint_edgePhase {b y Y : ℕ} (hy : 2 ≤ y) (hb : ∀ r ∈ b.primeFactors, r < y)
    (v : smallSide b y) (u : largeSide y Y) (a : ZMod v.1) (c : ZMod u.1) {J : ℤ}
    (hJv : (J : ZMod v.1) = a) (hJu : (J : ZMod u.1) = c) :
    nint ((J : ℝ) / ((v.1 : ℝ) * u.1)) = nint (edgePhase hy hb v u a c) :=
  nint_div_eq_nint_tablePhase v.1 u.1 (prime_of_mem_smallSide v.2) (prime_of_mem_largeSide u.2)
    (lt_of_mem_smallSide_of_mem_largeSide hy hb v.2 u.2).ne a c hJv hJu

/-- Cosine table entry `|cos (π * J / (v * u))|` equals `|cos (π * edgePhase hy hb v u a c)|`. -/
theorem abs_cos_pi_mul_div_eq_edgePhase {b y Y : ℕ} (hy : 2 ≤ y)
    (hb : ∀ r ∈ b.primeFactors, r < y) (v : smallSide b y) (u : largeSide y Y)
    (a : ZMod v.1) (c : ZMod u.1) {J : ℤ} (hJv : (J : ZMod v.1) = a) (hJu : (J : ZMod u.1) = c) :
    |Real.cos (Real.pi * ((J : ℝ) / ((v.1 : ℝ) * u.1)))| =
      |Real.cos (Real.pi * edgePhase hy hb v u a c)| :=
  abs_cos_pi_mul_div_eq_tablePhase v.1 u.1 (prime_of_mem_smallSide v.2)
    (prime_of_mem_largeSide u.2) (lt_of_mem_smallSide_of_mem_largeSide hy hb v.2 u.2).ne a c hJv hJu

/-- Column weight `F_u(ξ, c) = ∏_{v ∈ smallSide b y} |cos (π * edgePhase hy hb v u (ξ v) c)|`. -/
noncomputable def colWeight {b y Y : ℕ} (hy : 2 ≤ y) (hb : ∀ r ∈ b.primeFactors, r < y)
    (u : largeSide y Y) (ξ : RowLabels b y) (c : ZMod u.1) : ℝ :=
  ∏ v : smallSide b y, |Real.cos (Real.pi * edgePhase hy hb v u (ξ v) c)|

/-- Definitional unfolding lemma for `colWeight`. -/
theorem colWeight_def {b y Y : ℕ} (hy : 2 ≤ y) (hb : ∀ r ∈ b.primeFactors, r < y)
    (u : largeSide y Y) (ξ : RowLabels b y) (c : ZMod u.1) :
    colWeight hy hb u ξ c =
      ∏ v : smallSide b y, |Real.cos (Real.pi * edgePhase hy hb v u (ξ v) c)| := rfl

/-- Every column weight is nonnegative. -/
theorem colWeight_nonneg {b y Y : ℕ} (hy : 2 ≤ y) (hb : ∀ r ∈ b.primeFactors, r < y)
    (u : largeSide y Y) (ξ : RowLabels b y) (c : ZMod u.1) :
    0 ≤ colWeight hy hb u ξ c :=
  Finset.prod_nonneg fun _ _ ↦ abs_nonneg _

/-- Every column weight is at most `1`. -/
theorem colWeight_le_one {b y Y : ℕ} (hy : 2 ≤ y) (hb : ∀ r ∈ b.primeFactors, r < y)
    (u : largeSide y Y) (ξ : RowLabels b y) (c : ZMod u.1) :
    colWeight hy hb u ξ c ≤ 1 := by
  rw [colWeight_def]
  exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ Real.abs_cos_le_one _

/-- A column weight is bounded above by any single row factor `|cos (π * edgePhase ...)|`. -/
theorem colWeight_le_factor {b y Y : ℕ} (hy : 2 ≤ y) (hb : ∀ r ∈ b.primeFactors, r < y)
    (u : largeSide y Y) (ξ : RowLabels b y) (c : ZMod u.1) (v : smallSide b y) :
    colWeight hy hb u ξ c ≤ |Real.cos (Real.pi * edgePhase hy hb v u (ξ v) c)| := by
  rw [colWeight_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ Real.abs_cos_le_one _)

/-- A column weight is bounded above by the subproduct over any filtered set of rows. -/
theorem colWeight_le_prod_filter {b y Y : ℕ} (hy : 2 ≤ y) (hb : ∀ r ∈ b.primeFactors, r < y)
    (u : largeSide y Y) (ξ : RowLabels b y) (c : ZMod u.1)
    (P : smallSide b y → Prop) [DecidablePred P] :
    colWeight hy hb u ξ c ≤
      ∏ v ∈ Finset.univ.filter P, |Real.cos (Real.pi * edgePhase hy hb v u (ξ v) c)| := by
  rw [colWeight_def, ← Finset.prod_filter_mul_prod_filter_not Finset.univ P]
  exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ Real.abs_cos_le_one _)

/-- Factorization of `‖fourierCoeff b y Y h‖` as a product of column weights. -/
theorem norm_fourierCoeff_eq_prod_colWeight {b y Y : ℕ} (hy : 2 ≤ y)
    (hb : ∀ r ∈ b.primeFactors, r < y) (h : ℤ) :
    ‖fourierCoeff b y Y h‖ =
      ∏ u : largeSide y Y, colWeight hy hb u (fun v ↦ (h : ZMod v.1)) (h : ZMod u.1) := by
  rw [fourierCoeff_eq_prod hy hb h, norm_prod]
  simp_rw [norm_prod, norm_one_add_stdExp_div_two]
  rw [← Finset.prod_coe_sort (smallSide b y)]
  have hrow : ∀ v : smallSide b y,
      (∏ u ∈ largeSide y Y, |Real.cos (Real.pi * ((h : ℝ) / ((v.1 : ℝ) * u)))|) =
        ∏ u : largeSide y Y,
          |Real.cos (Real.pi * edgePhase hy hb v u (h : ZMod v.1) (h : ZMod u.1))| := by
    intro v
    rw [← Finset.prod_coe_sort (largeSide y Y)]
    exact Finset.prod_congr rfl fun u _ ↦
      abs_cos_pi_mul_div_eq_edgePhase hy hb v u (h : ZMod v.1) (h : ZMod u.1) rfl rfl
  simp_rw [hrow]
  rw [Finset.prod_comm]
  rfl

/-- Sum of column weights `S_u(ξ) = ∑_{c ∈ ZMod u} F_u(ξ, c)` over all labels of column `u`. -/
noncomputable def colWeightSum {b y Y : ℕ} (hy : 2 ≤ y) (hb : ∀ r ∈ b.primeFactors, r < y)
    (u : largeSide y Y) (ξ : RowLabels b y) : ℝ :=
  ∑ c : ZMod u.1, colWeight hy hb u ξ c

/-- Definitional unfolding lemma for `colWeightSum`. -/
theorem colWeightSum_def {b y Y : ℕ} (hy : 2 ≤ y) (hb : ∀ r ∈ b.primeFactors, r < y)
    (u : largeSide y Y) (ξ : RowLabels b y) :
    colWeightSum hy hb u ξ = ∑ c : ZMod u.1, colWeight hy hb u ξ c := rfl

/-- Every column weight sum is nonnegative. -/
theorem colWeightSum_nonneg {b y Y : ℕ} (hy : 2 ≤ y) (hb : ∀ r ∈ b.primeFactors, r < y)
    (u : largeSide y Y) (ξ : RowLabels b y) :
    0 ≤ colWeightSum hy hb u ξ :=
  Finset.sum_nonneg fun c _ ↦ colWeight_nonneg hy hb u ξ c

/-- Column-by-column factorization of `∑_{h ∈ freqRange L} ‖fourierCoeff b y Y h‖`. -/
theorem sum_norm_fourierCoeff_eq {b y Y : ℕ} (hy : 2 ≤ y) (hb : ∀ r ∈ b.primeFactors, r < y) :
    ∑ h ∈ freqRange (graphMod b y Y), ‖fourierCoeff b y Y h‖ =
      ∑ ξ : RowLabels b y, ∏ u : largeSide y Y, colWeightSum hy hb u ξ := by
  rw [← Finset.sum_coe_sort (freqRange (graphMod b y Y))]
  have hterm : ∀ x : freqRange (graphMod b y Y),
      ‖fourierCoeff b y Y x.1‖ =
        ∏ u : largeSide y Y,
          colWeight hy hb u (freqCrtEquiv hy hb x).1 ((freqCrtEquiv hy hb x).2 u) := by
    intro x
    have hrow : (fun v : smallSide b y ↦ (x.1 : ZMod v.1)) = (freqCrtEquiv hy hb x).1 := by
      ext v
      exact (freqCrtEquiv_fst hy hb x v).symm
    rw [norm_fourierCoeff_eq_prod_colWeight hy hb x.1, hrow]
    exact Finset.prod_congr rfl fun u _ ↦ by rw [freqCrtEquiv_snd]
  simp_rw [hterm]
  rw [Fintype.sum_equiv (freqCrtEquiv hy hb) _
    (fun p : RowLabels b y × ColLabels y Y ↦
      ∏ u : largeSide y Y, colWeight hy hb u p.1 (p.2 u))
    (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  simp_rw [colWeightSum_def]
  exact (Fintype.prod_sum fun u : largeSide y Y ↦ fun c : ZMod u.1 ↦
    colWeight hy hb u ξ c).symm

/-! ### Coherent row labels and three-case frequency partition -/

/-- A row label vector `ξ : RowLabels b y` is coherent if all its entries come from a single
integer `M` with `|M| ≤ y ^ 7`. -/
def IsCoherentRow (b y : ℕ) (ξ : RowLabels b y) : Prop :=
  ∃ M : ℤ, |M| ≤ (y : ℤ) ^ 7 ∧ ∀ v : smallSide b y, ξ v = (M : ZMod v.1)

/-- Definitional unfolding lemma for `IsCoherentRow`. -/
theorem isCoherentRow_def (b y : ℕ) (ξ : RowLabels b y) :
    IsCoherentRow b y ξ ↔
      ∃ M : ℤ, |M| ≤ (y : ℤ) ^ 7 ∧ ∀ v : smallSide b y, ξ v = (M : ZMod v.1) := Iff.rfl

instance instDecidablePredIsCoherentRow {b y : ℕ} : DecidablePred (IsCoherentRow b y) :=
  fun ξ ↦
    let _ : DecidablePred (fun M : ℤ ↦ ξ = fun v : smallSide b y ↦ (M : ZMod v.1)) :=
      fun M ↦ instDecidableEqRowLabels ξ _
    decidable_of_iff
      ((Finset.Icc (-(y : ℤ) ^ 7) ((y : ℤ) ^ 7)).filter
        (fun M : ℤ ↦ ξ = fun v : smallSide b y ↦ (M : ZMod v.1))).Nonempty
      ⟨fun ⟨M, hM⟩ ↦ by
          rw [Finset.mem_filter, Finset.mem_Icc, ← abs_le] at hM
          exact ⟨M, hM.1, fun v ↦ congr_fun hM.2 v⟩,
        fun ⟨M, hM, hV⟩ ↦
          ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hM), funext hV⟩⟩⟩

/-- For all sufficiently large `y` (at least `12`) and all `b`, the product of primes in
`smallSide b y` strictly exceeds `2 * y ^ 7 + 1`. -/
theorem exists_two_mul_pow_seven_lt_prod_smallSide :
    ∃ y₀ : ℕ, 12 ≤ y₀ ∧ ∀ y : ℕ, y₀ ≤ y → ∀ b : ℕ, 2 * y ^ 7 + 1 < ∏ v ∈ smallSide b y, v := by
  obtain ⟨y₁, hy₁, hcard⟩ := exists_card_testPrimes_ge
  refine ⟨max y₁ 40, le_trans hy₁ (le_max_left _ _), fun y hy b ↦ ?_⟩
  have hy_y1 : y₁ ≤ y := le_trans (le_max_left _ _) hy
  have hy40 : 40 ≤ y := le_trans (le_max_right _ _) hy
  have hy12 : 12 ≤ y := le_trans hy₁ hy_y1
  have hy_pos : (0 : ℝ) < y := by positivity
  have hlog_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hlog_le : Real.log (y : ℝ) ≤ y :=
    (Real.log_le_sub_one_of_pos hy_pos).trans (by linarith)
  have hcard_ge : 5 ≤ (testPrimes y).card := by
    have hreal : (5 : ℝ) ≤ ((testPrimes y).card : ℝ) := by
      calc
        (5 : ℝ) ≤ (y : ℝ) / 8 := by
          have hy40_r : (40 : ℝ) ≤ y := by exact_mod_cast hy40
          linarith
        _ = (y : ℝ) ^ 2 / (8 * (y : ℝ)) := by field_simp
        _ ≤ (y : ℝ) ^ 2 / (8 * Real.log (y : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        _ ≤ ((testPrimes y).card : ℝ) := hcard y hy_y1
    exact_mod_cast hreal
  have hsub : testPrimes y ⊆ smallSide b y := fun w hw ↦
    mem_smallSide_iff.mpr (Or.inr (Or.inr hw))
  have hprod_ge_test : ∏ w ∈ testPrimes y, w ≤ ∏ v ∈ smallSide b y, v :=
    Finset.prod_le_prod_of_subset_of_one_le hsub fun v hv _ ↦ (prime_of_mem_smallSide hv).pos
  have htest_ge_pow : (y ^ 2) ^ (testPrimes y).card ≤ ∏ w ∈ testPrimes y, w := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun w hw ↦
      (mem_testPrimes_iff.mp hw).1.le
  have hpow5_le : y ^ 10 ≤ (y ^ 2) ^ (testPrimes y).card := by
    rw [show y ^ 10 = (y ^ 2) ^ 5 by ring]
    exact Nat.pow_le_pow_right (by positivity) hcard_ge
  have hlt10 : 2 * y ^ 7 + 1 < y ^ 10 := by
    have hy3 : 12 ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left hy12 3
    have hy7_pos : 0 < y ^ 7 := by positivity
    calc
      2 * y ^ 7 + 1 ≤ 2 * y ^ 7 + y ^ 7 := by omega
      _ = 3 * y ^ 7 := by ring
      _ < 12 ^ 3 * y ^ 7 := by gcongr; norm_num
      _ ≤ y ^ 3 * y ^ 7 := Nat.mul_le_mul_right (y ^ 7) hy3
      _ = y ^ 10 := by ring
  omega

/-- Uniqueness of the integer witness `M` with `|M| ≤ y ^ 7` for a coherent row label `ξ` when
`2 * y ^ 7 + 1 < ∏ v ∈ smallSide b y, v`. -/
theorem coherentInt_unique {b y : ℕ} (hprod : 2 * y ^ 7 + 1 < ∏ v ∈ smallSide b y, v)
    {ξ : RowLabels b y} {M₁ M₂ : ℤ}
    (hM₁ : |M₁| ≤ (y : ℤ) ^ 7) (hV₁ : ∀ v : smallSide b y, ξ v = (M₁ : ZMod v.1))
    (hM₂ : |M₂| ≤ (y : ℤ) ^ 7) (hV₂ : ∀ v : smallSide b y, ξ v = (M₂ : ZMod v.1)) :
    M₁ = M₂ := by
  have hdvd_nat : ∀ v ∈ smallSide b y, v ∣ (M₁ - M₂).natAbs := by
    intro v hv
    rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
    exact (hV₁ ⟨v, hv⟩).symm.trans (hV₂ ⟨v, hv⟩)
  have hprod_dvd : (∏ v ∈ smallSide b y, v) ∣ (M₁ - M₂).natAbs := by
    have hind : ∀ s : Finset ℕ, (∀ v ∈ s, v.Prime) →
        (∀ v ∈ s, v ∣ (M₁ - M₂).natAbs) → (∏ v ∈ s, v) ∣ (M₁ - M₂).natAbs := by
      intro s hs hdv
      classical
      induction s using Finset.induction with
      | empty => simp
      | insert v s hvs ih =>
        have hv : v.Prime := hs v (Finset.mem_insert_self v s)
        have hs' : ∀ q ∈ s, q.Prime := fun q hq ↦ hs q (Finset.mem_insert_of_mem hq)
        have hcop : Nat.Coprime v (∏ q ∈ s, q) :=
          Nat.coprime_prod_right_iff.mpr fun q hq ↦
            (Nat.coprime_primes hv (hs' q hq)).mpr (ne_of_mem_of_not_mem hq hvs).symm
        rw [Finset.prod_insert hvs]
        exact hcop.mul_dvd_of_dvd_of_dvd (hdv v (Finset.mem_insert_self v s))
          (ih hs' fun q hq ↦ hdv q (Finset.mem_insert_of_mem hq))
    exact hind (smallSide b y) (fun _ hv ↦ prime_of_mem_smallSide hv) hdvd_nat
  by_contra hne
  have hpos : 0 < (M₁ - M₂).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
  have hle : ∏ v ∈ smallSide b y, v ≤ (M₁ - M₂).natAbs := Nat.le_of_dvd hpos hprod_dvd
  have hle_z : ((∏ v ∈ smallSide b y, v : ℕ) : ℤ) ≤ |M₁ - M₂| := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hle
  have habs : |M₁ - M₂| ≤ 2 * (y : ℤ) ^ 7 := by
    calc
      |M₁ - M₂| ≤ |M₁| + |M₂| := abs_sub M₁ M₂
      _ ≤ (y : ℤ) ^ 7 + (y : ℤ) ^ 7 := add_le_add hM₁ hM₂
      _ = 2 * (y : ℤ) ^ 7 := by ring
  have hprod_z : 2 * (y : ℤ) ^ 7 + 1 < ((∏ v ∈ smallSide b y, v : ℕ) : ℤ) := by
    exact_mod_cast hprod
  omega

/-- Canonical integer witness `M` for a coherent row label vector `ξ` (or `0` if incoherent). -/
noncomputable def coherentInt {b y : ℕ} (ξ : RowLabels b y) : ℤ :=
  if h : IsCoherentRow b y ξ then Classical.choose h else 0

/-- Specification of `coherentInt ξ` when `ξ` is coherent: `|coherentInt ξ| ≤ y ^ 7` and
`ξ v = (coherentInt ξ : ZMod v.1)` for every `v : smallSide b y`. -/
theorem coherentInt_spec {b y : ℕ} {ξ : RowLabels b y} (hξ : IsCoherentRow b y ξ) :
    |coherentInt ξ| ≤ (y : ℤ) ^ 7 ∧ ∀ v : smallSide b y, ξ v = (coherentInt ξ : ZMod v.1) := by
  dsimp only [coherentInt]
  split_ifs
  exact Classical.choose_spec hξ

/-- Under `2 * y ^ 7 + 1 < ∏ v ∈ smallSide b y, v`, `coherentInt ξ` equals any integer `M`
with `|M| ≤ y ^ 7` and `∀ v, ξ v = (M : ZMod v.1)`. -/
theorem coherentInt_eq {b y : ℕ} (hprod : 2 * y ^ 7 + 1 < ∏ v ∈ smallSide b y, v)
    {ξ : RowLabels b y} {M : ℤ}
    (hM : |M| ≤ (y : ℤ) ^ 7) (hV : ∀ v : smallSide b y, ξ v = (M : ZMod v.1)) :
    coherentInt ξ = M := by
  have hspec := coherentInt_spec ⟨M, hM, hV⟩
  exact coherentInt_unique hprod hspec.1 hspec.2 hM hV

/-- If `2 * y ^ 7 + 1 < graphMod b y Y` and `|M| ≤ y ^ 7`, then `M` lies in
`freqRange (graphMod b y Y)`. -/
theorem exists_mem_freqRange_of_abs_le {b y Y : ℕ}
    (hL : 2 * y ^ 7 + 1 < graphMod b y Y) {M : ℤ} (hM : |M| ≤ (y : ℤ) ^ 7) :
    M ∈ freqRange (graphMod b y Y) := by
  rw [freqRange_def, Finset.mem_Ioc]
  rw [abs_le] at hM
  have hLz : 2 * (y : ℤ) ^ 7 + 1 < (graphMod b y Y : ℤ) := by exact_mod_cast hL
  omega

/-- When `2 * y ^ 7 + 1 < graphMod b y Y`, filtering `freqRange (graphMod b y Y)` by
`|h| ≤ (y : ℤ) ^ 7` yields the symmetric interval `Finset.Icc (-(y : ℤ) ^ 7) ((y : ℤ) ^ 7)`. -/
theorem freqRange_filter_abs_le_eq_Icc {b y Y : ℕ}
    (hL : 2 * y ^ 7 + 1 < graphMod b y Y) :
    (freqRange (graphMod b y Y)).filter (fun h ↦ |h| ≤ (y : ℤ) ^ 7) =
      Finset.Icc (-(y : ℤ) ^ 7) ((y : ℤ) ^ 7) := by
  ext h
  rw [Finset.mem_filter, Finset.mem_Icc, abs_le]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨exists_mem_freqRange_of_abs_le hL (abs_le.mpr ⟨h1, h2⟩), h1, h2⟩⟩

/-- Characterization of Case I frequencies in `freqRange (graphMod b y Y)`: `h` has coherent row
labels and all column labels matching `coherentInt` if and only if `|h| ≤ y ^ 7` and
`h = coherentInt`. -/
theorem caseI_iff_abs_le {b y Y : ℕ} (hy : 2 ≤ y) (hb : ∀ r ∈ b.primeFactors, r < y)
    (hprod : 2 * y ^ 7 + 1 < ∏ v ∈ smallSide b y, v)
    {h : ℤ} (hh : h ∈ freqRange (graphMod b y Y)) :
    (IsCoherentRow b y (fun v : smallSide b y ↦ (h : ZMod v.1)) ∧
      ∀ u : largeSide y Y,
        (h : ZMod u.1) = (coherentInt (fun v : smallSide b y ↦ (h : ZMod v.1)) : ZMod u.1)) ↔
      |h| ≤ (y : ℤ) ^ 7 ∧ h = coherentInt (fun v : smallSide b y ↦ (h : ZMod v.1)) := by
  set ξ : RowLabels b y := fun v ↦ (h : ZMod v.1)
  constructor
  · rintro ⟨hξ, hζ⟩
    obtain ⟨hM_abs, hM_row⟩ := coherentInt_spec hξ
    set M := coherentInt ξ
    have hL_lt : 2 * y ^ 7 + 1 < graphMod b y Y := by
      rw [graphMod_eq_mul_prod hy hb]
      have hu_pos : 0 < ∏ u ∈ largeSide y Y, u :=
        Finset.prod_pos fun u hu ↦ (prime_of_mem_largeSide hu).pos
      exact lt_of_lt_of_le hprod (Nat.le_mul_of_pos_right _ hu_pos)
    have hM_mem : M ∈ freqRange (graphMod b y Y) := exists_mem_freqRange_of_abs_le hL_lt hM_abs
    have hcrt_eq : freqCrtEquiv hy hb ⟨h, hh⟩ = freqCrtEquiv hy hb ⟨M, hM_mem⟩ := by
      refine Prod.ext (funext fun v ↦ ?_) (funext fun u ↦ ?_)
      · simpa using hM_row v
      · simpa using hζ u
    have hsub_eq : (⟨h, hh⟩ : freqRange (graphMod b y Y)) = ⟨M, hM_mem⟩ :=
      (freqCrtEquiv hy hb).injective hcrt_eq
    have hhM : h = M := congrArg Subtype.val hsub_eq
    exact ⟨hhM ▸ hM_abs, hhM⟩
  · rintro ⟨h_abs, hhM⟩
    refine ⟨⟨h, h_abs, fun _ ↦ rfl⟩, fun u ↦ ?_⟩
    rw [← hhM]

/-- Partition of a sum over `freqRange (graphMod b y Y)` into Case I (`|h| ≤ y ^ 7`), Case II
(coherent row labels with at least one mismatched column label), and Case III (incoherent row
labels). -/
theorem sum_freqRange_split_cases {E : Type*} [AddCommMonoid E] {b y Y : ℕ}
    (hy : 2 ≤ y) (hb : ∀ r ∈ b.primeFactors, r < y)
    (hprod : 2 * y ^ 7 + 1 < ∏ v ∈ smallSide b y, v) (f : ℤ → E) :
    ∑ h ∈ freqRange (graphMod b y Y), f h =
      (∑ h ∈ (freqRange (graphMod b y Y)).filter (fun h ↦ |h| ≤ (y : ℤ) ^ 7), f h) +
        (∑ h ∈ (freqRange (graphMod b y Y)).filter
            (fun h ↦ IsCoherentRow b y (fun v : smallSide b y ↦ (Int.cast h : ZMod v.1)) ∧
              ∃ u : largeSide y Y,
                (Int.cast h : ZMod u.1) ≠
                  (Int.cast (coherentInt (fun v : smallSide b y ↦ (Int.cast h : ZMod v.1))) :
                    ZMod u.1)), f h) +
        (∑ h ∈ (freqRange (graphMod b y Y)).filter
            (fun h ↦ ¬ IsCoherentRow b y (fun v : smallSide b y ↦ (Int.cast h : ZMod v.1))),
          f h) := by
  set L := graphMod b y Y
  let P₁ : ℤ → Prop := fun h ↦
    IsCoherentRow b y (fun v : smallSide b y ↦ (Int.cast h : ZMod v.1))
  let P₂ : ℤ → Prop := fun h ↦
    ∃ u : largeSide y Y,
      (Int.cast h : ZMod u.1) ≠
        (Int.cast (coherentInt (fun v : smallSide b y ↦ (Int.cast h : ZMod v.1))) : ZMod u.1)
  have h1 : ∑ h ∈ freqRange L, f h =
      (∑ h ∈ (freqRange L).filter P₁, f h) +
        (∑ h ∈ (freqRange L).filter (fun h ↦ ¬ P₁ h), f h) :=
    (Finset.sum_filter_add_sum_filter_not (freqRange L) P₁ f).symm
  have h2 : ∑ h ∈ (freqRange L).filter P₁, f h =
      (∑ h ∈ ((freqRange L).filter P₁).filter (fun h ↦ ¬ P₂ h), f h) +
        (∑ h ∈ ((freqRange L).filter P₁).filter P₂, f h) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not ((freqRange L).filter P₁) P₂ f).symm
  have hsetI : ((freqRange L).filter P₁).filter (fun h ↦ ¬ P₂ h) =
      (freqRange L).filter (fun h ↦ |h| ≤ (y : ℤ) ^ 7) := by
    ext h
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hh, hP₁⟩, hnot⟩
      simp only [P₂, not_exists, not_ne_iff] at hnot
      exact ⟨hh, ((caseI_iff_abs_le hy hb hprod hh).mp ⟨hP₁, hnot⟩).1⟩
    · rintro ⟨hh, habs⟩
      have hcase := (caseI_iff_abs_le hy hb hprod hh).mpr
        ⟨habs, (coherentInt_eq hprod habs (fun _ ↦ rfl)).symm⟩
      refine ⟨⟨hh, hcase.1⟩, ?_⟩
      simp only [P₂, not_exists, not_ne_iff]
      exact hcase.2
  have hsetII : ((freqRange L).filter P₁).filter P₂ =
      (freqRange L).filter (fun h ↦ P₁ h ∧ P₂ h) := by
    ext h
    simp only [Finset.mem_filter, and_assoc]
  rw [h1, h2, hsetI, hsetII]

/-- Upper bound for the Case II minor-arc sum in terms of coherent row labels `ξ`. -/
theorem sum_caseII_le {b y Y : ℕ} (hy : 2 ≤ y) (hb : ∀ r ∈ b.primeFactors, r < y) :
    ∑ h ∈ (freqRange (graphMod b y Y)).filter
        (fun h ↦ IsCoherentRow b y (fun v : smallSide b y ↦ (Int.cast h : ZMod v.1)) ∧
          ∃ u : largeSide y Y,
            (Int.cast h : ZMod u.1) ≠
              (Int.cast (coherentInt (fun v : smallSide b y ↦ (Int.cast h : ZMod v.1))) :
                ZMod u.1)),
      ‖fourierCoeff b y Y h‖ ≤
    ∑ ξ : RowLabels b y with IsCoherentRow b y ξ,
      ((∏ u : largeSide y Y, colWeightSum hy hb u ξ) -
        ∏ u : largeSide y Y, colWeight hy hb u ξ (coherentInt ξ : ZMod u.1)) := by
  set L := graphMod b y Y
  let P : ℤ → Prop := fun h ↦
    IsCoherentRow b y (fun v : smallSide b y ↦ (Int.cast h : ZMod v.1)) ∧
      ∃ u : largeSide y Y,
        (Int.cast h : ZMod u.1) ≠
          (Int.cast (coherentInt (fun v : smallSide b y ↦ (Int.cast h : ZMod v.1))) : ZMod u.1)
  have heq : ∑ h ∈ (freqRange L).filter P, ‖fourierCoeff b y Y h‖ =
      ∑ ξ : RowLabels b y with IsCoherentRow b y ξ,
        ((∏ u : largeSide y Y, colWeightSum hy hb u ξ) -
          ∏ u : largeSide y Y, colWeight hy hb u ξ (coherentInt ξ : ZMod u.1)) := by
    rw [Finset.sum_filter, ← Finset.sum_coe_sort (freqRange L)]
    have hterm : ∀ x : freqRange L,
        (if P x.1 then ‖fourierCoeff b y Y x.1‖ else 0) =
          if IsCoherentRow b y (freqCrtEquiv hy hb x).1 ∧
              (freqCrtEquiv hy hb x).2 ≠
                (fun u : largeSide y Y ↦ (coherentInt (freqCrtEquiv hy hb x).1 : ZMod u.1)) then
            ∏ u : largeSide y Y,
              colWeight hy hb u (freqCrtEquiv hy hb x).1 ((freqCrtEquiv hy hb x).2 u)
          else 0 := by
      intro x
      have hrow : (fun v : smallSide b y ↦ (x.1 : ZMod v.1)) = (freqCrtEquiv hy hb x).1 := by
        ext v
        exact (freqCrtEquiv_fst hy hb x v).symm
      have hcol : (freqCrtEquiv hy hb x).2 = fun u : largeSide y Y ↦ (x.1 : ZMod u.1) := by
        ext u
        exact freqCrtEquiv_snd hy hb x u
      have hP : P x.1 ↔ IsCoherentRow b y (freqCrtEquiv hy hb x).1 ∧
          (freqCrtEquiv hy hb x).2 ≠
            (fun u : largeSide y Y ↦ (coherentInt (freqCrtEquiv hy hb x).1 : ZMod u.1)) := by
        dsimp only [P]
        rw [hrow, hcol, Function.ne_iff]
      have hnorm : ‖fourierCoeff b y Y x.1‖ =
          ∏ u : largeSide y Y,
            colWeight hy hb u (freqCrtEquiv hy hb x).1 ((freqCrtEquiv hy hb x).2 u) := by
        rw [norm_fourierCoeff_eq_prod_colWeight hy hb x.1, hrow]
        exact Finset.prod_congr rfl fun u _ ↦ by rw [freqCrtEquiv_snd]
      exact if_congr hP hnorm rfl
    rw [Finset.sum_congr rfl fun x _ ↦ by convert hterm x]
    rw [Fintype.sum_equiv (freqCrtEquiv hy hb) _
      (fun p : RowLabels b y × ColLabels y Y ↦
        if IsCoherentRow b y p.1 ∧
            p.2 ≠ (fun u : largeSide y Y ↦ (coherentInt p.1 : ZMod u.1)) then
          ∏ u : largeSide y Y, colWeight hy hb u p.1 (p.2 u)
        else 0)
      (fun _ ↦ rfl), Fintype.sum_prod_type]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    by_cases hξ : IsCoherentRow b y ξ
    · simp only [hξ, true_and, ↓reduceIte]
      let ζ₀ : ColLabels y Y := fun u ↦ (coherentInt ξ : ZMod u.1)
      have hcol : (∑ ζ : ColLabels y Y,
          if ζ ≠ ζ₀ then ∏ u : largeSide y Y, colWeight hy hb u ξ (ζ u) else 0) =
          (∑ ζ : ColLabels y Y, ∏ u : largeSide y Y, colWeight hy hb u ξ (ζ u)) -
            ∏ u : largeSide y Y, colWeight hy hb u ξ (ζ₀ u) := by
        rw [← Finset.sum_filter]
        have hfilt : (Finset.univ : Finset (ColLabels y Y)).filter (· ≠ ζ₀) =
            (Finset.univ : Finset (ColLabels y Y)).erase ζ₀ := by
          ext ζ
          simp [and_comm]
        rw [hfilt]
        have hadd := Finset.add_sum_erase (Finset.univ : Finset (ColLabels y Y))
          (fun ζ ↦ ∏ u : largeSide y Y, colWeight hy hb u ξ (ζ u)) (Finset.mem_univ ζ₀)
        linarith
      rw [hcol]
      simp_rw [colWeightSum_def]
      rw [Fintype.prod_sum fun u : largeSide y Y ↦ fun c : ZMod u.1 ↦ colWeight hy hb u ξ c]
    · simp [hξ]
  exact le_of_eq heq

/-- Exact factorization for the Case III minor-arc sum over incoherent row labels `ξ`. -/
theorem sum_caseIII_eq {b y Y : ℕ} (hy : 2 ≤ y) (hb : ∀ r ∈ b.primeFactors, r < y) :
    ∑ h ∈ (freqRange (graphMod b y Y)).filter
        (fun h ↦ ¬ IsCoherentRow b y (fun v : smallSide b y ↦ (Int.cast h : ZMod v.1))),
      ‖fourierCoeff b y Y h‖ =
    ∑ ξ : RowLabels b y with ¬ IsCoherentRow b y ξ,
      ∏ u : largeSide y Y, colWeightSum hy hb u ξ := by
  set L := graphMod b y Y
  rw [Finset.sum_filter, ← Finset.sum_coe_sort (freqRange L)]
  have hterm : ∀ x : freqRange L,
      (if ¬ IsCoherentRow b y (fun v : smallSide b y ↦ (x.1 : ZMod v.1)) then
        ‖fourierCoeff b y Y x.1‖ else 0) =
        if ¬ IsCoherentRow b y (freqCrtEquiv hy hb x).1 then
          ∏ u : largeSide y Y,
            colWeight hy hb u (freqCrtEquiv hy hb x).1 ((freqCrtEquiv hy hb x).2 u)
        else 0 := by
    intro x
    have hrow : (fun v : smallSide b y ↦ (x.1 : ZMod v.1)) = (freqCrtEquiv hy hb x).1 := by
      ext v
      exact (freqCrtEquiv_fst hy hb x v).symm
    have hnorm : ‖fourierCoeff b y Y x.1‖ =
        ∏ u : largeSide y Y,
          colWeight hy hb u (freqCrtEquiv hy hb x).1 ((freqCrtEquiv hy hb x).2 u) := by
      rw [norm_fourierCoeff_eq_prod_colWeight hy hb x.1, hrow]
      exact Finset.prod_congr rfl fun u _ ↦ by rw [freqCrtEquiv_snd]
    rw [hrow, hnorm]
  simp_rw [hterm]
  rw [Fintype.sum_equiv (freqCrtEquiv hy hb) _
    (fun p : RowLabels b y × ColLabels y Y ↦
      if ¬ IsCoherentRow b y p.1 then
        ∏ u : largeSide y Y, colWeight hy hb u p.1 (p.2 u)
      else 0)
    (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  by_cases hξ : ¬ IsCoherentRow b y ξ
  · simp only [hξ]
    simp_rw [colWeightSum_def]
    exact (Fintype.prod_sum fun u : largeSide y Y ↦ fun c : ZMod u.1 ↦
      colWeight hy hb u ξ c).symm
  · simp [hξ]

end Papers.arxiv_2609_32140
