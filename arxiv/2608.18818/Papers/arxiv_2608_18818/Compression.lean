module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiyu Hu, "Lonely Runners over Function
   Fields: Quantized Phase--Riesz product", arXiv:2608.18818, https://arxiv.org/abs/2608.18818.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_2608_18818.Covering

import Mathlib.FieldTheory.Finite.Extension
import Mathlib.RingTheory.AdjoinRoot
import TauCeti.FieldTheory.Finite.Irreducible
import TauCeti.RingTheory.Polynomial.Factors

/-!
# $T$-Compatible Compression, Small-Degree Threshold, and Rank Lower Bound

Over a finite field $F$ of cardinality $q$, this module develops $T$-compatible degree compression
modulo monic irreducible polynomials, the small-degree covering threshold of Chow and Rimanić, the
resulting linear-rank lower bound for sub-projective covering families, and the corrected
large-field projective threshold conjecture under standard Lean axioms:

1. **Monic irreducible polynomial counts $I_m(q)$ and Gauss divisor-sum identity**:
   `monicIrreducibleFinset`, `monicIrreducibleCount`, `sum_divisors_mul_monicIrreducibleCount`,
   `mul_monicIrreducibleCount_le_pow`, `pow_le_mul_monicIrreducibleCount_add`,
   `sub_two_mul_pow_div_two_le_mul_monicIrreducibleCount`,
   `abs_monicIrreducibleCount_sub_pow_div_le`, `exists_monic_irreducible_natDegree`, and
   `monicIrreducibleCount_pos`.
2. **Rational approximation in $F((T^{-1}))$**: `ratDivToLaurent`,
   `ratDivToLaurent_mem_torus_of_mem_degreeLT`, `polyDist_ratDivToLaurent_of_mem_degreeLT`, and
   `exists_poly_polyDist_sub_ratDiv_le`.
3. **Degree reduction modulo an irreducible polynomial**: `familyRank_monicFamily` and
   `exists_compressed_monic_family`, compressing any covering monic family with
   $\delta(\mathcal{F}) < q^{-k}$ ($k \ge 2$) to a monic covering family of equal cardinality and
   linear rank $d = d(\mathcal{F})$ whose degrees are strictly below $(k - 1) d$.
4. **Small-degree range, rank lower bound, and large-field conjecture**:
   `loneliness_ge_of_small_degree`, `exists_card_threshold_loneliness_ge_of_deg_le_div_four`,
   `exists_card_threshold_rank_ge_of_covering`, `AsymptoticProjectiveThreshold`,
   `coveringMinCard_one`, `minCoveringSize_one_eq_projectiveThreshold`, and
   `asymptoticProjectiveThreshold_one`.

## Main declarations

- `Papers.arxiv_2608_18818.monicIrreducibleFinset`,
  `Papers.arxiv_2608_18818.monicIrreducibleCount`,
  `Papers.arxiv_2608_18818.sum_divisors_mul_monicIrreducibleCount`,
  `Papers.arxiv_2608_18818.mul_monicIrreducibleCount_le_pow`,
  `Papers.arxiv_2608_18818.pow_le_mul_monicIrreducibleCount_add`,
  `Papers.arxiv_2608_18818.sub_two_mul_pow_div_two_le_mul_monicIrreducibleCount`,
  `Papers.arxiv_2608_18818.abs_monicIrreducibleCount_sub_pow_div_le`,
  `Papers.arxiv_2608_18818.exists_monic_irreducible_natDegree`,
  `Papers.arxiv_2608_18818.monicIrreducibleCount_pos`
- `Papers.arxiv_2608_18818.ratDivToLaurent`,
  `Papers.arxiv_2608_18818.ratDivToLaurent_mem_torus_of_mem_degreeLT`,
  `Papers.arxiv_2608_18818.polyDist_ratDivToLaurent_of_mem_degreeLT`,
  `Papers.arxiv_2608_18818.exists_poly_polyDist_sub_ratDiv_le`
- `Papers.arxiv_2608_18818.familyRank_monicFamily`,
  `Papers.arxiv_2608_18818.exists_compressed_monic_family`
- `Papers.arxiv_2608_18818.loneliness_ge_of_small_degree`,
  `Papers.arxiv_2608_18818.exists_card_threshold_loneliness_ge_of_deg_le_div_four`,
  `Papers.arxiv_2608_18818.exists_card_threshold_rank_ge_of_covering`
- `Papers.arxiv_2608_18818.AsymptoticProjectiveThreshold`,
  `Papers.arxiv_2608_18818.coveringMinCard_one`,
  `Papers.arxiv_2608_18818.minCoveringSize_one_eq_projectiveThreshold`,
  `Papers.arxiv_2608_18818.asymptoticProjectiveThreshold_one`

## Source correspondence

In `Lonely_Runners_Function_Fields_Xiyu_Hu_v6.tex`:

- Section 5.1: `ratDivToLaurent`, `exists_poly_polyDist_sub_ratDiv_le`.
- Section 5.2:
  `exists_monic_irreducible_natDegree`, `familyRank_monicFamily`, `exists_compressed_monic_family`.
- Section 5.3: `monicIrreducibleFinset`, `monicIrreducibleCount`,
  `sum_divisors_mul_monicIrreducibleCount`,
  `sub_two_mul_pow_div_two_le_mul_monicIrreducibleCount`, `loneliness_ge_of_small_degree`,
  `exists_card_threshold_loneliness_ge_of_deg_le_div_four`,
  `exists_card_threshold_rank_ge_of_covering`.
- Section 8.1:
  `AsymptoticProjectiveThreshold`, `coveringMinCard_one`,
  `minCoveringSize_one_eq_projectiveThreshold`, `asymptoticProjectiveThreshold_one`.

## Formalization Notes

None.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2608_18818

/-! ### Monic irreducible polynomial counts $I_m(q)$, Gauss identity, and existence -/

section MonicIrreducibleCount

/-- Finset of all monic irreducible polynomials in $F[T]$ of degree $m$. -/
noncomputable def monicIrreducibleFinset (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    Finset F[X] := by
  classical exact (standardMonicFamily F m).filter fun P ↦ Irreducible P ∧ P.natDegree = m

lemma monicIrreducibleFinset_def (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    monicIrreducibleFinset F m =
      by classical exact (standardMonicFamily F m).filter fun P ↦
        Irreducible P ∧ P.natDegree = m := by
  rfl

@[simp, grind =] theorem mem_monicIrreducibleFinset_iff {F : Type*} [Field F] [Fintype F]
    {m : ℕ} {P : F[X]} :
    P ∈ monicIrreducibleFinset F m ↔ P.Monic ∧ Irreducible P ∧ P.natDegree = m := by
  classical
  rw [monicIrreducibleFinset_def, Finset.mem_filter, mem_standardMonicFamily_iff]
  exact ⟨fun ⟨⟨hm, _⟩, hi, hd⟩ ↦ ⟨hm, hi, hd⟩, fun ⟨hm, hi, hd⟩ ↦ ⟨⟨hm, hd.le⟩, hi, hd⟩⟩

@[simp, grind =] theorem monicIrreducibleFinset_zero (F : Type*) [Field F] [Fintype F] :
    monicIrreducibleFinset F 0 = ∅ := by
  ext P
  simp only [mem_monicIrreducibleFinset_iff, Finset.notMem_empty, iff_false, not_and]
  intro _ hPi hdeg
  exact absurd hdeg hPi.natDegree_pos.ne'

/-- Number $I_m(q)$ of monic irreducible polynomials in $F[T]$ of degree $m$. -/
noncomputable def monicIrreducibleCount (F : Type*) [Field F] [Fintype F] (m : ℕ) : ℕ :=
  (monicIrreducibleFinset F m).card

lemma monicIrreducibleCount_def (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    monicIrreducibleCount F m = (monicIrreducibleFinset F m).card := by rfl

@[simp, grind =] theorem monicIrreducibleCount_zero (F : Type*) [Field F] [Fintype F] :
    monicIrreducibleCount F 0 = 0 := by
  rw [monicIrreducibleCount_def, monicIrreducibleFinset_zero, Finset.card_empty]

private lemma pairwiseDisjoint_monicIrreducibleFinset (F : Type*) [Field F] [Fintype F]
    (S : Set ℕ) : S.PairwiseDisjoint (monicIrreducibleFinset F) := by
  intro d₁ _ d₂ _ hne
  change Disjoint (monicIrreducibleFinset F d₁) (monicIrreducibleFinset F d₂)
  rw [Finset.disjoint_left]
  intro P h₁ h₂
  exact hne (((mem_monicIrreducibleFinset_iff.mp h₁).2.2).symm.trans
    (mem_monicIrreducibleFinset_iff.mp h₂).2.2)

/-- Gauss divisor-sum identity $\sum_{d \mid m} d \, I_d(q) = q^m$ for $m \ge 1$. -/
theorem sum_divisors_mul_monicIrreducibleCount {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors, d * monicIrreducibleCount F d = Fintype.card F ^ m := by
  classical
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  have hqm : 1 < q ^ m := Nat.one_lt_pow (by omega) hq
  let g : F[X] := Polynomial.X ^ (q ^ m) - Polynomial.X
  have hg0 : g ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hqm
  have hg_deg : g.natDegree = q ^ m := Polynomial.natDegree_X_pow_sub_X hqm
  let p := ringChar F
  have hp_dvd_q : p ∣ q := (CharP.cast_eq_zero_iff F p q).mp (Nat.cast_card_eq_zero F)
  have hp_dvd_qm : p ∣ q ^ m := dvd_pow hp_dvd_q (by omega)
  have hsq : Squarefree g := (galois_poly_separable p (q ^ m) hp_dvd_qm).squarefree
  have hnodup : (UniqueFactorizationMonoid.normalizedFactors g).Nodup :=
    (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hg0).mp hsq
  let S : Finset F[X] := (UniqueFactorizationMonoid.normalizedFactors g).toFinset
  have hS_val : S.val = UniqueFactorizationMonoid.normalizedFactors g :=
    Multiset.dedup_eq_self.mpr hnodup
  have hsum_deg : ∑ P ∈ S, P.natDegree = q ^ m := by
    change (S.val.map Polynomial.natDegree).sum = q ^ m
    rw [hS_val, Polynomial.sum_natDegree_normalizedFactors, hg_deg]
  have hS_eq : S = m.divisors.biUnion (monicIrreducibleFinset F) := by
    ext P
    rw [Finset.mem_biUnion, Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hg0]
    constructor
    · rintro ⟨hPi, hPm, hdvd⟩
      have hdvd_card : P ∣ Polynomial.X ^ (Nat.card F ^ m) - Polynomial.X := by
        rwa [Nat.card_eq_fintype_card]
      have hd_dvd : P.natDegree ∣ m :=
        hPi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr hdvd_card
      exact ⟨P.natDegree, Nat.mem_divisors.mpr ⟨hd_dvd, by omega⟩,
        mem_monicIrreducibleFinset_iff.mpr ⟨hPm, hPi, rfl⟩⟩
    · rintro ⟨d, hd_mem, hP_mem⟩
      obtain ⟨hPm, hPi, rfl⟩ := mem_monicIrreducibleFinset_iff.mp hP_mem
      have hd_dvd : P.natDegree ∣ m := (Nat.mem_divisors.mp hd_mem).1
      have hdvd_card : P ∣ Polynomial.X ^ (Nat.card F ^ m) - Polynomial.X :=
        hPi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp hd_dvd
      rw [Nat.card_eq_fintype_card] at hdvd_card
      exact ⟨hPi, hPm, hdvd_card⟩
  rw [← hsum_deg, hS_eq, Finset.sum_biUnion
    (pairwiseDisjoint_monicIrreducibleFinset F (m.divisors : Set ℕ))]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hconst : ∑ P ∈ monicIrreducibleFinset F d, P.natDegree =
      ∑ _P ∈ monicIrreducibleFinset F d, d :=
    Finset.sum_congr rfl fun P hP ↦ (mem_monicIrreducibleFinset_iff.mp hP).2.2
  rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm, monicIrreducibleCount_def]

/-- Upper bound $m \, I_m(q) \le q^m$ for all $m \ge 0$. -/
theorem mul_monicIrreducibleCount_le_pow (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    m * monicIrreducibleCount F m ≤ Fintype.card F ^ m := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · rw [← sum_divisors_mul_monicIrreducibleCount (Nat.one_le_iff_ne_zero.mpr hm0)]
    exact Finset.single_le_sum (f := fun d ↦ d * monicIrreducibleCount F d)
      (fun _ _ ↦ Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_rfl, hm0⟩)

/-- Natural lower-bound form $q^m \le m \, I_m(q) + \lfloor m / 2 \rfloor q^{\lfloor m / 2 \rfloor}$
for $m \ge 1$. -/
theorem pow_le_mul_monicIrreducibleCount_add {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hm : 1 ≤ m) :
    Fintype.card F ^ m ≤
      m * monicIrreducibleCount F m + (m / 2) * Fintype.card F ^ (m / 2) := by
  have hm_mem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  rw [← sum_divisors_mul_monicIrreducibleCount (F := F) hm,
    ← Finset.add_sum_erase _ _ hm_mem]
  refine Nat.add_le_add_left ?_ _
  have hsub : m.divisors.erase m ⊆ Finset.Icc 1 (m / 2) := by
    intro d hd
    obtain ⟨hd_ne, hd_div⟩ := Finset.mem_erase.mp hd
    obtain ⟨hd_dvd, _⟩ := Nat.mem_divisors.mp hd_div
    obtain ⟨c, rfl⟩ := hd_dvd
    have hd1 : 1 ≤ d := by
      rcases eq_or_ne d 0 with rfl | h0
      · simp at hm
      · omega
    have hc2 : 2 ≤ c := by
      rcases c with _ | _ | c
      · simp at hm
      · exact absurd (mul_one d).symm hd_ne
      · omega
    have h2d : 2 * d ≤ d * c := by nlinarith
    exact Finset.mem_Icc.mpr ⟨hd1, by omega⟩
  calc ∑ d ∈ m.divisors.erase m, d * monicIrreducibleCount F d
      ≤ ∑ d ∈ m.divisors.erase m, Fintype.card F ^ (m / 2) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        have hd_le : d ≤ m / 2 := (Finset.mem_Icc.mp (hsub hd)).2
        exact (mul_monicIrreducibleCount_le_pow F d).trans
          (Nat.pow_le_pow_right Fintype.card_pos hd_le)
    _ = (m.divisors.erase m).card * Fintype.card F ^ (m / 2) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (m / 2) * Fintype.card F ^ (m / 2) := by
        have hcard : (m.divisors.erase m).card ≤ m / 2 := by
          calc (m.divisors.erase m).card ≤ (Finset.Icc 1 (m / 2)).card :=
                Finset.card_le_card hsub
            _ = m / 2 := by simp
        exact Nat.mul_le_mul_right _ hcard

/-- Explicit real lower bound $q^m - 2 m q^{\lfloor m / 2 \rfloor} \le m \, I_m(q)$ for $m \ge 1$.
-/
theorem sub_two_mul_pow_div_two_le_mul_monicIrreducibleCount {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hm : 1 ≤ m) :
    (Fintype.card F : ℝ) ^ m - 2 * (m : ℝ) * (Fintype.card F : ℝ) ^ (m / 2) ≤
      (m : ℝ) * (monicIrreducibleCount F m : ℝ) := by
  have hnat : (Fintype.card F ^ m : ℝ) ≤
      (m : ℝ) * (monicIrreducibleCount F m : ℝ) +
        ((m / 2 : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ (m / 2) := by
    exact_mod_cast pow_le_mul_monicIrreducibleCount_add (F := F) hm
  have hm_div : ((m / 2 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
    have hle : m / 2 ≤ 2 * m := by omega
    exact_mod_cast hle
  have hpow_nonneg : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ (m / 2) := by positivity
  nlinarith

/-- Explicit error bound $|I_m(q) - q^m / m| \le q^{\lfloor m / 2 \rfloor}$ for $m \ge 1$. -/
theorem abs_monicIrreducibleCount_sub_pow_div_le {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (hm : 1 ≤ m) :
    |(monicIrreducibleCount F m : ℝ) - (Fintype.card F : ℝ) ^ m / (m : ℝ)| ≤
      (Fintype.card F : ℝ) ^ (m / 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hup_nat : (m : ℝ) * (monicIrreducibleCount F m : ℝ) ≤ (Fintype.card F : ℝ) ^ m := by
    exact_mod_cast mul_monicIrreducibleCount_le_pow F m
  have hlow_nat : (Fintype.card F : ℝ) ^ m ≤
      (m : ℝ) * (monicIrreducibleCount F m : ℝ) +
        ((m / 2 : ℕ) : ℝ) * (Fintype.card F : ℝ) ^ (m / 2) := by
    exact_mod_cast pow_le_mul_monicIrreducibleCount_add (F := F) hm
  have hm_div : ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Nat.div_le_self m 2
  have hpow_nonneg : (0 : ℝ) ≤ (Fintype.card F : ℝ) ^ (m / 2) := by positivity
  have hup : (monicIrreducibleCount F m : ℝ) ≤ (Fintype.card F : ℝ) ^ m / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos, mul_comm]; exact hup_nat
  have hlow : (Fintype.card F : ℝ) ^ m / (m : ℝ) - (Fintype.card F : ℝ) ^ (m / 2) ≤
      (monicIrreducibleCount F m : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hm_pos]
    nlinarith
  rw [abs_le]
  constructor <;> linarith

/-- Existence of a monic irreducible polynomial in $F[T]$ of every degree $m \ge 1$. -/
theorem exists_monic_irreducible_natDegree {F : Type*} [Field F] [Finite F] {m : ℕ}
    (hm : 1 ≤ m) :
    ∃ P : F[X], P.Monic ∧ Irreducible P ∧ P.natDegree = m :=
  TauCeti.exists_monic_irreducible_natDegree_eq F m hm

/-- Positivity $I_m(q) > 0$ for every finite field $F$ and every degree $m \ge 1$. -/
theorem monicIrreducibleCount_pos {F : Type*} [Field F] [Fintype F] {m : ℕ} (hm : 1 ≤ m) :
    0 < monicIrreducibleCount F m := by
  obtain ⟨P, hPm, hPi, hdeg⟩ := exists_monic_irreducible_natDegree (F := F) hm
  rw [monicIrreducibleCount_def, Finset.card_pos]
  exact ⟨P, mem_monicIrreducibleFinset_iff.mpr ⟨hPm, hPi, hdeg⟩⟩

end MonicIrreducibleCount

/-! ### Section 5.1: Rational approximation in $F((T^{-1}))$ -/

section RationalApprox

/-- Rational Laurent series $a / P \in F((T^{-1}))$ associated to $a, P \in F[T]$. -/
noncomputable def ratDivToLaurent (F : Type*) [Field F] (a P : F[X]) : LaurentSeries F :=
  polyToLaurent F a / polyToLaurent F P

lemma ratDivToLaurent_def (F : Type*) [Field F] (a P : F[X]) :
    ratDivToLaurent F a P = polyToLaurent F a / polyToLaurent F P := by rfl

@[simp, grind =] theorem ratDivToLaurent_zero_left (F : Type*) [Field F] (P : F[X]) :
    ratDivToLaurent F 0 P = 0 := by
  rw [ratDivToLaurent_def, map_zero, zero_div]

theorem ratDivToLaurent_add_left (F : Type*) [Field F] (a₁ a₂ P : F[X]) :
    ratDivToLaurent F (a₁ + a₂) P = ratDivToLaurent F a₁ P + ratDivToLaurent F a₂ P := by
  rw [ratDivToLaurent_def, ratDivToLaurent_def, ratDivToLaurent_def, map_add, add_div]

theorem ratDivToLaurent_sub_left (F : Type*) [Field F] (a₁ a₂ P : F[X]) :
    ratDivToLaurent F (a₁ - a₂) P = ratDivToLaurent F a₁ P - ratDivToLaurent F a₂ P := by
  rw [ratDivToLaurent_def, ratDivToLaurent_def, ratDivToLaurent_def, map_sub, sub_div]

theorem ratDivToLaurent_smul_left (F : Type*) [Field F] (c : F) (a P : F[X]) :
    ratDivToLaurent F (c • a) P = c • ratDivToLaurent F a P := by
  have hsmul : ∀ x : LaurentSeries F, c • x = HahnSeries.C c * x := fun x ↦ by
    ext n; simp [HahnSeries.C_apply]
  rw [ratDivToLaurent_def, ratDivToLaurent_def, Polynomial.smul_eq_C_mul, map_mul,
    polyToLaurent_C, hsmul, mul_div_assoc]

private lemma infDeg_polyToLaurent (F : Type*) [Field F] (p : F[X]) :
    LaurentSeries.infDeg (polyToLaurent F p) = p.natDegree := by
  rw [polyToLaurent_apply_eq, LaurentSeries.infDeg_toLaurentInf_poly]

private lemma polyToLaurent_ne_zero_iff (F : Type*) [Field F] {p : F[X]} :
    polyToLaurent F p ≠ 0 ↔ p ≠ 0 :=
  ⟨fun h hp ↦ h (hp ▸ map_zero _),
    fun hp h ↦ hp (polyToLaurent_injective F (h.trans (map_zero _).symm))⟩

/-- Whenever $P \neq 0$ and $\deg a < \deg P$, the rational series $a / P$ lies in $\mathbb{T}$. -/
theorem ratDivToLaurent_mem_torus_of_mem_degreeLT {F : Type*} [Field F] {a P : F[X]}
    (hP : P ≠ 0) (ha : a ∈ Polynomial.degreeLT F P.natDegree) :
    ratDivToLaurent F a P ∈ torus F := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [ratDivToLaurent_zero_left]; exact zero_mem_torus F
  · have ha_lt : a.natDegree < P.natDegree :=
      (Polynomial.natDegree_lt_iff_degree_lt ha0).mpr (Polynomial.mem_degreeLT.mp ha)
    have haL : polyToLaurent F a ≠ 0 := (polyToLaurent_ne_zero_iff F).mpr ha0
    have hPL : polyToLaurent F P ≠ 0 := (polyToLaurent_ne_zero_iff F).mpr hP
    have hdiv0 : ratDivToLaurent F a P ≠ 0 := by
      rw [ratDivToLaurent_def]; exact div_ne_zero haL hPL
    have hdeg_le : LaurentSeries.infDeg (ratDivToLaurent F a P) ≤ -1 := by
      rw [ratDivToLaurent_def, LaurentSeries.infDeg_div haL hPL, infDeg_polyToLaurent,
        infDeg_polyToLaurent]
      omega
    rw [mem_torus_iff]
    intro n hn
    exact (LaurentSeries.infDeg_le_iff_forall_coeff_eq_zero hdiv0).mp hdeg_le n (by omega)

/-- For nonzero $a, P \in F[T]$ with $\deg a < \deg P$, $\|a / P\| = q^{\deg a - \deg P}$. -/
theorem polyDist_ratDivToLaurent_of_mem_degreeLT {F : Type*} [Field F] [Fintype F] {a P : F[X]}
    (ha0 : a ≠ 0) (hP : P ≠ 0) (ha : a ∈ Polynomial.degreeLT F P.natDegree) :
    polyDist F (ratDivToLaurent F a P) =
      (Fintype.card F : ℝ) ^ ((a.natDegree : ℤ) - (P.natDegree : ℤ)) := by
  have htor : ratDivToLaurent F a P ∈ torus F :=
    ratDivToLaurent_mem_torus_of_mem_degreeLT hP ha
  have hq0 : (Fintype.card F : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos (α := F).ne'
  rw [polyDist_eq_infNorm_of_mem_torus F htor, ratDivToLaurent_def,
    LaurentSeries.infNorm_div hq0, infNorm_polyToLaurent F _ ha0,
    infNorm_polyToLaurent F _ hP, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hq0]

/-- Rational approximation on the torus: for a monic irreducible $P \in F[T]$ of degree $M$ and any
$\alpha \in \mathbb{T}$, there exists $a \in F[T]_{< M}$ with $\|\alpha - a / P\| \le q^{-M - 1}$.
-/
theorem exists_poly_polyDist_sub_ratDiv_le {F : Type*} [Field F] [Fintype F] {P : F[X]} {M : ℕ}
    (hPm : P.Monic) (hPi : Irreducible P) (hdeg : P.natDegree = M) {α : LaurentSeries F}
    (hα : α ∈ torus F) :
    ∃ a ∈ Polynomial.degreeLT F M,
      polyDist F (α - ratDivToLaurent F a P) ≤ (Fintype.card F : ℝ) ^ (-(M : ℤ) - 1) := by
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have _ : FiniteDimensional F (AdjoinRoot P) := hPm.finite_adjoinRoot
  let rep : AdjoinRoot P →ₗ[F] F[X] := AdjoinRoot.modByMonicHom hPm
  have hrep_degP : ∀ x : AdjoinRoot P, rep x ∈ Polynomial.degreeLT F P.natDegree := fun x ↦ by
    induction x using AdjoinRoot.induction_on with | ih p =>
    change p %ₘ P ∈ Polynomial.degreeLT F P.natDegree
    rw [Polynomial.mem_degreeLT, ← Polynomial.degree_eq_natDegree hPi.ne_zero]
    exact Polynomial.degree_modByMonic_lt p hPm
  let L : AdjoinRoot P →ₗ[F] (Fin M → F) :=
    { toFun := fun x ↦ LaurentSeries.infTailCoords F M (ratDivToLaurent F (rep x) P)
      map_add' := fun x₁ x₂ ↦ by rw [map_add, ratDivToLaurent_add_left, map_add]
      map_smul' := fun c x ↦ by
        rw [map_smul, ratDivToLaurent_smul_left, map_smul, RingHom.id_apply] }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx_ker
    by_contra hx_ne
    have hrep_ne : rep x ≠ 0 :=
      fun h0 ↦ hx_ne ((AdjoinRoot.mk_leftInverse hPm).injective (h0.trans (map_zero rep).symm))
    have hle : polyDist F (ratDivToLaurent F (rep x) P) ≤
        (Fintype.card F : ℝ) ^ (-(M : ℤ) - 1) := by
      rw [polyDist_def]
      exact (LaurentSeries.infTailCoords_eq_zero_iff hq1 M _).mp hx_ker
    rw [polyDist_ratDivToLaurent_of_mem_degreeLT hrep_ne hPi.ne_zero (hrep_degP x), hdeg] at hle
    have hexp : ((rep x).natDegree : ℤ) - (M : ℤ) ≤ -(M : ℤ) - 1 :=
      (zpow_le_zpow_iff_right₀ hq1).mp hle
    omega
  have hfinrank : Module.finrank F (AdjoinRoot P) = Module.finrank F (Fin M → F) := by
    rw [(AdjoinRoot.powerBasis hPi.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hdeg,
      Module.finrank_fin_fun]
  have hsurj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp hinj
  obtain ⟨x, hx_eq⟩ := hsurj (LaurentSeries.infTailCoords F M α)
  have hx_degM : rep x ∈ Polynomial.degreeLT F M := by rw [← hdeg]; exact hrep_degP x
  refine ⟨rep x, hx_degM, ?_⟩
  have ha_tor : ratDivToLaurent F (rep x) P ∈ torus F :=
    ratDivToLaurent_mem_torus_of_mem_degreeLT hPi.ne_zero (hrep_degP x)
  have hsub_tor : α - ratDivToLaurent F (rep x) P ∈ torus F := sub_mem_torus F hα ha_tor
  have htail : LaurentSeries.infTailCoords F M (α - ratDivToLaurent F (rep x) P) = 0 := by
    rw [map_sub]
    change LaurentSeries.infTailCoords F M α - L x = 0
    rw [hx_eq, sub_self]
  rw [polyDist_eq_infNorm_of_mem_torus F hsub_tor,
    ← (mem_torus_iff_infFracPart_eq_self F).mp hsub_tor]
  exact (LaurentSeries.infTailCoords_eq_zero_iff hq1 M _).mp htail

end RationalApprox

/-! ### Section 5.2: Degree reduction modulo an irreducible polynomial -/

section DegreeCompression

/-- Replacing every nonzero speed $f \in \mathcal{F}$ by `toMonic f` preserves linear rank. -/
theorem familyRank_monicFamily (F : Type*) [Field F] {cF : Finset F[X]}
    (hne : ∀ f ∈ cF, f ≠ 0) :
    familyRank F (monicFamily F cF) = familyRank F cF := by
  have hspan : Submodule.span F (monicFamily F cF : Set F[X]) =
      Submodule.span F (cF : Set F[X]) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · intro g hg
      obtain ⟨f, hf, rfl⟩ := mem_monicFamily_iff.mp (Finset.mem_coe.mp hg)
      rw [toMonic_def, ← Polynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr hf))
    · intro f hf
      have hf_mem : f ∈ cF := Finset.mem_coe.mp hf
      have hc0 : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hne f hf_mem)
      have hgm : toMonic f ∈ monicFamily F cF := mem_monicFamily_iff.mpr ⟨f, hf_mem, rfl⟩
      have heq : f.leadingCoeff • toMonic f = f := by
        rw [toMonic_def, Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul,
          mul_inv_cancel₀ hc0, Polynomial.C_1, one_mul]
      rw [← heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr hgm))
  rw [familyRank_def, familyRank_def, hspan]

private lemma finrank_iInf_ge {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {n : ℕ} (U : Fin n → Submodule K E) (c : ℕ)
    (hcodim : ∀ i, Module.finrank K E ≤ Module.finrank K (U i) + c) :
    Module.finrank K E ≤ Module.finrank K (⨅ i, U i : Submodule K E) + n * c := by
  induction n with
  | zero =>
    have htop : (⨅ i : Fin 0, U i : Submodule K E) = ⊤ := by simp
    rw [htop, finrank_top, zero_mul, add_zero]
  | succ n ih =>
    let A : Submodule K E := U 0
    let B : Submodule K E := ⨅ j : Fin n, U j.succ
    have hsplit : (⨅ i : Fin (n + 1), U i : Submodule K E) = A ⊓ B := by
      refine le_antisymm (le_inf (iInf_le U 0) (le_iInf fun j ↦ iInf_le U j.succ)) ?_
      refine le_iInf fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i
      · exact inf_le_left
      · exact inf_le_right.trans (iInf_le _ j)
    have hA : Module.finrank K E ≤ Module.finrank K A + c := hcodim 0
    have hB : Module.finrank K E ≤ Module.finrank K B + n * c :=
      ih (fun j ↦ U j.succ) (fun j ↦ hcodim j.succ)
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq A B
    have hsup : Module.finrank K (A ⊔ B : Submodule K E) ≤ Module.finrank K E :=
      Submodule.finrank_le _
    rw [hsplit, Nat.succ_mul]
    omega

private lemma natDegree_le_of_mem_span {F : Type*} [Field F] {cF : Finset F[X]} {D : ℕ}
    (hdeg : ∀ f ∈ cF, f.natDegree ≤ D) {w : F[X]}
    (hw : w ∈ Submodule.span F (cF : Set F[X])) : w.natDegree ≤ D := by
  refine Submodule.span_induction (fun p hp ↦ hdeg p (Finset.mem_coe.mp hp))
    (by simp) (fun p₁ p₂ _ _ h₁ h₂ ↦ ?_) (fun c p _ hp ↦ ?_) hw
  · exact (Polynomial.natDegree_add_le p₁ p₂).trans (max_le h₁ h₂)
  · exact (Polynomial.natDegree_smul_le c p).trans hp

private lemma familyRank_pos_of_covering {F : Type*} [Field F] [Fintype F] {k : ℕ} (hk : 1 ≤ k)
    {cF : Finset F[X]} (hne : ∀ f ∈ cF, f ≠ 0)
    (hcov : loneliness F cF < (Fintype.card F : ℝ) ^ (-(k : ℤ))) :
    1 ≤ familyRank F cF := by
  let D : ℕ := cF.sup Polynomial.natDegree
  have hdeg : ∀ f ∈ cF, f.natDegree ≤ D := fun f hf ↦ Finset.le_sup hf
  have hgt : Fintype.card F ^ k < cF.card := card_gt_pow_of_covering F hk hne hdeg hcov
  obtain ⟨f₀, hf₀⟩ : cF.Nonempty := Finset.card_pos.mp (by omega)
  let W := Submodule.span F (cF : Set F[X])
  have _ : FiniteDimensional F W := FiniteDimensional.span_of_finite F cF.finite_toSet
  have _ : Nontrivial W :=
    ⟨⟨0, W.zero_mem⟩, ⟨f₀, Submodule.subset_span (Finset.mem_coe.mpr hf₀)⟩,
      fun h ↦ hne f₀ hf₀ (congrArg Subtype.val h).symm⟩
  rw [familyRank_def]
  exact Module.finrank_pos

/-- Single degree-reduction step: if $h = \lfloor D / d \rfloor \ge k - 1$ with $k \ge 2$, then
$\mathcal{F}$ can be replaced by a monic covering family $\mathcal{F}_1$ of the same cardinality
and rank with $\max_{g \in \mathcal{F}_1} \deg g \le D - h$. -/
private lemma compression_step {F : Type*} [Field F] [Fintype F] {k : ℕ} (hk : 2 ≤ k)
    {cF : Finset F[X]} (hmon : ∀ f ∈ cF, f.Monic)
    (hcov : loneliness F cF < (Fintype.card F : ℝ) ^ (-(k : ℤ)))
    (hh_ge : k - 1 ≤ cF.sup Polynomial.natDegree / familyRank F cF) :
    ∃ cF₁ : Finset F[X], (∀ g ∈ cF₁, g.Monic) ∧ cF₁.card = cF.card ∧
      familyRank F cF₁ = familyRank F cF ∧
      loneliness F cF₁ < (Fintype.card F : ℝ) ^ (-(k : ℤ)) ∧
      cF₁.sup Polynomial.natDegree ≤
        cF.sup Polynomial.natDegree - cF.sup Polynomial.natDegree / familyRank F cF := by
  classical
  let D : ℕ := cF.sup Polynomial.natDegree
  let d : ℕ := familyRank F cF
  let h : ℕ := D / d
  have hne0 : ∀ f ∈ cF, f ≠ 0 := fun f hf ↦ (hmon f hf).ne_zero
  have hd_pos : 1 ≤ d := familyRank_pos_of_covering (by omega) hne0 hcov
  have hdh_le : d * h ≤ D := Nat.mul_div_le D d
  have hh_le_D : h ≤ D := by nlinarith
  let M : ℕ := D + 1
  let L : ℕ := M - h
  obtain ⟨P, hPm, hPi, hPdeg⟩ := exists_monic_irreducible_natDegree (F := F) (m := M) (by omega)
  have _ : Fact (Irreducible P) := ⟨hPi⟩
  have _ : FiniteDimensional F (AdjoinRoot P) := hPm.finite_adjoinRoot
  have hfinrank_E : Module.finrank F (AdjoinRoot P) = M :=
    (AdjoinRoot.powerBasis hPi.ne_zero).finrank.trans hPdeg
  let π : F[X] →ₗ[F] AdjoinRoot P := (AdjoinRoot.mkₐ (f := P)).toLinearMap
  have hπ_apply : ∀ p : F[X], π p = AdjoinRoot.mk P p := fun _ ↦ rfl
  have hmod_lt_M : ∀ p : F[X], p ∈ Polynomial.degreeLT F M → p %ₘ P = p := fun p hp ↦ by
    rw [Polynomial.modByMonic_eq_self_iff hPm, Polynomial.degree_eq_natDegree hPm.ne_zero, hPdeg]
    exact Polynomial.mem_degreeLT.mp hp
  let πL : Polynomial.degreeLT F L →ₗ[F] AdjoinRoot P := π.comp (Polynomial.degreeLT F L).subtype
  have hinj_πL : Function.Injective πL := by
    intro g₁ g₂ heq
    apply Subtype.ext
    have h₁ : g₁.1 ∈ Polynomial.degreeLT F M := Polynomial.degreeLT_mono (Nat.sub_le M h) g₁.2
    have h₂ : g₂.1 ∈ Polynomial.degreeLT F M := Polynomial.degreeLT_mono (Nat.sub_le M h) g₂.2
    have hm := congrArg (AdjoinRoot.modByMonicHom hPm) heq
    simpa only [πL, LinearMap.comp_apply, Submodule.coe_subtype, hπ_apply,
      AdjoinRoot.modByMonicHom_mk, hmod_lt_M g₁.1 h₁, hmod_lt_M g₂.1 h₂] using hm
  let VL : Submodule F (AdjoinRoot P) := LinearMap.range πL
  have hfinrank_VL : Module.finrank F VL = L := by
    rw [LinearMap.finrank_range_of_inj hinj_πL, finrank_degreeLT]
  have hmem_VL_iff : ∀ x : AdjoinRoot P,
      x ∈ VL ↔ AdjoinRoot.modByMonicHom hPm x ∈ Polynomial.degreeLT F L := by
    intro x
    constructor
    · rintro ⟨g, rfl⟩
      have hgM : g.1 ∈ Polynomial.degreeLT F M := Polynomial.degreeLT_mono (Nat.sub_le M h) g.2
      change AdjoinRoot.modByMonicHom hPm (AdjoinRoot.mk P g.1) ∈ Polynomial.degreeLT F L
      rw [AdjoinRoot.modByMonicHom_mk, hmod_lt_M g.1 hgM]
      exact g.2
    · intro hx
      exact ⟨⟨AdjoinRoot.modByMonicHom hPm x, hx⟩, AdjoinRoot.mk_leftInverse hPm x⟩
  let W : Submodule F F[X] := Submodule.span F (cF : Set F[X])
  have _ : FiniteDimensional F W := FiniteDimensional.span_of_finite F cF.finite_toSet
  have hW_deg : ∀ w ∈ W, w.natDegree ≤ D :=
    fun _ hw ↦ natDegree_le_of_mem_span (fun _ hf ↦ Finset.le_sup hf) hw
  have hW_mk_ne_zero : ∀ w ∈ W, w ≠ 0 → AdjoinRoot.mk P w ≠ 0 := by
    intro w hw hw0 hmk0
    have hdvd : P ∣ w := AdjoinRoot.mk_eq_zero.mp hmk0
    have hle : M ≤ w.natDegree := hPdeg.symm.trans_le (Polynomial.natDegree_le_of_dvd hdvd hw0)
    have hleD : w.natDegree ≤ D := hW_deg w hw
    change D + 1 ≤ w.natDegree at hle
    omega
  let b : Module.Basis (Fin d) F W := Module.finBasisOfFinrankEq F W (familyRank_def F cF).symm
  have hb_ne : ∀ i : Fin d, AdjoinRoot.mk P (b i).1 ≠ 0 := fun i ↦
    hW_mk_ne_zero (b i).1 (b i).2 (fun h0 ↦ b.ne_zero i (Subtype.ext h0))
  let uInvEquiv : Fin d → (AdjoinRoot P ≃ₗ[F] AdjoinRoot P) := fun i ↦
    { LinearMap.mulLeft F (AdjoinRoot.mk P (b i).1)⁻¹ with
      invFun := fun x ↦ AdjoinRoot.mk P (b i).1 * x
      left_inv := fun x ↦ by
        change AdjoinRoot.mk P (b i).1 * ((AdjoinRoot.mk P (b i).1)⁻¹ * x) = x
        rw [← mul_assoc, mul_inv_cancel₀ (hb_ne i), one_mul]
      right_inv := fun x ↦ by
        change (AdjoinRoot.mk P (b i).1)⁻¹ * (AdjoinRoot.mk P (b i).1 * x) = x
        rw [← mul_assoc, inv_mul_cancel₀ (hb_ne i), one_mul] }
  let U : Fin d → Submodule F (AdjoinRoot P) := fun i ↦ VL.map (uInvEquiv i).toLinearMap
  have hcodim : ∀ i : Fin d, Module.finrank F (AdjoinRoot P) ≤ Module.finrank F (U i) + h := by
    intro i
    rw [LinearEquiv.finrank_map_eq, hfinrank_VL, hfinrank_E]
    change D + 1 ≤ (D + 1 - h) + h
    omega
  have hiInf_ge : 1 ≤ Module.finrank F (⨅ i, U i : Submodule F (AdjoinRoot P)) := by
    have hbound := finrank_iInf_ge U h hcodim
    rw [hfinrank_E] at hbound
    change D + 1 ≤ _ + d * h at hbound
    omega
  have hiInf_ne_bot : (⨅ i, U i : Submodule F (AdjoinRoot P)) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hiInf_ge
    omega
  obtain ⟨lamBar, hlam_mem, hlam_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hiInf_ne_bot
  let lam : F[X] := AdjoinRoot.modByMonicHom hPm lamBar
  have hmk_lam : AdjoinRoot.mk P lam = lamBar := AdjoinRoot.mk_leftInverse hPm lamBar
  have hlam_basis : ∀ i : Fin d, lamBar * AdjoinRoot.mk P (b i).1 ∈ VL := by
    intro i
    have hi : lamBar ∈ U i := (Submodule.mem_iInf _).mp hlam_mem i
    obtain ⟨v, hv, hv_eq⟩ := Submodule.mem_map.mp hi
    have hmul : AdjoinRoot.mk P (b i).1 * lamBar = v := by
      rw [← hv_eq]
      change AdjoinRoot.mk P (b i).1 * ((AdjoinRoot.mk P (b i).1)⁻¹ * v) = v
      rw [← mul_assoc, mul_inv_cancel₀ (hb_ne i), one_mul]
    rw [mul_comm, hmul]
    exact hv
  let W_good : Submodule F W := VL.comap ((LinearMap.mulLeft F lamBar).comp (π.comp W.subtype))
  have hW_good_top : W_good = ⊤ := by
    rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hlam_basis i
  have hmod_degLT : ∀ w ∈ W, (lam * w) %ₘ P ∈ Polynomial.degreeLT F L := by
    intro w hw
    have hmem : (⟨w, hw⟩ : W) ∈ W_good := hW_good_top.symm ▸ Submodule.mem_top
    have hVL : AdjoinRoot.mk P (lam * w) ∈ VL := by
      rw [map_mul, hmk_lam]; exact hmem
    simpa only [AdjoinRoot.modByMonicHom_mk] using (hmem_VL_iff _).mp hVL
  let ψ : F[X] →ₗ[F] F[X] := (Polynomial.modByMonicHom P).comp (LinearMap.mulLeft F lam)
  let φ : W →ₗ[F] F[X] := ψ.comp W.subtype
  have hinj_φ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw_ker
    by_contra hw_ne
    have hw1_ne : w.1 ≠ 0 := fun h0 ↦ hw_ne (Subtype.ext h0)
    have hmod0 : (lam * w.1) %ₘ P = 0 := hw_ker
    have hmk0 : AdjoinRoot.mk P (lam * w.1) = 0 := by
      rw [← AdjoinRoot.mk_leftInverse hPm (AdjoinRoot.mk P (lam * w.1)),
        AdjoinRoot.modByMonicHom_mk, hmod0, map_zero]
    rw [map_mul, hmk_lam, mul_eq_zero] at hmk0
    rcases hmk0 with hlam0 | hw_mk0
    · exact hlam_ne hlam0
    · exact hW_mk_ne_zero w.1 w.2 hw1_ne hw_mk0
  have hψ_ne_zero : ∀ f ∈ cF, ψ f ≠ 0 := by
    intro f hf h0
    have hfW : (⟨f, Submodule.subset_span (Finset.mem_coe.mpr hf)⟩ : W) ≠ 0 :=
      fun heq ↦ hne0 f hf (congrArg Subtype.val heq)
    exact hfW (hinj_φ (h0.trans (map_zero φ).symm))
  have hψ_deg : ∀ f ∈ cF, (ψ f).natDegree ≤ D - h := by
    intro f hf
    have hfW : f ∈ W := Submodule.subset_span (Finset.mem_coe.mpr hf)
    have hdegL : ψ f ∈ Polynomial.degreeLT F L := hmod_degLT f hfW
    have hlt : (ψ f).natDegree < L :=
      (Polynomial.natDegree_lt_iff_degree_lt (hψ_ne_zero f hf)).mpr
        (Polynomial.mem_degreeLT.mp hdegL)
    change (ψ f).natDegree < D + 1 - h at hlt
    omega
  let S₀ : Finset F[X] := cF.image ψ
  let cF₁ : Finset F[X] := monicFamily F S₀
  have hcF₁_eq : cF₁ = cF.image (fun f ↦ toMonic (ψ f)) := by
    ext g; simp [cF₁, S₀, mem_monicFamily_iff]
  have hS₀_ne : ∀ g ∈ S₀, g ≠ 0 := by
    intro g hg
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
    exact hψ_ne_zero f hf
  have hcF₁_mon : ∀ g ∈ cF₁, g.Monic := by
    intro g hg
    obtain ⟨p, hp, rfl⟩ := mem_monicFamily_iff.mp hg
    exact monic_toMonic (hS₀_ne p hp)
  have hinjOn : Set.InjOn (fun f ↦ toMonic (ψ f)) (cF : Set F[X]) := by
    intro f₁ hf₁ f₂ hf₂ heq
    dsimp only at heq
    have hf₁' : f₁ ∈ cF := Finset.mem_coe.mp hf₁
    have hg₁0 : ψ f₁ ≠ 0 := hψ_ne_zero f₁ hf₁'
    have hc₁0 : (ψ f₁).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg₁0
    let c : F := (ψ f₁).leadingCoeff * (ψ f₂).leadingCoeff⁻¹
    have hψ_eq : ψ f₁ = ψ (c • f₂) := by
      rw [map_smul, Polynomial.smul_eq_C_mul]
      calc ψ f₁ = Polynomial.C (ψ f₁).leadingCoeff * toMonic (ψ f₁) := by
            rw [toMonic_def, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc₁0,
              Polynomial.C_1, one_mul]
        _ = Polynomial.C (ψ f₁).leadingCoeff * toMonic (ψ f₂) := by rw [heq]
        _ = Polynomial.C c * ψ f₂ := by
            rw [toMonic_def, ← mul_assoc, ← Polynomial.C_mul]
    have hf₁W : f₁ ∈ W := Submodule.subset_span hf₁
    have hf₂W : c • f₂ ∈ W := W.smul_mem c (Submodule.subset_span hf₂)
    have hsub_eq : (⟨f₁, hf₁W⟩ : W) = ⟨c • f₂, hf₂W⟩ := hinj_φ hψ_eq
    have hf_eq : f₁ = c • f₂ := congrArg Subtype.val hsub_eq
    have hlc := congrArg Polynomial.leadingCoeff hf_eq
    rw [(hmon f₁ hf₁').leadingCoeff, Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C, (hmon f₂ (Finset.mem_coe.mp hf₂)).leadingCoeff, mul_one] at hlc
    rw [hf_eq, ← hlc, one_smul]
  have hcF₁_card : cF₁.card = cF.card := by
    rw [hcF₁_eq, Finset.card_image_of_injOn hinjOn]
  have hcF₁_rank : familyRank F cF₁ = familyRank F cF := by
    rw [familyRank_monicFamily F hS₀_ne, familyRank_def]
    have hspan_S₀ : Submodule.span F (S₀ : Set F[X]) = LinearMap.range φ := by
      have hcoe : (S₀ : Set F[X]) = ψ '' (cF : Set F[X]) := Finset.coe_image
      rw [hcoe, ← Submodule.map_span]
      ext p
      simp only [Submodule.mem_map, LinearMap.mem_range, φ, LinearMap.comp_apply,
        Submodule.coe_subtype]
      exact ⟨fun ⟨w, hw, hpw⟩ ↦ ⟨⟨w, hw⟩, hpw⟩, fun ⟨w, hpw⟩ ↦ ⟨w.1, w.2, hpw⟩⟩
    rw [hspan_S₀, LinearMap.finrank_range_of_inj hinj_φ, ← familyRank_def]
  have hcF₁_sup : cF₁.sup Polynomial.natDegree ≤ D - h := by
    refine Finset.sup_le fun g hg ↦ ?_
    rw [hcF₁_eq] at hg
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
    rw [natDegree_toMonic]
    exact hψ_deg f hf
  have hcF₁_cov : loneliness F cF₁ < (Fintype.card F : ℝ) ^ (-(k : ℤ)) := by
    have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
    have hq0 : (Fintype.card F : ℝ) ≠ 0 := (zero_lt_one.trans hq1).ne'
    have hPL0 : polyToLaurent F P ≠ 0 := (polyToLaurent_ne_zero_iff F).mpr hPm.ne_zero
    rw [loneliness_lt_zpow_neg_iff]
    intro α' hα'
    obtain ⟨a, ha_deg, ha_approx⟩ := exists_poly_polyDist_sub_ratDiv_le hPm hPi hPdeg hα'
    have ha_degP : a ∈ Polynomial.degreeLT F P.natDegree := by rw [hPdeg]; exact ha_deg
    have ha_tor : ratDivToLaurent F a P ∈ torus F :=
      ratDivToLaurent_mem_torus_of_mem_degreeLT hPm.ne_zero ha_degP
    let β : LaurentSeries F := α' - ratDivToLaurent F a P
    have hβ_tor : β ∈ torus F := sub_mem_torus F hα' ha_tor
    have hβ_norm : LaurentSeries.infNorm (Fintype.card F : ℝ) β ≤
        (Fintype.card F : ℝ) ^ (-(M : ℤ) - 1) := by
      rw [← polyDist_eq_infNorm_of_mem_torus F hβ_tor]; exact ha_approx
    let w : LaurentSeries F := ratDivToLaurent F (a * lam) P
    let α : LaurentSeries F := LaurentSeries.infFracPart F w
    obtain ⟨f, hf, hf_lt⟩ := (loneliness_lt_zpow_neg_iff F cF k).mp hcov α
      (infFracPart_mem_torus F w)
    let g' : F[X] := toMonic (ψ f)
    have hg'_mem : g' ∈ cF₁ := by
      rw [hcF₁_eq]; exact Finset.mem_image.mpr ⟨f, hf, rfl⟩
    have hg'_ne : g' ≠ 0 := (hcF₁_mon g' hg'_mem).ne_zero
    have hg'_deg : g'.natDegree ≤ D - h := (natDegree_toMonic (ψ f)).trans_le (hψ_deg f hf)
    have hterm1 : polyDist F (β * polyToLaurent F g') < (Fintype.card F : ℝ) ^ (-(k : ℤ)) := by
      have hle_norm : polyDist F (β * polyToLaurent F g') ≤
          LaurentSeries.infNorm (Fintype.card F : ℝ) (β * polyToLaurent F g') := by
        rw [polyDist_def]
        simpa using LaurentSeries.infNorm_infFracPart_le_sub_toLaurentInf_poly hq1
          (β * polyToLaurent F g') 0
      have hprod_le : LaurentSeries.infNorm (Fintype.card F : ℝ) (β * polyToLaurent F g') ≤
          (Fintype.card F : ℝ) ^ (-(M : ℤ) - 1 + (g'.natDegree : ℤ)) := by
        rw [LaurentSeries.infNorm_mul hq0, infNorm_polyToLaurent F _ hg'_ne, zpow_add₀ hq0,
          zpow_natCast]
        exact mul_le_mul_of_nonneg_right hβ_norm (by positivity)
      have hexp_lt : (Fintype.card F : ℝ) ^ (-(M : ℤ) - 1 + (g'.natDegree : ℤ)) <
          (Fintype.card F : ℝ) ^ (-(k : ℤ)) := by
        refine (zpow_lt_zpow_iff_right₀ hq1).mpr ?_
        change -((D + 1 : ℕ) : ℤ) - 1 + (g'.natDegree : ℤ) < -(k : ℤ)
        change k - 1 ≤ h at hh_ge
        omega
      exact (hle_norm.trans hprod_le).trans_lt hexp_lt
    have hterm2 : polyDist F (ratDivToLaurent F a P * polyToLaurent F g') <
        (Fintype.card F : ℝ) ^ (-(k : ℤ)) := by
      have hgf0 : ψ f ≠ 0 := hψ_ne_zero f hf
      have hc_inv : (ψ f).leadingCoeff⁻¹ ≠ 0 :=
        inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hgf0)
      have h1 : polyDist F (ratDivToLaurent F a P * polyToLaurent F g') =
          polyDist F (ratDivToLaurent F a P * polyToLaurent F (ψ f)) := by
        change polyDist F (ratDivToLaurent F a P * polyToLaurent F (toMonic (ψ f))) = _
        rw [toMonic_def]
        exact polyDist_C_mul_of_ne_zero F hc_inv (ratDivToLaurent F a P) (ψ f)
      let Q₁ : F[X] := (lam * f) /ₘ P
      have hmod_eq : ψ f = lam * f - P * Q₁ := Polynomial.modByMonic_eq_sub_mul_div (lam * f) P
      have h2_alg : ratDivToLaurent F a P * polyToLaurent F (ψ f) =
          w * polyToLaurent F f - polyToLaurent F (a * Q₁) := by
        change (polyToLaurent F a / polyToLaurent F P) * polyToLaurent F (ψ f) =
          (polyToLaurent F (a * lam) / polyToLaurent F P) * polyToLaurent F f -
            polyToLaurent F (a * Q₁)
        rw [hmod_eq, map_sub, map_mul, map_mul, map_mul, map_mul]
        field_simp [hPL0]
      let Q₂ : F[X] := LaurentSeries.infPolyPart F w
      have hw_split : w = polyToLaurent F Q₂ + α := by
        have hsp := LaurentSeries.toLaurentInf_infPolyPart_add_infFracPart w
        rw [← polyToLaurent_apply_eq] at hsp
        exact hsp.symm
      have h3_alg : w * polyToLaurent F f =
          α * polyToLaurent F f + polyToLaurent F (Q₂ * f) := by
        rw [hw_split, add_mul, map_mul, add_comm]
      rw [h1, h2_alg, polyDist_sub_polyToLaurent, h3_alg, polyDist_add_polyToLaurent]
      exact hf_lt
    refine ⟨g', hg'_mem, ?_⟩
    have hsum : α' * polyToLaurent F g' =
        β * polyToLaurent F g' + ratDivToLaurent F a P * polyToLaurent F g' := by
      change α' * polyToLaurent F g' =
        (α' - ratDivToLaurent F a P) * polyToLaurent F g' +
          ratDivToLaurent F a P * polyToLaurent F g'
      ring
    rw [hsum]
    exact (polyDist_add_le_max F _ _).trans_lt (max_lt hterm1 hterm2)
  exact ⟨cF₁, hcF₁_mon, hcF₁_card, hcF₁_rank, hcF₁_cov, hcF₁_sup⟩

private lemma exists_compressed_monic_family_aux {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (hk : 2 ≤ k) :
    ∀ B : ℕ, ∀ {cF : Finset F[X]}, cF.sup Polynomial.natDegree ≤ B →
      (∀ f ∈ cF, f.Monic) →
      loneliness F cF < (Fintype.card F : ℝ) ^ (-(k : ℤ)) →
      ∃ cF' : Finset F[X], (∀ f' ∈ cF', f'.Monic) ∧ cF'.card = cF.card ∧
        familyRank F cF' = familyRank F cF ∧
        loneliness F cF' < (Fintype.card F : ℝ) ^ (-(k : ℤ)) ∧
        (∀ f' ∈ cF', f'.natDegree < (k - 1) * familyRank F cF) ∧
        cF'.sup Polynomial.natDegree < (k - 1) * familyRank F cF := by
  intro B
  induction B with
  | zero =>
    intro cF hB hmon hcov
    have hd_pos : 1 ≤ familyRank F cF :=
      familyRank_pos_of_covering (by omega) (fun f hf ↦ (hmon f hf).ne_zero) hcov
    have hkd_pos : 0 < (k - 1) * familyRank F cF := Nat.mul_pos (by omega) hd_pos
    have hsup0 : cF.sup Polynomial.natDegree = 0 := Nat.eq_zero_of_le_zero hB
    refine ⟨cF, hmon, rfl, rfl, hcov, fun f hf ↦ ?_, hsup0 ▸ hkd_pos⟩
    exact (Finset.le_sup hf).trans_lt (hsup0 ▸ hkd_pos)
  | succ B ih =>
    intro cF hB hmon hcov
    let D := cF.sup Polynomial.natDegree
    let d := familyRank F cF
    have hd_pos : 1 ≤ d :=
      familyRank_pos_of_covering (by omega) (fun f hf ↦ (hmon f hf).ne_zero) hcov
    by_cases hlt : D < (k - 1) * d
    · exact ⟨cF, hmon, rfl, rfl, hcov,
        fun f hf ↦ (Finset.le_sup (f := Polynomial.natDegree) hf).trans_lt hlt, hlt⟩
    · have hge : (k - 1) * d ≤ D := not_lt.mp hlt
      have hh_ge : k - 1 ≤ D / d := (Nat.le_div_iff_mul_le hd_pos).mpr hge
      obtain ⟨cF₁, hmon₁, hcard₁, hrank₁, hcov₁, hsup₁⟩ := compression_step hk hmon hcov hh_ge
      have hB₁ : cF₁.sup Polynomial.natDegree ≤ B := by
        change cF₁.sup Polynomial.natDegree ≤ D - D / d at hsup₁
        change D ≤ B + 1 at hB
        omega
      obtain ⟨cF', hmon', hcard', hrank', hcov', hdeg', hsup'⟩ := ih hB₁ hmon₁ hcov₁
      rw [hrank₁] at hrank' hdeg' hsup'
      exact ⟨cF', hmon', hcard'.trans hcard₁, hrank', hcov', hdeg', hsup'⟩

/-- Degree compression modulo monic irreducible polynomials: for $k \ge 2$ and any family
$\mathcal{F}$ of distinct monic polynomials with $\delta(\mathcal{F}) < q^{-k}$, there exists a
monic family $\mathcal{F}'$ of the same cardinality and linear rank $d = d(\mathcal{F})$ with
$\delta(\mathcal{F}') < q^{-k}$ and $\max_{f' \in \mathcal{F}'} \deg f' < (k - 1) d$. -/
theorem exists_compressed_monic_family {F : Type*} [Field F] [Fintype F] {k : ℕ} (hk : 2 ≤ k)
    {cF : Finset F[X]} (hmon : ∀ f ∈ cF, f.Monic)
    (hcov : loneliness F cF < (Fintype.card F : ℝ) ^ (-(k : ℤ))) :
    ∃ cF' : Finset F[X], (∀ f' ∈ cF', f'.Monic) ∧ cF'.card = cF.card ∧
      familyRank F cF' = familyRank F cF ∧
      loneliness F cF' < (Fintype.card F : ℝ) ^ (-(k : ℤ)) ∧
      (∀ f' ∈ cF', f'.natDegree < (k - 1) * familyRank F cF) ∧
      cF'.sup Polynomial.natDegree < (k - 1) * familyRank F cF :=
  exists_compressed_monic_family_aux hk (cF.sup Polynomial.natDegree) le_rfl hmon hcov

end DegreeCompression

/-! ### Section 5.3 & Section 8.1: Small-degree range, rank lower bound, and conjecture -/

section SmallDegreeAndRank

private lemma isCoprime_of_monic_irreducible_ne {F : Type*} [Field F] {P₁ P₂ : F[X]}
    (hPm₁ : P₁.Monic) (hPi₁ : Irreducible P₁) (hPm₂ : P₂.Monic) (hPi₂ : Irreducible P₂)
    (hne : P₁ ≠ P₂) : IsCoprime P₁ P₂ := by
  rw [hPi₁.coprime_iff_not_dvd]
  intro hdvd
  exact hne (Polynomial.eq_of_monic_of_associated hPm₁ hPm₂ (hPi₁.associated_of_dvd hPi₂ hdvd))

/-- Chow–Rimanić small-degree covering theorem: for $k > 1$ and any family $\mathcal{F}$ of nonzero
polynomials of degree at most $D$ with $|\mathcal{F}| < Q_k(q)$ and
$I_{k+1}(q) / (Q_k(q) - 1) > \lfloor D / (k + 1) \rfloor$, one has
$\delta(\mathcal{F}) \ge q^{-k}$. -/
theorem loneliness_ge_of_small_degree {F : Type*} [Field F] [Fintype F] {k D : ℕ} (hk : 1 < k)
    {cF : Finset F[X]} (hf0 : ∀ f ∈ cF, f ≠ 0) (hdeg : ∀ f ∈ cF, f.natDegree ≤ D)
    (hsmall : ((D / (k + 1) : ℕ) : ℝ) <
      (monicIrreducibleCount F (k + 1) : ℝ) /
        ((projectiveThreshold k (Fintype.card F) - 1 : ℕ) : ℝ))
    (hcard : cF.card < projectiveThreshold k (Fintype.card F)) :
    (Fintype.card F : ℝ) ^ (-(k : ℤ)) ≤ loneliness F cF := by
  classical
  let q := Fintype.card F
  change cF.card < projectiveThreshold k q at hcard
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq_real : (1 : ℝ) < (q : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hk1 : 1 ≤ k := hk.le
  have hQk_sub_pos : 0 < projectiveThreshold k q - 1 := by
    have hk_eq : k = (k - 1) + 1 := by omega
    rw [hk_eq, projectiveThreshold_sub_one]
    exact Nat.mul_pos (by omega) (projectiveThreshold_pos (k - 1) q)
  have hprod_lt : (projectiveThreshold k q - 1) * (D / (k + 1)) <
      monicIrreducibleCount F (k + 1) := by
    have hpos_real : (0 : ℝ) < ((projectiveThreshold k q - 1 : ℕ) : ℝ) := by
      exact_mod_cast hQk_sub_pos
    have hmul_real : ((projectiveThreshold k q - 1 : ℕ) : ℝ) * ((D / (k + 1) : ℕ) : ℝ) <
        (monicIrreducibleCount F (k + 1) : ℝ) := by
      rw [mul_comm, ← lt_div_iff₀ hpos_real]; exact hsmall
    exact_mod_cast hmul_real
  let I_set : Finset F[X] := monicIrreducibleFinset F (k + 1)
  let S_badP : F[X] → Finset F[X] := fun f ↦ I_set.filter fun P ↦ P ∣ f
  have hcard_badP : ∀ f ∈ cF, (S_badP f).card ≤ D / (k + 1) := by
    intro f hf
    have hcop : ((S_badP f : Set F[X])).Pairwise IsCoprime := by
      intro P₁ h₁ P₂ h₂ hne
      obtain ⟨hPm₁, hPi₁, _⟩ := mem_monicIrreducibleFinset_iff.mp
        (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).1
      obtain ⟨hPm₂, hPi₂, _⟩ := mem_monicIrreducibleFinset_iff.mp
        (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).1
      exact isCoprime_of_monic_irreducible_ne hPm₁ hPi₁ hPm₂ hPi₂ hne
    have hdvd_prod : (∏ P ∈ S_badP f, P) ∣ f :=
      Finset.prod_dvd_of_coprime hcop fun P hP ↦ (Finset.mem_filter.mp hP).2
    have hdeg_prod : (∏ P ∈ S_badP f, P).natDegree ≤ D :=
      (Polynomial.natDegree_le_of_dvd hdvd_prod (hf0 f hf)).trans (hdeg f hf)
    have hprod_eq : (∏ P ∈ S_badP f, P).natDegree = (S_badP f).card * (k + 1) := by
      rw [Polynomial.natDegree_prod _ _ fun P hP ↦
        (mem_monicIrreducibleFinset_iff.mp (Finset.mem_filter.mp hP).1).1.ne_zero]
      have hconst : ∑ P ∈ S_badP f, P.natDegree = ∑ _P ∈ S_badP f, (k + 1) :=
        Finset.sum_congr rfl fun P hP ↦
          (mem_monicIrreducibleFinset_iff.mp (Finset.mem_filter.mp hP).1).2.2
      rw [hconst, Finset.sum_const, smul_eq_mul]
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (hprod_eq ▸ hdeg_prod)
  have hbiU_lt : (cF.biUnion S_badP).card < I_set.card := by
    have hcF_le : cF.card ≤ projectiveThreshold k q - 1 := by omega
    calc (cF.biUnion S_badP).card ≤ ∑ f ∈ cF, (S_badP f).card := Finset.card_biUnion_le
      _ ≤ ∑ _f ∈ cF, (D / (k + 1)) := Finset.sum_le_sum hcard_badP
      _ = cF.card * (D / (k + 1)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (projectiveThreshold k q - 1) * (D / (k + 1)) := Nat.mul_le_mul_right _ hcF_le
      _ < I_set.card := hprod_lt
  obtain ⟨P, hP_mem, hP_not_mem⟩ : ∃ P ∈ I_set, P ∉ cF.biUnion S_badP := by
    by_contra! hall
    exact hbiU_lt.not_ge (Finset.card_le_card hall)
  obtain ⟨hPm, hPi, hPdeg⟩ := mem_monicIrreducibleFinset_iff.mp hP_mem
  have hP_ndvd : ∀ f ∈ cF, ¬ P ∣ f := by
    intro f hf hdvd
    exact hP_not_mem (Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_filter.mpr ⟨hP_mem, hdvd⟩⟩)
  let A_nz : Finset (Polynomial.degreeLT F (k + 1)) := Finset.univ.erase 0
  have hA_card : A_nz.card = (q - 1) * projectiveThreshold k q := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_degreeLT,
      mul_projectiveThreshold_eq k (by omega : 1 ≤ q)]
  have hrem_ne_zero : ∀ a ∈ A_nz, ∀ f ∈ cF, (a.1 * f) %ₘ P ≠ 0 := by
    intro a ha f hf h0
    have ha0 : a.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp ha).1 (Subtype.ext h)
    have hdvd : P ∣ a.1 * f := (Polynomial.modByMonic_eq_zero_iff_dvd hPm).mp h0
    rcases hPi.prime.dvd_or_dvd hdvd with hdvd_a | hdvd_f
    · have ha_lt : a.1.natDegree < k + 1 :=
        (Polynomial.natDegree_lt_iff_degree_lt ha0).mpr (Polynomial.mem_degreeLT.mp a.2)
      have hle : k + 1 ≤ a.1.natDegree :=
        hPdeg.symm.trans_le (Polynomial.natDegree_le_of_dvd hdvd_a ha0)
      omega
    · exact hP_ndvd f hf hdvd_f
  let Bad_a : F[X] → Finset (Polynomial.degreeLT F (k + 1)) :=
    fun f ↦ A_nz.filter fun a ↦ ((a.1 * f) %ₘ P).natDegree = 0
  have hcard_Bad_a : ∀ f ∈ cF, (Bad_a f).card ≤ q - 1 := by
    intro f hf
    let F_nz : Finset F := Finset.univ.erase 0
    have hF_nz_card : F_nz.card = q - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    rw [← hF_nz_card]
    refine Finset.card_le_card_of_injOn (fun a ↦ ((a.1 * f) %ₘ P).coeff 0) ?_ ?_
    · intro a ha
      obtain ⟨ha_mem, hdeg0⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
      have hr0 : (a.1 * f) %ₘ P ≠ 0 := hrem_ne_zero a ha_mem f hf
      have hc0 : ((a.1 * f) %ₘ P).coeff 0 ≠ 0 := by
        intro hc
        exact hr0 ((Polynomial.eq_C_of_natDegree_eq_zero hdeg0).trans (by rw [hc, map_zero]))
      exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hc0, Finset.mem_univ _⟩)
    · intro a₁ ha₁ a₂ ha₂ hc_eq
      dsimp only at hc_eq
      obtain ⟨_, hdeg₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha₁)
      obtain ⟨_, hdeg₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha₂)
      have hrem_eq : (a₁.1 * f) %ₘ P = (a₂.1 * f) %ₘ P := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg₁,
          Polynomial.eq_C_of_natDegree_eq_zero hdeg₂, hc_eq]
      have hsub_mod : ((a₁.1 - a₂.1) * f) %ₘ P = 0 := by
        rw [sub_mul, ← Polynomial.modByMonicHom_apply, map_sub,
          Polynomial.modByMonicHom_apply, Polynomial.modByMonicHom_apply, hrem_eq, sub_self]
      have hdvd : P ∣ (a₁.1 - a₂.1) * f :=
        (Polynomial.modByMonic_eq_zero_iff_dvd hPm).mp hsub_mod
      have hdvd_diff : P ∣ a₁.1 - a₂.1 :=
        (hPi.prime.dvd_or_dvd hdvd).resolve_right (hP_ndvd f hf)
      by_contra hne
      have hdiff0 : a₁.1 - a₂.1 ≠ 0 :=
        fun h0 ↦ hne (Subtype.ext (sub_eq_zero.mp h0))
      have hdiff_deg : a₁.1 - a₂.1 ∈ Polynomial.degreeLT F (k + 1) :=
        (Polynomial.degreeLT F (k + 1)).sub_mem a₁.2 a₂.2
      have hlt : (a₁.1 - a₂.1).natDegree < k + 1 :=
        (Polynomial.natDegree_lt_iff_degree_lt hdiff0).mpr (Polynomial.mem_degreeLT.mp hdiff_deg)
      have hle : k + 1 ≤ (a₁.1 - a₂.1).natDegree :=
        hPdeg.symm.trans_le (Polynomial.natDegree_le_of_dvd hdvd_diff hdiff0)
      omega
  have hbiU_a_lt : (cF.biUnion Bad_a).card < A_nz.card := by
    calc (cF.biUnion Bad_a).card ≤ ∑ f ∈ cF, (Bad_a f).card := Finset.card_biUnion_le
      _ ≤ ∑ _f ∈ cF, (q - 1) := Finset.sum_le_sum hcard_Bad_a
      _ = cF.card * (q - 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ < projectiveThreshold k q * (q - 1) :=
          Nat.mul_lt_mul_of_pos_right hcard (by omega)
      _ = A_nz.card := by rw [mul_comm, hA_card]
  obtain ⟨a, ha_mem, ha_not_bad⟩ : ∃ a ∈ A_nz, a ∉ cF.biUnion Bad_a := by
    by_contra! hall
    exact hbiU_a_lt.not_ge (Finset.card_le_card hall)
  have ha_degP : a.1 ∈ Polynomial.degreeLT F P.natDegree := by
    rw [hPdeg]; exact a.2
  rw [zpow_neg_le_loneliness_iff F cF hk1]
  refine ⟨ratDivToLaurent F a.1 P,
    ratDivToLaurent_mem_torus_of_mem_degreeLT hPm.ne_zero ha_degP, fun f hf ↦ ?_⟩
  let r : F[X] := (a.1 * f) %ₘ P
  let Q₀ : F[X] := (a.1 * f) /ₘ P
  have hr0 : r ≠ 0 := hrem_ne_zero a ha_mem f hf
  have hr_deg_ne0 : r.natDegree ≠ 0 := by
    intro h0
    exact ha_not_bad (Finset.mem_biUnion.mpr ⟨f, hf, Finset.mem_filter.mpr ⟨ha_mem, h0⟩⟩)
  have hr_degP : r ∈ Polynomial.degreeLT F P.natDegree := by
    rw [Polynomial.mem_degreeLT, ← Polynomial.degree_eq_natDegree hPm.ne_zero]
    exact Polynomial.degree_modByMonic_lt (a.1 * f) hPm
  have hPL0 : polyToLaurent F P ≠ 0 := (polyToLaurent_ne_zero_iff F).mpr hPm.ne_zero
  have halg : ratDivToLaurent F a.1 P * polyToLaurent F f =
      ratDivToLaurent F r P + polyToLaurent F Q₀ := by
    have hdiv : a.1 * f = r + P * Q₀ := by
      have hm := Polynomial.modByMonic_eq_sub_mul_div (a.1 * f) P
      change r = a.1 * f - P * Q₀ at hm
      rw [hm, sub_add_cancel]
    rw [ratDivToLaurent_def, ratDivToLaurent_def]
    have hmap := congrArg (polyToLaurent F) hdiv
    rw [map_mul, map_add, map_mul] at hmap
    field_simp [hPL0]
    linear_combination hmap
  rw [halg, polyDist_add_polyToLaurent,
    polyDist_ratDivToLaurent_of_mem_degreeLT hr0 hPm.ne_zero hr_degP, hPdeg]
  exact (zpow_le_zpow_iff_right₀ hq_real).mpr (by omega)

/-- Uniform small-degree corollary: for every fixed $k \ge 2$ and all sufficiently large $q$, any
family $\mathcal{F}$ of nonzero polynomials of degree at most $q / 4$ with $|\mathcal{F}| < Q_k(q)$
satisfies $\delta(\mathcal{F}) \ge q^{-k}$. -/
theorem exists_card_threshold_loneliness_ge_of_deg_le_div_four {k : ℕ} (hk : 2 ≤ k) :
    ∃ q₁ : ℕ, ∀ {F : Type*} [Field F] [Fintype F], q₁ ≤ Fintype.card F →
      ∀ {cF : Finset F[X]}, (∀ f ∈ cF, f ≠ 0) →
        (∀ f ∈ cF, (f.natDegree : ℝ) ≤ (Fintype.card F : ℝ) / 4) →
        cF.card < projectiveThreshold k (Fintype.card F) →
        (Fintype.card F : ℝ) ^ (-(k : ℤ)) ≤ loneliness F cF := by
  refine ⟨4 * (k + 1), fun {F} _ _ hq₁ {cF} hf0 hdeg_real hcard ↦ ?_⟩
  let q : ℕ := Fintype.card F
  let D : ℕ := q / 4
  have hq12 : 12 ≤ q := by change 4 * (k + 1) ≤ q at hq₁; omega
  have hdeg : ∀ f ∈ cF, f.natDegree ≤ D := by
    intro f hf
    have h4 : 4 * f.natDegree ≤ q := by
      have hr : (4 : ℝ) * (f.natDegree : ℝ) ≤ (q : ℝ) := by linarith [hdeg_real f hf]
      exact_mod_cast hr
    omega
  refine loneliness_ge_of_small_degree (D := D) (by omega : 1 < k) hf0 hdeg ?_ hcard
  have hQk_sub_pos : (0 : ℝ) < ((projectiveThreshold k q - 1 : ℕ) : ℝ) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    have hpos : 0 < projectiveThreshold k q - 1 := by
      rw [hk_eq, projectiveThreshold_sub_one]
      exact Nat.mul_pos (by omega) (projectiveThreshold_pos (k - 1) q)
    exact_mod_cast hpos
  rw [lt_div_iff₀ hQk_sub_pos]
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hq_sub1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (12 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq12
    linarith
  have h_irr : (q : ℝ) ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * (q : ℝ) ^ (k - 1) ≤
      ((k + 1 : ℕ) : ℝ) * (monicIrreducibleCount F (k + 1) : ℝ) := by
    have hnat := pow_le_mul_monicIrreducibleCount_add (F := F) (m := k + 1) (by omega)
    have hhalf_le : (k + 1) / 2 ≤ k - 1 := by omega
    have hpow_le : q ^ ((k + 1) / 2) ≤ q ^ (k - 1) :=
      Nat.pow_le_pow_right (by omega) hhalf_le
    have hdiv_le : (k + 1) / 2 ≤ k + 1 := Nat.div_le_self (k + 1) 2
    have hnat' : q ^ (k + 1) ≤ (k + 1) * monicIrreducibleCount F (k + 1) +
        (k + 1) * q ^ (k - 1) :=
      hnat.trans (Nat.add_le_add_left (Nat.mul_le_mul hdiv_le hpow_le) _)
    have hcast : (q : ℝ) ^ (k + 1) ≤ ((k + 1 : ℕ) : ℝ) * (monicIrreducibleCount F (k + 1) : ℝ) +
        ((k + 1 : ℕ) : ℝ) * (q : ℝ) ^ (k - 1) := by exact_mod_cast hnat'
    linarith
  have h_Qk : ((projectiveThreshold k q - 1 : ℕ) : ℝ) * ((q : ℝ) - 1) < (q : ℝ) ^ (k + 1) := by
    have hle : ((projectiveThreshold k q - 1 : ℕ) : ℝ) ≤ (projectiveThreshold k q : ℝ) := by
      exact_mod_cast Nat.sub_le (projectiveThreshold k q) 1
    calc ((projectiveThreshold k q - 1 : ℕ) : ℝ) * ((q : ℝ) - 1)
        ≤ (projectiveThreshold k q : ℝ) * ((q : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right hle hq_sub1_pos.le
      _ = (q : ℝ) ^ (k + 1) - 1 := by
          rw [projectiveThreshold_cast_real k (by omega : 2 ≤ q), div_mul_cancel₀ _ hq_sub1_pos.ne']
      _ < (q : ℝ) ^ (k + 1) := by linarith
  have h_D : ((k + 1 : ℕ) : ℝ) * ((D / (k + 1) : ℕ) : ℝ) ≤ (q : ℝ) / 4 := by
    have hnat1 : (k + 1) * (D / (k + 1)) ≤ D := Nat.mul_div_le D (k + 1)
    have hnat2 : 4 * D ≤ q := Nat.mul_div_le q 4
    have hc1 : ((k + 1 : ℕ) : ℝ) * ((D / (k + 1) : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hnat1
    have hc2 : (4 : ℝ) * (D : ℝ) ≤ (q : ℝ) := by exact_mod_cast hnat2
    linarith
  have hq_ge4k : 4 * ((k + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq₁
  have hq_ge12 : (12 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq12
  have hpow_split : (q : ℝ) ^ (k + 1) = (q : ℝ) ^ (k - 1) * (q : ℝ) ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have hpow_km1_pos : (0 : ℝ) < (q : ℝ) ^ (k - 1) := by positivity
  have h_lhs : (((D / (k + 1) : ℕ) : ℝ) * ((projectiveThreshold k q - 1 : ℕ) : ℝ)) *
      (((k + 1 : ℕ) : ℝ) * ((q : ℝ) - 1)) < ((q : ℝ) / 4) * (q : ℝ) ^ (k + 1) := by
    have h1 : (((D / (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
        (((projectiveThreshold k q - 1 : ℕ) : ℝ) * ((q : ℝ) - 1)) ≤
        ((q : ℝ) / 4) * (((projectiveThreshold k q - 1 : ℕ) : ℝ) * ((q : ℝ) - 1)) := by
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hQk_sub_pos.le hq_sub1_pos.le)
      linarith
    have h2 : ((q : ℝ) / 4) * (((projectiveThreshold k q - 1 : ℕ) : ℝ) * ((q : ℝ) - 1)) <
        ((q : ℝ) / 4) * (q : ℝ) ^ (k + 1) :=
      mul_lt_mul_of_pos_left h_Qk (by linarith)
    linarith
  have h_rhs : ((q : ℝ) / 4) * (q : ℝ) ^ (k + 1) ≤
      (monicIrreducibleCount F (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) * ((q : ℝ) - 1)) := by
    have hquad : ((q : ℝ) / 4) * (q : ℝ) ^ 2 ≤
        ((q : ℝ) ^ 2 - ((k + 1 : ℕ) : ℝ)) * ((q : ℝ) - 1) := by
      nlinarith
    calc ((q : ℝ) / 4) * (q : ℝ) ^ (k + 1)
        = (q : ℝ) ^ (k - 1) * (((q : ℝ) / 4) * (q : ℝ) ^ 2) := by rw [hpow_split]; ring
      _ ≤ (q : ℝ) ^ (k - 1) * (((q : ℝ) ^ 2 - ((k + 1 : ℕ) : ℝ)) * ((q : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hquad hpow_km1_pos.le
      _ = ((q : ℝ) ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * (q : ℝ) ^ (k - 1)) * ((q : ℝ) - 1) := by
          rw [hpow_split]; ring
      _ ≤ (((k + 1 : ℕ) : ℝ) * (monicIrreducibleCount F (k + 1) : ℝ)) * ((q : ℝ) - 1) :=
          mul_le_mul_of_nonneg_right h_irr hq_sub1_pos.le
      _ = (monicIrreducibleCount F (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) * ((q : ℝ) - 1)) := by ring
  exact lt_of_mul_lt_mul_right (h_lhs.trans_le h_rhs) (mul_nonneg hk1_pos.le hq_sub1_pos.le)

/-- Linear-rank lower bound for sub-projective covering families: for every fixed $k \ge 2$ and all
sufficiently large $q$, any family $\mathcal{F}$ of nonzero polynomials with
$|\mathcal{F}| < Q_k(q)$ and $\delta(\mathcal{F}) < q^{-k}$ satisfies
$d(\mathcal{F}) \ge q / (4 (k - 1))$. -/
theorem exists_card_threshold_rank_ge_of_covering {k : ℕ} (hk : 2 ≤ k) :
    ∃ q₁ : ℕ, ∀ {F : Type*} [Field F] [Fintype F], q₁ ≤ Fintype.card F →
      ∀ {cF : Finset F[X]}, (∀ f ∈ cF, f ≠ 0) →
        cF.card < projectiveThreshold k (Fintype.card F) →
        loneliness F cF < (Fintype.card F : ℝ) ^ (-(k : ℤ)) →
        (Fintype.card F : ℝ) / (4 * ((k : ℝ) - 1)) ≤ (familyRank F cF : ℝ) := by
  obtain ⟨q₁, hq₁⟩ := exists_card_threshold_loneliness_ge_of_deg_le_div_four hk
  refine ⟨q₁, fun {F} _ _ hcard_F {cF} hf0 hcard hcov ↦ ?_⟩
  let cF_m : Finset F[X] := monicFamily F cF
  have hmon_m : ∀ g ∈ cF_m, g.Monic := by
    intro g hg
    obtain ⟨f, hf, rfl⟩ := mem_monicFamily_iff.mp hg
    exact monic_toMonic (hf0 f hf)
  have hcov_m : loneliness F cF_m < (Fintype.card F : ℝ) ^ (-(k : ℤ)) := by
    rwa [loneliness_monicFamily F hf0]
  have hrank_m : familyRank F cF_m = familyRank F cF := familyRank_monicFamily F hf0
  obtain ⟨cF', hmon', hcard', _, hcov', hdeg', _⟩ :=
    exists_compressed_monic_family hk hmon_m hcov_m
  by_contra! hlt
  have hk_sub_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hdeg_div4 : ∀ f' ∈ cF', (f'.natDegree : ℝ) ≤ (Fintype.card F : ℝ) / 4 := by
    intro f' hf'
    have hnat_lt : f'.natDegree < (k - 1) * familyRank F cF := by
      rw [← hrank_m]; exact hdeg' f' hf'
    have hcast_le : (f'.natDegree : ℝ) ≤ ((k : ℝ) - 1) * (familyRank F cF : ℝ) := by
      have hle : (f'.natDegree : ℝ) ≤ (((k - 1) * familyRank F cF : ℕ) : ℝ) := by
        exact_mod_cast hnat_lt.le
      simpa [Nat.cast_sub (by omega : 1 ≤ k)] using hle
    have hprod_lt : ((k : ℝ) - 1) * (familyRank F cF : ℝ) < (Fintype.card F : ℝ) / 4 := by
      have h4pos : (0 : ℝ) < 4 * ((k : ℝ) - 1) := by positivity
      have hm := (lt_div_iff₀ h4pos).mp hlt
      linarith
    linarith
  have hcard_cF' : cF'.card < projectiveThreshold k (Fintype.card F) :=
    (hcard'.trans_le (card_monicFamily_le cF)).trans_lt hcard
  have hge := hq₁ hcard_F (fun f' hf' ↦ (hmon' f' hf').ne_zero) hdeg_div4 hcard_cF'
  exact hcov'.not_ge hge

/-- Corrected large-field projective threshold conjecture: for every $k \ge 1$, there exists
$q_0(k)$ such that $C_k(q) = Q_k(q)$ for every prime power $q \ge q_0(k)$. -/
def AsymptoticProjectiveThreshold : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ∃ q₀ : ℕ, ∀ q : ℕ, IsPrimePow q → q₀ ≤ q → minCoveringSize k q = projectiveThreshold k q

lemma AsymptoticProjectiveThreshold_def :
    AsymptoticProjectiveThreshold =
      (∀ k : ℕ, 1 ≤ k → ∃ q₀ : ℕ, ∀ q : ℕ, IsPrimePow q → q₀ ≤ q →
        minCoveringSize k q = projectiveThreshold k q) := by
  rfl

theorem asymptoticProjectiveThreshold_iff :
    AsymptoticProjectiveThreshold ↔
      ∀ k : ℕ, 1 ≤ k → ∃ q₀ : ℕ, ∀ q : ℕ, IsPrimePow q → q₀ ≤ q →
        minCoveringSize k q = projectiveThreshold k q := by
  rfl

/-- Unconditional exact value $C_1(F) = |F| + 1 = Q_1(|F|)$ at $k = 1$. -/
theorem coveringMinCard_one (F : Type*) [Field F] [Fintype F] :
    coveringMinCard F 1 = Fintype.card F + 1 := by
  obtain ⟨hlow, hhigh⟩ := coveringMinCard_bounds F (le_rfl : 1 ≤ 1)
  rw [pow_one] at hlow
  have hQ1 : projectiveThreshold 1 (Fintype.card F) = Fintype.card F + 1 := by
    rw [projectiveThreshold_succ, projectiveThreshold_zero, pow_one, add_comm]
  omega

/-- Unconditional exact equality $C_1(q) = Q_1(q)$ at $k = 1$ for every prime power $q$. -/
theorem minCoveringSize_one_eq_projectiveThreshold {q : ℕ} (hq : IsPrimePow q) :
    minCoveringSize 1 q = projectiveThreshold 1 q := by
  obtain ⟨hlow, hhigh⟩ := minCoveringSize_bounds (le_rfl : 1 ≤ 1) hq
  rw [pow_one] at hlow
  have hQ1 : projectiveThreshold 1 q = q + 1 := by
    rw [projectiveThreshold_succ, projectiveThreshold_zero, pow_one, add_comm]
  omega

/-- Unconditional $k = 1$ case of `AsymptoticProjectiveThreshold` (with threshold $q_0 = 0$). -/
theorem asymptoticProjectiveThreshold_one :
    ∃ q₀ : ℕ, ∀ q : ℕ, IsPrimePow q → q₀ ≤ q → minCoveringSize 1 q = projectiveThreshold 1 q :=
  ⟨0, fun _ hq _ ↦ minCoveringSize_one_eq_projectiveThreshold hq⟩

end SmallDegreeAndRank

end Papers.arxiv_2608_18818
