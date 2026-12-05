module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Han Wang, "Sparse Polynomial-Weighted
   Expansions", arXiv:2606.24972 (v4), https://arxiv.org/abs/2606.24972. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24972.Defs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Tail Normalization, Arithmetic-Progression Series, and Asymptotic Density Bridges

This module formalizes the integral and sign normalization of rational polynomial weights,
eventual positivity on natural-number tails, finite-deletion rationality and coprime-to-$b$
denominator divisibility, rationality and lower asymptotic density of the motivating arithmetic
progression support $S = q\mathbb{N}$, and the asymptotic density, enumeration-limsup, and
subpower gap bridges used in `arXiv:2606.24972v4` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_24972.normalizedWeight`, `Papers.arxiv_2606_24972.tailPosCutoff`:
  the integer-coefficient positive-leading multiple $\pm A_p p$ and an explicit natural-number
  threshold above which $w(n) \ge 1$.
- `Papers.arxiv_2606_24972.newtonCoeff_normalizedWeight_top_pos`,
  `Papers.arxiv_2606_24972.one_le_eval_normalizedWeight_of_tailPosCutoff_lt`:
  integrality and strict positivity of the top Newton coordinate $\omega_d \ge 1$, together with
  tail positivity $w(n) \ge 1$ for $n > N_0$.
- `Papers.arxiv_2606_24972.exists_rat_weightedSeries_diff_Iic`,
  `Papers.arxiv_2606_24972.exists_rat_weightedSeries_tailPosCutoff`:
  rationality of the normalized tail series after deleting $[0, N_0]$ and divisibility of the
  coprime-to-$b$ part of its reduced denominator by that of $A_p \eta$.
- `Papers.arxiv_2606_24972.progSupport`,
  `Papers.arxiv_2606_24972.weightedSeries_progSupport_mem_rat`,
  `Papers.arxiv_2606_24972.lowerAsymptoticDensity_progSupport`:
  rationality of $\Phi_{b,p}(q\mathbb{N})$ and lower asymptotic density
  $\underline{d}(q\mathbb{N}) = 1/q$.
- `Papers.arxiv_2606_24972.pos_lowerAsymptoticDensity_of_dyadic_windows`,
  `Papers.arxiv_2606_24972.lowerAsymptoticDensity_eq_zero_iff_limsup_enum_div_top`,
  `Papers.arxiv_2606_24972.lowerAsymptoticDensity_eq_zero_iff_limsup_enum_div_nat_top`,
  `Papers.arxiv_2606_24972.eventually_supportGap_le_rpow`,
  `Papers.arxiv_2606_24972.tendsto_log_supportGap_div_log_supportEnum`:
  dyadic-window lower density, zero-density equivalence with $\limsup a_j / j = \infty$, and
  subpower gap consequences $a_{j+1} - a_j \le a_j^\varepsilon$ and $a_{j+1} - a_j = a_j^{o(1)}$.

## Source correspondence

- `EP260_v5.tex`, lines 185–255 (`arXiv:2606.24972v4`).
-/

public section

namespace Papers.arxiv_2606_24972

open Polynomial
open scoped symmDiff

/-! ### Integral and sign normalization of the weight polynomial -/

private def leadingSign (p : ℚ[X]) : ℚ :=
  if 0 < p.leadingCoeff then 1 else -1

private lemma leadingSign_eq_one_or_neg_one (p : ℚ[X]) :
    leadingSign p = 1 ∨ leadingSign p = -1 := by
  by_cases h : 0 < p.leadingCoeff <;> simp [leadingSign, h]

private lemma leadingSign_ne_zero (p : ℚ[X]) : leadingSign p ≠ 0 := by
  rcases leadingSign_eq_one_or_neg_one p with h | h <;> simp [h]

private lemma normScalar_ne_zero (p : ℚ[X]) :
    leadingSign p * (leastIntMultiplier p : ℚ) ≠ 0 :=
  mul_ne_zero (leadingSign_ne_zero p)
    (by exact_mod_cast (Nat.pos_iff_ne_zero.mp (leastIntMultiplier_pos p)))

/-- The integer-coefficient polynomial $w = \pm A_p p$ obtained by clearing denominators of
$p \in \mathbb{Q}[X]$ via $A_p$ and choosing the sign so that the leading coefficient is positive
whenever $p \ne 0$. -/
noncomputable def normalizedWeight (p : ℚ[X]) : ℚ[X] :=
  ((if 0 < p.leadingCoeff then (1 : ℚ) else (-1 : ℚ)) * (leastIntMultiplier p : ℚ)) • p

/-- Unfolding identity for `normalizedWeight`. -/
theorem normalizedWeight_def (p : ℚ[X]) :
    normalizedWeight p =
      ((if 0 < p.leadingCoeff then (1 : ℚ) else (-1 : ℚ)) * (leastIntMultiplier p : ℚ)) • p := by
  rfl

private lemma normalizedWeight_eq_smul (p : ℚ[X]) :
    normalizedWeight p = (leadingSign p * (leastIntMultiplier p : ℚ)) • p := by
  rfl

/-- `normalizedWeight p` is nonzero whenever $p \ne 0$. -/
theorem normalizedWeight_ne_zero {p : ℚ[X]} (hp : p ≠ 0) : normalizedWeight p ≠ 0 := by
  rw [normalizedWeight_eq_smul]
  exact smul_ne_zero (normScalar_ne_zero p) hp

/-- Normalization preserves `natDegree`. -/
@[simp]
theorem natDegree_normalizedWeight (p : ℚ[X]) :
    (normalizedWeight p).natDegree = p.natDegree := by
  rw [normalizedWeight_eq_smul, Polynomial.smul_eq_C_mul]
  exact Polynomial.natDegree_C_mul (normScalar_ne_zero p)

/-- `normalizedWeight p` arises by mapping an integer polynomial $q \in \mathbb{Z}[X]$ to
$\mathbb{Q}[X]$. -/
theorem exists_intPoly_normalizedWeight (p : ℚ[X]) :
    ∃ q : ℤ[X], q.map (Int.castRingHom ℚ) = normalizedWeight p := by
  rcases exists_intPoly_eq_leastIntMultiplier_smul p with ⟨q₀, hq₀⟩
  by_cases hpos : 0 < p.leadingCoeff
  · exact ⟨q₀, by simp [normalizedWeight_def, hpos, hq₀]⟩
  · exact ⟨-q₀, by simp [normalizedWeight_def, hpos, hq₀]⟩

/-- For every nonzero $p \in \mathbb{Q}[X]$, `normalizedWeight p` has strictly positive leading
coefficient. -/
theorem leadingCoeff_normalizedWeight_pos {p : ℚ[X]} (hp : p ≠ 0) :
    0 < (normalizedWeight p).leadingCoeff := by
  rw [normalizedWeight_def, Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C]
  have hA : (0 : ℚ) < (leastIntMultiplier p : ℚ) := by exact_mod_cast leastIntMultiplier_pos p
  by_cases hpos : 0 < p.leadingCoeff
  · simp only [hpos, ↓reduceIte, one_mul]
    exact mul_pos hA hpos
  · simp only [hpos, ↓reduceIte, neg_mul, one_mul]
    have hlt : p.leadingCoeff < 0 :=
      lt_of_le_of_ne (not_lt.mp hpos) (Polynomial.leadingCoeff_ne_zero.mpr hp)
    exact neg_pos.mpr (mul_neg_of_pos_of_neg hA hlt)

/-- Since `normalizedWeight p` has integer coefficients, its positive leading coefficient is at
least $1$ whenever $p \ne 0$. -/
theorem one_le_leadingCoeff_normalizedWeight {p : ℚ[X]} (hp : p ≠ 0) :
    1 ≤ (normalizedWeight p).leadingCoeff := by
  rcases exists_intPoly_normalizedWeight p with ⟨q, hq⟩
  have hpos := leadingCoeff_normalizedWeight_pos hp
  have hcoeff : (normalizedWeight p).leadingCoeff =
      ((q.coeff (normalizedWeight p).natDegree : ℤ) : ℚ) := by
    rw [← Polynomial.coeff_natDegree, ← hq, Polynomial.coeff_map, eq_intCast]
  rw [hcoeff] at hpos ⊢
  have hint : (0 : ℤ) < q.coeff (normalizedWeight p).natDegree := by exact_mod_cast hpos
  exact_mod_cast (by omega : (1 : ℤ) ≤ q.coeff (normalizedWeight p).natDegree)

/-- `normalizedWeight p` belongs to `Polynomial.intValuedInt`. -/
theorem normalizedWeight_mem_intValuedInt (p : ℚ[X]) :
    normalizedWeight p ∈ Polynomial.intValuedInt := by
  rcases exists_intPoly_normalizedWeight p with ⟨q, hq⟩
  exact hq ▸ Polynomial.map_algebraMap_mem_intValued q

/-- Every Newton coordinate of `normalizedWeight p` is an integer. -/
theorem newtonCoeff_normalizedWeight_mem_int (p : ℚ[X]) (j : ℕ) :
    ∃ ω : ℤ, (ω : ℚ) = newtonCoeff (normalizedWeight p) j :=
  (mem_intValuedInt_iff_newtonCoeff (le_max_left (normalizedWeight p).natDegree j)).mp
    (normalizedWeight_mem_intValuedInt p) j (le_max_right _ _)

/-- For $p \ne 0$ of degree $d$, the top Newton coefficient $\omega_d$ of `normalizedWeight p` is
a positive integer ($\omega_d \ge 1$). -/
theorem newtonCoeff_normalizedWeight_top_pos {p : ℚ[X]} (hp : p ≠ 0) :
    ∃ ω_d : ℤ, 1 ≤ ω_d ∧ (ω_d : ℚ) = newtonCoeff (normalizedWeight p) p.natDegree := by
  rcases newtonCoeff_normalizedWeight_mem_int p p.natDegree with ⟨ω_d, hω⟩
  refine ⟨ω_d, ?_, hω⟩
  have htop := newtonCoeff_top_eq_factorial_mul_coeff (natDegree_normalizedWeight p).le
  have hlcoeff : (normalizedWeight p).coeff p.natDegree = (normalizedWeight p).leadingCoeff := by
    rw [← natDegree_normalizedWeight p, Polynomial.coeff_natDegree]
  have hfac_pos : (0 : ℚ) < (p.natDegree.factorial : ℚ) := by
    exact_mod_cast Nat.factorial_pos p.natDegree
  have hpos_rat : (0 : ℚ) < (ω_d : ℚ) := by
    rw [hω, htop, hlcoeff]
    exact mul_pos hfac_pos (leadingCoeff_normalizedWeight_pos hp)
  have hpos_int : (0 : ℤ) < ω_d := by exact_mod_cast hpos_rat
  omega

/-- Explicit Cauchy-type cutoff $N_0 = \lceil \sum_{i < \deg w} |w_i| \rceil$ above which
$w(n) \ge 1$ for $w = \mathrm{normalizedWeight}(p)$. -/
noncomputable def tailPosCutoff (p : ℚ[X]) : ℕ :=
  Nat.ceil (∑ i ∈ Finset.range (normalizedWeight p).natDegree, |(normalizedWeight p).coeff i|)

/-- Unfolding identity for `tailPosCutoff`. -/
theorem tailPosCutoff_def (p : ℚ[X]) :
    tailPosCutoff p =
      Nat.ceil
        (∑ i ∈ Finset.range (normalizedWeight p).natDegree, |(normalizedWeight p).coeff i|) := by
  rfl

/-- For nonzero $p \in \mathbb{Q}[X]$ and $n > \mathrm{tailPosCutoff}(p)$, the normalized weight
satisfies $w(n) \ge 1$. -/
theorem one_le_eval_normalizedWeight_of_tailPosCutoff_lt {p : ℚ[X]} (hp : p ≠ 0) {n : ℕ}
    (hn : tailPosCutoff p < n) :
    1 ≤ (normalizedWeight p).eval (n : ℚ) := by
  set w := normalizedWeight p
  have hn_rat_one : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hsum_lt : ∑ i ∈ Finset.range w.natDegree, |w.coeff i| < (n : ℚ) := by
    have hceil : ∑ i ∈ Finset.range w.natDegree, |w.coeff i| ≤ (tailPosCutoff p : ℚ) := by
      rw [tailPosCutoff_def]; exact Nat.le_ceil _
    exact lt_of_le_of_lt hceil (by exact_mod_cast hn)
  have hlead : 1 ≤ w.coeff w.natDegree := by
    simpa [Polynomial.coeff_natDegree] using one_le_leadingCoeff_normalizedWeight hp
  have heval_pos : 0 < w.eval (n : ℚ) := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ]
    by_cases hd0 : w.natDegree = 0
    · rw [hd0] at hlead ⊢
      simp only [Finset.range_zero, Finset.sum_empty, pow_zero, mul_one, zero_add]
      linarith
    · have hpow_pos : (0 : ℚ) < (n : ℚ) ^ (w.natDegree - 1) := pow_pos (by linarith) _
      have h1 : -(∑ i ∈ Finset.range w.natDegree, w.coeff i * (n : ℚ) ^ i) ≤
          (∑ i ∈ Finset.range w.natDegree, |w.coeff i|) * (n : ℚ) ^ (w.natDegree - 1) := by
        rw [← Finset.sum_neg_distrib, Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hid : i ≤ w.natDegree - 1 := by
          have := Finset.mem_range.mp hi
          omega
        calc
          -(w.coeff i * (n : ℚ) ^ i) = (-w.coeff i) * (n : ℚ) ^ i := by ring
          _ ≤ |w.coeff i| * (n : ℚ) ^ i :=
            mul_le_mul_of_nonneg_right (neg_le_abs _) (pow_nonneg (by linarith) i)
          _ ≤ |w.coeff i| * (n : ℚ) ^ (w.natDegree - 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn_rat_one hid) (abs_nonneg _)
      have htop_ge : (n : ℚ) * (n : ℚ) ^ (w.natDegree - 1) ≤
          w.coeff w.natDegree * (n : ℚ) ^ w.natDegree := by
        have hd_eq : w.natDegree = 1 + (w.natDegree - 1) := by omega
        calc
          (n : ℚ) * (n : ℚ) ^ (w.natDegree - 1)
            = 1 * ((n : ℚ) ^ 1 * (n : ℚ) ^ (w.natDegree - 1)) := by ring
          _ = 1 * (n : ℚ) ^ w.natDegree := by rw [← pow_add, ← hd_eq]
          _ ≤ w.coeff w.natDegree * (n : ℚ) ^ w.natDegree :=
            mul_le_mul_of_nonneg_right hlead (pow_nonneg (by linarith) _)
      have hdiff_pos : 0 < ((n : ℚ) - ∑ i ∈ Finset.range w.natDegree, |w.coeff i|) *
          (n : ℚ) ^ (w.natDegree - 1) := mul_pos (sub_pos.mpr hsum_lt) hpow_pos
      linarith
  rcases exists_intPoly_normalizedWeight p with ⟨q, hq⟩
  have heval_int : w.eval (n : ℚ) = ((q.eval (n : ℤ) : ℤ) : ℚ) := by
    rw [show w = q.map (Int.castRingHom ℚ) from hq.symm]
    simp
  rw [heval_int] at heval_pos ⊢
  have hint_pos : (0 : ℤ) < q.eval (n : ℤ) := by exact_mod_cast heval_pos
  exact_mod_cast (by omega : (1 : ℤ) ≤ q.eval (n : ℤ))

/-- Existence form of the tail positivity cutoff for `normalizedWeight p`. -/
theorem exists_tailPosCutoff (p : ℚ[X]) (hp : p ≠ 0) :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ < n → 1 ≤ (normalizedWeight p).eval (n : ℚ) :=
  ⟨tailPosCutoff p, fun _ hn ↦ one_le_eval_normalizedWeight_of_tailPosCutoff_lt hp hn⟩

/-! ### Finite-deletion series rationality, coprime-denominator divisibility, and tail bridges -/

/-- If $m \mid n b^k$ with $n \ne 0$, then the part of $m$ coprime to $b$ divides the part of
$n$ coprime to $b$. -/
theorem radicalCoprimePart_dvd_of_dvd_mul_pow {b m n k : ℕ} (hn : n ≠ 0)
    (h : m ∣ n * b ^ k) :
    Nat.radicalCoprimePart b m ∣ Nat.radicalCoprimePart b n := by
  have hcm_dvd_mul : Nat.radicalCoprimePart b m ∣ n * b ^ k :=
    dvd_trans (Nat.radicalCoprimePart_dvd b m) h
  have hcm_dvd_n : Nat.radicalCoprimePart b m ∣ n :=
    ((Nat.coprime_radicalCoprimePart b m).pow_right k).dvd_of_dvd_mul_right hcm_dvd_mul
  rcases exists_dvd_pow_radicalPart b n with ⟨N, hN⟩
  have hcop : Nat.Coprime (Nat.radicalCoprimePart b m) (Nat.radicalPart b n) :=
    ((Nat.coprime_radicalCoprimePart b m).pow_right N).coprime_dvd_right hN
  rw [← Nat.radicalPart_mul_radicalCoprimePart b hn] at hcm_dvd_n
  exact hcop.dvd_of_dvd_mul_left hcm_dvd_n

/-- Deleting a finite prefix $[0, N_0]$ preserves infinitude of $S$. -/
theorem diff_Iic_infinite {S : Set ℕ} (hS : S.Infinite) (N₀ : ℕ) :
    (S \ Set.Iic N₀).Infinite :=
  hS.sdiff (Set.finite_Iic N₀)

/-- Zero never belongs to $S \setminus [0, N_0]$. -/
theorem zero_notMem_diff_Iic (S : Set ℕ) (N₀ : ℕ) : 0 ∉ S \ Set.Iic N₀ := fun h ↦
  h.2 (Nat.zero_le N₀)

/-- Every element of $S \setminus [0, N_0]$ is at least $1$. -/
theorem diff_Iic_subset_Ici_one (S : Set ℕ) (N₀ : ℕ) :
    S \ Set.Iic N₀ ⊆ Set.Ici 1 := fun n hn ↦ by
  have hnot : ¬ n ≤ N₀ := hn.2
  change 1 ≤ n
  omega

/-- Every element of $S \setminus [0, N_0]$ strictly exceeds $N_0$. -/
theorem lt_of_mem_diff_Iic {S : Set ℕ} {N₀ n : ℕ} (hn : n ∈ S \ Set.Iic N₀) :
    N₀ < n :=
  not_le.mp hn.2

/-- The symmetric difference between $S$ and $S \setminus [0, N_0]$ is finite. -/
theorem symmDiff_diff_Iic_finite (S : Set ℕ) (N₀ : ℕ) :
    (S ∆ (S \ Set.Iic N₀)).Finite := by
  refine (Set.finite_Iic N₀).subset fun n hn ↦ ?_
  rcases hn with ⟨hnS, hnnot⟩ | ⟨hndiff, hnnot⟩
  · by_contra hgt
    exact hnnot ⟨hnS, hgt⟩
  · exact (hnnot hndiff.1).elim

/-- On every window $(N, M]$ with $N \ge N_0$, $S \setminus [0, N_0]$ agrees with $S$. -/
theorem diff_Iic_inter_Ioc_eq {S : Set ℕ} {N₀ N M : ℕ} (hN : N₀ ≤ N) :
    (S \ Set.Iic N₀) ∩ Set.Ioc N M = S ∩ Set.Ioc N M := by
  ext n
  simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_Iic, Set.mem_Ioc]
  exact ⟨fun ⟨⟨hnS, _⟩, h1, h2⟩ ↦ ⟨hnS, h1, h2⟩, fun ⟨hnS, h1, h2⟩ ↦ ⟨⟨hnS, by omega⟩, h1, h2⟩⟩

/-- Deleting $[0, N_0]$ leaves `ProbabilityTheory.lowerAsymptoticDensity` unchanged. -/
theorem lowerAsymptoticDensity_diff_Iic (S : Set ℕ) (N₀ : ℕ) :
    ProbabilityTheory.lowerAsymptoticDensity (S \ Set.Iic N₀) =
      ProbabilityTheory.lowerAsymptoticDensity S :=
  (ProbabilityTheory.lowerAsymptoticDensity_congr_symmDiff (symmDiff_diff_Iic_finite S N₀)).symm

private lemma strictMono_eq_of_range_eq {f g : ℕ → ℕ} (hf : StrictMono f) (hg : StrictMono g)
    (hr : Set.range f = Set.range g) : f = g := by
  funext j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases lt_trichotomy (f j) (g j) with hlt | heq | hgt
    · rcases (hr ▸ ⟨j, rfl⟩ : f j ∈ Set.range g) with ⟨m, hm⟩
      have hmj : m < j := hg.lt_iff_lt.mp (hm ▸ hlt)
      have : f m = f j := (ih m hmj).trans hm
      exact absurd (hf hmj) (by omega)
    · exact heq
    · rcases (hr.symm ▸ ⟨j, rfl⟩ : g j ∈ Set.range f) with ⟨m, hm⟩
      have hmj : m < j := hf.lt_iff_lt.mp (hm ▸ hgt)
      have : g m = g j := (ih m hmj).symm.trans hm
      exact absurd (hg hmj) (by omega)

/-- Deleting $[0, N_0]$ shifts the increasing support enumeration `supportEnum` and gap sequence
`supportGap` by a fixed index offset $k_0$. -/
theorem exists_shift_supportEnum_diff_Iic {S : Set ℕ} (hS : S.Infinite) (N₀ : ℕ) :
    ∃ k₀ : ℕ,
      (∀ j : ℕ, supportEnum (S \ Set.Iic N₀) j = supportEnum S (j + k₀)) ∧
      (∀ j : ℕ, supportGap (S \ Set.Iic N₀) j = supportGap S (j + k₀)) := by
  classical
  let k₀ := Nat.count (· ∈ S) (N₀ + 1)
  have hS' : (S \ Set.Iic N₀).Infinite := diff_Iic_infinite hS N₀
  have hmono₁ : StrictMono (supportEnum (S \ Set.Iic N₀)) := fun a b hab ↦ by
    rw [supportEnum_def, supportEnum_def]; exact Nat.nth_strictMono hS' hab
  have hmonoS : StrictMono (supportEnum S) := fun a b hab ↦ by
    rw [supportEnum_def, supportEnum_def]; exact Nat.nth_strictMono hS hab
  have hmono₂ : StrictMono (fun j : ℕ ↦ supportEnum S (j + k₀)) := fun a b hab ↦
    hmonoS (Nat.add_lt_add_right hab k₀)
  have hrange :
      Set.range (supportEnum (S \ Set.Iic N₀)) =
        Set.range (fun j : ℕ ↦ supportEnum S (j + k₀)) := by
    have hr₁ : Set.range (supportEnum (S \ Set.Iic N₀)) = S \ Set.Iic N₀ := by
      ext n; simp only [Set.mem_range, supportEnum_def]
      exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ Nat.nth_mem_of_infinite hS' j,
        fun hn ↦ ⟨Nat.count (· ∈ S \ Set.Iic N₀) n, Nat.nth_count hn⟩⟩
    rw [hr₁]; ext n; simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_range]
    constructor
    · rintro ⟨hnS, hnotle⟩
      have hge : k₀ ≤ Nat.count (· ∈ S) n := Nat.count_monotone (· ∈ S) (by omega)
      exact ⟨Nat.count (· ∈ S) n - k₀, by rw [Nat.sub_add_cancel hge, supportEnum_def,
        Nat.nth_count hnS]⟩
    · rintro ⟨j, rfl⟩
      have hmem : supportEnum S (j + k₀) ∈ S := by
        rw [supportEnum_def]; exact Nat.nth_mem_of_infinite hS (j + k₀)
      refine ⟨hmem, fun hle ↦ ?_⟩
      have hc : Nat.count (· ∈ S) (supportEnum S (j + k₀)) < k₀ :=
        Nat.count_strict_mono hmem (by omega : supportEnum S (j + k₀) < N₀ + 1)
      have hce : Nat.count (· ∈ S) (Nat.nth (· ∈ S) (j + k₀)) = j + k₀ :=
        Nat.count_nth_of_infinite hS (j + k₀)
      rw [supportEnum_def, hce] at hc
      omega
  have heq := strictMono_eq_of_range_eq hmono₁ hmono₂ hrange
  refine ⟨k₀, fun j ↦ congr_fun heq j, fun j ↦ ?_⟩
  rw [supportGap_def, supportGap_def, congr_fun heq (j + 1), congr_fun heq j, Nat.add_right_comm]

/-- Rational scalar linearity of `weightedSeries` in the weight polynomial. -/
theorem weightedSeries_smul {b : ℕ} (c : ℚ) (p : ℚ[X]) (S : Set ℕ) :
    weightedSeries b (c • p) S = (c : ℝ) * weightedSeries b p S := by
  rw [weightedSeries_def, weightedSeries_def, ← tsum_mul_left]
  congr 1; ext n
  by_cases hn : n ∈ S
  · rw [weightedSeriesTerm_of_mem hn, weightedSeriesTerm_of_mem hn, Polynomial.eval_smul,
      smul_eq_mul, Rat.cast_mul, mul_div_assoc]
  · rw [weightedSeriesTerm_of_notMem hn, weightedSeriesTerm_of_notMem hn, mul_zero]

/-- Decomposition of $\Phi_{b,w}(S)$ into the finite prefix sum over $[0, N_0]$ and the tail
series $\Phi_{b,w}(S \setminus [0, N_0])$. -/
theorem weightedSeries_eq_sum_range_add_diff_Iic {b : ℕ} (hb : 2 ≤ b) (w : ℚ[X]) (S : Set ℕ)
    (N₀ : ℕ) :
    weightedSeries b w S =
      (∑ n ∈ Finset.range (N₀ + 1), weightedSeriesTerm b w S n) +
        weightedSeries b w (S \ Set.Iic N₀) := by
  have hsumP := summable_weightedSeriesTerm hb w (S ∩ Set.Iic N₀)
  have hsumT := summable_weightedSeriesTerm hb w (S \ Set.Iic N₀)
  have hpoint : weightedSeriesTerm b w S = fun n ↦
      weightedSeriesTerm b w (S ∩ Set.Iic N₀) n + weightedSeriesTerm b w (S \ Set.Iic N₀) n := by
    ext n
    by_cases hnS : n ∈ S
    · by_cases hnle : n ≤ N₀
      · have h1 : n ∈ S ∩ Set.Iic N₀ := Set.mem_inter hnS hnle
        have h2 : n ∉ S \ Set.Iic N₀ := fun h ↦ h.2 hnle
        rw [weightedSeriesTerm_of_mem hnS, weightedSeriesTerm_of_mem h1,
          weightedSeriesTerm_of_notMem h2, add_zero]
      · have h1 : n ∉ S ∩ Set.Iic N₀ := fun h ↦ hnle h.2
        have h2 : n ∈ S \ Set.Iic N₀ := ⟨hnS, hnle⟩
        rw [weightedSeriesTerm_of_mem hnS, weightedSeriesTerm_of_notMem h1,
          weightedSeriesTerm_of_mem h2, zero_add]
    · have h1 : n ∉ S ∩ Set.Iic N₀ := fun h ↦ hnS h.1
      have h2 : n ∉ S \ Set.Iic N₀ := fun h ↦ hnS h.1
      rw [weightedSeriesTerm_of_notMem hnS, weightedSeriesTerm_of_notMem h1,
        weightedSeriesTerm_of_notMem h2, add_zero]
  have hfin : ∑' n : ℕ, weightedSeriesTerm b w (S ∩ Set.Iic N₀) n =
      ∑ n ∈ Finset.range (N₀ + 1), weightedSeriesTerm b w S n := by
    rw [tsum_eq_sum (s := Finset.range (N₀ + 1))]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnle : n ≤ N₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
      by_cases hnS : n ∈ S
      · rw [weightedSeriesTerm_of_mem (Set.mem_inter hnS hnle), weightedSeriesTerm_of_mem hnS]
      · rw [weightedSeriesTerm_of_notMem fun h : n ∈ S ∩ Set.Iic N₀ ↦ hnS h.1,
          weightedSeriesTerm_of_notMem hnS]
    · intro n hn
      have hnotle : ¬ n ≤ N₀ := by simp only [Finset.mem_range, not_lt] at hn; omega
      exact weightedSeriesTerm_of_notMem fun h ↦ hnotle h.2
  have htsum : ∑' n : ℕ, weightedSeriesTerm b w S n =
      (∑' n : ℕ, weightedSeriesTerm b w (S ∩ Set.Iic N₀) n) +
        (∑' n : ℕ, weightedSeriesTerm b w (S \ Set.Iic N₀) n) := by
    rw [hpoint, hsumP.tsum_add hsumT]
  rw [weightedSeries_def, weightedSeries_def, htsum, hfin]

private lemma rat_den_dvd_of_eq_intCast_div_natCast {r : ℚ} {num : ℤ} {den : ℕ} (hden : den ≠ 0)
    (hr : r = (num : ℚ) / (den : ℚ)) :
    r.den ∣ den := by
  have h1 : (r.num : ℚ) / (r.den : ℚ) = (num : ℚ) / (den : ℚ) := by rw [Rat.num_div_den, hr]
  have hcross_q :=
    (div_eq_div_iff (Nat.cast_ne_zero.mpr r.den_nz) (Nat.cast_ne_zero.mpr hden)).mp h1
  have hcross : r.num * (den : ℤ) = num * (r.den : ℤ) := by exact_mod_cast hcross_q
  have hcop : IsCoprime (r.den : ℤ) r.num :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa [Int.natAbs_natCast] using r.reduced.symm)
  exact Int.ofNat_dvd.mp (hcop.dvd_of_dvd_mul_left ⟨num, by linarith⟩)

/-- If $\Phi_{b,p}(S) \in \mathbb{Q}$, then for any cutoff $N_0 \in \mathbb{N}$ the normalized
tail series $\Phi_{b,w}(S \setminus [0, N_0])$ is rational, and the part of its reduced
denominator coprime to $b$ divides that of $A_p \Phi_{b,p}(S)$. -/
theorem exists_rat_weightedSeries_diff_Iic {b : ℕ} (hb : 2 ≤ b) (p : ℚ[X]) (S : Set ℕ) (N₀ : ℕ)
    {q_rat : ℚ} (hq : (q_rat : ℝ) = weightedSeries b p S) :
    ∃ q_tail : ℚ,
      (q_tail : ℝ) = weightedSeries b (normalizedWeight p) (S \ Set.Iic N₀) ∧
      Nat.radicalCoprimePart b q_tail.den ∣
        Nat.radicalCoprimePart b ((leastIntMultiplier p : ℚ) * q_rat).den := by
  classical
  rcases exists_intPoly_normalizedWeight p with ⟨q_int, hq_int⟩
  set w := normalizedWeight p
  let u : ℚ := leadingSign p * ((leastIntMultiplier p : ℚ) * q_rat)
  have hu_den : u.den = ((leastIntMultiplier p : ℚ) * q_rat).den := by
    rcases leadingSign_eq_one_or_neg_one p with hs | hs <;> simp [u, hs, Rat.neg_den]
  let F : ℤ := ∑ n ∈ Finset.range (N₀ + 1),
    if n ∈ S then q_int.eval (n : ℤ) * (b : ℤ) ^ (N₀ - n) else 0
  let q_tail : ℚ := u - (F : ℚ) / ((b ^ N₀ : ℕ) : ℚ)
  have hb_ne : b ≠ 0 := by omega
  have hb_rat_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_ne
  have hprefix : (((F : ℚ) / ((b ^ N₀ : ℕ) : ℚ) : ℚ) : ℝ) =
      ∑ n ∈ Finset.range (N₀ + 1), weightedSeriesTerm b w S n := by
    simp only [F, Int.cast_sum, Finset.sum_div, Rat.cast_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnle : n ≤ N₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    by_cases hnS : n ∈ S
    · simp only [hnS, ↓reduceIte, weightedSeriesTerm_of_mem hnS]
      have heval : w.eval (n : ℚ) = ((q_int.eval (n : ℤ) : ℤ) : ℚ) := by
        rw [show w = q_int.map (Int.castRingHom ℚ) from hq_int.symm]; simp
      have hpow_split : ((b ^ N₀ : ℕ) : ℚ) = (b : ℚ) ^ n * (b : ℚ) ^ (N₀ - n) := by
        push_cast; rw [← pow_add, Nat.add_sub_of_le hnle]
      have hterm_q :
          (((q_int.eval (n : ℤ) * (b : ℤ) ^ (N₀ - n) : ℤ) : ℚ)) / ((b ^ N₀ : ℕ) : ℚ) =
            w.eval (n : ℚ) / (b : ℚ) ^ n := by
        rw [heval, hpow_split]; push_cast
        exact mul_div_mul_right _ _ (pow_ne_zero _ hb_rat_ne)
      rw [hterm_q, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast]
    · simp [hnS]
  have hseries_w : weightedSeries b w S = (u : ℝ) := by
    rw [show w = (leadingSign p * (leastIntMultiplier p : ℚ)) • p from normalizedWeight_eq_smul p,
      weightedSeries_smul, ← hq]
    simp [u, mul_assoc]
  refine ⟨q_tail, ?_, ?_⟩
  · have hdecomp := weightedSeries_eq_sum_range_add_diff_Iic hb w S N₀
    simp only [q_tail, Rat.cast_sub]
    linarith
  · have hden_comb : q_tail =
        ((u.num * ((b ^ N₀ : ℕ) : ℤ) - F * (u.den : ℤ) : ℤ) : ℚ) /
          ((u.den * b ^ N₀ : ℕ) : ℚ) := by
      have hu_eq : u = (u.num : ℚ) / (u.den : ℚ) := (Rat.num_div_den u).symm
      have huden_ne : (u.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u.den_nz
      have hbpow_ne : ((b ^ N₀ : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero N₀ hb_ne)
      simp only [q_tail]
      conv_lhs => rw [hu_eq]
      rw [div_sub_div _ _ huden_ne hbpow_ne]
      push_cast; ring
    have hdvd_prod : q_tail.den ∣ u.den * b ^ N₀ :=
      rat_den_dvd_of_eq_intCast_div_natCast
        (mul_ne_zero u.den_nz (pow_ne_zero N₀ hb_ne)) hden_comb
    exact hu_den ▸ radicalCoprimePart_dvd_of_dvd_mul_pow u.den_nz hdvd_prod

/-- Specialization of `exists_rat_weightedSeries_diff_Iic` to the tail positivity cutoff
`tailPosCutoff p`. -/
theorem exists_rat_weightedSeries_tailPosCutoff {b : ℕ} (hb : 2 ≤ b) (p : ℚ[X]) (S : Set ℕ)
    {q_rat : ℚ} (hq : (q_rat : ℝ) = weightedSeries b p S) :
    ∃ q_tail : ℚ,
      (q_tail : ℝ) = weightedSeries b (normalizedWeight p) (S \ Set.Iic (tailPosCutoff p)) ∧
      Nat.radicalCoprimePart b q_tail.den ∣
        Nat.radicalCoprimePart b ((leastIntMultiplier p : ℚ) * q_rat).den :=
  exists_rat_weightedSeries_diff_Iic hb p S (tailPosCutoff p) hq

/-! ### Arithmetic-progression example $S = q\mathbb{N}$ -/

/-- Positive multiples $q\mathbb{N} = \{n \ge 1 : q \mid n\}$ of a step $q \in \mathbb{N}$. -/
def progSupport (q : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ q ∣ n}

/-- Unfolding identity for `progSupport`. -/
theorem progSupport_def (q : ℕ) : progSupport q = {n : ℕ | 1 ≤ n ∧ q ∣ n} := by
  rfl

/-- Membership characterization for `progSupport`. -/
@[simp]
theorem mem_progSupport_iff {q n : ℕ} : n ∈ progSupport q ↔ 1 ≤ n ∧ q ∣ n := by
  rfl

/-- Every element of `progSupport q` is at least $1$. -/
theorem progSupport_subset_Ici_one (q : ℕ) : progSupport q ⊆ Set.Ici 1 := fun _ hn ↦
  (mem_progSupport_iff.mp hn).1

/-- For $q \ge 1$, the arithmetic progression `progSupport q` is infinite. -/
theorem progSupport_infinite {q : ℕ} (hq : 1 ≤ q) : (progSupport q).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ q * (k + 1)) ?_ ?_
  · intro k₁ k₂ heq
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) heq
    omega
  · exact fun k ↦ mem_progSupport_iff.mpr ⟨by nlinarith, dvd_mul_right q (k + 1)⟩

private lemma tsum_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Summable (f i)) :
    (∑' k : ℕ, ∑ i ∈ s, f i k) = ∑ i ∈ s, ∑' k : ℕ, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_sum := hf a (Finset.mem_insert_self a s)
    have hs_sum : ∀ i ∈ s, Summable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hpt : (fun k : ℕ ↦ ∑ i ∈ insert a s, f i k) = fun k ↦ f a k + ∑ i ∈ s, f i k := by
      ext k; exact Finset.sum_insert ha
    rw [hpt, ha_sum.tsum_add (summable_sum hs_sum), Finset.sum_insert ha, ih hs_sum]

private lemma exists_rat_tsum_pow_mul_geom {x : ℚ} (hx : |(x : ℝ)| < 1) (m : ℕ) :
    ∃ r : ℚ, (r : ℝ) = ∑' k : ℕ, (k : ℝ) ^ m * (x : ℝ) ^ k := by
  have hx_norm : ‖(x : ℝ)‖ < 1 := by rwa [Real.norm_eq_abs]
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      exact ⟨(1 - x)⁻¹, by
        simp only [pow_zero, one_mul, tsum_geometric_of_abs_lt_one hx, Rat.cast_inv, Rat.cast_sub,
          Rat.cast_one]⟩
    · have hsum_m : Summable (fun k : ℕ ↦ (k : ℝ) ^ m * (x : ℝ) ^ k) :=
        summable_pow_mul_geometric_of_norm_lt_one m hx_norm
      have hshift : (∑' k : ℕ, (k : ℝ) ^ m * (x : ℝ) ^ k) =
          (x : ℝ) * ∑' k : ℕ, ((k : ℝ) + 1) ^ m * (x : ℝ) ^ k := by
        rw [hsum_m.tsum_eq_zero_add]
        simp only [Nat.cast_zero, zero_pow hm0, zero_mul, zero_add, Nat.cast_add, Nat.cast_one,
          ← tsum_mul_left]
        congr 1; ext k; ring
      have hsum_j : ∀ j : ℕ,
          Summable (fun k : ℕ ↦ (m.choose j : ℝ) * ((k : ℝ) ^ j * (x : ℝ) ^ k)) :=
        fun j ↦ (summable_pow_mul_geometric_of_norm_lt_one j hx_norm).mul_left _
      have hexpand : (∑' k : ℕ, ((k : ℝ) + 1) ^ m * (x : ℝ) ^ k) =
          (∑ j ∈ Finset.range m, (m.choose j : ℝ) * ∑' k : ℕ, (k : ℝ) ^ j * (x : ℝ) ^ k) +
            ∑' k : ℕ, (k : ℝ) ^ m * (x : ℝ) ^ k := by
        have hpt : (fun k : ℕ ↦ ((k : ℝ) + 1) ^ m * (x : ℝ) ^ k) = fun k : ℕ ↦
            (∑ j ∈ Finset.range m, (m.choose j : ℝ) * ((k : ℝ) ^ j * (x : ℝ) ^ k)) +
              (k : ℝ) ^ m * (x : ℝ) ^ k := by
          ext k; rw [add_pow]
          simp only [one_pow, mul_one, Finset.sum_range_succ, Nat.choose_self, Nat.cast_one,
            Finset.sum_mul, add_mul]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hpt, (summable_sum fun j _ ↦ hsum_j j).tsum_add hsum_m,
          tsum_finset_sum_real _ _ fun j _ ↦ hsum_j j]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ tsum_mul_left
      choose r hr using fun j : Fin m ↦ ih j.1 j.2
      let S_low : ℚ := ∑ j : Fin m, (m.choose j.1 : ℚ) * r j
      have hS_low : (S_low : ℝ) =
          ∑ j ∈ Finset.range m, (m.choose j : ℝ) * ∑' k : ℕ, (k : ℝ) ^ j * (x : ℝ) ^ k := by
        simp only [S_low, Rat.cast_sum, Rat.cast_mul, Rat.cast_natCast, hr]
        exact Fin.sum_univ_eq_sum_range
          (fun j ↦ (m.choose j : ℝ) * ∑' k : ℕ, (k : ℝ) ^ j * (x : ℝ) ^ k) m
      have hx_ne_one : (1 : ℝ) - (x : ℝ) ≠ 0 := fun h ↦ by
        have hx1 : (x : ℝ) = 1 := by linarith
        simp [hx1] at hx
      refine ⟨(x * S_low) / (1 - x), ?_⟩
      rw [Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, div_eq_iff hx_ne_one]
      rw [hexpand, ← hS_low, mul_add] at hshift
      calc
        (x : ℝ) * (S_low : ℝ)
          = ((x : ℝ) * (S_low : ℝ) + (x : ℝ) * ∑' k : ℕ, (k : ℝ) ^ m * (x : ℝ) ^ k) -
              (x : ℝ) * ∑' k : ℕ, (k : ℝ) ^ m * (x : ℝ) ^ k := by ring
        _ = (∑' k : ℕ, (k : ℝ) ^ m * (x : ℝ) ^ k) -
              (x : ℝ) * ∑' k : ℕ, (k : ℝ) ^ m * (x : ℝ) ^ k := by rw [← hshift]
        _ = (∑' k : ℕ, (k : ℝ) ^ m * (x : ℝ) ^ k) * (1 - (x : ℝ)) := by ring

/-- For any polynomial $P \in \mathbb{Q}[X]$ and rational ratio $x \in \mathbb{Q}$ with $|x| < 1$,
the generating series $\sum_{k \ge 0} P(k) x^k$ evaluates to a rational number. -/
theorem exists_rat_tsum_eval_mul_pow (P : ℚ[X]) {x : ℚ} (hx : |(x : ℝ)| < 1) :
    ∃ r : ℚ, (r : ℝ) = ∑' k : ℕ, Rat.cast (P.eval (k : ℚ)) * (x : ℝ) ^ k := by
  have hx_norm : ‖(x : ℝ)‖ < 1 := by rwa [Real.norm_eq_abs]
  choose r hr using fun i : ℕ ↦ exists_rat_tsum_pow_mul_geom hx i
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * r i, ?_⟩
  have hsum_i : ∀ i : ℕ,
      Summable (fun k : ℕ ↦ Rat.cast (P.coeff i) * ((k : ℝ) ^ i * (x : ℝ) ^ k)) :=
    fun i ↦ (summable_pow_mul_geometric_of_norm_lt_one i hx_norm).mul_left _
  have hpt : (fun k : ℕ ↦ Rat.cast (P.eval (k : ℚ)) * (x : ℝ) ^ k) = fun k : ℕ ↦
      ∑ i ∈ Finset.range (P.natDegree + 1),
        Rat.cast (P.coeff i) * ((k : ℝ) ^ i * (x : ℝ) ^ k) := by
    ext k; rw [Polynomial.eval_eq_sum_range, Rat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  rw [hpt, tsum_finset_sum_real _ _ fun i _ ↦ hsum_i i]
  simp only [Rat.cast_sum, Rat.cast_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [tsum_mul_left, ← hr i]

/-- For every integer base $b \ge 2$, polynomial $p \in \mathbb{Q}[X]$, and step $q \ge 1$, the
arithmetic-progression series $\Phi_{b,p}(q\mathbb{N})$ is rational. -/
theorem weightedSeries_progSupport_mem_rat {b : ℕ} (hb : 2 ≤ b) (p : ℚ[X]) {q : ℕ} (hq : 1 ≤ q) :
    ∃ r : ℚ, (r : ℝ) = weightedSeries b p (progSupport q) := by
  let e : ℕ ≃ progSupport q :=
    { toFun := fun k ↦ ⟨q * (k + 1), mem_progSupport_iff.mpr ⟨by nlinarith, dvd_mul_right q _⟩⟩
      invFun := fun n ↦ (n : ℕ) / q - 1
      left_inv := fun k ↦ by
        dsimp only
        rw [Nat.mul_div_right (k + 1) (by omega : 0 < q)]
        omega
      right_inv := fun ⟨n, hn⟩ ↦ by
        ext; dsimp only
        rcases mem_progSupport_iff.mp hn with ⟨hn1, hdiv⟩
        have hq_le : q ≤ n := Nat.le_of_dvd hn1 hdiv
        have hdiv_pos : 1 ≤ n / q := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr (by omega)
        rw [Nat.sub_add_cancel hdiv_pos, Nat.mul_div_cancel' hdiv] }
  let x : ℚ := ((b : ℚ) ^ q)⁻¹
  have hbq_gt : (1 : ℝ) < (b : ℝ) ^ q :=
    one_lt_pow₀ (by exact_mod_cast (by omega : 1 < b)) (by omega : q ≠ 0)
  have hx_pos : 0 < (x : ℝ) := by
    simp only [x, Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast]; exact inv_pos.mpr (by linarith)
  have hx_abs : |(x : ℝ)| < 1 := by
    rw [abs_of_pos hx_pos]; simp only [x, Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast]
    exact inv_lt_one_of_one_lt₀ hbq_gt
  let Q : ℚ[X] := p.comp (C (q : ℚ) * (X + 1))
  rcases exists_rat_tsum_eval_mul_pow Q hx_abs with ⟨r₀, hr₀⟩
  refine ⟨x * r₀, ?_⟩
  rw [weightedSeries_eq_tsum_subtype, ← Equiv.tsum_eq e]
  have hterm : (fun k : ℕ ↦ Rat.cast (p.eval ((e k : ℕ) : ℚ)) / (b : ℝ) ^ (e k : ℕ)) =
      fun k : ℕ ↦ (x : ℝ) * (Rat.cast (Q.eval (k : ℚ)) * (x : ℝ) ^ k) := by
    ext k
    have hek : (e k : ℕ) = q * (k + 1) := rfl
    have hQ : Q.eval (k : ℚ) = p.eval ((q * (k + 1) : ℕ) : ℚ) := by
      simp [Q, Polynomial.eval_comp, Nat.cast_mul, Nat.cast_add]
    have hpow : ((b : ℝ) ^ (q * (k + 1)))⁻¹ = (x : ℝ) * (x : ℝ) ^ k := by
      rw [pow_mul, ← inv_pow]
      simp only [x, Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast]
      ring
    rw [hek, ← hQ, div_eq_mul_inv, hpow]; ring
  rw [hterm, tsum_mul_left, ← hr₀, Rat.cast_mul]

/-- The arithmetic progression `progSupport q` ($q \ge 1$) has asymptotic density $1/q$. -/
theorem hasAsymptoticDensity_progSupport {q : ℕ} (hq : 1 ≤ q) :
    ProbabilityTheory.HasAsymptoticDensity (progSupport q) (1 / (q : ℝ)) := by
  have hrange := ProbabilityTheory.hasAsymptoticDensity_range_mul_add (by omega : q ≠ 0) 0
  refine hrange.congr_symmDiff ((Set.finite_singleton 0).subset fun n hn ↦ ?_)
  simp only [Set.mem_singleton_iff]
  by_contra hn0
  have hn1 : 1 ≤ n := by omega
  rcases hn with ⟨⟨k, hk⟩, hnot⟩ | ⟨hmem, hnot⟩
  · dsimp only at hk
    exact hnot (mem_progSupport_iff.mpr ⟨hn1, k, by omega⟩)
  · rcases (mem_progSupport_iff.mp hmem).2 with ⟨k, rfl⟩
    exact hnot ⟨k, by dsimp only; omega⟩

/-- Lower asymptotic density of `progSupport q` ($q \ge 1$) equals $1/q$. -/
theorem lowerAsymptoticDensity_progSupport {q : ℕ} (hq : 1 ≤ q) :
    ProbabilityTheory.lowerAsymptoticDensity (progSupport q) = 1 / (q : ℝ) :=
  (hasAsymptoticDensity_progSupport hq).lowerAsymptoticDensity_eq

/-! ### Asymptotic density, support enumeration limsup, and subpower gap bridges -/

/-- Quantitative dyadic-window lower bound: if $|S \cap (N, 2N]| \ge c N$ for all $N \ge N_0$ with
$c \ge 0$, then $\underline{d}(S) \ge c / 3$. -/
theorem le_lowerAsymptoticDensity_of_dyadic_windows {S : Set ℕ} {c : ℝ} (hc : 0 ≤ c) {N₀ : ℕ}
    (hwin : ∀ N : ℕ, N₀ ≤ N → c * (N : ℝ) ≤ ((S ∩ Set.Ioc N (2 * N)).ncard : ℝ)) :
    c / 3 ≤ ProbabilityTheory.lowerAsymptoticDensity S := by
  rw [ProbabilityTheory.lowerAsymptoticDensity_eq_liminf_prefixCardIcc_div_nat]
  refine Filter.le_liminf_of_le
    (Filter.isCoboundedUnder_ge_of_le Filter.atTop (Dynamics.prefixCardIcc_div_le_one S)) ?_
  filter_upwards [Filter.eventually_ge_atTop (max (2 * N₀ + 2) 3)] with M hM
  let N := M / 2
  have hN₀ : N₀ ≤ N := by omega
  have hM_le : M ≤ 3 * N := by omega
  have hsub : S ∩ Set.Ioc N (2 * N) ⊆ S ∩ Set.Icc 1 M := fun k ⟨hkS, hk_gt, hk_le⟩ ↦
    ⟨hkS, by omega, by omega⟩
  have hcard : ((S ∩ Set.Ioc N (2 * N)).ncard : ℝ) ≤ (Dynamics.prefixCardIcc S M : ℝ) := by
    rw [Dynamics.prefixCardIcc_def]
    exact_mod_cast Set.ncard_le_ncard hsub ((Set.finite_Icc 1 M).inter_of_right S)
  rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < M))]
  have hM_real : (M : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast hM_le
  have h1 : (c / 3) * (M : ℝ) ≤ c * (N : ℝ) := by
    calc
      (c / 3) * (M : ℝ) ≤ (c / 3) * (3 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hM_real (by positivity)
      _ = c * (N : ℝ) := by ring
  exact h1.trans ((hwin N hN₀).trans hcard)

/-- Linear lower bounds on dyadic windows $(N, 2N]$ force strictly positive lower asymptotic
density $\underline{d}(S) > 0$. -/
theorem pos_lowerAsymptoticDensity_of_dyadic_windows {S : Set ℕ} {c : ℝ} (hc : 0 < c) {N₀ : ℕ}
    (hwin : ∀ N : ℕ, N₀ ≤ N → c * (N : ℝ) ≤ ((S ∩ Set.Ioc N (2 * N)).ncard : ℝ)) :
    0 < ProbabilityTheory.lowerAsymptoticDensity S :=
  lt_of_lt_of_le (by positivity) (le_lowerAsymptoticDensity_of_dyadic_windows hc.le hwin)

private lemma limsup_coe_ereal_eq_top_iff (u : ℕ → ℝ) :
    Filter.limsup (fun j : ℕ ↦ (u j : EReal)) Filter.atTop = ⊤ ↔
      ∀ M : ℝ, ∀ J : ℕ, ∃ j ≥ J, M < u j := by
  constructor
  · intro htop M J
    by_contra hnot
    push Not at hnot
    have hev : ∀ᶠ j in Filter.atTop, (u j : EReal) ≤ (M : EReal) :=
      Filter.eventually_atTop.mpr ⟨J, fun j hj ↦ EReal.coe_le_coe_iff.mpr (hnot j hj)⟩
    have hle := Filter.limsup_le_of_le (by isBoundedDefault) hev
    rw [htop, top_le_iff] at hle
    exact EReal.coe_ne_top M hle
  · intro hfreq
    rw [eq_top_iff, Filter.limsup_eq, le_sInf_iff]
    intro b hb
    induction b using EReal.rec with
    | bot =>
      rcases Filter.eventually_atTop.mp hb with ⟨J, hJ⟩
      exact absurd (le_bot_iff.mp (hJ J le_rfl)) (EReal.coe_ne_bot (u J))
    | coe M =>
      rcases Filter.eventually_atTop.mp hb with ⟨J, hJ⟩
      rcases hfreq M J with ⟨j, hj, hgt⟩
      exact absurd (EReal.coe_le_coe_iff.mp (hJ j hj)) (not_le.mpr hgt)
    | top => exact le_rfl

private lemma ncard_Iic_inter_supportEnum_eq {S : Set ℕ} (hS_inf : S.Infinite) (j : ℕ) :
    (Set.Iic (supportEnum S j) ∩ S).ncard = j + 1 := by
  classical
  have hmono : StrictMono (supportEnum S) := fun a b hab ↦ by
    rw [supportEnum_def, supportEnum_def]; exact Nat.nth_strictMono hS_inf hab
  have himg : Set.Iic (supportEnum S j) ∩ S = supportEnum S '' Set.Iic j := by
    ext n; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_image]
    constructor
    · rintro ⟨hle, hnS⟩
      have hnth : supportEnum S (Nat.count (· ∈ S) n) = n := by
        rw [supportEnum_def, Nat.nth_count hnS]
      exact ⟨Nat.count (· ∈ S) n, hmono.le_iff_le.mp (hnth.symm ▸ hle), hnth⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hmono.monotone hi, by rw [supportEnum_def]; exact Nat.nth_mem_of_infinite hS_inf i⟩
  rw [himg, Set.ncard_image_of_injective _ hmono.injective]
  have hfin : Set.Iic j = (Finset.range (j + 1) : Set ℕ) := by ext i; simp
  rw [hfin, Set.ncard_coe_finset, Finset.card_range]

/-- For an infinite support $S \subseteq \mathbb{N}$, vanishing lower asymptotic density
$\underline{d}(S) = 0$ is equivalent to $\limsup_{j \to \infty} a_j / (j + 1) = \infty$ for the
0-based enumeration $a_j = \mathrm{supportEnum}(S, j)$. -/
theorem lowerAsymptoticDensity_eq_zero_iff_limsup_enum_div_top {S : Set ℕ} (hS_inf : S.Infinite) :
    ProbabilityTheory.lowerAsymptoticDensity S = 0 ↔
      Filter.limsup (fun j : ℕ ↦ (((supportEnum S j : ℝ) / ((j + 1 : ℕ) : ℝ) : ℝ) : EReal))
        Filter.atTop = ⊤ := by
  rw [limsup_coe_ereal_eq_top_iff]
  have hmono : StrictMono (supportEnum S) := fun a b hab ↦ by
    rw [supportEnum_def, supportEnum_def]; exact Nat.nth_strictMono hS_inf hab
  have hcobb : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun l : ℕ ↦ ((Set.Iic l ∩ S).ncard : ℝ) / (l : ℝ)) := by
    refine Filter.isCoboundedUnder_ge_of_eventually_le Filter.atTop (x := (2 : ℝ)) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with l hl
    have hfin : Set.Iic l = (Finset.range (l + 1) : Set ℕ) := by ext i; simp
    have hle : (Set.Iic l ∩ S).ncard ≤ l + 1 := by
      calc
        (Set.Iic l ∩ S).ncard ≤ (Set.Iic l).ncard :=
          Set.ncard_le_ncard Set.inter_subset_left (Set.finite_Iic l)
        _ = l + 1 := by rw [hfin, Set.ncard_coe_finset, Finset.card_range]
    rw [div_le_iff₀ (by exact_mod_cast hl : (0 : ℝ) < (l : ℝ))]
    have hle_r : ((Set.Iic l ∩ S).ncard : ℝ) ≤ (l : ℝ) + 1 := by exact_mod_cast hle
    have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    linarith
  have hbdd : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun l : ℕ ↦ ((Set.Iic l ∩ S).ncard : ℝ) / (l : ℝ)) :=
    Filter.isBoundedUnder_of ⟨0, fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
  constructor
  · intro hzero M J
    classical
    let M' : ℝ := 2 * max M 1 + 1
    have hM'_pos : 0 < M' := by positivity
    have hnot_ev : ¬ ∀ N ≥ max (supportEnum S J) 1,
        1 / M' ≤ ((Set.Iic N ∩ S).ncard : ℝ) / (N : ℝ) := fun hall ↦ by
      have hle_lim : 1 / M' ≤ ProbabilityTheory.lowerAsymptoticDensity S := by
        rw [ProbabilityTheory.lowerAsymptoticDensity_eq_liminf_Iic_div]
        exact Filter.le_liminf_of_le hcobb (Filter.eventually_atTop.mpr ⟨_, hall⟩)
      have : 0 < 1 / M' := div_pos one_pos hM'_pos
      linarith
    push Not at hnot_ev
    rcases hnot_ev with ⟨N, hN_ge, hN_lt⟩
    have hex : ∃ i : ℕ, N < supportEnum S i :=
      ⟨N + 1, Nat.lt_of_lt_of_le (Nat.lt_add_one N) (hmono.id_le (N + 1))⟩
    let m := Nat.find hex
    have hm_gt : N < supportEnum S m := Nat.find_spec hex
    have hJ_lt_m : J < m := by
      by_contra hle
      have : N < supportEnum S J := lt_of_lt_of_le hm_gt (hmono.monotone (not_lt.mp hle))
      have : supportEnum S J ≤ N := le_trans (le_max_left _ _) hN_ge
      omega
    have hm_pos : 1 ≤ m := by omega
    have hcard_N : (Set.Iic N ∩ S).ncard = m := by
      have himg : Set.Iic N ∩ S = supportEnum S '' Set.Iio m := by
        ext n; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_image, Set.mem_Iio]
        constructor
        · rintro ⟨hle, hnS⟩
          let i := Nat.count (· ∈ S) n
          have hi_eq : supportEnum S i = n := by rw [supportEnum_def, Nat.nth_count hnS]
          refine ⟨i, ?_, hi_eq⟩
          by_contra him
          have : N < n := hi_eq ▸ lt_of_lt_of_le hm_gt (hmono.monotone (not_lt.mp him))
          omega
        · rintro ⟨i, hi, rfl⟩
          exact ⟨not_lt.mp (Nat.find_min hex hi),
            by rw [supportEnum_def]; exact Nat.nth_mem_of_infinite hS_inf i⟩
      rw [himg, Set.ncard_image_of_injective _ hmono.injective]
      have hfin : Set.Iio m = (Finset.range m : Set ℕ) := by ext i; simp
      rw [hfin, Set.ncard_coe_finset, Finset.card_range]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN_ge)
    rw [hcard_N, div_lt_div_iff₀ hN_pos hM'_pos, one_mul] at hN_lt
    have hm_lt_enum : (m : ℝ) * M' < (supportEnum S m : ℝ) :=
      lt_trans hN_lt (by exact_mod_cast hm_gt)
    refine ⟨m, by omega, ?_⟩
    have hmp1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [lt_div_iff₀ hmp1_pos]
    have hmp1_le : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
      push_cast; have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      linarith
    have hmax_pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hm_r_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hM_lt : M * ((m + 1 : ℕ) : ℝ) < (m : ℝ) * M' := by
      calc
        M * ((m + 1 : ℕ) : ℝ) ≤ max M 1 * ((m + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left M 1) hmp1_pos.le
        _ ≤ max M 1 * (2 * (m : ℝ)) := mul_le_mul_of_nonneg_left hmp1_le hmax_pos.le
        _ < (2 * max M 1 + 1) * (m : ℝ) := by nlinarith
        _ = (m : ℝ) * M' := by ring
    exact lt_trans hM_lt hm_lt_enum
  · intro hfreq
    have hnonneg := ProbabilityTheory.lowerAsymptoticDensity_nonneg S
    by_contra hne
    have hd_pos : 0 < ProbabilityTheory.lowerAsymptoticDensity S :=
      lt_of_le_of_ne hnonneg (Ne.symm hne)
    set d := ProbabilityTheory.lowerAsymptoticDensity S
    have hev : ∀ᶠ l : ℕ in Filter.atTop,
        d / 2 < ((Set.Iic l ∩ S).ncard : ℝ) / (l : ℝ) := by
      refine Filter.eventually_lt_of_lt_liminf ?_ hbdd
      rw [← ProbabilityTheory.lowerAsymptoticDensity_eq_liminf_Iic_div]
      linarith
    rcases Filter.eventually_atTop.mp hev with ⟨N₀, hN₀⟩
    rcases hfreq (2 / d) (max N₀ 1) with ⟨j, hj_ge, hj_gt⟩
    have hj_pos : 1 ≤ j := le_trans (le_max_right _ _) hj_ge
    have ha_ge : N₀ ≤ supportEnum S j :=
      le_trans (le_trans (le_max_left _ _) hj_ge) (hmono.id_le j)
    have ha_pos : (0 : ℝ) < (supportEnum S j : ℝ) := by
      exact_mod_cast lt_of_lt_of_le (by omega : 0 < j) (hmono.id_le j)
    have h1 := hN₀ (supportEnum S j) ha_ge
    rw [ncard_Iic_inter_supportEnum_eq hS_inf j, lt_div_iff₀ ha_pos] at h1
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < ((j + 1 : ℕ) : ℝ))] at hj_gt
    have hmul := mul_lt_mul_of_pos_left hj_gt (by positivity : 0 < d / 2)
    have hcancel : (d / 2) * (2 / d * ((j + 1 : ℕ) : ℝ)) = ((j + 1 : ℕ) : ℝ) := by
      field_simp
    linarith

/-- Index-normalized variant of `lowerAsymptoticDensity_eq_zero_iff_limsup_enum_div_top`: for an
infinite support $S \subseteq \mathbb{N}$, $\underline{d}(S) = 0$ is equivalent to
$\limsup_{j \to \infty} a_j / j = \infty$. -/
theorem lowerAsymptoticDensity_eq_zero_iff_limsup_enum_div_nat_top {S : Set ℕ}
    (hS_inf : S.Infinite) :
    ProbabilityTheory.lowerAsymptoticDensity S = 0 ↔
      Filter.limsup (fun j : ℕ ↦ (((supportEnum S j : ℝ) / (j : ℝ) : ℝ) : EReal))
        Filter.atTop = ⊤ := by
  rw [lowerAsymptoticDensity_eq_zero_iff_limsup_enum_div_top hS_inf,
    limsup_coe_ereal_eq_top_iff, limsup_coe_ereal_eq_top_iff]
  constructor
  · intro h M J
    rcases h M (max J 1) with ⟨j, hj, hgt⟩
    have hj1 : 1 ≤ j := le_trans (le_max_right _ _) hj
    refine ⟨j, le_trans (le_max_left _ _) hj, lt_of_lt_of_le hgt ?_⟩
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by exact_mod_cast hj1)
      (by exact_mod_cast Nat.le_succ j)
  · intro h M J
    rcases h (2 * max M 1) (max J 1) with ⟨j, hj, hgt⟩
    have hj1 : 1 ≤ j := le_trans (le_max_right _ _) hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
    have hjp1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    refine ⟨j, le_trans (le_max_left _ _) hj, ?_⟩
    rw [lt_div_iff₀ hj_pos] at hgt
    rw [lt_div_iff₀ hjp1_pos]
    have hjp1_le : ((j + 1 : ℕ) : ℝ) ≤ 2 * (j : ℝ) := by
      push_cast; have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
      linarith
    have hmax_pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    calc
      M * ((j + 1 : ℕ) : ℝ) ≤ max M 1 * ((j + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left M 1) hjp1_pos.le
      _ ≤ max M 1 * (2 * (j : ℝ)) := mul_le_mul_of_nonneg_left hjp1_le hmax_pos.le
      _ = 2 * max M 1 * (j : ℝ) := by ring
      _ < (supportEnum S j : ℝ) := hgt

/-- Logarithmic upper bounds $g_j \le d \log_b a_j + C$ on consecutive support gaps imply eventual
subpower bounds $g_j \le a_j^\varepsilon$ for every $\varepsilon > 0$. -/
theorem eventually_supportGap_le_rpow {S : Set ℕ} (hS_inf : S.Infinite) {b d : ℕ} {C : ℝ}
    (hgap : ∀ᶠ j in Filter.atTop,
      (supportGap S j : ℝ) ≤ (d : ℝ) * Real.logb (b : ℝ) (supportEnum S j : ℝ) + C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in Filter.atTop, (supportGap S j : ℝ) ≤ (supportEnum S j : ℝ) ^ ε := by
  have hmono : StrictMono (supportEnum S) := fun x y hxy ↦ by
    rw [supportEnum_def, supportEnum_def]; exact Nat.nth_strictMono hS_inf hxy
  let A : ℝ := (d : ℝ) / Real.log (b : ℝ)
  let L₀ : ℝ := max 1 ((4 / ε ^ 2) * (|A| + |C| + 1))
  let J₀ : ℕ := Nat.ceil (Real.exp L₀) + 1
  filter_upwards [hgap, Filter.eventually_ge_atTop J₀] with j hj_gap hj_ge
  have ha_gt_exp : Real.exp L₀ < (supportEnum S j : ℝ) := by
    calc
      Real.exp L₀ ≤ (Nat.ceil (Real.exp L₀) : ℝ) := Nat.le_ceil _
      _ < (J₀ : ℝ) := by simp [J₀]
      _ ≤ (j : ℝ) := by exact_mod_cast hj_ge
      _ ≤ (supportEnum S j : ℝ) := by exact_mod_cast hmono.id_le j
  have ha_pos : 0 < (supportEnum S j : ℝ) := lt_trans (Real.exp_pos L₀) ha_gt_exp
  set L := Real.log (supportEnum S j : ℝ)
  have hL_ge : L₀ ≤ L := by
    rw [← Real.log_exp L₀]; exact Real.log_le_log (Real.exp_pos L₀) ha_gt_exp.le
  have hL_one : 1 ≤ L := le_trans (le_max_left _ _) hL_ge
  have hL_nonneg : 0 ≤ L := by linarith
  have hquad_le_rpow : (ε ^ 2 / 4) * L ^ 2 ≤ (supportEnum S j : ℝ) ^ ε := by
    rw [Real.rpow_def_of_pos ha_pos, mul_comm L ε]
    have hexp_half : 1 + ε * L / 2 ≤ Real.exp (ε * L / 2) := by
      linarith [Real.add_one_le_exp (ε * L / 2)]
    have hexp_sq : (1 + ε * L / 2) ^ 2 ≤ Real.exp (ε * L) := by
      calc
        (1 + ε * L / 2) ^ 2 ≤ (Real.exp (ε * L / 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hexp_half 2
        _ = Real.exp (ε * L / 2) * Real.exp (ε * L / 2) := sq _
        _ = Real.exp (ε * L / 2 + ε * L / 2) := (Real.exp_add _ _).symm
        _ = Real.exp (ε * L) := by ring_nf
    exact (show (ε ^ 2 / 4) * L ^ 2 ≤ (1 + ε * L / 2) ^ 2 by nlinarith).trans hexp_sq
  have hlin_le_quad : A * L + C ≤ (ε ^ 2 / 4) * L ^ 2 := by
    have hcoef_ge : (4 / ε ^ 2) * (|A| + |C| + 1) ≤ L := le_trans (le_max_right _ _) hL_ge
    have hmul_L : |A| + |C| + 1 ≤ (ε ^ 2 / 4) * L := by
      have hε4 : 0 < ε ^ 2 / 4 := by positivity
      have := mul_le_mul_of_nonneg_left hcoef_ge hε4.le
      have hcancel : (ε ^ 2 / 4) * (4 / ε ^ 2) = 1 := by field_simp
      linarith [show (ε ^ 2 / 4) * ((4 / ε ^ 2) * (|A| + |C| + 1)) = |A| + |C| + 1 by
        rw [← mul_assoc, hcancel, one_mul]]
    have hAL_bound : A * L ≤ |A| * L := mul_le_mul_of_nonneg_right (le_abs_self A) hL_nonneg
    have hC_bound : C ≤ |C| * L :=
      (le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg C) hL_one)
    have hAL : A * L + C ≤ (|A| + |C| + 1) * L := by linarith
    have hsq : (|A| + |C| + 1) * L ≤ (ε ^ 2 / 4) * L ^ 2 := by
      calc
        (|A| + |C| + 1) * L ≤ ((ε ^ 2 / 4) * L) * L :=
          mul_le_mul_of_nonneg_right hmul_L hL_nonneg
        _ = (ε ^ 2 / 4) * L ^ 2 := by ring
    exact hAL.trans hsq
  have hlogb_eq : (d : ℝ) * Real.logb (b : ℝ) (supportEnum S j : ℝ) + C = A * L + C := by
    simp only [A, L, Real.logb]; ring
  exact (hj_gap.trans (hlogb_eq ▸ hlin_le_quad)).trans hquad_le_rpow

/-- Logarithmic upper bounds $g_j \le d \log_b a_j + C$ imply
$\lim_{j \to \infty} \frac{\log g_j}{\log a_j} = 0$, i.e., $a_{j+1} - a_j = a_j^{o(1)}$. -/
theorem tendsto_log_supportGap_div_log_supportEnum {S : Set ℕ} (hS_inf : S.Infinite) {b d : ℕ}
    {C : ℝ}
    (hgap : ∀ᶠ j in Filter.atTop,
      (supportGap S j : ℝ) ≤ (d : ℝ) * Real.logb (b : ℝ) (supportEnum S j : ℝ) + C) :
    Filter.Tendsto
      (fun j : ℕ ↦ Real.log (supportGap S j : ℝ) / Real.log (supportEnum S j : ℝ))
      Filter.atTop (nhds 0) := by
  have hmono : StrictMono (supportEnum S) := fun x y hxy ↦ by
    rw [supportEnum_def, supportEnum_def]; exact Nat.nth_strictMono hS_inf hxy
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases Filter.eventually_atTop.mp (eventually_supportGap_le_rpow hS_inf hgap (half_pos hε))
    with ⟨J₀, hJ₀⟩
  refine ⟨max J₀ 2, fun j hj ↦ ?_⟩
  have hj_J : J₀ ≤ j := le_trans (le_max_left _ _) hj
  have hj_2 : 2 ≤ j := le_trans (le_max_right _ _) hj
  have hgap_pos : 1 ≤ supportGap S j := by
    rw [supportGap_def]
    have hlt := hmono (Nat.lt_add_one j)
    omega
  have ha_ge_2 : 2 ≤ supportEnum S j := le_trans hj_2 (hmono.id_le j)
  have ha_pos : (0 : ℝ) < (supportEnum S j : ℝ) := by
    exact_mod_cast (by omega : 0 < supportEnum S j)
  have hloga_pos : 0 < Real.log (supportEnum S j : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < supportEnum S j))
  have hratio_nn : 0 ≤ Real.log (supportGap S j : ℝ) / Real.log (supportEnum S j : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hgap_pos)) hloga_pos.le
  have hlog_le : Real.log (supportGap S j : ℝ) ≤ (ε / 2) * Real.log (supportEnum S j : ℝ) := by
    rw [← Real.log_rpow ha_pos]
    exact Real.log_le_log (by exact_mod_cast (by omega : 0 < supportGap S j)) (hJ₀ j hj_J)
  have hratio_le : Real.log (supportGap S j : ℝ) / Real.log (supportEnum S j : ℝ) ≤ ε / 2 :=
    (div_le_iff₀ hloga_pos).mpr hlog_le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hratio_nn]
  linarith

end Papers.arxiv_2606_24972
