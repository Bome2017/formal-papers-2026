module

public import Papers.arxiv_2611_11550.ExactRank
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Exact Regularized Rank Formula for Symmetric Spaces and Algebras

This file completes the proof of the exact regularized rank formula for full-support symmetric
matrix spaces (`thm:exactspace`) and finite-dimensional commutative unital algebras
(`cor:algebraexact`) from Section 5 of `arXiv:2611.11550v1` (*Linear bound for commuting matrix
algebra II* by Caihua Luo, Xu Song, and Yilin Zeng, CC0 1.0). All results are proved under
standard Lean axioms.

## Main Results

* `regMaxRank_eq_of_isSymmetricMatSpace` (`thm:exactspace`):
  exact formula $\rho_{\mathbb{F}}(S) = \sum_i \sqrt{a_i b_i}$ for full-support symmetric
  matrix spaces over an infinite field.
* `regPairingRank_eq_sum_sqrt` (`cor:algebraexact`):
  exact formula $\widetilde{g}_{\mathbb{F}}(R) = \sum_i \sqrt{a_i b_i}$ for nonzero
  finite-dimensional commutative unital algebras over an infinite field.
-/

public section

noncomputable section

namespace Papers.arxiv_2611_11550

section MultinomialCount

/-- Number of words `I : Fin N → Fin s` with letter multiplicities `k : Fin s → ℕ` equals the
multinomial coefficient `Nat.multinomial Finset.univ k`. -/
theorem card_words_with_counts {s N : ℕ} (k : Fin s → ℕ) (hk : ∑ i : Fin s, k i = N) :
    (Finset.univ.filter (fun I : Fin N → Fin s ↦
        ∀ i : Fin s, (Finset.univ.filter (fun ν ↦ I ν = i)).card = k i)).card =
      Nat.multinomial Finset.univ k := by
  classical
  let κ : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm k
  let P : MvPolynomial (Fin s) ℕ := (∑ i : Fin s, MvPolynomial.X i) ^ N
  have hR : P = ∑ I : Fin N → Fin s,
      ∏ i : Fin s, (MvPolynomial.X i : MvPolynomial (Fin s) ℕ) ^
        (Finset.univ.filter (fun ν : Fin N ↦ I ν = i)).card := by
    change (∑ i : Fin s, (MvPolynomial.X i : MvPolynomial (Fin s) ℕ)) ^ N = _
    rw [Finset.sum_pow']
    have hpi : Fintype.piFinset (fun _ : Fin N ↦ (Finset.univ : Finset (Fin s))) = Finset.univ := by
      ext I; simp
    rw [hpi]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hfib := Finset.prod_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin N))) (t := (Finset.univ : Finset (Fin s)))
      (g := I) (fun ν _ ↦ Finset.mem_univ (I ν))
      (fun ν ↦ (MvPolynomial.X (I ν) : MvPolynomial (Fin s) ℕ))
    rw [← hfib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_congr rfl (fun ν hν ↦ by rw [(Finset.mem_filter.mp hν).2])]
    rw [Finset.prod_const]
  have hcL : P.coeff κ = Nat.multinomial Finset.univ k := by
    change ((∑ i : Fin s, MvPolynomial.X i : MvPolynomial (Fin s) ℕ) ^ N).coeff κ = _
    rw [MvPolynomial.coeff_sum_X_pow_of_fintype]
    have hκ_sum : κ.sum (fun _ m ↦ m) = N := by
      rw [Finsupp.sum_of_support_subset κ (Finset.subset_univ _) _ (fun _ _ ↦ rfl)]
      simpa [κ] using hk
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hκ_sum h)]
    have hmult := Finsupp.multinomial_eq_of_support_subset (f := κ)
      (s := (Finset.univ : Finset (Fin s))) (Finset.subset_univ _)
    rw [hmult]
    rfl
  have hcR : P.coeff κ =
      (Finset.univ.filter (fun I : Fin N → Fin s ↦
        ∀ i : Fin s, (Finset.univ.filter (fun ν ↦ I ν = i)).card = k i)).card := by
    change (MvPolynomial.coeffAddMonoidHom κ) P = _
    rw [hR, map_sum, Finset.card_filter]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    change (∏ i : Fin s, (MvPolynomial.X i : MvPolynomial (Fin s) ℕ) ^
        (Finset.univ.filter (fun ν : Fin N ↦ I ν = i)).card).coeff κ = _
    rw [MvPolynomial.coeff_prod_X_pow]
    let cI : Fin s → ℕ := fun i ↦ (Finset.univ.filter (fun ν : Fin N ↦ I ν = i)).card
    have hiff : κ = Finsupp.indicator Finset.univ (fun i _ ↦ cI i) ↔ ∀ i : Fin s, cI i = k i := by
      constructor
      · intro heq i
        have h := congrArg (fun d : Fin s →₀ ℕ ↦ d i) heq
        simpa [κ, Finsupp.indicator_apply] using h.symm
      · intro h
        ext i
        simp [κ, Finsupp.indicator_apply, h i]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rfl
  exact hcR.symm.trans hcL

end MultinomialCount

section StirlingBounds

private theorem factorial_le_stirling_upper {n : ℕ} (hn : 1 ≤ n) :
    (Nat.factorial n : ℝ) ≤ Real.exp 1 * Real.sqrt n * (n / Real.exp 1) ^ n := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn
  subst hm
  have hle : Stirling.stirlingSeq (m + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at hle
  have hden_pos :
      0 < Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
    positivity
  have h1 : (Nat.factorial (m + 1) : ℝ) ≤
      (Real.exp 1 / Real.sqrt 2) *
        (Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) :=
    (div_le_iff₀ hden_pos).mp hle
  have hsqrt : Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) = Real.sqrt 2 * Real.sqrt ((m + 1 : ℕ) : ℝ) :=
    Real.sqrt_mul (by norm_num) _
  have h2 : (Real.exp 1 / Real.sqrt 2) *
      (Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) =
      Real.exp 1 * Real.sqrt ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
    rw [hsqrt]
    have hs2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hs2]
  linarith

private theorem factorial_le_stirling_upper_max {n : ℕ} :
    (Nat.factorial n : ℝ) ≤
      Real.exp 1 * Real.sqrt (max n 1) * ((max (n : ℝ) 1) / Real.exp 1) ^ n := by
  by_cases hn : n = 0
  · subst hn
    have hmax1 : max (0 : ℝ) 1 = 1 := by norm_num
    simp only [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, hmax1, Real.sqrt_one, mul_one,
      pow_zero]
    have h1 : (1 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    exact h1
  · have hpos : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hmax_nat : max (n : ℝ) 1 = (n : ℝ) := max_eq_left (by exact_mod_cast hpos)
    rw [hmax_nat]
    exact factorial_le_stirling_upper hpos

end StirlingBounds

section ExactRankFormula

open Filter

/-- **Exact regularized rank formula (`thm:exactspace`)**: over an infinite field, for a nonzero
finite-dimensional space `U` and a full-support symmetric matrix space
`S ⊆ Hom_F(U, U*)`, the regularized maximum rank equals `∑ i, √(a_i b_i)`, where `(a_i, b_i)`
are the canonical block dimensions of `S`. -/
theorem regMaxRank_eq_of_isSymmetricMatSpace {F U : Type*} [Field F] [Infinite F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U] (hU : 0 < Module.finrank F U)
    {S : Submodule F (U →ₗ[F] Module.Dual F U)} (hFull : HasFullSupport S)
    (hSym : IsSymmetricMatSpace S) :
    let Fl := canonicalSlopeFiltration S hFull hU (by rw [Subspace.dual_finrank_eq]; exact hU)
    regMaxRank S =
      ∑ i : Fin Fl.len, Real.sqrt ((Fl.blockCodDim i : ℝ) * (Fl.blockDomDim i : ℝ)) := by
  intro Fl
  let s : ℕ := Fl.len
  have hs_pos : 0 < s := Fl.len_pos hU
  let a : Fin s → ℕ := Fl.blockCodDim
  let b : Fin s → ℕ := Fl.blockDomDim
  let c : Fin s → ℝ := fun i ↦ Real.sqrt ((a i : ℝ) * (b i : ℝ))
  let E : ℝ := ∑ i : Fin s, c i
  have hSne : S ≠ ⊥ := by
    intro hbot
    obtain ⟨v, hv0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hU
    have hker := ((hasFullSupport_iff S).mp hFull).1 v fun s hs ↦ by
      rw [hbot, Submodule.mem_bot] at hs
      simp [hs]
    exact hv0 hker
  have hupper : regMaxRank S ≤ E := by
    refine le_of_tendsto (tendsto_regMaxRank hSne) ?_
    filter_upwards with q
    have hcov := SlopeFiltration.maxRank_matSpaceTensorPow_le Fl q
    have hE_nonneg : 0 ≤ E := Finset.sum_nonneg fun i _ ↦ Real.sqrt_nonneg _
    have hqpos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    calc (maxRank (matSpaceTensorPow S q) : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ))
        ≤ (E ^ (q + 1)) ^ (1 / ((q + 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hcov (by positivity)
      _ = E := by
            rw [← Real.rpow_natCast E (q + 1), ← Real.rpow_mul hE_nonneg]
            push_cast
            have hmul : ((q : ℝ) + 1) * ((q : ℝ) + 1)⁻¹ = 1 :=
              mul_inv_cancel₀ hqpos.ne'
            rw [one_div, hmul, Real.rpow_one]
  have hc_pos : ∀ i : Fin s, 0 < c i := fun i ↦
    Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (Fl.blockCodDim_pos i))
      (Nat.cast_pos.mpr (Fl.blockDomDim_pos i)))
  have hE_pos : 0 < E := by
    let i0 : Fin s := ⟨0, hs_pos⟩
    exact Finset.sum_pos (fun i _ ↦ hc_pos i) ⟨i0, Finset.mem_univ i0⟩
  have ha_rev : ∀ i : Fin s, a i = b (Fin.rev i) := fun i ↦
    hSym.blockCodDim_eq_blockDomDim_rev hFull hU i
  have hb_rev : ∀ i : Fin s, b i = a (Fin.rev i) := fun i ↦ by
    simpa [Fin.rev_rev] using (ha_rev (Fin.rev i)).symm
  have hc_rev : ∀ i : Fin s, c (Fin.rev i) = c i := fun i ↦ by
    dsimp [c]
    rw [ha_rev (Fin.rev i), Fin.rev_rev, hb_rev (Fin.rev i), Fin.rev_rev, mul_comm]
  let p : Fin s → ℝ := fun i ↦ c i / E
  have hp_pos : ∀ i : Fin s, 0 < p i := fun i ↦ div_pos (hc_pos i) hE_pos
  have hp_rev : ∀ i : Fin s, p (Fin.rev i) = p i := fun i ↦ by
    dsimp [p]; rw [hc_rev i]
  have hp_sum : ∑ i : Fin s, p i = 1 := by
    dsimp [p]
    rw [← Finset.sum_div, div_self hE_pos.ne']
  let i0 : Fin s := ⟨0, hs_pos⟩
  let m0 : ℕ → Fin s → ℕ := fun K i ↦
    if i = i0 then K - ∑ j ∈ Finset.univ.erase i0, ⌊p j * K⌋₊ else ⌊p i * K⌋₊
  have hm0_sum_erase : ∀ K : ℕ, ∑ j ∈ Finset.univ.erase i0, ⌊p j * K⌋₊ ≤ K := fun K ↦ by
    have hreal : (∑ j ∈ Finset.univ.erase i0, (⌊p j * K⌋₊ : ℝ)) ≤ (K : ℝ) := by
      calc (∑ j ∈ Finset.univ.erase i0, (⌊p j * K⌋₊ : ℝ))
          ≤ ∑ j ∈ Finset.univ.erase i0, p j * K :=
              Finset.sum_le_sum fun j _ ↦ Nat.floor_le (by positivity)
        _ = (∑ j ∈ Finset.univ.erase i0, p j) * K := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ j : Fin s, p j) * K := by
              refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg K)
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                fun j _ _ ↦ (hp_pos j).le
        _ = K := by rw [hp_sum, one_mul]
    exact_mod_cast hreal
  have hm0_sum : ∀ K : ℕ, ∑ i : Fin s, m0 K i = K := fun K ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0)]
    have her : ∑ j ∈ Finset.univ.erase i0, m0 K j =
        ∑ j ∈ Finset.univ.erase i0, ⌊p j * K⌋₊ := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp [m0, (Finset.mem_erase.mp hj).1]
    simp only [m0, ↓reduceIte, her]
    exact Nat.sub_add_cancel (hm0_sum_erase K)
  have hm0_lim : ∀ i : Fin s, Tendsto (fun K : ℕ ↦ (m0 K i : ℝ) / K) atTop (nhds (p i)) := by
    have hfl_lim : ∀ j : Fin s, Tendsto (fun K : ℕ ↦ (⌊p j * K⌋₊ : ℝ) / K) atTop (nhds (p j)) := by
      intro j
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun K : ℕ ↦ p j - 1 / (K : ℝ)) (h := fun _ ↦ p j) ?_ tendsto_const_nhds ?_ ?_
      · have h0 : Tendsto (fun K : ℕ ↦ (1 : ℝ) / K) atTop (nhds 0) :=
          tendsto_one_div_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.sub h0
      · filter_upwards [eventually_ge_atTop 1] with K hK
        have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
        have hlt := Nat.lt_floor_add_one (p j * K)
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hKpos]
        linarith
      · filter_upwards [eventually_ge_atTop 1] with K hK
        have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
        rw [div_le_iff₀ hKpos]
        exact Nat.floor_le (by positivity)
    intro i
    by_cases hi : i = i0
    · subst hi
      have heq : ∀ᶠ K : ℕ in atTop,
          (m0 K i0 : ℝ) / K = 1 - ∑ j ∈ Finset.univ.erase i0, (⌊p j * K⌋₊ : ℝ) / K := by
        filter_upwards [eventually_ge_atTop 1] with K hK
        have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
        have hsub : (m0 K i0 : ℝ) = (K : ℝ) - ∑ j ∈ Finset.univ.erase i0, (⌊p j * K⌋₊ : ℝ) := by
          simp only [m0, ↓reduceIte]
          rw [Nat.cast_sub (hm0_sum_erase K), Nat.cast_sum]
        rw [hsub, sub_div, div_self hKpos.ne', Finset.sum_div]
      have hsum_lim : Tendsto (fun K : ℕ ↦ 1 - ∑ j ∈ Finset.univ.erase i0, (⌊p j * K⌋₊ : ℝ) / K)
          atTop (nhds (1 - ∑ j ∈ Finset.univ.erase i0, p j)) :=
        tendsto_const_nhds.sub (tendsto_finsetSum _ fun j _ ↦ hfl_lim j)
      have hp0 : 1 - ∑ j ∈ Finset.univ.erase i0, p j = p i0 := by
        have h := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i0)
        linarith [hp_sum]
      rw [hp0] at hsum_lim
      exact hsum_lim.congr' (heq.mono fun _ h ↦ h.symm)
    · exact (hfl_lim i).congr (fun K ↦ by simp [m0, hi])
  let n : ℕ → Fin s → ℕ := fun K i ↦ m0 K i + m0 K (Fin.rev i)
  have hn_sum : ∀ K : ℕ, ∑ i : Fin s, n K i = 2 * K := fun K ↦ by
    dsimp [n]
    rw [Finset.sum_add_distrib, hm0_sum K]
    have hrev_sum : ∑ i : Fin s, m0 K (Fin.rev i) = ∑ i : Fin s, m0 K i :=
      Equiv.sum_comp Fin.revPerm (m0 K)
    rw [hrev_sum, hm0_sum K, two_mul]
  have hn_lim : ∀ i : Fin s,
      Tendsto (fun K : ℕ ↦ (n K i : ℝ) / (2 * K : ℝ)) atTop (nhds (p i)) := by
    intro i
    have heq : ∀ K : ℕ, (n K i : ℝ) / (2 * K : ℝ) =
        ((m0 K i : ℝ) / K + (m0 K (Fin.rev i) : ℝ) / K) / 2 := fun K ↦ by
      dsimp [n]; push_cast; ring
    simp_rw [heq]
    have hlim := ((hm0_lim i).add (hm0_lim (Fin.rev i))).div_const 2
    simpa [hp_rev i] using hlim
  have hlow_seq : ∀ K : ℕ, 1 ≤ K →
      (1 / 2 : ℝ) * (Real.exp 1 * Real.sqrt (2 * K + 1)) ^ (-(s : ℝ)) *
        (∏ i : Fin s, (p i / max ((n K i : ℝ) / (2 * K : ℝ)) (1 / (2 * K : ℝ))) ^ (n K i)) *
        E ^ (2 * K) ≤ (maxRank (matSpaceTensorPow S (2 * K - 1)) : ℝ) := by
    intro K hK
    let N : ℕ := 2 * K
    have hN_pos : 0 < N := by omega
    have hq_succ : (2 * K - 1) + 1 = N := by omega
    let WSet : Finset (Fin ((2 * K - 1) + 1) → Fin s) :=
      Finset.univ.filter (fun I ↦ ∀ i : Fin s, (Finset.univ.filter (fun ν ↦ I ν = i)).card = n K i)
    have hdim_match : ∀ I ∈ WSet,
        (∏ ν : Fin ((2 * K - 1) + 1), Fl.blockCodDim (I ν)) =
          ∏ ν : Fin ((2 * K - 1) + 1), Fl.blockDomDim (I ν) := by
      intro I hI
      have hcnt : ∀ i : Fin s, (Finset.univ.filter (fun ν ↦ I ν = i)).card = n K i :=
        (Finset.mem_filter.mp hI).2
      have hprod_a : (∏ ν, a (I ν)) = ∏ i : Fin s, a i ^ n K i := by
        have hfib := Finset.prod_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (Fin ((2 * K - 1) + 1))))
          (t := (Finset.univ : Finset (Fin s)))
          (g := I) (fun ν _ ↦ Finset.mem_univ (I ν)) (fun ν ↦ a (I ν))
        rw [← hfib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Finset.prod_congr rfl (fun ν hν ↦ by rw [(Finset.mem_filter.mp hν).2])]
        rw [Finset.prod_const, hcnt i]
      have hprod_b : (∏ ν, b (I ν)) = ∏ i : Fin s, b i ^ n K i := by
        have hfib := Finset.prod_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (Fin ((2 * K - 1) + 1))))
          (t := (Finset.univ : Finset (Fin s)))
          (g := I) (fun ν _ ↦ Finset.mem_univ (I ν)) (fun ν ↦ b (I ν))
        rw [← hfib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Finset.prod_congr rfl (fun ν hν ↦ by rw [(Finset.mem_filter.mp hν).2])]
        rw [Finset.prod_const, hcnt i]
      change (∏ ν, a (I ν)) = ∏ ν, b (I ν)
      rw [hprod_a, hprod_b]
      have hsplit_a : (∏ i : Fin s, a i ^ n K i) =
          (∏ i : Fin s, a i ^ m0 K i) * (∏ i : Fin s, a i ^ m0 K (Fin.rev i)) := by
        simp_rw [n, pow_add, Finset.prod_mul_distrib]
      have hsplit_b : (∏ i : Fin s, b i ^ n K i) =
          (∏ i : Fin s, b i ^ m0 K i) * (∏ i : Fin s, b i ^ m0 K (Fin.rev i)) := by
        simp_rw [n, pow_add, Finset.prod_mul_distrib]
      have ha_rev_prod : (∏ i : Fin s, a i ^ m0 K (Fin.rev i)) = ∏ i : Fin s, b i ^ m0 K i := by
        refine Finset.prod_equiv Fin.revPerm (fun _ ↦ by simp) fun i _ ↦ ?_
        change a i ^ m0 K (Fin.rev i) = b (Fin.rev i) ^ m0 K (Fin.rev i)
        rw [ha_rev i]
      have hb_rev_prod : (∏ i : Fin s, b i ^ m0 K (Fin.rev i)) = ∏ i : Fin s, a i ^ m0 K i := by
        refine Finset.prod_equiv Fin.revPerm (fun _ ↦ by simp) fun i _ ↦ ?_
        change b i ^ m0 K (Fin.rev i) = a (Fin.rev i) ^ m0 K (Fin.rev i)
        rw [hb_rev i]
      rw [hsplit_a, hsplit_b, ha_rev_prod, hb_rev_prod, mul_comm]
    have hword_ge := SlopeFiltration.maxRank_matSpaceTensorPow_ge_of_wordSet Fl (2 * K - 1)
      WSet hdim_match
    have hterm_eq : ∀ I ∈ WSet,
        (∏ ν : Fin ((2 * K - 1) + 1), Fl.blockDomDim (I ν) : ℝ) =
          ∏ i : Fin s, c i ^ n K i := by
      intro I hI
      have hcnt : ∀ i : Fin s, (Finset.univ.filter (fun ν ↦ I ν = i)).card = n K i :=
        (Finset.mem_filter.mp hI).2
      have hprod_b : (∏ ν, (b (I ν) : ℝ)) = ∏ i : Fin s, (b i : ℝ) ^ n K i := by
        have hfib := Finset.prod_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (Fin ((2 * K - 1) + 1))))
          (t := (Finset.univ : Finset (Fin s)))
          (g := I) (fun ν _ ↦ Finset.mem_univ (I ν)) (fun ν ↦ (b (I ν) : ℝ))
        rw [← hfib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Finset.prod_congr rfl (fun ν hν ↦ by rw [(Finset.mem_filter.mp hν).2])]
        rw [Finset.prod_const, hcnt i]
      have hprod_c : (∏ i : Fin s, c i ^ n K i) = ∏ i : Fin s, (b i : ℝ) ^ n K i := by
        have h1 : (∏ i : Fin s, c i ^ n K i) =
            (∏ i : Fin s, c i ^ m0 K i) * (∏ i : Fin s, c i ^ m0 K (Fin.rev i)) := by
          dsimp only [n]
          simp_rw [pow_add]
          exact Finset.prod_mul_distrib
        have h2 : (∏ i : Fin s, c i ^ m0 K (Fin.rev i)) = ∏ i : Fin s, c i ^ m0 K i := by
          refine Finset.prod_equiv Fin.revPerm (fun _ ↦ by simp) fun i _ ↦ ?_
          change c i ^ m0 K (Fin.rev i) = c (Fin.rev i) ^ m0 K (Fin.rev i)
          rw [hc_rev i]
        have h3 : (∏ i : Fin s, c i ^ m0 K i) * (∏ i : Fin s, c i ^ m0 K i) =
            ∏ i : Fin s, ((a i : ℝ) * (b i : ℝ)) ^ m0 K i := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← mul_pow, ← sq, Real.sq_sqrt (by positivity)]
        have h4 : (∏ i : Fin s, ((a i : ℝ) * (b i : ℝ)) ^ m0 K i) =
            (∏ i : Fin s, (b i : ℝ) ^ m0 K i) * (∏ i : Fin s, (a i : ℝ) ^ m0 K i) := by
          simp_rw [mul_pow]
          rw [Finset.prod_mul_distrib, mul_comm]
        have h5 : (∏ i : Fin s, (a i : ℝ) ^ m0 K i) =
            ∏ i : Fin s, (b i : ℝ) ^ m0 K (Fin.rev i) := by
          rw [← Equiv.prod_comp Fin.revPerm (fun i ↦ (b i : ℝ) ^ m0 K (Fin.rev i))]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          change (a i : ℝ) ^ m0 K i = (b (Fin.rev i) : ℝ) ^ m0 K (Fin.rev (Fin.rev i))
          rw [ha_rev i, Fin.rev_rev]
        have h6 : (∏ i : Fin s, (b i : ℝ) ^ n K i) =
            (∏ i : Fin s, (b i : ℝ) ^ m0 K i) * (∏ i : Fin s, (b i : ℝ) ^ m0 K (Fin.rev i)) := by
          dsimp only [n]
          simp_rw [pow_add]
          exact Finset.prod_mul_distrib
        rw [h1, h2, h3, h4, h5, h6]
      change (∏ ν, (b (I ν) : ℝ)) = _
      rw [hprod_b, hprod_c]
    have hcard : WSet.card = Nat.multinomial Finset.univ (n K) := by
      let eFin : Fin ((2 * K - 1) + 1) ≃ Fin N := finCongr hq_succ
      let WSet' : Finset (Fin N → Fin s) :=
        Finset.univ.filter
          (fun I ↦ ∀ i : Fin s, (Finset.univ.filter (fun ν ↦ I ν = i)).card = n K i)
      have hcard_bij_eq : ∀ {m k : ℕ} (e : Fin m ≃ Fin k)
          (f : Fin m → Fin s) (i : Fin s),
          (Finset.univ.filter (fun x : Fin m ↦ f x = i)).card =
            (Finset.univ.filter (fun y : Fin k ↦ (f ∘ e.symm) y = i)).card := by
        intro m k e f i
        refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
        · intro x hx
          simp [(Finset.mem_filter.mp hx).2]
        · intro x₁ _ x₂ _ h
          exact e.injective h
        · intro y hy
          exact ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩,
            by simp⟩
      have hcard_eq : WSet.card = WSet'.card := by
        refine Finset.card_bij (fun I _ ↦ I ∘ eFin.symm) ?_ ?_ ?_
        · intro I hI
          rw [Finset.mem_filter] at hI ⊢
          refine ⟨Finset.mem_univ _, fun i ↦ ?_⟩
          rw [← hcard_bij_eq eFin I i]
          exact hI.2 i
        · intro I₁ _ I₂ _ h
          funext ν
          simpa using congrFun h (eFin ν)
        · intro J hJ
          refine ⟨J ∘ eFin, ?_, ?_⟩
          · rw [Finset.mem_filter] at hJ ⊢
            refine ⟨Finset.mem_univ _, fun i ↦ ?_⟩
            have hcomp := hcard_bij_eq eFin.symm J i
            rw [Equiv.symm_symm] at hcomp
            rw [← hcomp]
            exact hJ.2 i
          · funext μ; simp
      rw [hcard_eq]
      exact card_words_with_counts (n K) (hn_sum K)
    have hword_real : (Nat.multinomial Finset.univ (n K) : ℝ) * (∏ i : Fin s, c i ^ n K i) ≤
        2 * (maxRank (matSpaceTensorPow S (2 * K - 1)) : ℝ) := by
      have h1 : (∑ I ∈ WSet, (∏ ν : Fin ((2 * K - 1) + 1), Fl.blockDomDim (I ν) : ℝ)) ≤
          2 * (maxRank (matSpaceTensorPow S (2 * K - 1)) : ℝ) := by
        exact_mod_cast hword_ge
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul, hcard] at h1
      exact h1
    have hmult_spec : (Nat.multinomial Finset.univ (n K) : ℝ) *
        (∏ i : Fin s, (Nat.factorial (n K i) : ℝ)) = (Nat.factorial N : ℝ) := by
      have hm := Nat.multinomial_spec Finset.univ (n K)
      rw [hn_sum K, mul_comm] at hm
      exact_mod_cast hm
    have hfac_low : (N / Real.exp 1 : ℝ) ^ N ≤ (Nat.factorial N : ℝ) := by
      have hst := Stirling.le_factorial_stirling N
      have hsqrt_ge : 1 ≤ Real.sqrt (2 * Real.pi * N) := by
        refine Real.one_le_sqrt.mpr ?_
        have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
        have hN2 : (2 : ℝ) ≤ N := by
          have : 2 ≤ N := by omega
          exact_mod_cast this
        nlinarith
      calc (N / Real.exp 1 : ℝ) ^ N
          = 1 * (N / Real.exp 1 : ℝ) ^ N := (one_mul _).symm
        _ ≤ Real.sqrt (2 * Real.pi * N) * (N / Real.exp 1 : ℝ) ^ N :=
            mul_le_mul_of_nonneg_right hsqrt_ge (by positivity)
        _ ≤ (Nat.factorial N : ℝ) := hst
    have hfac_up : (∏ i : Fin s, (Nat.factorial (n K i) : ℝ)) ≤
        (Real.exp 1 * Real.sqrt (2 * K + 1)) ^ s *
          ∏ i : Fin s, ((max (n K i : ℝ) 1) / Real.exp 1) ^ n K i := by
      calc (∏ i : Fin s, (Nat.factorial (n K i) : ℝ))
          ≤ ∏ i : Fin s, (Real.exp 1 * Real.sqrt (max (n K i) 1) *
              ((max (n K i : ℝ) 1) / Real.exp 1) ^ n K i) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
                fun _ _ ↦ factorial_le_stirling_upper_max
        _ = (∏ i : Fin s, (Real.exp 1 * Real.sqrt (max (n K i) 1))) *
              ∏ i : Fin s, ((max (n K i : ℝ) 1) / Real.exp 1) ^ n K i :=
              Finset.prod_mul_distrib
        _ ≤ (∏ _i : Fin s, (Real.exp 1 * Real.sqrt (2 * K + 1))) *
              ∏ i : Fin s, ((max (n K i : ℝ) 1) / Real.exp 1) ^ n K i := by
              refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ by positivity)
              refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
              refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
              have hni_le : n K i ≤ 2 * K := by
                have := Finset.single_le_sum (f := n K) (fun j _ ↦ Nat.zero_le (n K j))
                  (Finset.mem_univ i)
                linarith [hn_sum K]
              have hle : max (n K i) 1 ≤ 2 * K + 1 := max_le (by omega) (by omega)
              exact_mod_cast hle
        _ = (Real.exp 1 * Real.sqrt (2 * K + 1)) ^ s *
              ∏ i : Fin s, ((max (n K i : ℝ) 1) / Real.exp 1) ^ n K i := by
              simp [Finset.prod_const]
    have hprod_pos : 0 < ∏ i : Fin s, (Nat.factorial (n K i) : ℝ) :=
      Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hpref_pos : 0 < Real.exp 1 * Real.sqrt (2 * K + 1) := by positivity
    have hmax_pos : ∀ i : Fin s, 0 < max (n K i : ℝ) 1 / Real.exp 1 := fun _ ↦ by positivity
    have hmult_low : (Real.exp 1 * Real.sqrt (2 * K + 1)) ^ (-(s : ℝ)) *
        (∏ i : Fin s, (p i / max ((n K i : ℝ) / (2 * K : ℝ)) (1 / (2 * K : ℝ))) ^ n K i) *
        E ^ (2 * K) ≤ (Nat.multinomial Finset.univ (n K) : ℝ) * (∏ i : Fin s, c i ^ n K i) := by
      have hNreal : (N : ℝ) = 2 * (K : ℝ) := by dsimp [N]; push_cast; rfl
      have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
      have hdiv_mult : (N / Real.exp 1 : ℝ) ^ N /
          ((Real.exp 1 * Real.sqrt (2 * K + 1)) ^ s *
            ∏ i : Fin s, ((max (n K i : ℝ) 1) / Real.exp 1) ^ n K i) ≤
          (Nat.multinomial Finset.univ (n K) : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        calc (N / Real.exp 1 : ℝ) ^ N
            ≤ (Nat.factorial N : ℝ) := hfac_low
          _ = (Nat.multinomial Finset.univ (n K) : ℝ) *
              (∏ i : Fin s, (Nat.factorial (n K i) : ℝ)) :=
              hmult_spec.symm
          _ ≤ (Nat.multinomial Finset.univ (n K) : ℝ) *
              ((Real.exp 1 * Real.sqrt (2 * K + 1)) ^ s *
                ∏ i : Fin s, ((max (n K i : ℝ) 1) / Real.exp 1) ^ n K i) :=
              mul_le_mul_of_nonneg_left hfac_up (Nat.cast_nonneg _)
      have hid : (N / Real.exp 1 : ℝ) ^ N /
          ((Real.exp 1 * Real.sqrt (2 * K + 1)) ^ s *
            ∏ i : Fin s, ((max (n K i : ℝ) 1) / Real.exp 1) ^ n K i) *
          (∏ i : Fin s, c i ^ n K i) =
          (Real.exp 1 * Real.sqrt (2 * K + 1)) ^ (-(s : ℝ)) *
            (∏ i : Fin s, (p i / max ((n K i : ℝ) / (2 * K : ℝ)) (1 / (2 * K : ℝ))) ^ n K i) *
            E ^ (2 * K) := by
        have hE_eq : E ^ (2 * K) = ∏ i : Fin s, E ^ n K i := by
          rw [Finset.prod_pow_eq_pow_sum, hn_sum K]
        have hN_eq : (N : ℝ) ^ N = ∏ i : Fin s, (N : ℝ) ^ n K i := by
          rw [Finset.prod_pow_eq_pow_sum, hn_sum K]
        have he_eq : (Real.exp 1 : ℝ) ^ N = ∏ i : Fin s, (Real.exp 1 : ℝ) ^ n K i := by
          rw [Finset.prod_pow_eq_pow_sum, hn_sum K]
        have hc_eq : ∀ i : Fin s, c i = p i * E := fun i ↦ (div_mul_cancel₀ (c i) hE_pos.ne').symm
        have hmax_div : ∀ i : Fin s,
            max ((n K i : ℝ) / (2 * K : ℝ)) (1 / (2 * K : ℝ)) = max (n K i : ℝ) 1 / (N : ℝ) := by
          intro i
          rw [← hNreal]
          by_cases hle : (n K i : ℝ) ≤ 1
          · have hle' : (n K i : ℝ) / (N : ℝ) ≤ 1 / (N : ℝ) :=
              div_le_div_of_nonneg_right hle hN_rpos.le
            rw [max_eq_right hle', max_eq_right hle]
          · have hlt : 1 ≤ (n K i : ℝ) := le_of_not_ge hle
            have hlt' : 1 / (N : ℝ) ≤ (n K i : ℝ) / (N : ℝ) :=
              div_le_div_of_nonneg_right hlt hN_rpos.le
            rw [max_eq_left hlt', max_eq_left hlt]
        have hrpow_s : (Real.exp 1 * Real.sqrt (2 * K + 1)) ^ (-(s : ℝ)) =
            ((Real.exp 1 * Real.sqrt (2 * K + 1)) ^ s)⁻¹ := by
          rw [Real.rpow_neg hpref_pos.le, Real.rpow_natCast]
        rw [hrpow_s, div_pow, hN_eq, he_eq, hE_eq]
        simp_rw [div_pow, hc_eq, mul_pow, hmax_div, div_pow]
        have hPmax_ne : (∏ i : Fin s, (max (n K i : ℝ) 1) ^ n K i) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
        have hPe_ne : (∏ i : Fin s, (Real.exp 1) ^ n K i) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
        have hPN_ne : (∏ i : Fin s, (N : ℝ) ^ n K i) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun _ _ ↦ by positivity
        have hS_ne : (Real.exp 1 * Real.sqrt (2 * K + 1)) ^ s ≠ 0 := by positivity
        simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib]
        field_simp [hPmax_ne, hPe_ne, hPN_ne, hS_ne]
      calc (Real.exp 1 * Real.sqrt (2 * K + 1)) ^ (-(s : ℝ)) *
              (∏ i : Fin s, (p i / max ((n K i : ℝ) / (2 * K : ℝ)) (1 / (2 * K : ℝ))) ^ n K i) *
              E ^ (2 * K)
          = (N / Real.exp 1 : ℝ) ^ N /
              ((Real.exp 1 * Real.sqrt (2 * K + 1)) ^ s *
                ∏ i : Fin s, ((max (n K i : ℝ) 1) / Real.exp 1) ^ n K i) *
              (∏ i : Fin s, c i ^ n K i) := hid.symm
        _ ≤ (Nat.multinomial Finset.univ (n K) : ℝ) * (∏ i : Fin s, c i ^ n K i) :=
            mul_le_mul_of_nonneg_right hdiv_mult
              (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hc_pos i).le _)
    linarith [hword_real, hmult_low]
  have hlow_rpow_lim :
      Tendsto (fun K : ℕ ↦
        ((1 / 2 : ℝ) * (Real.exp 1 * Real.sqrt (2 * K + 1)) ^ (-(s : ℝ)) *
          (∏ i : Fin s, (p i / max ((n K i : ℝ) / (2 * K : ℝ)) (1 / (2 * K : ℝ))) ^ n K i) *
          E ^ (2 * K)) ^ (1 / (2 * K : ℝ)))
      atTop (nhds E) := by
    have hhalf_lim : Tendsto (fun K : ℕ ↦ (1 / 2 : ℝ) ^ (1 / (2 * K : ℝ))) atTop (nhds 1) := by
      have hexp : Tendsto (fun K : ℕ ↦ (1 : ℝ) / (2 * (K : ℝ))) atTop (nhds 0) := by
        have h0 := (tendsto_one_div_atTop_nhds_zero_nat :
          Tendsto (fun K : ℕ ↦ (1 : ℝ) / K) atTop (nhds 0)).const_mul (1 / 2 : ℝ)
        simpa [div_eq_mul_inv, mul_comm, mul_assoc] using h0
      simpa [Function.comp_def] using
        (Real.continuousAt_const_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)).tendsto.comp hexp
    have hpref_lim : Tendsto (fun K : ℕ ↦
        ((Real.exp 1 * Real.sqrt (2 * K + 1)) ^ (-(s : ℝ))) ^ (1 / (2 * K : ℝ)))
        atTop (nhds 1) := by
      have heq : ∀ᶠ K : ℕ in atTop,
          ((Real.exp 1 * Real.sqrt (2 * K + 1)) ^ (-(s : ℝ))) ^ (1 / (2 * K : ℝ)) =
            Real.exp (-(s : ℝ) * Real.log (Real.exp 1 * Real.sqrt (2 * K + 1)) / (2 * K : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with K _
        have hpos : 0 < Real.exp 1 * Real.sqrt (2 * K + 1) := by positivity
        rw [← Real.rpow_mul hpos.le, Real.rpow_def_of_pos hpos]
        congr 1; ring
      have harg0 : Tendsto (fun K : ℕ ↦
          -(s : ℝ) * Real.log (Real.exp 1 * Real.sqrt (2 * K + 1)) / (2 * K : ℝ))
          atTop (nhds 0) := by
        have hlog_bound : ∀ K : ℕ, 1 ≤ K →
            0 ≤ Real.log (Real.exp 1 * Real.sqrt (2 * K + 1)) ∧
              Real.log (Real.exp 1 * Real.sqrt (2 * K + 1)) ≤
                1 + 2 * ((2 * (K : ℝ) + 1) ^ (1 / 4 : ℝ)) := by
          intro K _
          have hsq : 1 ≤ Real.sqrt (2 * (K : ℝ) + 1) :=
            Real.one_le_sqrt.mpr (by linarith [show (0 : ℝ) ≤ K from Nat.cast_nonneg K])
          have hge1 : 1 ≤ Real.exp 1 * Real.sqrt (2 * (K : ℝ) + 1) := by
            have := Real.add_one_le_exp (1 : ℝ)
            nlinarith
          refine ⟨Real.log_nonneg hge1, ?_⟩
          rw [Real.log_mul (Real.exp_ne_zero 1) (by positivity), Real.log_exp]
          have hsq_rpow :
              Real.sqrt (2 * (K : ℝ) + 1) = ((2 * (K : ℝ) + 1) ^ (1 / 4 : ℝ)) ^ (2 : ℕ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            norm_num
          rw [hsq_rpow, Real.log_pow]
          have hlin := Real.log_le_sub_one_of_pos
            (x := (2 * (K : ℝ) + 1) ^ (1 / 4 : ℝ)) (by positivity)
          push_cast; linarith
        have hup : Tendsto (fun K : ℕ ↦
            (1 + 2 * ((2 * (K : ℝ) + 1) ^ (1 / 4 : ℝ))) / (2 * K : ℝ)) atTop (nhds 0) := by
          have h1 : Tendsto (fun K : ℕ ↦ (1 : ℝ) / (2 * K : ℝ)) atTop (nhds 0) := by
            have h0 := (tendsto_one_div_atTop_nhds_zero_nat :
              Tendsto (fun K : ℕ ↦ (1 : ℝ) / K) atTop (nhds 0)).const_mul (1 / 2 : ℝ)
            simpa [div_eq_mul_inv, mul_comm, mul_assoc] using h0
          have h2 : Tendsto (fun K : ℕ ↦
              2 * ((2 * (K : ℝ) + 1) ^ (1 / 4 : ℝ)) / (2 * K : ℝ)) atTop (nhds 0) := by
            have hinv : Tendsto (fun K : ℕ ↦ ((2 * (K : ℝ) + 1) / (K : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ))
                atTop (nhds 0) := by
              have hbase : Tendsto (fun K : ℕ ↦ (2 * (K : ℝ) + 1) / (K : ℝ) ^ (4 : ℕ))
                  atTop (nhds 0) := by
                have heq' : ∀ᶠ K : ℕ in atTop,
                    (2 * (K : ℝ) + 1) / (K : ℝ) ^ (4 : ℕ) =
                      2 * ((1 : ℝ) / K) ^ 3 + ((1 : ℝ) / K) ^ 4 := by
                  filter_upwards [eventually_ge_atTop 1] with K hK
                  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
                  field_simp [hKne]
                have hlim' : Tendsto (fun K : ℕ ↦
                    2 * ((1 : ℝ) / K) ^ 3 + ((1 : ℝ) / K) ^ 4) atTop (nhds 0) := by
                  have h0 : Tendsto (fun K : ℕ ↦ (1 : ℝ) / K) atTop (nhds 0) :=
                    tendsto_one_div_atTop_nhds_zero_nat
                  simpa using (tendsto_const_nhds.mul (h0.pow 3)).add (h0.pow 4)
                exact hlim'.congr' (heq'.mono fun _ h ↦ h.symm)
              have hlim0 : Tendsto (fun K : ℕ ↦
                  ((2 * (K : ℝ) + 1) / (K : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ))
                  atTop (nhds ((0 : ℝ) ^ (1 / 4 : ℝ))) :=
                (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).tendsto 0 |>.comp hbase
              rw [Real.zero_rpow (by norm_num)] at hlim0
              exact hlim0
            refine hinv.congr' ?_
            filter_upwards [eventually_ge_atTop 1] with K hK
            have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
            have hdiv : ((2 * (K : ℝ) + 1) / (K : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) =
                (2 * (K : ℝ) + 1) ^ (1 / 4 : ℝ) / ((K : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
              Real.div_rpow (by positivity) (by positivity) (1 / 4 : ℝ)
            rw [hdiv, ← Real.rpow_natCast (K : ℝ) 4, ← Real.rpow_mul hKpos.le]
            norm_num
            ring
          simpa [add_div] using h1.add h2
        have hquo : Tendsto (fun K : ℕ ↦
            Real.log (Real.exp 1 * Real.sqrt (2 * K + 1)) / (2 * K : ℝ)) atTop (nhds 0) := by
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
          · filter_upwards [eventually_ge_atTop 1] with K hK
            exact div_nonneg (hlog_bound K hK).1 (by positivity)
          · filter_upwards [eventually_ge_atTop 1] with K hK
            exact div_le_div_of_nonneg_right (hlog_bound K hK).2 (by positivity)
        have heq_mul : (fun K : ℕ ↦
            -(s : ℝ) * Real.log (Real.exp 1 * Real.sqrt (2 * K + 1)) / (2 * (K : ℝ))) =
            fun K : ℕ ↦
              -(s : ℝ) * (Real.log (Real.exp 1 * Real.sqrt (2 * (K : ℝ) + 1)) / (2 * (K : ℝ))) := by
          ext K; ring
        rw [heq_mul]
        simpa using (tendsto_const_nhds (x := -(s : ℝ))).mul hquo
      simpa [Function.comp_def] using
        (Real.continuous_exp.tendsto 0 |>.comp harg0).congr' (heq.mono fun _ h ↦ h.symm)
    have hprod_lim : Tendsto (fun K : ℕ ↦
        (∏ i : Fin s, (p i / max ((n K i : ℝ) / (2 * K : ℝ)) (1 / (2 * K : ℝ))) ^ n K i) ^
          (1 / (2 * K : ℝ))) atTop (nhds 1) := by
      have hfac_lim : ∀ i : Fin s, Tendsto (fun K : ℕ ↦
          ((p i / max ((n K i : ℝ) / (2 * K : ℝ)) (1 / (2 * K : ℝ))) ^ n K i) ^
            (1 / (2 * K : ℝ))) atTop (nhds 1) := by
        intro i
        have hbase : Tendsto (fun K : ℕ ↦
            p i / max ((n K i : ℝ) / (2 * K : ℝ)) (1 / (2 * K : ℝ))) atTop (nhds 1) := by
          have hden : Tendsto (fun K : ℕ ↦ max ((n K i : ℝ) / (2 * K : ℝ)) (1 / (2 * K : ℝ)))
              atTop (nhds (p i)) := by
            have h0 : Tendsto (fun K : ℕ ↦ (1 : ℝ) / (2 * K : ℝ)) atTop (nhds 0) := by
              have h0' := (tendsto_one_div_atTop_nhds_zero_nat :
                Tendsto (fun K : ℕ ↦ (1 : ℝ) / K) atTop (nhds 0)).const_mul (1 / 2 : ℝ)
              simpa [div_eq_mul_inv, mul_comm, mul_assoc] using h0'
            simpa [max_eq_left (hp_pos i).le] using (hn_lim i).max h0
          have h1 : Tendsto (fun K : ℕ ↦
              (p i) / max ((n K i : ℝ) / (2 * K : ℝ)) (1 / (2 * K : ℝ)))
              atTop (nhds ((p i) / (p i))) :=
            tendsto_const_nhds.div hden (hp_pos i).ne'
          rw [div_self (hp_pos i).ne'] at h1
          exact h1
        have hrpow := hbase.rpow (hn_lim i) (Or.inl one_ne_zero)
        have heq_goal : (fun K : ℕ ↦
            (p i / max ((n K i : ℝ) / (2 * K : ℝ)) (1 / (2 * K : ℝ))) ^
              ((n K i : ℝ) / (2 * K : ℝ))) =
            fun K ↦ ((p i / max ((n K i : ℝ) / (2 * K : ℝ)) (1 / (2 * K : ℝ))) ^ n K i) ^
              (1 / (2 * K : ℝ)) := by
          ext K
          by_cases hK : 1 ≤ K
          · have hpos : 0 ≤ p i / max ((n K i : ℝ) / (2 * K : ℝ)) (1 / (2 * K : ℝ)) := by positivity
            rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]
            congr 1; ring
          · have hK0 : K = 0 := by omega
            subst hK0; simp
        rw [← heq_goal]
        simpa using hrpow
      have htend_fin : ∀ (T : Finset (Fin s)),
          Tendsto (fun K : ℕ ↦ ∏ i ∈ T,
            ((p i / max ((n K i : ℝ) / (2 * K : ℝ)) (1 / (2 * K : ℝ))) ^ n K i) ^
              (1 / (2 * K : ℝ))) atTop (nhds 1) := by
        intro T
        induction T using Finset.induction with
        | empty => simp
        | insert i T hi ih =>
            simp only [Finset.prod_insert hi]
            simpa using (hfac_lim i).mul ih
      have hprod_rpow : ∀ (T : Finset (Fin s)) (g : Fin s → ℝ) (r : ℝ),
          (∀ i ∈ T, 0 ≤ g i) → (∏ i ∈ T, g i) ^ r = ∏ i ∈ T, g i ^ r := by
        intro T g r hg
        induction T using Finset.induction with
        | empty => simp
        | insert i T hi ih =>
            calc (∏ j ∈ insert i T, g j) ^ r
                = (g i * ∏ j ∈ T, g j) ^ r := by rw [Finset.prod_insert hi]
              _ = g i ^ r * (∏ j ∈ T, g j) ^ r :=
                  Real.mul_rpow (hg i (Finset.mem_insert_self i T))
                    (Finset.prod_nonneg fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
              _ = g i ^ r * ∏ j ∈ T, g j ^ r := by
                  rw [ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]
              _ = ∏ j ∈ insert i T, g j ^ r := by symm; exact Finset.prod_insert hi
      have heq_prod : ∀ᶠ K : ℕ in atTop,
          (∏ i : Fin s, (p i / max ((n K i : ℝ) / (2 * K : ℝ)) (1 / (2 * K : ℝ))) ^ n K i) ^
            (1 / (2 * K : ℝ)) =
          ∏ i : Fin s,
            ((p i / max ((n K i : ℝ) / (2 * K : ℝ)) (1 / (2 * K : ℝ))) ^ n K i) ^
              (1 / (2 * K : ℝ)) := by
        filter_upwards with K
        exact hprod_rpow Finset.univ _ _ fun i _ ↦ by positivity
      exact (htend_fin Finset.univ).congr' (heq_prod.mono fun _ h ↦ h.symm)
    have hE_lim : Tendsto (fun K : ℕ ↦ (E ^ (2 * K)) ^ (1 / (2 * K : ℝ))) atTop (nhds E) := by
      have heq : ∀ᶠ K : ℕ in atTop, (E ^ (2 * K)) ^ (1 / (2 * K : ℝ)) = E := by
        filter_upwards [eventually_ge_atTop 1] with K hK
        have hKne : (2 * (K : ℝ)) ≠ 0 := by positivity
        rw [← Real.rpow_natCast E (2 * K), ← Real.rpow_mul hE_pos.le]
        have hmul : ((2 * K : ℕ) : ℝ) * (1 / (2 * (K : ℝ))) = 1 := by
          push_cast; field_simp [hKne]
        rw [hmul, Real.rpow_one]
      exact tendsto_const_nhds.congr' (heq.mono fun _ h ↦ h.symm)
    have hsplit : ∀ᶠ K : ℕ in atTop,
        ((1 / 2 : ℝ) * (Real.exp 1 * Real.sqrt (2 * K + 1)) ^ (-(s : ℝ)) *
          (∏ i : Fin s, (p i / max ((n K i : ℝ) / (2 * K : ℝ)) (1 / (2 * K : ℝ))) ^ n K i) *
          E ^ (2 * K)) ^ (1 / (2 * K : ℝ)) =
        (1 / 2 : ℝ) ^ (1 / (2 * K : ℝ)) *
          ((Real.exp 1 * Real.sqrt (2 * K + 1)) ^ (-(s : ℝ))) ^ (1 / (2 * K : ℝ)) *
          (∏ i : Fin s, (p i / max ((n K i : ℝ) / (2 * K : ℝ)) (1 / (2 * K : ℝ))) ^ n K i) ^
            (1 / (2 * K : ℝ)) *
          (E ^ (2 * K)) ^ (1 / (2 * K : ℝ)) := by
      filter_upwards with K
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)]
    have htot := ((hhalf_lim.mul hpref_lim).mul hprod_lim).mul hE_lim
    simpa using htot.congr' (hsplit.mono fun _ h ↦ h.symm)
  have hsub_tend : Tendsto
      (fun K : ℕ ↦ (maxRank (matSpaceTensorPow S (2 * K - 1)) : ℝ) ^
        (1 / (((2 * K - 1 : ℕ) : ℝ) + 1))) atTop (nhds (regMaxRank S)) := by
    have h2K : Tendsto (fun K : ℕ ↦ 2 * K - 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun m ↦ ⟨m + 1, fun K hK ↦ by omega⟩
    have hc := (tendsto_regMaxRank hSne).comp h2K
    have heq : (fun K : ℕ ↦ (maxRank (matSpaceTensorPow S (2 * K - 1)) : ℝ) ^
        (1 / (((2 * K - 1 : ℕ) : ℝ) + 1))) =
        (fun q ↦ (maxRank (matSpaceTensorPow S q) : ℝ) ^ (1 / ((q + 1 : ℕ) : ℝ))) ∘
          fun K ↦ 2 * K - 1 := by
      ext K; simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
    rw [heq]
    exact hc
  have hlower : E ≤ regMaxRank S := by
    refine le_of_tendsto_of_tendsto hlow_rpow_lim hsub_tend ?_
    filter_upwards [eventually_ge_atTop 1] with K hK
    have heq_exp : (((2 * K - 1 : ℕ) : ℝ) + 1) = (2 * K : ℝ) := by
      have : (2 * K - 1) + 1 = 2 * K := by omega
      exact_mod_cast this
    rw [heq_exp]
    exact Real.rpow_le_rpow (by positivity) (hlow_seq K hK) (by positivity)
  exact le_antisymm hupper hlower

/-- **Exact regularized pairing rank for algebras (`cor:algebraexact`)**: over an infinite field,
every nonzero finite-dimensional commutative unital $\mathbb{F}$-algebra $R$ satisfies
$\widetilde{g}_{\mathbb{F}}(R) = \sum_i \sqrt{a_i b_i}$ for the canonical blocks of $S_R$. -/
theorem regPairingRank_eq_sum_sqrt {F R : Type*} [Field F] [Infinite F]
    [CommRing R] [Algebra F R] [Nontrivial R] [FiniteDimensional F R] :
    let Fl := canonicalSlopeFiltration (pairingSpace F R) (pairingSpace_hasFullSupport F R)
      Module.finrank_pos (by rw [Subspace.dual_finrank_eq]; exact Module.finrank_pos)
    regPairingRank F R =
      ∑ i : Fin Fl.len, Real.sqrt ((Fl.blockCodDim i : ℝ) * (Fl.blockDomDim i : ℝ)) := by
  intro Fl
  rw [← regMaxRank_pairingSpace_eq F R]
  exact regMaxRank_eq_of_isSymmetricMatSpace Module.finrank_pos
    (pairingSpace_hasFullSupport F R) (pairingSpace_isSymmetric F R)

end ExactRankFormula

end Papers.arxiv_2611_11550
