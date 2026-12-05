module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Lobsenz, "Density one for lattice
   point visibility along polynomials with at least two distinct roots", arXiv:2609.06309,
   https://arxiv.org/abs/2609.06309. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06309.Visibility
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.GCD.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Arithmetic Reduction and Greatest Common Divisor Cutoff

Formalizes the arithmetic reduction of invisible lattice points to rational ratios
`F(b) = (r / s) F(a)` with `1 ≤ r < s`, `gcd(r, s) = 1`, and `s ∣ γ_F(a, h)`, together with
the uniform tail bound on `γ_F(a, h) = gcd(|F(a)|, h)`.

## Main declarations

* `Papers.arxiv_2609_06309.exists_record_threshold`: existence of a record threshold `n_F ≥ 1`
  above which `F(a) > max(0, F(1), ..., F(a - 1))`.
* `Papers.arxiv_2609_06309.gcdCutoff`: `γ_F(a, h) = Nat.gcd (F.eval a).natAbs h`.
* `Papers.arxiv_2609_06309.finite_ratio_of_invisible`: reduction of invisible points with
  `a > n_F` to reduced ratios `1 ≤ r < s` with `s ∣ γ_F(a, h)`.
* `Papers.arxiv_2609_06309.exists_gcdCutoff_bound`: uniform upper bound on the density of
  pairs `(a, h) ∈ [1, N]²` with `γ_F(a, h) > M`.

## Source correspondence

* `main_XIV.tex`, Section 2 (`\label{sec:reduction}`,
  `\label{eq:record}`, `\label{eq:finite-ratio}`) and Section 3 (`\label{sec:cutoff}`,
  `\label{lem:tight}`, `\label{eq:large-primes}`).
-/

@[expose] public section

open Filter Polynomial
open scoped Topology

namespace Papers.arxiv_2609_06309

private lemma poly_tendsto_atTop {P : ℝ[X]} (hdeg : 0 < P.natDegree) (hlc : 0 < P.leadingCoeff) :
    Tendsto (fun x : ℝ ↦ P.eval x) atTop atTop := by
  have h1 : (1 : ℝ[X]).degree < P.degree := by
    rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree (by rintro rfl; simp at hdeg)]
    exact Nat.cast_pos.mpr hdeg
  have hpos : 0 < P.leadingCoeff / (1 : ℝ[X]).leadingCoeff := by simpa using hlc
  simpa using Polynomial.div_tendsto_atTop_of_degree_gt' h1 hpos

/-- For every nonconstant real polynomial `F ∈ ℝ[X]` with positive leading coefficient, there
exists `n_F ≥ 1` such that `F(a) > max(0, F(1), ..., F(a - 1))` for all integers `a > n_F`. -/
theorem exists_record_threshold {F : ℝ[X]} (hdeg : 0 < F.natDegree)
    (hlc : 0 < F.leadingCoeff) :
    ∃ n_F : ℕ, 1 ≤ n_F ∧ ∀ a : ℕ, n_F < a →
      0 < F.eval (a : ℝ) ∧ ∀ b : ℕ, 1 ≤ b → b < a → F.eval (b : ℝ) < F.eval (a : ℝ) := by
  have hF_tendsto : Tendsto (fun x : ℝ ↦ F.eval x) atTop atTop :=
    poly_tendsto_atTop hdeg hlc
  have hderiv_pos : ∀ᶠ x : ℝ in atTop, 0 < F.derivative.eval x := by
    rcases Nat.eq_or_lt_of_le hdeg with hd1 | hd2
    · have hF1 : F = C (F.coeff 1) * X + C (F.coeff 0) :=
        Polynomial.eq_X_add_C_of_natDegree_le_one (by omega)
      have hc1 : 0 < F.coeff 1 := by
        simpa [Polynomial.leadingCoeff, ← hd1] using hlc
      have hder : F.derivative = C (F.coeff 1) := by
        rw [hF1]
        simp
      refine Filter.Eventually.of_forall fun x ↦ ?_
      simpa [hder] using hc1
    · have hd_deg : 0 < F.derivative.natDegree := by
        rw [Polynomial.natDegree_derivative]
        omega
      have hd_lc : 0 < F.derivative.leadingCoeff := by
        rw [Polynomial.leadingCoeff_derivative]
        have hd_cast : (0 : ℝ) < (F.natDegree : ℝ) := Nat.cast_pos.mpr hdeg
        positivity
      exact (poly_tendsto_atTop hd_deg hd_lc).eventually_gt_atTop 0
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp hderiv_pos
  let B : ℕ := max 1 (Nat.ceil B₀ + 1)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hmono : StrictMonoOn F.eval (Set.Ici (B : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici (B : ℝ)) F.continuous.continuousOn fun x hx ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hx
    rw [Polynomial.deriv]
    refine hB₀ x ?_
    have hB0_le : B₀ ≤ (Nat.ceil B₀ : ℝ) := Nat.le_ceil B₀
    have hB_ge : (Nat.ceil B₀ + 1 : ℕ) ≤ B := le_max_right _ _
    have hB_cast : ((Nat.ceil B₀ + 1 : ℕ) : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr hB_ge
    push_cast at hB_cast
    linarith
  let M₀ : ℝ := max 0 ((Finset.Icc 1 B).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hB1⟩⟩
    fun b : ℕ ↦ F.eval (b : ℝ))
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp (hF_tendsto.eventually_gt_atTop M₀)
  let n_F : ℕ := max B (Nat.ceil A₀ + 1)
  have hn1 : 1 ≤ n_F := hB1.trans (le_max_left _ _)
  refine ⟨n_F, hn1, fun a ha ↦ ?_⟩
  have hBn : B ≤ n_F := le_max_left _ _
  have haB : (B : ℝ) < (a : ℝ) := Nat.cast_lt.mpr (lt_of_le_of_lt hBn ha)
  have haA : A₀ ≤ (a : ℝ) := by
    have h1 : A₀ ≤ (Nat.ceil A₀ : ℝ) := Nat.le_ceil A₀
    have h2 : (Nat.ceil A₀ + 1 : ℕ) ≤ a := (lt_of_le_of_lt (le_max_right _ _) ha).le
    have h3 : ((Nat.ceil A₀ + 1 : ℕ) : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr h2
    push_cast at h3
    linarith
  have hFa_gt_M : M₀ < F.eval (a : ℝ) := hA₀ (a : ℝ) haA
  refine ⟨lt_of_le_of_lt (le_max_left _ _) hFa_gt_M, fun b hb1 hba ↦ ?_⟩
  by_cases hbB : b ≤ B
  · have hmem : b ∈ Finset.Icc 1 B := Finset.mem_Icc.mpr ⟨hb1, hbB⟩
    have hle_sup : F.eval (b : ℝ) ≤
        (Finset.Icc 1 B).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hB1⟩⟩ fun k : ℕ ↦ F.eval (k : ℝ) :=
      Finset.le_sup' (fun k : ℕ ↦ F.eval (k : ℝ)) hmem
    exact lt_of_le_of_lt (hle_sup.trans (le_max_right _ _)) hFa_gt_M
  · push Not at hbB
    exact hmono (Set.mem_Ici.mpr (Nat.cast_le.mpr hbB.le)) (Set.mem_Ici.mpr haB.le)
      (Nat.cast_lt.mpr hba)

/-- Integer specialization of `exists_record_threshold`. -/
theorem exists_record_threshold_int {F : ℤ[X]} (hdeg : 0 < F.natDegree)
    (hlc : 0 < F.leadingCoeff) :
    ∃ n_F : ℕ, 1 ≤ n_F ∧ ∀ a : ℕ, n_F < a →
      0 < F.eval (a : ℤ) ∧ ∀ b : ℕ, 1 ≤ b → b < a → F.eval (b : ℤ) < F.eval (a : ℤ) := by
  let FR : ℝ[X] := F.map (Int.castRingHom ℝ)
  have hFRdeg : 0 < FR.natDegree := by
    rwa [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
  have hFRlc : 0 < FR.leadingCoeff := by
    rw [Polynomial.leadingCoeff,
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective,
      Polynomial.coeff_map, Int.coe_castRingHom]
    exact Int.cast_pos.mpr hlc
  obtain ⟨n_F, hn1, hrec⟩ := exists_record_threshold hFRdeg hFRlc
  refine ⟨n_F, hn1, fun a ha ↦ ?_⟩
  obtain ⟨hposR, hltR⟩ := hrec a ha
  refine ⟨?_, fun b hb1 hba ↦ ?_⟩
  · have : (0 : ℝ) < ((F.eval (a : ℤ) : ℤ) : ℝ) := by simpa [FR] using hposR
    exact Int.cast_pos.mp this
  · have : ((F.eval (b : ℤ) : ℤ) : ℝ) < ((F.eval (a : ℤ) : ℤ) : ℝ) := by
      simpa [FR] using hltR b hb1 hba
    exact Int.cast_lt.mp this

/-- Columns `a ≤ n_F` contribute at most `n_F * N` points to `invisibleSet F N`. -/
theorem card_invisibleSet_le_threshold (F : ℤ[X]) (n_F N : ℕ) :
    ((invisibleSet F N).filter fun p ↦ p.1 ≤ n_F).card ≤ n_F * N := by
  have hsub : ((invisibleSet F N).filter fun p ↦ p.1 ≤ n_F) ⊆
      Finset.Icc 1 n_F ×ˢ Finset.Icc 1 N := by
    intro p hp
    rw [Finset.mem_filter, mem_invisibleSet] at hp
    rcases hp with ⟨⟨hp1, hp2, _⟩, han⟩
    rw [Finset.mem_Icc] at hp1
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp1.1, han⟩, hp2⟩
  calc ((invisibleSet F N).filter fun p ↦ p.1 ≤ n_F).card
      ≤ (Finset.Icc 1 n_F ×ˢ Finset.Icc 1 N).card := Finset.card_le_card hsub
    _ = n_F * N := by simp

/-- The greatest common divisor `γ_F(a, h) = gcd(|F(a)|, h)`. -/
def gcdCutoff (F : ℤ[X]) (a h : ℕ) : ℕ :=
  Nat.gcd (F.eval (a : ℤ)).natAbs h

/-- Unfolding lemma for `gcdCutoff`. -/
lemma gcdCutoff_def (F : ℤ[X]) (a h : ℕ) :
    gcdCutoff F a h = Nat.gcd (F.eval (a : ℤ)).natAbs h :=
  rfl

/-- `gcdCutoff F a h` divides `h`. -/
lemma gcdCutoff_dvd_right (F : ℤ[X]) (a h : ℕ) : gcdCutoff F a h ∣ h :=
  Nat.gcd_dvd_right _ _

/-- `gcdCutoff F a h` divides `(F.eval (a : ℤ)).natAbs`. -/
lemma gcdCutoff_dvd_left (F : ℤ[X]) (a h : ℕ) :
    gcdCutoff F a h ∣ (F.eval (a : ℤ)).natAbs :=
  Nat.gcd_dvd_left _ _

/-- Every invisible lattice point `(a, h)` with `a > n_F` satisfies `F(b) = (r / s) F(a)` for some
`1 ≤ b < a` and reduced fraction `1 ≤ r < s` with `s ∣ γ_F(a, h)`. -/
theorem finite_ratio_of_invisible {F : ℤ[X]} {n_F a h : ℕ}
    (hrec : ∀ u : ℕ, n_F < u →
      0 < F.eval (u : ℤ) ∧ ∀ b : ℕ, 1 ≤ b → b < u → F.eval (b : ℤ) < F.eval (u : ℤ))
    (hinv : IsInvisible F a h) (ha : n_F < a) :
    ∃ r s : ℕ, 1 ≤ r ∧ r < s ∧ Nat.Coprime r s ∧ s ∣ gcdCutoff F a h ∧
      ∃ b : ℕ, 1 ≤ b ∧ b < a ∧
        (F.map (Int.castRingHom ℝ)).eval (b : ℝ) =
          ((r : ℝ) / (s : ℝ)) * (F.map (Int.castRingHom ℝ)).eval (a : ℝ) := by
  have ha_pos : 1 ≤ a := hinv.1
  have hh_pos : 1 ≤ h := hinv.2.1
  obtain ⟨hFa_pos, hFb_lt⟩ := hrec a ha
  obtain ⟨b, k, hb_pos, hk_pos, hba, t, hta, htb⟩ :=
    (isInvisible_iff_exists_blocks ha_pos hh_pos hFa_pos.ne').mp hinv
  have hFb_lt_Fa : F.eval (b : ℤ) < F.eval (a : ℤ) := hFb_lt b hb_pos hba
  have hrelQ : (h : ℚ) * ((F.eval (b : ℤ) : ℤ) : ℚ) =
      (k : ℚ) * ((F.eval (a : ℤ) : ℤ) : ℚ) := by
    rw [hta, htb]
    ring
  have hrelZ : (h : ℤ) * F.eval (b : ℤ) = (k : ℤ) * F.eval (a : ℤ) := by
    exact_mod_cast hrelQ
  have hFb_pos : 0 < F.eval (b : ℤ) := by
    have hprod_pos : (0 : ℤ) < (k : ℤ) * F.eval (a : ℤ) :=
      mul_pos (Int.natCast_pos.mpr hk_pos) hFa_pos
    rw [← hrelZ] at hprod_pos
    exact pos_of_mul_pos_right hprod_pos (Int.natCast_nonneg h)
  let fa := (F.eval (a : ℤ)).natAbs
  let fb := (F.eval (b : ℤ)).natAbs
  have hfa_cast : (fa : ℤ) = F.eval (a : ℤ) := Int.natAbs_of_nonneg hFa_pos.le
  have hfb_cast : (fb : ℤ) = F.eval (b : ℤ) := Int.natAbs_of_nonneg hFb_pos.le
  have hfb_pos : 0 < fb := Int.natAbs_pos.mpr hFb_pos.ne'
  have hfb_lt_fa : fb < fa := by
    have : (fb : ℤ) < (fa : ℤ) := by linarith
    exact Int.ofNat_lt.mp this
  have hrelN : h * fb = k * fa := by
    have : ((h * fb : ℕ) : ℤ) = ((k * fa : ℕ) : ℤ) := by
      push_cast
      rw [hfa_cast, hfb_cast]
      exact hrelZ
    exact Int.ofNat_inj.mp this
  let γ := gcdCutoff F a h
  have hγ_pos : 0 < γ := Nat.gcd_pos_of_pos_right fa hh_pos
  have hγ_fa : γ ∣ fa := gcdCutoff_dvd_left F a h
  have hγ_h : γ ∣ h := gcdCutoff_dvd_right F a h
  have hcop : Nat.Coprime (fa / γ) (h / γ) := Nat.coprime_div_gcd_div_gcd hγ_pos
  have hrel_div : (h / γ) * fb = k * (fa / γ) := by
    apply Nat.eq_of_mul_eq_mul_left hγ_pos
    calc γ * ((h / γ) * fb) = (γ * (h / γ)) * fb := by ring
      _ = h * fb := by rw [Nat.mul_div_cancel' hγ_h]
      _ = k * fa := hrelN
      _ = k * (γ * (fa / γ)) := by rw [Nat.mul_div_cancel' hγ_fa]
      _ = γ * (k * (fa / γ)) := by ring
  have hdvd_fb : (fa / γ) ∣ fb :=
    hcop.dvd_of_dvd_mul_left ⟨k, by rw [hrel_div]; ring⟩
  obtain ⟨j, hfb_eq⟩ := hdvd_fb
  have hfa_div_pos : 0 < fa / γ := Nat.div_pos (Nat.le_of_dvd (by omega) hγ_fa) hγ_pos
  have hj_pos : 1 ≤ j := by
    by_contra hj0
    simp [show j = 0 by omega] at hfb_eq
    omega
  have hj_lt : j < γ := by
    by_contra hjge
    push Not at hjge
    have : fa ≤ fb := by
      calc fa = γ * (fa / γ) := (Nat.mul_div_cancel' hγ_fa).symm
        _ ≤ j * (fa / γ) := Nat.mul_le_mul_right _ hjge
        _ = fb := by rw [hfb_eq]; ring
    omega
  let g := Nat.gcd j γ
  let r := j / g
  let s := γ / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right j hγ_pos
  have hg_j : g ∣ j := Nat.gcd_dvd_left j γ
  have hg_γ : g ∣ γ := Nat.gcd_dvd_right j γ
  have hr_pos : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd (by omega) hg_j) hg_pos
  have hrs : r < s := by
    by_contra hrge
    push Not at hrge
    have : γ ≤ j := by
      calc γ = g * s := (Nat.mul_div_cancel' hg_γ).symm
        _ ≤ g * r := Nat.mul_le_mul_left g hrge
        _ = j := Nat.mul_div_cancel' hg_j
    omega
  have hcop_rs : Nat.Coprime r s := Nat.coprime_div_gcd_div_gcd hg_pos
  have hs_dvd : s ∣ γ := Nat.div_dvd_of_dvd hg_γ
  refine ⟨r, s, hr_pos, hrs, hcop_rs, hs_dvd, b, hb_pos, hba, ?_⟩
  have hfb_s : fb * s = r * fa := by
    apply Nat.eq_of_mul_eq_mul_left hg_pos
    calc g * (fb * s) = fb * (g * s) := by ring
      _ = (j * (fa / γ)) * γ := by rw [hfb_eq, Nat.mul_div_cancel' hg_γ]; ring
      _ = j * ((fa / γ) * γ) := by ring
      _ = (g * r) * fa := by rw [Nat.div_mul_cancel hγ_fa, Nat.mul_div_cancel' hg_j]
      _ = g * (r * fa) := by ring
  have hs0 : (s : ℝ) ≠ 0 := by
    have : 0 < s := lt_of_le_of_lt (Nat.zero_le r) hrs
    positivity
  have hR_eq : (F.map (Int.castRingHom ℝ)).eval (b : ℝ) * (s : ℝ) =
      (r : ℝ) * (F.map (Int.castRingHom ℝ)).eval (a : ℝ) := by
    have h_eval : ∀ n : ℕ,
        (F.map (Int.castRingHom ℝ)).eval (n : ℝ) = ((F.eval (n : ℤ) : ℤ) : ℝ) := by
      intro n
      have hn : (n : ℝ) = Int.castRingHom ℝ (n : ℤ) := by simp
      rw [Polynomial.eval_map, hn, Polynomial.eval₂_hom]
      rfl
    rw [h_eval b, h_eval a]
    have hfbR : ((F.eval (b : ℤ) : ℤ) : ℝ) = (fb : ℝ) := by exact_mod_cast hfb_cast.symm
    have hfaR : ((F.eval (a : ℤ) : ℤ) : ℝ) = (fa : ℝ) := by exact_mod_cast hfa_cast.symm
    rw [hfbR, hfaR]
    exact_mod_cast hfb_s
  rw [div_mul_eq_mul_div, eq_div_iff hs0]
  exact hR_eq

/-! ### Section 3: The GCD cutoff bound (`lem:tight`) -/

private lemma card_root_mod_prime_le {F : ℤ[X]} {p : ℕ} (hp : Nat.Prime p)
    (hndvd : ¬ ∀ i : ℕ, (p : ℤ) ∣ F.coeff i) (N : ℕ) :
    ((Finset.Icc 1 N).filter fun a : ℕ ↦ (p : ℤ) ∣ (F.eval (a : ℤ) : ℤ)).card ≤
      F.natDegree * (N / p + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  let Fp : (ZMod p)[X] := F.map (Int.castRingHom (ZMod p))
  have hFp0 : Fp ≠ 0 := by
    intro h0
    apply hndvd
    intro i
    have hcoeff : Fp.coeff i = 0 := by simp [h0]
    simp only [Fp, Polynomial.coeff_map, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
      at hcoeff
    exact hcoeff
  have hroots_card : Fp.roots.toFinset.card ≤ F.natDegree := by
    calc Fp.roots.toFinset.card ≤ Fp.roots.card := Multiset.toFinset_card_le _
      _ ≤ Fp.natDegree := Polynomial.card_roots' Fp
      _ ≤ F.natDegree := Polynomial.natDegree_map_le
  let f : ZMod p × ℕ → ℕ := fun rq ↦ rq.2 * p + rq.1.val
  have hsurj : ((Finset.Icc 1 N).filter fun a : ℕ ↦ (p : ℤ) ∣ (F.eval (a : ℤ) : ℤ)) ⊆
      (Fp.roots.toFinset ×ˢ Finset.range (N / p + 1)).image f := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_Icc] at ha
    rcases ha with ⟨⟨ha1, haN⟩, hdvd⟩
    have hroot : (a : ZMod p) ∈ Fp.roots.toFinset := by
      have ha_cast : (a : ZMod p) = Int.castRingHom (ZMod p) (a : ℤ) := by simp
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hFp0, Polynomial.IsRoot,
        Polynomial.eval_map, ha_cast, Polynomial.eval₂_hom]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    have hq_mem : a / p ∈ Finset.range (N / p + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right haN))
    refine Finset.mem_image.mpr ⟨((a : ZMod p), a / p),
      Finset.mem_product.mpr ⟨hroot, hq_mem⟩, ?_⟩
    dsimp [f]
    rw [ZMod.val_natCast, mul_comm (a / p) p, Nat.div_add_mod]
  calc ((Finset.Icc 1 N).filter fun a : ℕ ↦ (p : ℤ) ∣ (F.eval (a : ℤ) : ℤ)).card
      ≤ ((Fp.roots.toFinset ×ˢ Finset.range (N / p + 1)).image f).card := Finset.card_le_card hsurj
    _ ≤ (Fp.roots.toFinset ×ˢ Finset.range (N / p + 1)).card := Finset.card_image_le
    _ = Fp.roots.toFinset.card * (N / p + 1) := by simp
    _ ≤ F.natDegree * (N / p + 1) := Nat.mul_le_mul_right _ hroots_card

private lemma card_dvd_prime_Icc_le (p N : ℕ) (hp : 0 < p) :
    ((Finset.Icc 1 N).filter fun h ↦ p ∣ h).card ≤ N / p := by
  have hsub : ((Finset.Icc 1 N).filter fun h ↦ p ∣ h) ⊆
      (Finset.Icc 1 (N / p)).image (fun m ↦ p * m) := by
    intro h hh
    rw [Finset.mem_filter, Finset.mem_Icc] at hh
    rcases hh with ⟨⟨hh1, hhN⟩, ⟨m, rfl⟩⟩
    refine Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · by_contra hm0
      simp [show m = 0 by omega] at hh1
    · exact (Nat.le_div_iff_mul_le hp).mpr (by linarith)
  calc ((Finset.Icc 1 N).filter fun h ↦ p ∣ h).card
      ≤ ((Finset.Icc 1 (N / p)).image (fun m ↦ p * m)).card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 (N / p)).card := Finset.card_image_le
    _ = N / p := by simp

/-- Prime-divisibility count in `[1, N]²`: for a prime `p` not dividing all coefficients of `F`,
at most `deg F * (N / p + 1) * (N / p)` pairs `(a, h) ∈ [1, N]²` satisfy `p ∣ γ_F(a, h)`. -/
theorem card_gcdCutoff_prime_sharp_le {F : ℤ[X]} {p : ℕ} (hp : Nat.Prime p)
    (hndvd : ¬ ∀ i : ℕ, (p : ℤ) ∣ F.coeff i) (N : ℕ) :
    (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun q ↦ p ∣ gcdCutoff F q.1 q.2).card : ℝ) ≤
      (F.natDegree : ℝ) * ((N : ℝ) / (p : ℝ) + 1) * ((N : ℝ) / (p : ℝ)) := by
  have hsub : ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun q ↦ p ∣ gcdCutoff F q.1 q.2) ⊆
      ((Finset.Icc 1 N).filter fun a : ℕ ↦ (p : ℤ) ∣ (F.eval (a : ℤ) : ℤ)) ×ˢ
        ((Finset.Icc 1 N).filter fun h ↦ p ∣ h) := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_product] at hq
    rcases hq with ⟨⟨hq1, hq2⟩, hdvd⟩
    have hdvd1 : p ∣ (F.eval (q.1 : ℤ)).natAbs := dvd_trans hdvd (gcdCutoff_dvd_left F q.1 q.2)
    have hdvd2 : p ∣ q.2 := dvd_trans hdvd (gcdCutoff_dvd_right F q.1 q.2)
    have hdvd1Z : (p : ℤ) ∣ F.eval (q.1 : ℤ) := Int.ofNat_dvd_left.mpr hdvd1
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hq1, hdvd1Z⟩,
      Finset.mem_filter.mpr ⟨hq2, hdvd2⟩⟩
  have hcardN : ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun q ↦ p ∣ gcdCutoff F q.1 q.2).card ≤
      F.natDegree * (N / p + 1) * (N / p) := by
    calc ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun q ↦ p ∣ gcdCutoff F q.1 q.2).card
        ≤ (((Finset.Icc 1 N).filter fun a : ℕ ↦ (p : ℤ) ∣ (F.eval (a : ℤ) : ℤ)) ×ˢ
            ((Finset.Icc 1 N).filter fun h ↦ p ∣ h)).card := Finset.card_le_card hsub
      _ = ((Finset.Icc 1 N).filter fun a : ℕ ↦ (p : ℤ) ∣ (F.eval (a : ℤ) : ℤ)).card *
            ((Finset.Icc 1 N).filter fun h ↦ p ∣ h).card := Finset.card_product _ _
      _ ≤ (F.natDegree * (N / p + 1)) * (N / p) :=
            Nat.mul_le_mul (card_root_mod_prime_le hp hndvd N) (card_dvd_prime_Icc_le p N hp.pos)
  have hdivR : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) := Nat.cast_div_le
  calc (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun q ↦ p ∣ gcdCutoff F q.1 q.2).card : ℝ)
      ≤ (F.natDegree * (N / p + 1) * (N / p) : ℕ) := Nat.cast_le.mpr hcardN
    _ = (F.natDegree : ℝ) * (((N / p : ℕ) : ℝ) + 1) * ((N / p : ℕ) : ℝ) := by
          push_cast; ring
    _ ≤ (F.natDegree : ℝ) * ((N : ℝ) / (p : ℝ) + 1) * ((N : ℝ) / (p : ℝ)) := by gcongr

private lemma card_dvd_gcdCutoff_prime_le {F : ℤ[X]} {p : ℕ} (hp : Nat.Prime p)
    (hndvd : ¬ ∀ i : ℕ, (p : ℤ) ∣ F.coeff i) (N : ℕ) :
    (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun q ↦ p ∣ gcdCutoff F q.1 q.2).card : ℝ) ≤
      2 * (F.natDegree : ℝ) * ((N : ℝ) / (p : ℝ)) ^ 2 := by
  have hsub : ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun q ↦ p ∣ gcdCutoff F q.1 q.2) ⊆
      ((Finset.Icc 1 N).filter fun a : ℕ ↦ (p : ℤ) ∣ (F.eval (a : ℤ) : ℤ)) ×ˢ
        ((Finset.Icc 1 N).filter fun h ↦ p ∣ h) := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_product] at hq
    rcases hq with ⟨⟨hq1, hq2⟩, hdvd⟩
    have hdvd1 : p ∣ (F.eval (q.1 : ℤ)).natAbs := dvd_trans hdvd (gcdCutoff_dvd_left F q.1 q.2)
    have hdvd2 : p ∣ q.2 := dvd_trans hdvd (gcdCutoff_dvd_right F q.1 q.2)
    have hdvd1Z : (p : ℤ) ∣ F.eval (q.1 : ℤ) := Int.ofNat_dvd_left.mpr hdvd1
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hq1, hdvd1Z⟩,
      Finset.mem_filter.mpr ⟨hq2, hdvd2⟩⟩
  by_cases hpN : p ≤ N
  · have hdiv_pos : 1 ≤ N / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
    have hcardN : ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun q ↦ p ∣ gcdCutoff F q.1 q.2).card ≤
        2 * F.natDegree * (N / p) ^ 2 := by
      calc ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun q ↦ p ∣ gcdCutoff F q.1 q.2).card
          ≤ (((Finset.Icc 1 N).filter fun a : ℕ ↦ (p : ℤ) ∣ (F.eval (a : ℤ) : ℤ)) ×ˢ
              ((Finset.Icc 1 N).filter fun h ↦ p ∣ h)).card := Finset.card_le_card hsub
        _ = ((Finset.Icc 1 N).filter fun a : ℕ ↦ (p : ℤ) ∣ (F.eval (a : ℤ) : ℤ)).card *
              ((Finset.Icc 1 N).filter fun h ↦ p ∣ h).card := Finset.card_product _ _
        _ ≤ (F.natDegree * (N / p + 1)) * (N / p) :=
              Nat.mul_le_mul (card_root_mod_prime_le hp hndvd N) (card_dvd_prime_Icc_le p N hp.pos)
        _ ≤ (F.natDegree * (2 * (N / p))) * (N / p) := by
              refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        _ = 2 * F.natDegree * (N / p) ^ 2 := by ring
    have hdivR : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) :=
      Nat.cast_div_le
    calc (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun q ↦ p ∣ gcdCutoff F q.1 q.2).card : ℝ)
        ≤ (2 * F.natDegree * (N / p) ^ 2 : ℕ) := Nat.cast_le.mpr hcardN
      _ = 2 * (F.natDegree : ℝ) * ((N / p : ℕ) : ℝ) ^ 2 := by push_cast; ring
      _ ≤ 2 * (F.natDegree : ℝ) * ((N : ℝ) / (p : ℝ)) ^ 2 := by
            gcongr
  · push Not at hpN
    have hemp :
        ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun q ↦ p ∣ gcdCutoff F q.1 q.2) = ∅ := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.notMem_empty,
        iff_false, not_and]
      intro ⟨_, ⟨hh1, hhN⟩⟩ hdvd
      have := Nat.le_of_dvd (by omega) (dvd_trans hdvd (gcdCutoff_dvd_right F q.1 q.2))
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity

private lemma sum_Ico_inv_sub (K N : ℕ) (hKN : K ≤ N) :
    ∑ m ∈ Finset.Ico K N, (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) =
      1 / (K : ℝ) - 1 / (N : ℝ) := by
  induction N, hKN using Nat.le_induction with
  | base => simp
  | succ n hkn ih =>
    rw [Finset.sum_Ico_succ_top hkn, ih]
    ring

private lemma sum_inv_sq_Icc_le (K N : ℕ) (hK : 1 ≤ K) :
    ∑ n ∈ Finset.Icc (K + 1) N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (K : ℝ) := by
  by_cases hKN : K + 1 ≤ N
  · have hterm : ∀ n ∈ Finset.Icc (K + 1) N,
        (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      have hn0 : (n : ℝ) ≠ 0 := by linarith
      have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
      rw [div_sub_div _ _ hn1 hn0]
      have hnum : (1 : ℝ) * (n : ℝ) - ((n : ℝ) - 1) * 1 = 1 := by ring
      rw [hnum]
      have hden_pos : (0 : ℝ) < ((n : ℝ) - 1) * (n : ℝ) := by
        have : (0 : ℝ) < (n : ℝ) - 1 := by linarith
        have : (0 : ℝ) < (n : ℝ) := by linarith
        positivity
      exact one_div_le_one_div_of_le hden_pos (by nlinarith)
    have htele : ∑ n ∈ Finset.Icc (K + 1) N, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) =
        1 / (K : ℝ) - 1 / (N : ℝ) := by
      have hIco : Finset.Icc (K + 1) N = Finset.Ico (K + 1) (N + 1) := rfl
      rw [hIco]
      have hcongr : ∑ x ∈ Finset.Ico (K + 1) (N + 1), (1 / ((x : ℝ) - 1) - 1 / (x : ℝ)) =
          ∑ x ∈ Finset.Ico (K + 1) (N + 1), (1 / (((x - 1 : ℕ) : ℝ)) - 1 / (x : ℝ)) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Finset.mem_Ico] at hx
        have hx1 : (((x - 1 : ℕ) : ℝ)) = (x : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_one]
        rw [hx1]
      rw [hcongr]
      have hidx : ∑ x ∈ Finset.Ico (K + 1) (N + 1), (1 / (((x - 1 : ℕ) : ℝ)) - 1 / (x : ℝ)) =
          ∑ m ∈ Finset.Ico K N, (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_nbij' (fun x ↦ x - 1) (fun m ↦ m + 1)
          (fun x hx ↦ by rw [Finset.mem_Ico] at hx ⊢; omega)
          (fun m hm ↦ by rw [Finset.mem_Ico] at hm ⊢; omega)
          (fun x hx ↦ by rw [Finset.mem_Ico] at hx; omega)
          (fun m _ ↦ by omega)
          (fun x hx ↦ by rw [Finset.mem_Ico] at hx; rw [Nat.sub_add_cancel (by omega)])
      rw [hidx, sum_Ico_inv_sub K N (by omega)]
    calc ∑ n ∈ Finset.Icc (K + 1) N, (1 : ℝ) / (n : ℝ) ^ 2
        ≤ ∑ n ∈ Finset.Icc (K + 1) N, (1 / ((n : ℝ) - 1) - 1 / (n : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 1 / (K : ℝ) - 1 / (N : ℝ) := htele
      _ ≤ 1 / (K : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
  · have hemp : Finset.Icc (K + 1) N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity

/-- Tail large-prime bound (`eq:large-primes`): if `1 ≤ K` and no prime `p > K` divides every
coefficient of `F`, then at most `(2 * deg F / K) * N²` pairs `(a, h) ∈ [1, N]²` satisfy
`p ∣ γ_F(a, h)` for some prime `p ∈ [K + 1, N]`. -/
theorem card_exists_large_prime_dvd_gcdCutoff_le {F : ℤ[X]} {K : ℕ} (hK : 1 ≤ K)
    (hK_ndvd : ∀ p : ℕ, K < p → ¬ ∀ i : ℕ, (p : ℤ) ∣ F.coeff i) (N : ℕ) :
    (((((Finset.Icc (K + 1) N).filter Nat.Prime).biUnion fun p ↦
        (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun q ↦ p ∣ gcdCutoff F q.1 q.2).card : ℝ)) ≤
      (2 * (F.natDegree : ℝ) / (K : ℝ)) * (N : ℝ) ^ 2 := by
  let box := Finset.Icc 1 N ×ˢ Finset.Icc 1 N
  let largeP := (Finset.Icc (K + 1) N).filter Nat.Prime
  let badLarge := largeP.biUnion fun p ↦ box.filter fun q ↦ p ∣ gcdCutoff F q.1 q.2
  calc (badLarge.card : ℝ)
      ≤ ∑ p ∈ largeP, ((box.filter fun q ↦ p ∣ gcdCutoff F q.1 q.2).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ p ∈ largeP, (2 * (F.natDegree : ℝ) * ((N : ℝ) / (p : ℝ)) ^ 2) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          rw [Finset.mem_filter, Finset.mem_Icc] at hp
          exact card_dvd_gcdCutoff_prime_le hp.2 (hK_ndvd p (by omega)) N
    _ = 2 * (F.natDegree : ℝ) * (N : ℝ) ^ 2 * ∑ p ∈ largeP, (1 : ℝ) / (p : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          ring
    _ ≤ 2 * (F.natDegree : ℝ) * (N : ℝ) ^ 2 *
          ∑ n ∈ Finset.Icc (K + 1) N, (1 : ℝ) / (n : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ by positivity
    _ ≤ 2 * (F.natDegree : ℝ) * (N : ℝ) ^ 2 * (1 / (K : ℝ)) := by
          refine mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le K N hK) (by positivity)
    _ = (2 * (F.natDegree : ℝ) / (K : ℝ)) * (N : ℝ) ^ 2 := by ring

/-- **GCD cutoff bound (`lem:tight`)**: For every nonzero `F ∈ ℤ[X]` and every `ε > 0`, there
exists `M ≥ 1` such that for all `N ≥ 1`, the proportion of `(a, h) ∈ [1, N]²` with
`γ_F(a, h) > M` is strictly less than `ε`. -/
theorem exists_gcdCutoff_bound {F : ℤ[X]} (hF : F ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ N : ℕ, 1 ≤ N →
      (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ M < gcdCutoff F p.1 p.2).card : ℝ) /
        (N : ℝ) ^ 2 < ε := by
  let d := F.natDegree
  have hlc0 : F.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF
  let K : ℕ := max (F.leadingCoeff.natAbs + 2)
    (Nat.ceil ((4 * (d : ℝ) + 1) / ε) + 2)
  have hK2 : 2 ≤ K := le_trans (by omega : 2 ≤ F.leadingCoeff.natAbs + 2) (le_max_left _ _)
  have hK_ndvd : ∀ p : ℕ, K < p → ¬ ∀ i : ℕ, (p : ℤ) ∣ F.coeff i := by
    intro p hp hall
    have hdvd_lc : p ∣ F.leadingCoeff.natAbs := Int.ofNat_dvd_left.mp (hall d)
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hlc0) hdvd_lc
    have hK_lc : F.leadingCoeff.natAbs + 2 ≤ K := le_max_left _ _
    omega
  have hK_eps : 2 * (d : ℝ) / (K : ℝ) < ε / 2 := by
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_lt_div_iff₀ hK_pos (by positivity)]
    have hK_ge : (4 * (d : ℝ) + 1) / ε ≤ (K : ℝ) := by
      have h1 : (4 * (d : ℝ) + 1) / ε ≤ (Nat.ceil ((4 * (d : ℝ) + 1) / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ((4 * (d : ℝ) + 1) / ε) + 2 : ℕ) ≤ K := le_max_right _ _
      have h3 : ((Nat.ceil ((4 * (d : ℝ) + 1) / ε) + 2 : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr h2
      push_cast at h3
      linarith
    have hmul : 4 * (d : ℝ) + 1 ≤ (K : ℝ) * ε := (div_le_iff₀ hε).mp hK_ge
    linarith
  let PK : Finset ℕ := (Finset.Icc 2 K).filter Nat.Prime
  have hex_E : ∃ E : ℕ, 1 ≤ E ∧ (PK.card : ℝ) * ((1 / 2 : ℝ) ^ E) < ε / 2 := by
    have htend : Tendsto (fun E : ℕ ↦ (PK.card : ℝ) * ((1 / 2 : ℝ) ^ E)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1))
    obtain ⟨E₀, hE₀⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds (half_pos hε)))
    exact ⟨max 1 E₀, le_max_left _ _, hE₀ _ (le_max_right _ _)⟩
  obtain ⟨E, hE1, hE_eps⟩ := hex_E
  let M : ℕ := ∏ p ∈ PK, p ^ (E - 1)
  have hM1 : 1 ≤ M := Finset.one_le_prod fun p hp ↦
    Nat.one_le_pow _ _ (Finset.mem_filter.mp hp).2.pos
  refine ⟨M, hM1, fun N hN1 ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  let box := Finset.Icc 1 N ×ˢ Finset.Icc 1 N
  let largeP := (Finset.Icc (K + 1) N).filter Nat.Prime
  let badLarge := largeP.biUnion fun p ↦ box.filter fun q ↦ p ∣ gcdCutoff F q.1 q.2
  let badSmall := PK.biUnion fun p ↦ box.filter fun q ↦ p ^ E ∣ q.2
  have hcover : (box.filter fun q ↦ M < gcdCutoff F q.1 q.2) ⊆ badLarge ∪ badSmall := by
    intro q hq
    rw [Finset.mem_filter] at hq
    rcases hq with ⟨hq_box, hM_lt⟩
    rw [Finset.mem_union]
    by_cases hlp : ∃ p ∈ largeP, p ∣ gcdCutoff F q.1 q.2
    · obtain ⟨p, hp_mem, hp_dvd⟩ := hlp
      exact Or.inl (Finset.mem_biUnion.mpr ⟨p, hp_mem, Finset.mem_filter.mpr ⟨hq_box, hp_dvd⟩⟩)
    · push Not at hlp
      by_cases hsp : ∃ p ∈ PK, p ^ E ∣ q.2
      · obtain ⟨p, hp_mem, hp_dvd⟩ := hsp
        exact Or.inr (Finset.mem_biUnion.mpr ⟨p, hp_mem, Finset.mem_filter.mpr ⟨hq_box, hp_dvd⟩⟩)
      · push Not at hsp
        exfalso
        have hq2_Icc := (Finset.mem_product.mp hq_box).2
        have hq2_pos : 0 < q.2 := by linarith [(Finset.mem_Icc.mp hq2_Icc).1]
        have hq2_le : q.2 ≤ N := (Finset.mem_Icc.mp hq2_Icc).2
        let γ := gcdCutoff F q.1 q.2
        have hγ_dvd_q2 : γ ∣ q.2 := gcdCutoff_dvd_right F q.1 q.2
        have hγ_pos : 0 < γ := Nat.pos_of_dvd_of_pos hγ_dvd_q2 hq2_pos
        have hγ_dvd_M : γ ∣ M := by
          rw [← Nat.factorization_le_iff_dvd hγ_pos.ne' (by omega)]
          intro p
          by_cases hp_prime : Nat.Prime p
          · by_cases hp_dvd_γ : p ∣ γ
            · have hp_le_N : p ≤ N :=
                Nat.le_trans (Nat.le_of_dvd hγ_pos hp_dvd_γ)
                  (Nat.le_trans (Nat.le_of_dvd hq2_pos hγ_dvd_q2) hq2_le)
              have hp_le_K : p ≤ K := by
                by_contra hpK
                have hp_mem : p ∈ largeP :=
                  Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hp_le_N⟩, hp_prime⟩
                exact hlp p hp_mem hp_dvd_γ
              have hp_PK : p ∈ PK :=
                Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.two_le, hp_le_K⟩, hp_prime⟩
              have hfac_lt : γ.factorization p < E := by
                by_contra hge
                push Not at hge
                have hpE_dvd_γ : p ^ E ∣ γ :=
                  dvd_trans (Nat.pow_dvd_pow p hge) (Nat.ordProj_dvd γ p)
                exact hsp p hp_PK (dvd_trans hpE_dvd_γ hγ_dvd_q2)
              have hM_fac : M.factorization p = E - 1 := by
                dsimp [M]
                rw [Nat.factorization_prod_apply fun r hr ↦
                  pow_ne_zero _ (Finset.mem_filter.mp hr).2.ne_zero]
                rw [Finset.sum_eq_single_of_mem p hp_PK]
                · simp [Nat.factorization_pow, hp_prime.factorization_self]
                · intro r hr hrp
                  simp [Nat.factorization_pow, (Finset.mem_filter.mp hr).2.factorization,
                    Ne.symm hrp]
              omega
            · rw [Nat.factorization_eq_zero_of_not_dvd hp_dvd_γ]
              exact Nat.zero_le _
          · rw [Nat.factorization_eq_zero_of_not_prime _ hp_prime]
            exact Nat.zero_le _
        have hγ_le_M : γ ≤ M := Nat.le_of_dvd (by omega) hγ_dvd_M
        omega
  have hlarge_bound : (badLarge.card : ℝ) ≤ (2 * (d : ℝ) / (K : ℝ)) * (N : ℝ) ^ 2 :=
    card_exists_large_prime_dvd_gcdCutoff_le (by omega) hK_ndvd N
  have hsmall_bound : (badSmall.card : ℝ) ≤ ((PK.card : ℝ) * ((1 / 2 : ℝ) ^ E)) * (N : ℝ) ^ 2 := by
    have heach : ∀ p ∈ PK,
        ((box.filter fun q ↦ p ^ E ∣ q.2).card : ℝ) ≤ ((1 / 2 : ℝ) ^ E) * (N : ℝ) ^ 2 := by
      intro p hp
      have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
      have hsub_p : (box.filter fun q ↦ p ^ E ∣ q.2) ⊆
          Finset.Icc 1 N ×ˢ ((Finset.Icc 1 N).filter fun h ↦ p ^ E ∣ h) := by
        intro q hq
        rw [Finset.mem_filter, Finset.mem_product] at hq
        exact Finset.mem_product.mpr ⟨hq.1.1, Finset.mem_filter.mpr ⟨hq.1.2, hq.2⟩⟩
      have hcard_p : (box.filter fun q ↦ p ^ E ∣ q.2).card ≤ N * (N / p ^ E) := by
        calc (box.filter fun q ↦ p ^ E ∣ q.2).card
            ≤ (Finset.Icc 1 N ×ˢ ((Finset.Icc 1 N).filter fun h ↦ p ^ E ∣ h)).card :=
              Finset.card_le_card hsub_p
          _ = N * ((Finset.Icc 1 N).filter fun h ↦ p ^ E ∣ h).card := by simp
          _ ≤ N * (N / p ^ E) :=
              Nat.mul_le_mul_left N (card_dvd_prime_Icc_le (p ^ E) N (pow_pos hp_prime.pos E))
      have hdivR : ((N / p ^ E : ℕ) : ℝ) ≤ (N : ℝ) / (p : ℝ) ^ E := by
        have := (Nat.cast_div_le : ((N / p ^ E : ℕ) : ℝ) ≤ (N : ℝ) / ((p ^ E : ℕ) : ℝ))
        simpa using this
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
      have hpow_le : (1 : ℝ) / (p : ℝ) ^ E ≤ (1 / 2 : ℝ) ^ E := by
        rw [one_div_pow]
        exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) hp2 E)
      calc ((box.filter fun q ↦ p ^ E ∣ q.2).card : ℝ)
          ≤ (N * (N / p ^ E) : ℕ) := Nat.cast_le.mpr hcard_p
        _ = (N : ℝ) * ((N / p ^ E : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (N : ℝ) * ((N : ℝ) / (p : ℝ) ^ E) := by gcongr
        _ = ((1 : ℝ) / (p : ℝ) ^ E) * (N : ℝ) ^ 2 := by ring
        _ ≤ ((1 / 2 : ℝ) ^ E) * (N : ℝ) ^ 2 := by gcongr
    calc (badSmall.card : ℝ)
        ≤ ∑ p ∈ PK, ((box.filter fun q ↦ p ^ E ∣ q.2).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ PK, ((1 / 2 : ℝ) ^ E) * (N : ℝ) ^ 2 := Finset.sum_le_sum heach
      _ = ((PK.card : ℝ) * ((1 / 2 : ℝ) ^ E)) * (N : ℝ) ^ 2 := by
            simp [mul_assoc]
  have htotal : (((box.filter fun q ↦ M < gcdCutoff F q.1 q.2).card : ℝ)) < ε * (N : ℝ) ^ 2 := by
    have hcard_union : ((box.filter fun q ↦ M < gcdCutoff F q.1 q.2).card : ℝ) ≤
        (badLarge.card : ℝ) + (badSmall.card : ℝ) := by
      have h1 : (box.filter fun q ↦ M < gcdCutoff F q.1 q.2).card ≤ (badLarge ∪ badSmall).card :=
        Finset.card_le_card hcover
      have h2 : (badLarge ∪ badSmall).card ≤ badLarge.card + badSmall.card :=
        Finset.card_union_le _ _
      exact_mod_cast h1.trans h2
    have hsum_eps : 2 * (d : ℝ) / (K : ℝ) + (PK.card : ℝ) * ((1 / 2 : ℝ) ^ E) < ε := by
      linarith
    calc ((box.filter fun q ↦ M < gcdCutoff F q.1 q.2).card : ℝ)
        ≤ (badLarge.card : ℝ) + (badSmall.card : ℝ) := hcard_union
      _ ≤ (2 * (d : ℝ) / (K : ℝ) + (PK.card : ℝ) * ((1 / 2 : ℝ) ^ E)) * (N : ℝ) ^ 2 := by
            linarith
      _ < ε * (N : ℝ) ^ 2 :=
            mul_lt_mul_of_pos_right hsum_eps (sq_pos_of_pos hN_pos)
  exact (div_lt_iff₀ (sq_pos_of_pos hN_pos)).mpr htotal

end Papers.arxiv_2609_06309
