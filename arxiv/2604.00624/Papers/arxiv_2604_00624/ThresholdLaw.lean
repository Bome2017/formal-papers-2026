module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Apollonio, Veronica Tora, Davide
   Vergni, "The Critical Patch Size Problem in Random Graphs", arXiv:2604.00624,
   https://arxiv.org/abs/2604.00624. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Connectivity
public import Papers.arxiv_2604_00624.RandomHabitatConcentration

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DegreeExtremum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Sharp Positivity Threshold and Law of Large Numbers for Random Habitats

This module formalizes Theorem 1 and its survival-threshold corollaries
from Apollonio, Tora, and Vergni (`arXiv:2604.00624`):

1. **Theorem 1(i) (`tendsto_binomialRandom_real_dirichletEigenvalue_pos_one`,
   `tendsto_binomialRandom_real_dirichletEigenvalue_pos_zero`)**: when `s_n ≪ n`, the Erdős–Rényi
   connectivity threshold `p_n^* = \log n / n` is a sharp threshold for
   `\mathbb{P}(\xi_n^{(s_n)} > 0)`:
   - for `p_n / p_n^* ≥ 1 + \epsilon` (`\epsilon > 0`, `s_n ≥ 1`),
     `\mathbb{P}(\xi_n^{(s_n)} > 0) → 1`;
   - for `p_n / p_n^* ≤ 1 - \epsilon` (`\epsilon > 0`), `\mathbb{P}(\xi_n^{(s_n)} > 0) → 0`
     (proved via the Chebyshev second-moment method on non-sink isolated vertices).
2. **Theorem 1(ii) (`tendsto_ae_dirichletEigenvalue_div`,
   `ae_limsup_dirichletEigenvalue_div_le_one`)**:
   - under regime `(b)` (`\lim_n s_n / n < 1` and `\log n ≪ s_n p_n`),
     `\xi_n^{(s_n)} / (s_n p_n) → 1` almost surely;
   - under regime `(a)` (`\log n ≪ (n - s_n) p_n`) or regime `(b)`,
     `\limsup_n (\xi_n^{(s_n)} / (s_n p_n)) ≤ 1` almost surely.
3. **Viability threshold corollaries (`ae_eventually_isHealthy_of_regimeA`,
   `ae_eventually_isDeadly_of_regimeB`)**: sharp survival and extinction regimes around
   `\rho_n^* = s_n p_n`.
-/

namespace Papers.arxiv_2604_00624

public section

open Filter MeasureTheory Measure ProbabilityTheory Real SimpleGraph unitInterval
open scoped BigOperators ENNReal Finset ProbabilityTheory Topology

/-- Totalized Dirichlet eigenvalue returning `0` when all vertices are sinks
(`#S = Fintype.card V`), agreeing with `dirichletEigenvalue G S` whenever
`Nonempty (NonSink V S)`. -/
noncomputable def dirichletEigenvalueOrZero {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) : ℝ :=
  let _ := Classical.propDecidable (Nonempty (NonSink V S))
  if h : Nonempty (NonSink V S) then @dirichletEigenvalue V _ G S h else 0

@[simp]
theorem dirichletEigenvalueOrZero_of_nonempty {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) [h : Nonempty (NonSink V S)] :
    dirichletEigenvalueOrZero G S = dirichletEigenvalue G S := by
  dsimp only [dirichletEigenvalueOrZero]
  exact dite_eq_left h

theorem dirichletEigenvalueOrZero_map {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (S : Finset V) (e : V ≃ W) :
    dirichletEigenvalueOrZero (G.map e.toEmbedding) (S.map e.toEmbedding) =
      dirichletEigenvalueOrZero G S := by
  classical
  by_cases h : Nonempty (NonSink V S)
  · have hW : Nonempty (NonSink W (S.map e.toEmbedding)) :=
      ⟨nonSinkEquivOfEquiv S e (Classical.arbitrary (NonSink V S))⟩
    dsimp only [dirichletEigenvalueOrZero]
    rw [dite_eq_left hW, dite_eq_left h]
    exact dirichletEigenvalue_map G S e
  · have hW : ¬ Nonempty (NonSink W (S.map e.toEmbedding)) := by
      rintro ⟨w⟩
      exact h ⟨(nonSinkEquivOfEquiv S e).symm w⟩
    dsimp only [dirichletEigenvalueOrZero]
    rw [dite_eq_right hW, dite_eq_right h]

/-- Permutation invariance of the `G(Fin n, p)` law of `dirichletEigenvalueOrZero · S` across all
sink sets `S` of equal cardinality `#S = s`. -/
theorem hasLaw_dirichletEigenvalueOrZero_eq_standard {n s : ℕ} (p : unitInterval)
    {S : Finset (Fin n)} (hS : #S = s) :
    Measure.map (fun G : SimpleGraph (Fin n) ↦ dirichletEigenvalueOrZero G S) G(Fin n, p) =
      Measure.map (fun G : SimpleGraph (Fin n) ↦
        dirichletEigenvalueOrZero G (standardSinks n s)) G(Fin n, p) := by
  obtain ⟨perm, hperm⟩ := exists_perm_standardSinks S hS
  have hinv : (G(Fin n, p)).map (SimpleGraph.comap perm.symm) = G(Fin n, p) :=
    map_comap_perm_binomialRandom perm.symm p
  have hcomap_eq : ∀ G : SimpleGraph (Fin n), G.comap perm.symm = G.map perm.toEmbedding := by
    intro G; ext u v
    simp only [SimpleGraph.comap_adj, Equiv.coe_toEmbedding]
    constructor
    · intro hadj
      exact ⟨fun h ↦ hadj.ne (congrArg perm.symm h), perm.symm u, perm.symm v, hadj,
        perm.apply_symm_apply u, perm.apply_symm_apply v⟩
    · rintro ⟨_, a, b, hadj, rfl, rfl⟩
      simpa using hadj
  calc Measure.map (fun G ↦ dirichletEigenvalueOrZero G S) G(Fin n, p)
      = Measure.map (fun G ↦ dirichletEigenvalueOrZero (G.map perm.toEmbedding) (standardSinks n s))
          G(Fin n, p) := by
        congr 1; ext G
        rw [← hperm, dirichletEigenvalueOrZero_map]
    _ = Measure.map ((fun G ↦ dirichletEigenvalueOrZero G (standardSinks n s)) ∘
          SimpleGraph.comap perm.symm) G(Fin n, p) := by
        congr 1; ext G; simp [hcomap_eq]
    _ = Measure.map (fun G ↦ dirichletEigenvalueOrZero G (standardSinks n s))
          ((G(Fin n, p)).map (SimpleGraph.comap perm.symm)) :=
        (Measure.map_map Measurable.of_discrete (measurable_comap perm.symm)).symm
    _ = Measure.map (fun G ↦ dirichletEigenvalueOrZero G (standardSinks n s)) G(Fin n, p) := by
        rw [hinv]

/-! ### 1. Sharp positivity threshold at `p_n^* = \log n / n` (Theorem 1(i)) -/

section SharpThreshold

private lemma tendsto_rpow_neg_div_one_sub {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-c) / (1 - (n : ℝ) ^ (-c))) atTop (nhds 0) := by
  have hr : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-c)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop
  have hden : Tendsto (fun n : ℕ ↦ 1 - (n : ℝ) ^ (-c)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hr
  simpa [Pi.div_def, zero_div] using hr.div hden one_ne_zero

private lemma tendsto_binomialRandom_real_not_connected_zero_above_log
    {p : ℕ → unitInterval} {ε : ℝ} (hε : 0 < ε)
    (hp : ∀ᶠ n : ℕ in atTop, (1 + ε) * (Real.log (n : ℝ) / (n : ℝ)) ≤ (p n : ℝ)) :
    Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | ¬ G.Connected})
      atTop (nhds 0) := by
  let δ₀ : ℝ := min (1 / 4) (ε / (4 * (1 + ε)))
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hδ₀_le_quarter : δ₀ ≤ 1 / 4 := min_le_left _ _
  have hδ₀_le_eps : δ₀ ≤ ε / (4 * (1 + ε)) := min_le_right _ _
  have h1_sub_δ₀ : 1 + ε / 4 ≤ (1 - δ₀) * (1 + ε) := by
    have hmul : δ₀ * (1 + ε) ≤ ε / 4 := by
      calc δ₀ * (1 + ε) ≤ (ε / (4 * (1 + ε))) * (1 + ε) :=
            mul_le_mul_of_nonneg_right hδ₀_le_eps (by positivity)
        _ = ε / 4 := by field_simp [show (1 + ε) ≠ 0 by linarith]
    nlinarith
  let r : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(ε / 4))
  let tail2 : ℕ → ℝ := fun n ↦
    (n : ℝ) * (2 : ℝ) ^ n * Real.exp (-(δ₀ / 4) * (n : ℝ) * Real.log (n : ℝ))
  have hr_lim : Tendsto (fun n : ℕ ↦ r n / (1 - r n)) atTop (nhds 0) :=
    tendsto_rpow_neg_div_one_sub (by positivity)
  have htail2_lim : Tendsto tail2 atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ by dsimp [tail2]; positivity) ?_
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hlog_ev : ∀ᶠ n : ℕ in atTop, (4 / δ₀) * (3 + Real.log 2) ≤ Real.log (n : ℝ) :=
      (tendsto_atTop.mp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)) _
    filter_upwards [hlog_ev, eventually_ge_atTop (3 : ℕ)] with n hln hn3
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have h2pow : (2 : ℝ) ^ n = Real.exp ((n : ℝ) * Real.log 2) := by
      calc (2 : ℝ) ^ n = (Real.exp (Real.log 2)) ^ n := by rw [Real.exp_log (by norm_num)]
        _ = Real.exp ((n : ℝ) * Real.log 2) := (Real.exp_nat_mul _ _).symm
    have hexp_bound : 2 * Real.log (n : ℝ) + (n : ℝ) * Real.log 2 ≤
        (δ₀ / 4) * (n : ℝ) * Real.log (n : ℝ) := by
      have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) :=
        (Real.log_le_sub_one_of_pos hn_pos).trans (by linarith)
      have h2 : (3 + Real.log 2) * (n : ℝ) ≤ (δ₀ / 4) * (n : ℝ) * Real.log (n : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_right hln hn_pos.le
        have hdiv : (4 / δ₀) * (3 + Real.log 2) * (n : ℝ) * (δ₀ / 4) =
            (3 + Real.log 2) * (n : ℝ) := by field_simp [hδ₀_pos.ne']
        nlinarith
      nlinarith
    have hden : (n : ℝ) ^ 2 * (2 : ℝ) ^ n ≤ Real.exp ((δ₀ / 4) * (n : ℝ) * Real.log (n : ℝ)) := by
      calc (n : ℝ) ^ 2 * (2 : ℝ) ^ n
          = Real.exp (2 * Real.log (n : ℝ)) * Real.exp ((n : ℝ) * Real.log 2) := by
            rw [h2pow]
            congr 1
            calc (n : ℝ) ^ (2 : ℕ) = (Real.exp (Real.log (n : ℝ))) ^ (2 : ℕ) := by
                  rw [Real.exp_log hn_pos]
              _ = Real.exp ((2 : ℕ) * Real.log (n : ℝ)) := (Real.exp_nat_mul _ 2).symm
              _ = Real.exp (2 * Real.log (n : ℝ)) := by norm_num
        _ = Real.exp (2 * Real.log (n : ℝ) + (n : ℝ) * Real.log 2) := (Real.exp_add _ _).symm
        _ ≤ Real.exp ((δ₀ / 4) * (n : ℝ) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr hexp_bound
    have hexp_inv : Real.exp (-(δ₀ / 4) * (n : ℝ) * Real.log (n : ℝ)) ≤
        ((n : ℝ) ^ 2 * (2 : ℝ) ^ n)⁻¹ := by
      have heq : -(δ₀ / 4) * (n : ℝ) * Real.log (n : ℝ) =
          -((δ₀ / 4) * (n : ℝ) * Real.log (n : ℝ)) := by ring
      rw [heq, Real.exp_neg]
      exact inv_anti₀ (by positivity) hden
    dsimp [tail2]
    rw [one_div]
    calc (n : ℝ) * (2 : ℝ) ^ n * Real.exp (-(δ₀ / 4) * (n : ℝ) * Real.log (n : ℝ))
        ≤ (n : ℝ) * (2 : ℝ) ^ n * ((n : ℝ) ^ 2 * (2 : ℝ) ^ n)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp_inv (by positivity)
      _ = (n : ℝ)⁻¹ := by
          have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
          have h20 : (2 : ℝ) ^ n ≠ 0 := by positivity
          field_simp [hn0, h20]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa using hr_lim.add htail2_lim)
  have hr_lt1 : ∀ᶠ n : ℕ in atTop, r n < 1 :=
    (tendsto_nhds.mp ((tendsto_rpow_neg_atTop (by positivity : 0 < ε / 4)).comp
      tendsto_natCast_atTop_atTop) (Set.Iio 1) isOpen_Iio zero_lt_one)
  have hlarge : ∀ᶠ n : ℕ in atTop, 4 ≤ δ₀ * (n : ℝ) :=
    (tendsto_atTop.mp ((tendsto_natCast_atTop_atTop.const_mul_atTop hδ₀_pos)) 4)
  filter_upwards [hp, hr_lt1, hlarge, eventually_ge_atTop (4 : ℕ)] with n hpn hr1 hdn4 hn4
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hcard : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  let K : ℕ := Nat.floor (δ₀ * (n : ℝ))
  have hK_le_half : K ≤ n / 2 := by
    have hK_le : (K : ℝ) ≤ δ₀ * (n : ℝ) := Nat.floor_le (by positivity)
    have hK_lt : (K : ℝ) ≤ (n : ℝ) / 4 := by nlinarith
    have hK_nat : 4 * K ≤ n := by exact_mod_cast (by linarith : (4 : ℝ) * (K : ℝ) ≤ (n : ℝ))
    omega
  let term : ℕ → ℝ := fun k ↦ (n.choose k : ℝ) * (1 - (p n : ℝ)) ^ (k * (n - k))
  have hsum_split : ∑ k ∈ Finset.Icc 1 (n / 2), term k =
      ∑ k ∈ Finset.Icc 1 K, term k + ∑ k ∈ Finset.Icc (K + 1) (n / 2), term k := by
    have h1K : 1 ≤ K := by
      have : 4 ≤ K := Nat.le_floor hdn4
      omega
    have hunion : Finset.Icc 1 (n / 2) = Finset.Icc 1 K ∪ Finset.Icc (K + 1) (n / 2) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) (n / 2)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2; omega
    rw [hunion, Finset.sum_union hdisj]
  have hrange1 : ∑ k ∈ Finset.Icc 1 K, term k ≤ r n / (1 - r n) := by
    have hterm_le : ∀ k ∈ Finset.Icc 1 K, term k ≤ (r n) ^ k := by
      intro k hk
      obtain ⟨hk1, hkK⟩ := Finset.mem_Icc.mp hk
      have hk_le_n : k ≤ n := hkK.trans (hK_le_half.trans (Nat.div_le_self n 2))
      have hk_le_δn : (k : ℝ) ≤ δ₀ * (n : ℝ) :=
        (Nat.cast_le.mpr hkK).trans (Nat.floor_le (by positivity))
      have hnk_ge : (1 - δ₀) * (n : ℝ) ≤ ((n - k : ℕ) : ℝ) := by
        rw [Nat.cast_sub hk_le_n]; linarith
      have hnp : (1 + ε) * Real.log (n : ℝ) ≤ (n : ℝ) * (p n : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hpn hn_pos.le
        have hcancel : (n : ℝ) * ((1 + ε) * (Real.log (n : ℝ) / (n : ℝ))) =
            (1 + ε) * Real.log (n : ℝ) := by field_simp [hn_pos.ne']
        linarith
      have hkp : (k : ℝ) * ((1 + ε / 4) * Real.log (n : ℝ)) ≤
          ((k * (n - k) : ℕ) : ℝ) * (p n : ℝ) := by
        have h1 : (1 + ε / 4) * Real.log (n : ℝ) ≤ ((n - k : ℕ) : ℝ) * (p n : ℝ) :=
          calc (1 + ε / 4) * Real.log (n : ℝ)
              ≤ ((1 - δ₀) * (1 + ε)) * Real.log (n : ℝ) :=
                mul_le_mul_of_nonneg_right h1_sub_δ₀ hlog_pos.le
            _ = (1 - δ₀) * ((1 + ε) * Real.log (n : ℝ)) := by ring
            _ ≤ (1 - δ₀) * ((n : ℝ) * (p n : ℝ)) :=
                mul_le_mul_of_nonneg_left hnp (by linarith)
            _ = ((1 - δ₀) * (n : ℝ)) * (p n : ℝ) := by ring
            _ ≤ ((n - k : ℕ) : ℝ) * (p n : ℝ) :=
                mul_le_mul_of_nonneg_right hnk_ge (p n).2.1
        have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
        simpa [Nat.cast_mul, mul_assoc] using h2
      have hchoose : (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by
        exact_mod_cast Nat.choose_le_pow n k
      have hexp : (1 - (p n : ℝ)) ^ (k * (n - k)) ≤
          Real.exp (-((k : ℝ) * ((1 + ε / 4) * Real.log (n : ℝ)))) := by
        calc (1 - (p n : ℝ)) ^ (k * (n - k))
            ≤ Real.exp (-(p n : ℝ)) ^ (k * (n - k)) :=
              pow_le_pow_left₀ (sub_nonneg.mpr (p n).2.2)
                (by linarith [Real.add_one_le_exp (-(p n : ℝ))]) _
          _ = Real.exp (-(((k * (n - k) : ℕ) : ℝ) * (p n : ℝ))) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-((k : ℝ) * ((1 + ε / 4) * Real.log (n : ℝ)))) :=
              Real.exp_le_exp.mpr (by linarith)
      have hsingle : (n : ℝ) * Real.exp (-((1 + ε / 4) * Real.log (n : ℝ))) = r n := by
        dsimp [r]
        calc (n : ℝ) * Real.exp (-((1 + ε / 4) * Real.log (n : ℝ)))
            = Real.exp (Real.log (n : ℝ)) * Real.exp (-((1 + ε / 4) * Real.log (n : ℝ))) := by
              rw [Real.exp_log hn_pos]
          _ = Real.exp (Real.log (n : ℝ) * (-(ε / 4))) := by
              rw [← Real.exp_add]; congr 1; ring
          _ = (n : ℝ) ^ (-(ε / 4)) := (Real.rpow_def_of_pos hn_pos _).symm
      calc term k
          ≤ (n : ℝ) ^ k * Real.exp (-((k : ℝ) * ((1 + ε / 4) * Real.log (n : ℝ)))) :=
            mul_le_mul hchoose hexp (pow_nonneg (sub_nonneg.mpr (p n).2.2) _) (by positivity)
        _ = ((n : ℝ) * Real.exp (-((1 + ε / 4) * Real.log (n : ℝ)))) ^ k := by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        _ = (r n) ^ k := by rw [hsingle]
    have hgeom : ∑ k ∈ Finset.Icc 1 K, (r n) ^ k ≤ r n / (1 - r n) := by
      have hr_nn : 0 ≤ r n := Real.rpow_nonneg hn_pos.le _
      have hsub1 : 0 < 1 - r n := sub_pos.mpr hr1
      have h0 : ∑ k ∈ Finset.range (K + 1), (r n) ^ k =
          (1 - (r n) ^ (K + 1)) / (1 - r n) := by
        rw [geom_sum_eq hr1.ne (K + 1), div_eq_div_iff (sub_ne_zero.mpr hr1.ne) hsub1.ne']
        ring
      have hsplit0 : ∑ k ∈ Finset.range (K + 1), (r n) ^ k =
          1 + ∑ k ∈ Finset.Icc 1 K, (r n) ^ k := by
        rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico (Nat.zero_lt_succ K),
          Finset.sum_insert (by simp), pow_zero]
        congr 2
      have hpow_nn : 0 ≤ (r n) ^ (K + 1) := pow_nonneg hr_nn _
      have h1 : (1 - (r n) ^ (K + 1)) / (1 - r n) ≤ 1 / (1 - r n) :=
        div_le_div_of_nonneg_right (by linarith) hsub1.le
      linarith [show 1 / (1 - r n) - 1 = r n / (1 - r n) by field_simp [hsub1.ne']; ring]
    exact (Finset.sum_le_sum hterm_le).trans hgeom
  have hrange2 : ∑ k ∈ Finset.Icc (K + 1) (n / 2), term k ≤ tail2 n := by
    have hterm_le : ∀ k ∈ Finset.Icc (K + 1) (n / 2),
        term k ≤ (2 : ℝ) ^ n * Real.exp (-(δ₀ / 4) * (n : ℝ) * Real.log (n : ℝ)) := by
      intro k hk
      obtain ⟨hkK, hkn2⟩ := Finset.mem_Icc.mp hk
      have hk_gt : δ₀ * (n : ℝ) < (k : ℝ) :=
        (Nat.floor_lt (by positivity)).mp (Nat.lt_of_succ_le hkK)
      have hnk_ge : (n : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by
        rw [Nat.cast_sub (hkn2.trans (Nat.div_le_self n 2))]
        have hk2 : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * k ≤ n)
        linarith
      have hnp : Real.log (n : ℝ) ≤ (n : ℝ) * (p n : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hpn hn_pos.le
        have hcancel : (n : ℝ) * ((1 + ε) * (Real.log (n : ℝ) / (n : ℝ))) =
            (1 + ε) * Real.log (n : ℝ) := by field_simp [hn_pos.ne']
        nlinarith
      have hkp : (δ₀ / 4) * (n : ℝ) * Real.log (n : ℝ) ≤
          ((k * (n - k) : ℕ) : ℝ) * (p n : ℝ) := by
        have h1 : (δ₀ / 2) * (n : ℝ) ^ 2 ≤ ((k * (n - k) : ℕ) : ℝ) := by
          rw [Nat.cast_mul]
          nlinarith
        have h2 : ((δ₀ / 2) * (n : ℝ) ^ 2) * Real.log (n : ℝ) ≤
            ((k * (n - k) : ℕ) : ℝ) * ((n : ℝ) * (p n : ℝ)) :=
          mul_le_mul h1 hnp hlog_pos.le (by positivity)
        have h3 : ((k * (n - k) : ℕ) : ℝ) * ((n : ℝ) * (p n : ℝ)) =
            (n : ℝ) * (((k * (n - k) : ℕ) : ℝ) * (p n : ℝ)) := by ring
        have h4 : ((δ₀ / 2) * (n : ℝ) ^ 2) * Real.log (n : ℝ) =
            (n : ℝ) * ((δ₀ / 2) * (n : ℝ) * Real.log (n : ℝ)) := by ring
        rw [h3, h4] at h2
        have h5 : (δ₀ / 2) * (n : ℝ) * Real.log (n : ℝ) ≤ ((k * (n - k) : ℕ) : ℝ) * (p n : ℝ) :=
          le_of_mul_le_mul_left h2 hn_pos
        nlinarith
      have hchoose : (n.choose k : ℝ) ≤ (2 : ℝ) ^ n := by
        exact_mod_cast @Nat.choose_le_two_pow n k
      have hexp : (1 - (p n : ℝ)) ^ (k * (n - k)) ≤
          Real.exp (-(δ₀ / 4) * (n : ℝ) * Real.log (n : ℝ)) := by
        calc (1 - (p n : ℝ)) ^ (k * (n - k))
            ≤ Real.exp (-(p n : ℝ)) ^ (k * (n - k)) :=
              pow_le_pow_left₀ (sub_nonneg.mpr (p n).2.2)
                (by linarith [Real.add_one_le_exp (-(p n : ℝ))]) _
          _ = Real.exp (-(((k * (n - k) : ℕ) : ℝ) * (p n : ℝ))) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-(δ₀ / 4) * (n : ℝ) * Real.log (n : ℝ)) :=
              Real.exp_le_exp.mpr (by linarith)
      exact mul_le_mul hchoose hexp (pow_nonneg (sub_nonneg.mpr (p n).2.2) _) (by positivity)
    calc ∑ k ∈ Finset.Icc (K + 1) (n / 2), term k
        ≤ ∑ _k ∈ Finset.Icc (K + 1) (n / 2),
            (2 : ℝ) ^ n * Real.exp (-(δ₀ / 4) * (n : ℝ) * Real.log (n : ℝ)) :=
          Finset.sum_le_sum hterm_le
      _ = (#(Finset.Icc (K + 1) (n / 2)) : ℝ) *
            ((2 : ℝ) ^ n * Real.exp (-(δ₀ / 4) * (n : ℝ) * Real.log (n : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * ((2 : ℝ) ^ n * Real.exp (-(δ₀ / 4) * (n : ℝ) * Real.log (n : ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [Nat.card_Icc]
          exact_mod_cast (by omega : n / 2 + 1 - (K + 1) ≤ n)
      _ = tail2 n := by dsimp [tail2]; ring
  have hsum_bound := binomialRandom_real_not_connected_le_sum (V := Fin n) hcard (p n)
  rw [Fintype.card_fin] at hsum_bound
  exact hsum_bound.trans (by linarith)

/-- **Theorem 1(i) (above threshold)**: when `s_n ≪ n`, `s_n ≥ 1` eventually, and
`p_n / (\log n / n) ≥ 1 + \epsilon` (`\epsilon > 0`), `\mathbb{P}(\xi_n^{(s_n)} > 0) → 1`. -/
theorem tendsto_binomialRandom_real_dirichletEigenvalue_pos_one
    {s : ℕ → ℕ} {p : ℕ → unitInterval}
    (hs_small : Tendsto (fun n : ℕ ↦ (s n : ℝ) / (n : ℝ)) atTop (nhds 0))
    (hs_pos : ∀ᶠ n : ℕ in atTop, 1 ≤ s n)
    {ε : ℝ} (hε : 0 < ε)
    (hp : ∀ᶠ n : ℕ in atTop, (1 + ε) * (Real.log (n : ℝ) / (n : ℝ)) ≤ (p n : ℝ)) :
    Tendsto (fun n : ℕ ↦
        (G(Fin n, p n)).real
          {G : SimpleGraph (Fin n) | 0 < dirichletEigenvalueOrZero G (standardSinks n (s n))})
      atTop (nhds 1) := by
  have hconn : Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | G.Connected})
      atTop (nhds 1) := by
    have hnc := tendsto_binomialRandom_real_not_connected_zero_above_log hε hp
    have hcompl : ∀ n : ℕ, (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | G.Connected} =
        1 - (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | ¬ G.Connected} := fun n ↦ by
      have heq : {G : SimpleGraph (Fin n) | G.Connected} =
          ({G : SimpleGraph (Fin n) | ¬ G.Connected})ᶜ := by ext G; simp
      rw [heq, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
    simp_rw [hcompl]
    simpa using tendsto_const_nhds.sub hnc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hconn tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by rw [ENNReal.ofReal_one]; exact prob_le_one))
  have hs_lt_ev : ∀ᶠ n : ℕ in atTop, s n < n := by
    filter_upwards [(tendsto_nhds.mp hs_small (Set.Iio (1 / 2)) isOpen_Iio (by norm_num)),
      eventually_ge_atTop (1 : ℕ)] with n hsn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt : (s n : ℝ) < (1 / 2) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hsn
    exact_mod_cast (by linarith : (s n : ℝ) < (n : ℝ))
  filter_upwards [hs_lt_ev, hs_pos] with n hsn hs1
  refine measureReal_mono (fun G hG ↦ ?_) (measure_ne_top _ _)
  have hneS : (standardSinks n (s n)).Nonempty :=
    Finset.card_pos.mp (by rw [card_standardSinks hsn.le]; omega)
  have : Nonempty (NonSink (Fin n) (standardSinks n (s n))) :=
    (nonempty_nonSink_iff _).mpr (by rw [card_standardSinks hsn.le, Fintype.card_fin]; exact hsn)
  simp only [Set.mem_ofPred_eq, dirichletEigenvalueOrZero_of_nonempty]
  exact dirichletEigenvalue_pos_of_connected hG hneS

private lemma isolated_pair_real_prob {n : ℕ} (p : unitInterval) {u v : Fin n} (huv : u ≠ v) :
    (G(Fin n, p)).real {G : SimpleGraph (Fin n) |
        (∀ w : Fin n, ¬ G.Adj u w) ∧ (∀ w : Fin n, ¬ G.Adj v w)} =
      (1 - (p : ℝ)) ^ (2 * n - 3) := by
  classical
  let H : SimpleGraph (Fin n) :=
    { Adj := fun a b ↦ a ≠ b ∧ (a = u ∨ a = v ∨ b = u ∨ b = v)
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have heq : {G : SimpleGraph (Fin n) |
      (∀ w : Fin n, ¬ G.Adj u w) ∧ (∀ w : Fin n, ¬ G.Adj v w)} =
      {G : SimpleGraph (Fin n) | Disjoint H G} := by
    ext G
    simp only [Set.mem_ofPred_eq, SimpleGraph.disjoint_left]
    constructor
    · rintro ⟨hu0, hv0⟩ a b ⟨_, hor⟩ hG
      rcases hor with rfl | rfl | rfl | rfl
      · exact hu0 b hG
      · exact hv0 b hG
      · exact hu0 a hG.symm
      · exact hv0 a hG.symm
    · intro hdisj
      refine ⟨fun w hw ↦ @hdisj u w ⟨hw.ne, Or.inl rfl⟩ hw,
        fun w hw ↦ @hdisj v w ⟨hw.ne, Or.inr (Or.inl rfl)⟩ hw⟩
  have hHcard : H.edgeSet.ncard = 2 * n - 3 := by
    rw [← SimpleGraph.coe_edgeFinset H, Set.ncard_coe_finset]
    have h2sum : 2 * H.edgeFinset.card = ∑ a : Fin n, H.degree a :=
      H.sum_degrees_eq_twice_card_edges.symm
    have hsum : ∑ a : Fin n, H.degree a = 2 * (2 * n - 3) := by
      have hn2 : 2 ≤ n := by
        have h := Fintype.one_lt_card_iff.mpr ⟨u, v, huv⟩
        rw [Fintype.card_fin] at h
        omega
      have hdeg_uv : H.degree u = n - 1 ∧ H.degree v = n - 1 := by
        refine ⟨?_, ?_⟩
        · rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have hnb : H.neighborFinset u = Finset.univ.erase u := by
            ext w; simp [H, SimpleGraph.mem_neighborFinset, eq_comm]
          rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
        · rw [← SimpleGraph.card_neighborFinset_eq_degree]
          have hnb : H.neighborFinset v = Finset.univ.erase v := by
            ext w; simp [H, SimpleGraph.mem_neighborFinset, eq_comm]
          rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
      have hdeg_other : ∀ a : Fin n, a ≠ u → a ≠ v → H.degree a = 2 := by
        intro a hau hav
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hnb : H.neighborFinset a = ({u, v} : Finset (Fin n)) := by
          ext w
          simp only [H, SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton,
            hau, hav, false_or]
          exact ⟨fun h ↦ h.2,
            fun h ↦ h.elim (fun h1 ↦ ⟨h1 ▸ hau, Or.inl h1⟩) (fun h2 ↦ ⟨h2 ▸ hav, Or.inr h2⟩)⟩
        rw [hnb, Finset.card_pair huv]
      have hsplit : ∑ a : Fin n, H.degree a =
          H.degree u + H.degree v + ∑ a ∈ (Finset.univ.erase u).erase v, H.degree a := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
          ← Finset.add_sum_erase (Finset.univ.erase u) _
            (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩), add_assoc]
      rw [hsplit, hdeg_uv.1, hdeg_uv.2,
        Finset.sum_congr rfl fun a ha ↦ hdeg_other a
          (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)) (Finset.ne_of_mem_erase ha),
        Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      omega
    omega
  convert (binomialRandom_real_disjoint p (Set.toFinite H.edgeSet)).trans (congrArg _ hHcard)

private lemma second_moment_eq_zero_le {V : Type*} [Finite V] (p : unitInterval)
    {X : SimpleGraph V → ℝ} (hX_nn : ∀ G, 0 ≤ X G) (hE_pos : 0 < ∫ G, X G ∂G(V, p)) :
    (G(V, p)).real {G : SimpleGraph V | X G = 0} ≤
      ((∫ G, (X G) ^ 2 ∂G(V, p)) - (∫ G, X G ∂G(V, p)) ^ 2) / (∫ G, X G ∂G(V, p)) ^ 2 := by
  let A : Set (SimpleGraph V) := {G | 0 < X G}
  have hA_meas : MeasurableSet A := (Set.toFinite A).measurableSet
  have hquad_nn : ∀ t : ℝ,
      0 ≤ (∫ G, (X G) ^ 2 ∂G(V, p)) - 2 * t * (∫ G, X G ∂G(V, p)) +
        t ^ 2 * (G(V, p)).real A := by
    intro t
    have hnonneg : 0 ≤ ∫ G, (X G - t * A.indicator (1 : SimpleGraph V → ℝ) G) ^ 2 ∂G(V, p) :=
      integral_nonneg fun G ↦ sq_nonneg _
    have hexpand : (fun G : SimpleGraph V ↦ (X G - t * A.indicator (1 : SimpleGraph V → ℝ) G) ^ 2) =
        fun G ↦ (X G) ^ 2 - 2 * t * (X G) + t ^ 2 * A.indicator (1 : SimpleGraph V → ℝ) G := by
      ext G
      by_cases hG : G ∈ A
      · simp [Set.indicator_of_mem hG]; ring
      · have h0 : X G = 0 := le_antisymm (not_lt.mp hG) (hX_nn G)
        simp [Set.indicator_of_notMem hG, h0]
    rw [hexpand, integral_add Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_const_mul, integral_indicator_one hA_meas] at hnonneg
    exact hnonneg
  have hcs : (∫ G, X G ∂G(V, p)) ^ 2 ≤
      (G(V, p)).real A * (∫ G, (X G) ^ 2 ∂G(V, p)) := by
    by_cases hA0 : (G(V, p)).real A = 0
    · have h := hquad_nn (((∫ G, (X G) ^ 2 ∂G(V, p)) + 1) / (2 * (∫ G, X G ∂G(V, p))))
      rw [hA0, mul_zero, add_zero] at h
      have hcancel : 2 * (((∫ G, (X G) ^ 2 ∂G(V, p)) + 1) / (2 * (∫ G, X G ∂G(V, p)))) *
          (∫ G, X G ∂G(V, p)) = (∫ G, (X G) ^ 2 ∂G(V, p)) + 1 := by
        field_simp [hE_pos.ne']
      linarith
    · have hA_pos : 0 < (G(V, p)).real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm hA0)
      have h := hquad_nn ((∫ G, X G ∂G(V, p)) / (G(V, p)).real A)
      have h1 : 2 * ((∫ G, X G ∂G(V, p)) / (G(V, p)).real A) * (∫ G, X G ∂G(V, p)) =
          2 * ((∫ G, X G ∂G(V, p)) ^ 2 / (G(V, p)).real A) := by ring
      have h2 : ((∫ G, X G ∂G(V, p)) / (G(V, p)).real A) ^ 2 * (G(V, p)).real A =
          (∫ G, X G ∂G(V, p)) ^ 2 / (G(V, p)).real A := by
        field_simp [hA_pos.ne']
      rw [h1, h2] at h
      have h3 : (∫ G, X G ∂G(V, p)) ^ 2 / (G(V, p)).real A ≤ ∫ G, (X G) ^ 2 ∂G(V, p) := by
        linarith
      exact ((div_le_iff₀ hA_pos).mp h3).trans_eq (mul_comm _ _)
  have hcompl : {G : SimpleGraph V | X G = 0} = Aᶜ := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, A]
    exact ⟨fun h ↦ by linarith, fun h ↦ le_antisymm (not_lt.mp h) (hX_nn G)⟩
  have hE2_pos : 0 < ∫ G, (X G) ^ 2 ∂G(V, p) :=
    pos_of_mul_pos_right (lt_of_lt_of_le (sq_pos_of_pos hE_pos) hcs) measureReal_nonneg
  rw [hcompl, probReal_compl_eq_one_sub hA_meas]
  have hA_ge : (∫ G, X G ∂G(V, p)) ^ 2 / (∫ G, (X G) ^ 2 ∂G(V, p)) ≤ (G(V, p)).real A :=
    (div_le_iff₀ hE2_pos).mpr hcs
  have h1 : 1 - (G(V, p)).real A ≤
      1 - (∫ G, X G ∂G(V, p)) ^ 2 / (∫ G, (X G) ^ 2 ∂G(V, p)) := by linarith
  refine h1.trans ?_
  rw [one_sub_div hE2_pos.ne', div_le_div_iff₀ hE2_pos (sq_pos_of_pos hE_pos)]
  have hdiff_nn : 0 ≤ (∫ G, (X G) ^ 2 ∂G(V, p)) - (∫ G, X G ∂G(V, p)) ^ 2 := by
    have h1_le : (G(V, p)).real A ≤ 1 := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by rw [ENNReal.ofReal_one]; exact prob_le_one)
    nlinarith [sq_pos_of_pos hE_pos]
  nlinarith [sq_pos_of_pos hE_pos]

/-- **Theorem 1(i) (below threshold)**: when `s_n ≪ n` and `p_n / (\log n / n) ≤ 1 - \epsilon`
(`\epsilon > 0`), `\mathbb{P}(\xi_n^{(s_n)} > 0) → 0`. -/
theorem tendsto_binomialRandom_real_dirichletEigenvalue_pos_zero
    {s : ℕ → ℕ} {p : ℕ → unitInterval}
    (hs_small : Tendsto (fun n : ℕ ↦ (s n : ℝ) / (n : ℝ)) atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε)
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (1 - ε) * (Real.log (n : ℝ) / (n : ℝ))) :
    Tendsto (fun n : ℕ ↦
        (G(Fin n, p n)).real
          {G : SimpleGraph (Fin n) | 0 < dirichletEigenvalueOrZero G (standardSinks n (s n))})
      atTop (nhds 0) := by
  classical
  let ε₀ : ℝ := min ε (1 / 2)
  have hε₀_pos : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀_le_half : ε₀ ≤ 1 / 2 := min_le_right _ _
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  let upper : ℕ → ℝ := fun n ↦
    2 * (n : ℝ) ^ (-ε₀) * Real.exp (2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ))) +
      (p n : ℝ) / (1 - (p n : ℝ))
  have hp_zero : Tendsto (fun n : ℕ ↦ (p n : ℝ)) atTop (nhds 0) := by
    have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
      have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
      simpa [Function.comp_def, one_mul, add_zero, pow_one] using h
    refine squeeze_zero' (Eventually.of_forall fun n ↦ (p n).2.1) ?_
      (by simpa using hlog_div.const_mul (1 - ε₀))
    filter_upwards [hp, eventually_ge_atTop (1 : ℕ)] with n hpn hn1
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    have hdiv_nn : 0 ≤ Real.log (n : ℝ) / (n : ℝ) := div_nonneg hlog_nn (Nat.cast_nonneg n)
    calc (p n : ℝ) ≤ (1 - ε) * (Real.log (n : ℝ) / (n : ℝ)) := hpn
      _ ≤ (1 - ε₀) * (Real.log (n : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) hdiv_nn
  have hupper_lim : Tendsto upper atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-ε₀)) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop hε₀_pos).comp tendsto_natCast_atTop_atTop
    have h2 :
        Tendsto (fun n : ℕ ↦ Real.exp (2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)))) atTop (nhds 1) := by
      have hlog2 : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) atTop (nhds 0) := by
        have h := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
          tendsto_natCast_atTop_atTop)
        simpa [Function.comp_def, one_mul, add_zero] using h
      have hexp2 := Real.continuous_exp.continuousAt.tendsto.comp (hlog2.const_mul 2)
      simpa [Function.comp_def] using hexp2
    have h3 : Tendsto (fun n : ℕ ↦ (p n : ℝ) / (1 - (p n : ℝ))) atTop (nhds 0) := by
      have hden : Tendsto (fun n : ℕ ↦ 1 - (p n : ℝ)) atTop (nhds 1) := by
        simpa using tendsto_const_nhds.sub hp_zero
      simpa [Pi.div_def, zero_div] using hp_zero.div hden one_ne_zero
    have hprod : Tendsto (fun n : ℕ ↦
        2 * (n : ℝ) ^ (-ε₀) * Real.exp (2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ))))
          atTop (nhds 0) := by
      simpa using (h1.const_mul 2).mul h2
    simpa [upper] using hprod.add h3
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hupper_lim
  have hs_half_ev : ∀ᶠ n : ℕ in atTop, (s n : ℝ) ≤ (n : ℝ) / 2 := by
    filter_upwards [(tendsto_nhds.mp hs_small (Set.Iio (1 / 2)) isOpen_Iio (by norm_num)),
      eventually_ge_atTop (1 : ℕ)] with n hsn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt : (s n : ℝ) < (1 / 2) * (n : ℝ) := (div_lt_iff₀ hn_pos).mp hsn
    linarith
  have hp_half_ev : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ 1 / 2 :=
    Filter.Eventually.mono (tendsto_nhds.mp hp_zero (Set.Iio (1 / 2)) isOpen_Iio (by norm_num))
      fun _ h ↦ h.le
  filter_upwards [hp, hs_half_ev, hp_half_ev, eventually_ge_atTop (4 : ℕ)] with
      n hpn hsn_half hp_half hn4
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hsn_lt : s n < n := by
    exact_mod_cast (by linarith : (s n : ℝ) < (n : ℝ))
  have : Nonempty (NonSink (Fin n) (standardSinks n (s n))) :=
    (nonempty_nonSink_iff _).mpr
      (by rw [card_standardSinks hsn_lt.le, Fintype.card_fin]; exact hsn_lt)
  let X : SimpleGraph (Fin n) → ℝ := fun G ↦
    ∑ u : NonSink (Fin n) (standardSinks n (s n)), if G.degree u.1 = 0 then (1 : ℝ) else 0
  have hsub : {G : SimpleGraph (Fin n) | 0 < dirichletEigenvalueOrZero G (standardSinks n (s n))} ⊆
      {G : SimpleGraph (Fin n) | X G = 0} := by
    intro G hG
    simp only [Set.mem_ofPred_eq, dirichletEigenvalueOrZero_of_nonempty] at hG ⊢
    by_contra hX0
    have hX_pos : 0 < X G :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) (Ne.symm hX0)
    have hex_u : ∃ u : NonSink (Fin n) (standardSinks n (s n)),
        0 < (if G.degree u.1 = 0 then (1 : ℝ) else 0) := by
      by_contra hall
      push Not at hall
      have hle0 : X G ≤ 0 := Finset.sum_nonpos fun u _ ↦ hall u
      linarith
    obtain ⟨u, hu_pos⟩ := hex_u
    have hu0 : G.degree u.1 = 0 := by
      by_contra hne; simp [hne] at hu_pos
    have hle0 : dirichletEigenvalue G (standardSinks n (s n)) ≤ 0 := by
      rw [dirichletEigenvalue_def]
      let eu : NonSink (Fin n) (standardSinks n (s n)) → ℝ := fun v ↦ if v = u then 1 else 0
      have heu_ne : eu ≠ 0 :=
        fun h ↦ (zero_ne_one : (0 : ℝ) ≠ 1) (by simpa [eu] using congrFun h u)
      have hr := (isHermitian_dirichletLapMatrix G (standardSinks n (s n)))
        |>.eigenvaluesInc_zero_le_rayleighQuotient heu_ne
      have hmul : Matrix.mulVec (dirichletLapMatrix G (standardSinks n (s n))) eu = 0 := by
        ext v
        simp only [Matrix.mulVec, dotProduct, eu, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true, dirichletLapMatrix_apply, Pi.zero_apply]
        by_cases hvu : v = u
        · subst hvu
          simp [lapMatrixReal_apply_same, hu0]
        · have hne : v.1 ≠ u.1 := Subtype.coe_ne_coe.mpr hvu
          have hnadj : ¬ G.Adj v.1 u.1 := by
            intro hadj
            have hmem : v.1 ∈ G.neighborFinset u.1 :=
              (SimpleGraph.mem_neighborFinset G u.1 v.1).mpr hadj.symm
            have hpos : 0 < G.degree u.1 := by
              rw [← G.card_neighborFinset_eq_degree]
              exact Finset.card_pos.mpr ⟨v.1, hmem⟩
            omega
          simp [lapMatrixReal_apply_of_ne G hne, hnadj]
      have hquad0 : eu ⬝ᵥ Matrix.mulVec (dirichletLapMatrix G (standardSinks n (s n))) eu = 0 := by
        rw [hmul, dotProduct_zero]
      rw [Matrix.rayleighQuotient_def, hquad0, zero_div] at hr
      convert hr
    linarith
  let M : ℕ := n - s n
  have hM_card : Fintype.card (NonSink (Fin n) (standardSinks n (s n))) = M := by
    rw [card_nonSink, Fintype.card_fin, card_standardSinks hsn_lt.le]
  have hM_ge_half : (n : ℝ) / 2 ≤ (M : ℝ) := by
    dsimp [M]; rw [Nat.cast_sub hsn_lt.le]; linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have integral_finset_sum_finite :
      ∀ (S : Finset (NonSink (Fin n) (standardSinks n (s n))))
        (f : NonSink (Fin n) (standardSinks n (s n)) → SimpleGraph (Fin n) → ℝ),
        ∫ G, ∑ i ∈ S, f i G ∂G(Fin n, p n) = ∑ i ∈ S, ∫ G, f i G ∂G(Fin n, p n) := by
    intro S f
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
        simp only [Finset.sum_insert ha]
        rw [integral_add Integrable.of_finite Integrable.of_finite, ih]
  have hEX : ∫ G, X G ∂G(Fin n, p n) = (M : ℝ) * (1 - (p n : ℝ)) ^ (n - 1) := by
    dsimp [X]
    rw [integral_finset_sum_finite]
    have hterm : ∀ u : NonSink (Fin n) (standardSinks n (s n)),
        ∫ G : SimpleGraph (Fin n), (if G.degree u.1 = 0 then (1 : ℝ) else 0) ∂G(Fin n, p n) =
          (1 - (p n : ℝ)) ^ (n - 1) := by
      intro u
      have hind : (fun G : SimpleGraph (Fin n) ↦ if G.degree u.1 = 0 then (1 : ℝ) else 0) =
          Set.indicator {G : SimpleGraph (Fin n) | G.degree u.1 = 0}
            (1 : SimpleGraph (Fin n) → ℝ) := by
        ext G; by_cases hG : G.degree u.1 = 0 <;> simp [hG]
      rw [hind, integral_indicator_one (Set.toFinite _).measurableSet,
        (hasLaw_degree_binomialRandom u.1 (p n)).measureReal_eq
          (p := fun k : ℕ ↦ k = 0) (measurableSet_singleton 0)]
      change Bin(Fintype.card (Fin n) - 1, p n).real {0} = _
      rw [binomial_real_zero, Fintype.card_fin]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, hM_card, nsmul_eq_mul]
  have hEX2 : ∫ G, (X G) ^ 2 ∂G(Fin n, p n) =
      (M : ℝ) * (1 - (p n : ℝ)) ^ (n - 1) +
        (M : ℝ) * ((M : ℝ) - 1) * (1 - (p n : ℝ)) ^ (2 * n - 3) := by
    have hsq : (fun G : SimpleGraph (Fin n) ↦ (X G) ^ 2) =
        fun G ↦ ∑ u : NonSink (Fin n) (standardSinks n (s n)),
          ∑ v : NonSink (Fin n) (standardSinks n (s n)),
            if G.degree u.1 = 0 ∧ G.degree v.1 = 0 then (1 : ℝ) else 0 := by
      ext G
      dsimp [X]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hu : G.degree u.1 = 0 <;> by_cases hv : G.degree v.1 = 0 <;> simp [hu, hv]
    rw [hsq, integral_finset_sum_finite]
    simp_rw [integral_finset_sum_finite]
    have hpair : ∀ u v : NonSink (Fin n) (standardSinks n (s n)),
        ∫ G : SimpleGraph (Fin n),
            (if G.degree u.1 = 0 ∧ G.degree v.1 = 0 then (1 : ℝ) else 0) ∂G(Fin n, p n) =
          if u = v then (1 - (p n : ℝ)) ^ (n - 1) else (1 - (p n : ℝ)) ^ (2 * n - 3) := by
      intro u v
      have hind : (fun G : SimpleGraph (Fin n) ↦
          if G.degree u.1 = 0 ∧ G.degree v.1 = 0 then (1 : ℝ) else 0) =
          Set.indicator {G : SimpleGraph (Fin n) | G.degree u.1 = 0 ∧ G.degree v.1 = 0}
            (1 : SimpleGraph (Fin n) → ℝ) := by
        ext G; by_cases hG : G.degree u.1 = 0 ∧ G.degree v.1 = 0 <;> simp [hG]
      rw [hind, integral_indicator_one (Set.toFinite _).measurableSet]
      by_cases huv : u = v
      · subst huv
        simp only [ite_true, and_self]
        rw [(hasLaw_degree_binomialRandom u.1 (p n)).measureReal_eq
          (p := fun k : ℕ ↦ k = 0) (measurableSet_singleton 0)]
        change Bin(Fintype.card (Fin n) - 1, p n).real {0} = _
        rw [binomial_real_zero, Fintype.card_fin]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv]
        have hdeg0 : ∀ (G : SimpleGraph (Fin n)) (x : Fin n),
            G.degree x = 0 ↔ ∀ w : Fin n, ¬ G.Adj x w := fun G x ↦ by
          rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero,
            Finset.eq_empty_iff_forall_notMem]
          simp only [SimpleGraph.mem_neighborFinset]
        have hset_deg : {G : SimpleGraph (Fin n) | G.degree u.1 = 0 ∧ G.degree v.1 = 0} =
            {G : SimpleGraph (Fin n) |
              (∀ w : Fin n, ¬ G.Adj u.1 w) ∧ (∀ w : Fin n, ¬ G.Adj v.1 w)} := by
          ext G
          simp only [Set.mem_ofPred_eq, hdeg0]
        rw [hset_deg]
        exact isolated_pair_real_prob (p n) (Subtype.coe_ne_coe.mpr huv)
    have hinner : ∀ u : NonSink (Fin n) (standardSinks n (s n)),
        ∑ v : NonSink (Fin n) (standardSinks n (s n)),
          (if u = v then (1 - (p n : ℝ)) ^ (n - 1) else (1 - (p n : ℝ)) ^ (2 * n - 3)) =
        (1 - (p n : ℝ)) ^ (n - 1) + ((M : ℝ) - 1) * (1 - (p n : ℝ)) ^ (2 * n - 3) := by
      intro u
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
      simp only [ite_true]
      have hother : ∀ v ∈ Finset.univ.erase u,
          (if u = v then (1 - (p n : ℝ)) ^ (n - 1) else (1 - (p n : ℝ)) ^ (2 * n - 3)) =
            (1 - (p n : ℝ)) ^ (2 * n - 3) := fun v hv ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hv)
      rw [Finset.sum_congr rfl hother, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hM_card, nsmul_eq_mul,
        Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
    simp_rw [hpair, hinner, Finset.sum_const, Finset.card_univ, hM_card, nsmul_eq_mul]
    ring
  have h1p_pos : 0 < 1 - (p n : ℝ) := by linarith
  have hEX_pos : 0 < ∫ G, X G ∂G(Fin n, p n) := by
    rw [hEX]; exact mul_pos hM_pos (pow_pos h1p_pos _)
  have h2n3 : (1 - (p n : ℝ)) ^ (2 * n - 3) * (1 - (p n : ℝ)) =
      (1 - (p n : ℝ)) ^ (2 * n - 2) := by
    rw [← pow_succ]; congr 1; omega
  have hEX_lb : (1 / 2 : ℝ) * (n : ℝ) ^ ε₀ *
      Real.exp (-(2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)))) ≤ ∫ G, X G ∂G(Fin n, p n) := by
    have hlog_ge : -((p n : ℝ) + 2 * (p n : ℝ) ^ 2) ≤ Real.log (1 - (p n : ℝ)) := by
      have h := Real.one_sub_inv_le_log_of_pos h1p_pos
      have hinv : -((p n : ℝ) + 2 * (p n : ℝ) ^ 2) ≤ 1 - (1 - (p n : ℝ))⁻¹ := by
        rw [le_sub_iff_add_le, neg_add_le_iff_le_add, inv_le_iff_one_le_mul₀ h1p_pos]
        have hp_nn : 0 ≤ (p n : ℝ) := (p n).2.1
        have hsq_nn : 0 ≤ (p n : ℝ) ^ 2 := sq_nonneg _
        nlinarith
      linarith
    have hexp_1p : Real.exp (-(((n - 1 : ℕ) : ℝ) * ((p n : ℝ) + 2 * (p n : ℝ) ^ 2))) ≤
        (1 - (p n : ℝ)) ^ (n - 1) := by
      calc Real.exp (-(((n - 1 : ℕ) : ℝ) * ((p n : ℝ) + 2 * (p n : ℝ) ^ 2)))
          = (Real.exp (-((p n : ℝ) + 2 * (p n : ℝ) ^ 2))) ^ (n - 1) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (1 - (p n : ℝ)) ^ (n - 1) := by
            refine pow_le_pow_left₀ (Real.exp_nonneg _) ?_ _
            calc Real.exp (-((p n : ℝ) + 2 * (p n : ℝ) ^ 2))
                ≤ Real.exp (Real.log (1 - (p n : ℝ))) := Real.exp_le_exp.mpr hlog_ge
              _ = 1 - (p n : ℝ) := Real.exp_log h1p_pos
    have hnp_le : ((n - 1 : ℕ) : ℝ) * (p n : ℝ) ≤ (1 - ε₀) * Real.log (n : ℝ) := by
      have h1 : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
      have h2 : (p n : ℝ) ≤ (1 - ε₀) * (Real.log (n : ℝ) / (n : ℝ)) :=
        hpn.trans (mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hlog_pos.le hn_pos.le))
      calc ((n - 1 : ℕ) : ℝ) * (p n : ℝ)
          ≤ (n : ℝ) * ((1 - ε₀) * (Real.log (n : ℝ) / (n : ℝ))) :=
            mul_le_mul h1 h2 (p n).2.1 hn_pos.le
        _ = (1 - ε₀) * Real.log (n : ℝ) := by field_simp [hn_pos.ne']
    have hnp2_le : ((n - 1 : ℕ) : ℝ) * (2 * (p n : ℝ) ^ 2) ≤
        2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) := by
      have hp_le1 : (p n : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) := by
        have h2 : (p n : ℝ) ≤ (1 - ε₀) * (Real.log (n : ℝ) / (n : ℝ)) :=
          hpn.trans (mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hlog_pos.le hn_pos.le))
        nlinarith [div_nonneg hlog_pos.le hn_pos.le]
      calc ((n - 1 : ℕ) : ℝ) * (2 * (p n : ℝ) ^ 2)
          ≤ (n : ℝ) * (2 * (Real.log (n : ℝ) / (n : ℝ)) ^ 2) :=
            mul_le_mul (Nat.cast_le.mpr (Nat.sub_le n 1))
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (p n).2.1 hp_le1 2) (by norm_num))
              (by positivity) hn_pos.le
        _ = 2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) := by field_simp [hn_pos.ne']
    rw [hEX]
    calc (1 / 2 : ℝ) * (n : ℝ) ^ ε₀ * Real.exp (-(2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ))))
        = ((n : ℝ) / 2) *
            (Real.exp (-((1 - ε₀) * Real.log (n : ℝ))) *
              Real.exp (-(2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ))))) := by
          have hrpow : (n : ℝ) * Real.exp (-((1 - ε₀) * Real.log (n : ℝ))) = (n : ℝ) ^ ε₀ := by
            calc (n : ℝ) * Real.exp (-((1 - ε₀) * Real.log (n : ℝ)))
                = Real.exp (Real.log (n : ℝ)) * Real.exp (-((1 - ε₀) * Real.log (n : ℝ))) := by
                  rw [Real.exp_log hn_pos]
              _ = Real.exp (Real.log (n : ℝ) * ε₀) := by rw [← Real.exp_add]; congr 1; ring
              _ = (n : ℝ) ^ ε₀ := (Real.rpow_def_of_pos hn_pos ε₀).symm
          rw [← hrpow]; ring
      _ ≤ (M : ℝ) * Real.exp (-(((n - 1 : ℕ) : ℝ) * ((p n : ℝ) + 2 * (p n : ℝ) ^ 2))) := by
          rw [← Real.exp_add]
          refine mul_le_mul hM_ge_half (Real.exp_le_exp.mpr (by linarith))
            (Real.exp_nonneg _) hM_pos.le
      _ ≤ (M : ℝ) * (1 - (p n : ℝ)) ^ (n - 1) :=
          mul_le_mul_of_nonneg_left hexp_1p hM_pos.le
  have hvar : ((∫ G, (X G) ^ 2 ∂G(Fin n, p n)) - (∫ G, X G ∂G(Fin n, p n)) ^ 2) /
      (∫ G, X G ∂G(Fin n, p n)) ^ 2 ≤ upper n := by
    have hnum : (∫ G, (X G) ^ 2 ∂G(Fin n, p n)) - (∫ G, X G ∂G(Fin n, p n)) ^ 2 ≤
        (∫ G, X G ∂G(Fin n, p n)) +
          (∫ G, X G ∂G(Fin n, p n)) ^ 2 * ((p n : ℝ) / (1 - (p n : ℝ))) := by
      rw [hEX2, hEX]
      have hsq_eq : ((M : ℝ) * (1 - (p n : ℝ)) ^ (n - 1)) ^ 2 =
          (M : ℝ) ^ 2 * (1 - (p n : ℝ)) ^ (2 * n - 2) := by
        rw [mul_pow, ← pow_mul]; congr 2; omega
      rw [hsq_eq]
      have hsub_le : (M : ℝ) * ((M : ℝ) - 1) * (1 - (p n : ℝ)) ^ (2 * n - 3) -
          (M : ℝ) ^ 2 * (1 - (p n : ℝ)) ^ (2 * n - 2) ≤
          (M : ℝ) ^ 2 * (1 - (p n : ℝ)) ^ (2 * n - 2) * ((p n : ℝ) / (1 - (p n : ℝ))) := by
        have hrel : (1 - (p n : ℝ)) ^ (2 * n - 3) =
            (1 - (p n : ℝ)) ^ (2 * n - 2) * (1 + (p n : ℝ) / (1 - (p n : ℝ))) := by
          have h1 : 1 + (p n : ℝ) / (1 - (p n : ℝ)) = (1 - (p n : ℝ))⁻¹ := by
            field_simp [h1p_pos.ne']; ring
          rw [h1, ← h2n3, mul_assoc, mul_inv_cancel₀ h1p_pos.ne', mul_one]
        rw [hrel]
        have hpow_nn : 0 ≤ (1 - (p n : ℝ)) ^ (2 * n - 2) := pow_nonneg h1p_pos.le _
        have hfactor : (M : ℝ) * ((M : ℝ) - 1) *
              ((1 - (p n : ℝ)) ^ (2 * n - 2) * (1 + (p n : ℝ) / (1 - (p n : ℝ)))) -
            (M : ℝ) ^ 2 * (1 - (p n : ℝ)) ^ (2 * n - 2) =
            (1 - (p n : ℝ)) ^ (2 * n - 2) *
              ((M : ℝ) ^ 2 * ((p n : ℝ) / (1 - (p n : ℝ))) -
                (M : ℝ) * (1 + (p n : ℝ) / (1 - (p n : ℝ)))) := by ring
        rw [hfactor]
        have hnonneg_sub : 0 ≤ (M : ℝ) * (1 + (p n : ℝ) / (1 - (p n : ℝ))) :=
          mul_nonneg hM_pos.le (add_nonneg zero_le_one (div_nonneg (p n).2.1 h1p_pos.le))
        calc (1 - (p n : ℝ)) ^ (2 * n - 2) *
              ((M : ℝ) ^ 2 * ((p n : ℝ) / (1 - (p n : ℝ))) -
                (M : ℝ) * (1 + (p n : ℝ) / (1 - (p n : ℝ))))
            ≤ (1 - (p n : ℝ)) ^ (2 * n - 2) *
                ((M : ℝ) ^ 2 * ((p n : ℝ) / (1 - (p n : ℝ)))) :=
              mul_le_mul_of_nonneg_left (by linarith) hpow_nn
          _ = (M : ℝ) ^ 2 * (1 - (p n : ℝ)) ^ (2 * n - 2) * ((p n : ℝ) / (1 - (p n : ℝ))) := by
              ring
      linarith
    calc ((∫ G, (X G) ^ 2 ∂G(Fin n, p n)) - (∫ G, X G ∂G(Fin n, p n)) ^ 2) /
          (∫ G, X G ∂G(Fin n, p n)) ^ 2
        ≤ ((∫ G, X G ∂G(Fin n, p n)) +
            (∫ G, X G ∂G(Fin n, p n)) ^ 2 * ((p n : ℝ) / (1 - (p n : ℝ)))) /
            (∫ G, X G ∂G(Fin n, p n)) ^ 2 :=
          div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ = (∫ G, X G ∂G(Fin n, p n))⁻¹ + (p n : ℝ) / (1 - (p n : ℝ)) := by
          rw [add_div, sq, ← div_div, div_self hEX_pos.ne', one_div,
            mul_div_cancel_left₀ _ (mul_ne_zero hEX_pos.ne' hEX_pos.ne')]
      _ ≤ ((1 / 2 : ℝ) * (n : ℝ) ^ ε₀ *
            Real.exp (-(2 * ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)))))⁻¹ +
            (p n : ℝ) / (1 - (p n : ℝ)) := by
          gcongr
      _ = upper n := by
          dsimp [upper]
          rw [mul_inv, mul_inv, inv_div, Real.exp_neg, inv_inv, ← Real.rpow_neg hn_pos.le]
          ring
  calc (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) | 0 < dirichletEigenvalueOrZero G (standardSinks n (s n))}
      ≤ (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | X G = 0} :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ((∫ G, (X G) ^ 2 ∂G(Fin n, p n)) - (∫ G, X G ∂G(Fin n, p n)) ^ 2) /
          (∫ G, X G ∂G(Fin n, p n)) ^ 2 :=
        second_moment_eq_zero_le (p n)
          (fun G ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) hEX_pos
    _ ≤ upper n := hvar

/-- **Theorem 1(i) (above threshold, arbitrary sink sets)**: for any sequence of sink sets `S n`
with `#(S n) = s n`, `s_n ≪ n`, `s_n ≥ 1` eventually, and `p_n / (\log n / n) ≥ 1 + \epsilon`,
`\mathbb{P}(\xi_n^{(S_n)} > 0) → 1`. -/
theorem tendsto_binomialRandom_real_dirichletEigenvalue_pos_one_of_card
    {s : ℕ → ℕ} {p : ℕ → unitInterval}
    (hs_small : Tendsto (fun n : ℕ ↦ (s n : ℝ) / (n : ℝ)) atTop (nhds 0))
    (hs_pos : ∀ᶠ n : ℕ in atTop, 1 ≤ s n)
    {ε : ℝ} (hε : 0 < ε)
    (hp : ∀ᶠ n : ℕ in atTop, (1 + ε) * (Real.log (n : ℝ) / (n : ℝ)) ≤ (p n : ℝ))
    {S : ∀ n : ℕ, Finset (Fin n)} (hS : ∀ n : ℕ, #(S n) = s n) :
    Tendsto (fun n : ℕ ↦
        (G(Fin n, p n)).real
          {G : SimpleGraph (Fin n) | 0 < dirichletEigenvalueOrZero G (S n)})
      atTop (nhds 1) := by
  have heq : ∀ n : ℕ,
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | 0 < dirichletEigenvalueOrZero G (S n)} =
      (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) | 0 < dirichletEigenvalueOrZero G (standardSinks n (s n))} := by
    intro n
    have h1 : (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) | 0 < dirichletEigenvalueOrZero G (S n)} =
        (Measure.map (fun G : SimpleGraph (Fin n) ↦ dirichletEigenvalueOrZero G (S n))
          G(Fin n, p n)).real (Set.Ioi 0) := by
      rw [measureReal_def, measureReal_def,
        Measure.map_apply Measurable.of_discrete measurableSet_Ioi]
      rfl
    have h2 : (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) | 0 < dirichletEigenvalueOrZero G (standardSinks n (s n))} =
        (Measure.map (fun G : SimpleGraph (Fin n) ↦
            dirichletEigenvalueOrZero G (standardSinks n (s n)))
          G(Fin n, p n)).real (Set.Ioi 0) := by
      rw [measureReal_def, measureReal_def,
        Measure.map_apply Measurable.of_discrete measurableSet_Ioi]
      rfl
    rw [h1, h2, hasLaw_dirichletEigenvalueOrZero_eq_standard (p n) (hS n)]
  simp_rw [heq]
  exact tendsto_binomialRandom_real_dirichletEigenvalue_pos_one hs_small hs_pos hε hp

/-- **Theorem 1(i) (below threshold, arbitrary sink sets)**: for any sequence of sink sets `S n`
with `#(S n) = s n`, `s_n ≪ n`, and `p_n / (\log n / n) ≤ 1 - \epsilon`,
`\mathbb{P}(\xi_n^{(S_n)} > 0) → 0`. -/
theorem tendsto_binomialRandom_real_dirichletEigenvalue_pos_zero_of_card
    {s : ℕ → ℕ} {p : ℕ → unitInterval}
    (hs_small : Tendsto (fun n : ℕ ↦ (s n : ℝ) / (n : ℝ)) atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε)
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (1 - ε) * (Real.log (n : ℝ) / (n : ℝ)))
    {S : ∀ n : ℕ, Finset (Fin n)} (hS : ∀ n : ℕ, #(S n) = s n) :
    Tendsto (fun n : ℕ ↦
        (G(Fin n, p n)).real
          {G : SimpleGraph (Fin n) | 0 < dirichletEigenvalueOrZero G (S n)})
      atTop (nhds 0) := by
  have heq : ∀ n : ℕ,
      (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | 0 < dirichletEigenvalueOrZero G (S n)} =
      (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) | 0 < dirichletEigenvalueOrZero G (standardSinks n (s n))} := by
    intro n
    have h1 : (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) | 0 < dirichletEigenvalueOrZero G (S n)} =
        (Measure.map (fun G : SimpleGraph (Fin n) ↦ dirichletEigenvalueOrZero G (S n))
          G(Fin n, p n)).real (Set.Ioi 0) := by
      rw [measureReal_def, measureReal_def,
        Measure.map_apply Measurable.of_discrete measurableSet_Ioi]
      rfl
    have h2 : (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) | 0 < dirichletEigenvalueOrZero G (standardSinks n (s n))} =
        (Measure.map (fun G : SimpleGraph (Fin n) ↦
            dirichletEigenvalueOrZero G (standardSinks n (s n)))
          G(Fin n, p n)).real (Set.Ioi 0) := by
      rw [measureReal_def, measureReal_def,
        Measure.map_apply Measurable.of_discrete measurableSet_Ioi]
      rfl
    rw [h1, h2, hasLaw_dirichletEigenvalueOrZero_eq_standard (p n) (hS n)]
  simp_rw [heq]
  exact tendsto_binomialRandom_real_dirichletEigenvalue_pos_zero hs_small hε hp

end SharpThreshold

/-! ### 2. Almost-sure law of large numbers and upper limit (Theorem 1(ii)) -/

section LawOfLargeNumbers

private noncomputable def alignGraphSequence {Ω : Type*} {s : ℕ → ℕ}
    (G : ∀ n : ℕ, Ω → SimpleGraph (Fin n)) {S : ∀ n : ℕ, Finset (Fin n)}
    (hS : ∀ n : ℕ, #(S n) = s n) (n : ℕ) (ω : Ω) : SimpleGraph (Fin n) :=
  (G n ω).map (Classical.choose (exists_perm_standardSinks (S n) (hS n))).toEmbedding

private lemma hasLaw_alignGraphSequence {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {s : ℕ → ℕ} {p : ℕ → unitInterval}
    {G : ∀ n : ℕ, Ω → SimpleGraph (Fin n)} (hG : ∀ n : ℕ, HasLaw (G n) G(Fin n, p n) P)
    {S : ∀ n : ℕ, Finset (Fin n)} (hS : ∀ n : ℕ, #(S n) = s n) (n : ℕ) :
    HasLaw (alignGraphSequence G hS n) G(Fin n, p n) P := by
  let perm : Equiv.Perm (Fin n) := Classical.choose (exists_perm_standardSinks (S n) (hS n))
  have hfun : alignGraphSequence G hS n = SimpleGraph.comap perm.symm ∘ G n := by
    ext ω u v
    simp only [Function.comp_apply, SimpleGraph.comap_adj, alignGraphSequence,
      Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, a, b, hadj, rfl, rfl⟩
      simpa [perm] using hadj
    · intro hadj
      exact ⟨fun h ↦ hadj.ne (congrArg perm.symm h), perm.symm u, perm.symm v, hadj,
        perm.apply_symm_apply u, perm.apply_symm_apply v⟩
  rw [hfun]
  have hcomp : HasLaw (SimpleGraph.comap perm.symm) G(Fin n, p n) G(Fin n, p n) :=
    ⟨(measurable_comap perm.symm).aemeasurable, map_comap_perm_binomialRandom perm.symm (p n)⟩
  exact hcomp.comp (hG n)

private lemma dirichletEigenvalueOrZero_alignGraphSequence {Ω : Type*} {s : ℕ → ℕ}
    (G : ∀ n : ℕ, Ω → SimpleGraph (Fin n)) {S : ∀ n : ℕ, Finset (Fin n)}
    (hS : ∀ n : ℕ, #(S n) = s n) (n : ℕ) (ω : Ω) :
    dirichletEigenvalueOrZero (G n ω) (S n) =
      dirichletEigenvalueOrZero (alignGraphSequence G hS n ω) (standardSinks n (s n)) := by
  have hσ0 := Classical.choose_spec (exists_perm_standardSinks (S n) (hS n))
  dsimp only [alignGraphSequence]
  generalize Classical.choose (exists_perm_standardSinks (S n) (hS n)) = perm at hσ0 ⊢
  rw [← hσ0]
  exact (dirichletEigenvalueOrZero_map (G n ω) (S n) perm).symm

/-- **Theorem 1(ii) (almost-sure law of large numbers under `(b)`)**: if `\lim_n s_n / n < 1`
and `\log n ≪ s_n p_n`, then on any probability space `(Ω, P)` supporting a sequence of `G(n, p_n)`
habitats `(G n, S n)` with `#(S n) = s n`, `\xi_n^{(S_n)}(G_n) / (s_n p_n) → 1` almost surely. -/
theorem tendsto_ae_dirichletEigenvalue_div {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {s : ℕ → ℕ} {p : ℕ → unitInterval} (hb : RegimeB s p)
    {G : ∀ n : ℕ, Ω → SimpleGraph (Fin n)}
    (hG : ∀ n : ℕ, HasLaw (G n) G(Fin n, p n) P)
    {S : ∀ n : ℕ, Finset (Fin n)} (hS : ∀ n : ℕ, #(S n) = s n) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦
        dirichletEigenvalueOrZero (G n ω) (S n) / ((s n : ℝ) * (p n : ℝ)))
        atTop (nhds 1) := by
  let G' := alignGraphSequence G hS
  have hG' : ∀ n : ℕ, HasLaw (G' n) G(Fin n, p n) P := hasLaw_alignGraphSequence hG hS
  filter_upwards [tendsto_ae_avgSinkDegree_div hb.toRegimeA hG',
    tendsto_ae_minSinkDegree_div hb hG'] with ω havg hmin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin havg ?_ ?_
  · filter_upwards [hb.eventually_bounds] with n ⟨_, hsn, _⟩
    have : Nonempty (NonSink (Fin n) (standardSinks n (s n))) :=
      (nonempty_nonSink_iff _).mpr (by rw [card_standardSinks hsn.le, Fintype.card_fin]; exact hsn)
    rw [minSinkDegreeOrZero_of_nonempty (G := G' n ω) (S := standardSinks n (s n)),
      dirichletEigenvalueOrZero_alignGraphSequence G hS,
      dirichletEigenvalueOrZero_of_nonempty (G := G' n ω) (S := standardSinks n (s n))]
    exact div_le_div_of_nonneg_right
      (minSinkDegree_le_dirichletEigenvalue (G' n ω) (standardSinks n (s n)))
      (mul_nonneg (Nat.cast_nonneg _) (p n).2.1)
  · filter_upwards [hb.eventually_bounds] with n ⟨_, hsn, _⟩
    have : Nonempty (NonSink (Fin n) (standardSinks n (s n))) :=
      (nonempty_nonSink_iff _).mpr (by rw [card_standardSinks hsn.le, Fintype.card_fin]; exact hsn)
    rw [dirichletEigenvalueOrZero_alignGraphSequence G hS,
      dirichletEigenvalueOrZero_of_nonempty (G := G' n ω) (S := standardSinks n (s n))]
    exact div_le_div_of_nonneg_right
      (dirichletEigenvalue_le_avgSinkDegree (G' n ω) (standardSinks n (s n)))
      (mul_nonneg (Nat.cast_nonneg _) (p n).2.1)

/-- **Theorem 1(ii) (almost-sure asymptotic upper bound under `(a)` or `(b)`)**: under regime
`(a)` (`\log n ≪ (n - s_n) p_n`) — and hence also under regime `(b)` — for `P`-a.e. `ω`,
`\limsup_n (\xi_n^{(S_n)}(G_n) / (s_n p_n)) ≤ 1`. -/
theorem ae_limsup_dirichletEigenvalue_div_le_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {s : ℕ → ℕ} {p : ℕ → unitInterval} (ha : RegimeA s p)
    {G : ∀ n : ℕ, Ω → SimpleGraph (Fin n)}
    (hG : ∀ n : ℕ, HasLaw (G n) G(Fin n, p n) P)
    {S : ∀ n : ℕ, Finset (Fin n)} (hS : ∀ n : ℕ, #(S n) = s n) :
    ∀ᵐ ω ∂P,
      Filter.limsup (fun n : ℕ ↦
        dirichletEigenvalueOrZero (G n ω) (S n) / ((s n : ℝ) * (p n : ℝ))) atTop ≤ 1 := by
  let G' := alignGraphSequence G hS
  have hG' : ∀ n : ℕ, HasLaw (G' n) G(Fin n, p n) P := hasLaw_alignGraphSequence hG hS
  filter_upwards [tendsto_ae_avgSinkDegree_div ha hG'] with ω havg
  have hle : ∀ᶠ n : ℕ in atTop,
      dirichletEigenvalueOrZero (G n ω) (S n) / ((s n : ℝ) * (p n : ℝ)) ≤
        avgSinkDegree (G' n ω) (standardSinks n (s n)) / ((s n : ℝ) * (p n : ℝ)) := by
    filter_upwards [ha.eventually_bounds] with n ⟨_, hsn, _⟩
    have : Nonempty (NonSink (Fin n) (standardSinks n (s n))) :=
      (nonempty_nonSink_iff _).mpr (by rw [card_standardSinks hsn.le, Fintype.card_fin]; exact hsn)
    rw [dirichletEigenvalueOrZero_alignGraphSequence G hS,
      dirichletEigenvalueOrZero_of_nonempty (G := G' n ω) (S := standardSinks n (s n))]
    exact div_le_div_of_nonneg_right
      (dirichletEigenvalue_le_avgSinkDegree (G' n ω) (standardSinks n (s n)))
      (mul_nonneg (Nat.cast_nonneg _) (p n).2.1)
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) atTop
      (fun n : ℕ ↦ dirichletEigenvalueOrZero (G n ω) (S n) / ((s n : ℝ) * (p n : ℝ))) :=
    Filter.isCoboundedUnder_le_of_le atTop (x := 0) fun n ↦ by
      by_cases h : Nonempty (NonSink (Fin n) (S n))
      · rw [dirichletEigenvalueOrZero_of_nonempty (G := G n ω) (S := S n)]
        exact div_nonneg (dirichletEigenvalue_nonneg (G n ω) (S n))
          (mul_nonneg (Nat.cast_nonneg _) (p n).2.1)
      · dsimp only [dirichletEigenvalueOrZero]
        rw [dite_eq_right h, zero_div]
  calc Filter.limsup (fun n : ℕ ↦
          dirichletEigenvalueOrZero (G n ω) (S n) / ((s n : ℝ) * (p n : ℝ))) atTop
      ≤ Filter.limsup (fun n : ℕ ↦
          avgSinkDegree (G' n ω) (standardSinks n (s n)) / ((s n : ℝ) * (p n : ℝ))) atTop :=
        Filter.limsup_le_limsup hle hcobdd havg.isBoundedUnder_le
    _ = 1 := havg.limsup_eq

/-- **Theorem 1 (viability threshold corollary — healthy regime)**: under assumption `(a)` (or
`(b)`), for every `\epsilon > 0`, if `\rho_n ≥ (1 + \epsilon) s_n p_n` eventually, then for
`P`-a.e. `ω`, eventually `dirichletEigenvalueOrZero (G n ω) (S n) ≤ ρ n` (i.e., `(G_n(ω), S_n)`
is healthy). -/
theorem ae_eventually_isHealthy_of_regimeA {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {s : ℕ → ℕ} {p : ℕ → unitInterval} (ha : RegimeA s p)
    {G : ∀ n : ℕ, Ω → SimpleGraph (Fin n)}
    (hG : ∀ n : ℕ, HasLaw (G n) G(Fin n, p n) P)
    {S : ∀ n : ℕ, Finset (Fin n)} (hS : ∀ n : ℕ, #(S n) = s n)
    {ε : ℝ} (hε : 0 < ε) {ρ : ℕ → ℝ}
    (hρ : ∀ᶠ n : ℕ in atTop, (1 + ε) * ((s n : ℝ) * (p n : ℝ)) ≤ ρ n) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      dirichletEigenvalueOrZero (G n ω) (S n) ≤ ρ n := by
  let G' := alignGraphSequence G hS
  have hG' : ∀ n : ℕ, HasLaw (G' n) G(Fin n, p n) P := hasLaw_alignGraphSequence hG hS
  filter_upwards [tendsto_ae_avgSinkDegree_div ha hG'] with ω havg
  have hlt_ev := tendsto_nhds.mp havg (Set.Iio (1 + ε)) isOpen_Iio (by simp [Set.mem_Iio]; linarith)
  filter_upwards [hlt_ev, hρ, ha.eventually_bounds] with n hlt hρn ⟨hs1_n, hsn, hp_pos⟩
  have : Nonempty (NonSink (Fin n) (standardSinks n (s n))) :=
    (nonempty_nonSink_iff _).mpr (by rw [card_standardSinks hsn.le, Fintype.card_fin]; exact hsn)
  rw [dirichletEigenvalueOrZero_alignGraphSequence G hS,
    dirichletEigenvalueOrZero_of_nonempty (G := G' n ω) (S := standardSinks n (s n))]
  have hs_pos : (0 : ℝ) < (s n : ℝ) := Nat.cast_pos.mpr hs1_n
  have hsp_pos : 0 < (s n : ℝ) * (p n : ℝ) := mul_pos hs_pos hp_pos
  have havg_le : avgSinkDegree (G' n ω) (standardSinks n (s n)) ≤
      (1 + ε) * ((s n : ℝ) * (p n : ℝ)) := ((div_lt_iff₀ hsp_pos).mp hlt).le
  exact (dirichletEigenvalue_le_avgSinkDegree (G' n ω) (standardSinks n (s n))).trans
    (havg_le.trans hρn)

/-- **Theorem 1 (viability threshold corollary — deadly regime)**: under assumption `(b)`, for
every `\epsilon > 0`, if `\rho_n ≤ (1 - \epsilon) s_n p_n` eventually, then for `P`-a.e. `ω`,
eventually `\rho_n < dirichletEigenvalueOrZero (G n ω) (S n)` (i.e., `(G_n(ω), S_n)` is deadly). -/
theorem ae_eventually_isDeadly_of_regimeB {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {s : ℕ → ℕ} {p : ℕ → unitInterval} (hb : RegimeB s p)
    {G : ∀ n : ℕ, Ω → SimpleGraph (Fin n)}
    (hG : ∀ n : ℕ, HasLaw (G n) G(Fin n, p n) P)
    {S : ∀ n : ℕ, Finset (Fin n)} (hS : ∀ n : ℕ, #(S n) = s n)
    {ε : ℝ} (hε : 0 < ε) {ρ : ℕ → ℝ}
    (hρ : ∀ᶠ n : ℕ in atTop, ρ n ≤ (1 - ε) * ((s n : ℝ) * (p n : ℝ))) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      ρ n < dirichletEigenvalueOrZero (G n ω) (S n) := by
  let G' := alignGraphSequence G hS
  have hG' : ∀ n : ℕ, HasLaw (G' n) G(Fin n, p n) P := hasLaw_alignGraphSequence hG hS
  filter_upwards [tendsto_ae_minSinkDegree_div hb hG'] with ω hmin
  have hgt_ev := tendsto_nhds.mp hmin (Set.Ioi (1 - ε)) isOpen_Ioi (by simp [Set.mem_Ioi]; linarith)
  filter_upwards [hgt_ev, hρ, hb.eventually_bounds] with n hgt hρn ⟨hs1_n, hsn, hp_pos⟩
  have hs_pos : (0 : ℝ) < (s n : ℝ) := Nat.cast_pos.mpr hs1_n
  have hsp_pos : 0 < (s n : ℝ) * (p n : ℝ) := mul_pos hs_pos hp_pos
  have : Nonempty (NonSink (Fin n) (standardSinks n (s n))) :=
    (nonempty_nonSink_iff _).mpr (by rw [card_standardSinks hsn.le, Fintype.card_fin]; exact hsn)
  rw [dirichletEigenvalueOrZero_alignGraphSequence G hS,
    dirichletEigenvalueOrZero_of_nonempty (G := G' n ω) (S := standardSinks n (s n))]
  rw [Set.mem_preimage, Set.mem_Ioi,
    minSinkDegreeOrZero_of_nonempty (G := G' n ω) (S := standardSinks n (s n))] at hgt
  have hmin_gt : (1 - ε) * ((s n : ℝ) * (p n : ℝ)) <
      (minSinkDegree (G' n ω) (standardSinks n (s n)) : ℝ) :=
    (lt_div_iff₀ hsp_pos).mp hgt
  exact hρn.trans_lt (hmin_gt.trans_le
    (minSinkDegree_le_dirichletEigenvalue (G' n ω) (standardSinks n (s n))))

end LawOfLargeNumbers

end

end Papers.arxiv_2604_00624
