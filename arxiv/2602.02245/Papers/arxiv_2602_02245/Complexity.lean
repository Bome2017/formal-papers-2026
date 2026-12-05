module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Dektor, Eugene Dumitrescu, Chao Yang,
   "Sampling two-dimensional isometric tensor network states", arXiv:2602.02245,
   https://arxiv.org/abs/2602.02245, DOI: https://doi.org/10.1016/j.jocs.2026.102939. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_02245.IsoTNSDefs
public import Papers.arxiv_2602_02245.IsoTNSSampling
public import Papers.arxiv_2602_02245.IsoTNSTopK
public import CslibFrontier.Probability.Divergence
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Computational Complexity Bounds and Kullback–Leibler Divergence

This module formalizes:

1. **Computational complexity bounds** from Sections 2.1, 3.1.1, 3.1.2, and 3.1.3 of
   `arXiv:2602.02245` (`main.tex`, lines 145, 228, 505–511,
   581–587):
   - 1D MPS canonicalization & sampling: `O(d L χ³)`.
   - Algorithm 3 (2D isoTNS row sampling): `O(L (d² χ³ + d χ⁴))`.
   - Algorithm 4 (full 2D isoTNS sampling): `O(L² d² χ⁶)` (improving on Moses Move `d² χ⁷`).
   - Algorithm 5 (2D isoTNS row top-$K$): repaired bound `O(L (d² K² χ³ + χ⁴ K² + d K χ⁴))`
     for `K ≤ χ`, together with `alg5_row_cost_missing_qr_term_counterexample` proving that
     the step-6 QR cost `O(χ⁴ K²)` (line 585) is omitted from the paper's row summary
     `O(L(d² K² χ³ + d K χ⁴))`.
   - Algorithm 6 (full 2D isoTNS top-$K$): `O(L² K² d² χ⁶)` for `K ≤ χ` (where the zip-up
     MPO-MPS contraction still dominates the repaired row cost).
2. **Kullback–Leibler divergence (`eq:KL`, line 719)** bridged directly to
   `InformationTheory.klDiv` and `Cslib.Probability.PMF`:
   - `klDivReal`, `klDivReal_eq_toReal_klDiv`, `klDivReal_nonneg`, `klDivReal_eq_zero_iff`,
     and Pinsker's inequality `dist_le_sqrt_klDivReal_div_two`.
   - Exact zero-KL theorems `isoSamplePMF_klDiv_eq_zero` (Algorithm 4) and
     `isoTopK_klDiv_eq_zero` (Algorithm 6 with complete support recovery).
-/

open scoped BigOperators Cslib.Probability.PMF

public section

namespace Papers.arxiv_2602_02245

/-! ### Part 1: Computational Cost Models and Complexity Bounds -/

/-- Dominant floating-point operation count of 1D MPS right-canonicalization (`main.tex`:145). -/
def mpsCanonicalizeCost (L d χ : ℕ) : ℕ :=
  L * (d * χ ^ 3)

/-- Dominant operation count of 1D MPS sampling (Algorithm 1, `main.tex`:228):
marginal contractions `O(d χ²)` plus conditional updates bounded by `O(d χ³)` across `L` sites. -/
def mpsSampleCost (L d χ : ℕ) : ℕ :=
  L * (d * χ ^ 2 + d * χ ^ 3)

/-- Per-column operation count of Algorithm 3 (`main.tex`:509):
step 2 marginal `d² χ³`, step 5 projection `d χ³`, step 6 QR `χ⁴`, step 7 contraction `d χ⁴`. -/
def isoRowSampleStepCost (d χ : ℕ) : ℕ :=
  d ^ 2 * χ ^ 3 + d * χ ^ 3 + χ ^ 4 + d * χ ^ 4

/-- Total operation count of Algorithm 3 across an `L`-column row (`main.tex`:509). -/
def isoRowSampleCost (L d χ : ℕ) : ℕ :=
  L * isoRowSampleStepCost d χ

/-- Total operation count of Algorithm 4 across an `L × L` lattice (`main.tex`:511):
`L` row samples plus `L` zip-up MPO-MPS row contractions of cost `L d² χ⁶`. -/
def isoSampleCost (L d χ : ℕ) : ℕ :=
  L * isoRowSampleCost L d χ + L * (L * d ^ 2 * χ ^ 6)

/-- Per-column operation count of Algorithm 5 (`main.tex`:584–585) for `K ≤ χ`:
step 2 marginal `d² K² χ³`, step 5 projection `d K² χ³`, step 6 QR `χ⁴ K²`,
step 7 contraction `d K χ⁴`. -/
def isoRowTopKStepCost (d K χ : ℕ) : ℕ :=
  d ^ 2 * K ^ 2 * χ ^ 3 + d * K ^ 2 * χ ^ 3 + χ ^ 4 * K ^ 2 + d * K * χ ^ 4

/-- Total operation count of Algorithm 5 across an `L`-column row (`main.tex`:585). -/
def isoRowTopKCost (L d K χ : ℕ) : ℕ :=
  L * isoRowTopKStepCost d K χ

/-- Total operation count of Algorithm 6 across an `L × L` lattice (`main.tex`:587):
`L` top-$K$ row sweeps plus `L` zip-up MPO-MPS contractions of cost `L K² d² χ⁶`. -/
def isoTopKCost (L d K χ : ℕ) : ℕ :=
  L * isoRowTopKCost L d K χ + L * (L * K ^ 2 * d ^ 2 * χ ^ 6)

/-- 1D MPS sampling scales as `O(L d χ³)` (`main.tex`:228). -/
theorem mpsSampleCost_le {L d χ : ℕ} (hχ : 1 ≤ χ) :
    mpsSampleCost L d χ ≤ 2 * (L * d * χ ^ 3) := by
  unfold mpsSampleCost
  have hχ2 : χ ^ 2 ≤ χ ^ 3 := by
    calc
      χ ^ 2 = χ ^ 2 * 1 := (mul_one _).symm
      _ ≤ χ ^ 2 * χ := Nat.mul_le_mul_left _ hχ
      _ = χ ^ 3 := by ring
  have hstep : d * χ ^ 2 + d * χ ^ 3 ≤ 2 * (d * χ ^ 3) := by
    have h1 : d * χ ^ 2 ≤ d * χ ^ 3 := Nat.mul_le_mul_left d hχ2
    omega
  calc
    L * (d * χ ^ 2 + d * χ ^ 3) ≤ L * (2 * (d * χ ^ 3)) := Nat.mul_le_mul_left L hstep
    _ = 2 * (L * d * χ ^ 3) := by ring

/-- Algorithm 3 row sampling scales as `O(L (d² χ³ + d χ⁴))` (`main.tex`:509). -/
theorem isoRowSampleCost_le {L d χ : ℕ} (hd : 1 ≤ d) :
    isoRowSampleCost L d χ ≤ 2 * (L * (d ^ 2 * χ ^ 3 + d * χ ^ 4)) := by
  unfold isoRowSampleCost isoRowSampleStepCost
  have hd2 : d ≤ d ^ 2 := by nlinarith
  have h1 : d * χ ^ 3 ≤ d ^ 2 * χ ^ 3 := Nat.mul_le_mul_right _ hd2
  have h2 : χ ^ 4 ≤ d * χ ^ 4 := by
    calc
      χ ^ 4 = 1 * χ ^ 4 := (one_mul _).symm
      _ ≤ d * χ ^ 4 := Nat.mul_le_mul_right _ hd
  have hstep : d ^ 2 * χ ^ 3 + d * χ ^ 3 + χ ^ 4 + d * χ ^ 4 ≤
      2 * (d ^ 2 * χ ^ 3 + d * χ ^ 4) := by omega
  calc
    L * (d ^ 2 * χ ^ 3 + d * χ ^ 3 + χ ^ 4 + d * χ ^ 4)
        ≤ L * (2 * (d ^ 2 * χ ^ 3 + d * χ ^ 4)) := Nat.mul_le_mul_left L hstep
    _ = 2 * (L * (d ^ 2 * χ ^ 3 + d * χ ^ 4)) := by ring

/-- Algorithm 4 full 2D sampling scales as `O(L² d² χ⁶)` (`main.tex`:511). -/
theorem isoSampleCost_le {L d χ : ℕ} (hd : 1 ≤ d) (hχ : 1 ≤ χ) :
    isoSampleCost L d χ ≤ 5 * (L ^ 2 * d ^ 2 * χ ^ 6) := by
  unfold isoSampleCost
  have hrow := isoRowSampleCost_le (L := L) (d := d) (χ := χ) hd
  have hd2 : d ≤ d ^ 2 := by nlinarith
  have hχ3 : χ ^ 3 ≤ χ ^ 6 := by
    have h1 : 1 ≤ χ ^ 3 := Nat.one_le_pow 3 χ hχ
    calc
      χ ^ 3 = χ ^ 3 * 1 := (mul_one _).symm
      _ ≤ χ ^ 3 * χ ^ 3 := Nat.mul_le_mul_left _ h1
      _ = χ ^ 6 := by ring
  have hχ4 : χ ^ 4 ≤ χ ^ 6 := by
    have h1 : 1 ≤ χ ^ 2 := Nat.one_le_pow 2 χ hχ
    calc
      χ ^ 4 = χ ^ 4 * 1 := (mul_one _).symm
      _ ≤ χ ^ 4 * χ ^ 2 := Nat.mul_le_mul_left _ h1
      _ = χ ^ 6 := by ring
  have ht1 : d ^ 2 * χ ^ 3 ≤ d ^ 2 * χ ^ 6 := Nat.mul_le_mul_left _ hχ3
  have ht2 : d * χ ^ 4 ≤ d ^ 2 * χ ^ 6 := by
    calc
      d * χ ^ 4 ≤ d ^ 2 * χ ^ 4 := Nat.mul_le_mul_right _ hd2
      _ ≤ d ^ 2 * χ ^ 6 := Nat.mul_le_mul_left _ hχ4
  have hrow_dom : isoRowSampleCost L d χ ≤ 4 * (L * d ^ 2 * χ ^ 6) := by
    calc
      isoRowSampleCost L d χ ≤ 2 * (L * (d ^ 2 * χ ^ 3 + d * χ ^ 4)) := hrow
      _ ≤ 2 * (L * (d ^ 2 * χ ^ 6 + d ^ 2 * χ ^ 6)) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left L (Nat.add_le_add ht1 ht2))
      _ = 4 * (L * d ^ 2 * χ ^ 6) := by ring
  calc
    L * isoRowSampleCost L d χ + L * (L * d ^ 2 * χ ^ 6)
        ≤ L * (4 * (L * d ^ 2 * χ ^ 6)) + L * (L * d ^ 2 * χ ^ 6) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left L hrow_dom) _
    _ = 5 * (L ^ 2 * d ^ 2 * χ ^ 6) := by ring

/-- Repaired Algorithm 5 row complexity bound (`main.tex`:584–585):
including the step-6 QR cost `χ⁴ K²` yields `O(L (d² K² χ³ + χ⁴ K² + d K χ⁴))`. -/
theorem isoRowTopKCost_repaired_le {L d K χ : ℕ} (hd : 1 ≤ d) :
    isoRowTopKCost L d K χ ≤
      2 * (L * (d ^ 2 * K ^ 2 * χ ^ 3 + χ ^ 4 * K ^ 2 + d * K * χ ^ 4)) := by
  unfold isoRowTopKCost isoRowTopKStepCost
  have hd2 : d ≤ d ^ 2 := by nlinarith
  have h1 : d * K ^ 2 * χ ^ 3 ≤ d ^ 2 * K ^ 2 * χ ^ 3 := by
    calc
      d * K ^ 2 * χ ^ 3 = d * (K ^ 2 * χ ^ 3) := by ring
      _ ≤ d ^ 2 * (K ^ 2 * χ ^ 3) := Nat.mul_le_mul_right _ hd2
      _ = d ^ 2 * K ^ 2 * χ ^ 3 := by ring
  have hstep : d ^ 2 * K ^ 2 * χ ^ 3 + d * K ^ 2 * χ ^ 3 + χ ^ 4 * K ^ 2 + d * K * χ ^ 4 ≤
      2 * (d ^ 2 * K ^ 2 * χ ^ 3 + χ ^ 4 * K ^ 2 + d * K * χ ^ 4) := by omega
  calc
    L * (d ^ 2 * K ^ 2 * χ ^ 3 + d * K ^ 2 * χ ^ 3 + χ ^ 4 * K ^ 2 + d * K * χ ^ 4)
        ≤ L * (2 * (d ^ 2 * K ^ 2 * χ ^ 3 + χ ^ 4 * K ^ 2 + d * K * χ ^ 4)) :=
          Nat.mul_le_mul_left L hstep
    _ = 2 * (L * (d ^ 2 * K ^ 2 * χ ^ 3 + χ ^ 4 * K ^ 2 + d * K * χ ^ 4)) := by ring

/-- Algorithm 6 full 2D top-$K$ search still scales as `O(L² K² d² χ⁶)` (`main.tex`:587) even with
the repaired step-6 QR term `χ⁴ K²` included. -/
theorem isoTopKCost_le {L d K χ : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K) (hχ : 1 ≤ χ) :
    isoTopKCost L d K χ ≤ 7 * (L ^ 2 * K ^ 2 * d ^ 2 * χ ^ 6) := by
  unfold isoTopKCost
  have hrow := isoRowTopKCost_repaired_le (L := L) (d := d) (K := K) (χ := χ) hd
  have hd2 : d ≤ d ^ 2 := by nlinarith
  have h1d2 : 1 ≤ d ^ 2 := Nat.one_le_pow 2 d hd
  have hK2 : K ≤ K ^ 2 := by nlinarith
  have hχ3 : χ ^ 3 ≤ χ ^ 6 := by
    have h1 : 1 ≤ χ ^ 3 := Nat.one_le_pow 3 χ hχ
    calc
      χ ^ 3 = χ ^ 3 * 1 := (mul_one _).symm
      _ ≤ χ ^ 3 * χ ^ 3 := Nat.mul_le_mul_left _ h1
      _ = χ ^ 6 := by ring
  have hχ4 : χ ^ 4 ≤ χ ^ 6 := by
    have h1 : 1 ≤ χ ^ 2 := Nat.one_le_pow 2 χ hχ
    calc
      χ ^ 4 = χ ^ 4 * 1 := (mul_one _).symm
      _ ≤ χ ^ 4 * χ ^ 2 := Nat.mul_le_mul_left _ h1
      _ = χ ^ 6 := by ring
  have ht1 : d ^ 2 * K ^ 2 * χ ^ 3 ≤ K ^ 2 * d ^ 2 * χ ^ 6 := by
    calc
      d ^ 2 * K ^ 2 * χ ^ 3 = (K ^ 2 * d ^ 2) * χ ^ 3 := by ring
      _ ≤ (K ^ 2 * d ^ 2) * χ ^ 6 := Nat.mul_le_mul_left _ hχ3
      _ = K ^ 2 * d ^ 2 * χ ^ 6 := by ring
  have ht2 : χ ^ 4 * K ^ 2 ≤ K ^ 2 * d ^ 2 * χ ^ 6 := by
    calc
      χ ^ 4 * K ^ 2 = K ^ 2 * 1 * χ ^ 4 := by ring
      _ ≤ K ^ 2 * d ^ 2 * χ ^ 4 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1d2)
      _ ≤ K ^ 2 * d ^ 2 * χ ^ 6 := Nat.mul_le_mul_left _ hχ4
  have ht3 : d * K * χ ^ 4 ≤ K ^ 2 * d ^ 2 * χ ^ 6 := by
    calc
      d * K * χ ^ 4 = K * d * χ ^ 4 := by ring
      _ ≤ K ^ 2 * d ^ 2 * χ ^ 4 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hK2 hd2)
      _ ≤ K ^ 2 * d ^ 2 * χ ^ 6 := Nat.mul_le_mul_left _ hχ4
  have hrow_dom : isoRowTopKCost L d K χ ≤ 6 * (L * K ^ 2 * d ^ 2 * χ ^ 6) := by
    have hsum : d ^ 2 * K ^ 2 * χ ^ 3 + χ ^ 4 * K ^ 2 + d * K * χ ^ 4 ≤
        3 * (K ^ 2 * d ^ 2 * χ ^ 6) := by omega
    calc
      isoRowTopKCost L d K χ
          ≤ 2 * (L * (d ^ 2 * K ^ 2 * χ ^ 3 + χ ^ 4 * K ^ 2 + d * K * χ ^ 4)) := hrow
      _ ≤ 2 * (L * (3 * (K ^ 2 * d ^ 2 * χ ^ 6))) :=
        Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left L hsum)
      _ = 6 * (L * K ^ 2 * d ^ 2 * χ ^ 6) := by ring
  calc
    L * isoRowTopKCost L d K χ + L * (L * K ^ 2 * d ^ 2 * χ ^ 6)
        ≤ L * (6 * (L * K ^ 2 * d ^ 2 * χ ^ 6)) + L * (L * K ^ 2 * d ^ 2 * χ ^ 6) :=
          Nat.add_le_add_right (Nat.mul_le_mul_left L hrow_dom) _
    _ = 7 * (L ^ 2 * K ^ 2 * d ^ 2 * χ ^ 6) := by ring

/-- **Counterexample to Algorithm 5 row complexity summary (`main.tex`, line 585)**:
line 585 notes that step 6 performs a QR decomposition of cost `O(χ⁴ K²)` (for `K ≤ χ`), but
omits `χ⁴ K²` from the final row sum `O(L (d² K² χ³ + d K χ⁴))`. For fixed qubit dimension `d = 2`
and `K = χ` (satisfying `K ≤ χ`), the step-6 QR cost `χ⁴ K² = χ⁶` grows strictly faster than
`d² K² χ³ + d K χ⁴ = 6 χ⁵`, so no constant `C` bounds `χ⁴ K²` by `C (d² K² χ³ + d K χ⁴)`. -/
theorem alg5_row_cost_missing_qr_term_counterexample :
    ∀ C : ℝ, ∃ χ : ℕ, 1 ≤ χ ∧
      (χ : ℝ) ^ 4 * (χ : ℝ) ^ 2 >
        C * (2 ^ 2 * (χ : ℝ) ^ 2 * (χ : ℝ) ^ 3 + 2 * (χ : ℝ) * (χ : ℝ) ^ 4) := by
  intro C
  obtain ⟨N, hN⟩ := exists_nat_gt (6 * max C 0)
  refine ⟨N + 1, Nat.succ_le_succ (Nat.zero_le N), ?_⟩
  have hχ_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have hχ5_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) ^ 5 := pow_pos hχ_pos 5
  have hgt : 6 * C < ((N + 1 : ℕ) : ℝ) := by
    have hC : 6 * C ≤ 6 * max C 0 := by nlinarith [le_max_left C 0]
    have hN1 : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self N
    linarith
  have hmul : (6 * C) * ((N + 1 : ℕ) : ℝ) ^ 5 < ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 5 :=
    mul_lt_mul_of_pos_right hgt hχ5_pos
  have hlhs : ((N + 1 : ℕ) : ℝ) ^ 4 * ((N + 1 : ℕ) : ℝ) ^ 2 =
      ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 5 := by ring
  have hrhs : C * (2 ^ 2 * ((N + 1 : ℕ) : ℝ) ^ 2 * ((N + 1 : ℕ) : ℝ) ^ 3 +
      2 * ((N + 1 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 4) =
      (6 * C) * ((N + 1 : ℕ) : ℝ) ^ 5 := by ring
  linarith

/-! ### Part 2: Kullback–Leibler Divergence (`eq:KL`, Section 4.2–4.3) -/

/-- Finite-sum Kullback–Leibler divergence `D_KL(p, q) = ∑ σ, p(σ) log(p(σ) / q(σ))` in nats
(`eq:KL`, `main.tex`, line 719). -/
noncomputable def klDivReal {ι : Type*} [Fintype ι] (p q : PMF ι) : ℝ :=
  ∑ σ : ι, (p σ).toReal * Real.log ((p σ).toReal / (q σ).toReal)

/-- Bridge to Mathlib's `InformationTheory.klDiv` via `Cslib.Probability.PMF`. -/
theorem klDivReal_eq_toReal_klDiv {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {p q : PMF ι} (h : p.support ⊆ q.support) :
    klDivReal p q = (InformationTheory.klDiv p.toMeasure q.toMeasure).toReal :=
  (Cslib.Probability.PMF.toReal_klDiv_toMeasure h).symm

/-- Gibbs' inequality: `0 ≤ klDivReal p q` whenever `p.support ⊆ q.support`. -/
theorem klDivReal_nonneg {ι : Type*} [Fintype ι] {p q : PMF ι} (h : p.support ⊆ q.support) :
    0 ≤ klDivReal p q :=
  Cslib.Probability.PMF.sum_mul_log_div_nonneg h

/-- `klDivReal p q = 0` iff `p = q` (for `p.support ⊆ q.support`). -/
theorem klDivReal_eq_zero_iff {ι : Type*} [Fintype ι] {p q : PMF ι} (h : p.support ⊆ q.support) :
    klDivReal p q = 0 ↔ p = q :=
  Cslib.Probability.PMF.sum_mul_log_div_eq_zero_iff h

/-- Pinsker's inequality (`Cslib.Probability.PMF.two_mul_dist_sq_le_sum_mul_log_div`):
statistical distance is bounded by `√(D_KL(p, q) / 2)`. -/
theorem dist_le_sqrt_klDivReal_div_two {ι : Type*} [Fintype ι] {p q : PMF ι}
    (h : p.support ⊆ q.support) :
    dist p q ≤ Real.sqrt (klDivReal p q / 2) :=
  Real.le_sqrt_of_sq_le (by
    have hp := Cslib.Probability.PMF.two_mul_dist_sq_le_sum_mul_log_div h
    change 2 * dist p q ^ 2 ≤ klDivReal p q at hp
    linarith)

/-- **Zero KL divergence for exact Algorithm 4 sampling (`main.tex`, line 721)**:
without MPO-MPS truncation error, the Algorithm 4 sampling distribution has identically zero
KL divergence from the exact Born distribution `Cslib.Quantum.measure g.state hNorm`. -/
theorem isoSamplePMF_klDiv_eq_zero {M N d : ℕ} (g : PEPS (M + 1) (N + 1) d)
    (hIso : g.IsIsoTNS) (hNorm : ‖g.state‖ = 1) :
    klDivReal (g.isoSamplePMF hIso hNorm) (Cslib.Quantum.measure g.state hNorm) = 0 := by
  have heq := g.isoSamplePMF_eq_measure hIso hNorm
  have hsupp :
      (g.isoSamplePMF hIso hNorm).support ⊆ (Cslib.Quantum.measure g.state hNorm).support := by
    rw [heq]
  exact (klDivReal_eq_zero_iff hsupp).mpr heq

/-- Convert an exact full-support Algorithm 6 output (`g.isoTopKRun K`) on a unit-norm 2D isoTNS
into a `PMF` over `Fin (M + 1) → Fin (N + 1) → Fin d`. -/
noncomputable def topKResultPMF {M N d : ℕ} (K : ℕ) (g : PEPS (M + 1) (N + 1) d)
    (hIso : g.IsIsoTNS) (hNorm : ‖g.state‖ = 1)
    (hCard : (Finset.univ.filter fun σ : Fin (M + 1) → Fin (N + 1) → Fin d ↦
      0 < g.bornProb σ).card ≤ K) :
    PMF (Fin (M + 1) → Fin (N + 1) → Fin d) :=
  let out := g.isoTopKRun K
  PMF.ofFintype
    (fun σ ↦ ∑ m : Fin out.kOut, if out.strings m = σ then ENNReal.ofReal (out.probs m) else 0) <|
    by
      have hrec := PEPSGrid.isoTopKRun_recovers_support K g hIso hCard
      have hprobs := PEPSGrid.isoTopKRun_probs_eq K g hIso
      rw [Finset.sum_comm]
      have hinner : ∀ m : Fin out.kOut,
          (∑ σ : Fin (M + 1) → Fin (N + 1) → Fin d,
            if out.strings m = σ then ENNReal.ofReal (out.probs m) else 0) =
            ENNReal.ofReal (out.probs m) := fun m ↦ by
        rw [Finset.sum_eq_single (out.strings m)]
        · simp
        · intro σ _ hne
          simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ ↦ by
        rw [hprobs m, PEPSGrid.bornProb_eq]
        exact sq_nonneg _), hrec.2, hNorm, one_pow, ENNReal.ofReal_one]

/-- When `g` has at most `K` positive-probability configurations, `topKResultPMF K g` equals the
exact Born distribution `Cslib.Quantum.measure g.state hNorm`. -/
theorem topKResultPMF_eq_measure {M N d : ℕ} (K : ℕ) (g : PEPS (M + 1) (N + 1) d)
    (hIso : g.IsIsoTNS) (hNorm : ‖g.state‖ = 1)
    (hCard : (Finset.univ.filter fun σ : Fin (M + 1) → Fin (N + 1) → Fin d ↦
      0 < g.bornProb σ).card ≤ K) :
    topKResultPMF K g hIso hNorm hCard = Cslib.Quantum.measure g.state hNorm := by
  have hinj := PEPSGrid.isoTopKRun_injective K g hIso
  have hprobs := PEPSGrid.isoTopKRun_probs_eq K g hIso
  have hrec := (PEPSGrid.isoTopKRun_recovers_support K g hIso hCard).1
  ext σ
  change (∑ m : Fin (g.isoTopKRun K).kOut,
      if (g.isoTopKRun K).strings m = σ then ENNReal.ofReal ((g.isoTopKRun K).probs m) else 0) =
    Cslib.Quantum.measure g.state hNorm σ
  rw [Cslib.Quantum.measure_apply]
  have hmeas : ‖g.state.ofLp σ‖ ^ 2 = g.bornProb σ := by
    rw [PEPSGrid.state_apply, PEPSGrid.bornProb_eq]
  rw [hmeas]
  by_cases hpos : 0 < g.bornProb σ
  · obtain ⟨m₀, hm₀⟩ := hrec σ hpos
    rw [Finset.sum_eq_single m₀]
    · rw [ite_eq_left hm₀, hprobs m₀, hm₀]
    · intro m _ hne
      have hstr : (g.isoTopKRun K).strings m ≠ σ := fun h ↦ hne (hinj (h.trans hm₀.symm))
      rw [ite_eq_right hstr]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have h0 : g.bornProb σ = 0 :=
      le_antisymm (not_lt.mp hpos) (by rw [PEPSGrid.bornProb_eq]; exact sq_nonneg _)
    rw [h0, ENNReal.ofReal_zero]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    split_ifs with h
    · rw [hprobs m, h, h0, ENNReal.ofReal_zero]
    · rfl

/-- **Zero KL divergence for exact full-support Algorithm 6 top-$K$ search (`main.tex`:743–744)**:
whenever a unit-norm 2D isoTNS `g` has at most `K` positive-probability configurations, the
distribution reconstructed by Algorithm 6 has identically zero KL divergence from the exact Born
distribution. -/
theorem isoTopK_klDiv_eq_zero {M N d : ℕ} (K : ℕ) (g : PEPS (M + 1) (N + 1) d)
    (hIso : g.IsIsoTNS) (hNorm : ‖g.state‖ = 1)
    (hCard : (Finset.univ.filter fun σ : Fin (M + 1) → Fin (N + 1) → Fin d ↦
      0 < g.bornProb σ).card ≤ K) :
    klDivReal (topKResultPMF K g hIso hNorm hCard) (Cslib.Quantum.measure g.state hNorm) = 0 := by
  have heq := topKResultPMF_eq_measure K g hIso hNorm hCard
  have hsupp :
      (topKResultPMF K g hIso hNorm hCard).support ⊆
        (Cslib.Quantum.measure g.state hNorm).support := by rw [heq]
  exact (klDivReal_eq_zero_iff hsupp).mpr heq

end Papers.arxiv_2602_02245

end
