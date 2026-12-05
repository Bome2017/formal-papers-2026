module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Fitzsimons, "Pure-DP Statistical Query
   Release at the Conjectured Square-Root Rate", arXiv:2607.20418,
   https://arxiv.org/abs/2607.20418. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Privacy.DifferentialPrivacy.Basic
public import CslibFrontier.Privacy.DifferentialPrivacy.Hamming
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2607_20418.AnalyticTools
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transcript privacy envelope and radial blocking for `arXiv:2607.20418`

This module formalizes Sections 4 (`sec:envelope`) and 7 (`sec:blocking`) of Jack Fitzsimons,
*Pure-DP Statistical Query Release at the Conjectured Square-Root Rate* (`arXiv:2607.20418`),
parameterized by an arbitrary positive finite-transcript base family `baseMass` so that both
the worst-coordinate mechanism (`MainLInf`) and the normalized Euclidean mechanism
(`EuclideanRate`) share the exact same privacy and blocked-summation proofs:

* Distance-penalized likelihood envelope `envelopeUnnorm`, normalizer `envelopeNormalizer`,
  normalized transcript law `envelopePMF`, and decoded mechanism `envelopeMechanism`
  (equations (4.1) and (4.2)).
* Proposition 4.1 (`prop:envelope-privacy`): `envelopePMF_differentiallyPrivate` and
  `envelopeMechanism_differentiallyPrivate`, proving pure `ε`-differential privacy via
  `Cslib.Privacy.DifferentiallyPrivate`.
* Lemma 7.1 (`lem:blocked-shell-sum`): `blockWeight_le`, `sum_blockWeight_le`, and
  `sum_mul_blockWeight_le` (equations (7.2), (7.7)–(7.10)).
* Radial-blocking normalizer and utility bounds `envelopeNormalizer_le` and
  `envelopePMF_expect_le` (equations (7.6), (7.11)–(7.14), and (9.11)).
-/

open scoped BigOperators ENNReal

public section

namespace Papers.arxiv_2607_20418

section EnvelopePrivacy

variable {D Ω R : Type*} [Fintype D] [Nonempty D] [DecidableEq D]

/-- Unnormalized distance-penalized likelihood envelope
`p̃_x(ω) = max_{y ∈ D^n} exp(-(ε / 2) d_H(x, y)) p_y(ω)` (equation (4.1)). -/
noncomputable def envelopeUnnorm {n : ℕ} (baseMass : (Fin n → D) → Ω → ℝ)
    (ε : ℝ) (x : Fin n → D) (ω : Ω) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    fun y : Fin n → D ↦ Real.exp (-(ε / 2) * (hammingDist x y : ℝ)) * baseMass y ω

/-- The unnormalized envelope pointwise dominates the base mass `p_x(ω)`. -/
theorem baseMass_le_envelopeUnnorm {n : ℕ} (baseMass : (Fin n → D) → Ω → ℝ)
    (ε : ℝ) (x : Fin n → D) (ω : Ω) :
    baseMass x ω ≤ envelopeUnnorm baseMass ε x ω := by
  rw [envelopeUnnorm]
  have hle : Real.exp (-(ε / 2) * (hammingDist x x : ℝ)) * baseMass x ω ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun y : Fin n → D ↦ Real.exp (-(ε / 2) * (hammingDist x y : ℝ)) * baseMass y ω) :=
    Finset.le_sup' (f := fun y : Fin n → D ↦
      Real.exp (-(ε / 2) * (hammingDist x y : ℝ)) * baseMass y ω) (Finset.mem_univ x)
  simpa only [hammingDist_self, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul] using hle

/-- Positivity of `envelopeUnnorm` when the base family is pointwise positive. -/
theorem envelopeUnnorm_pos {n : ℕ} {baseMass : (Fin n → D) → Ω → ℝ}
    (hpos : ∀ y ω, 0 < baseMass y ω) (ε : ℝ) (x : Fin n → D) (ω : Ω) :
    0 < envelopeUnnorm baseMass ε x ω :=
  lt_of_lt_of_le (hpos x ω) (baseMass_le_envelopeUnnorm baseMass ε x ω)

/-- Adjacent databases change `envelopeUnnorm` by at most `exp(ε / 2)`. -/
theorem envelopeUnnorm_adj_le {n : ℕ} {baseMass : (Fin n → D) → Ω → ℝ}
    (hnn : ∀ y ω, 0 ≤ baseMass y ω) {ε : ℝ} (hε : 0 ≤ ε)
    {x x' : Fin n → D} (hadj : Cslib.Privacy.HammingAdjacent x x') (ω : Ω) :
    envelopeUnnorm baseMass ε x ω ≤ Real.exp (ε / 2) * envelopeUnnorm baseMass ε x' ω := by
  have hd : hammingDist x x' ≤ 1 := Cslib.Privacy.hammingAdjacent_iff_hammingDist_le_one.mp hadj
  rw [envelopeUnnorm]
  refine Finset.sup'_le _ _ fun y _ ↦ ?_
  have htri : (hammingDist x' y : ℝ) ≤ (hammingDist x y : ℝ) + 1 := by
    have hnat : hammingDist x' y ≤ hammingDist x' x + hammingDist x y := hammingDist_triangle x' x y
    rw [hammingDist_comm x' x] at hnat
    exact_mod_cast le_trans hnat (by omega)
  have hexp : Real.exp (-(ε / 2) * (hammingDist x y : ℝ)) ≤
      Real.exp (ε / 2) * Real.exp (-(ε / 2) * (hammingDist x' y : ℝ)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  calc Real.exp (-(ε / 2) * (hammingDist x y : ℝ)) * baseMass y ω
      ≤ (Real.exp (ε / 2) * Real.exp (-(ε / 2) * (hammingDist x' y : ℝ))) * baseMass y ω :=
        mul_le_mul_of_nonneg_right hexp (hnn y ω)
    _ = Real.exp (ε / 2) * (Real.exp (-(ε / 2) * (hammingDist x' y : ℝ)) * baseMass y ω) := by
        ring
    _ ≤ Real.exp (ε / 2) * envelopeUnnorm baseMass ε x' ω :=
        mul_le_mul_of_nonneg_left
          (Finset.le_sup' (f := fun z : Fin n → D ↦
            Real.exp (-(ε / 2) * (hammingDist x' z : ℝ)) * baseMass z ω) (Finset.mem_univ y))
          (Real.exp_pos _).le

variable [Fintype Ω]

/-- Envelope normalizer `Z_x = ∑_ω p̃_x(ω)` (equation (4.1)). -/
noncomputable def envelopeNormalizer {n : ℕ} (baseMass : (Fin n → D) → Ω → ℝ)
    (ε : ℝ) (x : Fin n → D) : ℝ :=
  ∑ ω : Ω, envelopeUnnorm baseMass ε x ω

/-- Lower bound `1 ≤ Z_x` on the envelope normalizer. -/
theorem one_le_envelopeNormalizer {n : ℕ} {baseMass : (Fin n → D) → Ω → ℝ}
    (hsum : ∀ y, ∑ ω : Ω, baseMass y ω = 1) (ε : ℝ) (x : Fin n → D) :
    1 ≤ envelopeNormalizer baseMass ε x := by
  rw [← hsum x, envelopeNormalizer]
  exact Finset.sum_le_sum fun ω _ ↦ baseMass_le_envelopeUnnorm baseMass ε x ω

/-- Adjacent databases change `envelopeNormalizer` by at most `exp(ε / 2)`. -/
theorem envelopeNormalizer_adj_le {n : ℕ} {baseMass : (Fin n → D) → Ω → ℝ}
    (hnn : ∀ y ω, 0 ≤ baseMass y ω) {ε : ℝ} (hε : 0 ≤ ε)
    {x x' : Fin n → D} (hadj : Cslib.Privacy.HammingAdjacent x x') :
    envelopeNormalizer baseMass ε x ≤ Real.exp (ε / 2) * envelopeNormalizer baseMass ε x' := by
  rw [envelopeNormalizer, envelopeNormalizer, Finset.mul_sum]
  exact Finset.sum_le_sum fun ω _ ↦ envelopeUnnorm_adj_le hnn hε hadj ω

/-- Normalized envelope mass function `p̂_x(ω) = p̃_x(ω) / Z_x` (equation (4.2)). -/
noncomputable def envelopeMass {n : ℕ} (baseMass : (Fin n → D) → Ω → ℝ)
    (ε : ℝ) (x : Fin n → D) (ω : Ω) : ℝ :=
  envelopeUnnorm baseMass ε x ω / envelopeNormalizer baseMass ε x

/-- Nonnegativity of `envelopeMass`. -/
theorem envelopeMass_nonneg {n : ℕ} {baseMass : (Fin n → D) → Ω → ℝ}
    (hnn : ∀ y ω, 0 ≤ baseMass y ω) (hsum : ∀ y, ∑ ω : Ω, baseMass y ω = 1)
    (ε : ℝ) (x : Fin n → D) (ω : Ω) :
    0 ≤ envelopeMass baseMass ε x ω :=
  div_nonneg (le_trans (hnn x ω) (baseMass_le_envelopeUnnorm baseMass ε x ω))
    (lt_of_lt_of_le zero_lt_one (one_le_envelopeNormalizer hsum ε x)).le

/-- `envelopeMass` sums to `1`. -/
theorem sum_envelopeMass_eq_one {n : ℕ} {baseMass : (Fin n → D) → Ω → ℝ}
    (hsum : ∀ y, ∑ ω : Ω, baseMass y ω = 1) (ε : ℝ) (x : Fin n → D) :
    ∑ ω : Ω, envelopeMass baseMass ε x ω = 1 := by
  simp only [envelopeMass, ← Finset.sum_div]
  have hZ : 0 < envelopeNormalizer baseMass ε x :=
    lt_of_lt_of_le zero_lt_one (one_le_envelopeNormalizer hsum ε x)
  exact div_self hZ.ne'

/-- Normalized envelope transcript law `P̂_x` as a `PMF` (equation (4.2)). -/
noncomputable def envelopePMF {n : ℕ} (baseMass : (Fin n → D) → Ω → ℝ)
    (hnn : ∀ y ω, 0 ≤ baseMass y ω) (hsum : ∀ y, ∑ ω : Ω, baseMass y ω = 1)
    (ε : ℝ) (x : Fin n → D) : PMF Ω :=
  pmfOfReal (envelopeMass baseMass ε x) (envelopeMass_nonneg hnn hsum ε x)
    (sum_envelopeMass_eq_one hsum ε x)

/-- Real-valued mass of `envelopePMF`. -/
theorem envelopePMF_apply_toReal {n : ℕ} (baseMass : (Fin n → D) → Ω → ℝ)
    (hnn : ∀ y ω, 0 ≤ baseMass y ω) (hsum : ∀ y, ∑ ω : Ω, baseMass y ω = 1)
    (ε : ℝ) (x : Fin n → D) (ω : Ω) :
    (envelopePMF baseMass hnn hsum ε x ω).toReal = envelopeMass baseMass ε x ω :=
  pmfOfReal_apply_toReal _ _ _ ω

/-- Decoded envelope mechanism `M(x) = Ans(ω)` for `ω ~ P̂_x` (equation (4.2)). -/
noncomputable def envelopeMechanism {n : ℕ} (baseMass : (Fin n → D) → Ω → ℝ)
    (hnn : ∀ y ω, 0 ≤ baseMass y ω) (hsum : ∀ y, ∑ ω : Ω, baseMass y ω = 1)
    (ε : ℝ) (ans : Ω → R) (x : Fin n → D) : PMF R :=
  (envelopePMF baseMass hnn hsum ε x).map ans

/-- The decoded envelope mechanism has finite output support. -/
theorem envelopeMechanism_finite_support {n : ℕ} (baseMass : (Fin n → D) → Ω → ℝ)
    (hnn : ∀ y ω, 0 ≤ baseMass y ω) (hsum : ∀ y, ∑ ω : Ω, baseMass y ω = 1)
    (ε : ℝ) (ans : Ω → R) (x : Fin n → D) :
    (envelopeMechanism baseMass hnn hsum ε ans x).support.Finite :=
  finite_support_map _ _

/-- Expectation of a real score under `envelopeMechanism` equals the finite transcript
expectation under `envelopePMF`. -/
theorem tsum_toReal_envelopeMechanism_mul {n : ℕ} (baseMass : (Fin n → D) → Ω → ℝ)
    (hnn : ∀ y ω, 0 ≤ baseMass y ω) (hsum : ∀ y, ∑ ω : Ω, baseMass y ω = 1)
    (ε : ℝ) (ans : Ω → R) (x : Fin n → D) (g : R → ℝ) :
    (∑' y, (envelopeMechanism baseMass hnn hsum ε ans x y).toReal * g y) =
      finiteExpect (envelopePMF baseMass hnn hsum ε x) (fun ω ↦ g (ans ω)) := by
  rw [envelopeMechanism, tsum_toReal_map_mul, envelopePMF, finiteExpect_pmfOfReal]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [pmfOfReal_apply_toReal]

/-- **Proposition 4.1 (transcript law, `prop:envelope-privacy`)**: the normalized transcript
envelope `P̂` is pure `ε`-differentially private under Hamming adjacency. -/
theorem envelopePMF_differentiallyPrivate {n : ℕ} (baseMass : (Fin n → D) → Ω → ℝ)
    (hnn : ∀ y ω, 0 ≤ baseMass y ω) (hsum : ∀ y, ∑ ω : Ω, baseMass y ω = 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    Cslib.Privacy.DifferentiallyPrivate Cslib.Privacy.HammingAdjacent
      (envelopePMF baseMass hnn hsum ε) ε 0 := by
  refine Cslib.Privacy.DifferentiallyPrivate.of_apply_le fun x x' hadj ω ↦ ?_
  rw [envelopePMF, envelopePMF, pmfOfReal_apply, pmfOfReal_apply,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [envelopeMass, envelopeMass]
  have hZx : 0 < envelopeNormalizer baseMass ε x :=
    lt_of_lt_of_le zero_lt_one (one_le_envelopeNormalizer hsum ε x)
  have hZx' : 0 < envelopeNormalizer baseMass ε x' :=
    lt_of_lt_of_le zero_lt_one (one_le_envelopeNormalizer hsum ε x')
  have hnum := envelopeUnnorm_adj_le hnn hε hadj ω
  have hden := envelopeNormalizer_adj_le hnn hε hadj.symm
  have hsplit : Real.exp ε = Real.exp (ε / 2) * Real.exp (ε / 2) := by
    rw [← Real.exp_add, add_halves]
  rw [div_le_iff₀ hZx, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hZx', hsplit]
  calc envelopeUnnorm baseMass ε x ω * envelopeNormalizer baseMass ε x'
      ≤ (Real.exp (ε / 2) * envelopeUnnorm baseMass ε x' ω) *
          (Real.exp (ε / 2) * envelopeNormalizer baseMass ε x) :=
        mul_le_mul hnum hden hZx'.le
          (mul_nonneg (Real.exp_pos _).le
            (le_trans (hnn x' ω) (baseMass_le_envelopeUnnorm baseMass ε x' ω)))
    _ = Real.exp (ε / 2) * Real.exp (ε / 2) *
          envelopeUnnorm baseMass ε x' ω * envelopeNormalizer baseMass ε x := by ring

/-- **Proposition 4.1 (decoded mechanism, `prop:envelope-privacy`)**: deterministic decoding
preserves pure `ε`-differential privacy. -/
theorem envelopeMechanism_differentiallyPrivate {n : ℕ} (baseMass : (Fin n → D) → Ω → ℝ)
    (hnn : ∀ y ω, 0 ≤ baseMass y ω) (hsum : ∀ y, ∑ ω : Ω, baseMass y ω = 1)
    {ε : ℝ} (hε : 0 ≤ ε) (ans : Ω → R) :
    Cslib.Privacy.DifferentiallyPrivate Cslib.Privacy.HammingAdjacent
      (envelopeMechanism baseMass hnn hsum ε ans) ε 0 :=
  (envelopePMF_differentiallyPrivate baseMass hnn hsum hε).map ans

end EnvelopePrivacy

section RadialBlocking

/-! ### Section 7 (`sec:blocking`): Radial blocking and Lemma 7.1 (`lem:blocked-shell-sum`) -/

/-- Integer block width `B = max {1, ⌈3 / ε⌉}` (equation (7.2)). -/
noncomputable def blockWidth (ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (3 / ε))

/-- Scaled block width `θ = ε B` (equation (7.2)). -/
noncomputable def blockTheta (ε : ℝ) : ℝ :=
  ε * blockWidth ε

/-- `1 ≤ blockWidth ε` for all `ε`. -/
theorem one_le_blockWidth (ε : ℝ) : 1 ≤ blockWidth ε :=
  le_max_left 1 _

/-- Positivity of `blockWidth`. -/
theorem blockWidth_pos (ε : ℝ) : 0 < blockWidth ε :=
  lt_of_lt_of_le Nat.zero_lt_one (one_le_blockWidth ε)

/-- `3 ≤ θ` for all `ε > 0`. -/
theorem three_le_blockTheta {ε : ℝ} (hε : 0 < ε) : 3 ≤ blockTheta ε := by
  rw [blockTheta]
  have hceil : 3 / ε ≤ (blockWidth ε : ℝ) := by
    have h1 : (Nat.ceil (3 / ε) : ℝ) ≤ (blockWidth ε : ℝ) := by
      exact_mod_cast le_max_right 1 (Nat.ceil (3 / ε))
    exact (Nat.le_ceil (3 / ε)).trans h1
  calc (3 : ℝ) = ε * (3 / ε) := by field_simp
    _ ≤ ε * blockWidth ε := mul_le_mul_of_nonneg_left hceil hε.le

/-- When `0 < ε ≤ 3`, `θ ≤ 6`. -/
theorem blockTheta_le_six_of_le_three {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 3) :
    blockTheta ε ≤ 6 := by
  have hge1 : 1 ≤ 3 / ε := (one_le_div hε).mpr hε3
  have hceil_ge1 : 1 ≤ Nat.ceil (3 / ε) := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have : 3 / ε ≤ 0 := Nat.ceil_eq_zero.mp h0
    linarith)
  have hB : blockWidth ε = Nat.ceil (3 / ε) := max_eq_right hceil_ge1
  have hlt : (blockWidth ε : ℝ) < 3 / ε + 1 := by
    rw [hB]
    exact Nat.ceil_lt_add_one (by positivity)
  rw [blockTheta]
  have hmul : ε * (3 / ε + 1) = 3 + ε := by field_simp
  nlinarith

/-- When `ε > 3`, `blockWidth ε = 1` and `θ = ε`. -/
theorem blockWidth_eq_one_of_three_lt {ε : ℝ} (hε3 : 3 < ε) :
    blockWidth ε = 1 := by
  have hlt1 : 3 / ε ≤ 1 := (div_le_one (by linarith)).mpr hε3.le
  have hceil : Nat.ceil (3 / ε) ≤ 1 := Nat.ceil_le.mpr (by simpa using hlt1)
  exact max_eq_left hceil

/-- Large-`ε` damping factor `u_ε` (equation (7.7)). -/
noncomputable def dampingFactor (ε : ℝ) : ℝ :=
  if ε ≤ 3 then 1 else Real.exp (-(ε / 3))

/-- `0 < dampingFactor ε`. -/
theorem dampingFactor_pos (ε : ℝ) : 0 < dampingFactor ε := by
  unfold dampingFactor
  split_ifs
  · exact zero_lt_one
  · exact Real.exp_pos _

/-- `dampingFactor ε ≤ 1` (equation (7.11), left). -/
theorem dampingFactor_le_one (ε : ℝ) : dampingFactor ε ≤ 1 := by
  unfold dampingFactor
  split_ifs with h
  · exact le_rfl
  · exact Real.exp_le_one_iff.mpr (by linarith)

/-- `B u_ε ≤ 9 / ε` for `0 < ε` (equation (7.11), right). -/
theorem blockWidth_mul_dampingFactor_le {ε : ℝ} (hε : 0 < ε) :
    (blockWidth ε : ℝ) * dampingFactor ε ≤ 9 / ε := by
  unfold dampingFactor
  split_ifs with h
  · rw [mul_one, le_div_iff₀ hε, mul_comm]
    exact (blockTheta_le_six_of_le_three hε h).trans (by norm_num)
  · have h3 : 3 < ε := lt_of_not_ge h
    rw [blockWidth_eq_one_of_three_lt h3, Nat.cast_one, one_mul, le_div_iff₀ hε]
    have hexp : ε / 3 ≤ Real.exp (ε / 3) := by linarith [Real.add_one_le_exp (ε / 3)]
    have hmul : Real.exp (-(ε / 3)) * ε ≤ 3 := by
      rw [Real.exp_neg, mul_comm, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      nlinarith
    linarith

/-- Combined block weight `Φ_j = exp(-(ε / 2)(j B + 1)) exp(θ (j + 1) / 6)`
(equation (7.8)). -/
noncomputable def blockWeight (ε : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-(ε / 2) * (j * blockWidth ε + 1)) * Real.exp (blockTheta ε * (j + 1) / 6)

/-- **Lemma 7.1 (pointwise bound, `lem:blocked-shell-sum`, eq. (7.9))**:
`Φ_j ≤ e u_ε exp(-j θ / 3)`. -/
theorem blockWeight_le {ε : ℝ} (hε : 0 < ε) (j : ℕ) :
    blockWeight ε j ≤
      Real.exp 1 * dampingFactor ε * Real.exp (-(j * blockTheta ε / 3)) := by
  rw [blockWeight, ← Real.exp_add]
  have hexp_eq : -(ε / 2) * ((j : ℝ) * blockWidth ε + 1) + blockTheta ε * ((j : ℝ) + 1) / 6 =
      (-(ε / 2) + blockTheta ε / 6) + -((j : ℝ) * blockTheta ε / 3) := by
    rw [blockTheta]
    ring
  rw [hexp_eq, Real.exp_add]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  unfold dampingFactor
  split_ifs with h
  · rw [mul_one]
    have h6 := blockTheta_le_six_of_le_three hε h
    exact Real.exp_le_exp.mpr (by linarith)
  · have h3 : 3 < ε := lt_of_not_ge h
    have hθ : blockTheta ε = ε := by
      rw [blockTheta, blockWidth_eq_one_of_three_lt h3, Nat.cast_one, mul_one]
    rw [hθ, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)

/-- Closed-form finite geometric sum `∑_{j=0}^{N-1} (1 / 2)^j ≤ 2`. -/
private theorem sum_half_pow_le (N : ℕ) :
    ∑ j ∈ Finset.range N, ((1 / 2 : ℝ) ^ j) ≤ 2 := by
  have hclosed : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((1 / 2 : ℝ) ^ j) = 2 - 2 * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [hclosed N]
  have hnn : 0 ≤ 2 * (1 / 2 : ℝ) ^ N := by positivity
  linarith

/-- Closed-form weighted finite geometric sum `∑_{j=0}^{N-1} (j + 1) (1 / 2)^j ≤ 4`. -/
private theorem sum_succ_mul_half_pow_le (N : ℕ) :
    ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * ((1 / 2 : ℝ) ^ j) ≤ 4 := by
  have hclosed : ∀ m : ℕ,
      ∑ j ∈ Finset.range m, ((j : ℝ) + 1) * ((1 / 2 : ℝ) ^ j) =
        4 - (2 * (m : ℝ) + 4) * (1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      push_cast
      ring
  rw [hclosed N]
  have hnn : 0 ≤ (2 * (N : ℝ) + 4) * (1 / 2 : ℝ) ^ N := by positivity
  linarith

/-- Decay bound `exp(-j θ / 3) ≤ (1 / 2)^j` when `θ ≥ 3`. -/
private theorem exp_neg_mul_theta_div_three_le {ε : ℝ} (hε : 0 < ε) (j : ℕ) :
    Real.exp (-(j * blockTheta ε / 3)) ≤ (1 / 2 : ℝ) ^ j := by
  have hθ : 3 ≤ blockTheta ε := three_le_blockTheta hε
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hbase : Real.exp (-(blockTheta ε / 3)) ≤ 1 / 2 := by
    calc Real.exp (-(blockTheta ε / 3))
        ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
      _ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ two_pos he
  calc Real.exp (-(j * blockTheta ε / 3))
      = Real.exp (j * (-(blockTheta ε / 3))) := by congr 1; ring
    _ = (Real.exp (-(blockTheta ε / 3))) ^ j := Real.exp_nat_mul _ j
    _ ≤ (1 / 2 : ℝ) ^ j := pow_le_pow_left₀ (Real.exp_pos _).le hbase j

/-- **Lemma 7.1 (geometric sum, `lem:blocked-shell-sum`, eq. (7.10) left)**:
`∑_{j=0}^{N-1} Φ_j ≤ 2 e u_ε`. -/
theorem sum_blockWeight_le {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∑ j ∈ Finset.range N, blockWeight ε j ≤ 2 * Real.exp 1 * dampingFactor ε := by
  calc ∑ j ∈ Finset.range N, blockWeight ε j
      ≤ ∑ j ∈ Finset.range N,
          Real.exp 1 * dampingFactor ε * Real.exp (-(j * blockTheta ε / 3)) :=
        Finset.sum_le_sum fun j _ ↦ blockWeight_le hε j
    _ = Real.exp 1 * dampingFactor ε *
          ∑ j ∈ Finset.range N, Real.exp (-(j * blockTheta ε / 3)) := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp 1 * dampingFactor ε * ∑ j ∈ Finset.range N, ((1 / 2 : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦ exp_neg_mul_theta_div_three_le hε j)
          (mul_nonneg (Real.exp_pos _).le (dampingFactor_pos ε).le)
    _ ≤ Real.exp 1 * dampingFactor ε * 2 :=
        mul_le_mul_of_nonneg_left (sum_half_pow_le N)
          (mul_nonneg (Real.exp_pos _).le (dampingFactor_pos ε).le)
    _ = 2 * Real.exp 1 * dampingFactor ε := by ring

/-- **Lemma 7.1 (weighted geometric sum, `lem:blocked-shell-sum`, eq. (7.10) right)**:
`∑_{j=0}^{N-1} (j + 1) Φ_j ≤ 4 e u_ε`. -/
theorem sum_mul_blockWeight_le {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * blockWeight ε j ≤
      4 * Real.exp 1 * dampingFactor ε := by
  calc ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * blockWeight ε j
      ≤ ∑ j ∈ Finset.range N,
          ((j : ℝ) + 1) * (Real.exp 1 * dampingFactor ε * Real.exp (-(j * blockTheta ε / 3))) :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (blockWeight_le hε j) (by positivity)
    _ = Real.exp 1 * dampingFactor ε *
          ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * Real.exp (-(j * blockTheta ε / 3)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ Real.exp 1 * dampingFactor ε *
          ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * ((1 / 2 : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (exp_neg_mul_theta_div_three_le hε j) (by positivity))
          (mul_nonneg (Real.exp_pos _).le (dampingFactor_pos ε).le)
    _ ≤ Real.exp 1 * dampingFactor ε * 4 :=
        mul_le_mul_of_nonneg_left (sum_succ_mul_half_pow_le N)
          (mul_nonneg (Real.exp_pos _).le (dampingFactor_pos ε).le)
    _ = 4 * Real.exp 1 * dampingFactor ε := by ring

/-- The Hamming ball `{y ∈ D^n | d_H(x, y) ≤ R}` is nonempty (it contains `x`). -/
theorem hammingBall_nonempty {D : Type*} [Fintype D] [DecidableEq D] {n : ℕ}
    (x : Fin n → D) (R : ℕ) :
    (Finset.univ.filter fun y : Fin n → D ↦ hammingDist x y ≤ R).Nonempty :=
  ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, by simp⟩⟩

/-- Radius-`R` Hamming-ball maximum likelihood `H_R(ω) = max_{d_H(x, y) ≤ R} p_y(ω)`. -/
noncomputable def ballMax {D Ω : Type*} [Fintype D] [DecidableEq D] {n : ℕ}
    (baseMass : (Fin n → D) → Ω → ℝ) (x : Fin n → D) (R : ℕ) (ω : Ω) : ℝ :=
  (Finset.univ.filter fun y : Fin n → D ↦ hammingDist x y ≤ R).sup'
    (hammingBall_nonempty x R) (fun y ↦ baseMass y ω)

/-- `ballMax` is bounded by `B` iff every database in the radius-`R` Hamming ball is bounded
by `B`. -/
theorem ballMax_le_iff {D Ω : Type*} [Fintype D] [DecidableEq D] {n : ℕ}
    (baseMass : (Fin n → D) → Ω → ℝ) (x : Fin n → D) (R : ℕ) (ω : Ω) {B : ℝ} :
    ballMax baseMass x R ω ≤ B ↔ ∀ y : Fin n → D, hammingDist x y ≤ R → baseMass y ω ≤ B := by
  rw [ballMax, Finset.sup'_le_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Nonnegativity of `ballMax` when `baseMass ≥ 0`. -/
theorem ballMax_nonneg {D Ω : Type*} [Fintype D] [DecidableEq D] {n : ℕ}
    {baseMass : (Fin n → D) → Ω → ℝ} (hnn : ∀ y ω, 0 ≤ baseMass y ω)
    (x : Fin n → D) (R : ℕ) (ω : Ω) : 0 ≤ ballMax baseMass x R ω :=
  le_trans (hnn x ω) (Finset.le_sup' (f := fun y ↦ baseMass y ω)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ x, by simp⟩))

/-- Pointwise blocked-radius envelope decomposition (equation (7.6)):
`p̃_x(ω) ≤ p_x(ω) + ∑_{j=0}^{n-1} exp(-(ε / 2)(j B + 1)) H_{(j+1) B}(ω)`. -/
theorem envelopeUnnorm_le_block_sum {D Ω : Type*} [Fintype D] [Nonempty D] [DecidableEq D]
    {n : ℕ} {baseMass : (Fin n → D) → Ω → ℝ} (hnn : ∀ y ω, 0 ≤ baseMass y ω)
    {ε : ℝ} (hε : 0 < ε) (x : Fin n → D) (ω : Ω) :
    envelopeUnnorm baseMass ε x ω ≤
      baseMass x ω +
        ∑ j ∈ Finset.range n,
          Real.exp (-(ε / 2) * ((j : ℝ) * blockWidth ε + 1)) *
            ballMax baseMass x ((j + 1) * blockWidth ε) ω := by
  rw [envelopeUnnorm]
  refine Finset.sup'_le _ _ fun y _ ↦ ?_
  by_cases hyx : y = x
  · subst hyx
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range n,
        Real.exp (-(ε / 2) * ((j : ℝ) * blockWidth ε + 1)) *
          ballMax baseMass y ((j + 1) * blockWidth ε) ω :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (Real.exp_pos _).le (ballMax_nonneg hnn y _ ω)
    simp only [hammingDist_self, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul]
    linarith
  · have hpos_d : 0 < hammingDist x y := hammingDist_pos.mpr (Ne.symm hyx)
    have hle_n : hammingDist x y ≤ n := by
      simpa using hammingDist_le_card_fintype (x := x) (y := y)
    set B := blockWidth ε
    have hB_pos : 0 < B := blockWidth_pos ε
    set j := (hammingDist x y - 1) / B
    have hj_lt : j < n := by
      have h1 : (hammingDist x y - 1) / B ≤ hammingDist x y - 1 := Nat.div_le_self _ _
      omega
    have hj_lo : j * B + 1 ≤ hammingDist x y := by
      have hdiv : j * B ≤ hammingDist x y - 1 := Nat.div_mul_le_self (hammingDist x y - 1) B
      omega
    have hj_hi : hammingDist x y ≤ (j + 1) * B := by
      have hlt : hammingDist x y - 1 < (j + 1) * B := by
        simpa only [j, Nat.mul_comm B, Nat.add_comm] using
          Nat.lt_mul_div_succ (hammingDist x y - 1) hB_pos
      omega
    have hexp : Real.exp (-(ε / 2) * (hammingDist x y : ℝ)) ≤
        Real.exp (-(ε / 2) * ((j : ℝ) * B + 1)) := by
      refine Real.exp_le_exp.mpr ?_
      have hlo_real : (j : ℝ) * B + 1 ≤ (hammingDist x y : ℝ) := by exact_mod_cast hj_lo
      nlinarith
    have hball : baseMass y ω ≤ ballMax baseMass x ((j + 1) * B) ω :=
      Finset.le_sup' (f := fun z ↦ baseMass z ω)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hj_hi⟩)
    have hterm : Real.exp (-(ε / 2) * (hammingDist x y : ℝ)) * baseMass y ω ≤
        Real.exp (-(ε / 2) * ((j : ℝ) * B + 1)) * ballMax baseMass x ((j + 1) * B) ω :=
      mul_le_mul hexp hball (hnn y ω) (Real.exp_pos _).le
    have hsingle : Real.exp (-(ε / 2) * ((j : ℝ) * B + 1)) *
          ballMax baseMass x ((j + 1) * B) ω ≤
        ∑ i ∈ Finset.range n,
          Real.exp (-(ε / 2) * ((i : ℝ) * B + 1)) *
            ballMax baseMass x ((i + 1) * B) ω :=
      Finset.single_le_sum (f := fun i : ℕ ↦ Real.exp (-(ε / 2) * ((i : ℝ) * B + 1)) *
          ballMax baseMass x ((i + 1) * B) ω)
        (fun i _ ↦ mul_nonneg (Real.exp_pos _).le (ballMax_nonneg hnn x ((i + 1) * B) ω))
        (Finset.mem_range.mpr hj_lt)
    linarith [hnn x ω]

/-- Envelope growth exponent inequality (equation (7.4)):
if `κ ≤ ε² / (900 L)` (`0 < L`, `0 < ε`), then `5 R √(κ L) ≤ ε R / 6`. -/
theorem five_mul_sqrt_kappa_mul_le {ε κ L R : ℝ} (hε : 0 < ε) (hL : 0 < L)
    (hR : 0 ≤ R) (hcond : κ ≤ ε ^ 2 / (900 * L)) :
    5 * R * Real.sqrt (κ * L) ≤ ε * R / 6 := by
  have hprod : κ * L ≤ (ε / 30) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hcond hL.le
    calc κ * L ≤ ε ^ 2 / (900 * L) * L := h1
      _ = (ε / 30) ^ 2 := by field_simp; ring
  have hsqrt : Real.sqrt (κ * L) ≤ ε / 30 := by
    calc Real.sqrt (κ * L) ≤ Real.sqrt ((ε / 30) ^ 2) := Real.sqrt_le_sqrt hprod
      _ = ε / 30 := Real.sqrt_sq (by positivity)
  nlinarith

/-- General blocked-radius normalizer upper bound `Z_x ≤ 1 + 2 e` (equation (7.13)). -/
theorem envelopeNormalizer_le_of_ball_bound {D Ω : Type*} [Fintype D] [Nonempty D]
    [DecidableEq D] [Fintype Ω] {n : ℕ}
    {baseMass : (Fin n → D) → Ω → ℝ}
    (hnn : ∀ y ω, 0 ≤ baseMass y ω) (hsum : ∀ y, ∑ ω : Ω, baseMass y ω = 1)
    {ε κ L : ℝ} (hε : 0 < ε) (hL : 0 < L) (hcond : κ ≤ ε ^ 2 / (900 * L))
    (x : Fin n → D)
    (hball : ∀ R : ℕ, 1 ≤ R →
      ∑ ω : Ω, ballMax baseMass x R ω ≤ Real.exp (5 * (R : ℝ) * Real.sqrt (κ * L))) :
    envelopeNormalizer baseMass ε x ≤ 1 + 2 * Real.exp 1 := by
  have hshell : ∀ j : ℕ,
      ∑ ω : Ω, ballMax baseMass x ((j + 1) * blockWidth ε) ω ≤
        Real.exp (blockTheta ε * ((j : ℝ) + 1) / 6) := by
    intro j
    have hR1 : 1 ≤ (j + 1) * blockWidth ε := Nat.mul_pos (Nat.succ_pos j) (blockWidth_pos ε)
    refine (hball _ hR1).trans (Real.exp_le_exp.mpr ?_)
    have h5 := five_mul_sqrt_kappa_mul_le (R := (((j + 1) * blockWidth ε : ℕ) : ℝ))
      hε hL (Nat.cast_nonneg _) hcond
    have heq : ε * (((j + 1) * blockWidth ε : ℕ) : ℝ) / 6 =
        blockTheta ε * ((j : ℝ) + 1) / 6 := by
      rw [blockTheta]
      push_cast
      ring
    linarith
  calc envelopeNormalizer baseMass ε x
      ≤ ∑ ω : Ω, (baseMass x ω +
          ∑ j ∈ Finset.range n,
            Real.exp (-(ε / 2) * ((j : ℝ) * blockWidth ε + 1)) *
              ballMax baseMass x ((j + 1) * blockWidth ε) ω) :=
        Finset.sum_le_sum fun ω _ ↦ envelopeUnnorm_le_block_sum hnn hε x ω
    _ = (∑ ω : Ω, baseMass x ω) +
          ∑ j ∈ Finset.range n,
            Real.exp (-(ε / 2) * ((j : ℝ) * blockWidth ε + 1)) *
              ∑ ω : Ω, ballMax baseMass x ((j + 1) * blockWidth ε) ω := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum]
    _ ≤ 1 + ∑ j ∈ Finset.range n, blockWeight ε j := by
        rw [hsum x]
        refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
        exact mul_le_mul_of_nonneg_left (hshell j) (Real.exp_pos _).le
    _ ≤ 1 + 2 * Real.exp 1 * dampingFactor ε :=
        add_le_add le_rfl (sum_blockWeight_le hε n)
    _ ≤ 1 + 2 * Real.exp 1 := by
        have hd := dampingFactor_le_one ε
        nlinarith [Real.exp_pos 1]

/-- General blocked-radius unnormalized and normalized utility bound (equations (7.12), (7.14),
and (9.11)): with `c_lin = 4` this yields `(1 + 2 e) α_0 + 144 e / (ε n)`; with `c_lin = 6`
this yields `(1 + 2 e) α_2 + 216 e / (ε n)`. -/
theorem envelopePMF_expect_le_of_ball_bound {D Ω : Type*} [Fintype D] [Nonempty D]
    [DecidableEq D] [Fintype Ω] {n : ℕ} (hn : 0 < n)
    {baseMass : (Fin n → D) → Ω → ℝ}
    (hnn : ∀ y ω, 0 ≤ baseMass y ω) (hsum : ∀ y, ∑ ω : Ω, baseMass y ω = 1)
    {ε κ L α₀ cLin : ℝ} (hε : 0 < ε) (hL : 0 < L)
    (hα₀ : 0 ≤ α₀) (hcLin : 0 ≤ cLin) (hcond : κ ≤ ε ^ 2 / (900 * L))
    (x : Fin n → D) {loss : Ω → ℝ} (hloss : ∀ ω, 0 ≤ loss ω)
    (hbase : ∑ ω : Ω, baseMass x ω * loss ω ≤ α₀)
    (hball : ∀ R : ℕ, 1 ≤ R →
      ∑ ω : Ω, ballMax baseMass x R ω * loss ω ≤
        Real.exp (5 * (R : ℝ) * Real.sqrt (κ * L)) * (α₀ + cLin * (R : ℝ) / n)) :
    finiteExpect (envelopePMF baseMass hnn hsum ε x) loss ≤
      (1 + 2 * Real.exp 1) * α₀ + (36 * cLin) * Real.exp 1 / (ε * n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hshell : ∀ j : ℕ,
      ∑ ω : Ω, ballMax baseMass x ((j + 1) * blockWidth ε) ω * loss ω ≤
        Real.exp (blockTheta ε * ((j : ℝ) + 1) / 6) *
          (α₀ + cLin * (blockWidth ε : ℝ) * ((j : ℝ) + 1) / n) := by
    intro j
    have hR1 : 1 ≤ (j + 1) * blockWidth ε := Nat.mul_pos (Nat.succ_pos j) (blockWidth_pos ε)
    refine (hball _ hR1).trans ?_
    have h5 := five_mul_sqrt_kappa_mul_le (R := (((j + 1) * blockWidth ε : ℕ) : ℝ))
      hε hL (Nat.cast_nonneg _) hcond
    have heq : ε * (((j + 1) * blockWidth ε : ℕ) : ℝ) / 6 =
        blockTheta ε * ((j : ℝ) + 1) / 6 := by
      rw [blockTheta]
      push_cast
      ring
    have hRcast : cLin * (((j + 1) * blockWidth ε : ℕ) : ℝ) / n =
        cLin * (blockWidth ε : ℝ) * ((j : ℝ) + 1) / n := by
      push_cast
      ring
    rw [hRcast]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  have hunnorm : ∑ ω : Ω, envelopeUnnorm baseMass ε x ω * loss ω ≤
      (1 + 2 * Real.exp 1) * α₀ + (36 * cLin) * Real.exp 1 / (ε * n) := by
    calc ∑ ω : Ω, envelopeUnnorm baseMass ε x ω * loss ω
        ≤ ∑ ω : Ω, (baseMass x ω +
            ∑ j ∈ Finset.range n,
              Real.exp (-(ε / 2) * ((j : ℝ) * blockWidth ε + 1)) *
                ballMax baseMass x ((j + 1) * blockWidth ε) ω) * loss ω :=
          Finset.sum_le_sum fun ω _ ↦
            mul_le_mul_of_nonneg_right (envelopeUnnorm_le_block_sum hnn hε x ω) (hloss ω)
      _ = (∑ ω : Ω, baseMass x ω * loss ω) +
            ∑ j ∈ Finset.range n,
              Real.exp (-(ε / 2) * ((j : ℝ) * blockWidth ε + 1)) *
                ∑ ω : Ω, ballMax baseMass x ((j + 1) * blockWidth ε) ω * loss ω := by
          simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum]
      _ ≤ α₀ + ∑ j ∈ Finset.range n,
            blockWeight ε j * (α₀ + cLin * (blockWidth ε : ℝ) * ((j : ℝ) + 1) / n) := by
          refine add_le_add hbase (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [blockWeight, mul_assoc]
          exact mul_le_mul_of_nonneg_left (hshell j) (Real.exp_pos _).le
      _ = α₀ + α₀ * (∑ j ∈ Finset.range n, blockWeight ε j) +
            (cLin * (blockWidth ε : ℝ) / n) *
              (∑ j ∈ Finset.range n, ((j : ℝ) + 1) * blockWeight ε j) := by
          have hterm : ∀ j : ℕ,
              blockWeight ε j * (α₀ + cLin * (blockWidth ε : ℝ) * ((j : ℝ) + 1) / n) =
                α₀ * blockWeight ε j +
                  (cLin * (blockWidth ε : ℝ) / n) * (((j : ℝ) + 1) * blockWeight ε j) := by
            intro j
            ring
          simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
      _ ≤ α₀ + α₀ * (2 * Real.exp 1 * dampingFactor ε) +
            (cLin * (blockWidth ε : ℝ) / n) * (4 * Real.exp 1 * dampingFactor ε) := by
          have h1 := mul_le_mul_of_nonneg_left (sum_blockWeight_le hε n) hα₀
          have h2 := mul_le_mul_of_nonneg_left (sum_mul_blockWeight_le hε n)
            (show 0 ≤ cLin * (blockWidth ε : ℝ) / n by positivity)
          linarith
      _ ≤ (1 + 2 * Real.exp 1) * α₀ + (36 * cLin) * Real.exp 1 / (ε * n) := by
          have hd1 : dampingFactor ε ≤ 1 := dampingFactor_le_one ε
          have hBu : (blockWidth ε : ℝ) * dampingFactor ε ≤ 9 / ε :=
            blockWidth_mul_dampingFactor_le hε
          have hpart1 : α₀ + α₀ * (2 * Real.exp 1 * dampingFactor ε) ≤
              (1 + 2 * Real.exp 1) * α₀ := by
            have : α₀ * (2 * Real.exp 1 * dampingFactor ε) ≤ α₀ * (2 * Real.exp 1 * 1) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hd1 (by positivity)) hα₀
            linarith
          have hpart2 : (cLin * (blockWidth ε : ℝ) / n) * (4 * Real.exp 1 * dampingFactor ε) ≤
              (36 * cLin) * Real.exp 1 / (ε * n) := by
            calc (cLin * (blockWidth ε : ℝ) / n) * (4 * Real.exp 1 * dampingFactor ε)
                = (4 * cLin * Real.exp 1 / n) * ((blockWidth ε : ℝ) * dampingFactor ε) := by ring
              _ ≤ (4 * cLin * Real.exp 1 / n) * (9 / ε) :=
                  mul_le_mul_of_nonneg_left hBu (by positivity)
              _ = (36 * cLin) * Real.exp 1 / (ε * n) := by field_simp; ring
          linarith
  have hZ : 1 ≤ envelopeNormalizer baseMass ε x := one_le_envelopeNormalizer hsum ε x
  have hnum_nn : 0 ≤ ∑ ω : Ω, envelopeUnnorm baseMass ε x ω * loss ω :=
    Finset.sum_nonneg fun ω _ ↦
      mul_nonneg (le_trans (hnn x ω) (baseMass_le_envelopeUnnorm baseMass ε x ω)) (hloss ω)
  calc finiteExpect (envelopePMF baseMass hnn hsum ε x) loss
      = (∑ ω : Ω, envelopeUnnorm baseMass ε x ω * loss ω) / envelopeNormalizer baseMass ε x := by
        rw [envelopePMF, finiteExpect_pmfOfReal]
        simp_rw [envelopeMass, div_mul_eq_mul_div, ← Finset.sum_div]
    _ ≤ ∑ ω : Ω, envelopeUnnorm baseMass ε x ω * loss ω := div_le_self hnum_nn hZ
    _ ≤ (1 + 2 * Real.exp 1) * α₀ + (36 * cLin) * Real.exp 1 / (ε * n) := hunnorm

end RadialBlocking

end Papers.arxiv_2607_20418

end
