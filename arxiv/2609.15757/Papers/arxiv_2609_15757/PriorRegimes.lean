module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julius A. Zeiss, "Optimal
   entanglement-assisted source coding under a balanced-difference promise", arXiv:2609.15757
   (v1), https://arxiv.org/abs/2609.15757. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.LovaszTheta
public import PaperLib.Combinatorics.SpectralGraph.SpectralSDP
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2609_15757.BalancedSourceCoding
public import Papers.arxiv_2609_15757.BlockCoding
public import Papers.arxiv_2609_15757.QuantumColoring

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Coding Consequences of Prior Regimes, Steering Necessity, and Generalized Hadamard Matrices

This module formalizes Appendix C (`\label{app:prior-regimes}`, `\label{eq:source-lhs}`,
`\label{eq:prior-spectral-coding}`) from Julius A. Zeiss, *"Optimal entanglement-assisted source
coding under a balanced-difference promise"* (`arXiv:2609.15757v1`), under standard Lean axioms:

1. **Classical deterministic and randomized zero-error source protocols**:
   `ClassicalSourceCode`, `nonempty_classicalSourceCode_iff_colorable`,
   `RandomizedSourceProtocol`, and `chromaticNumber_le_of_randomizedSourceProtocol`.
2. **Local-hidden-state (LHS) assemblages and steering necessity (`\label{eq:source-lhs}`)**:
   `HasLHSModel`, `colorable_of_hasLHSModel`, `not_hasLHSModel_of_lt_chromaticNumber`, and the
   non-vacuity witness `hasLHSModel_ofColoring`.
3. **Elementary coordinate classical code**:
   `coordSubsetColoring`, `colorable_balancedHadamardGraph_pow_succ`, and
   `chromaticNumber_balancedHadamardGraph_le`.
4. **Flat orthogonal representations (`ξ'(G)`), spectral coding deduction
   (`\label{eq:prior-spectral-coding}`), and conditional exponential separation**:
   `HasFlatOrthogonalRep`, `flatOrthogonalRank`,
   `entAssistedChromaticNumber_le_of_hasFlatOrthogonalRep`,
   `hasFlatOrthogonalRep_balancedHadamardGraph`,
   `entAssistedChromaticNumber_eq_of_minAdjEigenvalue_eq`,
   `CaoExponentialChromaticHypothesis`, and `classical_vs_entAssisted_bit_separation_of_cao`.
5. **Generalized Hadamard matrices to cliques and coding converses**:
   `IsGeneralizedHadamardMatrix`, `cliqueNum_ge_of_isGeneralizedHadamardMatrix`, and explicit
   witnesses for `(3, 1, 3)` and `(5, 2, 10)`.

## Main declarations

* `Papers.«arxiv-2609.15757».ClassicalSourceCode`,
  `Papers.«arxiv-2609.15757».nonempty_classicalSourceCode_iff_colorable`,
  `Papers.«arxiv-2609.15757».RandomizedSourceProtocol`,
  `Papers.«arxiv-2609.15757».chromaticNumber_le_of_randomizedSourceProtocol`.
* `Papers.«arxiv-2609.15757».HasLHSModel`, `Papers.«arxiv-2609.15757».colorable_of_hasLHSModel`,
  `Papers.«arxiv-2609.15757».chromaticNumber_le_of_hasLHSModel`,
  `Papers.«arxiv-2609.15757».not_hasLHSModel_of_lt_chromaticNumber`,
  `Papers.«arxiv-2609.15757».hasLHSModel_ofColoring`.
* `Papers.«arxiv-2609.15757».coordSubsetColoring`,
  `Papers.«arxiv-2609.15757».colorable_balancedHadamardGraph_pow_succ`,
  `Papers.«arxiv-2609.15757».chromaticNumber_balancedHadamardGraph_le`.
* `Papers.«arxiv-2609.15757».HasFlatOrthogonalRep`,
  `Papers.«arxiv-2609.15757».flatOrthogonalRank`,
  `Papers.«arxiv-2609.15757».entAssistedChromaticNumber_le_of_hasFlatOrthogonalRep`,
  `Papers.«arxiv-2609.15757».hasFlatOrthogonalRep_balancedHadamardGraph`,
  `Papers.«arxiv-2609.15757».entAssistedChromaticNumber_eq_of_minAdjEigenvalue_eq`,
  `Papers.«arxiv-2609.15757».CaoExponentialChromaticHypothesis`,
  `Papers.«arxiv-2609.15757».classical_vs_entAssisted_bit_separation_of_cao`.
* `Papers.«arxiv-2609.15757».IsGeneralizedHadamardMatrix`,
  `Papers.«arxiv-2609.15757».cliqueNum_ge_of_isGeneralizedHadamardMatrix`,
  `Papers.«arxiv-2609.15757».hadamardMat_3_1_3`,
  `Papers.«arxiv-2609.15757».isGeneralizedHadamardMatrix_3_1_3`,
  `Papers.«arxiv-2609.15757».entAssistedChromaticNumber_3_1_3`,
  `Papers.«arxiv-2609.15757».hadamardMat_5_2_10`,
  `Papers.«arxiv-2609.15757».isGeneralizedHadamardMatrix_5_2_10`,
  `Papers.«arxiv-2609.15757».entAssistedChromaticNumber_5_2_10`.

## Source correspondence

* `\label{app:prior-regimes}`, `\label{eq:source-lhs}`, `\label{eq:prior-spectral-coding}`:
  all declarations in this module.
-/

@[expose] public section

open scoped Finset BigOperators Matrix ComplexOrder

namespace Papers.arxiv_2609_15757

/-! ### 1. Classical Deterministic and Randomized Source Protocols (`app:prior-regimes`) -/

/-- A deterministic zero-error classical source-coding protocol with `k` messages for a
characteristic graph `G : SimpleGraph V`. Alice encodes her word `x : V` into `Fin k`, and Bob
uses his unordered candidate pair `L : Sym2 V` and received message to recover `x` on every edge
of `G`. -/
structure ClassicalSourceCode {V : Type*} (G : SimpleGraph V) (k : ℕ) where
  /-- Classical encoder assigning a message in `Fin k` to each vertex. -/
  enc : V → Fin k
  /-- Classical decoder taking an unordered candidate pair and a message to a vertex. -/
  dec : Sym2 V → Fin k → V
  /-- Zero-error recovery guarantee across every edge `G.Adj u v`. -/
  zero_error : ∀ u v : V, G.Adj u v → dec s(u, v) (enc u) = u

namespace ClassicalSourceCode

/-- A deterministic `k`-message classical source code yields a proper `k`-coloring of `G`. -/
def toColoring {V : Type*} {G : SimpleGraph V} {k : ℕ} (C : ClassicalSourceCode G k) :
    G.Coloring (Fin k) :=
  SimpleGraph.Coloring.mk C.enc fun {u v} huv hEq ↦ by
    have hu := C.zero_error u v huv
    have hv := C.zero_error v u huv.symm
    rw [Sym2.eq_swap, ← hEq, hu] at hv
    exact G.ne_of_adj huv hv

/-- A proper `k`-coloring of `G` yields a deterministic `k`-message classical source code. -/
noncomputable def ofColoring {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (C : G.Coloring (Fin k)) : ClassicalSourceCode G k := by
  classical
  exact
    { enc := C
      dec := fun L m ↦ if C L.out.1 = m then L.out.1 else L.out.2
      zero_error := fun u v huv ↦ by
        rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(u, v)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h1]
        · have hne : C v ≠ C u := (C.valid huv).symm
          simp [h1, h2, hne] }

end ClassicalSourceCode

/-- Characterization of deterministic zero-error classical source codes: `G` admits a
`k`-message classical source code if and only if `G` is `k`-colorable. -/
theorem nonempty_classicalSourceCode_iff_colorable {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    Nonempty (ClassicalSourceCode G k) ↔ G.Colorable k :=
  ⟨fun ⟨C⟩ ↦ ⟨C.toColoring⟩, fun ⟨C⟩ ↦ ⟨ClassicalSourceCode.ofColoring C⟩⟩

/-- A zero-error randomized classical source-coding protocol with shared/private random tape space
`Ω` equipped with a probability measure `μ` and `k`-message alphabet. -/
structure RandomizedSourceProtocol.{v, u} {V : Type v} (G : SimpleGraph V) (k : ℕ) where
  /-- Random tape probability space. -/
  Ω : Type u
  /-- Measurable space structure on `Ω`. -/
  instMeas : MeasurableSpace Ω
  /-- Probability measure on the tape space `Ω`. -/
  μ : @MeasureTheory.Measure Ω instMeas
  /-- Proof that `μ` is a probability measure. -/
  isProb : @MeasureTheory.IsProbabilityMeasure Ω instMeas μ
  /-- Randomized encoder depending on the tape outcome and vertex. -/
  enc : Ω → V → Fin k
  /-- Randomized decoder depending on the tape outcome, candidate pair, and message. -/
  dec : Ω → Sym2 V → Fin k → V
  /-- Almost-sure zero-error guarantee on every edge `G.Adj u v`. -/
  zero_error_ae : ∀ u v : V, G.Adj u v →
    ∀ᵐ ω ∂μ, dec ω s(u, v) (enc ω u) = u

namespace RandomizedSourceProtocol

/-- A proper `k`-coloring of `G` gives a deterministic randomized source protocol over `PUnit`. -/
noncomputable def ofColoring.{v, u} {V : Type v} {G : SimpleGraph V} {k : ℕ}
    (C : G.Coloring (Fin k)) : RandomizedSourceProtocol.{v, u} G k :=
  let c := ClassicalSourceCode.ofColoring C
  { Ω := PUnit.{u + 1}
    instMeas := ⊤
    μ := @MeasureTheory.Measure.dirac PUnit.{u + 1} ⊤ PUnit.unit
    isProb := @MeasureTheory.Measure.dirac.isProbabilityMeasure PUnit.{u + 1} ⊤ PUnit.unit
    enc := fun _ ↦ c.enc
    dec := fun _ ↦ c.dec
    zero_error_ae := fun u v huv ↦ Filter.Eventually.of_forall fun _ ↦ c.zero_error u v huv }

end RandomizedSourceProtocol

/-- Shared or private randomness does not reduce the classical zero-error source-coding minimum on
any finite graph `G`: any randomized `k`-message protocol yields a deterministic `k`-coloring,
hence `G.chromaticNumber ≤ k` and `G.chromaticNumber.toNat ≤ k`. -/
theorem chromaticNumber_le_of_randomizedSourceProtocol {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (R : RandomizedSourceProtocol G k) :
    G.Colorable k ∧ G.chromaticNumber ≤ k ∧ G.chromaticNumber.toNat ≤ k := by
  let _ := R.instMeas
  have _ := R.isProb
  have hae : ∀ᵐ ω ∂R.μ, ∀ p : {p : V × V // G.Adj p.1 p.2},
      R.dec ω s(p.1.1, p.1.2) (R.enc ω p.1.1) = p.1.1 :=
    MeasureTheory.ae_all_iff.mpr fun p ↦ R.zero_error_ae p.1.1 p.1.2 p.2
  obtain ⟨ω₀, hω₀⟩ := hae.exists
  let C : ClassicalSourceCode G k :=
    { enc := R.enc ω₀
      dec := R.dec ω₀
      zero_error := fun u v huv ↦ hω₀ ⟨(u, v), huv⟩ }
  have hcol : G.Colorable k := (nonempty_classicalSourceCode_iff_colorable G k).mp ⟨C⟩
  have hle : G.chromaticNumber ≤ k := hcol.chromaticNumber_le
  exact ⟨hcol, hle, ENat.toNat_le_of_le_natCast hle⟩

/-! ### 2. Local-Hidden-State (LHS) Assemblages and Steering Necessity (`eq:source-lhs`) -/

/-- A local-hidden-state (LHS) model for the conditional-state assemblage
`P.assemblage x a = Tr_A[(A_{x,a} ⊗ I) σ]` of an entanglement-assisted source-coding protocol
(`eq:source-lhs`). -/
def HasLHSModel {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (P : EntAssistedSourceProtocol G k) : Prop :=
  ∃ (m : ℕ) (_ : 1 ≤ m) (p : Fin m → ℝ)
    (σ_ : Fin m → Matrix (Fin P.dB) (Fin P.dB) ℂ) (condP : V → Fin m → Fin k → ℝ),
    (∀ l, 0 ≤ p l) ∧ (∑ l, p l = 1) ∧ (∀ l, (σ_ l).IsDensityMatrix) ∧
    (∀ x l a, 0 ≤ condP x l a) ∧ (∀ x l, ∑ a, condP x l a = 1) ∧
    ∀ x a, P.assemblage x a = ∑ l, ((p l * condP x l a : ℝ) : ℂ) • σ_ l

/-- Definitional expansion of `HasLHSModel`. -/
theorem hasLHSModel_def {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (P : EntAssistedSourceProtocol G k) :
    HasLHSModel P =
      ∃ (m : ℕ) (_ : 1 ≤ m) (p : Fin m → ℝ)
        (σ_ : Fin m → Matrix (Fin P.dB) (Fin P.dB) ℂ) (condP : V → Fin m → Fin k → ℝ),
        (∀ l, 0 ≤ p l) ∧ (∑ l, p l = 1) ∧ (∀ l, (σ_ l).IsDensityMatrix) ∧
        (∀ x l a, 0 ≤ condP x l a) ∧ (∀ x l, ∑ a, condP x l a = 1) ∧
        ∀ x a, P.assemblage x a = ∑ l, ((p l * condP x l a : ℝ) : ℂ) • σ_ l :=
  rfl

/-- Logical characterization of `HasLHSModel`. -/
@[simp, grind =]
theorem hasLHSModel_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (P : EntAssistedSourceProtocol G k) :
    HasLHSModel P ↔
      ∃ (m : ℕ) (_ : 1 ≤ m) (p : Fin m → ℝ)
        (σ_ : Fin m → Matrix (Fin P.dB) (Fin P.dB) ℂ) (condP : V → Fin m → Fin k → ℝ),
        (∀ l, 0 ≤ p l) ∧ (∑ l, p l = 1) ∧ (∀ l, (σ_ l).IsDensityMatrix) ∧
        (∀ x l a, 0 ≤ condP x l a) ∧ (∀ x l, ∑ a, condP x l a = 1) ∧
        ∀ x a, P.assemblage x a = ∑ l, ((p l * condP x l a : ℝ) : ℂ) • σ_ l :=
  Iff.rfl

/-- Steering necessity (`app:prior-regimes`): any perfect `k`-message entanglement-assisted
source protocol whose conditional-state assemblage admits a local-hidden-state model yields a
proper classical `k`-coloring of `G`. -/
theorem colorable_of_hasLHSModel {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P : EntAssistedSourceProtocol G k} (hLHS : HasLHSModel P) : G.Colorable k := by
  classical
  by_cases hV : IsEmpty V
  · exact ⟨SimpleGraph.Coloring.mk isEmptyElim fun {u} ↦ isEmptyElim u⟩
  · have : Nonempty V := not_isEmpty_iff.mp hV
    rcases hLHS with ⟨m, hm, p, σ_, condP, hp_nn, hp_sum, hσ, hcond_nn, hcond_sum, hassem⟩
    have hl₀ : ∃ l : Fin m, 0 < p l := by
      by_contra hno
      push Not at hno
      have h0 : ∀ l : Fin m, p l = 0 := fun l ↦ le_antisymm (hno l) (hp_nn l)
      have hs : ∑ l : Fin m, p l = 0 := Finset.sum_eq_zero fun l _ ↦ h0 l
      linarith
    obtain ⟨l₀, hpl₀⟩ := hl₀
    have ha₀ : ∀ u : V, ∃ a : Fin k, 0 < condP u l₀ a := by
      intro u
      by_contra hno
      push Not at hno
      have h0 : ∀ a : Fin k, condP u l₀ a = 0 := fun a ↦ le_antisymm (hno a) (hcond_nn u l₀ a)
      have hs : ∑ a : Fin k, condP u l₀ a = 0 := Finset.sum_eq_zero fun a _ ↦ h0 a
      linarith [hcond_sum u l₀]
    let c : V → Fin k := fun u ↦ Classical.choose (ha₀ u)
    have hc_pos : ∀ u : V, 0 < condP u l₀ (c u) := fun u ↦ Classical.choose_spec (ha₀ u)
    refine ⟨SimpleGraph.Coloring.mk c fun {u v} huv hEq ↦ ?_⟩
    let a : Fin k := c u
    have hkill : ∀ x y : V, G.Adj x y → c x = a →
        (P.bobEffect s(x, y) a y * σ_ l₀).trace.re = 0 := by
      intro x y hxy hcx
      have hEy_psd : (P.bobEffect s(x, y) a y).PosSemidef := by
        simpa [Sym2.eq_swap] using P.bobEffect_posSemidef y x hxy.symm a
      have hzero_tr : (P.bobEffect s(x, y) a y * P.assemblage x a).trace.re = 0 := by
        have htr := P.zero_error x y hxy a
        rw [trace_kronecker_mul_eq_trace_mul_condState] at htr
        change (P.bobEffect s(x, y) a y * P.assemblage x a).trace = 0 at htr
        simp [htr]
      have hexpand :
          (P.bobEffect s(x, y) a y * P.assemblage x a).trace.re =
            ∑ l : Fin m, (p l * condP x l a) * (P.bobEffect s(x, y) a y * σ_ l).trace.re := by
        rw [hassem x a, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      rw [hexpand] at hzero_tr
      have hterm_nn : ∀ l ∈ (Finset.univ : Finset (Fin m)),
          0 ≤ (p l * condP x l a) * (P.bobEffect s(x, y) a y * σ_ l).trace.re := by
        intro l _
        exact mul_nonneg (mul_nonneg (hp_nn l) (hcond_nn x l a))
          (re_trace_mul_nonneg_of_posSemidef hEy_psd (hσ l).posSemidef)
      have hl0_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hzero_tr l₀
        (Finset.mem_univ l₀)
      have hcoeff_pos : 0 < p l₀ * condP x l₀ a := by
        refine mul_pos hpl₀ ?_
        simpa [hcx] using hc_pos x
      exact (mul_eq_zero.mp hl0_zero).resolve_left hcoeff_pos.ne'
    have htr_v : (P.bobEffect s(u, v) a v * σ_ l₀).trace.re = 0 := hkill u v huv rfl
    have htr_u : (P.bobEffect s(u, v) a u * σ_ l₀).trace.re = 0 := by
      simpa [Sym2.eq_swap] using hkill v u huv.symm hEq.symm
    have hsum_tr :
        ((P.bobEffect s(u, v) a u + P.bobEffect s(u, v) a v) * σ_ l₀).trace.re = 0 := by
      rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re, htr_u, htr_v, add_zero]
    rw [P.bobEffect_add u v huv a, Matrix.one_mul, (hσ l₀).trace, Complex.one_re] at hsum_tr
    exact one_ne_zero hsum_tr

/-- A local-hidden-state model for a `k`-message source protocol yields `G.chromaticNumber ≤ k`
and `G.chromaticNumber.toNat ≤ k`. -/
theorem chromaticNumber_le_of_hasLHSModel {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P : EntAssistedSourceProtocol G k} (hLHS : HasLHSModel P) :
    G.chromaticNumber ≤ k ∧ G.chromaticNumber.toNat ≤ k := by
  have hcol : G.Colorable k := colorable_of_hasLHSModel hLHS
  have hle : G.chromaticNumber ≤ k := hcol.chromaticNumber_le
  exact ⟨hle, ENat.toNat_le_of_le_natCast hle⟩

/-- Steering necessity contrapositive (`app:prior-regimes`): any perfect protocol using strictly
fewer than `G.chromaticNumber.toNat` classical messages cannot admit a local-hidden-state
assemblage model. -/
theorem not_hasLHSModel_of_lt_chromaticNumber {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P : EntAssistedSourceProtocol G k} (hk : k < G.chromaticNumber.toNat) :
    ¬ HasLHSModel P := by
  intro hLHS
  have hle := (chromaticNumber_le_of_hasLHSModel hLHS).2
  omega

/-- Non-vacuity of `HasLHSModel`: the deterministic `1 × 1` protocol induced by any proper
coloring `C` admits an explicit 1-state local-hidden-state model. -/
theorem hasLHSModel_ofColoring {V : Type*} {G : SimpleGraph V} {k : ℕ} [DecidableEq V]
    (C : G.Coloring (Fin k)) :
    HasLHSModel (EntAssistedSourceProtocol.ofColoring C) := by
  let P := EntAssistedSourceProtocol.ofColoring C
  have hσ1 : (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ).IsDensityMatrix := by
    change (1 : Matrix (Fin 1) (Fin 1) ℂ).IsDensityMatrix
    rw [Matrix.isDensityMatrix_iff]
    exact ⟨Matrix.PosSemidef.one, by simp [Matrix.trace]⟩
  refine ⟨1, le_rfl, fun _ ↦ 1, fun _ ↦ (1 : Matrix (Fin P.dB) (Fin P.dB) ℂ),
    fun x _ a ↦ if C x = a then 1 else 0,
    fun _ ↦ zero_le_one, by simp, fun _ ↦ hσ1, ?_, ?_, ?_⟩
  · intro x l a
    dsimp only
    split_ifs <;> norm_num
  · intro x l
    simp
  · intro x a
    change (condState (1 : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ)
        (if C x = a then (1 : Matrix (Fin 1) (Fin 1) ℂ) else 0)) =
      ∑ l : Fin 1, (((1 : Fin 1 → ℝ) l * (if C x = a then (1 : ℝ) else 0) : ℝ) : ℂ) •
        (1 : Matrix (Fin 1) (Fin 1) ℂ)
    ext i j
    have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    subst hi hj
    rw [condState_def]
    by_cases hcx : C x = a <;>
      simp [hcx, Matrix.partialTraceLeft_apply]

/-! ### 3. Elementary Coordinate Classical Code (`app:prior-regimes`) -/

/-- Elementary classical coloring of `balancedHadamardGraph q ℓ n`: Alice sends the restriction
`x|_J` to any fixed subset `J : Finset (Fin n)` of `ℓ + 1` coordinates. Since adjacent words
agree in exactly `ℓ` positions, they cannot agree on all of `J`. -/
def coordSubsetColoring {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (J : Finset (Fin n)) (hJ : J.card = ℓ + 1) :
    (balancedHadamardGraph q ℓ n).Coloring (J → ZMod q) :=
  SimpleGraph.Coloring.mk
    (fun x j ↦ x j.1)
    fun {u v} huv hEq ↦ by
      have hbal : IsBalancedShift q ℓ n (v - u) :=
        (balancedHadamardGraph_adj_iff hq hℓ).mp huv
      have hsub : J ⊆ Finset.univ.filter (fun j : Fin n ↦ (v - u) j = 0) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.sub_apply, sub_eq_zero]
        exact (congrFun hEq ⟨j, hj⟩).symm
      have hcard : J.card ≤ letterCount (v - u) 0 := by
        simpa [letterCount_def] using Finset.card_le_card hsub
      rw [hJ, hbal 0] at hcard
      omega

/-- Elementary classical colorability (`app:prior-regimes`): for `2 ≤ q`, `1 ≤ ℓ`, and
`n = q * ℓ`, `balancedHadamardGraph q ℓ n` is `q ^ (ℓ + 1)`-colorable. -/
theorem colorable_balancedHadamardGraph_pow_succ {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hn : n = q * ℓ) :
    (balancedHadamardGraph q ℓ n).Colorable (q ^ (ℓ + 1)) := by
  have : NeZero q := ⟨by omega⟩
  have hle_n : ℓ + 1 ≤ (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin, hn]
    nlinarith
  obtain ⟨J, -, hJ⟩ := Finset.exists_subset_card_eq hle_n
  have hcard_fun : Fintype.card (J → ZMod q) = q ^ (ℓ + 1) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_coe, hJ]
  let e : (J → ZMod q) ≃ Fin (q ^ (ℓ + 1)) := Fintype.equivFinOfCardEq hcard_fun
  let c₀ := coordSubsetColoring (n := n) hq hℓ J hJ
  exact ⟨SimpleGraph.Coloring.mk (fun x ↦ e (c₀ x))
    fun {u v} huv hEq ↦ c₀.valid huv (e.injective hEq)⟩

/-- Elementary classical upper bounds (`app:prior-regimes`): for `2 ≤ q`, `1 ≤ ℓ`, and
`n = q * ℓ`, `(balancedHadamardGraph q ℓ n).chromaticNumber.toNat ≤ q ^ (ℓ + 1)`, with binary
bit length at most `Nat.clog 2 (q ^ (ℓ + 1)) ≤ ⌈(ℓ + 1) * log₂ q⌉`. -/
theorem chromaticNumber_balancedHadamardGraph_le {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hn : n = q * ℓ) :
    (balancedHadamardGraph q ℓ n).chromaticNumber.toNat ≤ q ^ (ℓ + 1) ∧
      Nat.clog 2 (balancedHadamardGraph q ℓ n).chromaticNumber.toNat ≤
        Nat.clog 2 (q ^ (ℓ + 1)) ∧
      (Nat.clog 2 (balancedHadamardGraph q ℓ n).chromaticNumber.toNat : ℤ) ≤
        ⌈((ℓ : ℝ) + 1) * Real.logb 2 (q : ℝ)⌉ := by
  have hcol := colorable_balancedHadamardGraph_pow_succ hq hℓ hn
  have hchi : (balancedHadamardGraph q ℓ n).chromaticNumber.toNat ≤ q ^ (ℓ + 1) :=
    ENat.toNat_le_of_le_natCast hcol.chromaticNumber_le
  have hclog :
      Nat.clog 2 (balancedHadamardGraph q ℓ n).chromaticNumber.toNat ≤
        Nat.clog 2 (q ^ (ℓ + 1)) :=
    Nat.clog_mono_right 2 hchi
  have hpow_gt : 1 < q ^ (ℓ + 1) := one_lt_pow₀ (by omega) (by omega)
  have hclog_pos : 0 < Nat.clog 2 (q ^ (ℓ + 1)) := Nat.clog_pos one_lt_two hpow_gt
  have hlow_real : (2 : ℝ) ^ ((Nat.clog 2 (q ^ (ℓ + 1)) : ℝ) - 1) < (q : ℝ) ^ (ℓ + 1) := by
    have h1_nat : 2 ^ (Nat.clog 2 (q ^ (ℓ + 1)) - 1) < q ^ (ℓ + 1) := by
      by_contra hle
      rw [not_lt, ← Nat.clog_le_iff_le_pow one_lt_two] at hle
      omega
    have h1 : ((2 ^ (Nat.clog 2 (q ^ (ℓ + 1)) - 1) : ℕ) : ℝ) < ((q ^ (ℓ + 1) : ℕ) : ℝ) := by
      exact_mod_cast h1_nat
    push_cast [Nat.cast_sub hclog_pos] at h1
    rwa [← Real.rpow_natCast (2 : ℝ) (Nat.clog 2 (q ^ (ℓ + 1)) - 1),
      Nat.cast_sub hclog_pos, Nat.cast_one] at h1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hpow_pos : (0 : ℝ) < (q : ℝ) ^ (ℓ + 1) := pow_pos hq_pos _
  have hlog :
      ((Nat.clog 2 (q ^ (ℓ + 1)) : ℝ) - 1) < ((ℓ : ℝ) + 1) * Real.logb 2 (q : ℝ) := by
    have hlt := (Real.lt_logb_iff_rpow_lt one_lt_two hpow_pos).mpr hlow_real
    rw [Real.logb_pow] at hlt
    simpa [Nat.cast_add, Nat.cast_one] using hlt
  have hlog' :
      (((Nat.clog 2 (q ^ (ℓ + 1)) : ℤ) - 1 : ℤ) : ℝ) < ((ℓ : ℝ) + 1) * Real.logb 2 (q : ℝ) := by
    push_cast
    exact hlog
  have hceil_lt :
      ((Nat.clog 2 (q ^ (ℓ + 1)) : ℤ) - 1 : ℤ) < ⌈((ℓ : ℝ) + 1) * Real.logb 2 (q : ℝ)⌉ :=
    Int.lt_ceil.mpr hlog'
  have hceil_le :
      (Nat.clog 2 (q ^ (ℓ + 1)) : ℤ) ≤ ⌈((ℓ : ℝ) + 1) * Real.logb 2 (q : ℝ)⌉ := by
    omega
  refine ⟨hchi, hclog, (Int.ofNat_le.mpr hclog).trans hceil_le⟩

/-! ### 4. Flat Orthogonal Representations (`ξ'(G)`), Spectral Coding Deduction
(`eq:prior-spectral-coding`), and Conditional `[cao]` Exponential Separation -/

/-- A simple graph `G` admits a `d`-dimensional **flat (unit-modulus) orthogonal representation**
if each vertex maps to a nonzero vector in `ℂ^d` whose coordinates all have modulus `1` and such
that adjacent vertices are orthogonal. -/
def HasFlatOrthogonalRep {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ f : V → Fin d → ℂ,
    (∀ u, f u ≠ 0) ∧ (∀ u k, ‖f u k‖ = 1) ∧
      ∀ u v, G.Adj u v → ∑ k : Fin d, star (f u k) * f v k = 0

/-- Definitional expansion of `HasFlatOrthogonalRep`. -/
theorem hasFlatOrthogonalRep_def {V : Type*} (G : SimpleGraph V) (d : ℕ) :
    HasFlatOrthogonalRep G d =
      (∃ f : V → Fin d → ℂ,
        (∀ u, f u ≠ 0) ∧ (∀ u k, ‖f u k‖ = 1) ∧
          ∀ u v, G.Adj u v → ∑ k : Fin d, star (f u k) * f v k = 0) :=
  rfl

/-- Logical characterization of `HasFlatOrthogonalRep`. -/
@[simp, grind =]
theorem hasFlatOrthogonalRep_iff {V : Type*} (G : SimpleGraph V) (d : ℕ) :
    HasFlatOrthogonalRep G d ↔
      ∃ f : V → Fin d → ℂ,
        (∀ u, f u ≠ 0) ∧ (∀ u k, ‖f u k‖ = 1) ∧
          ∀ u v, G.Adj u v → ∑ k : Fin d, star (f u k) * f v k = 0 :=
  Iff.rfl

/-- Every flat orthogonal representation is in particular an orthogonal representation. -/
theorem HasFlatOrthogonalRep.toHasOrthogonalRep {V : Type*} {G : SimpleGraph V} {d : ℕ}
    (h : HasFlatOrthogonalRep G d) : G.HasOrthogonalRep d :=
  let ⟨f, hne, _, horth⟩ := h
  ⟨f, hne, horth⟩

/-- A graph admits a `0`-dimensional flat orthogonal representation if and only if its vertex
type is empty. -/
theorem hasFlatOrthogonalRep_zero_iff {V : Type*} (G : SimpleGraph V) :
    HasFlatOrthogonalRep G 0 ↔ IsEmpty V := by
  refine ⟨fun ⟨_, hne, _⟩ ↦ ⟨fun u ↦ hne u (funext fun k ↦ Fin.elim0 k)⟩,
    fun _ ↦ ⟨fun u ↦ isEmptyElim u, fun u ↦ isEmptyElim u, fun u ↦ isEmptyElim u,
      fun u ↦ isEmptyElim u⟩⟩

private lemma norm_dftRoot_eq_one (m : ℕ) : ‖dftRoot m‖ = 1 := by
  rw [dftRoot_def, show 2 * (Real.pi : ℂ) * Complex.I / (m : ℂ) =
    ((2 * Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma star_mul_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, Complex.conj_mul', hz]
  simp

/-- Every finite simple graph `G` admits a flat orthogonal representation in dimension
`Fintype.card V` via the rows of the unnormalized discrete Fourier matrix. -/
theorem exists_hasFlatOrthogonalRep_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    HasFlatOrthogonalRep G (Fintype.card V) := by
  by_cases hV : IsEmpty V
  · rw [Fintype.card_eq_zero, hasFlatOrthogonalRep_zero_iff]
    exact hV
  · have : Nonempty V := not_isEmpty_iff.mp hV
    let N : ℕ := Fintype.card V
    have hN1 : 1 ≤ N := Fintype.card_pos
    let e : V ≃ Fin N := Fintype.equivFin V
    let f : V → Fin N → ℂ := fun u k ↦ dftRoot N ^ ((k : ℕ) * (e u : ℕ))
    have hnorm : ∀ u k, ‖f u k‖ = 1 := fun u k ↦ by
      simp [f, norm_dftRoot_eq_one]
    refine ⟨f, fun u h0 ↦ ?_, hnorm, fun u v huv ↦ ?_⟩
    · have hk := hnorm u ⟨0, hN1⟩
      rw [h0, Pi.zero_apply, norm_zero] at hk
      exact zero_ne_one hk
    · have hne : e u ≠ e v := fun h ↦ G.ne_of_adj huv (e.injective h)
      have hdot := star_fourierBasisVec_dotProduct_self (q := 1) (n := N) hN1
        (0 : Fin N → ZMod 1) (e u) (e v)
      simp only [hne, ↓reduceIte] at hdot
      have hfac :
          star (fourierBasisVec 1 N 0 (e u)) ⬝ᵥ fourierBasisVec 1 N 0 (e v) =
            ((Real.sqrt (N : ℝ) : ℂ)⁻¹ * (Real.sqrt (N : ℝ) : ℂ)⁻¹) *
              ∑ k : Fin N, star (f u k) * f v k := by
        have hconj_s : star ((Real.sqrt (N : ℝ) : ℂ)⁻¹) = (Real.sqrt (N : ℝ) : ℂ)⁻¹ := by
          rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
        simp only [dotProduct, Pi.star_apply, fourierBasisVec_def, Pi.zero_apply, zmodPow_zero,
          mul_one, star_mul', hconj_s, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [f]
        ring
      rw [hfac] at hdot
      have hsq_ne : ((Real.sqrt (N : ℝ) : ℂ)⁻¹ * (Real.sqrt (N : ℝ) : ℂ)⁻¹) ≠ 0 := by
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
        have hs : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hN_pos).ne'
        exact mul_ne_zero (inv_ne_zero hs) (inv_ne_zero hs)
      exact (mul_eq_zero.mp hdot).resolve_left hsq_ne

/-- The **flat orthogonal rank** $\xi'(G)$ (`app:prior-regimes`): the smallest dimension `d` of an
orthogonal representation of `G` whose coordinates all have modulus `1`. -/
noncomputable def flatOrthogonalRank {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  @Nat.find _ (Classical.decPred _) ⟨Fintype.card V, exists_hasFlatOrthogonalRep_card G⟩

/-- Definitional expansion of `flatOrthogonalRank`. -/
theorem flatOrthogonalRank_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    flatOrthogonalRank G =
      @Nat.find _ (Classical.decPred _) ⟨Fintype.card V, exists_hasFlatOrthogonalRep_card G⟩ :=
  rfl

/-- Every finite simple graph admits a flat orthogonal representation of dimension
`flatOrthogonalRank G`. -/
theorem hasFlatOrthogonalRep_flatOrthogonalRank {V : Type*} [Fintype V] (G : SimpleGraph V) :
    HasFlatOrthogonalRep G (flatOrthogonalRank G) :=
  @Nat.find_spec _ (Classical.decPred _) ⟨Fintype.card V, exists_hasFlatOrthogonalRep_card G⟩

/-- Any `d`-dimensional flat orthogonal representation of `G` certifies
`flatOrthogonalRank G ≤ d`. -/
theorem flatOrthogonalRank_le_of_hasFlatOrthogonalRep {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} (h : HasFlatOrthogonalRep G d) :
    flatOrthogonalRank G ≤ d :=
  @Nat.find_min' _ (Classical.decPred _) ⟨Fintype.card V, exists_hasFlatOrthogonalRep_card G⟩ d h

/-- Comparison between complex orthogonal rank and flat orthogonal rank:
`G.orthogonalRank ≤ flatOrthogonalRank G`. -/
theorem orthogonalRank_le_flatOrthogonalRank {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.orthogonalRank ≤ flatOrthogonalRank G :=
  SimpleGraph.orthogonalRank_le_of_hasOrthogonalRep
    (hasFlatOrthogonalRep_flatOrthogonalRank G).toHasOrthogonalRep

/-- Coding upper bound from a flat orthogonal representation (`app:prior-regimes`,
`[bblps, Lemma 5.1]`): any `d`-dimensional flat orthogonal representation of a finite graph `G`
induces a `d`-message entanglement-assisted zero-error source protocol, hence
`entAssistedChromaticNumber G ≤ d`. -/
theorem entAssistedChromaticNumber_le_of_hasFlatOrthogonalRep {V : Type*} [Finite V]
    {G : SimpleGraph V} {d : ℕ} (h : HasFlatOrthogonalRep G d) :
    entAssistedChromaticNumber G ≤ d := by
  classical
  by_cases hV : IsEmpty V
  · let P0 : EntAssistedSourceProtocol G 0 :=
      { dA := 1
        dB := 1
        σ := 1
        isDensity_σ := by
          rw [Matrix.isDensityMatrix_iff]
          exact ⟨Matrix.PosSemidef.one, by simp [Matrix.trace]⟩
        alicePOVM := isEmptyElim
        alicePOVM_isPOVM := isEmptyElim
        bobEffect := fun _ _ x ↦ isEmptyElim x
        bobEffect_posSemidef := isEmptyElim
        bobEffect_add := isEmptyElim
        zero_error := isEmptyElim }
    exact (entAssistedChromaticNumber_le_of_protocol P0).trans (Nat.zero_le d)
  · have : Nonempty V := not_isEmpty_iff.mp hV
    rcases h with ⟨f, hf_ne, hf_norm, hf_orth⟩
    have hd1 : 1 ≤ d := by
      by_contra hd0
      have hd_eq : d = 0 := by omega
      subst hd_eq
      obtain ⟨u₀⟩ := ‹Nonempty V›
      exact hf_ne u₀ (funext fun k ↦ Fin.elim0 k)
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hsqrt_inv :
        ((Real.sqrt (d : ℝ))⁻¹ : ℂ) * ((Real.sqrt (d : ℝ))⁻¹ : ℂ) = (d : ℂ)⁻¹ := by
      rw [← mul_inv]
      have hsq : (Real.sqrt (d : ℝ) : ℂ) * (Real.sqrt (d : ℝ) : ℂ) = (d : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hd_pos.le
      rw [hsq]
    let v : V → Fin d → Fin d → ℂ :=
      fun x a k ↦ ((Real.sqrt (d : ℝ))⁻¹ : ℂ) * f x k * dftRoot d ^ ((k : ℕ) * (a : ℕ))
    have hv_ortho : ∀ x : V, ∀ a b : Fin d,
        star (v x a) ⬝ᵥ v x b = if a = b then 1 else 0 := by
      intro x a b
      have hdot := star_fourierBasisVec_dotProduct_self (q := 1) (n := d) hd1
        (0 : Fin d → ZMod 1) a b
      rw [← hdot]
      simp only [dotProduct, Pi.star_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hfx : star (f x k) * f x k = 1 := star_mul_self_of_norm_eq_one (hf_norm x k)
      simp only [v, fourierBasisVec_def, Pi.zero_apply, zmodPow_zero, mul_one, star_mul']
      calc
        star ((Real.sqrt (d : ℝ) : ℂ)⁻¹) * star (f x k) *
              star (dftRoot d ^ ((k : ℕ) * (a : ℕ))) *
            ((Real.sqrt (d : ℝ) : ℂ)⁻¹ * f x k * dftRoot d ^ ((k : ℕ) * (b : ℕ)))
          = (star ((Real.sqrt (d : ℝ) : ℂ)⁻¹) * (Real.sqrt (d : ℝ) : ℂ)⁻¹) *
              (star (f x k) * f x k) *
              (star (dftRoot d ^ ((k : ℕ) * (a : ℕ))) * dftRoot d ^ ((k : ℕ) * (b : ℕ))) := by
            ring
        _ = (star ((Real.sqrt (d : ℝ) : ℂ)⁻¹) * (Real.sqrt (d : ℝ) : ℂ)⁻¹) * 1 *
              (star (dftRoot d ^ ((k : ℕ) * (a : ℕ))) * dftRoot d ^ ((k : ℕ) * (b : ℕ))) := by
            rw [hfx]
        _ = star ((Real.sqrt (d : ℝ) : ℂ)⁻¹) * star (dftRoot d ^ ((k : ℕ) * (a : ℕ))) *
              ((Real.sqrt (d : ℝ) : ℂ)⁻¹ * dftRoot d ^ ((k : ℕ) * (b : ℕ))) := by
            ring
    have hv_adj : ∀ {u w : V}, G.Adj u w → ∀ a : Fin d,
        star (v u a) ⬝ᵥ v w a = 0 := by
      intro u w huw a
      simp only [dotProduct, Pi.star_apply]
      have hconj_s : star ((Real.sqrt (d : ℝ) : ℂ)⁻¹) = (Real.sqrt (d : ℝ) : ℂ)⁻¹ := by
        rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
      have hterm : ∀ k : Fin d,
          star (v u a k) * v w a k = (d : ℂ)⁻¹ * (star (f u k) * f w k) := by
        intro k
        have hdft :
            star (dftRoot d ^ ((k : ℕ) * (a : ℕ))) * dftRoot d ^ ((k : ℕ) * (a : ℕ)) = 1 :=
          star_mul_self_of_norm_eq_one (by simp [norm_dftRoot_eq_one])
        simp only [v, star_mul', hconj_s]
        calc
          (Real.sqrt (d : ℝ) : ℂ)⁻¹ * star (f u k) *
                star (dftRoot d ^ ((k : ℕ) * (a : ℕ))) *
              ((Real.sqrt (d : ℝ) : ℂ)⁻¹ * f w k * dftRoot d ^ ((k : ℕ) * (a : ℕ)))
            = ((Real.sqrt (d : ℝ) : ℂ)⁻¹ * (Real.sqrt (d : ℝ) : ℂ)⁻¹) *
                (star (f u k) * f w k) *
                (star (dftRoot d ^ ((k : ℕ) * (a : ℕ))) * dftRoot d ^ ((k : ℕ) * (a : ℕ))) := by
              ring
          _ = (d : ℂ)⁻¹ * (star (f u k) * f w k) := by rw [hsqrt_inv, hdft, mul_one]
      simp_rw [hterm, ← Finset.mul_sum, hf_orth u w huw, mul_zero]
    let Pmat : V → Fin d → Matrix (Fin d) (Fin d) ℂ :=
      fun x a ↦ Matrix.vecMulVec (v x a) (star (v x a))
    have hP_psd : ∀ x a, (Pmat x a).PosSemidef :=
      fun x a ↦ Matrix.posSemidef_vecMulVec_self_star (v x a)
    have hP_herm : ∀ x a, (Pmat x a).IsHermitian := fun x a ↦ (hP_psd x a).isHermitian
    have hP_mul : ∀ x a b, Pmat x a * Pmat x b = if a = b then Pmat x a else 0 := by
      intro x a b
      ext i j
      simp only [Pmat, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
      have hfac :
          (∑ k : Fin d, (v x a i * star (v x a k)) * (v x b k * star (v x b j))) =
            v x a i * (star (v x a) ⬝ᵥ v x b) * star (v x b j) := by
        simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hfac, hv_ortho x a b]
      split_ifs with hab
      · subst hab; simp [Matrix.vecMulVec_apply]
      · simp
    have hP_sum : ∀ x : V, ∑ a : Fin d, Pmat x a = 1 := by
      intro x
      let U : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun k a ↦ v x a k
      have hUU : Uᴴ * U = 1 := by
        ext a b
        simpa [U, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.one_apply]
          using hv_ortho x a b
      have hUU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hUU
      rw [← hUU']
      ext i j
      simp [U, Pmat, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
    have hP_adj : ∀ {u w : V}, G.Adj u w → ∀ a : Fin d, Pmat u a * Pmat w a = 0 := by
      intro u w huw a
      ext i j
      simp only [Pmat, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.zero_apply]
      have hfac :
          (∑ k : Fin d, (v u a i * star (v u a k)) * (v w a k * star (v w a j))) =
            v u a i * (star (v u a) ⬝ᵥ v w a) * star (v w a j) := by
        simp only [dotProduct, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hfac, hv_adj huw a, mul_zero, zero_mul]
    let Pprot : EntAssistedSourceProtocol G d :=
      { dA := d
        dB := d
        σ := maxEntangledDensity d
        isDensity_σ := isDensityMatrix_maxEntangledDensity hd1
        alicePOVM := Pmat
        alicePOVM_isPOVM := fun x ↦ ⟨hP_psd x, hP_sum x⟩
        bobEffect := fun L a x ↦
          if x = L.out.1 then (Pmat L.out.1 a)ᵀ else 1 - (Pmat L.out.1 a)ᵀ
        bobEffect_posSemidef := fun u v huv a ↦ by
          have hP_idem : ∀ y : V, (Pmat y a)ᵀ * (Pmat y a)ᵀ = (Pmat y a)ᵀ := fun y ↦ by
            rw [← Matrix.transpose_mul, hP_mul y a a]
            simp
          have hP_h : ∀ y : V, ((Pmat y a)ᵀ)ᴴ = (Pmat y a)ᵀ := fun y ↦ by
            have hh := (hP_herm y a).eq
            ext i j
            simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using
              congr_fun (congr_fun hh j) i
          split_ifs
          · have hp := hP_idem s(u, v).out.1
            have hh := hP_h s(u, v).out.1
            have hsq : ((Pmat s(u, v).out.1 a)ᵀ)ᴴ * (Pmat s(u, v).out.1 a)ᵀ =
                (Pmat s(u, v).out.1 a)ᵀ := by
              rw [hh, hp]
            rw [← hsq]
            exact Matrix.posSemidef_conjTranspose_mul_self _
          · have hp := hP_idem s(u, v).out.1
            have hh := hP_h s(u, v).out.1
            have hsq :
                (1 - (Pmat s(u, v).out.1 a)ᵀ)ᴴ * (1 - (Pmat s(u, v).out.1 a)ᵀ) =
                  1 - (Pmat s(u, v).out.1 a)ᵀ := by
              rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hh, Matrix.sub_mul,
                Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hp]
              abel
            rw [← hsq]
            exact Matrix.posSemidef_conjTranspose_mul_self _
        bobEffect_add := fun u v huv a ↦ by
          have hne : u ≠ v := G.ne_of_adj huv
          have hout : s(u, v).out.1 = u ∨ s(u, v).out.1 = v := by
            rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(u, v)) with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inl h1
            · exact Or.inr h1
          rcases hout with h | h
          · simp [h, hne.symm]
          · simp [h, hne]
        zero_error := fun u w huw a ↦ by
          have hne : u ≠ w := G.ne_of_adj huw
          have hout : s(u, w).out.1 = u ∨ s(u, w).out.1 = w := by
            rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s(u, w)) with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inl h1
            · exact Or.inr h1
          rw [trace_kronecker_mul_eq_trace_mul_condState,
            partialTraceLeft_kronecker_mul_maxEntangledDensity hd1]
          rcases hout with h | h
          · simp only [h, hne.symm, ↓reduceIte]
            have hP : (Pmat u a)ᵀ * (Pmat u a)ᵀ = (Pmat u a)ᵀ := by
              rw [← Matrix.transpose_mul, hP_mul u a a]
              simp
            rw [Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul, hP, sub_self, smul_zero,
              Matrix.trace_zero]
          · simp only [h, ↓reduceIte]
            have hP : (Pmat w a)ᵀ * (Pmat u a)ᵀ = 0 := by
              rw [← Matrix.transpose_mul, hP_adj huw a, Matrix.transpose_zero]
            rw [Matrix.mul_smul, hP, smul_zero, Matrix.trace_zero] }
    exact entAssistedChromaticNumber_le_of_protocol Pprot

/-- Entanglement-assisted chromatic number is bounded above by flat orthogonal rank:
`entAssistedChromaticNumber G ≤ flatOrthogonalRank G`. -/
theorem entAssistedChromaticNumber_le_flatOrthogonalRank {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    entAssistedChromaticNumber G ≤ flatOrthogonalRank G :=
  entAssistedChromaticNumber_le_of_hasFlatOrthogonalRep (hasFlatOrthogonalRep_flatOrthogonalRank G)

/-- Explicit phase orthogonal representation (`[cao, Lemma 4.1]`): for any `2 ≤ q`, `1 ≤ ℓ`,
`n = q * ℓ` (without parity restrictions), `balancedHadamardGraph q ℓ n` admits an
`n`-dimensional flat orthogonal representation via `x ↦ (ζ_q^{x_j})_j`. -/
theorem hasFlatOrthogonalRep_balancedHadamardGraph {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hn : n = q * ℓ) :
    HasFlatOrthogonalRep (balancedHadamardGraph q ℓ n) n := by
  have : NeZero q := ⟨by omega⟩
  have hn1 : 1 ≤ n := by nlinarith
  let f : (Fin n → ZMod q) → Fin n → ℂ := fun x j ↦ zmodPow q (x j)
  have hnorm : ∀ x j, ‖f x j‖ = 1 := fun x j ↦ norm_zmodPow q (x j)
  refine ⟨f, fun x h0 ↦ ?_, hnorm, fun u v huv ↦ ?_⟩
  · have h1 := hnorm x ⟨0, hn1⟩
    rw [h0, Pi.zero_apply, norm_zero] at h1
    exact zero_ne_one h1
  · have hbal : IsBalancedShift q ℓ n (v - u) :=
      (balancedHadamardGraph_adj_iff hq hℓ).mp huv
    have hterm : ∀ j : Fin n, star (f u j) * f v j = zmodPow q ((v - u) j) := fun j ↦ by
      simp only [f, star_zmodPow, ← zmodPow_add, neg_add_eq_sub, Pi.sub_apply]
    simp_rw [hterm]
    rw [← Finset.sum_fiberwise_of_maps_to (g := v - u) (t := Finset.univ)
      (fun j _ ↦ Finset.mem_univ ((v - u) j))]
    have hcongr : ∀ c : ZMod q,
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (v - u) j = c), zmodPow q ((v - u) j) =
          (ℓ : ℂ) * zmodPow q c := by
      intro c
      have h1 := Finset.sum_congr rfl fun j
          (hj : j ∈ Finset.univ.filter (fun j : Fin n ↦ (v - u) j = c)) ↦
        congrArg (zmodPow q) (Finset.mem_filter.mp hj).2
      rw [h1, Finset.sum_const, ← letterCount_def, hbal c, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun c _ ↦ hcongr c, ← Finset.mul_sum, sum_zmodPow_univ hq, mul_zero]

/-- For `2 ≤ q`, `1 ≤ ℓ`, `n = q * ℓ` (without parity restrictions),
`flatOrthogonalRank (balancedHadamardGraph q ℓ n) ≤ n`. -/
theorem flatOrthogonalRank_balancedHadamardGraph_le {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hn : n = q * ℓ) [NeZero q] :
    flatOrthogonalRank (balancedHadamardGraph q ℓ n) ≤ n :=
  flatOrthogonalRank_le_of_hasFlatOrthogonalRep
    (hasFlatOrthogonalRep_balancedHadamardGraph hq hℓ hn)

/-- Spectral-to-coding deduction (`\label{eq:prior-spectral-coding}`): whenever `2 ≤ q`,
`1 ≤ ℓ`, `n = q * ℓ`, `3 ≤ n`, and `minAdjEigenvalue (balancedHadamardGraph q ℓ n) = -D / (n - 1)`,
both `((balancedHadamardGraph q ℓ n)ᶜ).lovaszTheta = n` and
`entAssistedChromaticNumber (balancedHadamardGraph q ℓ n) = n`. -/
theorem entAssistedChromaticNumber_eq_of_minAdjEigenvalue_eq {q ℓ n : ℕ} (hq : 2 ≤ q)
    (hℓ : 1 ≤ ℓ) (hn : n = q * ℓ) (hn3 : 3 ≤ n) [NeZero q]
    (hτ : minAdjEigenvalue (balancedHadamardGraph q ℓ n) =
      -(balancedDegree q ℓ n : ℝ) / ((n : ℝ) - 1)) :
    (balancedHadamardGraph q ℓ n)ᶜ.lovaszTheta = (n : ℝ) ∧
      entAssistedChromaticNumber (balancedHadamardGraph q ℓ n) = n := by
  have hsand := one_sub_div_minAdjEigenvalue_le_lovaszTheta_compl_le_entAssistedChromaticNumber
    (isRegularOfDegree_balancedHadamardGraph hq hℓ hn) (balancedDegree_pos hn)
  have hupp := entAssistedChromaticNumber_balancedHadamardGraph_le hq hℓ hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hDpos : (0 : ℝ) < (balancedDegree q ℓ n : ℝ) := Nat.cast_pos.mpr (balancedDegree_pos hn)
  have hcalc :
      1 - (balancedDegree q ℓ n : ℝ) / minAdjEigenvalue (balancedHadamardGraph q ℓ n) =
        (n : ℝ) := by
    rw [hτ]
    field_simp [hDpos.ne', hn1_pos.ne']
    ring
  rw [hcalc] at hsand
  have hge : n ≤ entAssistedChromaticNumber (balancedHadamardGraph q ℓ n) := by
    exact_mod_cast hsand.1.trans hsand.2
  have hchi : entAssistedChromaticNumber (balancedHadamardGraph q ℓ n) = n :=
    le_antisymm hupp hge
  have htheta : (balancedHadamardGraph q ℓ n)ᶜ.lovaszTheta = (n : ℝ) := by
    have hchiR : (entAssistedChromaticNumber (balancedHadamardGraph q ℓ n) : ℝ) = (n : ℝ) := by
      exact_mod_cast hchi
    linarith [hsand.1, hsand.2]
  exact ⟨htheta, hchi⟩

/-- Named `Prop` hypothesis for the asymptotic exponential classical chromatic number lower bound
of Cao, Feng, Huang, Yang, and Zhang (`arXiv:2510.14209v2`, Theorem 1.9). -/
def CaoExponentialChromaticHypothesis (q : ℕ) : Prop :=
  ∃ (N₀ : ℕ) (ε : ℝ), 0 < ε ∧
    ∀ ℓ n : ℕ, 1 ≤ ℓ → n = q * ℓ → N₀ ≤ n → Even ((q - 1) * ℓ) →
      (1 + ε) ^ n ≤ ((balancedHadamardGraph q ℓ n).chromaticNumber.toNat : ℝ)

/-- Definitional expansion of `CaoExponentialChromaticHypothesis`. -/
theorem caoExponentialChromaticHypothesis_def (q : ℕ) :
    CaoExponentialChromaticHypothesis q =
      (∃ (N₀ : ℕ) (ε : ℝ), 0 < ε ∧
        ∀ ℓ n : ℕ, 1 ≤ ℓ → n = q * ℓ → N₀ ≤ n → Even ((q - 1) * ℓ) →
          (1 + ε) ^ n ≤ ((balancedHadamardGraph q ℓ n).chromaticNumber.toNat : ℝ)) :=
  rfl

/-- Logical characterization of `CaoExponentialChromaticHypothesis`. -/
@[simp, grind =]
theorem caoExponentialChromaticHypothesis_iff (q : ℕ) :
    CaoExponentialChromaticHypothesis q ↔
      ∃ (N₀ : ℕ) (ε : ℝ), 0 < ε ∧
        ∀ ℓ n : ℕ, 1 ≤ ℓ → n = q * ℓ → N₀ ≤ n → Even ((q - 1) * ℓ) →
          (1 + ε) ^ n ≤ ((balancedHadamardGraph q ℓ n).chromaticNumber.toNat : ℝ) :=
  Iff.rfl

/-- Conditional `O(log n)`-versus-`Θ(n)` bit-cost separation (`app:prior-regimes`) combining
`CaoExponentialChromaticHypothesis q`, the coordinate upper bound
`chromaticNumber_balancedHadamardGraph_le`, and the even-parity `χ*(Ω) = n` evaluation. -/
theorem classical_vs_entAssisted_bit_separation_of_cao {q : ℕ} (hq : 2 ≤ q) [NeZero q]
    (hcao : CaoExponentialChromaticHypothesis q) :
    ∃ N₀ : ℕ, ∃ ε : ℝ, 0 < ε ∧
      ∀ ℓ n : ℕ, 1 ≤ ℓ → n = q * ℓ → N₀ ≤ n → Even ((q - 1) * ℓ) →
        Nat.clog 2 (entAssistedChromaticNumber (balancedHadamardGraph q ℓ n)) = Nat.clog 2 n ∧
        (n : ℝ) * Real.logb 2 (1 + ε) ≤
          (Nat.clog 2 (balancedHadamardGraph q ℓ n).chromaticNumber.toNat : ℝ) ∧
        Nat.clog 2 (balancedHadamardGraph q ℓ n).chromaticNumber.toNat ≤
          Nat.clog 2 (q ^ (ℓ + 1)) ∧
        (Nat.clog 2 (balancedHadamardGraph q ℓ n).chromaticNumber.toNat : ℤ) ≤
          ⌈((n : ℝ) / (q : ℝ) + 1) * Real.logb 2 (q : ℝ)⌉ := by
  rcases hcao with ⟨N₀, ε, hε, hbound⟩
  refine ⟨N₀, ε, hε, fun ℓ n hℓ hn hN₀ hpar ↦ ?_⟩
  have hent := (entAssistedChromaticNumber_balancedHadamardGraph_of_even hq hℓ hn hpar).1
  have hbit :
      Nat.clog 2 (entAssistedChromaticNumber (balancedHadamardGraph q ℓ n)) = Nat.clog 2 n := by
    rw [hent]
  have hchi_le := (chromaticNumber_balancedHadamardGraph_le hq hℓ hn).2
  have hlow : (1 + ε) ^ n ≤ ((balancedHadamardGraph q ℓ n).chromaticNumber.toNat : ℝ) :=
    hbound ℓ n hℓ hn hN₀ hpar
  have hclog_pow :
      ((balancedHadamardGraph q ℓ n).chromaticNumber.toNat : ℝ) ≤
        (2 : ℝ) ^ (Nat.clog 2 (balancedHadamardGraph q ℓ n).chromaticNumber.toNat : ℝ) := by
    have hnat : (balancedHadamardGraph q ℓ n).chromaticNumber.toNat ≤
        2 ^ Nat.clog 2 (balancedHadamardGraph q ℓ n).chromaticNumber.toNat :=
      Nat.le_pow_clog one_lt_two _
    have hreal : ((balancedHadamardGraph q ℓ n).chromaticNumber.toNat : ℝ) ≤
        ((2 ^ Nat.clog 2 (balancedHadamardGraph q ℓ n).chromaticNumber.toNat : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rwa [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ)] at hreal
  have hpow_pos : (0 : ℝ) < (1 + ε) ^ n := pow_pos (by linarith) n
  have hlog :
      (n : ℝ) * Real.logb 2 (1 + ε) ≤
        (Nat.clog 2 (balancedHadamardGraph q ℓ n).chromaticNumber.toNat : ℝ) := by
    rw [← Real.logb_pow 2 (1 + ε) n]
    exact (Real.logb_le_iff_le_rpow one_lt_two hpow_pos).mpr (hlow.trans hclog_pow)
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv_eq : ((ℓ : ℝ) + 1) * Real.logb 2 (q : ℝ) =
      ((n : ℝ) / (q : ℝ) + 1) * Real.logb 2 (q : ℝ) := by
    rw [hn, Nat.cast_mul, mul_div_cancel_left₀ _ hq_ne]
  exact ⟨hbit, hlog, hchi_le.1, hdiv_eq ▸ hchi_le.2⟩

/-! ### 5. Generalized Hadamard Matrices, Cliques, and Coding Converses (`app:prior-regimes`) -/

/-- An `n × n` matrix `H` over `ZMod q` is a **generalized Hadamard matrix** of parameters
`(q, ℓ, n)` if the coordinatewise difference of any two distinct rows is a balanced shift with
multiplicity `ℓ`. -/
def IsGeneralizedHadamardMatrix (q ℓ n : ℕ) (H : Matrix (Fin n) (Fin n) (ZMod q)) : Prop :=
  ∀ i j : Fin n, i ≠ j → IsBalancedShift q ℓ n (fun k ↦ H i k - H j k)

/-- Definitional expansion of `IsGeneralizedHadamardMatrix`. -/
theorem isGeneralizedHadamardMatrix_def (q ℓ n : ℕ)
    (H : Matrix (Fin n) (Fin n) (ZMod q)) :
    IsGeneralizedHadamardMatrix q ℓ n H =
      (∀ i j : Fin n, i ≠ j → IsBalancedShift q ℓ n (fun k ↦ H i k - H j k)) :=
  rfl

/-- Logical characterization of `IsGeneralizedHadamardMatrix`. -/
@[simp, grind =]
theorem isGeneralizedHadamardMatrix_iff (q ℓ n : ℕ)
    (H : Matrix (Fin n) (Fin n) (ZMod q)) :
    IsGeneralizedHadamardMatrix q ℓ n H ↔
      ∀ i j : Fin n, i ≠ j → IsBalancedShift q ℓ n (fun k ↦ H i k - H j k) :=
  Iff.rfl

/-- Generalized Hadamard matrix to `n`-clique and coding converse (`app:prior-regimes`): if
`2 ≤ q`, `1 ≤ ℓ`, `n = q * ℓ`, and `H` is a `(q, ℓ, n)` generalized Hadamard matrix over
`ZMod q`, then the rows of `H` form an `n`-clique in `balancedHadamardGraph q ℓ n`, yielding
`n ≤ (balancedHadamardGraph q ℓ n).cliqueNum`, `(balancedHadamardGraph q ℓ n)ᶜ.lovaszTheta = n`,
and `entAssistedChromaticNumber (balancedHadamardGraph q ℓ n) = n`. -/
theorem cliqueNum_ge_of_isGeneralizedHadamardMatrix {q ℓ n : ℕ} (hq : 2 ≤ q) (hℓ : 1 ≤ ℓ)
    (hn : n = q * ℓ) [NeZero q] {H : Matrix (Fin n) (Fin n) (ZMod q)}
    (hH : IsGeneralizedHadamardMatrix q ℓ n H) :
    n ≤ (balancedHadamardGraph q ℓ n).cliqueNum ∧
      (n : ℝ) ≤ (balancedHadamardGraph q ℓ n)ᶜ.lovaszTheta ∧
      (balancedHadamardGraph q ℓ n)ᶜ.lovaszTheta = (n : ℝ) ∧
      entAssistedChromaticNumber (balancedHadamardGraph q ℓ n) = n := by
  have hrow_inj : Function.Injective (fun i : Fin n ↦ H i) := by
    intro i j hEq
    by_contra hne
    have hbal := hH i j hne
    have hzero : (fun k ↦ H i k - H j k) = 0 := by
      ext k
      simp [congrFun hEq k]
    rw [hzero] at hbal
    exact zero_not_isBalancedShift hq hℓ hbal
  let rows : Finset (Fin n → ZMod q) := Finset.univ.image fun i : Fin n ↦ H i
  have hrows_card : rows.card = n := by
    rw [Finset.card_image_of_injective _ hrow_inj, Finset.card_univ, Fintype.card_fin]
  have hrows_clique : (balancedHadamardGraph q ℓ n).IsClique (rows : Set (Fin n → ZMod q)) := by
    intro x hx y hy hxy
    simp only [rows, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
    rcases hx with ⟨i, rfl⟩
    rcases hy with ⟨j, rfl⟩
    have hij : i ≠ j := fun h ↦ hxy (congrArg H h)
    rw [balancedHadamardGraph_adj_iff hq hℓ]
    exact hH j i hij.symm
  have hcliq : n ≤ (balancedHadamardGraph q ℓ n).cliqueNum := by
    simpa [hrows_card] using hrows_clique.card_le_cliqueNum
  have htheta_ge : (n : ℝ) ≤ (balancedHadamardGraph q ℓ n)ᶜ.lovaszTheta := by
    have h1 : (n : ℝ) ≤ ((balancedHadamardGraph q ℓ n).cliqueNum : ℝ) := by
      exact_mod_cast hcliq
    exact h1.trans (SimpleGraph.cliqueNum_le_lovaszTheta_compl _)
  have htheta_le :
      (balancedHadamardGraph q ℓ n)ᶜ.lovaszTheta ≤
        (entAssistedChromaticNumber (balancedHadamardGraph q ℓ n) : ℝ) :=
    lovaszTheta_compl_le_entAssistedChromaticNumber _
  have hupp : entAssistedChromaticNumber (balancedHadamardGraph q ℓ n) ≤ n :=
    entAssistedChromaticNumber_balancedHadamardGraph_le hq hℓ hn
  have hge : n ≤ entAssistedChromaticNumber (balancedHadamardGraph q ℓ n) := by
    exact_mod_cast htheta_ge.trans htheta_le
  have hchi : entAssistedChromaticNumber (balancedHadamardGraph q ℓ n) = n :=
    le_antisymm hupp hge
  have htheta : (balancedHadamardGraph q ℓ n)ᶜ.lovaszTheta = (n : ℝ) := by
    have hchiR : (entAssistedChromaticNumber (balancedHadamardGraph q ℓ n) : ℝ) = (n : ℝ) := by
      exact_mod_cast hchi
    linarith
  exact ⟨hcliq, htheta_ge, htheta, hchi⟩

/-- Explicit `(3, 1, 3)` generalized Hadamard matrix `(i * j mod 3)` over `ZMod 3`. -/
def hadamardMat_3_1_3 : Matrix (Fin 3) (Fin 3) (ZMod 3) :=
  Matrix.of fun i j : Fin 3 ↦ ((i : ℕ) * (j : ℕ) : ZMod 3)

private lemma zmod3_mul_card_eq_one {a : ZMod 3} (ha : a ≠ 0) (r : ZMod 3) :
    #{y : ZMod 3 | a * y = r} = 1 := by
  revert a r ha
  decide

/-- Certification that `hadamardMat_3_1_3` is a `(3, 1, 3)` generalized Hadamard matrix. -/
theorem isGeneralizedHadamardMatrix_3_1_3 :
    IsGeneralizedHadamardMatrix 3 1 3 hadamardMat_3_1_3 := by
  intro i j hij c
  have ha : ((i : ℕ) : ZMod 3) - ((j : ℕ) : ZMod 3) ≠ 0 := by
    intro h0
    have hEq : ((i : ℕ) : ZMod 3) = ((j : ℕ) : ZMod 3) := sub_eq_zero.mp h0
    have hval := congrArg ZMod.val hEq
    rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] at hval
    exact hij (Fin.ext hval)
  rw [letterCount_def]
  have heq :
      #{k : Fin 3 | hadamardMat_3_1_3 i k - hadamardMat_3_1_3 j k = c} =
        #{y : ZMod 3 | (((i : ℕ) : ZMod 3) - ((j : ℕ) : ZMod 3)) * y = c} := by
    refine Finset.card_bij (fun k _ ↦ ((k : ℕ) : ZMod 3)) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter] at hk ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hk' := hk.2
      simp only [hadamardMat_3_1_3, Matrix.of_apply] at hk'
      linear_combination hk'
    · intro k₁ _ k₂ _ hEq
      have hval := congrArg ZMod.val hEq
      rw [ZMod.val_natCast_of_lt k₁.isLt, ZMod.val_natCast_of_lt k₂.isLt] at hval
      exact Fin.ext hval
    · intro y hy
      rw [Finset.mem_filter] at hy
      refine ⟨⟨y.val, y.val_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        ZMod.natCast_zmod_val y⟩
      simp only [hadamardMat_3_1_3, Matrix.of_apply]
      rw [ZMod.natCast_zmod_val]
      linear_combination hy.2
  rw [heq, zmod3_mul_card_eq_one ha c]

/-- Coding optimum at `(3, 1, 3)` certified by `hadamardMat_3_1_3`. -/
theorem entAssistedChromaticNumber_3_1_3 :
    (balancedHadamardGraph 3 1 3)ᶜ.lovaszTheta = 3 ∧
      entAssistedChromaticNumber (balancedHadamardGraph 3 1 3) = 3 := by
  have h := cliqueNum_ge_of_isGeneralizedHadamardMatrix (q := 3) (ℓ := 1) (n := 3)
    (by omega) (by omega) rfl isGeneralizedHadamardMatrix_3_1_3
  exact ⟨by simpa using h.2.2.1, h.2.2.2⟩

/-- Index equivalence `Fin 10 ≃ ZMod 5 ⊕ ZMod 5` splitting `(5, 2, 10)` into two `ZMod 5`
blocks. -/
def equivFinTenSumZMod5 : Fin 10 ≃ ZMod 5 ⊕ ZMod 5 :=
  finSumFinEquiv.symm.trans ((ZMod.finEquiv 5).toEquiv.sumCongr (ZMod.finEquiv 5).toEquiv)

/-- Two-block quadratic formula over `ZMod 5 ⊕ ZMod 5` for the `(5, 2, 10)` generalized Hadamard
matrix. -/
def block5210 (p q : ZMod 5 ⊕ ZMod 5) : ZMod 5 :=
  match p, q with
  | Sum.inl x, Sum.inl y => x * y + y ^ 2
  | Sum.inl x, Sum.inr y => x * y + 2 * y ^ 2 + 3 * x ^ 2
  | Sum.inr z, Sum.inl y => z * y
  | Sum.inr z, Sum.inr y => 2 * z * y + z ^ 2

/-- Explicit `(5, 2, 10)` generalized Hadamard matrix over `ZMod 5` via the 2-block quadratic
construction (`[efo, Remark 5.11]`). -/
def hadamardMat_5_2_10 : Matrix (Fin 10) (Fin 10) (ZMod 5) :=
  Matrix.of fun i j ↦ block5210 (equivFinTenSumZMod5 i) (equivFinTenSumZMod5 j)

private lemma zmod5_mul_card_eq_one {a : ZMod 5} (ha : a ≠ 0) (r : ZMod 5) :
    #{y : ZMod 5 | a * y = r} = 1 := by
  revert a r ha
  decide

private lemma zmod5_affine_card_eq_one {a : ZMod 5} (ha : a ≠ 0) (b c : ZMod 5) :
    #{y : ZMod 5 | a * y + b = c} = 1 := by
  have h : #{y : ZMod 5 | a * y + b = c} = #{y : ZMod 5 | a * y = c - b} := by
    congr 1
    ext y
    simp [eq_sub_iff_add_eq]
  rw [h, zmod5_mul_card_eq_one ha]

private lemma zmod5_cross_card_eq_two (r : ZMod 5) :
    #{y : ZMod 5 | y ^ 2 = r} + #{y : ZMod 5 | 2 * y ^ 2 = r} = 2 := by
  revert r
  decide

private lemma letterCount_comp_equivFinTenSumZMod5 (f : ZMod 5 ⊕ ZMod 5 → ZMod 5) (c : ZMod 5) :
    letterCount (fun k : Fin 10 ↦ f (equivFinTenSumZMod5 k)) c =
      #{y : ZMod 5 | f (Sum.inl y) = c} + #{y : ZMod 5 | f (Sum.inr y) = c} := by
  rw [letterCount_def, Finset.card_filter, Finset.card_filter, Finset.card_filter]
  have h1 : (∑ k : Fin 10, if f (equivFinTenSumZMod5 k) = c then 1 else 0) =
      ∑ p : ZMod 5 ⊕ ZMod 5, if f p = c then 1 else 0 :=
    Equiv.sum_comp equivFinTenSumZMod5 fun p ↦ if f p = c then 1 else 0
  rw [h1, Fintype.sum_sum_type]

private lemma cross_balanced_5_2_10 (x z : ZMod 5) :
    IsBalancedShift 5 2 10
      (fun k : Fin 10 ↦
        block5210 (Sum.inl x) (equivFinTenSumZMod5 k) -
          block5210 (Sum.inr z) (equivFinTenSumZMod5 k)) := by
  intro c
  rw [letterCount_comp_equivFinTenSumZMod5
    (fun p ↦ block5210 (Sum.inl x) p - block5210 (Sum.inr z) p)]
  have h5 : (5 : ZMod 5) = 0 := ZMod.natCast_self 5
  have hidL : ∀ y : ZMod 5,
      block5210 (Sum.inl x) (Sum.inl y) - block5210 (Sum.inr z) (Sum.inl y) =
        (y + 3 * (x - z)) ^ 2 + (x - z) ^ 2 := by
    intro y
    simp only [block5210]
    linear_combination -(y * (x - z) + 2 * (x - z) ^ 2) * h5
  have hidR : ∀ y : ZMod 5,
      block5210 (Sum.inl x) (Sum.inr y) - block5210 (Sum.inr z) (Sum.inr y) =
        2 * (y + 4 * x + 2 * z) ^ 2 + (x - z) ^ 2 := by
    intro y
    simp only [block5210]
    linear_combination -(3 * x * y + 2 * z * y + 6 * x ^ 2 + 6 * x * z + 2 * z ^ 2) * h5
  have hL :
      #{y : ZMod 5 |
          block5210 (Sum.inl x) (Sum.inl y) - block5210 (Sum.inr z) (Sum.inl y) = c} =
        #{y : ZMod 5 | y ^ 2 = c - (x - z) ^ 2} := by
    simp_rw [hidL, Finset.card_filter, ← eq_sub_iff_add_eq]
    exact Equiv.sum_comp (Equiv.addRight (3 * (x - z)))
      (fun u : ZMod 5 ↦ if u ^ 2 = c - (x - z) ^ 2 then 1 else 0)
  have hR :
      #{y : ZMod 5 |
          block5210 (Sum.inl x) (Sum.inr y) - block5210 (Sum.inr z) (Sum.inr y) = c} =
        #{y : ZMod 5 | 2 * y ^ 2 = c - (x - z) ^ 2} := by
    simp_rw [hidR, Finset.card_filter, add_assoc, ← eq_sub_iff_add_eq]
    exact Equiv.sum_comp (Equiv.addRight (4 * x + 2 * z))
      (fun v : ZMod 5 ↦ if 2 * v ^ 2 = c - (x - z) ^ 2 then 1 else 0)
  rw [hL, hR, zmod5_cross_card_eq_two]

/-- Certification that `hadamardMat_5_2_10` is a `(5, 2, 10)` generalized Hadamard matrix. -/
theorem isGeneralizedHadamardMatrix_5_2_10 :
    IsGeneralizedHadamardMatrix 5 2 10 hadamardMat_5_2_10 := by
  intro i j hij
  have hpq : equivFinTenSumZMod5 i ≠ equivFinTenSumZMod5 j :=
    fun h ↦ hij (equivFinTenSumZMod5.injective h)
  change IsBalancedShift 5 2 10
    (fun k ↦ block5210 (equivFinTenSumZMod5 i) (equivFinTenSumZMod5 k) -
      block5210 (equivFinTenSumZMod5 j) (equivFinTenSumZMod5 k))
  rcases hpi : equivFinTenSumZMod5 i with x | z <;>
    rcases hqj : equivFinTenSumZMod5 j with x' | z'
  · have hxx' : x ≠ x' := fun h ↦ hpq (by rw [hpi, hqj, h])
    have hd : x - x' ≠ 0 := sub_ne_zero.mpr hxx'
    intro c
    rw [letterCount_comp_equivFinTenSumZMod5
      (fun p ↦ block5210 (Sum.inl x) p - block5210 (Sum.inl x') p)]
    have hL :
        #{y : ZMod 5 |
            block5210 (Sum.inl x) (Sum.inl y) - block5210 (Sum.inl x') (Sum.inl y) = c} = 1 := by
      have hid : ∀ y : ZMod 5,
          block5210 (Sum.inl x) (Sum.inl y) - block5210 (Sum.inl x') (Sum.inl y) =
            (x - x') * y + 0 := fun y ↦ by simp only [block5210]; ring
      simp_rw [hid]
      exact zmod5_affine_card_eq_one hd 0 c
    have hR :
        #{y : ZMod 5 |
            block5210 (Sum.inl x) (Sum.inr y) - block5210 (Sum.inl x') (Sum.inr y) = c} = 1 := by
      have hid : ∀ y : ZMod 5,
          block5210 (Sum.inl x) (Sum.inr y) - block5210 (Sum.inl x') (Sum.inr y) =
            (x - x') * y + (3 * x ^ 2 - 3 * x' ^ 2) := fun y ↦ by
        simp only [block5210]; ring
      simp_rw [hid]
      exact zmod5_affine_card_eq_one hd _ c
    rw [hL, hR]
  · exact cross_balanced_5_2_10 x z'
  · rw [show (fun k : Fin 10 ↦
        block5210 (Sum.inr z) (equivFinTenSumZMod5 k) -
          block5210 (Sum.inl x') (equivFinTenSumZMod5 k)) =
        -(fun k : Fin 10 ↦
          block5210 (Sum.inl x') (equivFinTenSumZMod5 k) -
            block5210 (Sum.inr z) (equivFinTenSumZMod5 k)) by ext k; simp [neg_sub],
      isBalancedShift_neg_iff]
    exact cross_balanced_5_2_10 x' z
  · have hzz' : z ≠ z' := fun h ↦ hpq (by rw [hpi, hqj, h])
    have hd : z - z' ≠ 0 := sub_ne_zero.mpr hzz'
    have h2 : (2 : ZMod 5) ≠ 0 := by decide
    have h2d : 2 * (z - z') ≠ 0 := by
      intro h0
      have h3 : (3 : ZMod 5) * (2 * (z - z')) = 0 := by rw [h0, mul_zero]
      have h6 : (3 : ZMod 5) * 2 = 1 := by decide
      rw [← mul_assoc, h6, one_mul] at h3
      exact hd h3
    intro c
    rw [letterCount_comp_equivFinTenSumZMod5
      (fun p ↦ block5210 (Sum.inr z) p - block5210 (Sum.inr z') p)]
    have hL :
        #{y : ZMod 5 |
            block5210 (Sum.inr z) (Sum.inl y) - block5210 (Sum.inr z') (Sum.inl y) = c} = 1 := by
      have hid : ∀ y : ZMod 5,
          block5210 (Sum.inr z) (Sum.inl y) - block5210 (Sum.inr z') (Sum.inl y) =
            (z - z') * y + 0 := fun y ↦ by simp only [block5210]; ring
      simp_rw [hid]
      exact zmod5_affine_card_eq_one hd 0 c
    have hR :
        #{y : ZMod 5 |
            block5210 (Sum.inr z) (Sum.inr y) - block5210 (Sum.inr z') (Sum.inr y) = c} = 1 := by
      have hid : ∀ y : ZMod 5,
          block5210 (Sum.inr z) (Sum.inr y) - block5210 (Sum.inr z') (Sum.inr y) =
            2 * (z - z') * y + (z ^ 2 - z' ^ 2) := fun y ↦ by simp only [block5210]; ring
      simp_rw [hid]
      exact zmod5_affine_card_eq_one h2d _ c
    rw [hL, hR]

/-- Coding optimum at `(5, 2, 10)` certified by `hadamardMat_5_2_10` (`[efo, Remark 5.11]`). -/
theorem entAssistedChromaticNumber_5_2_10 :
    (balancedHadamardGraph 5 2 10)ᶜ.lovaszTheta = 10 ∧
      entAssistedChromaticNumber (balancedHadamardGraph 5 2 10) = 10 := by
  have h := cliqueNum_ge_of_isGeneralizedHadamardMatrix (q := 5) (ℓ := 2) (n := 10)
    (by omega) (by omega) rfl isGeneralizedHadamardMatrix_5_2_10
  exact ⟨by simpa using h.2.2.1, h.2.2.2⟩

end Papers.arxiv_2609_15757
