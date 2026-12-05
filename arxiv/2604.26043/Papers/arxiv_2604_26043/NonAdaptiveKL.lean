module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Goldar, Zhen Qin, Zhihui Zhu,
   Zhe-Xuan Gong, Michael B. Wakin, "An Exponential Advantage for Adaptive Tomography of
   Structured States under Pauli Basis Measurements", arXiv:2604.26043,
   https://arxiv.org/abs/2604.26043. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Kernel.Defs
public import Papers.arxiv_2604_26043.Defs

import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2604_26043.PrefixFamily
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Prefix Cylinders, Hard Pair, and KL Contraction (`arXiv:2604.26043`, Lemmas 4–8)

This module formalizes the structural and information-theoretic lemmas of Section 5
(`sec:nonadaptive_lower`) of Goldar, Qin, Zhu, Gong, and Wakin (`arXiv:2604.26043`):
Lemmas 4, 5, 6, 7 (repaired), and 8.

## Main definitions

* `PrefixString`, `extendPrefix`, `prefixOf`, `prefixCylinder`: length-`(n - 1)` prefixes
  $\mathcal{U}_{n-1} = \{X, Y, Z\}^{n-1}$ and prefix cylinders
  $\mathcal{B}_u = \{(u, X), (u, Y), (u, Z)\}$.
* `hardBasis0`, `hardBasis1`, `hardBasisZ`, `prefixOnlyState`: the hard pair
  $b^{(0)} = (u^\star, X)$, $b^{(1)} = (u^\star, Y)$, $(u^\star, Z)$, and the common prefix
  operator $\rho_{\mathrm{pref}}$.
* `bernoulliMeasure`: Bernoulli probability measure on `Bool`.

## Main results

* `lem_rare_cylinder_partition`, `lem_rare_cylinder` (Lemma 4, `lem:rare_cylinder`):
  $\{\mathcal{B}_u\}$ partitions $\mathcal{B}$, and every non-adaptive protocol has a rare prefix
  $u^\star$ with $\mu(\mathcal{B}_{u^\star}) \le 3^{-(n-1)}$.
* `lem_hard_pair_prefix` (Lemma 5, `lem:hard_pair_prefix`): prefix cancellation and exact trace
  distance $\frac{1}{2}\|\rho^{(0)} - \rho^{(1)}\|_1 = |\alpha| / \sqrt{2}$.
* `lem_outside_cylinder_coincide` (Lemma 6, `lem:outside_cylinder_coincide`): outside
  $\mathcal{B}_{u^\star}$ and at $(u^\star, Z)$, the one-shot Born-rule laws coincide and have
  zero KL divergence.
* `lem_testing_KL_lower_dp`, `lem_testing_KL_lower` (Lemma 8, `lem:testing_KL_lower`):
  data-processing lower bound to Bernoulli KL and explicit bound
  $D_{\mathrm{KL}}(P \| Q) \ge \frac{1}{4}\log(1/\eta)$ for $\eta \in (0, 1/4]$.
* `klDiv_nonAdaptive_transcript`, `oneShot_klDiv_hard_le`, `lem_kl_contract_nonad`
  (Lemma 7, `lem:kl_contract_nonad`, repaired with $|\alpha| \le \delta / 2$ and explicit
  $\delta$-dependence $C(\delta) = 2 / \delta$): exact transcript KL chain rule and contraction
  bound.
-/

public section

namespace Papers.arxiv_2604_26043

open Matrix Finset Cslib.Quantum MeasureTheory InformationTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal MatrixOrder ComplexOrder

/-! ### Lemma 4: Prefix cylinders and pigeonhole rare prefix (`lem:rare_cylinder`) -/

/-- Prefix strings $\mathcal{U}_{n-1} = \{X, Y, Z\}^{n-1}$ of length `n - 1`. -/
abbrev PrefixString (n : ℕ) : Type := Fin (n - 1) → PauliAxis

/-- Extend a length-`(n - 1)` prefix `u` by a final Pauli symbol `a` to form `(u, a) ∈ B`. -/
def extendPrefix {n : ℕ} (u : PrefixString n) (a : PauliAxis) : BasisString n :=
  fun i => if h : i.1 < n - 1 then u ⟨i.1, h⟩ else a

/-- Extract the length-`(n - 1)` prefix of a basis string `b`. -/
def prefixOf {n : ℕ} (b : BasisString n) : PrefixString n :=
  fun i => b ⟨i.1, by omega⟩

/-- The prefix cylinder $\mathcal{B}_u = \{(u, X), (u, Y), (u, Z)\}$. -/
def prefixCylinder {n : ℕ} (u : PrefixString n) : Finset (BasisString n) :=
  Finset.univ.image (extendPrefix u)

/-- Extension followed by prefix extraction recovers `u`. -/
@[simp] theorem prefixOf_extendPrefix {n : ℕ} (u : PrefixString n) (a : PauliAxis) :
    prefixOf (extendPrefix u a) = u := by
  funext i
  simp [prefixOf, extendPrefix, i.2]

/-- The final coordinate of `extendPrefix u a` is `a`. -/
theorem extendPrefix_last {n : ℕ} (hn : 1 ≤ n) (u : PrefixString n) (a : PauliAxis) :
    extendPrefix u a ⟨n - 1, by omega⟩ = a := by
  simp [extendPrefix]

/-- Extending by a prefix and its final coordinate recovers the basis string. -/
theorem extendPrefix_prefixOf_last {n : ℕ} (hn : 1 ≤ n) (b : BasisString n) :
    extendPrefix (prefixOf b) (b ⟨n - 1, by omega⟩) = b := by
  funext i
  unfold extendPrefix prefixOf
  split_ifs with hi
  · rfl
  · congr 1
    exact Fin.ext (by dsimp only; omega)

/-- `extendPrefix u` is injective in the final Pauli symbol when `1 ≤ n`. -/
theorem extendPrefix_injective {n : ℕ} (hn : 1 ≤ n) (u : PrefixString n) :
    Function.Injective (extendPrefix u) := by
  intro a₁ a₂ h
  have hlast := congrFun h ⟨n - 1, by omega⟩
  simpa [extendPrefix] using hlast

/-- Membership in `prefixCylinder u` is characterized by having prefix `u`. -/
theorem mem_prefixCylinder_iff {n : ℕ} (hn : 1 ≤ n) (u : PrefixString n) (b : BasisString n) :
    b ∈ prefixCylinder u ↔ prefixOf b = u := by
  unfold prefixCylinder
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, -, rfl⟩
    exact prefixOf_extendPrefix u a
  · intro h
    refine ⟨b ⟨n - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    rw [← h]
    exact extendPrefix_prefixOf_last hn b

/-- **Lemma 4, part 1** (`lem:rare_cylinder`, `main.tex:900-910`):
the cylinders $\{\mathcal{B}_u : u \in \mathcal{U}_{n-1}\}$ form a partition of $\mathcal{B}$. -/
theorem lem_rare_cylinder_partition {n : ℕ} (hn : 1 ≤ n) :
    (∀ u v : PrefixString n, u ≠ v → Disjoint (prefixCylinder u) (prefixCylinder v)) ∧
    Finset.univ.biUnion (prefixCylinder (n := n)) = (Finset.univ : Finset (BasisString n)) := by
  constructor
  · intro u v huv
    rw [Finset.disjoint_left]
    intro b hbu hbv
    rw [mem_prefixCylinder_iff hn] at hbu hbv
    exact huv (hbu.symm.trans hbv)
  · ext b
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_prefixCylinder_iff hn, iff_true]
    exact ⟨prefixOf b, rfl⟩

/-- **Lemma 4, part 2** (`lem:rare_cylinder`, `eq:rare_cylinder`, `main.tex:910-915`):
for every `M ≥ 1` and every non-adaptive protocol, there exists a prefix
$u^\star \in \mathcal{U}_{n-1}$ whose cylinder receives expected allocation
$\mu(\mathcal{B}_{u^\star}) \le 3^{-(n-1)}$. -/
theorem lem_rare_cylinder {n M : ℕ} {Result : Type*} (hn : 1 ≤ n) (hM : 1 ≤ M)
    (P : NonAdaptiveProtocol n M Result) :
    ∃ ustar : PrefixString n,
      (∑ b ∈ prefixCylinder ustar, P.allocation b) ≤ (3 : ℝ)⁻¹ ^ (n - 1) := by
  have hpart := lem_rare_cylinder_partition hn
  have hsum_all :
      (∑ u : PrefixString n, ∑ b ∈ prefixCylinder u, P.allocation b) = 1 := by
    rw [← Finset.sum_biUnion (fun u _ v _ huv => hpart.1 u v huv), hpart.2]
    exact P.sum_allocation hM
  by_contra hnot
  push Not at hnot
  have hcard : (Fintype.card (PrefixString n) : ℝ) = (3 : ℝ) ^ (n - 1) := by
    simp
  have hne_univ : (Finset.univ : Finset (PrefixString n)).Nonempty :=
    ⟨fun _ => .X, Finset.mem_univ _⟩
  have hgt :
      (∑ _u : PrefixString n, ((3 : ℝ)⁻¹ ^ (n - 1))) <
        ∑ u : PrefixString n, ∑ b ∈ prefixCylinder u, P.allocation b :=
    Finset.sum_lt_sum_of_nonempty hne_univ (fun u _ => hnot u)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, inv_pow,
    mul_inv_cancel₀ (by positivity : (3 : ℝ) ^ (n - 1) ≠ 0), hsum_all] at hgt
  exact lt_irrefl 1 hgt

/-! ### Lemma 5: Hard pair with prefix cancellation (`lem:hard_pair_prefix`) -/

/-- First hard basis string $b^{(0)} = (u, X)$. -/
def hardBasis0 {n : ℕ} (u : PrefixString n) : BasisString n :=
  extendPrefix u .X

/-- Second hard basis string $b^{(1)} = (u, Y)$. -/
def hardBasis1 {n : ℕ} (u : PrefixString n) : BasisString n :=
  extendPrefix u .Y

/-- Third cylinder basis string $(u, Z)$. -/
def hardBasisZ {n : ℕ} (u : PrefixString n) : BasisString n :=
  extendPrefix u .Z

/-- Definitional characterization of `hardBasis0`. -/
theorem hardBasis0_eq {n : ℕ} (u : PrefixString n) :
    hardBasis0 u = extendPrefix u .X := by
  rfl

/-- Definitional characterization of `hardBasis1`. -/
theorem hardBasis1_eq {n : ℕ} (u : PrefixString n) :
    hardBasis1 u = extendPrefix u .Y := by
  rfl

/-- Definitional characterization of `hardBasisZ`. -/
theorem hardBasisZ_eq {n : ℕ} (u : PrefixString n) :
    hardBasisZ u = extendPrefix u .Z := by
  rfl

/-- The two hard basis strings `hardBasis0 u` and `hardBasis1 u` are distinct whenever `1 ≤ n`. -/
theorem hardBasis0_ne_hardBasis1 {n : ℕ} (hn : 1 ≤ n) (u : PrefixString n) :
    hardBasis0 u ≠ hardBasis1 u := fun h =>
  nomatch extendPrefix_injective hn u h

/-- Every element of `prefixCylinder u` other than `hardBasis0 u` and `hardBasis1 u` equals
`hardBasisZ u`. -/
theorem eq_hardBasisZ_of_mem_prefixCylinder {n : ℕ} (hn : 1 ≤ n) (u : PrefixString n)
    {b : BasisString n} (hmem : b ∈ prefixCylinder u)
    (h0 : b ≠ hardBasis0 u) (h1 : b ≠ hardBasis1 u) :
    b = hardBasisZ u := by
  have hpref := (mem_prefixCylinder_iff hn u b).mp hmem
  have hlast : b ⟨n - 1, by omega⟩ = .Z := by
    cases h : b ⟨n - 1, by omega⟩
    · exfalso
      apply h0
      rw [← extendPrefix_prefixOf_last hn b, hpref, h, hardBasis0_eq]
    · exfalso
      apply h1
      rw [← extendPrefix_prefixOf_last hn b, hpref, h, hardBasis1_eq]
    · rfl
  rw [← extendPrefix_prefixOf_last hn b, hpref, hlast, hardBasisZ_eq]

/-- Common prefix-only operator $\rho_{\mathrm{pref}} = \frac{1}{D}(I + \sum_{k=1}^{n-1} \beta_k
P_{u}^{(k)})$ (`eq:rho_pref_def`, `main.tex:989-996`). -/
noncomputable def prefixOnlyState {n : ℕ} (β : Fin (n - 1) → ℝ)
    (u : PrefixString n) : QubitMatrix n :=
  (((2 ^ n : ℕ) : ℂ)⁻¹) •
    ((1 : QubitMatrix n) +
      ∑ k : Fin (n - 1), (β k : ℂ) • prefixPauli (extendPrefix u .X) (k.1 + 1))

/-- Decomposition $\rho_{(u, a)} = \rho_{\mathrm{pref}} + \frac{\alpha}{D} P_{(u, a)}^{(n)}$
(`eq:rho_pref_plus_full`, `main.tex:999-1005`). -/
theorem prefixState_extendPrefix_eq {n : ℕ} (α : ℝ) (β : Fin (n - 1) → ℝ)
    (u : PrefixString n) (a : PauliAxis) :
    prefixState α β (extendPrefix u a) =
      prefixOnlyState β u +
        (((2 ^ n : ℕ) : ℂ)⁻¹ * (α : ℂ)) • prefixPauli (extendPrefix u a) n := by
  rw [prefixState_eq_smul, prefixOnlyState]
  have hsum :
      (∑ k : Fin (n - 1), (β k : ℂ) • prefixPauli (extendPrefix u a) (k.1 + 1)) =
        ∑ k : Fin (n - 1), (β k : ℂ) • prefixPauli (extendPrefix u .X) (k.1 + 1) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    refine prefixPauli_eq_of_agree fun i hi => ?_
    have hlt : i.1 < n - 1 := by omega
    simp [extendPrefix, hlt]
  rw [hsum]
  exact (smul_add _ _ _).trans (by rw [smul_smul])

/-- **Lemma 5** (`lem:hard_pair_prefix`, `main.tex:927-950`):
prefix cancellation $\rho^{(0)} - \rho^{(1)} = \frac{\alpha}{D}(P_{b^{(0)}}^{(n)} -
P_{b^{(1)}}^{(n)})$ and exact trace distance $\frac{1}{2}\|\rho^{(0)} - \rho^{(1)}\|_1 =
\frac{|\alpha|}{\sqrt{2}}$. -/
theorem lem_hard_pair_prefix {n : ℕ} (hn : 1 ≤ n) (α : ℝ) (β : Fin (n - 1) → ℝ)
    (u : PrefixString n) :
    prefixState α β (hardBasis0 u) - prefixState α β (hardBasis1 u) =
      (((2 ^ n : ℕ) : ℂ)⁻¹ * (α : ℂ)) •
        (prefixPauli (hardBasis0 u) n - prefixPauli (hardBasis1 u) n) ∧
    traceDistance (prefixState α β (hardBasis0 u)) (prefixState α β (hardBasis1 u)) =
      |α| / Real.sqrt 2 := by
  have hdiff :
      prefixState α β (hardBasis0 u) - prefixState α β (hardBasis1 u) =
        (((2 ^ n : ℕ) : ℂ)⁻¹ * (α : ℂ)) •
          (prefixPauli (hardBasis0 u) n - prefixPauli (hardBasis1 u) n) := by
    rw [hardBasis0, hardBasis1, prefixState_extendPrefix_eq, prefixState_extendPrefix_eq,
      add_sub_add_left_eq_sub, ← smul_sub]
  refine ⟨hdiff, ?_⟩
  let P0 : QubitMatrix n := prefixPauli (hardBasis0 u) n
  let P1 : QubitMatrix n := prefixPauli (hardBasis1 u) n
  let H : QubitMatrix n := P0 - P1
  have hanticomm : P0 * P1 = -(P1 * P0) := by
    dsimp only [P0, P1]
    rw [prefixPauli_eq_tensorProd, prefixPauli_eq_tensorProd, tensorProd_mul, tensorProd_mul]
    ext x y
    simp only [tensorProd_apply, Matrix.neg_apply]
    have hsplit : ∀ f : Fin n → ℂ,
        (∏ i : Fin n, f i) =
          f ⟨n - 1, by omega⟩ * ∏ i ∈ Finset.univ.erase ⟨n - 1, by omega⟩, f i := fun f =>
      (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ _)).symm
    rw [hsplit, hsplit, ← neg_mul]
    congr 1
    · have hlt : n - 1 < n := by omega
      simp only [hlt, ↓reduceIte, hardBasis0, hardBasis1, extendPrefix_last hn,
        pauliMatrix_X, pauliMatrix_Y]
      rw [pauliX_mul_pauliY, Matrix.neg_apply]
    · refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ ⟨n - 1, by omega⟩ := (Finset.mem_erase.mp hi).1
      have hilt : i.1 < n - 1 := by
        have hval : i.1 ≠ n - 1 := fun h => hne (Fin.ext h)
        omega
      simp only [i.2, ↓reduceIte, hardBasis0, hardBasis1, extendPrefix, hilt, ↓reduceDIte]
  have hH_herm : H.IsHermitian :=
    (prefixPauli_isHermitian _ _).sub (prefixPauli_isHermitian _ _)
  have hH_sq : Hᴴ * H = (2 : ℂ) • (1 : QubitMatrix n) := by
    rw [hH_herm.eq]
    dsimp only [H]
    rw [sub_mul, mul_sub, mul_sub, prefixPauli_mul_self, prefixPauli_mul_self, hanticomm]
    ext x y
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hsqrt : CFC.sqrt (Hᴴ * H) = ((Real.sqrt 2 : ℝ) : ℂ) • (1 : QubitMatrix n) := by
    rw [hH_sq]
    have hpos : (0 : QubitMatrix n) ≤ ((Real.sqrt 2 : ℝ) : ℂ) • (1 : QubitMatrix n) := by
      have hEq : ((Real.sqrt 2 : ℝ) : ℂ) • (1 : QubitMatrix n) =
          (Real.sqrt 2 : ℝ) • (1 : QubitMatrix n) := by
        ext x y
        simp [Complex.real_smul]
      rw [hEq]
      exact (Matrix.PosSemidef.one.smul (Real.sqrt_nonneg 2)).nonneg
    have hsq_eq :
        (((Real.sqrt 2 : ℝ) : ℂ) • (1 : QubitMatrix n)) *
          (((Real.sqrt 2 : ℝ) : ℂ) • (1 : QubitMatrix n)) = (2 : ℂ) • (1 : QubitMatrix n) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_cast
    exact CFC.sqrt_unique hsq_eq hpos
  have hnormH : H.traceNorm = Real.sqrt 2 * (2 ^ n : ℝ) := by
    unfold Matrix.traceNorm
    rw [hsqrt, Matrix.trace_smul, Matrix.trace_one]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, smul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
    have hre : (((Real.sqrt 2 : ℝ) : ℂ) * ((2 : ℂ) ^ n)).re = Real.sqrt 2 * (2 ^ n : ℝ) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact hre
  unfold traceDistance
  rw [hdiff, Matrix.traceNorm_smul, norm_mul, norm_inv, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs]
  change (((2 ^ n : ℕ) : ℝ)⁻¹ * |α|) * H.traceNorm / 2 = |α| / Real.sqrt 2
  rw [hnormH]
  have hDne : (2 ^ n : ℝ) ≠ 0 := by positivity
  have hsne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  push_cast
  field_simp [hDne, hsne]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-! ### Lemma 6: Outside the selected prefix cylinder, one-shot laws coincide -/

/-- Trace of a product measurement projector against a full Pauli string: equals $S_n(o)$ when
the bases match and `0` whenever $b \neq b'$. -/
theorem trace_productProj_mul_prefixPauli_full {n : ℕ} (b b' : BasisString n) (o : Outcome n) :
    (productProj b o * prefixPauli b' n).trace =
      if b = b' then (prefixStat n o : ℂ) else 0 := by
  rw [productProj_eq_tensorProd, prefixPauli_eq_tensorProd, tensorProd_mul, trace_tensorProd]
  split_ifs with hbb'
  · subst hbb'
    rw [prefixStat_eq_prod, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [i.2, trace_localProj_mul_pauliMatrix]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hbb'
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [i.2, trace_localProj_mul_pauliMatrix, hi]

/-- Trace of a product measurement projector against an intermediate prefix Pauli string
$P_{b'}^{(k)}$ ($k \le n$): equals $S_k(o)$ when `b` and `b'` agree on `< k` and `0` otherwise. -/
theorem trace_productProj_mul_prefixPauli {n : ℕ} (b b' : BasisString n) {k : ℕ}
    (o : Outcome n) :
    (productProj b o * prefixPauli b' k).trace =
      if ∀ i : Fin n, i.1 < k → b i = b' i then (prefixStat k o : ℂ) else 0 := by
  rw [productProj_eq_tensorProd, prefixPauli_eq_tensorProd, tensorProd_mul, trace_tensorProd]
  split_ifs with hagree
  · rw [prefixStat_eq_prod, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs with hik
    · rw [trace_localProj_mul_pauliMatrix, ite_eq_left (hagree i hik)]
    · rw [Matrix.mul_one, trace_localProj]
      simp
  · push Not at hagree
    obtain ⟨i, hik, hne⟩ := hagree
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hik, trace_localProj_mul_pauliMatrix, hne]

/-- Exact Born-rule probability of outcome `o` under measurement basis `b` on `ρ_{(u, a)}`. -/
theorem bornProb_prefixState_extendPrefix {n : ℕ} (α : ℝ) (β : Fin (n - 1) → ℝ)
    (u : PrefixString n) (a : PauliAxis) (b : BasisString n) (o : Outcome n) :
    bornProb b (prefixState α β (extendPrefix u a)) o =
      bornProb b (prefixOnlyState β u) o +
        if b = extendPrefix u a then α / (2 ^ n : ℝ) * prefixStat n o else 0 := by
  rw [bornProb_eq_re_trace, bornProb_eq_re_trace, prefixState_extendPrefix_eq,
    Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.mul_smul, Matrix.trace_smul,
    trace_productProj_mul_prefixPauli_full]
  congr 1
  split_ifs
  · simp only [smul_eq_mul]
    rw [show (((2 ^ n : ℕ) : ℂ)⁻¹ * (α : ℂ) * (prefixStat n o : ℂ)) =
        (((2 ^ n : ℝ)⁻¹ * α * prefixStat n o : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    ring
  · simp

/-- Exact formula for $p(o \mid b, \rho_{\mathrm{pref}})$ when $b \in \mathcal{B}_u$:
$p(o \mid b, \rho_{\mathrm{pref}}) = 2^{-n}(1 + \sum_{k=1}^{n-1} \beta_k S_k(o))$. -/
theorem bornProb_prefixOnlyState_of_mem_cylinder {n : ℕ} (β : Fin (n - 1) → ℝ)
    (u : PrefixString n) (a : PauliAxis) (o : Outcome n) :
    bornProb (extendPrefix u a) (prefixOnlyState β u) o =
      (2 ^ n : ℝ)⁻¹ * (1 + ∑ k : Fin (n - 1), β k * prefixStat (k.1 + 1) o) := by
  rw [bornProb_eq_re_trace, prefixOnlyState, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.mul_add, Matrix.trace_add, Matrix.mul_one, Matrix.mul_sum, Matrix.trace_sum]
  have hproj : (productProj (extendPrefix u a) o).trace = 1 := by
    rw [productProj_eq_tensorProd, trace_tensorProd]
    simp
  have hterm : ∀ k : Fin (n - 1),
      (productProj (extendPrefix u a) o *
        ((β k : ℂ) • prefixPauli (extendPrefix u .X) (k.1 + 1))).trace =
      ((β k * prefixStat (k.1 + 1) o : ℝ) : ℂ) := by
    intro k
    rw [Matrix.mul_smul, Matrix.trace_smul,
      trace_productProj_mul_prefixPauli]
    have hagree : ∀ i : Fin n, i.1 < k.1 + 1 →
        extendPrefix u a i = extendPrefix u .X i := by
      intro i hi
      have hlt : i.1 < n - 1 := by omega
      simp [extendPrefix, hlt]
    rw [ite_eq_left hagree]
    simp [smul_eq_mul]
  simp_rw [hproj, hterm]
  rw [smul_eq_mul, show (((2 ^ n : ℕ) : ℂ)⁻¹ *
      (1 + ∑ k : Fin (n - 1), ((β k * prefixStat (k.1 + 1) o : ℝ) : ℂ))) =
      (((2 ^ n : ℝ)⁻¹ * (1 + ∑ k : Fin (n - 1), β k * prefixStat (k.1 + 1) o) : ℝ) : ℂ) by
        push_cast; rfl, Complex.ofReal_re]

/-- If $\sum_{k=1}^{n-1} |\beta_k| \le 1 - \delta$, then $p(o \mid b, \rho_{\mathrm{pref}})
\ge \delta \cdot 2^{-n}$ for every $b \in \mathcal{B}_u$ and every outcome $o$. -/
theorem baseline_lower_bound_of_sum_abs_beta {n : ℕ}
    {β : Fin (n - 1) → ℝ} {δ : ℝ} (hsum : ∑ k : Fin (n - 1), |β k| ≤ 1 - δ)
    (u : PrefixString n) (a : PauliAxis) (o : Outcome n) :
    δ * (2 ^ n : ℝ)⁻¹ ≤ bornProb (extendPrefix u a) (prefixOnlyState β u) o := by
  rw [bornProb_prefixOnlyState_of_mem_cylinder]
  have htri : |∑ k : Fin (n - 1), β k * prefixStat (k.1 + 1) o| ≤ 1 - δ := by
    calc
      |∑ k : Fin (n - 1), β k * prefixStat (k.1 + 1) o|
          ≤ ∑ k : Fin (n - 1), |β k * prefixStat (k.1 + 1) o| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin (n - 1), |β k| := by simp [abs_mul]
      _ ≤ 1 - δ := hsum
  have hlow : -(1 - δ) ≤ ∑ k : Fin (n - 1), β k * prefixStat (k.1 + 1) o := (abs_le.mp htri).1
  have h1 : δ ≤ 1 + ∑ k : Fin (n - 1), β k * prefixStat (k.1 + 1) o := by linarith
  have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (2 ^ n : ℝ)⁻¹)
  linarith

/-- **Lemma 6** (`lem:outside_cylinder_coincide`, `eq:outside_cylinder_zero_KL`,
`main.tex:1008-1020`):
for any basis $b \notin \mathcal{B}_{u^\star}$ (and also for $b = (u^\star, Z)$), the one-shot
Born-rule distributions under $\rho^{(0)}$ and $\rho^{(1)}$ coincide, and their KL divergence
is `0`. -/
theorem lem_outside_cylinder_coincide {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} {β : Fin (n - 1) → ℝ} (hphys : IsPhysicalFamily α β)
    (u : PrefixString n) (b : BasisString n)
    (hb : b ∉ prefixCylinder u ∨ b = hardBasisZ u) :
    bornPMF b (prefixState α β (hardBasis0 u)) (hphys.isDensityMatrix _) =
      bornPMF b (prefixState α β (hardBasis1 u)) (hphys.isDensityMatrix _) ∧
    klDiv (bornPMF b (prefixState α β (hardBasis0 u)) (hphys.isDensityMatrix _)).toMeasure
      (bornPMF b (prefixState α β (hardBasis1 u)) (hphys.isDensityMatrix _)).toMeasure = 0 := by
  have hne0 : b ≠ hardBasis0 u := by
    rcases hb with hout | rfl
    · intro heq
      apply hout
      rw [heq, mem_prefixCylinder_iff hn]
      exact prefixOf_extendPrefix u .X
    · intro heq
      exact nomatch extendPrefix_injective hn u heq
  have hne1 : b ≠ hardBasis1 u := by
    rcases hb with hout | rfl
    · intro heq
      apply hout
      rw [heq, mem_prefixCylinder_iff hn]
      exact prefixOf_extendPrefix u .Y
    · intro heq
      exact nomatch extendPrefix_injective hn u heq
  have hpmf :
      bornPMF b (prefixState α β (hardBasis0 u)) (hphys.isDensityMatrix _) =
        bornPMF b (prefixState α β (hardBasis1 u)) (hphys.isDensityMatrix _) := by
    ext o
    rw [bornPMF_apply, bornPMF_apply, hardBasis0, hardBasis1,
      bornProb_prefixState_extendPrefix, bornProb_prefixState_extendPrefix]
    have h0 : b ≠ extendPrefix u .X := hne0
    have h1 : b ≠ extendPrefix u .Y := hne1
    simp [h0, h1]
  refine ⟨hpmf, ?_⟩
  rw [hpmf]
  exact klDiv_self _

/-! ### Binary KL bounds and elementary real inequalities -/

/-- Lower bound $\frac{\alpha^2}{2} \le \mathrm{kl}(\alpha)$ for all $|\alpha| \le 1$. -/
theorem half_sq_le_binaryKL {α : ℝ} (hα : |α| ≤ 1) :
    α ^ 2 / 2 ≤ binaryKL α := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x ^ 2 / 2 ≤ binaryKL x := by
    intro x hx0 hx1
    rcases eq_or_lt_of_le hx1 with rfl | hlt
    · rw [binaryKL_one]
      have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
          rw [← Real.exp_nat_mul]
          norm_num
          exact Real.exp_one_lt_d9.trans (by norm_num)
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hlog := Real.log_le_log (Real.exp_pos (1 / 2 : ℝ)) hexp
      rw [Real.log_exp] at hlog
      linarith
    · let g : ℝ → ℝ := fun t => (Real.log (1 + t) - Real.log (1 - t)) / 2 - t
      let f : ℝ → ℝ := fun t => binaryKL t - t ^ 2 / 2
      have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt g (t ^ 2 / (1 - t ^ 2)) t := by
        intro t ht
        have h1p : (0 : ℝ) < 1 + t := by linarith [ht.1]
        have h1m : (0 : ℝ) < 1 - t := by linarith [ht.2, hlt]
        have hd1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
          simpa using ((hasDerivAt_id t).const_add 1).log h1p.ne'
        have hd2 : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t := by
          simpa using ((hasDerivAt_id t).const_sub 1).log h1m.ne'
        have hdg := ((hd1.fun_sub hd2).div_const 2).fun_sub (hasDerivAt_id t)
        have hgeq : g = fun s => (Real.log (1 + s) - Real.log (1 - s)) / 2 - id s := by
          funext s
          rfl
        rw [hgeq]
        convert hdg using 1
        have hne : 1 - t ^ 2 ≠ 0 := by nlinarith
        field_simp [h1p.ne', h1m.ne', hne]
        ring
      have hg_mono : MonotoneOn g (Set.Icc 0 x) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
        · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
        · exact fun t ht =>
            (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' := interior_subset ht
          rw [(hg_deriv t ht').deriv]
          have hden : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2, hlt]
          positivity
      have hg_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) x, 0 ≤ g t := by
        intro t ht
        have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) x := ⟨le_rfl, hx0⟩
        have hle := hg_mono h0 ht ht.1
        simpa [g] using hle
      have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt f (g t) t := by
        intro t ht
        have h1p : (0 : ℝ) < 1 + t := by linarith [ht.1]
        have h1m : (0 : ℝ) < 1 - t := by linarith [ht.2, hlt]
        have hd1 : HasDerivAt (fun s => (1 + s) / 2 * Real.log (1 + s))
            ((1 / 2) * Real.log (1 + t) + (1 + t) / 2 * (1 / (1 + t))) t := by
          have ha : HasDerivAt (fun s => (1 + s) / 2) (1 / 2) t := by
            simpa using ((hasDerivAt_id t).const_add 1).div_const 2
          have hb : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
            simpa using ((hasDerivAt_id t).const_add 1).log h1p.ne'
          exact ha.fun_mul hb
        have hd2 : HasDerivAt (fun s => (1 - s) / 2 * Real.log (1 - s))
            ((-1 / 2) * Real.log (1 - t) + (1 - t) / 2 * (-1 / (1 - t))) t := by
          have ha : HasDerivAt (fun s => (1 - s) / 2) (-1 / 2) t := by
            simpa using ((hasDerivAt_id t).const_sub 1).div_const 2
          have hb : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t := by
            simpa using ((hasDerivAt_id t).const_sub 1).log h1m.ne'
          exact ha.fun_mul hb
        have hd3 : HasDerivAt (fun s => s ^ 2 / 2) t t := by
          have hsq := hasDerivAt_pow 2 t
          have hdiv := hsq.div_const 2
          convert hdiv using 1
          ring
        have hdf := (hd1.fun_add hd2).fun_sub hd3
        have hfeq : f = fun s =>
            ((1 + s) / 2 * Real.log (1 + s) + (1 - s) / 2 * Real.log (1 - s)) - s ^ 2 / 2 := by
          funext s
          simp [f, binaryKL_eq]
        rw [hfeq]
        convert hdf using 1
        dsimp only [g]
        field_simp [h1p.ne', h1m.ne']
        ring
      have hf_mono : MonotoneOn f (Set.Icc 0 x) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
        · exact fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt
        · exact fun t ht =>
            (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [(hf_deriv t (interior_subset ht)).deriv]
          exact hg_nonneg t (interior_subset ht)
      have hle := hf_mono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
      simp only [f, binaryKL_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, sub_zero] at hle
      linarith
  by_cases h0 : 0 ≤ α
  · exact hnonneg α h0 (by rwa [abs_of_nonneg h0] at hα)
  · have hneg : 0 ≤ -α := by linarith
    have h1 : -α ≤ 1 := by rwa [abs_of_neg (lt_of_not_ge h0)] at hα
    have h := hnonneg (-α) hneg h1
    rw [binaryKL_neg, neg_sq] at h
    exact h

/-- Upper bound $\mathrm{kl}(\alpha) \le \alpha^2$ for all $|\alpha| \le 1$. -/
theorem binaryKL_le_sq {α : ℝ} (hα : |α| ≤ 1) :
    binaryKL α ≤ α ^ 2 := by
  have h1 := (abs_le.mp hα).1
  have h2 := (abs_le.mp hα).2
  rcases eq_or_lt_of_le h2 with rfl | hlt2
  · rw [binaryKL_one, one_pow]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  · rcases eq_or_lt_of_le h1 with hneg1 | hlt1
    · have hαeq : α = -1 := by linarith
      subst hαeq
      rw [binaryKL_neg, binaryKL_one]
      norm_num
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    · rw [binaryKL_eq]
      have hp : 0 < 1 + α := by linarith
      have hm : 0 < 1 - α := by linarith
      have hl1 : Real.log (1 + α) ≤ α := by
        linarith [Real.log_le_sub_one_of_pos hp]
      have hl2 : Real.log (1 - α) ≤ -α := by
        linarith [Real.log_le_sub_one_of_pos hm]
      have hm1 := mul_le_mul_of_nonneg_left hl1 (by linarith : 0 ≤ (1 + α) / 2)
      have hm2 := mul_le_mul_of_nonneg_left hl2 (by linarith : 0 ≤ (1 - α) / 2)
      nlinarith

/-- Strict positivity of $\mathrm{kl}(\alpha)$ for $\alpha \in [-1, 1] \setminus \{0\}$. -/
theorem binaryKL_pos {α : ℝ} (hα : |α| ≤ 1) (hne : α ≠ 0) :
    0 < binaryKL α :=
  lt_of_lt_of_le (by positivity : 0 < α ^ 2 / 2) (half_sq_le_binaryKL hα)

/-- Elementary inequality $x - \log(1 + x) \le x^2$ for all $x \ge -1 / 2$. -/
private theorem sub_log_one_add_le_sq {x : ℝ} (hx : -(1 / 2 : ℝ) ≤ x) :
    x - Real.log (1 + x) ≤ x ^ 2 := by
  let h : ℝ → ℝ := fun t => t ^ 2 - t + Real.log (1 + t)
  have hderiv : ∀ t : ℝ, -(1 / 2 : ℝ) ≤ t → HasDerivAt h (t * (2 * t + 1) / (1 + t)) t := by
    intro t ht
    have h1t : (0 : ℝ) < 1 + t := by linarith
    have hd1 : HasDerivAt (fun s => s ^ 2 - s) (2 * t - 1) t := by
      simpa using (hasDerivAt_pow 2 t).fun_sub (hasDerivAt_id t)
    have hd2 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h1t.ne'
    convert hd1.fun_add hd2 using 1
    field_simp [h1t.ne']
    ring
  have hnonneg : 0 ≤ h x := by
    by_cases hx0 : 0 ≤ x
    · have hmono : MonotoneOn h (Set.Icc 0 x) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
        · exact fun t ht => (hderiv t (by linarith [ht.1])).continuousAt.continuousWithinAt
        · exact fun t ht =>
            (hderiv t
              (by linarith [(interior_subset ht).1])).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' := interior_subset ht
          rw [(hderiv t (by linarith [ht'.1])).deriv]
          have h1t : 0 < 1 + t := by linarith [ht'.1]
          have h2t : 0 ≤ 2 * t + 1 := by linarith [ht'.1]
          exact div_nonneg (mul_nonneg ht'.1 h2t) h1t.le
      have hle := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
      simpa [h] using hle
    · have hle0 : x ≤ 0 := le_of_not_ge hx0
      have hanti : AntitoneOn h (Set.Icc x 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc x 0) ?_ ?_ ?_
        · exact fun t ht => (hderiv t (by linarith [ht.1])).continuousAt.continuousWithinAt
        · exact fun t ht =>
            (hderiv t
              (by linarith [(interior_subset ht).1])).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' := interior_subset ht
          rw [(hderiv t (by linarith [ht'.1])).deriv]
          have h1t : 0 < 1 + t := by linarith [ht'.1]
          have h2t : 0 ≤ 2 * t + 1 := by linarith [ht'.1]
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ht'.2 h2t) h1t.le
      have hle := hanti ⟨le_rfl, hle0⟩ ⟨hle0, le_rfl⟩ hle0
      simpa [h] using hle
  dsimp only [h] at hnonneg
  linarith

/-! ### Lemma 8: Testing lower bound from KL divergence (`lem:testing_KL_lower`) -/

/-- Bernoulli probability measure on `Bool` assigning mass `p` to `true` and `1 - p` to `false`. -/
noncomputable def bernoulliMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

/-- Any probability measure on `Bool` equals `bernoulliMeasure (μ.real {true})`. -/
private theorem measure_bool_eq_bernoulli (μ : Measure Bool) [IsProbabilityMeasure μ] :
    μ = bernoulliMeasure (μ.real {true}) := by
  have h1 : μ {true} + μ {false} = 1 := by
    have huniv : ({true} : Set Bool) ∪ {false} = Set.univ := by
      ext c
      cases c <;> simp
    have hdisj : Disjoint ({true} : Set Bool) {false} := by simp
    rw [← measure_union hdisj (measurableSet_singleton _), huniv, measure_univ]
  have hfalse : μ {false} = ENNReal.ofReal (1 - μ.real {true}) := by
    have hle1 : μ.real {true} ≤ 1 := by
      have h := measure_mono (μ := μ) (Set.subset_univ ({true} : Set Bool))
      rw [measure_univ] at h
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h)
    have hadd : ENNReal.ofReal (μ.real {true}) + ENNReal.ofReal (1 - μ.real {true}) = 1 := by
      rw [← ENNReal.ofReal_add (measureReal_nonneg) (by linarith), add_sub_cancel,
        ENNReal.ofReal_one]
    have htrue : ENNReal.ofReal (μ.real {true}) = μ {true} :=
      ENNReal.ofReal_toReal (measure_ne_top μ _)
    rw [htrue] at hadd
    have hne : μ {true} ≠ ⊤ := measure_ne_top μ _
    exact (ENNReal.add_right_inj hne).mp (h1.trans hadd.symm)
  refine Measure.ext_of_singleton fun c => ?_
  cases c
  · simp [bernoulliMeasure, hfalse]
  · simp [bernoulliMeasure]

/-- **Lemma 8, part 1** (`eq:testing_KL_dp`, `main.tex:1225-1240`):
data-processing lower bound for any (possibly randomized) test `test : Kernel Ω Bool`
between probability distributions `P` and `Q` on an arbitrary measurable space `Ω`:
$$D_{\mathrm{KL}}\!\bigl(\mathrm{Bern}(\alpha_{\mathrm{I}}) \,\|\,
  \mathrm{Bern}(1 - \alpha_{\mathrm{II}})\bigr) \le D_{\mathrm{KL}}(P \| Q).$$ -/
theorem lem_testing_KL_lower_dp {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (test : Kernel Ω Bool) [IsMarkovKernel test] :
    let αI := (test ∘ₘ P).real {true}
    let αII := (test ∘ₘ Q).real {false}
    klDiv (bernoulliMeasure αI) (bernoulliMeasure (1 - αII)) ≤ klDiv P Q := by
  intro αI αII
  have hP : test ∘ₘ P = bernoulliMeasure αI := measure_bool_eq_bernoulli (test ∘ₘ P)
  have hQ_true : (test ∘ₘ Q).real {true} = 1 - αII := by
    have h1 : (test ∘ₘ Q).real {true} + (test ∘ₘ Q).real {false} = 1 := by
      have huniv : ({true} : Set Bool) ∪ {false} = Set.univ := by
        ext c
        cases c <;> simp
      have hdisj : Disjoint ({true} : Set Bool) {false} := by simp
      rw [← measureReal_union hdisj (measurableSet_singleton _), huniv,
        Measure.real, measure_univ, ENNReal.toReal_one]
    linarith
  have hQ : test ∘ₘ Q = bernoulliMeasure (1 - αII) := by
    rw [← hQ_true]
    exact measure_bool_eq_bernoulli (test ∘ₘ Q)
  rw [← hP, ← hQ]
  exact klDiv_comp_right_le P Q test

/-- **Lemma 8, part 2** (`eq:testing_KL_log_eta`, `main.tex:1241-1246`):
if type-I and type-II errors both satisfy $\alpha_{\mathrm{I}}, \alpha_{\mathrm{II}} \le \eta$
with $\eta \in (0, 1/4]$, then $D_{\mathrm{KL}}(P \| Q) \ge \frac{1}{4}\log(1/\eta)$. -/
theorem lem_testing_KL_lower {Ω : Type*} [MeasurableSpace Ω]
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (test : Kernel Ω Bool) [IsMarkovKernel test]
    {η : ℝ} (hη0 : 0 < η) (hη4 : η ≤ 1 / 4)
    (hI : (test ∘ₘ P).real {true} ≤ η) (hII : (test ∘ₘ Q).real {false} ≤ η) :
    ENNReal.ofReal ((1 / 4 : ℝ) * Real.log (1 / η)) ≤ klDiv P Q := by
  let μ := test ∘ₘ P
  let ν := test ∘ₘ Q
  have hdp : klDiv μ ν ≤ klDiv P Q := klDiv_comp_right_le P Q test
  refine le_trans ?_ hdp
  set αI := μ.real {true}
  set αII := ν.real {false}
  have hαI0 : 0 ≤ αI := measureReal_nonneg
  have hαII0 : 0 ≤ αII := measureReal_nonneg
  have hμ_sum : μ.real {true} + μ.real {false} = 1 := by
    have huniv : ({true} : Set Bool) ∪ {false} = Set.univ := by
      ext c; cases c <;> simp
    rw [← measureReal_union (by simp) (measurableSet_singleton _), huniv,
      Measure.real, measure_univ, ENNReal.toReal_one]
  have hν_sum : ν.real {true} + ν.real {false} = 1 := by
    have huniv : ({true} : Set Bool) ∪ {false} = Set.univ := by
      ext c; cases c <;> simp
    rw [← measureReal_union (by simp) (measurableSet_singleton _), huniv,
      Measure.real, measure_univ, ENNReal.toReal_one]
  by_cases hνf : ν {false} = 0
  · have hnotac : ¬ μ ≪ ν := by
      intro hac
      have hμf : μ {false} = 0 := hac hνf
      have hμf_real : μ.real {false} = 0 := by simp [Measure.real, hμf]
      linarith
    rw [klDiv_of_not_ac hnotac]
    exact le_top
  · have hνt : ν {true} ≠ 0 := by
      intro ht0
      have ht_real : ν.real {true} = 0 := by simp [Measure.real, ht0]
      linarith
    have hν_all : ∀ c : Bool, ν {c} ≠ 0 := fun c => by cases c <;> assumption
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν_all]
    have hmass : ν.real Set.univ - μ.real Set.univ = 0 := by
      rw [Measure.real, Measure.real, measure_univ, measure_univ, sub_self]
    rw [add_sub_assoc, hmass, add_zero]
    apply ENNReal.ofReal_le_ofReal
    rw [Fintype.sum_bool]
    have hμf : μ.real {false} = 1 - αI := by linarith
    have hνt_real : ν.real {true} = 1 - αII := by linarith
    rw [hμf, hνt_real]
    have hαII_pos : 0 < αII := by
      have hne : αII ≠ 0 := by
        intro h0
        apply hνf
        exact ((ENNReal.toReal_eq_zero_iff _).mp h0).resolve_right (measure_ne_top ν _)
      exact lt_of_le_of_ne hαII0 hne.symm
    have h1mαII_pos : 0 < 1 - αII := by linarith
    have h1mαI_pos : 0 < 1 - αI := by linarith
    have hxlogx : -(Real.exp 1)⁻¹ ≤ αI * Real.log αI := by
      rcases eq_or_lt_of_le hαI0 with h0 | hpos
      · rw [← h0, zero_mul]
        exact neg_nonpos.mpr (by positivity)
      · have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (Real.exp 1 * αI)⁻¹)
        rw [Real.log_inv, Real.log_mul (Real.exp_pos 1).ne' hpos.ne', Real.log_exp] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
        have hsimp : αI * ((Real.exp 1 * αI)⁻¹ - 1) = (Real.exp 1)⁻¹ - αI := by
          field_simp [hpos.ne', (Real.exp_pos 1).ne']
        linarith
    have hterm1 : -(Real.exp 1)⁻¹ ≤ αI * Real.log (αI / (1 - αII)) := by
      rcases eq_or_lt_of_le hαI0 with h0 | hpos
      · rw [← h0, zero_mul]
        exact neg_nonpos.mpr (by positivity)
      · have hdiv : αI ≤ αI / (1 - αII) := by
          rw [le_div_iff₀ h1mαII_pos]
          nlinarith
        have hlog := Real.log_le_log hpos hdiv
        nlinarith
    have hterm2 : (1 - η) * Real.log ((1 - η) / η) ≤ (1 - αI) * Real.log ((1 - αI) / αII) := by
      have h1mη_pos : 0 < 1 - η := by linarith
      have hratio : (1 - η) / η ≤ (1 - αI) / αII := by
        rw [div_le_div_iff₀ hη0 hαII_pos]
        nlinarith
      have hlog1 : 0 < Real.log ((1 - η) / η) := by
        apply Real.log_pos
        rw [one_lt_div hη0]
        linarith
      have hlog_le := Real.log_le_log (by positivity) hratio
      nlinarith
    have hlog_split : (1 - η) * Real.log ((1 - η) / η) =
        (1 - η) * Real.log (1 / η) + (1 - η) * Real.log (1 - η) := by
      have h1mη_pos : 0 < 1 - η := by linarith
      rw [show (1 - η) / η = (1 / η) * (1 - η) by ring,
        Real.log_mul (by positivity) h1mη_pos.ne']
      ring
    have hL_ge : Real.log 4 ≤ Real.log (1 / η) :=
      Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hη0]; linarith)
    have hlog4 : (5 / 4 : ℝ) < Real.log 4 := by
      have hexp : Real.exp (5 / 4 : ℝ) < 4 := by
        have hpow : (Real.exp (5 / 4 : ℝ)) ^ 4 < 4 ^ 4 := by
          rw [← Real.exp_nat_mul]
          have h5 : (4 : ℕ) * (5 / 4 : ℝ) = (5 : ℕ) * (1 : ℝ) := by norm_num
          rw [h5, Real.exp_nat_mul]
          have he : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
          have hpow5 : (Real.exp 1) ^ 5 < (2.72 : ℝ) ^ 5 :=
            pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
          norm_num at hpow5 ⊢
          linarith
        by_contra hge
        push Not at hge
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hge 4
        linarith
      rw [← Real.log_exp (5 / 4 : ℝ)]
      exact Real.log_lt_log (Real.exp_pos _) hexp
    have hinv_e : (Real.exp 1)⁻¹ < 3 / 8 := by
      rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      exact lt_trans (by norm_num) Real.exp_one_gt_d9
    have h1mη_log : -(1 / 4 : ℝ) ≤ (1 - η) * Real.log (1 - η) := by
      have h1mη_pos : 0 < 1 - η := by linarith
      have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mη_pos)
      rw [Real.log_inv] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog h1mη_pos.le
      have hsimp : (1 - η) * ((1 - η)⁻¹ - 1) = η := by
        field_simp [h1mη_pos.ne']
        ring
      linarith
    have hterm2_low : (3 / 4 : ℝ) * Real.log (1 / η) - 1 / 4 ≤
        (1 - η) * Real.log ((1 - η) / η) := by
      rw [hlog_split]
      have h1 : (3 / 4 : ℝ) * Real.log (1 / η) ≤ (1 - η) * Real.log (1 / η) := by
        nlinarith [hL_ge, hlog4]
      linarith
    linarith

/-! ### Non-adaptive transcript KL chain rule and Lemma 7 (`lem:kl_contract_nonad`) -/

/-- Exact KL tensorization for finite product PMFs `PMF.pi` over `Fin M`. -/
private theorem klDiv_pmf_pi {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] :
    ∀ {M : ℕ} (p q : Fin M → PMF α),
      klDiv (Cslib.Probability.PMF.pi p).toMeasure (Cslib.Probability.PMF.pi q).toMeasure =
        ∑ t : Fin M, klDiv (p t).toMeasure (q t).toMeasure
  | 0, p, q => by
    have hEq : Cslib.Probability.PMF.pi p = Cslib.Probability.PMF.pi q := by
      ext x
      simp [Cslib.Probability.PMF.pi_apply]
    rw [hEq, klDiv_self]
    simp
  | M + 1, p, q => by
    let e : (α × (Fin M → α)) ≃ (Fin (M + 1) → α) :=
      { toFun := fun pair => Fin.cons pair.1 pair.2
        invFun := fun f => (f 0, Fin.tail f)
        left_inv := fun ⟨a, f⟩ => by ext <;> simp
        right_inv := fun f => Fin.cons_self_tail f }
    have hmeas_e : Measurable e := Measurable.of_discrete
    have hmeas_symm : Measurable e.symm := Measurable.of_discrete
    have hmap : ∀ r : Fin (M + 1) → PMF α,
        (Cslib.Probability.PMF.pi r).toMeasure =
          ((r 0).toMeasure.prod
            (Cslib.Probability.PMF.pi (fun i : Fin M => r i.succ)).toMeasure).map e := by
      intro r
      refine Measure.ext_of_singleton fun f => ?_
      have hpre : e ⁻¹' {f} = {(f 0, Fin.tail f)} := by
        ext pair
        simp only [Set.mem_preimage, Set.mem_singleton_iff, ← e.eq_symm_apply]
        rfl
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        Measure.map_apply hmeas_e (measurableSet_singleton _), hpre,
        ← Set.singleton_prod_singleton, Measure.prod_prod,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        Cslib.Probability.PMF.pi_apply, Cslib.Probability.PMF.pi_apply, Fin.prod_univ_succ]
      rfl
    have hle1 :
        klDiv (Cslib.Probability.PMF.pi p).toMeasure (Cslib.Probability.PMF.pi q).toMeasure ≤
          klDiv ((p 0).toMeasure.prod
              (Cslib.Probability.PMF.pi (fun i : Fin M => p i.succ)).toMeasure)
            ((q 0).toMeasure.prod
              (Cslib.Probability.PMF.pi (fun i : Fin M => q i.succ)).toMeasure) := by
      rw [hmap p, hmap q]
      exact klDiv_map_le _ _ hmeas_e
    have hle2 :
        klDiv ((p 0).toMeasure.prod
            (Cslib.Probability.PMF.pi (fun i : Fin M => p i.succ)).toMeasure)
          ((q 0).toMeasure.prod
            (Cslib.Probability.PMF.pi (fun i : Fin M => q i.succ)).toMeasure) ≤
        klDiv (Cslib.Probability.PMF.pi p).toMeasure (Cslib.Probability.PMF.pi q).toMeasure := by
      have hback : ∀ r : Fin (M + 1) → PMF α,
          ((r 0).toMeasure.prod (Cslib.Probability.PMF.pi (fun i : Fin M => r i.succ)).toMeasure) =
            (Cslib.Probability.PMF.pi r).toMeasure.map e.symm := by
        intro r
        rw [hmap r, Measure.map_map hmeas_symm hmeas_e]
        have hid : e.symm ∘ e = id := funext e.left_inv
        rw [hid, Measure.map_id]
      rw [hback p, hback q]
      exact klDiv_map_le _ _ hmeas_symm
    have hEq := le_antisymm hle1 hle2
    rw [hEq, TauCeti.klDiv_prod_prod, klDiv_pmf_pi, Fin.sum_univ_succ]

/-- Exact transcript KL chain rule for any non-adaptive protocol (`eq:chain_rule_nonad`,
`main.tex:1098-1109`):
$$D_{\mathrm{KL}}(P^{(0)}_{\mu, M} \| P^{(1)}_{\mu, M}) =
  \sum_{t=1}^M \sum_{b \in \mathcal{B}}
    \mathbb{P}(B_t = b)\, D_{\mathrm{KL}}\bigl(p(\cdot \mid b, \rho^{(0)}) \,\|\,
      p(\cdot \mid b, \rho^{(1)})\bigr).$$ -/
theorem klDiv_nonAdaptive_transcript {n M : ℕ} {Result : Type*}
    (P : NonAdaptiveProtocol n M Result)
    (ρ₀ ρ₁ : QubitMatrix n) (hρ₀ : IsDensityMatrix ρ₀) (hρ₁ : IsDensityMatrix ρ₁) :
    klDiv (P.transcriptPMF ρ₀ hρ₀).toMeasure (P.transcriptPMF ρ₁ hρ₁).toMeasure =
      ∑ t : Fin M, ∑ b : BasisString n,
        P.schedule.toOuterMeasure {B | B t = b} *
          klDiv (bornPMF b ρ₀ hρ₀).toMeasure (bornPMF b ρ₁ hρ₁).toMeasure := by
  let S := Fin M → BasisString n
  let O := Fin M → Outcome n
  let mkK : (ρ : QubitMatrix n) → IsDensityMatrix ρ → Kernel S O :=
    fun ρ hρ => Kernel.ofFunOfCountable fun B =>
      (Cslib.Probability.PMF.pi fun t : Fin M => bornPMF (B t) ρ hρ).toMeasure
  have hmkK_markov : ∀ (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ), IsMarkovKernel (mkK ρ hρ) :=
    fun ρ hρ => ⟨fun B => by
      change IsProbabilityMeasure
        (Cslib.Probability.PMF.pi fun t : Fin M => bornPMF (B t) ρ hρ).toMeasure
      infer_instance⟩
  let κ₀ : Kernel S O := mkK ρ₀ hρ₀
  let κ₁ : Kernel S O := mkK ρ₁ hρ₁
  have : IsMarkovKernel κ₀ := hmkK_markov ρ₀ hρ₀
  have : IsMarkovKernel κ₁ := hmkK_markov ρ₁ hρ₁
  let e : (S × O) ≃ Transcript n M :=
    { toFun := fun pair t => (pair.1 t, pair.2 t)
      invFun := fun τ => (fun t => (τ t).1, fun t => (τ t).2)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }
  have hmeas_e : Measurable e := Measurable.of_discrete
  have hmeas_symm : Measurable e.symm := Measurable.of_discrete
  have hmap : ∀ (ρ : QubitMatrix n) (hρ : IsDensityMatrix ρ),
      (P.transcriptPMF ρ hρ).toMeasure = (P.schedule.toMeasure ⊗ₘ mkK ρ hρ).map e := by
    intro ρ hρ
    have : IsMarkovKernel (mkK ρ hρ) := hmkK_markov ρ hρ
    refine Measure.ext_of_singleton fun τ => ?_
    have hpre_e : e ⁻¹' {τ} = {e.symm τ} := by
      ext pair
      simp only [Set.mem_preimage, Set.mem_singleton_iff, ← e.eq_symm_apply]
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      Measure.map_apply hmeas_e (measurableSet_singleton _), hpre_e,
      Measure.compProd_apply (measurableSet_singleton _)]
    have hlint :
        (∫⁻ B, (mkK ρ hρ B) (Prod.mk B ⁻¹' {e.symm τ}) ∂P.schedule.toMeasure) =
        P.schedule (e.symm τ).1 *
          (Cslib.Probability.PMF.pi fun t : Fin M => bornPMF ((e.symm τ).1 t) ρ hρ)
            (e.symm τ).2 := by
      rw [lintegral_fintype]
      rw [Finset.sum_eq_single (e.symm τ).1]
      · have hpre : Prod.mk (e.symm τ).1 ⁻¹' {e.symm τ} = {(e.symm τ).2} := by
          ext o
          simp [Prod.ext_iff]
        rw [hpre]
        change (Cslib.Probability.PMF.pi fun t : Fin M =>
            bornPMF ((e.symm τ).1 t) ρ hρ).toMeasure {(e.symm τ).2} *
            P.schedule.toMeasure {(e.symm τ).1} = _
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm]
      · intro B _ hBne
        have hpre : Prod.mk B ⁻¹' {e.symm τ} = ∅ := by
          ext o
          simp [Prod.ext_iff, hBne]
        simp [hpre]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    rw [hlint, NonAdaptiveProtocol.transcriptPMF_eq, PMF.bind_apply]
    rw [tsum_eq_single (e.symm τ).1]
    · congr 1
      rw [PMF.map_apply]
      rw [tsum_eq_single (e.symm τ).2]
      · simp [e]
      · intro o ho
        have hne : τ ≠ fun t => ((e.symm τ).1 t, o t) := by
          intro heq
          apply ho
          funext t
          exact (congrArg Prod.snd (congrFun heq t)).symm
        simp [hne]
    · intro B hBne
      have hzero :
          ((Cslib.Probability.PMF.pi fun t : Fin M => bornPMF (B t) ρ hρ).map
            (fun o t => (B t, o t))) τ = 0 := by
        rw [PMF.map_apply]
        refine tsum_eq_zero_iff.mpr fun o => ?_
        have hne : τ ≠ fun t => (B t, o t) := by
          intro heq
          apply hBne
          funext t
          exact (congrArg Prod.fst (congrFun heq t)).symm
        simp [hne]
      rw [hzero, mul_zero]
  have hle1 :
      klDiv (P.transcriptPMF ρ₀ hρ₀).toMeasure (P.transcriptPMF ρ₁ hρ₁).toMeasure ≤
        klDiv (P.schedule.toMeasure ⊗ₘ κ₀) (P.schedule.toMeasure ⊗ₘ κ₁) := by
    rw [hmap ρ₀ hρ₀, hmap ρ₁ hρ₁]
    exact klDiv_map_le _ _ hmeas_e
  have hle2 :
      klDiv (P.schedule.toMeasure ⊗ₘ κ₀) (P.schedule.toMeasure ⊗ₘ κ₁) ≤
        klDiv (P.transcriptPMF ρ₀ hρ₀).toMeasure (P.transcriptPMF ρ₁ hρ₁).toMeasure := by
    have hback0 : P.schedule.toMeasure ⊗ₘ κ₀ = (P.transcriptPMF ρ₀ hρ₀).toMeasure.map e.symm := by
      rw [hmap ρ₀ hρ₀, Measure.map_map hmeas_symm hmeas_e]
      have hid : e.symm ∘ e = id := funext e.left_inv
      rw [hid, Measure.map_id]
    have hback1 : P.schedule.toMeasure ⊗ₘ κ₁ = (P.transcriptPMF ρ₁ hρ₁).toMeasure.map e.symm := by
      rw [hmap ρ₁ hρ₁, Measure.map_map hmeas_symm hmeas_e]
      have hid : e.symm ∘ e = id := funext e.left_inv
      rw [hid, Measure.map_id]
    rw [hback0, hback1]
    exact klDiv_map_le _ _ hmeas_symm
  rw [le_antisymm hle1 hle2, TauCeti.klDiv_compProd_right, lintegral_fintype]
  have hB : ∀ B : S,
      klDiv (κ₀ B) (κ₁ B) =
        ∑ t : Fin M, klDiv (bornPMF (B t) ρ₀ hρ₀).toMeasure (bornPMF (B t) ρ₁ hρ₁).toMeasure :=
    fun B => klDiv_pmf_pi _ _
  simp_rw [hB, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  have hmeas_eq : ∀ b : BasisString n,
      P.schedule.toOuterMeasure {B | B t = b} =
        ∑ B : S, if B t = b then P.schedule B else 0 := by
    intro b
    rw [PMF.toOuterMeasure_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun B _ => ?_
    by_cases h : B t = b <;> simp [h]
  simp_rw [hmeas_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Finset.sum_eq_single (B t)]
  · simp [mul_comm]
  · intro b _ hbne
    simp [hbne.symm]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

/-- Helper: $\sum_{o \in \{0,1\}^n} S_n(o) = 0$ whenever $n \ge 1$. -/
private theorem sum_prefixStat_full_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    ∑ o : Outcome n, prefixStat n o = 0 := by
  have h : (∑ o : Outcome n, prefixStat n o) =
      ∏ i : Fin n, ∑ c : Bool, bitSign c := by
    have hterm : ∀ o : Outcome n, prefixStat n o = ∏ i : Fin n, bitSign (o i) := fun o => by
      rw [prefixStat_eq_prod]
      refine Finset.prod_congr rfl fun i _ => by simp [i.2]
    simp_rw [hterm]
    exact (Fintype.prod_sum fun (_ : Fin n) (c : Bool) => bitSign c).symm
  rw [h]
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n)) ?_
  simp

/-- One-shot KL upper bound at both active cylinder settings $b \in \{b^{(0)}, b^{(1)}\}$ under
$p(o \mid b, \rho_{\mathrm{pref}}) \ge \delta \cdot 2^{-n}$ and $|\alpha| \le \delta / 2$:
$$D_{\mathrm{KL}}\bigl(p(\cdot \mid b, \rho^{(0)}) \,\|\, p(\cdot \mid b, \rho^{(1)})\bigr)
  \le \frac{\alpha^2}{\delta} \le \frac{2}{\delta}\,\mathrm{kl}(\alpha).$$ -/
theorem oneShot_klDiv_hard_le {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} {β : Fin (n - 1) → ℝ} (hphys : IsPhysicalFamily α β)
    (u : PrefixString n) {δ : ℝ} (hδ0 : 0 < δ) (hαδ : |α| ≤ δ / 2)
    (b : BasisString n) (hb : b = hardBasis0 u ∨ b = hardBasis1 u)
    (hbase : ∀ o : Outcome n, δ * (2 ^ n : ℝ)⁻¹ ≤ bornProb b (prefixOnlyState β u) o) :
    klDiv (bornPMF b (prefixState α β (hardBasis0 u)) (hphys.isDensityMatrix _)).toMeasure
      (bornPMF b (prefixState α β (hardBasis1 u)) (hphys.isDensityMatrix _)).toMeasure ≤
      ENNReal.ofReal ((2 / δ) * binaryKL α) := by
  have hDpos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  let ρ₀ := prefixState α β (hardBasis0 u)
  let ρ₁ := prefixState α β (hardBasis1 u)
  have hρ₀ := hphys.isDensityMatrix (hardBasis0 u)
  have hρ₁ := hphys.isDensityMatrix (hardBasis1 u)
  let q : Outcome n → ℝ := fun o => bornProb b (prefixOnlyState β u) o
  let r : Outcome n → ℝ := fun o => α * prefixStat n o / ((2 ^ n : ℝ) * q o)
  have hq_pos : ∀ o, 0 < q o := fun o => lt_of_lt_of_le (by positivity) (hbase o)
  have hr_abs : ∀ o, |r o| ≤ 1 / 2 := by
    intro o
    dsimp only [r]
    rw [abs_div, abs_mul, abs_prefixStat, mul_one, abs_of_pos (mul_pos hDpos (hq_pos o)),
      div_le_iff₀ (mul_pos hDpos (hq_pos o))]
    have hq_mul : δ ≤ (2 ^ n : ℝ) * q o := by
      have := mul_le_mul_of_nonneg_left (hbase o) hDpos.le
      rw [← mul_assoc, mul_comm (2 ^ n : ℝ) δ, mul_assoc, mul_inv_cancel₀ hDpos.ne', mul_one]
        at this
      exact this
    linarith
  have hsum_qr : ∑ o : Outcome n, q o * r o = 0 := by
    have hterm : ∀ o : Outcome n, q o * r o = α / (2 ^ n : ℝ) * prefixStat n o := by
      intro o
      dsimp only [r]
      field_simp [(hq_pos o).ne', hDpos.ne']
    simp_rw [hterm, ← Finset.mul_sum, sum_prefixStat_full_eq_zero hn, mul_zero]
  have hsum_qr2 : ∑ o : Outcome n, q o * r o ^ 2 ≤ α ^ 2 / δ := by
    have hterm : ∀ o : Outcome n, q o * r o ^ 2 ≤ α ^ 2 / ((2 ^ n : ℝ) * δ) := by
      intro o
      dsimp only [r]
      have hsq : (α * prefixStat n o) ^ 2 = α ^ 2 := by
        rw [mul_pow, prefixStat_sq, mul_one]
      rw [div_pow, hsq]
      have heq : q o * (α ^ 2 / ((2 ^ n : ℝ) * q o) ^ 2) = α ^ 2 / ((2 ^ n : ℝ) ^ 2 * q o) := by
        field_simp [(hq_pos o).ne', hDpos.ne']
      rw [heq]
      have hden : (2 ^ n : ℝ) * δ ≤ (2 ^ n : ℝ) ^ 2 * q o := by
        have hmul := mul_le_mul_of_nonneg_left (hbase o) (by positivity : 0 ≤ (2 ^ n : ℝ) ^ 2)
        have hsimp : (2 ^ n : ℝ) ^ 2 * (δ * (2 ^ n : ℝ)⁻¹) = (2 ^ n : ℝ) * δ := by
          field_simp [hDpos.ne']
        linarith
      exact div_le_div_of_nonneg_left (sq_nonneg α) (by positivity) hden
    calc
      ∑ o : Outcome n, q o * r o ^ 2
          ≤ ∑ _o : Outcome n, α ^ 2 / ((2 ^ n : ℝ) * δ) := Finset.sum_le_sum fun o _ => hterm o
      _ = (2 ^ n : ℝ) * (α ^ 2 / ((2 ^ n : ℝ) * δ)) := by simp
      _ = α ^ 2 / δ := by field_simp [hDpos.ne', hδ0.ne']
  have hα_le_one : |α| ≤ 1 := abs_alpha_le_one_of_physical hn hphys
  have hkl_cmp : α ^ 2 / δ ≤ (2 / δ) * binaryKL α := by
    have hhalf := half_sq_le_binaryKL hα_le_one
    have hmul := mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ 2 / δ)
    have hsimp : (2 / δ) * (α ^ 2 / 2) = α ^ 2 / δ := by field_simp [hδ0.ne']
    linarith
  have hne01 : hardBasis0 u ≠ hardBasis1 u := hardBasis0_ne_hardBasis1 hn u
  rcases hb with rfl | rfl
  · have hp0 : ∀ o : Outcome n, bornProb (hardBasis0 u) ρ₀ o = q o * (1 + r o) := by
      intro o
      have h0 : bornProb (hardBasis0 u) ρ₀ o = q o + α / (2 ^ n : ℝ) * prefixStat n o := by
        dsimp only [ρ₀, q]
        rw [hardBasis0_eq, bornProb_prefixState_extendPrefix, ite_eq_left rfl]
      rw [h0]
      dsimp only [r]
      field_simp [(hq_pos o).ne', hDpos.ne']
    have hp1 : ∀ o : Outcome n, bornProb (hardBasis0 u) ρ₁ o = q o := by
      intro o
      dsimp only [ρ₁, q]
      rw [hardBasis1_eq, bornProb_prefixState_extendPrefix,
        ite_eq_right (by simpa [hardBasis0_eq, hardBasis1_eq] using hne01), add_zero]
    have hν_pos : ∀ o : Outcome n, (bornPMF (hardBasis0 u) ρ₁ hρ₁).toMeasure {o} ≠ 0 := by
      intro o
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), bornPMF_apply, hp1]
      exact (ENNReal.ofReal_pos.mpr (hq_pos o)).ne'
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν_pos]
    have hmass :
        (bornPMF (hardBasis0 u) ρ₁ hρ₁).toMeasure.real Set.univ -
          (bornPMF (hardBasis0 u) ρ₀ hρ₀).toMeasure.real Set.univ = 0 := by
      rw [Measure.real, Measure.real, measure_univ, measure_univ, sub_self]
    rw [add_sub_assoc, hmass, add_zero]
    apply ENNReal.ofReal_le_ofReal
    have hreal : ∀ o : Outcome n,
        (bornPMF (hardBasis0 u) ρ₀ hρ₀).toMeasure.real {o} *
            Real.log ((bornPMF (hardBasis0 u) ρ₀ hρ₀).toMeasure.real {o} /
              (bornPMF (hardBasis0 u) ρ₁ hρ₁).toMeasure.real {o}) =
          q o * ((1 + r o) * Real.log (1 + r o)) := by
      intro o
      rw [Measure.real, Measure.real,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        bornPMF_toReal, bornPMF_toReal, hp0, hp1,
        mul_div_cancel_left₀ _ (hq_pos o).ne', mul_assoc]
    rw [Finset.sum_congr rfl fun o _ => hreal o]
    have hsub :
        (∑ o : Outcome n, q o * ((1 + r o) * Real.log (1 + r o))) =
          ∑ o : Outcome n, q o * ((1 + r o) * Real.log (1 + r o) - r o) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hsum_qr, sub_zero]
    rw [hsub]
    calc
      ∑ o : Outcome n, q o * ((1 + r o) * Real.log (1 + r o) - r o)
          ≤ ∑ o : Outcome n, q o * r o ^ 2 := by
            refine Finset.sum_le_sum fun o _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (hq_pos o).le
            have h1r : 0 < 1 + r o := by linarith [(abs_le.mp (hr_abs o)).1]
            have hlog := Real.log_le_sub_one_of_pos h1r
            nlinarith
      _ ≤ α ^ 2 / δ := hsum_qr2
      _ ≤ (2 / δ) * binaryKL α := hkl_cmp
  · have hp0 : ∀ o : Outcome n, bornProb (hardBasis1 u) ρ₀ o = q o := by
      intro o
      dsimp only [ρ₀, q]
      rw [hardBasis0_eq, bornProb_prefixState_extendPrefix,
        ite_eq_right (by simpa [hardBasis0_eq, hardBasis1_eq] using hne01.symm), add_zero]
    have hp1 : ∀ o : Outcome n, bornProb (hardBasis1 u) ρ₁ o = q o * (1 + r o) := by
      intro o
      have h1 : bornProb (hardBasis1 u) ρ₁ o = q o + α / (2 ^ n : ℝ) * prefixStat n o := by
        dsimp only [ρ₁, q]
        rw [hardBasis1_eq, bornProb_prefixState_extendPrefix, ite_eq_left rfl]
      rw [h1]
      dsimp only [r]
      field_simp [(hq_pos o).ne', hDpos.ne']
    have hν_pos : ∀ o : Outcome n, (bornPMF (hardBasis1 u) ρ₁ hρ₁).toMeasure {o} ≠ 0 := by
      intro o
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), bornPMF_apply, hp1]
      have h1r : 0 < 1 + r o := by linarith [(abs_le.mp (hr_abs o)).1]
      exact (ENNReal.ofReal_pos.mpr (mul_pos (hq_pos o) h1r)).ne'
    rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hν_pos]
    have hmass :
        (bornPMF (hardBasis1 u) ρ₁ hρ₁).toMeasure.real Set.univ -
          (bornPMF (hardBasis1 u) ρ₀ hρ₀).toMeasure.real Set.univ = 0 := by
      rw [Measure.real, Measure.real, measure_univ, measure_univ, sub_self]
    rw [add_sub_assoc, hmass, add_zero]
    apply ENNReal.ofReal_le_ofReal
    have hreal : ∀ o : Outcome n,
        (bornPMF (hardBasis1 u) ρ₀ hρ₀).toMeasure.real {o} *
            Real.log ((bornPMF (hardBasis1 u) ρ₀ hρ₀).toMeasure.real {o} /
              (bornPMF (hardBasis1 u) ρ₁ hρ₁).toMeasure.real {o}) =
          q o * (-Real.log (1 + r o)) := by
      intro o
      rw [Measure.real, Measure.real,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        bornPMF_toReal, bornPMF_toReal, hp0, hp1,
        div_mul_eq_div_div, div_self (hq_pos o).ne', one_div, Real.log_inv]
    rw [Finset.sum_congr rfl fun o _ => hreal o]
    have hadd :
        (∑ o : Outcome n, q o * (-Real.log (1 + r o))) =
          ∑ o : Outcome n, q o * (r o - Real.log (1 + r o)) := by
      have hrew : ∀ o, q o * (r o - Real.log (1 + r o)) =
          q o * r o + q o * (-Real.log (1 + r o)) := fun o => by ring
      simp_rw [hrew, Finset.sum_add_distrib, hsum_qr, zero_add]
    rw [hadd]
    calc
      ∑ o : Outcome n, q o * (r o - Real.log (1 + r o))
          ≤ ∑ o : Outcome n, q o * r o ^ 2 := by
            refine Finset.sum_le_sum fun o _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (hq_pos o).le
            exact sub_log_one_add_le_sq (abs_le.mp (hr_abs o)).1
      _ ≤ α ^ 2 / δ := hsum_qr2
      _ ≤ (2 / δ) * binaryKL α := hkl_cmp

/-- **Lemma 7 (repaired)** (`lem:kl_contract_nonad`, `eq:transcript_KL_contraction`,
`main.tex:1069-1093`):
under the baseline lower bound $p(o \mid b, \rho_{\mathrm{pref}}) \ge \delta \cdot 2^{-n}$ for
$b \in \{b^{(0)}, b^{(1)}\}$ together with the small-signal condition $|\alpha| \le \delta / 2$
(used in the paper's proof to ensure $|r(o)| \le 1/2$ and finite KL at $b^{(1)}$), the full
transcript KL divergence satisfies
$$D_{\mathrm{KL}}(P^{(0)}_{\mu, M} \| P^{(1)}_{\mu, M})
  \le \frac{2}{\delta}\, M \, \mu(\mathcal{B}_{u^\star}) \, \mathrm{kl}(\alpha).$$
When $\mu(\mathcal{B}_{u^\star}) \le 3^{-(n-1)}$, this further yields
$D_{\mathrm{KL}}(P^{(0)}_{\mu, M} \| P^{(1)}_{\mu, M}) \le \frac{2 M}{\delta \cdot 3^{n-1}}
\mathrm{kl}(\alpha)$. See `FormalizationNotes.lean` for compiling counterexamples showing both
that $|\alpha| < \delta$ and the $\delta$-dependence of $C(\delta) = 2 / \delta$ are necessary. -/
theorem lem_kl_contract_nonad {n M : ℕ} {Result : Type*} (hn : 1 ≤ n) (hM : 1 ≤ M)
    {α : ℝ} {β : Fin (n - 1) → ℝ} (hphys : IsPhysicalFamily α β)
    (P : NonAdaptiveProtocol n M Result) (u : PrefixString n)
    {δ : ℝ} (hδ0 : 0 < δ) (hαδ : |α| ≤ δ / 2)
    (hbase0 : ∀ o : Outcome n,
      δ * (2 ^ n : ℝ)⁻¹ ≤ bornProb (hardBasis0 u) (prefixOnlyState β u) o)
    (hbase1 : ∀ o : Outcome n,
      δ * (2 ^ n : ℝ)⁻¹ ≤ bornProb (hardBasis1 u) (prefixOnlyState β u) o) :
    klDiv
        (P.transcriptPMF (prefixState α β (hardBasis0 u)) (hphys.isDensityMatrix _)).toMeasure
        (P.transcriptPMF (prefixState α β (hardBasis1 u)) (hphys.isDensityMatrix _)).toMeasure ≤
      ENNReal.ofReal
        ((2 / δ) * (M : ℝ) * (∑ b ∈ prefixCylinder u, P.allocation b) * binaryKL α) := by
  let ρ₀ := prefixState α β (hardBasis0 u)
  let ρ₁ := prefixState α β (hardBasis1 u)
  have hρ₀ := hphys.isDensityMatrix (hardBasis0 u)
  have hρ₁ := hphys.isDensityMatrix (hardBasis1 u)
  rw [klDiv_nonAdaptive_transcript P ρ₀ ρ₁ hρ₀ hρ₁]
  have hterm : ∀ b : BasisString n,
      klDiv (bornPMF b ρ₀ hρ₀).toMeasure (bornPMF b ρ₁ hρ₁).toMeasure ≤
        if b ∈ prefixCylinder u then ENNReal.ofReal ((2 / δ) * binaryKL α) else 0 := by
    intro b
    by_cases hmem : b ∈ prefixCylinder u
    · rw [ite_eq_left hmem]
      by_cases h0 : b = hardBasis0 u
      · exact oneShot_klDiv_hard_le hn hphys u hδ0 hαδ b (Or.inl h0) (h0 ▸ hbase0)
      · by_cases h1 : b = hardBasis1 u
        · exact oneShot_klDiv_hard_le hn hphys u hδ0 hαδ b (Or.inr h1) (h1 ▸ hbase1)
        · have hZ := eq_hardBasisZ_of_mem_prefixCylinder hn u hmem h0 h1
          rw [(lem_outside_cylinder_coincide hn hphys u b (Or.inr hZ)).2]
          exact zero_le
    · rw [ite_eq_right hmem, (lem_outside_cylinder_coincide hn hphys u b (Or.inl hmem)).2]
  have hstep1 :
      (∑ t : Fin M, ∑ b : BasisString n,
        P.schedule.toOuterMeasure {B | B t = b} *
          klDiv (bornPMF b ρ₀ hρ₀).toMeasure (bornPMF b ρ₁ hρ₁).toMeasure) ≤
      (∑ t : Fin M, ∑ b ∈ prefixCylinder u,
        P.schedule.toOuterMeasure {B | B t = b} * ENNReal.ofReal ((2 / δ) * binaryKL α)) := by
    refine Finset.sum_le_sum fun t _ => ?_
    calc
      ∑ b : BasisString n,
          P.schedule.toOuterMeasure {B | B t = b} *
            klDiv (bornPMF b ρ₀ hρ₀).toMeasure (bornPMF b ρ₁ hρ₁).toMeasure
          ≤ ∑ b : BasisString n,
              P.schedule.toOuterMeasure {B | B t = b} *
                (if b ∈ prefixCylinder u then ENNReal.ofReal ((2 / δ) * binaryKL α) else 0) :=
            Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hterm b) zero_le
      _ = ∑ b ∈ prefixCylinder u,
            P.schedule.toOuterMeasure {B | B t = b} * ENNReal.ofReal ((2 / δ) * binaryKL α) := by
            simp only [mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
  refine hstep1.trans_eq ?_
  rw [Finset.sum_comm]
  have hsum_eq : ∀ b : BasisString n,
      (∑ t : Fin M, P.schedule.toOuterMeasure {B | B t = b}) =
        ENNReal.ofReal ((M : ℝ) * P.allocation b) := by
    intro b
    have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hM)
    rw [NonAdaptiveProtocol.allocation_eq, ← mul_assoc, mul_inv_cancel₀ hMne, one_mul,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
    refine Finset.sum_congr rfl fun t _ => ?_
    exact (ENNReal.ofReal_toReal (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)).symm
  calc
    (∑ b ∈ prefixCylinder u, ∑ t : Fin M,
        P.schedule.toOuterMeasure {B | B t = b} * ENNReal.ofReal ((2 / δ) * binaryKL α))
        = (∑ b ∈ prefixCylinder u, ∑ t : Fin M, P.schedule.toOuterMeasure {B | B t = b}) *
            ENNReal.ofReal ((2 / δ) * binaryKL α) := by
          simp_rw [← Finset.sum_mul]
    _ = (∑ b ∈ prefixCylinder u, ENNReal.ofReal ((M : ℝ) * P.allocation b)) *
          ENNReal.ofReal ((2 / δ) * binaryKL α) := by
          simp_rw [hsum_eq]
    _ = ENNReal.ofReal ((M : ℝ) * ∑ b ∈ prefixCylinder u, P.allocation b) *
          ENNReal.ofReal ((2 / δ) * binaryKL α) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => mul_nonneg (Nat.cast_nonneg M)
            (P.allocation_nonneg b)), ← Finset.mul_sum]
    _ = ENNReal.ofReal
          ((2 / δ) * (M : ℝ) * (∑ b ∈ prefixCylinder u, P.allocation b) * binaryKL α) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg M)
            (Finset.sum_nonneg fun b _ => P.allocation_nonneg b))]
          congr 1
          ring

end Papers.arxiv_2604_26043
