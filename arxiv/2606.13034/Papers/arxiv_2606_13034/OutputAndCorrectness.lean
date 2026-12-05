module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aastha Kataria, Devansh Desai, Ashwini
   Dalvi, Sagar Korde, Abhijeet Pasi, Irfan N A Siddavatam, Sudhir Ranjan Jain, "A Quantum
   Algorithm for Random Number Generation", arXiv:2606.13034, https://arxiv.org/abs/2606.13034.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13034.QubitCircuit
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.DDGTree.Biased
public import CslibFrontier.Probability.DDGTree.Rejection
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Event
import Mathlib.Data.Nat.Bitwise

/-!
# Output Extraction, Theorem 5 (Output Correctness), and Proposition 2 (Independence)

This module formalizes Section 3.5 (`sec:output-extraction`, `main.tex:1280-1309`) and
Section 3.6 (`thm:output-correctness`, `main.tex:1337-1362`; `prop:independence`,
`main.tex:1364-1395`) of Kataria et al. (`arXiv:2606.13034`):

* **Theorem 5 (`thm:output-correctness`, `main.tex:1337-1351`)** — proved unconditionally given
  `‖Q - U‖_TV ≤ ε`: every event $A \subseteq \mathrm{Fin}\,N$ satisfies
  $|Q(A) - U(A)| \le \varepsilon$, every marginal bit $b_i$ of an $n$-bit index ($N = 2^n$)
  satisfies $|Q(b_i = c) - 1/2| \le \varepsilon$, von Neumann extraction
  (`Cslib.Probability.DDGTree.vonNeumann`) produces exact uniform bits from any i.i.d.
  Bernoulli($p$) source ($0 < p < 1$), and Section 3.5 rejection sampling produces exact uniform
  integers on $\{0, \dots, R-1\}$ (formalizing both the direct cutoff $v < R$ with acceptance
  probability $R/2^B$ and the modulo-multiple cutoff $v < \lfloor 2^B / R \rfloor R$ with
  acceptance probability $\lfloor 2^B / R \rfloor R / 2^B$ printed at `main.tex:1304`, alongside
  `Cslib.Probability.dyadicFinRejectionSpec_generates`).
* **Proposition 2 (`prop:independence`, `main.tex:1364-1378`)** — unconditional disproof under
  standard Lean axioms on the ideal $n = 2$ qubit circuit at $k = 2$, where $Q_2 = U$ has **exact**
  total variation distance $\varepsilon = 0$:
  1. Measuring twice with $s = 0$ layers between draws yields covariance $3/16 > 0 = 2\varepsilon$.
  2. Measuring twice with $s = 1$ mixing layer $M_2$ between draws preserves exact uniformity
     ($\varepsilon = 0$) on **both** marginals, yet yields covariance $3/32 > 0 = 2\varepsilon$.
  3. Applying literal von Neumann pair extraction to the least-significant bits of four consecutive
     measurements separated by $s = 1$ mixing layer $M_2$ (all four marginals exact uniform,
     $\varepsilon = 0$) yields conditional output covariance
     $|\Pr(v_1 = 0, v_2 = 0 \mid \mathrm{acc}) - \Pr(v_1 = 0 \mid \mathrm{acc})
     \Pr(v_2 = 0 \mid \mathrm{acc})| = 1/8 > 0 = 2\varepsilon$.
* **Positive joint-TV independence bound (`cov_le_joint_dist`, `cov_le_two_mul_joint_dist`)**:
  proves that the proof sketch at `main.tex:1388-1394` holds whenever the **joint** distribution
  $P$ satisfies $\|P - Q_1 \otimes Q_2\|_{\mathrm{TV}} \le \varepsilon$ (giving the sharp bound
  $|P(A \times B) - P_1(A) P_2(B)| \le \varepsilon \le 2\varepsilon$).

## Main definitions

* `Papers.arxiv_2606_13034.prodPMF`: product distribution $Q_1 \otimes Q_2$ on
  $\alpha \times \beta$.
* `Papers.arxiv_2606_13034.qubitTransitionPMF`: one-step (or $s$-step) measurement law after
  projective collapse to $|a\rangle$ followed by $M_n^s$.
* `Papers.arxiv_2606_13034.qubitTwoStepJoint`, `qubitFourStepJoint`: joint distributions of
  consecutive measurements drawn from the continuously evolving qubit circuit without
  re-initialization.

## Main results

* `Papers.arxiv_2606_13034.output_event_bound`,
  `Papers.arxiv_2606_13034.output_bit_marginal_bound`: Theorem 5 (`thm:output-correctness`).
* `Papers.arxiv_2606_13034.vonNeumann_unbiasing_exact`,
  `Papers.arxiv_2606_13034.vonNeumann_single_pair_symmetric`: Section 3.5 von Neumann extractor.
* `Papers.arxiv_2606_13034.rejection_sampling_dyadic_exact`,
  `Papers.arxiv_2606_13034.rejection_sampling_direct_cutoff`,
  `Papers.arxiv_2606_13034.rejection_sampling_multiple_cutoff`: Section 3.5 rejection sampling.
* `Papers.arxiv_2606_13034.qubitOutputPMF_two_k2_eq_uniform`,
  `Papers.arxiv_2606_13034.independence_qubit_zero_layers_refuted`,
  `Papers.arxiv_2606_13034.independence_qubit_one_layer_refuted`,
  `Papers.arxiv_2606_13034.independence_vonNeumann_evolving_refuted`: unconditional disproofs of
  Proposition 2 (`prop:independence`, `main.tex:1364-1378`).
* `Papers.arxiv_2606_13034.cov_le_joint_dist`,
  `Papers.arxiv_2606_13034.cov_le_two_mul_joint_dist`: sharp joint-TV independence bound.
-/

public section

open scoped Matrix ComplexConjugate ENNReal Cslib.Probability.PMF

namespace Papers.arxiv_2606_13034

open Cslib.Quantum Cslib.Probability Cslib.Probability.PMF

/-! ### Theorem 5: Output Correctness, Marginal Bits, Von Neumann, and Rejection Sampling -/

/-- Product distribution `Q₁ ⊗ Q₂` on `α × β`. -/
noncomputable def prodPMF {α β : Type*} (Q₁ : PMF α) (Q₂ : PMF β) : PMF (α × β) :=
  Q₁.bind fun a => Q₂.map fun b => (a, b)

theorem prodPMF_apply {α β : Type*} (Q₁ : PMF α) (Q₂ : PMF β) (p : α × β) :
    prodPMF Q₁ Q₂ p = Q₁ p.1 * Q₂ p.2 := by
  classical
  rw [prodPMF, PMF.bind_apply, tsum_eq_single p.1]
  · rw [PMF.map_apply, tsum_eq_single p.2]
    · simp
    · intro b hb
      have hne : p ≠ (p.1, b) := fun h => hb (congrArg Prod.snd h).symm
      rw [ite_eq_right hne]
  · intro a ha
    have h0 : (Q₂.map fun b => (a, b)) p = 0 := by
      rw [PMF.map_apply]
      refine (tsum_congr fun b => ?_).trans tsum_zero
      have hne : p ≠ (a, b) := fun h => ha (congrArg Prod.fst h).symm
      rw [ite_eq_right hne]
    rw [h0, mul_zero]

/-- **Theorem 5 (Output Correctness, event bound; `thm:output-correctness`, `main.tex:1337-1343`)**:
If `‖Q - U‖_TV ≤ ε`, then for every event `A ⊆ Fin N`, `|Q(A) - U(A)| ≤ ε`. -/
theorem output_event_bound {N : ℕ} [NeZero N] {Q : PMF (Fin N)} {ε : ℝ}
    (hdist : dist Q (PMF.uniformOfFintype (Fin N)) ≤ ε) (A : Set (Fin N)) :
    |(Q.toOuterMeasure A).toReal - ((PMF.uniformOfFintype (Fin N)).toOuterMeasure A).toReal| ≤
      ε :=
  (abs_toOuterMeasure_toReal_sub_le_dist Q (PMF.uniformOfFintype (Fin N)) A).trans hdist

/-- Bit-flipping involution `x ↦ x ⊕ 2^i` on `Fin (2 ^ n)` for `i < n`. -/
private def flipBitEquiv (n i : ℕ) (hi : i < n) : Fin (2 ^ n) ≃ Fin (2 ^ n) where
  toFun x := ⟨x.1 ^^^ 2 ^ i, Nat.xor_lt_two_pow x.2 (Nat.pow_lt_pow_right (by omega) hi)⟩
  invFun x := ⟨x.1 ^^^ 2 ^ i, Nat.xor_lt_two_pow x.2 (Nat.pow_lt_pow_right (by omega) hi)⟩
  left_inv x := Fin.ext (by simp [Nat.xor_assoc])
  right_inv x := Fin.ext (by simp [Nat.xor_assoc])

private lemma testBit_flipBitEquiv {n i : ℕ} (hi : i < n) (x : Fin (2 ^ n)) :
    (flipBitEquiv n i hi x).1.testBit i = !x.1.testBit i := by
  change (x.1 ^^^ 2 ^ i).testBit i = !x.1.testBit i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_self]
  cases x.1.testBit i <;> rfl

/-- Under the uniform distribution on `Fin (2 ^ n)`, every bit `i < n` equals `c` with exact
probability `1 / 2` (`main.tex:1355-1356`). -/
theorem uniform_bit_marginal {n i : ℕ} (hi : i < n) (c : Bool) :
    (((PMF.uniformOfFintype (Fin (2 ^ n))).map fun x : Fin (2 ^ n) => x.1.testBit i) c).toReal =
      1 / 2 := by
  classical
  let S : Bool → Finset (Fin (2 ^ n)) := fun b =>
    Finset.univ.filter fun x : Fin (2 ^ n) => x.1.testBit i = b
  have hcard_eq : (S true).card = (S false).card := by
    refine Finset.card_bij (fun x _ => flipBitEquiv n i hi x) ?_ ?_ ?_
    · intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [testBit_flipBitEquiv hi x, hx]; rfl
    · intro x _ y _ hxy
      exact (flipBitEquiv n i hi).injective hxy
    · intro y hy
      refine ⟨flipBitEquiv n i hi y, ?_, (flipBitEquiv n i hi).apply_symm_apply y⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [testBit_flipBitEquiv hi y, hy]; rfl
  have hsum_card : (S true).card + (S false).card = 2 ^ n := by
    have hdisj : Disjoint (S true) (S false) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
      rw [hx1] at hx2; exact Bool.noConfusion hx2
    have hunion : S true ∪ S false = Finset.univ := by
      ext x
      simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases x.1.testBit i <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hcard_c : ((S c).card : ℝ) = ((2 ^ n : ℕ) : ℝ) / 2 := by
    have h2 : 2 * (S c).card = 2 ^ n := by cases c <;> omega
    have h2r : (2 : ℝ) * ((S c).card : ℝ) = ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  have hmap :
      (((PMF.uniformOfFintype (Fin (2 ^ n))).map fun x : Fin (2 ^ n) => x.1.testBit i) c).toReal =
        ((S c).card : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun x _ => by split_ifs <;> simp]
    trans (∑ x : Fin (2 ^ n), if x ∈ S c then ((2 ^ n : ℕ) : ℝ)⁻¹ else 0)
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x.1.testBit i = c
      · have hmem : x ∈ S c := by simp [S, hx]
        rw [ite_eq_left hx.symm, ite_eq_left hmem]
        simp [PMF.uniformOfFintype_apply]
      · have hnot : x ∉ S c := by simp [S, hx]
        have hne : c ≠ x.1.testBit i := Ne.symm hx
        rw [ite_eq_right hne, ite_eq_right hnot, ENNReal.toReal_zero]
    · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  rw [hmap, hcard_c]
  have hpow : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hpow]

/-- **Theorem 5 (Output Correctness, marginal bit bound; `thm:output-correctness`,
`main.tex:1344-1358`)**: if `‖Q - U‖_TV ≤ ε` on `Fin (2 ^ n)`, then every bit `b_i` (`i < n`)
satisfies `|Pr(b_i = c) - 1/2| ≤ ε`, i.e., `Pr(b_i = c) ∈ [1/2 - ε, 1/2 + ε]`. -/
theorem output_bit_marginal_bound {n i : ℕ} (hi : i < n) {Q : PMF (Fin (2 ^ n))} {ε : ℝ}
    (hdist : dist Q (PMF.uniformOfFintype (Fin (2 ^ n))) ≤ ε) (c : Bool) :
    |((Q.map fun x : Fin (2 ^ n) => x.1.testBit i) c).toReal - 1 / 2| ≤ ε ∧
      1 / 2 - ε ≤ ((Q.map fun x : Fin (2 ^ n) => x.1.testBit i) c).toReal ∧
      ((Q.map fun x : Fin (2 ^ n) => x.1.testBit i) c).toReal ≤ 1 / 2 + ε := by
  have hmap_dist :
      dist (Q.map fun x : Fin (2 ^ n) => x.1.testBit i)
          ((PMF.uniformOfFintype (Fin (2 ^ n))).map fun x : Fin (2 ^ n) => x.1.testBit i) ≤ ε :=
    (dist_map_le Q (PMF.uniformOfFintype (Fin (2 ^ n))) _).trans hdist
  have hsingle := abs_toOuterMeasure_toReal_sub_le_dist
    (Q.map fun x : Fin (2 ^ n) => x.1.testBit i)
    ((PMF.uniformOfFintype (Fin (2 ^ n))).map fun x : Fin (2 ^ n) => x.1.testBit i)
    ({c} : Set Bool)
  have hpmf_sing : ∀ (p : PMF Bool), (p.toOuterMeasure ({c} : Set Bool)).toReal = (p c).toReal := by
    intro p
    rw [toOuterMeasure_apply_toReal, Finset.sum_eq_single c]
    · simp
    · intro b _ hb; simp [hb]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hpmf_sing, hpmf_sing, uniform_bit_marginal hi c] at hsingle
  have habs : |((Q.map fun x : Fin (2 ^ n) => x.1.testBit i) c).toReal - 1 / 2| ≤ ε :=
    hsingle.trans hmap_dist
  exact ⟨habs, by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩

/-- **Von Neumann unbiasing (`main.tex:1292-1298`, `main.tex:1358-1361`)**:
For any Bernoulli coin `PMF.coin ρ` with `0 < ρ < 1`, the von Neumann extractor
(`Cslib.Probability.DDGTree.vonNeumann`) generates exact `PMF.uniformOfFintype Bool` with expected
flip count `(ρ (1 - ρ))⁻¹`. -/
theorem vonNeumann_unbiasing_exact {ρ : Set.Icc (0 : ℝ) 1}
    (hρ0 : 0 < (ρ : ℝ)) (hρ1 : (ρ : ℝ) < 1) :
    Cslib.Probability.DDGTree.vonNeumann.GeneratesWith
        (PMF.coin ρ) (PMF.uniformOfFintype Bool) ∧
      Cslib.Probability.DDGTree.vonNeumann.expectedFlipsWith (PMF.coin ρ) =
        ENNReal.ofReal ((ρ : ℝ) * (1 - ρ))⁻¹ :=
  ⟨Cslib.Probability.DDGTree.vonNeumann_generatesWith_coin hρ0 hρ1,
    Cslib.Probability.DDGTree.expectedFlipsWith_coin_vonNeumann hρ0 hρ1⟩

/-- Single-pair symmetry of von Neumann extraction (`main.tex:1296-1297`):
For any Bernoulli source `p : PMF Bool`, `P(0, 1) = P(1, 0) = p(1) · p(0)`. -/
theorem vonNeumann_single_pair_symmetric (p : PMF Bool) :
    prodPMF p p (false, true) = prodPMF p p (true, false) ∧
      (prodPMF p p (false, true)).toReal = (p true).toReal * (p false).toReal ∧
      (prodPMF p p (true, false)).toReal = (p true).toReal * (p false).toReal := by
  refine ⟨?_, ?_, ?_⟩
  · rw [prodPMF_apply, prodPMF_apply, mul_comm]
  · rw [prodPMF_apply, ENNReal.toReal_mul, mul_comm]
  · rw [prodPMF_apply, ENNReal.toReal_mul]

/-- **Rejection sampling exact uniformity (`main.tex:1299-1308`)** via CslibFrontier's dyadic
rejection sampler (`Cslib.Probability.dyadicFinRejectionSpec_generates` and
`uniformFinTree_generates`). -/
theorem rejection_sampling_dyadic_exact (R : ℕ) [NeZero R] :
    (Cslib.Probability.dyadicFinRejectionSpec R).toDDGTree.Generates
        (PMF.uniformOfFintype (Fin R)) ∧
      (Cslib.Probability.uniformFinTree R).Generates (PMF.uniformOfFintype (Fin R)) :=
  ⟨Cslib.Probability.dyadicFinRejectionSpec_generates R,
    Cslib.Probability.uniformFinTree_generates R⟩

/-- **Direct-cutoff rejection sampling (`main.tex:1302-1306`)**:
Drawing `v ~ Uniform(Fin (2 ^ B))` and accepting iff `v < R` (`1 ≤ R ≤ 2 ^ B`) has exact acceptance
probability `R / 2 ^ B` (note: not `⌊2 ^ B / R⌋ · R / 2 ^ B`, which is the acceptance probability
of the modulo-multiple cutoff formalized in `rejection_sampling_multiple_cutoff`), and conditioned
on acceptance every `r : Fin R` occurs with exact probability `1 / R`. -/
theorem rejection_sampling_direct_cutoff {B R : ℕ} (hR : 1 ≤ R) (hRB : R ≤ 2 ^ B) :
    let U := PMF.uniformOfFintype (Fin (2 ^ B))
    let A : Set (Fin (2 ^ B)) := {v | v.1 < R}
    (U.toOuterMeasure A).toReal = (R : ℝ) / ((2 ^ B : ℕ) : ℝ) ∧
      ∀ r : Fin R,
        (U ⟨r.1, lt_of_lt_of_le r.2 hRB⟩).toReal / (U.toOuterMeasure A).toReal = (R : ℝ)⁻¹ := by
  intro U A
  have hacc : (U.toOuterMeasure A).toReal = (R : ℝ) / ((2 ^ B : ℕ) : ℝ) := by
    rw [toOuterMeasure_apply_toReal]
    trans (∑ v : Fin (2 ^ B), if v.1 < R then ((2 ^ B : ℕ) : ℝ)⁻¹ else 0)
    · refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v.1 < R
      · have hm : v ∈ A := hv
        rw [ite_eq_left hm, ite_eq_left hv]
        simp [U, PMF.uniformOfFintype_apply]
      · have hm : v ∉ A := hv
        rw [ite_eq_right hm, ite_eq_right hv]
    · have hcard : (Finset.univ.filter fun v : Fin (2 ^ B) => v.1 < R).card = R := by
        have hbij :
            (Finset.univ.filter fun v : Fin (2 ^ B) => v.1 < R).card =
              (Finset.univ : Finset (Fin R)).card := by
          refine Finset.card_bij (fun v hv => ⟨v.1, (Finset.mem_filter.mp hv).2⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro u _ v _ huv; exact Fin.ext (congrArg (Fin.val (n := R)) huv)
          · intro r _
            exact ⟨⟨r.1, lt_of_lt_of_le r.2 hRB⟩, by simp [r.2], Fin.ext rfl⟩
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul, div_eq_mul_inv]
  refine ⟨hacc, fun r => ?_⟩
  rw [hacc]
  have hUr : (U ⟨r.1, lt_of_lt_of_le r.2 hRB⟩).toReal = ((2 ^ B : ℕ) : ℝ)⁻¹ := by
    simp [U, PMF.uniformOfFintype_apply]
  rw [hUr]
  have hRne : (R : ℝ) ≠ 0 := by positivity
  have hBne : ((2 ^ B : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hRne, hBne]

/-- **Modulo-multiple rejection sampling (`main.tex:1304`)**:
Drawing `v ~ Uniform(Fin (2 ^ B))`, accepting iff `v < ⌊2 ^ B / R⌋ · R`, and returning `v mod R`
achieves the exact acceptance probability `⌊2 ^ B / R⌋ · R / 2 ^ B` stated at `main.tex:1304`, and
conditioned on acceptance every residue `r : Fin R` occurs with exact probability `1 / R`. -/
theorem rejection_sampling_multiple_cutoff {B R : ℕ} (hR : 1 ≤ R) (hRB : R ≤ 2 ^ B) :
    let U := PMF.uniformOfFintype (Fin (2 ^ B))
    let q := 2 ^ B / R
    let M := q * R
    let A : Set (Fin (2 ^ B)) := {v | v.1 < M}
    (U.toOuterMeasure A).toReal = ((q : ℝ) * (R : ℝ)) / ((2 ^ B : ℕ) : ℝ) ∧
      ∀ r : Fin R,
        (U.toOuterMeasure {v : Fin (2 ^ B) | v.1 < M ∧ v.1 % R = r.1}).toReal /
            (U.toOuterMeasure A).toReal =
          (R : ℝ)⁻¹ := by
  intro U q M A
  have hR0 : 0 < R := by omega
  have hq0 : 0 < q := Nat.div_pos hRB hR0
  have hMB : M ≤ 2 ^ B := Nat.div_mul_le_self (2 ^ B) R
  have hacc : (U.toOuterMeasure A).toReal = ((q : ℝ) * (R : ℝ)) / ((2 ^ B : ℕ) : ℝ) := by
    have hM1 : 1 ≤ M := Nat.mul_pos hq0 hR0
    have h := (rejection_sampling_direct_cutoff hM1 hMB).1
    simpa [U, A, M, Nat.cast_mul] using h
  refine ⟨hacc, fun r => ?_⟩
  have hfiber :
      (U.toOuterMeasure {v : Fin (2 ^ B) | v.1 < M ∧ v.1 % R = r.1}).toReal =
        (q : ℝ) / ((2 ^ B : ℕ) : ℝ) := by
    rw [toOuterMeasure_apply_toReal]
    trans (∑ v : Fin (2 ^ B), if v.1 < M ∧ v.1 % R = r.1 then ((2 ^ B : ℕ) : ℝ)⁻¹ else 0)
    · refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v.1 < M ∧ v.1 % R = r.1
      · have hm : v ∈ {v : Fin (2 ^ B) | v.1 < M ∧ v.1 % R = r.1} := hv
        rw [ite_eq_left hm, ite_eq_left hv]
        simp [U, PMF.uniformOfFintype_apply]
      · have hm : v ∉ {v : Fin (2 ^ B) | v.1 < M ∧ v.1 % R = r.1} := hv
        rw [ite_eq_right hm, ite_eq_right hv]
    · have hcard :
          (Finset.univ.filter fun v : Fin (2 ^ B) => v.1 < M ∧ v.1 % R = r.1).card = q := by
        have hbij :
            (Finset.univ.filter fun v : Fin (2 ^ B) => v.1 < M ∧ v.1 % R = r.1).card =
              (Finset.univ : Finset (Fin q)).card := by
          refine Finset.card_bij
            (fun v hv => ⟨v.1 / R, by
              have hlt : v.1 < q * R := (Finset.mem_filter.mp hv).2.1
              exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro u hu v hv huv
            have hdu : u.1 / R = v.1 / R := congrArg (Fin.val (n := q)) huv
            have hmu : u.1 % R = r.1 := (Finset.mem_filter.mp hu).2.2
            have hmv : v.1 % R = r.1 := (Finset.mem_filter.mp hv).2.2
            exact Fin.ext (by
              have h1 := Nat.div_add_mod u.1 R
              have h2 := Nat.div_add_mod v.1 R
              rw [hdu, hmu, ← hmv] at h1
              omega)
          · intro k _
            have hltM : k.1 * R + r.1 < M := by
              have hk : k.1 + 1 ≤ q := k.2
              have h1 : (k.1 + 1) * R ≤ q * R := Nat.mul_le_mul_right R hk
              have hr : r.1 < R := r.2
              dsimp only [M]
              nlinarith
            have hltB : k.1 * R + r.1 < 2 ^ B := lt_of_lt_of_le hltM hMB
            refine ⟨⟨k.1 * R + r.1, hltB⟩, ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              refine ⟨hltM, ?_⟩
              rw [Nat.mul_add_mod_of_lt r.2]
            · ext
              simp only
              rw [mul_comm k.1 R, Nat.mul_add_div hR0, Nat.div_eq_of_lt r.2, add_zero]
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul, div_eq_mul_inv]
  rw [hfiber, hacc]
  have hqne : (q : ℝ) ≠ 0 := by positivity
  have hRne : (R : ℝ) ≠ 0 := by positivity
  have hBne : ((2 ^ B : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hqne, hRne, hBne]

/-! ### Refutations of Proposition 2 (`prop:independence`, `main.tex:1364-1378`) -/

/-- Norm preservation of `M_n^s |a⟩` for any computational basis state `|a⟩`. -/
theorem norm_qubitTransitionState (n s : ℕ) (a : Fin (2 ^ n)) :
    ‖matrixToCLM (qubitMixingLayer n ^ s) (ket a)‖ = 1 := by
  have hunit : (qubitMixingLayer n ^ s)ᴴ * qubitMixingLayer n ^ s = 1 := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ, Matrix.conjTranspose_mul]
      calc
        (qubitMixingLayer n)ᴴ * (qubitMixingLayer n ^ s)ᴴ *
            (qubitMixingLayer n ^ s * qubitMixingLayer n)
            = (qubitMixingLayer n)ᴴ * ((qubitMixingLayer n ^ s)ᴴ * qubitMixingLayer n ^ s) *
                qubitMixingLayer n := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [ih, Matrix.mul_one, qubitMixingLayer_unitary n]
  rw [norm_matrixToCLM_of_unitary hunit, norm_ket]

/-- Measurement transition kernel `P(b | a) = |⟨b | M_n^s | a⟩|²` after projective measurement
yields `a` and `s` additional mixing layers are applied without re-initialization. -/
noncomputable def qubitTransitionPMF (n s : ℕ) (a : Fin (2 ^ n)) : PMF (Fin (2 ^ n)) :=
  Cslib.Quantum.measure (matrixToCLM (qubitMixingLayer n ^ s) (ket a))
    (norm_qubitTransitionState n s a)

/-- Joint law of two consecutive measurements from the evolving qubit circuit: measure `|ψ_k⟩` to
obtain `v₁ = a`, evolve the collapsed state `|a⟩` by `s` mixing layers without re-initialization,
and measure again to obtain `v₂ = b` (`prop:independence`, `main.tex:1364-1378`). -/
noncomputable def qubitTwoStepJoint (n k s : ℕ) : PMF (Fin (2 ^ n) × Fin (2 ^ n)) :=
  (qubitOutputPMF n k).bind fun a => (qubitTransitionPMF n s a).map fun b => (a, b)

/-- Joint law of four consecutive measurements separated by `s` mixing layers without
re-initialization, used to model consecutive von Neumann pairs `(x₀, x₁)` and `(x₂, x₃)` drawn
from the continuously evolving qubit circuit (`main.tex:1366-1368`). -/
noncomputable def qubitFourStepJoint (n k s : ℕ) :
    PMF (Fin (2 ^ n) × Fin (2 ^ n) × Fin (2 ^ n) × Fin (2 ^ n)) :=
  (qubitOutputPMF n k).bind fun x0 =>
    (qubitTransitionPMF n s x0).bind fun x1 =>
      (qubitTransitionPMF n s x1).bind fun x2 =>
        (qubitTransitionPMF n s x2).map fun x3 => (x0, x1, x2, x3)

/-- Exact Fourier eigenvalues of `M_2` on `Fin 4`: `(1, -1, -1, -i)`. -/
private lemma qubitFourierEig_two (x : Fin 4) :
    qubitFourierEig 2 x =
      match x.1 with
      | 0 => 1
      | 1 => -1
      | 2 => -1
      | _ => -Complex.I := by
  have hphi : ∀ y : Fin 4, qubitPhaseAngle 2 y = if y.1 = 3 then Real.pi / 2 else 0 := by
    intro y
    rw [qubitPhaseAngle_apply]
    fin_cases y <;>
      simp [Fin.sum_univ_two, Nat.testBit, Nat.shiftRight_eq_div_pow]
    ring
  rw [qubitFourierEig_apply]
  fin_cases x
  · simp
  · simp [hphi]
  · simp [hphi]
  · simp only [hphi, ↓reduceIte]
    have hne : (⟨3, by omega⟩ : Fin 4) ≠ ⟨0, by omega⟩ := by decide
    simp only [hne, ↓reduceIte]
    have harg : Complex.I * (((Real.pi / 2 : ℝ) : ℂ)) = (Real.pi / 2 : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_div_two_mul_I]

/-- Exact amplitude formula for `M_n^s |a⟩` in the computational basis. -/
private lemma qubitTransition_ofLp_eq (n s : ℕ) (a b : Fin (2 ^ n)) :
    (matrixToCLM (qubitMixingLayer n ^ s) (ket a)).ofLp b =
      ((2 ^ n : ℕ) : ℂ)⁻¹ *
        ∑ x : Fin (2 ^ n),
          Complex.exp (-2 * Real.pi * Complex.I * ((x.1 * b.1 : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((a.1 * x.1 : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
            qubitFourierEig n x ^ s := by
  rw [matrixToCLM_apply_ofLp, qubitMixingLayer_pow, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hqa : ∀ x : Fin (2 ^ n),
      (qftMatrix (2 ^ n) *ᵥ (ket a).ofLp) x =
        ((Real.sqrt (2 ^ n : ℕ) : ℝ) : ℂ)⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * ((a.1 * x.1 : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ)) := by
    intro x
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single a]
    · simp [qftMatrix_apply, ket_apply]
    · intro j _ hj; simp [ket_apply, hj]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [Matrix.mulVec, dotProduct]
  simp_rw [Matrix.mulVec_diagonal, hqa, Matrix.conjTranspose_apply, qftMatrix_apply,
    RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj]
  have hsq : (((Real.sqrt (2 ^ n : ℕ) : ℝ) : ℂ)⁻¹) * (((Real.sqrt (2 ^ n : ℕ) : ℝ) : ℂ)⁻¹) =
      ((2 ^ n : ℕ) : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_natCast]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hconj :
      (starRingEnd ℂ) (2 * Real.pi * Complex.I * ((b.1 * x.1 : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ)) =
        -2 * Real.pi * Complex.I * ((x.1 * b.1 : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ) := by
    simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Nat.mul_comm]
  rw [hconj]
  calc
    (((Real.sqrt (2 ^ n : ℕ) : ℝ) : ℂ)⁻¹ *
          Complex.exp (-2 * Real.pi * Complex.I * ((x.1 * b.1 : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ))) *
        (qubitFourierEig n x ^ s *
          (((Real.sqrt (2 ^ n : ℕ) : ℝ) : ℂ)⁻¹ *
            Complex.exp (2 * Real.pi * Complex.I * ((a.1 * x.1 : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ))))
        = ((((Real.sqrt (2 ^ n : ℕ) : ℝ) : ℂ)⁻¹) * (((Real.sqrt (2 ^ n : ℕ) : ℝ) : ℂ)⁻¹)) *
            (Complex.exp (-2 * Real.pi * Complex.I * ((x.1 * b.1 : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
              Complex.exp (2 * Real.pi * Complex.I * ((a.1 * x.1 : ℕ) : ℂ) / ((2 ^ n : ℕ) : ℂ)) *
              qubitFourierEig n x ^ s) := by ring
    _ = _ := by rw [hsq]

private lemma exp_quarter_turn (m : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (4 : ℂ)) = Complex.I ^ m := by
  have h : 2 * Real.pi * Complex.I * (m : ℂ) / (4 : ℂ) =
      (m : ℂ) * (Real.pi / 2 * Complex.I) := by ring
  rw [h, Complex.exp_int_mul, Complex.exp_pi_div_two_mul_I]

private lemma I_zpow_mod (m : ℤ) :
    Complex.I ^ m =
      match (m % 4).toNat with
      | 0 => 1
      | 1 => Complex.I
      | 2 => -1
      | _ => -Complex.I := by
  have hdiv : m = 4 * (m / 4) + m % 4 := (Int.mul_ediv_add_emod m 4).symm
  have h4 : (Complex.I : ℂ) ^ (4 : ℤ) = 1 := by
    norm_cast; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
  have hrem : 0 ≤ m % 4 ∧ m % 4 < 4 :=
    ⟨Int.emod_nonneg m (by decide), Int.emod_lt_of_pos m (by decide)⟩
  rw [hdiv, zpow_add₀ Complex.I_ne_zero, zpow_mul, h4, one_zpow, one_mul]
  have hcas : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases hcas with h0 | h1 | h2 | h3
  · rw [h0]; simp
  · rw [h1]; simp
  · rw [h2]; norm_cast; simp [Complex.I_sq]
  · rw [h3]; norm_cast; simp [pow_succ]

/-- For `n = 2` and `k = 2`, the ideal qubit circuit reaches **exact** uniformity `Q_2 = U`
(so `‖Q_2 - U‖_TV = 0`). -/
theorem qubitOutputPMF_two_k2_eq_uniform :
    qubitOutputPMF 2 2 = PMF.uniformOfFintype (Fin 4) := by
  ext y
  rw [qubitOutputPMF_apply]
  change ENNReal.ofReal (‖(qubitState 2 2).ofLp y‖ ^ 2) = (PMF.uniformOfFintype (Fin 4)) y
  rw [PMF.uniformOfFintype_apply, Fintype.card_fin]
  have hamp : ‖(qubitState 2 2).ofLp y‖ ^ 2 = 1 / 4 := by
    rw [qubitState_ofLp_eq]
    have hpow4 : ((2 ^ 2 : ℕ) : ℂ) = (4 : ℂ) := by norm_num
    rw [hpow4]
    change ‖(4 : ℂ)⁻¹ *
      ∑ x : Fin 4,
        Complex.exp (-2 * Real.pi * Complex.I * ((x.1 * y.1 : ℕ) : ℂ) / (4 : ℂ)) *
          qubitFourierEig 2 x ^ 2‖ ^ 2 = 1 / 4
    rw [Fin.sum_univ_four]
    have he0 : qubitFourierEig 2 0 ^ 2 = 1 := by rw [qubitFourierEig_two]; norm_num
    have he1 : qubitFourierEig 2 1 ^ 2 = 1 := by rw [qubitFourierEig_two]; norm_num
    have he2 : qubitFourierEig 2 2 ^ 2 = 1 := by rw [qubitFourierEig_two]; norm_num
    have he3 : qubitFourierEig 2 3 ^ 2 = -1 := by
      rw [qubitFourierEig_two]; simp [Complex.I_sq]
    rw [he0, he1, he2, he3]
    have hphase : ∀ (x : ℕ),
        Complex.exp (-2 * Real.pi * Complex.I * ((x * y.1 : ℕ) : ℂ) / (4 : ℂ)) =
          Complex.I ^ (-(x * y.1 : ℤ)) := by
      intro x
      have h : -2 * Real.pi * Complex.I * ((x * y.1 : ℕ) : ℂ) / (4 : ℂ) =
          2 * Real.pi * Complex.I * ((-(x * y.1 : ℤ) : ℤ) : ℂ) / (4 : ℂ) := by
        push_cast; ring
      rw [h, exp_quarter_turn]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, hphase]
    simp_rw [I_zpow_mod]
    fin_cases y <;>
      · simp only [Fin.isValue]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        norm_num
  rw [hamp]
  rw [show ((4 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 4 : ℝ) by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num]

/-- Exact 1-layer transition probabilities of `M_2` on `Fin 4`:
`P(b | a) = 5/8` if `b ≡ a + 1 (mod 4)`, and `1/8` otherwise. -/
theorem qubitTransitionPMF_two_one (a b : Fin 4) :
    (qubitTransitionPMF 2 1 a b).toReal = if b.1 = (a.1 + 1) % 4 then 5 / 8 else 1 / 8 := by
  rw [qubitTransitionPMF, Cslib.Quantum.measure_apply, ENNReal.toReal_ofReal (sq_nonneg _),
    qubitTransition_ofLp_eq]
  have hpow4 : ((2 ^ 2 : ℕ) : ℂ) = (4 : ℂ) := by norm_num
  rw [hpow4]
  change ‖(4 : ℂ)⁻¹ *
      ∑ x : Fin 4,
        Complex.exp (-2 * Real.pi * Complex.I * ((x.1 * b.1 : ℕ) : ℂ) / (4 : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((a.1 * x.1 : ℕ) : ℂ) / (4 : ℂ)) *
          qubitFourierEig 2 x ^ 1‖ ^ 2 = _
  rw [Fin.sum_univ_four]
  have hcomb : ∀ x : ℕ,
      Complex.exp (-2 * Real.pi * Complex.I * ((x * b.1 : ℕ) : ℂ) / (4 : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((a.1 * x : ℕ) : ℂ) / (4 : ℂ)) =
      Complex.I ^ ((x : ℤ) * ((a.1 : ℤ) - (b.1 : ℤ))) := by
    intro x
    rw [← Complex.exp_add]
    have h : -2 * Real.pi * Complex.I * ((x * b.1 : ℕ) : ℂ) / (4 : ℂ) +
        2 * Real.pi * Complex.I * ((a.1 * x : ℕ) : ℂ) / (4 : ℂ) =
      2 * Real.pi * Complex.I * (((x : ℤ) * ((a.1 : ℤ) - (b.1 : ℤ)) : ℤ) : ℂ) / (4 : ℂ) := by
      push_cast; ring
    rw [h, exp_quarter_turn]
  simp only [pow_one, qubitFourierEig_two, Fin.isValue, Fin.val_zero, Fin.val_one,
    Fin.val_two, hcomb]
  simp_rw [I_zpow_mod]
  fin_cases a <;> fin_cases b <;>
    · simp only [Fin.isValue]
      norm_num
      rw [mul_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      norm_num

/-- **Disproof of Proposition 2 (`prop:independence`, `main.tex:1364-1378`), `s = 0`**:
At `n = 2, k = 2`, the state `|ψ_2⟩` has exact uniform distribution (`ε = 0`), yet measuring twice
with `0` layers between draws yields `|Pr(0, 0) - Pr(0) Pr(0)| = 3 / 16 > 0 = 2 ε`. -/
theorem independence_qubit_zero_layers_refuted :
    let P : PMF (Fin 4 × Fin 4) := qubitTwoStepJoint 2 2 0
    dist (qubitOutputPMF 2 2) (PMF.uniformOfFintype (Fin 4)) = 0 ∧
      |(P (0, 0)).toReal - ((P.map Prod.fst) 0).toReal * ((P.map Prod.snd) 0).toReal| = 3 / 16 ∧
      2 * dist (qubitOutputPMF 2 2) (PMF.uniformOfFintype (Fin 4)) <
        |(P (0, 0)).toReal - ((P.map Prod.fst) 0).toReal * ((P.map Prod.snd) 0).toReal| := by
  intro P
  have hdist0 : dist (qubitOutputPMF 2 2) (PMF.uniformOfFintype (Fin 4)) = 0 := by
    rw [qubitOutputPMF_two_k2_eq_uniform, dist_self]
  have htrans0 : ∀ a : Fin 4, qubitTransitionPMF 2 0 a = PMF.pure a := by
    intro a
    ext b
    rw [qubitTransitionPMF, Cslib.Quantum.measure_apply, PMF.pure_apply]
    have hst : (matrixToCLM (qubitMixingLayer 2 ^ 0) (ket a)).ofLp b = (ket a).ofLp b := by
      simp [matrixToCLM_apply_ofLp]
    rw [hst, ket_apply]
    by_cases hba : b = a
    · subst hba; simp
    · simp [hba]
  have hP_apply : ∀ a b : Fin 4, P (a, b) = if a = b then (4 : ℝ≥0∞)⁻¹ else 0 := by
    intro a b
    dsimp only [P, qubitTwoStepJoint]
    rw [qubitOutputPMF_two_k2_eq_uniform, PMF.bind_apply]
    change ∑' x : Fin 4,
        (PMF.uniformOfFintype (Fin 4)) x * ((qubitTransitionPMF 2 0 x).map fun y => (x, y)) (a, b) =
      if a = b then (4 : ℝ≥0∞)⁻¹ else 0
    have hmap_pure : ∀ x : Fin (2 ^ 2),
        ((PMF.pure x).map fun y : Fin (2 ^ 2) => (x, y)) (a, b) =
          if (a, b) = (x, x) then 1 else 0 := by
      intro x
      rw [PMF.map_apply, tsum_eq_single x]
      · simp
      · intro y hy; rw [PMF.pure_apply, ite_eq_right hy, ite_self]
    rw [tsum_eq_single a]
    · rw [htrans0, hmap_pure a, PMF.uniformOfFintype_apply, Fintype.card_fin]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : (a, b) ≠ (a, a) := fun h => hab (congrArg Prod.snd h).symm
        simp [hab, hne]
    · intro x hx
      rw [htrans0, hmap_pure x]
      have hne : (a, b) ≠ (x, x) := fun h => hx (congrArg Prod.fst h).symm
      simp [hne]
  have hfst : P.map Prod.fst = PMF.uniformOfFintype (Fin 4) := by
    ext a
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp_rw [hP_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single a]
      · simp [PMF.uniformOfFintype_apply]
      · intro b _ hb; simp [Ne.symm hb]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · intro x _ hx
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [Ne.symm hx]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hsnd : P.map Prod.snd = PMF.uniformOfFintype (Fin 4) := by
    ext b
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    simp_rw [hP_apply]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single b]
      · simp [PMF.uniformOfFintype_apply]
      · intro y _ hy; simp [Ne.symm hy]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · intro x _ hx
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hxy : x = y
      · subst hxy; simp [Ne.symm hx]
      · simp [hxy]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hcov :
      |(P (0, 0)).toReal - ((P.map Prod.fst) 0).toReal * ((P.map Prod.snd) 0).toReal| = 3 / 16 := by
    rw [hP_apply, hfst, hsnd]
    simp only [↓reduceIte, PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    norm_num
  exact ⟨hdist0, hcov, by rw [hdist0, hcov]; norm_num⟩

/-- **Disproof of Proposition 2 (`prop:independence`, `main.tex:1364-1378`), `s = 1` layer**:
At `n = 2, k = 2`, applying `1` full mixing layer `M_2` between measurements keeps **both**
marginals exact uniform `U` (`ε = 0` at both draws!), yet the outputs remain correlated:
`|Pr(v₁ = 0, v₂ = 1) - Pr(v₁ = 0) Pr(v₂ = 1)| = 3 / 32 > 0 = 2 ε`. -/
theorem independence_qubit_one_layer_refuted :
    let P : PMF (Fin 4 × Fin 4) := qubitTwoStepJoint 2 2 1
    P.map Prod.fst = PMF.uniformOfFintype (Fin 4) ∧
      P.map Prod.snd = PMF.uniformOfFintype (Fin 4) ∧
      |(P (0, 1)).toReal - ((P.map Prod.fst) 0).toReal * ((P.map Prod.snd) 1).toReal| = 3 / 32 ∧
      2 * dist (P.map Prod.fst) (PMF.uniformOfFintype (Fin 4)) <
        |(P (0, 1)).toReal - ((P.map Prod.fst) 0).toReal * ((P.map Prod.snd) 1).toReal| := by
  intro P
  have hP_apply : ∀ a b : Fin 4,
      (P (a, b)).toReal = (1 / 4 : ℝ) * (if b.1 = (a.1 + 1) % 4 then 5 / 8 else 1 / 8) := by
    intro a b
    dsimp only [P, qubitTwoStepJoint]
    rw [qubitOutputPMF_two_k2_eq_uniform, PMF.bind_apply]
    change (∑' x : Fin 4,
        (PMF.uniformOfFintype (Fin 4)) x *
          ((qubitTransitionPMF 2 1 x).map fun y => (x, y)) (a, b)).toReal = _
    rw [tsum_eq_single a]
    · let b' : Fin (2 ^ 2) := ⟨b.1, b.2⟩
      rw [PMF.map_apply, tsum_eq_single b']
      · have hbb' : (a, b) = (a, b') := rfl
        rw [ite_eq_left hbb']
        simp only [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, Fintype.card_fin,
          ENNReal.toReal_inv, ENNReal.toReal_natCast, qubitTransitionPMF_two_one, one_div]
        norm_num
        rfl
      · intro y hy
        have hne : (a, b) ≠ (a, y) := fun h => hy (congrArg Prod.snd h).symm
        rw [ite_eq_right hne]
    · intro x hx
      have h0 : ((qubitTransitionPMF 2 1 x).map fun y => (x, y)) (a, b) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun y _ => ?_
        have hne : (a, b) ≠ (x, y) := fun h => hx (congrArg Prod.fst h).symm
        rw [ite_eq_right hne]
      rw [h0, mul_zero]
  have hfst : P.map Prod.fst = PMF.uniformOfFintype (Fin 4) := by
    ext a
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun p _ => by split_ifs <;> simp [PMF.apply_ne_top], Fintype.sum_prod_type]
    trans (∑ x : Fin 4, ∑ y : Fin 4, if a = x then (P (x, y)).toReal else 0)
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases h : a = x
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, ENNReal.toReal_zero]
    · rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte, hP_apply, Fin.sum_univ_four]
        rw [PMF.uniformOfFintype_apply, Fintype.card_fin]
        fin_cases a <;> norm_num
      · intro x _ hx; simp [Ne.symm hx]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hsnd : P.map Prod.snd = PMF.uniformOfFintype (Fin 4) := by
    ext b
    rw [← ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun p _ => by split_ifs <;> simp [PMF.apply_ne_top], Fintype.sum_prod_type]
    trans (∑ x : Fin 4, ∑ y : Fin 4, if b = y then (P (x, y)).toReal else 0)
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases h : b = y
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h, ENNReal.toReal_zero]
    · have hinner : ∀ x : Fin 4,
          ∑ y : Fin 4, (if b = y then (P (x, y)).toReal else 0) = (P (x, b)).toReal := by
        intro x
        rw [Finset.sum_eq_single b]
        · simp
        · intro y _ hy; simp [Ne.symm hy]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      simp_rw [hinner, hP_apply, Fin.sum_univ_four]
      rw [PMF.uniformOfFintype_apply, Fintype.card_fin]
      fin_cases b <;> norm_num
  have hcov :
      |(P (0, 1)).toReal - ((P.map Prod.fst) 0).toReal * ((P.map Prod.snd) 1).toReal| = 3 / 32 := by
    rw [hP_apply, hfst, hsnd]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, PMF.uniformOfFintype_apply, Fintype.card_fin,
      ENNReal.toReal_inv]
    norm_num
  exact ⟨hfst, hsnd, hcov, by rw [hcov, hfst, dist_self]; norm_num⟩

/-- **Disproof of Proposition 2 (`prop:independence`, `main.tex:1364-1378`) under literal
von Neumann extraction on the continuously evolving qubit circuit**:
On the `n = 2` qubit circuit started at `|ψ_2⟩` (`Q_2 = U`, exact `ε = 0`) and evolved by `1`
mixing layer `M_2` between consecutive measurements `(x₀, x₁, x₂, x₃)` (so every single
measurement marginal is exact uniform `U`), consider the von Neumann pair extractor applied to
the least-significant bits `(x₀ % 2, x₁ % 2)` and `(x₂ % 2, x₃ % 2)`:
- Both pairs are accepted (`x₀ % 2 ≠ x₁ % 2` and `x₂ % 2 ≠ x₃ % 2`) with probability `9 / 16`;
- Conditioned on acceptance, `Pr(v₁ = 0) = 1/2`, `Pr(v₂ = 0) = 1/2`, yet
  `Pr(v₁ = 0, v₂ = 0) = 3 / 8`, giving covariance `|3/8 - 1/4| = 1 / 8 > 0 = 2 ε`. -/
theorem independence_vonNeumann_evolving_refuted :
    let P : PMF (Fin 4 × Fin 4 × Fin 4 × Fin 4) := qubitFourStepJoint 2 2 1
    let E_acc : Set (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
      {x | x.1.1 % 2 ≠ x.2.1.1 % 2 ∧ x.2.2.1.1 % 2 ≠ x.2.2.2.1 % 2}
    let E_v1 : Set (Fin 4 × Fin 4 × Fin 4 × Fin 4) := {x | x ∈ E_acc ∧ x.1.1 % 2 = 0}
    let E_v2 : Set (Fin 4 × Fin 4 × Fin 4 × Fin 4) := {x | x ∈ E_acc ∧ x.2.2.1.1 % 2 = 0}
    let E_both : Set (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
      {x | x ∈ E_acc ∧ x.1.1 % 2 = 0 ∧ x.2.2.1.1 % 2 = 0}
    dist (qubitOutputPMF 2 2) (PMF.uniformOfFintype (Fin 4)) = 0 ∧
      (P.toOuterMeasure E_acc).toReal = 9 / 16 ∧
      |(P.toOuterMeasure E_both).toReal / (P.toOuterMeasure E_acc).toReal -
        ((P.toOuterMeasure E_v1).toReal / (P.toOuterMeasure E_acc).toReal) *
        ((P.toOuterMeasure E_v2).toReal / (P.toOuterMeasure E_acc).toReal)| = 1 / 8 ∧
      2 * dist (qubitOutputPMF 2 2) (PMF.uniformOfFintype (Fin 4)) <
        |(P.toOuterMeasure E_both).toReal / (P.toOuterMeasure E_acc).toReal -
          ((P.toOuterMeasure E_v1).toReal / (P.toOuterMeasure E_acc).toReal) *
          ((P.toOuterMeasure E_v2).toReal / (P.toOuterMeasure E_acc).toReal)| := by
  intro P E_acc E_v1 E_v2 E_both
  have hdist0 : dist (qubitOutputPMF 2 2) (PMF.uniformOfFintype (Fin 4)) = 0 := by
    rw [qubitOutputPMF_two_k2_eq_uniform, dist_self]
  let tr : Fin 4 → Fin 4 → ℝ := fun a b => if b.1 = (a.1 + 1) % 4 then 5 / 8 else 1 / 8
  have hP_apply : ∀ x : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      (P x).toReal = (1 / 4 : ℝ) * tr x.1 x.2.1 * tr x.2.1 x.2.2.1 * tr x.2.2.1 x.2.2.2 := by
    rintro ⟨x0, x1, x2, x3⟩
    dsimp only [P, qubitFourStepJoint]
    rw [qubitOutputPMF_two_k2_eq_uniform, PMF.bind_apply]
    change (∑' y0 : Fin 4, (PMF.uniformOfFintype (Fin 4)) y0 *
        ((qubitTransitionPMF 2 1 y0).bind fun y1 =>
          (qubitTransitionPMF 2 1 y1).bind fun y2 =>
            (qubitTransitionPMF 2 1 y2).map fun y3 => (y0, y1, y2, y3)) (x0, x1, x2, x3)).toReal = _
    rw [tsum_eq_single x0]
    · rw [PMF.bind_apply]
      change ((PMF.uniformOfFintype (Fin 4)) x0 *
          ∑' y1 : Fin 4, qubitTransitionPMF 2 1 x0 y1 *
            ((qubitTransitionPMF 2 1 y1).bind fun y2 =>
              (qubitTransitionPMF 2 1 y2).map fun y3 => (x0, y1, y2, y3))
              (x0, x1, x2, x3)).toReal = _
      rw [tsum_eq_single x1]
      · rw [PMF.bind_apply]
        change ((PMF.uniformOfFintype (Fin 4)) x0 *
            (qubitTransitionPMF 2 1 x0 x1 *
              ∑' y2 : Fin 4, qubitTransitionPMF 2 1 x1 y2 *
                ((qubitTransitionPMF 2 1 y2).map fun y3 => (x0, x1, y2, y3))
                  (x0, x1, x2, x3))).toReal = _
        rw [tsum_eq_single x2]
        · let x3' : Fin (2 ^ 2) := ⟨x3.1, x3.2⟩
          rw [PMF.map_apply, tsum_eq_single x3']
          · have hx3' : (x0, x1, x2, x3) = (x0, x1, x2, x3') := rfl
            rw [ite_eq_left hx3']
            simp only [ENNReal.toReal_mul, PMF.uniformOfFintype_apply,
              Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast,
              qubitTransitionPMF_two_one, tr, one_div, mul_assoc]
            norm_num
            rfl
          · intro y3 hy3
            have hne : (x0, x1, x2, x3) ≠ (x0, x1, x2, y3) := by
              intro h; exact hy3 (congrArg (fun t => t.2.2.2) h).symm
            rw [ite_eq_right hne]
        · intro y2 hy2
          have h0 : ((qubitTransitionPMF 2 1 y2).map fun y3 => (x0, x1, y2, y3))
              (x0, x1, x2, x3) = 0 := by
            rw [PMF.map_apply, tsum_fintype]
            refine Finset.sum_eq_zero fun y3 _ => ?_
            have hne : (x0, x1, x2, x3) ≠ (x0, x1, y2, y3) := by
              intro h; exact hy2 (congrArg (fun t => t.2.2.1) h).symm
            simp [hne]
          rw [h0, mul_zero]
      · intro y1 hy1
        have h0 : ((qubitTransitionPMF 2 1 y1).bind fun y2 =>
            (qubitTransitionPMF 2 1 y2).map fun y3 => (x0, y1, y2, y3)) (x0, x1, x2, x3) = 0 := by
          rw [PMF.bind_apply, tsum_fintype]
          refine Finset.sum_eq_zero fun y2 _ => ?_
          have hm : ((qubitTransitionPMF 2 1 y2).map fun y3 => (x0, y1, y2, y3))
              (x0, x1, x2, x3) = 0 := by
            rw [PMF.map_apply, tsum_fintype]
            refine Finset.sum_eq_zero fun y3 _ => ?_
            have hne : (x0, x1, x2, x3) ≠ (x0, y1, y2, y3) := by
              intro h; exact hy1 (congrArg (fun t => t.2.1) h).symm
            simp [hne]
          rw [hm, mul_zero]
        rw [h0, mul_zero]
    · intro y0 hy0
      have h0 : ((qubitTransitionPMF 2 1 y0).bind fun y1 =>
          (qubitTransitionPMF 2 1 y1).bind fun y2 =>
            (qubitTransitionPMF 2 1 y2).map fun y3 => (y0, y1, y2, y3)) (x0, x1, x2, x3) = 0 := by
        rw [PMF.bind_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun y1 _ => ?_
        have hm1 : ((qubitTransitionPMF 2 1 y1).bind fun y2 =>
            (qubitTransitionPMF 2 1 y2).map fun y3 => (y0, y1, y2, y3)) (x0, x1, x2, x3) = 0 := by
          rw [PMF.bind_apply, tsum_fintype]
          refine Finset.sum_eq_zero fun y2 _ => ?_
          have hm2 : ((qubitTransitionPMF 2 1 y2).map fun y3 => (y0, y1, y2, y3))
              (x0, x1, x2, x3) = 0 := by
            rw [PMF.map_apply, tsum_fintype]
            refine Finset.sum_eq_zero fun y3 _ => ?_
            have hne : (x0, x1, x2, x3) ≠ (y0, y1, y2, y3) := by
              intro h; exact hy0 (congrArg Prod.fst h).symm
            simp [hne]
          rw [hm2, mul_zero]
        rw [hm1, mul_zero]
      rw [h0, mul_zero]
  have hflip : ∀ a : Fin 4,
      (∑ b : Fin 4, if a.1 % 2 ≠ b.1 % 2 then tr a b else 0) = 3 / 4 := by
    intro a; rw [Fin.sum_univ_four]; fin_cases a <;> simp [tr] <;> norm_num
  have hsame : ∀ a : Fin 4,
      (∑ b : Fin 4, if a.1 % 2 = b.1 % 2 then tr a b else 0) = 1 / 4 := by
    intro a; rw [Fin.sum_univ_four]; fin_cases a <;> simp [tr] <;> norm_num
  have hsum_step : ∀ (f : Fin 4 → ℝ),
      (∑ x : Fin 4 × Fin 4 × Fin 4 × Fin 4,
          if x.1.1 % 2 ≠ x.2.1.1 % 2 ∧ x.2.2.1.1 % 2 ≠ x.2.2.2.1 % 2 then
            (P x).toReal * f x.1
          else 0) =
        (9 / 16 : ℝ) * ((1 / 4 : ℝ) * ∑ x0 : Fin 4, f x0) := by
    intro f
    simp_rw [Fintype.sum_prod_type, hP_apply]
    have hinner3 : ∀ x0 x1 x2 : Fin 4,
        (∑ x3 : Fin 4,
          if x0.1 % 2 ≠ x1.1 % 2 ∧ x2.1 % 2 ≠ x3.1 % 2 then
            (1 / 4 : ℝ) * tr x0 x1 * tr x1 x2 * tr x2 x3 * f x0
          else 0) =
        (if x0.1 % 2 ≠ x1.1 % 2 then
          (1 / 4 : ℝ) * tr x0 x1 * tr x1 x2 * f x0 else 0) * (3 / 4) := by
      intro x0 x1 x2
      by_cases h01 : x0.1 % 2 ≠ x1.1 % 2
      · rw [ite_eq_left h01]
        have hfac : ∀ x3 : Fin 4,
            (if x0.1 % 2 ≠ x1.1 % 2 ∧ x2.1 % 2 ≠ x3.1 % 2 then
              (1 / 4 : ℝ) * tr x0 x1 * tr x1 x2 * tr x2 x3 * f x0 else 0) =
            ((1 / 4 : ℝ) * tr x0 x1 * tr x1 x2 * f x0) *
              (if x2.1 % 2 ≠ x3.1 % 2 then tr x2 x3 else 0) := by
          intro x3
          by_cases h23 : x2.1 % 2 ≠ x3.1 % 2
          · rw [ite_eq_left ⟨h01, h23⟩, ite_eq_left h23]; ring
          · rw [ite_eq_right (fun hc => h23 hc.2), ite_eq_right h23, mul_zero]
        simp_rw [hfac, ← Finset.mul_sum, hflip x2]
      · rw [ite_eq_right h01, zero_mul]
        refine Finset.sum_eq_zero fun x3 _ => ?_
        rw [ite_eq_right (fun hc => h01 hc.1)]
    simp_rw [hinner3]
    have hinner2 : ∀ x0 x1 : Fin 4,
        (∑ x2 : Fin 4,
          (if x0.1 % 2 ≠ x1.1 % 2 then (1 / 4 : ℝ) * tr x0 x1 * tr x1 x2 * f x0 else 0) *
            (3 / 4)) =
        (if x0.1 % 2 ≠ x1.1 % 2 then (1 / 4 : ℝ) * tr x0 x1 * f x0 else 0) * (3 / 4) := by
      intro x0 x1
      by_cases h01 : x0.1 % 2 ≠ x1.1 % 2
      · simp_rw [ite_eq_left h01]
        have htr1 : ∑ x2 : Fin 4, tr x1 x2 = 1 := by
          rw [Fin.sum_univ_four]; fin_cases x1 <;> simp [tr] <;> norm_num
        have hfac : ∀ x2 : Fin 4,
            (1 / 4 : ℝ) * tr x0 x1 * tr x1 x2 * f x0 * (3 / 4) =
              ((1 / 4 : ℝ) * tr x0 x1 * f x0 * (3 / 4)) * tr x1 x2 := fun _ => by ring
        simp_rw [hfac, ← Finset.mul_sum, htr1, mul_one]
      · simp_rw [ite_eq_right h01, zero_mul, Finset.sum_const_zero]
    simp_rw [hinner2]
    have hinner1 : ∀ x0 : Fin 4,
        (∑ x1 : Fin 4,
          (if x0.1 % 2 ≠ x1.1 % 2 then (1 / 4 : ℝ) * tr x0 x1 * f x0 else 0) * (3 / 4)) =
        (9 / 16 : ℝ) * ((1 / 4 : ℝ) * f x0) := by
      intro x0
      have hfac : ∀ x1 : Fin 4,
          (if x0.1 % 2 ≠ x1.1 % 2 then (1 / 4 : ℝ) * tr x0 x1 * f x0 else 0) * (3 / 4) =
            ((3 / 4 : ℝ) * ((1 / 4 : ℝ) * f x0)) *
              (if x0.1 % 2 ≠ x1.1 % 2 then tr x0 x1 else 0) := by
        intro x1; split_ifs <;> ring
      simp_rw [hfac, ← Finset.mul_sum, hflip x0]
      ring
    simp_rw [hinner1, ← Finset.mul_sum]
  have hacc : (P.toOuterMeasure E_acc).toReal = 9 / 16 := by
    rw [toOuterMeasure_apply_toReal]
    have h := hsum_step (fun _ => (1 : ℝ))
    trans (∑ x : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      if x.1.1 % 2 ≠ x.2.1.1 % 2 ∧ x.2.2.1.1 % 2 ≠ x.2.2.2.1 % 2 then (P x).toReal * 1 else 0)
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x.1.1 % 2 ≠ x.2.1.1 % 2 ∧ x.2.2.1.1 % 2 ≠ x.2.2.2.1 % 2
      · have hm : x ∈ E_acc := hx
        rw [ite_eq_left hm, ite_eq_left hx, mul_one]
      · have hm : x ∉ E_acc := hx
        rw [ite_eq_right hm, ite_eq_right hx]
    · rw [h]; norm_num
  have hv1 : (P.toOuterMeasure E_v1).toReal = 9 / 32 := by
    rw [toOuterMeasure_apply_toReal]
    have h := hsum_step (fun x0 => if x0.1 % 2 = 0 then (1 : ℝ) else 0)
    trans (∑ x : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      if x.1.1 % 2 ≠ x.2.1.1 % 2 ∧ x.2.2.1.1 % 2 ≠ x.2.2.2.1 % 2 then
        (P x).toReal * (if x.1.1 % 2 = 0 then 1 else 0) else 0)
    · refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h1 : x.1.1 % 2 ≠ x.2.1.1 % 2 ∧ x.2.2.1.1 % 2 ≠ x.2.2.2.1 % 2
      · by_cases h2 : x.1.1 % 2 = 0
        · have hm : x ∈ E_v1 := ⟨h1, h2⟩
          rw [ite_eq_left hm, ite_eq_left h1, ite_eq_left h2, mul_one]
        · have hm : x ∉ E_v1 := fun hc => h2 hc.2
          rw [ite_eq_right hm, ite_eq_left h1, ite_eq_right h2, mul_zero]
      · have hm : x ∉ E_v1 := fun hc => h1 hc.1
        rw [ite_eq_right hm, ite_eq_right h1]
    · rw [h, Fin.sum_univ_four]; norm_num
  have hboth : (P.toOuterMeasure E_both).toReal = 27 / 128 := by
    rw [toOuterMeasure_apply_toReal]
    trans (∑ x0 : Fin 4, ∑ x1 : Fin 4, ∑ x2 : Fin 4, ∑ x3 : Fin 4,
      if (x0.1 % 2 = 0 ∧ x1.1 % 2 = 1) ∧ (x2.1 % 2 = 0 ∧ x3.1 % 2 = 1) then
        (1 / 4 : ℝ) * tr x0 x1 * tr x1 x2 * tr x2 x3 else 0)
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x0 _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x1 _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun x3 _ => ?_
      rw [hP_apply]
      have hiff :
          ((x0.1 % 2 ≠ x1.1 % 2 ∧ x2.1 % 2 ≠ x3.1 % 2) ∧ x0.1 % 2 = 0 ∧ x2.1 % 2 = 0) ↔
            ((x0.1 % 2 = 0 ∧ x1.1 % 2 = 1) ∧ (x2.1 % 2 = 0 ∧ x3.1 % 2 = 1)) := by omega
      by_cases h : (x0.1 % 2 = 0 ∧ x1.1 % 2 = 1) ∧ (x2.1 % 2 = 0 ∧ x3.1 % 2 = 1)
      · have hm : (x0, x1, x2, x3) ∈ E_both := hiff.mpr h
        rw [ite_eq_left hm, ite_eq_left h]
      · have hm : (x0, x1, x2, x3) ∉ E_both := mt hiff.mp h
        rw [ite_eq_right hm, ite_eq_right h]
    have h3 : ∀ x0 x1 x2 : Fin 4,
        (∑ x3 : Fin 4,
          if (x0.1 % 2 = 0 ∧ x1.1 % 2 = 1) ∧ (x2.1 % 2 = 0 ∧ x3.1 % 2 = 1) then
            (1 / 4 : ℝ) * tr x0 x1 * tr x1 x2 * tr x2 x3 else 0) =
        (if (x0.1 % 2 = 0 ∧ x1.1 % 2 = 1) ∧ x2.1 % 2 = 0 then
          (1 / 4 : ℝ) * tr x0 x1 * tr x1 x2 else 0) * (3 / 4) := by
      intro x0 x1 x2
      by_cases h : (x0.1 % 2 = 0 ∧ x1.1 % 2 = 1) ∧ x2.1 % 2 = 0
      · have hmod : ∀ x3 : Fin 4, (x2.1 % 2 ≠ x3.1 % 2) ↔ x3.1 % 2 = 1 := by
          intro x3; have := h.2; omega
        have hfac : ∀ x3 : Fin 4,
            (if (x0.1 % 2 = 0 ∧ x1.1 % 2 = 1) ∧ (x2.1 % 2 = 0 ∧ x3.1 % 2 = 1) then
              (1 / 4 : ℝ) * tr x0 x1 * tr x1 x2 * tr x2 x3 else 0) =
            ((1 / 4 : ℝ) * tr x0 x1 * tr x1 x2) *
              (if x2.1 % 2 ≠ x3.1 % 2 then tr x2 x3 else 0) := by
          intro x3
          by_cases hx3 : x3.1 % 2 = 1
          · rw [ite_eq_left ⟨h.1, h.2, hx3⟩, ite_eq_left ((hmod x3).mpr hx3)]
          · rw [ite_eq_right (fun hc => hx3 hc.2.2), ite_eq_right (mt (hmod x3).mp hx3), mul_zero]
        simp_rw [ite_eq_left h, hfac, ← Finset.mul_sum, hflip x2]
      · simp only [ite_eq_right h, zero_mul]
        refine Finset.sum_eq_zero fun x3 _ => ?_
        have hnot : ¬ ((x0.1 % 2 = 0 ∧ x1.1 % 2 = 1) ∧ (x2.1 % 2 = 0 ∧ x3.1 % 2 = 1)) :=
          fun hc => h ⟨hc.1, hc.2.1⟩
        rw [ite_eq_right hnot]
    simp_rw [h3]
    have h2 : ∀ x0 x1 : Fin 4,
        (∑ x2 : Fin 4,
          (if (x0.1 % 2 = 0 ∧ x1.1 % 2 = 1) ∧ x2.1 % 2 = 0 then
            (1 / 4 : ℝ) * tr x0 x1 * tr x1 x2 else 0) * (3 / 4)) =
        (if x0.1 % 2 = 0 ∧ x1.1 % 2 = 1 then (1 / 4 : ℝ) * tr x0 x1 else 0) * (9 / 16) := by
      intro x0 x1
      by_cases h : x0.1 % 2 = 0 ∧ x1.1 % 2 = 1
      · have hmod : ∀ x2 : Fin 4, (x1.1 % 2 ≠ x2.1 % 2) ↔ x2.1 % 2 = 0 := by
          intro x2; have := h.2; omega
        have hfac : ∀ x2 : Fin 4,
            (if (x0.1 % 2 = 0 ∧ x1.1 % 2 = 1) ∧ x2.1 % 2 = 0 then
              (1 / 4 : ℝ) * tr x0 x1 * tr x1 x2 else 0) * (3 / 4) =
            ((3 / 4 : ℝ) * ((1 / 4 : ℝ) * tr x0 x1)) *
              (if x1.1 % 2 ≠ x2.1 % 2 then tr x1 x2 else 0) := by
          intro x2
          by_cases hx2 : x2.1 % 2 = 0
          · rw [ite_eq_left ⟨h, hx2⟩, ite_eq_left ((hmod x2).mpr hx2)]; ring
          · rw [ite_eq_right (fun hc => hx2 hc.2), ite_eq_right (mt (hmod x2).mp hx2),
              zero_mul, mul_zero]
        simp_rw [ite_eq_left h, hfac, ← Finset.mul_sum, hflip x1]
        ring
      · simp only [ite_eq_right h, zero_mul]
        refine Finset.sum_eq_zero fun x2 _ => ?_
        have hnot : ¬ ((x0.1 % 2 = 0 ∧ x1.1 % 2 = 1) ∧ x2.1 % 2 = 0) := fun hc => h hc.1
        rw [ite_eq_right hnot, zero_mul]
    simp_rw [h2]
    have h1 : ∀ x0 : Fin 4,
        (∑ x1 : Fin 4,
          (if x0.1 % 2 = 0 ∧ x1.1 % 2 = 1 then (1 / 4 : ℝ) * tr x0 x1 else 0) * (9 / 16)) =
        if x0.1 % 2 = 0 then (27 / 256 : ℝ) else 0 := by
      intro x0
      by_cases h0 : x0.1 % 2 = 0
      · have hmod : ∀ x1 : Fin 4, (x0.1 % 2 ≠ x1.1 % 2) ↔ x1.1 % 2 = 1 := by
          intro x1; omega
        have hfac : ∀ x1 : Fin 4,
            (if x0.1 % 2 = 0 ∧ x1.1 % 2 = 1 then (1 / 4 : ℝ) * tr x0 x1 else 0) * (9 / 16) =
            ((9 / 64 : ℝ)) * (if x0.1 % 2 ≠ x1.1 % 2 then tr x0 x1 else 0) := by
          intro x1
          by_cases hx1 : x1.1 % 2 = 1
          · rw [ite_eq_left ⟨h0, hx1⟩, ite_eq_left ((hmod x1).mpr hx1)]; ring
          · rw [ite_eq_right (fun hc => hx1 hc.2), ite_eq_right (mt (hmod x1).mp hx1),
              zero_mul, mul_zero]
        simp_rw [ite_eq_left h0, hfac, ← Finset.mul_sum, hflip x0]
        norm_num
      · simp [h0]
    simp_rw [h1, Fin.sum_univ_four]
    norm_num
  have hv2 : (P.toOuterMeasure E_v2).toReal = 9 / 32 := by
    rw [toOuterMeasure_apply_toReal]
    trans (∑ x0 : Fin 4, ∑ x1 : Fin 4, ∑ x2 : Fin 4, ∑ x3 : Fin 4,
      if (x0.1 % 2 ≠ x1.1 % 2) ∧ (x2.1 % 2 = 0 ∧ x3.1 % 2 = 1) then
        (1 / 4 : ℝ) * tr x0 x1 * tr x1 x2 * tr x2 x3 else 0)
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x0 _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x1 _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x2 _ => Finset.sum_congr rfl fun x3 _ => ?_
      rw [hP_apply]
      have hiff :
          ((x0.1 % 2 ≠ x1.1 % 2 ∧ x2.1 % 2 ≠ x3.1 % 2) ∧ x2.1 % 2 = 0) ↔
            ((x0.1 % 2 ≠ x1.1 % 2) ∧ (x2.1 % 2 = 0 ∧ x3.1 % 2 = 1)) := by omega
      by_cases h : (x0.1 % 2 ≠ x1.1 % 2) ∧ (x2.1 % 2 = 0 ∧ x3.1 % 2 = 1)
      · have hm : (x0, x1, x2, x3) ∈ E_v2 := hiff.mpr h
        rw [ite_eq_left hm, ite_eq_left h]
      · have hm : (x0, x1, x2, x3) ∉ E_v2 := mt hiff.mp h
        rw [ite_eq_right hm, ite_eq_right h]
    have h3 : ∀ x0 x1 x2 : Fin 4,
        (∑ x3 : Fin 4,
          if (x0.1 % 2 ≠ x1.1 % 2) ∧ (x2.1 % 2 = 0 ∧ x3.1 % 2 = 1) then
            (1 / 4 : ℝ) * tr x0 x1 * tr x1 x2 * tr x2 x3 else 0) =
        (if x0.1 % 2 ≠ x1.1 % 2 ∧ x2.1 % 2 = 0 then
          (1 / 4 : ℝ) * tr x0 x1 * tr x1 x2 else 0) * (3 / 4) := by
      intro x0 x1 x2
      by_cases h : x0.1 % 2 ≠ x1.1 % 2 ∧ x2.1 % 2 = 0
      · have hmod : ∀ x3 : Fin 4, (x2.1 % 2 ≠ x3.1 % 2) ↔ x3.1 % 2 = 1 := by
          intro x3; have := h.2; omega
        have hfac : ∀ x3 : Fin 4,
            (if (x0.1 % 2 ≠ x1.1 % 2) ∧ (x2.1 % 2 = 0 ∧ x3.1 % 2 = 1) then
              (1 / 4 : ℝ) * tr x0 x1 * tr x1 x2 * tr x2 x3 else 0) =
            ((1 / 4 : ℝ) * tr x0 x1 * tr x1 x2) *
              (if x2.1 % 2 ≠ x3.1 % 2 then tr x2 x3 else 0) := by
          intro x3
          by_cases hx3 : x3.1 % 2 = 1
          · rw [ite_eq_left ⟨h.1, h.2, hx3⟩, ite_eq_left ((hmod x3).mpr hx3)]
          · rw [ite_eq_right (fun hc => hx3 hc.2.2), ite_eq_right (mt (hmod x3).mp hx3), mul_zero]
        simp_rw [ite_eq_left h, hfac, ← Finset.mul_sum, hflip x2]
      · simp only [ite_eq_right h, zero_mul]
        refine Finset.sum_eq_zero fun x3 _ => ?_
        have hnot : ¬ ((x0.1 % 2 ≠ x1.1 % 2) ∧ (x2.1 % 2 = 0 ∧ x3.1 % 2 = 1)) :=
          fun hc => h ⟨hc.1, hc.2.1⟩
        rw [ite_eq_right hnot]
    simp_rw [h3]
    have h2 : ∀ x0 x1 : Fin 4,
        (∑ x2 : Fin 4,
          (if x0.1 % 2 ≠ x1.1 % 2 ∧ x2.1 % 2 = 0 then
            (1 / 4 : ℝ) * tr x0 x1 * tr x1 x2 else 0) * (3 / 4)) =
        (if x0.1 % 2 ≠ x1.1 % 2 then
          (1 / 4 : ℝ) * tr x0 x1 * (if x1.1 % 2 = 1 then 3 / 4 else 1 / 4) else 0) * (3 / 4) := by
      intro x0 x1
      by_cases h01 : x0.1 % 2 ≠ x1.1 % 2
      · rw [ite_eq_left h01]
        by_cases h1 : x1.1 % 2 = 1
        · have hmod : ∀ x2 : Fin 4, (x1.1 % 2 ≠ x2.1 % 2) ↔ x2.1 % 2 = 0 := by
            intro x2; omega
          have hfac : ∀ x2 : Fin 4,
              (if x0.1 % 2 ≠ x1.1 % 2 ∧ x2.1 % 2 = 0 then
                (1 / 4 : ℝ) * tr x0 x1 * tr x1 x2 else 0) * (3 / 4) =
              ((3 / 4 : ℝ) * ((1 / 4 : ℝ) * tr x0 x1)) *
                (if x1.1 % 2 ≠ x2.1 % 2 then tr x1 x2 else 0) := by
            intro x2
            by_cases hx2 : x2.1 % 2 = 0
            · rw [ite_eq_left ⟨h01, hx2⟩, ite_eq_left ((hmod x2).mpr hx2)]; ring
            · rw [ite_eq_right (fun hc => hx2 hc.2), ite_eq_right (mt (hmod x2).mp hx2),
                zero_mul, mul_zero]
          simp_rw [ite_eq_left h1, hfac, ← Finset.mul_sum, hflip x1]
          ring
        · have h10 : x1.1 % 2 = 0 := by omega
          have hmod : ∀ x2 : Fin 4, (x1.1 % 2 = x2.1 % 2) ↔ x2.1 % 2 = 0 := by
            intro x2; omega
          have hfac : ∀ x2 : Fin 4,
              (if x0.1 % 2 ≠ x1.1 % 2 ∧ x2.1 % 2 = 0 then
                (1 / 4 : ℝ) * tr x0 x1 * tr x1 x2 else 0) * (3 / 4) =
              ((3 / 4 : ℝ) * ((1 / 4 : ℝ) * tr x0 x1)) *
                (if x1.1 % 2 = x2.1 % 2 then tr x1 x2 else 0) := by
            intro x2
            by_cases hx2 : x2.1 % 2 = 0
            · rw [ite_eq_left ⟨h01, hx2⟩, ite_eq_left ((hmod x2).mpr hx2)]; ring
            · rw [ite_eq_right (fun hc => hx2 hc.2), ite_eq_right (mt (hmod x2).mp hx2),
                zero_mul, mul_zero]
          simp_rw [ite_eq_right h1, hfac, ← Finset.mul_sum, hsame x1]
          ring
      · rw [ite_eq_right h01, zero_mul]
        refine Finset.sum_eq_zero fun x2 _ => ?_
        rw [ite_eq_right (fun hc => h01 hc.1), zero_mul]
    simp_rw [h2]
    have h1 : ∀ x0 : Fin 4,
        (∑ x1 : Fin 4,
          (if x0.1 % 2 ≠ x1.1 % 2 then
            (1 / 4 : ℝ) * tr x0 x1 * (if x1.1 % 2 = 1 then 3 / 4 else 1 / 4) else 0) * (3 / 4)) =
        if x0.1 % 2 = 0 then 27 / 256 else 9 / 256 := by
      intro x0
      by_cases h0 : x0.1 % 2 = 0
      · have hfac : ∀ x1 : Fin 4,
            (if x0.1 % 2 ≠ x1.1 % 2 then
              (1 / 4 : ℝ) * tr x0 x1 * (if x1.1 % 2 = 1 then 3 / 4 else 1 / 4) else 0) * (3 / 4) =
            (9 / 64 : ℝ) * (if x0.1 % 2 ≠ x1.1 % 2 then tr x0 x1 else 0) := by
          intro x1
          by_cases h01 : x0.1 % 2 ≠ x1.1 % 2
          · have h1 : x1.1 % 2 = 1 := by omega
            simp_rw [ite_eq_left h01, ite_eq_left h1]; ring
          · simp_rw [ite_eq_right h01, zero_mul, mul_zero]
        simp_rw [ite_eq_left h0, hfac, ← Finset.mul_sum, hflip x0]
        norm_num
      · have hfac : ∀ x1 : Fin 4,
            (if x0.1 % 2 ≠ x1.1 % 2 then
              (1 / 4 : ℝ) * tr x0 x1 * (if x1.1 % 2 = 1 then 3 / 4 else 1 / 4) else 0) * (3 / 4) =
            (3 / 64 : ℝ) * (if x0.1 % 2 ≠ x1.1 % 2 then tr x0 x1 else 0) := by
          intro x1
          by_cases h01 : x0.1 % 2 ≠ x1.1 % 2
          · have h1 : x1.1 % 2 ≠ 1 := by omega
            simp_rw [ite_eq_left h01, ite_eq_right h1]; ring
          · simp_rw [ite_eq_right h01, zero_mul, mul_zero]
        simp_rw [ite_eq_right h0, hfac, ← Finset.mul_sum, hflip x0]
        norm_num
    simp_rw [h1, Fin.sum_univ_four]
    norm_num
  have hcov :
      |(P.toOuterMeasure E_both).toReal / (P.toOuterMeasure E_acc).toReal -
        ((P.toOuterMeasure E_v1).toReal / (P.toOuterMeasure E_acc).toReal) *
        ((P.toOuterMeasure E_v2).toReal / (P.toOuterMeasure E_acc).toReal)| = 1 / 8 := by
    rw [hacc, hv1, hv2, hboth]
    norm_num
  exact ⟨hdist0, hacc, hcov, by rw [hdist0, hcov]; norm_num⟩

/-- **Negated universal disproof of Proposition 2 (`prop:independence`, `main.tex:1364-1378`)**:
It is false that consecutive measurements of the evolving qubit circuit without re-initialization
satisfy `|P(a, b) - P₁(a) P₂(b)| ≤ 2 ‖Q_k - U‖_TV` for all `n, k, s` and outcomes `a, b`. -/
theorem independence_bound_refuted :
    ¬ (∀ (n k s : ℕ) (a b : Fin (2 ^ n)),
      let P := qubitTwoStepJoint n k s
      |(P (a, b)).toReal - ((P.map Prod.fst) a).toReal * ((P.map Prod.snd) b).toReal| ≤
        2 * dist (qubitOutputPMF n k) (PMF.uniformOfFintype (Fin (2 ^ n)))) := by
  intro h
  have h1 := h 2 2 1 (0 : Fin 4) (1 : Fin 4)
  have h2 := independence_qubit_one_layer_refuted
  have hdist0 : dist (qubitOutputPMF 2 2) (PMF.uniformOfFintype (Fin 4)) = 0 := by
    rw [qubitOutputPMF_two_k2_eq_uniform, dist_self]
  have hcov : |(qubitTwoStepJoint 2 2 1 (0, 1)).toReal -
      ((PMF.map Prod.fst (qubitTwoStepJoint 2 2 1)) 0).toReal *
      ((PMF.map Prod.snd (qubitTwoStepJoint 2 2 1)) 1).toReal| = 3 / 32 := h2.2.2.1
  change |(qubitTwoStepJoint 2 2 1 (0, 1)).toReal -
      ((PMF.map Prod.fst (qubitTwoStepJoint 2 2 1)) 0).toReal *
      ((PMF.map Prod.snd (qubitTwoStepJoint 2 2 1)) 1).toReal| ≤
    2 * dist (qubitOutputPMF 2 2) (PMF.uniformOfFintype (Fin 4)) at h1
  linarith

/-! ### Positive Joint-TV Independence Bound (True Statement Behind `main.tex:1388-1394`) -/

/-- **Sharp joint-TV independence bound**:
For any joint distribution `P` on `α × β` and product distribution `Q₁ ⊗ Q₂`, if
`‖P - Q₁ ⊗ Q₂‖_TV ≤ ε`, then for ALL events `A ⊆ α` and `B ⊆ β`,
`|P(A × B) - P₁(A) · P₂(B)| ≤ ε`. -/
theorem cov_le_joint_dist {α β : Type*} [Fintype α] [Fintype β]
    {P : PMF (α × β)} {Q₁ : PMF α} {Q₂ : PMF β} {ε : ℝ}
    (hdist : dist P (prodPMF Q₁ Q₂) ≤ ε) (A : Set α) (B : Set β) :
    |(P.toOuterMeasure (A ×ˢ B)).toReal -
        ((P.map Prod.fst).toOuterMeasure A).toReal *
        ((P.map Prod.snd).toOuterMeasure B).toReal| ≤ ε := by
  classical
  let φ : α × β → Bool × Bool := fun x => (decide (x.1 ∈ A), decide (x.2 ∈ B))
  let P' : PMF (Bool × Bool) := P.map φ
  let Q' : PMF (Bool × Bool) := (prodPMF Q₁ Q₂).map φ
  have hdist' : dist P' Q' ≤ ε := (dist_map_le P (prodPMF Q₁ Q₂) φ).trans hdist
  have hP_toReal : ∀ s : Set (α × β),
      (P.toOuterMeasure s).toReal = ∑ x : α × β, if x ∈ s then (P x).toReal else 0 :=
    fun s => toOuterMeasure_apply_toReal P s
  have hP'_cell : ∀ c : Bool × Bool,
      (P' c).toReal = ∑ x : α × β, if φ x = c then (P x).toReal else 0 := by
    intro c
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun x _ => by split_ifs <;> simp [PMF.apply_ne_top]]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : φ x = c
    · rw [ite_eq_left hx.symm, ite_eq_left hx]
    · rw [ite_eq_right (Ne.symm hx), ite_eq_right hx, ENNReal.toReal_zero]
  have hp_eq : (P.toOuterMeasure (A ×ˢ B)).toReal = (P' (true, true)).toReal := by
    rw [hP_toReal, hP'_cell]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hiff : x ∈ A ×ˢ B ↔ φ x = (true, true) := by simp [φ, Prod.ext_iff]
    by_cases hx : φ x = (true, true)
    · rw [ite_eq_left (hiff.mpr hx), ite_eq_left hx]
    · rw [ite_eq_right (mt hiff.mp hx), ite_eq_right hx]
  have hp1_eq :
      ((P.map Prod.fst).toOuterMeasure A).toReal =
        (P' (true, true)).toReal + (P' (true, false)).toReal := by
    rw [toOuterMeasure_apply_toReal]
    have h1 : ∀ a : α, ((P.map Prod.fst) a).toReal = ∑ b : β, (P (a, b)).toReal := by
      intro a
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum fun x _ => by split_ifs <;> simp [PMF.apply_ne_top],
        Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a]
      · simp
      · intro a' _ ha'
        refine Finset.sum_eq_zero fun b _ => ?_
        simp [Ne.symm ha']
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    simp_rw [h1]
    rw [hP'_cell, hP'_cell, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ A
    · rw [ite_eq_left ha]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b ∈ B <;> simp [φ, ha, hb]
    · rw [ite_eq_right ha]
      symm
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [φ, ha]
  have hp2_eq :
      ((P.map Prod.snd).toOuterMeasure B).toReal =
        (P' (true, true)).toReal + (P' (false, true)).toReal := by
    rw [toOuterMeasure_apply_toReal]
    have h2 : ∀ b : β, ((P.map Prod.snd) b).toReal = ∑ a : α, (P (a, b)).toReal := by
      intro b
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum fun x _ => by split_ifs <;> simp [PMF.apply_ne_top],
        Fintype.sum_prod_type, Finset.sum_comm]
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'
        refine Finset.sum_eq_zero fun a _ => ?_
        simp [Ne.symm hb']
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    simp_rw [h2]
    rw [hP'_cell, hP'_cell, ← Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : b ∈ B
    · rw [ite_eq_left hb]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a ∈ A <;> simp [φ, ha, hb]
    · rw [ite_eq_right hb]
      symm
      refine Finset.sum_eq_zero fun a _ => ?_
      simp [φ, hb]
  let u1 : ℝ := (Q₁.toOuterMeasure A).toReal
  let u2 : ℝ := (Q₂.toOuterMeasure B).toReal
  have hQ'_cell : ∀ c : Bool × Bool,
      (Q' c).toReal =
        (if c.1 then u1 else 1 - u1) * (if c.2 then u2 else 1 - u2) := by
    intro c
    rw [PMF.map_apply, tsum_fintype,
      ENNReal.toReal_sum fun x _ => by split_ifs <;> simp [PMF.apply_ne_top],
      Fintype.sum_prod_type]
    trans (∑ a : α, ∑ b : β,
      (if decide (a ∈ A) = c.1 then (Q₁ a).toReal else 0) *
      (if decide (b ∈ B) = c.2 then (Q₂ b).toReal else 0))
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases h1 : decide (a ∈ A) = c.1 <;> by_cases h2 : decide (b ∈ B) = c.2
      · have hceq : c = φ (a, b) := Prod.ext h1.symm h2.symm
        rw [ite_eq_left hceq, ite_eq_left h1, ite_eq_left h2, prodPMF_apply, ENNReal.toReal_mul]
      · have hcne : c ≠ φ (a, b) := fun h => h2 (congrArg Prod.snd h).symm
        rw [ite_eq_right hcne, ite_eq_right h2, mul_zero, ENNReal.toReal_zero]
      · have hcne : c ≠ φ (a, b) := fun h => h1 (congrArg Prod.fst h).symm
        rw [ite_eq_right hcne, ite_eq_right h1, zero_mul, ENNReal.toReal_zero]
      · have hcne : c ≠ φ (a, b) := fun h => h1 (congrArg Prod.fst h).symm
        rw [ite_eq_right hcne, ite_eq_right h1, zero_mul, ENNReal.toReal_zero]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hsum1 :
        (∑ a : α, if decide (a ∈ A) = c.1 then (Q₁ a).toReal else 0) =
          if c.1 then u1 else 1 - u1 := by
      have htot : ∑ a : α, (Q₁ a).toReal = 1 := by
        rw [← ENNReal.toReal_one, ← Q₁.tsum_coe, tsum_fintype,
          ENNReal.toReal_sum fun a _ => Q₁.apply_ne_top a]
      have hu1_eq : u1 = ∑ a : α, if a ∈ A then (Q₁ a).toReal else 0 :=
        toOuterMeasure_apply_toReal Q₁ A
      cases hc1 : c.1
      · simp only [Bool.false_eq_true, ↓reduceIte, hu1_eq]
        have hcomp : ∑ a : α, (if decide (a ∈ A) = false then (Q₁ a).toReal else 0) +
            ∑ a : α, (if a ∈ A then (Q₁ a).toReal else 0) = 1 := by
          rw [← Finset.sum_add_distrib, ← htot]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : a ∈ A <;> simp [ha]
        linarith
      · simp only [↓reduceIte, hu1_eq]
        refine Finset.sum_congr rfl fun a _ => by by_cases ha : a ∈ A <;> simp [ha]
    have hsum2 :
        (∑ b : β, if decide (b ∈ B) = c.2 then (Q₂ b).toReal else 0) =
          if c.2 then u2 else 1 - u2 := by
      have htot : ∑ b : β, (Q₂ b).toReal = 1 := by
        rw [← ENNReal.toReal_one, ← Q₂.tsum_coe, tsum_fintype,
          ENNReal.toReal_sum fun b _ => Q₂.apply_ne_top b]
      have hu2_eq : u2 = ∑ b : β, if b ∈ B then (Q₂ b).toReal else 0 :=
        toOuterMeasure_apply_toReal Q₂ B
      cases hc2 : c.2
      · simp only [Bool.false_eq_true, ↓reduceIte, hu2_eq]
        have hcomp : ∑ b : β, (if decide (b ∈ B) = false then (Q₂ b).toReal else 0) +
            ∑ b : β, (if b ∈ B then (Q₂ b).toReal else 0) = 1 := by
          rw [← Finset.sum_add_distrib, ← htot]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hb : b ∈ B <;> simp [hb]
        linarith
      · simp only [↓reduceIte, hu2_eq]
        refine Finset.sum_congr rfl fun b _ => by by_cases hb : b ∈ B <;> simp [hb]
    rw [hsum1, hsum2]
  -- Let `d c = P'(c) - Q'(c)`. Then `∑ c, d c = 0` and `p - p1 * p2 = ∑ c, (w c - t) * d c`
  -- with every `|w c - t| ≤ 1/2`.
  let d : Bool × Bool → ℝ := fun c => (P' c).toReal - (Q' c).toReal
  let p1 : ℝ := (P' (true, true)).toReal + (P' (true, false)).toReal
  have hp1_bounds : 0 ≤ p1 ∧ p1 ≤ 1 := by
    have hsumP' : ∑ c : Bool × Bool, (P' c).toReal = 1 := by
      rw [← ENNReal.toReal_one, ← P'.tsum_coe, tsum_fintype,
        ENNReal.toReal_sum fun c _ => P'.apply_ne_top c]
    have h4 : (P' (true, true)).toReal + (P' (true, false)).toReal +
        (P' (false, true)).toReal + (P' (false, false)).toReal = 1 := by
      rw [← hsumP', Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      ring
    exact ⟨add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      by linarith [ENNReal.toReal_nonneg (a := P' (false, true)),
        ENNReal.toReal_nonneg (a := P' (false, false))]⟩
  have hu2_bounds : 0 ≤ u2 ∧ u2 ≤ 1 := by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have htot : ∑ b : β, (Q₂ b).toReal = 1 := by
      rw [← ENNReal.toReal_one, ← Q₂.tsum_coe, tsum_fintype,
        ENNReal.toReal_sum fun b _ => Q₂.apply_ne_top b]
    rw [show u2 = ∑ b : β, if b ∈ B then (Q₂ b).toReal else 0 from toOuterMeasure_apply_toReal Q₂ B,
      ← htot]
    refine Finset.sum_le_sum fun b _ => ?_
    split_ifs <;> simp [ENNReal.toReal_nonneg]
  have hsum_d : ∑ c : Bool × Bool, d c = 0 := by
    have hP1 : ∑ c : Bool × Bool, (P' c).toReal = 1 := by
      rw [← ENNReal.toReal_one, ← P'.tsum_coe, tsum_fintype,
        ENNReal.toReal_sum fun c _ => P'.apply_ne_top c]
    have hQ1 : ∑ c : Bool × Bool, (Q' c).toReal = 1 := by
      rw [← ENNReal.toReal_one, ← Q'.tsum_coe, tsum_fintype,
        ENNReal.toReal_sum fun c _ => Q'.apply_ne_top c]
    simp only [d, Finset.sum_sub_distrib, hP1, hQ1, sub_self]
  let w : Bool × Bool → ℝ := fun c =>
    match c with
    | (true, true) => 1 - u2 - p1
    | (true, false) => -u2
    | (false, true) => -p1
    | (false, false) => 0
  have hcov_eq :
      (P.toOuterMeasure (A ×ˢ B)).toReal -
          ((P.map Prod.fst).toOuterMeasure A).toReal *
          ((P.map Prod.snd).toOuterMeasure B).toReal =
        ∑ c : Bool × Bool, w c * d c := by
    rw [hp_eq, hp1_eq, hp2_eq, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, w, d, hQ'_cell, ↓reduceIte, Bool.false_eq_true, p1]
    ring
  let M : ℝ := max (1 - u2 - p1) 0
  let m : ℝ := min (1 - u2 - p1) (min (-u2) (-p1))
  let t : ℝ := (M + m) / 2
  have hMm : M - m ≤ 1 := by
    have h1 : 1 - u2 - p1 - (1 - u2 - p1) ≤ 1 := by linarith
    have h2 : 1 - u2 - p1 - (-u2) ≤ 1 := by linarith [hp1_bounds.1]
    have h3 : 1 - u2 - p1 - (-p1) ≤ 1 := by linarith [hu2_bounds.1]
    have h4 : 0 - (1 - u2 - p1) ≤ 1 := by linarith [hp1_bounds.2, hu2_bounds.2]
    have h5 : 0 - (-u2) ≤ 1 := by linarith [hu2_bounds.2]
    have h6 : 0 - (-p1) ≤ 1 := by linarith [hp1_bounds.2]
    dsimp only [M, m]
    rcases max_choice (1 - u2 - p1) 0 with hM | hM <;> rw [hM] <;>
      rcases min_choice (1 - u2 - p1) (min (-u2) (-p1)) with hm1 | hm1 <;> rw [hm1]
    · exact h1
    · rcases min_choice (-u2) (-p1) with hm2 | hm2 <;> rw [hm2] <;> assumption
    · exact h4
    · rcases min_choice (-u2) (-p1) with hm2 | hm2 <;> rw [hm2] <;> assumption
  have hw_bound : ∀ c : Bool × Bool, |w c - t| ≤ 1 / 2 := by
    intro c
    have hleM : w c ≤ M := by
      rcases c with ⟨_ | _, _ | _⟩ <;> dsimp only [w, M]
      · exact le_max_right _ _
      · exact le_trans (by linarith [hp1_bounds.1]) (le_max_right _ _)
      · exact le_trans (by linarith [hu2_bounds.1]) (le_max_right _ _)
      · exact le_max_left _ _
    have hmle : m ≤ w c := by
      rcases c with ⟨_ | _, _ | _⟩ <;> dsimp only [w, m]
      · exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith [hu2_bounds.1]))
      · exact le_trans (min_le_right _ _) (min_le_right _ _)
      · exact le_trans (min_le_right _ _) (min_le_left _ _)
      · exact min_le_left _ _
    rw [abs_le]
    constructor <;> dsimp only [t] <;> linarith
  have hshift :
      ∑ c : Bool × Bool, w c * d c = ∑ c : Bool × Bool, (w c - t) * d c := by
    have hsub :
        ∑ c : Bool × Bool, (w c - t) * d c =
          (∑ c : Bool × Bool, w c * d c) - t * ∑ c : Bool × Bool, d c := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsub, hsum_d, mul_zero, sub_zero]
  rw [hcov_eq, hshift]
  calc
    |∑ c : Bool × Bool, (w c - t) * d c|
        ≤ ∑ c : Bool × Bool, |(w c - t) * d c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : Bool × Bool, (1 / 2 : ℝ) * |d c| := by
      refine Finset.sum_le_sum fun c _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hw_bound c) (abs_nonneg _)
    _ = dist P' Q' := by
      rw [← Finset.mul_sum, dist_eq]
      simp only [d]
      ring
    _ ≤ ε := hdist'

/-- Corollary matching the `2ε` factor stated in Proposition 2 (`main.tex:1371,1393`) under the
joint-TV closeness hypothesis `‖P - Q₁ ⊗ Q₂‖_TV ≤ ε`. -/
theorem cov_le_two_mul_joint_dist {α β : Type*} [Fintype α] [Fintype β]
    {P : PMF (α × β)} {Q₁ : PMF α} {Q₂ : PMF β} {ε : ℝ}
    (hdist : dist P (prodPMF Q₁ Q₂) ≤ ε) (A : Set α) (B : Set β) :
    |(P.toOuterMeasure (A ×ˢ B)).toReal -
        ((P.map Prod.fst).toOuterMeasure A).toReal *
        ((P.map Prod.snd).toOuterMeasure B).toReal| ≤ 2 * ε := by
  have h0 : 0 ≤ ε := dist_nonneg.trans hdist
  linarith [cov_le_joint_dist hdist A B]

/-- Non-vacuity witness for Theorem 5 and the positive joint-TV bound on `Fin 4 × Fin 4` (`n = 2`,
`k = 2`, `ε = 0`, exact uniform `qubitOutputPMF 2 2`). -/
theorem output_correctness_nonvacuity :
    dist (qubitOutputPMF 2 2) (PMF.uniformOfFintype (Fin 4)) ≤ 0 ∧
      dist (prodPMF (qubitOutputPMF 2 2) (qubitOutputPMF 2 2))
        (prodPMF (PMF.uniformOfFintype (Fin 4)) (PMF.uniformOfFintype (Fin 4))) ≤ 0 := by
  rw [qubitOutputPMF_two_k2_eq_uniform, dist_self, dist_self]
  exact ⟨le_rfl, le_rfl⟩

end Papers.arxiv_2606_13034
