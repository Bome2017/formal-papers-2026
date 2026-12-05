module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinbiao Wang, Yuxuan Du, Dacheng Tao,
   "Learnable yet not simulable: a quantum resource theory of learning models",
   arXiv:2608.02325, https://arxiv.org/abs/2608.02325. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Concentration
public import CslibFrontier.Probability.Divergence
public import CslibFrontier.Probability.PMF.Coin
public import Papers.arxiv_2608_02325.CliffordOps
public import Papers.arxiv_2608_02325.Defs
public import Papers.arxiv_2608_02325.QuantumSampler

import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gilbert–Varshamov Packing and Hard Low-DSE Quantum Circuit Family (`arXiv:2608.02325`)

This module constructs the hard circuit family underlying the sample-complexity lower bound of
Lemma 1 (`mt:thm:general_ML_complexity`, Eq. (6), `main.tex` L282–295) as well as the canonical
computational-zero density matrix `zeroStateDensity` reused in Theorem 3 (`ClassicalHardness`).

## Main definitions

* `Papers.arxiv_2608_02325.prefixXObs`: pure-$X$ observable
  $O_k = X^{\otimes k} \otimes I^{\otimes (N - k)}$.
* `Papers.arxiv_2608_02325.zeroStateDensity`: computational zero initial state
  $\rho_0 = |0^N\rangle\langle 0^N|$.
* `Papers.arxiv_2608_02325.rotPrefixCircuit`: base tunable-rotation circuit applying
  $\mathrm{RZ}_j(x_j)$ on qubits $0, \dots, k - 1$.
* `Papers.arxiv_2608_02325.modeOfBits`: canonical injection $\{0, 1\}^k \hookrightarrow
  \mathrm{FreqVec}\, d$ sending bits to $\{\cos, \sin\}^k \times \{0\}^{d - k}$.

## Main results

* `exists_gv_packing`: Gilbert–Varshamov codebook in $\{0, 1\}^M$ of size $\ge e^{M / 8}$ and
  pairwise Hamming distance $> M / 4$ (via `Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul`).
* `klDiv_coin_uniform_le`: $D_{\mathrm{KL}}(\mathrm{Bern}((1+\mu)/2) \| \mathrm{Bern}(1/2))
  \le \mu^2$ for all $|\mu| \le 1$.
* `exists_hard_circuit_family`: for every sign pattern $\sigma : \{0, 1\}^k \to \mathrm{Bool}$
  and $\beta \in (0, 2^{-k}]$, constructs $U_\sigma \in \mathsf{Arc}(N, d)$ with exact
  $\mathcal{M}^{(1)}[O_k(\bx; U_\sigma)] = k$, exact second moment $\nu_f = \beta^2$,
  $|f_\sigma(\bx)| \le 1$, and exact $2^k$-mode trigonometric expansion.
-/

public section

namespace Papers.arxiv_2608_02325

open Matrix Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ComplexOrder

/-! ### 1. Gilbert–Varshamov packing and binary KL divergence bound -/

/-- Gilbert–Varshamov packing on $\{0, 1\}^M$: for every $M \ge 1$, there exists a nonempty
codebook `code ⊆ (Fin M → Bool)` with $|\mathrm{code}| \ge \exp(M / 8)$ and pairwise Hamming
distance strictly exceeding $M / 4$. -/
theorem exists_gv_packing (M : ℕ) (hM : 0 < M) :
    ∃ code : Finset (Fin M → Bool),
      code.Nonempty ∧
      Real.exp ((M : ℝ) / 8) ≤ (code.card : ℝ) ∧
      ∀ u ∈ code, ∀ v ∈ code, u ≠ v →
        (M : ℝ) / 4 < ((Finset.univ.filter fun i : Fin M => u i ≠ v i).card : ℝ) := by
  classical
  let hamDist (u v : Fin M → Bool) : ℕ :=
    (Finset.univ.filter fun i : Fin M => u i ≠ v i).card
  let ballH (u : Fin M → Bool) : Finset (Fin M → Bool) :=
    Finset.univ.filter fun v : Fin M → Bool => (hamDist u v : ℝ) ≤ (M : ℝ) / 4
  have hball_card : ∀ u : Fin M → Bool,
      ((ballH u).card : ℝ) ≤ (2 : ℝ) ^ M * Real.exp (-((M : ℝ) / 8)) := by
    intro u
    let p : Fin M → PMF Bool := fun _ => Cslib.Probability.PMF.uniformOfFintype Bool
    let score : Fin M → Bool → ℝ := fun i b => if u i ≠ b then 1 else 0
    have hscore_icc : ∀ (i : Fin M) (b : Bool), b ∈ (p i).support → score i b ∈ Set.Icc 0 1 := by
      intro i b _; dsimp only [score]; split_ifs <;> simp
    have hpi_eq : Cslib.Probability.PMF.pi p =
        Cslib.Probability.PMF.uniformOfFintype (Fin M → Bool) := by
      rw [← Cslib.Probability.PMF.iid_eq_pi, Cslib.Probability.PMF.iid_uniformOfFintype]
    have hhoeff := Cslib.Probability.PMF.pi_sum_le_mean_sub_card_mul p score hscore_icc
      (γ := 1 / 4) (by norm_num)
    have hmean_i : ∀ i : Fin M,
        ∑ b : Bool, ((p i) b).toReal * score i b = (1 / 2 : ℝ) := fun i => by
      rw [Fintype.sum_bool]
      have hp_val : ∀ b : Bool, ((p i) b).toReal = (1 / 2 : ℝ) := fun b => by
        simp [p, Cslib.Probability.PMF.uniformOfFintype_apply]
      simp_rw [hp_val, score]
      cases u i <;> norm_num
    have hsum_mean : ∑ i : Fin M, ∑ b : Bool, ((p i) b).toReal * score i b = (M : ℝ) / 2 := by
      simp_rw [hmean_i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    have hsum_score : ∀ v : Fin M → Bool, ∑ i : Fin M, score i (v i) = (hamDist u v : ℝ) := by
      intro v; dsimp only [score, hamDist]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hset_eq : {v : Fin M → Bool |
        ∑ i : Fin M, score i (v i) ≤
          (∑ i : Fin M, ∑ b : Bool, ((p i) b).toReal * score i b) -
            (Fintype.card (Fin M) : ℝ) * (1 / 4 : ℝ)} = (ballH u : Set (Fin M → Bool)) := by
      ext v
      simp only [Set.mem_ofPred_eq, hsum_score, hsum_mean, Fintype.card_fin, Finset.mem_coe,
        ballH, Finset.mem_filter, Finset.mem_univ, true_and]
      have : (M : ℝ) / 2 - (M : ℝ) * (1 / 4) = (M : ℝ) / 4 := by ring
      rw [this]
    rw [hpi_eq, hset_eq] at hhoeff
    have hlhs : ((Cslib.Probability.PMF.uniformOfFintype (Fin M → Bool)).toOuterMeasure
        (ballH u : Set (Fin M → Bool))).toReal = ((ballH u).card : ℝ) / (2 : ℝ) ^ M := by
      rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
      have hfilt : (Finset.univ.filter fun v : Fin M → Bool => v ∈ (ballH u : Set (Fin M → Bool))) =
          ballH u := by ext v; simp
      rw [hfilt]
      simp
    have hrhs_exp : Real.exp (-2 * (Fintype.card (Fin M) : ℝ) * (1 / 4 : ℝ) ^ 2) =
        Real.exp (-((M : ℝ) / 8)) := by
      rw [Fintype.card_fin]; congr 1; ring
    rw [hlhs, hrhs_exp] at hhoeff
    have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    exact (div_le_iff₀ h2M_pos).mp hhoeff |> fun h => by linarith
  let IsCode (C : Finset (Fin M → Bool)) : Prop :=
    ∀ u ∈ C, ∀ v ∈ C, u ≠ v → (M : ℝ) / 4 < (hamDist u v : ℝ)
  let P (k : ℕ) : Prop := ∃ C : Finset (Fin M → Bool), IsCode C ∧ C.card = k
  have hP0 : P 0 := ⟨∅, fun _ h => absurd h (Finset.notMem_empty _), Finset.card_empty⟩
  let Nmax := 2 ^ M
  have hle_max : ∀ C : Finset (Fin M → Bool), C.card ≤ Nmax := fun C => by
    calc
      C.card ≤ (Finset.univ : Finset (Fin M → Bool)).card := Finset.card_le_univ C
      _ = 2 ^ M := by simp
  let k₀ := Nat.findGreatest P Nmax
  have hk₀ : P k₀ := Nat.findGreatest_spec (Nat.zero_le Nmax) hP0
  obtain ⟨C, hC_code, hC_card⟩ := hk₀
  have hcov : ∀ v : Fin M → Bool, ∃ u ∈ C, v ∈ ballH u := by
    intro v
    by_contra hno
    push Not at hno
    have hv_not : v ∉ C := fun hvC => by
      have h1 := hno v hvC
      simp only [ballH, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at h1
      have h0 : hamDist v v = 0 := by simp [hamDist]
      rw [h0, Nat.cast_zero] at h1
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      linarith
    have hins : IsCode (insert v C) := by
      intro x hx y hy hne
      rcases Finset.mem_insert.mp hx with rfl | hxC <;>
        rcases Finset.mem_insert.mp hy with rfl | hyC
      · exact absurd rfl hne
      · have h1 := hno y hyC
        simp only [ballH, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at h1
        have hsym : hamDist x y = hamDist y x := by
          dsimp only [hamDist]; congr 1; ext i; simp [ne_comm]
        rwa [hsym]
      · have h1 := hno x hxC
        simpa only [ballH, Finset.mem_filter, Finset.mem_univ, true_and, not_le] using h1
      · exact hC_code x hxC y hyC hne
    have hins_card : (insert v C).card = k₀ + 1 := by
      rw [Finset.card_insert_of_notMem hv_not, hC_card]
    have hk1_le : k₀ + 1 ≤ Nmax := by rw [← hins_card]; exact hle_max _
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k₀) hk1_le ⟨insert v C, hins, hins_card⟩
  have hC_ne : C.Nonempty := by
    obtain ⟨u, huC, _⟩ := hcov (fun _ => false)
    exact ⟨u, huC⟩
  have hvol : (2 : ℝ) ^ M ≤ (C.card : ℝ) * ((2 : ℝ) ^ M * Real.exp (-((M : ℝ) / 8))) := by
    have huniv_sub : (Finset.univ : Finset (Fin M → Bool)) ⊆ C.biUnion ballH := by
      intro v _; obtain ⟨u, huC, hv⟩ := hcov v
      exact Finset.mem_biUnion.mpr ⟨u, huC, hv⟩
    have hcard_nat : 2 ^ M ≤ ∑ u ∈ C, (ballH u).card := by
      calc
        2 ^ M = (Finset.univ : Finset (Fin M → Bool)).card := by simp
        _ ≤ (C.biUnion ballH).card := Finset.card_le_card huniv_sub
        _ ≤ ∑ u ∈ C, (ballH u).card := Finset.card_biUnion_le
    have hcard_real : (2 : ℝ) ^ M ≤ ∑ u ∈ C, ((ballH u).card : ℝ) := by exact_mod_cast hcard_nat
    calc
      (2 : ℝ) ^ M ≤ ∑ u ∈ C, ((ballH u).card : ℝ) := hcard_real
      _ ≤ ∑ _u ∈ C, ((2 : ℝ) ^ M * Real.exp (-((M : ℝ) / 8))) :=
          Finset.sum_le_sum fun u _ => hball_card u
      _ = (C.card : ℝ) * ((2 : ℝ) ^ M * Real.exp (-((M : ℝ) / 8))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hC_ge : Real.exp ((M : ℝ) / 8) ≤ (C.card : ℝ) := by
    have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    have h1 : 1 ≤ (C.card : ℝ) * Real.exp (-((M : ℝ) / 8)) := by
      have hdiv := (le_div_iff₀ h2M_pos).mpr (by linarith : 1 * (2 : ℝ) ^ M ≤
        ((C.card : ℝ) * Real.exp (-((M : ℝ) / 8))) * (2 : ℝ) ^ M)
      rwa [mul_div_cancel_right₀ _ h2M_pos.ne'] at hdiv
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos ((M : ℝ) / 8)).le
    rw [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    exact hmul
  exact ⟨C, hC_ne, hC_ge, hC_code⟩

/-- Elementary KL divergence bound between $\mathrm{Bern}((1+\mu)/2)$ and $\mathrm{Bern}(1/2)$:
$D_{\mathrm{KL}}(\mathrm{Bern}((1+\mu)/2) \| \mathrm{Bern}(1/2)) \le \mu^2$ for all $|\mu| \le 1$.
-/
theorem klDiv_coin_uniform_le {μ : ℝ} (hμ : |μ| ≤ 1) :
    let pI : Set.Icc (0 : ℝ) 1 := ⟨(1 + μ) / 2,
      ⟨by linarith [(abs_le.mp hμ).1], by linarith [(abs_le.mp hμ).2]⟩⟩
    let halfI : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩
    (InformationTheory.klDiv (Cslib.Probability.PMF.coin pI).toMeasure
      (Cslib.Probability.PMF.coin halfI).toMeasure).toReal ≤ μ ^ 2 := by
  intro pI halfI
  have hsupp : (Cslib.Probability.PMF.coin pI).support ⊆
      (Cslib.Probability.PMF.coin halfI).support := by
    intro b _
    rw [PMF.mem_support_iff, Cslib.Probability.PMF.coin_apply]
    cases b
    · simp [halfI]; norm_num
    · simp [halfI]
  rw [Cslib.Probability.PMF.toReal_klDiv_toMeasure hsupp, Fintype.sum_bool]
  simp only [Cslib.Probability.PMF.coin_apply_toReal, ↓reduceIte, Bool.false_eq_true, pI, halfI]
  have hx_mul_log : ∀ x : ℝ, 0 ≤ x → x * Real.log x ≤ x * (x - 1) := fun x hx => by
    rcases eq_or_lt_of_le hx with rfl | hpos
    · simp
    · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos) hpos.le
  have h1p : 0 ≤ 1 + μ := by linarith [(abs_le.mp hμ).1]
  have h1m : 0 ≤ 1 - μ := by linarith [(abs_le.mp hμ).2]
  have hdiv1 : (1 + μ) / 2 / (1 / 2 : ℝ) = 1 + μ := by ring
  have hdiv2 : (1 - (1 + μ) / 2) / (1 - (1 / 2 : ℝ)) = 1 - μ := by ring
  have hcoef2 : 1 - (1 + μ) / 2 = (1 - μ) / 2 := by ring
  rw [hdiv1, hdiv2, hcoef2]
  have b1 := hx_mul_log (1 + μ) h1p
  have b2 := hx_mul_log (1 - μ) h1m
  linarith

/-! ### 2. Hard circuit family with exact DSE $\mathcal{M}^{(1)} = k$ and $\nu_f = \beta^2$ -/

/-- Pure-$X$ observable on the first $k$ qubits: $O_k = X^{\otimes k} \otimes I^{\otimes (N - k)}$.
-/
noncomputable def prefixXObs (N k : ℕ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  pauliStringMatrix N (fun j : Fin N => if j.1 < k then .X else .I)

theorem prefixXObs_eq (N k : ℕ) :
    prefixXObs N k = pauliStringMatrix N (fun j : Fin N => if j.1 < k then .X else .I) := by rfl

/-- Computational zero initial state $\rho_0 = |0^N\rangle\langle 0^N|$. -/
def zeroStateDensity (N : ℕ) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  pureDensity (fun x : Fin N → Bool => if x = fun _ => false then 1 else 0)

theorem zeroStateDensity_eq (N : ℕ) :
    zeroStateDensity N =
      pureDensity (fun x : Fin N → Bool => if x = fun _ => false then 1 else 0) := by rfl

theorem trace_zeroStateDensity_mul (N : ℕ) (A : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) :
    (zeroStateDensity N * A).trace = A (fun _ => false) (fun _ => false) := by
  rw [zeroStateDensity_eq, trace_pureDensity_mul]
  rw [Finset.sum_eq_single (fun _ => false)]
  · rw [Finset.sum_eq_single (fun _ => false)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => by simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Base parametrized circuit applying $\mathrm{RZ}_j(x_j)$ on wire $j$ for $j < k$ and on idle
wire $k$ (where `prefixXObs N k` acts as $I$) for $j \ge k$. -/
def rotPrefixCircuit {N d k : ℕ} (_hkd : k ≤ d) (hkN : 2 * k ≤ N) (hk : 0 < k) :
    ParamCircuit N d where
  wires j := if h : j.1 < k then ⟨j.1, by omega⟩ else ⟨k, by omega⟩
  blocks _ := 1

/-- Map a bitstring $b \in \{0, 1\}^k$ to the frequency vector $\bomega \in \{\cos, \sin\}^k \times
\{0\}^{d - k}$. -/
def modeOfBits {d k : ℕ} (b : Fin k → Bool) : FreqVec d :=
  fun j => if h : j.1 < k then (if b ⟨j.1, h⟩ then .sin else .cos) else .zero

theorem modeOfBits_injective {d k : ℕ} (hkd : k ≤ d) :
    Function.Injective (@modeOfBits d k) := by
  intro b₁ b₂ h
  funext i
  have hj := congrFun h ⟨i.1, lt_of_lt_of_le i.2 hkd⟩
  simp only [modeOfBits, i.2, ↓reduceDIte] at hj
  cases h1 : b₁ i <;> cases h2 : b₂ i <;> simp [h1, h2] at hj ⊢

theorem hammingWeight_modeOfBits {d k : ℕ} (hkd : k ≤ d) (b : Fin k → Bool) :
    hammingWeight (modeOfBits (d := d) b) = k := by
  rw [hammingWeight_eq]
  have hfilt : (Finset.univ.filter fun j : Fin d => modeOfBits (d := d) b j ≠ .zero) =
      Finset.univ.filter fun j : Fin d => j.1 < k := by
    ext j
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    by_cases hj : j.1 < k
    · rw [iff_true_intro hj, iff_true]
      dsimp only [modeOfBits]
      simp only [hj, ↓reduceDIte]
      cases b ⟨j.1, hj⟩ <;> simp
    · rw [iff_false_intro hj, iff_false]
      dsimp only [modeOfBits]
      simp [hj]
  rw [hfilt]
  let emb : Fin k ↪ Fin d := ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 hkd⟩,
    fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hmap : Finset.univ.filter (fun j : Fin d => j.1 < k) = Finset.univ.map emb := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
    exact ⟨fun hj => ⟨⟨j.1, hj⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
  rw [hmap, Finset.card_map, Finset.card_fin]

/-- Uniqueness of trigonometric mode operators via `parseval_trigPoly`: if $O(\bx; U)$ equals
$\sum_{\bomega} \Phi_{\bomega}(\bx) A_{\bomega}$ for all $\bx$, then `modeOp U O = A`. -/
private theorem modeOp_eq_of_heisenbergObs_eq {N d : ℕ} (U : ParamCircuit N d)
    (O : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (A : FreqVec d → Matrix (Fin N → Bool) (Fin N → Bool) ℂ)
    (heq : ∀ x : Fin d → ℝ,
      heisenbergObs U O x = ∑ ω : FreqVec d, (trigBasis ω x : ℂ) • A ω) :
    ∀ ω : FreqVec d, modeOp U O ω = A ω := by
  intro ω₀
  ext r c
  have hre : (modeOp U O ω₀ r c).re = (A ω₀ r c).re := by
    let diff : FreqVec d → ℝ := fun ω => (modeOp U O ω r c - A ω r c).re
    have hzero_x : ∀ x : Fin d → ℝ, ∑ ω : FreqVec d, diff ω * trigBasis ω x = 0 := fun x => by
      have h1 := congrFun (congrFun ((heisenbergObs_eq_sum_modeOp U O x).symm.trans (heq x)) r) c
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h1
      have hsub : ∑ ω : FreqVec d, ((trigBasis ω x : ℂ) * (modeOp U O ω r c - A ω r c)) = 0 := by
        have : ∑ ω : FreqVec d, ((trigBasis ω x : ℂ) * modeOp U O ω r c -
            (trigBasis ω x : ℂ) * A ω r c) = 0 := by
          rw [Finset.sum_sub_distrib, h1, sub_self]
        simpa [mul_sub] using this
      have hre0 := congrArg Complex.re hsub
      rw [Complex.re_sum, Complex.zero_re] at hre0
      rw [← hre0]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Complex.re_ofReal_mul]; dsimp only [diff]; ring
    have hparseval := parseval_trigPoly diff
    simp_rw [hzero_x, zero_pow two_ne_zero, integral_zero] at hparseval
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ => by positivity)).mp hparseval.symm
    have h0 := hall ω₀ (Finset.mem_univ ω₀)
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ hammingWeight ω₀ := by positivity
    have hsq0 : diff ω₀ ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hpos.ne'
    have hd0 : diff ω₀ = 0 := sq_eq_zero_iff.mp hsq0
    simp only [diff, Complex.sub_re] at hd0
    linarith
  have him : (modeOp U O ω₀ r c).im = (A ω₀ r c).im := by
    let diff : FreqVec d → ℝ := fun ω => (modeOp U O ω r c - A ω r c).im
    have hzero_x : ∀ x : Fin d → ℝ, ∑ ω : FreqVec d, diff ω * trigBasis ω x = 0 := fun x => by
      have h1 := congrFun (congrFun ((heisenbergObs_eq_sum_modeOp U O x).symm.trans (heq x)) r) c
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h1
      have hsub : ∑ ω : FreqVec d, ((trigBasis ω x : ℂ) * (modeOp U O ω r c - A ω r c)) = 0 := by
        have : ∑ ω : FreqVec d, ((trigBasis ω x : ℂ) * modeOp U O ω r c -
            (trigBasis ω x : ℂ) * A ω r c) = 0 := by
          rw [Finset.sum_sub_distrib, h1, sub_self]
        simpa [mul_sub] using this
      have him0 := congrArg Complex.im hsub
      rw [Complex.im_sum, Complex.zero_im] at him0
      rw [← him0]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [Complex.im_ofReal_mul]; dsimp only [diff]; ring
    have hparseval := parseval_trigPoly diff
    simp_rw [hzero_x, zero_pow two_ne_zero, integral_zero] at hparseval
    have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun ω _ => by positivity)).mp hparseval.symm
    have h0 := hall ω₀ (Finset.mem_univ ω₀)
    have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ hammingWeight ω₀ := by positivity
    have hsq0 : diff ω₀ ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hpos.ne'
    have hd0 : diff ω₀ = 0 := sq_eq_zero_iff.mp hsq0
    simp only [diff, Complex.sub_im] at hd0
    linarith
  exact Complex.ext hre him

private theorem rz1_conj_X (θ : ℝ) :
    (rz1 θ : Matrix Bool Bool ℂ)ᴴ * Cslib.Quantum.pauliX * (rz1 θ : Matrix Bool Bool ℂ) =
      (Real.cos θ : ℂ) • Cslib.Quantum.pauliX - (Real.sin θ : ℂ) • pauliY := by
  have hhalf : (starRingEnd ℂ) ((θ / 2 : ℝ) : ℂ) = ((θ / 2 : ℝ) : ℂ) := Complex.conj_ofReal _
  have hcos_sin_pos : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
    have h := Complex.exp_mul_I (θ : ℂ)
    rw [mul_comm] at h
    rw [h, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hcos_sin_neg : Complex.exp (-Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
    have h := Complex.exp_mul_I (-(θ : ℂ))
    simp only [Complex.cos_neg, Complex.sin_neg] at h
    have heq : -(θ : ℂ) * Complex.I = -Complex.I * (θ : ℂ) := by ring
    rw [heq] at h
    rw [h, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  ext y x
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool, rz1_apply,
    Cslib.Quantum.pauliX_apply, Matrix.sub_apply, Matrix.smul_apply, pauliY_apply, smul_eq_mul]
  cases y <;> cases x
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false,
      mul_zero, add_zero, zero_add, mul_one, Complex.star_def, ← Complex.exp_conj, map_mul,
      map_neg, Complex.conj_I, hhalf, neg_neg, and_self]
    rw [← Complex.exp_add]
    have hadd : Complex.I * ((θ / 2 : ℝ) : ℂ) + Complex.I * ((θ / 2 : ℝ) : ℂ) =
        Complex.I * (θ : ℂ) := by push_cast; ring
    rw [hadd, hcos_sin_pos]; ring
  · simp only [↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false,
      mul_zero, add_zero, zero_add, mul_one, Complex.star_def, ← Complex.exp_conj, map_mul,
      Complex.conj_I, hhalf, and_self]
    rw [← Complex.exp_add]
    have hadd : -Complex.I * ((θ / 2 : ℝ) : ℂ) + -Complex.I * ((θ / 2 : ℝ) : ℂ) =
        -Complex.I * (θ : ℂ) := by push_cast; ring
    rw [hadd, hcos_sin_neg]; ring
  · simp

private theorem eval_rotPrefixCircuit {N d k : ℕ} (hkd : k ≤ d) (hkN : 2 * k ≤ N) (hk : 0 < k)
    (x : Fin d → ℝ) :
    (rotPrefixCircuit hkd hkN hk).eval x =
      tensorUnitary (fun j : Fin N =>
        if hj : j.1 < k then rz1 (x ⟨j.1, lt_of_lt_of_le hj hkd⟩)
        else if j.1 = k then rz1 (∑ m ∈ Finset.univ.filter (fun m : Fin d => k ≤ m.1), x m)
        else 1) := by
  have hrz_mul : ∀ (a b : ℝ), rz1 a * rz1 b = rz1 (a + b) := fun a b => by
    apply Subtype.ext; ext y x
    rw [Submonoid.coe_mul, Matrix.mul_apply, Fintype.sum_bool]
    simp only [rz1_apply]
    cases y <;> cases x <;> simp [← Complex.exp_add] <;> congr 1 <;> ring
  have hrz_zero : rz1 0 = 1 := by
    apply Subtype.ext; ext y x
    simp only [rz1_apply, OneMemClass.coe_one, Matrix.one_apply]
    cases y <;> cases x <;> simp
  have hrz_single : ∀ (q : Fin N) (θ : ℝ),
      rzMatrix N q θ = tensorUnitary (fun j : Fin N => if j = q then rz1 θ else 1) := fun q θ => by
    apply Subtype.ext; ext y x
    rw [rzMatrix_apply, tensorUnitary_apply]
    by_cases hyx : y = x
    · subst hyx
      rw [ite_eq_left_iff.mpr fun h => absurd rfl h, Finset.prod_eq_single q]
      · simp [rz1_apply]
      · intro j _ hjq; simp [hjq]
      · intro hq; exact absurd (Finset.mem_univ q) hq
    · rw [ite_eq_right_iff.mpr fun h => absurd h hyx]
      have hex : ∃ j : Fin N, y j ≠ x j := by
        by_contra hall; push Not at hall; exact hyx (funext hall)
      obtain ⟨j, hj⟩ := hex
      refine (Finset.prod_eq_zero (Finset.mem_univ j) ?_).symm
      by_cases hjq : j = q
      · subst hjq; simp [rz1_apply, hj]
      · simp [hjq, hj]
  have heval_blocks1 : ∀ {m : ℕ} (U : ParamCircuit N m) (h1 : ∀ j, U.blocks j = 1)
      (y : Fin m → ℝ),
      U.eval y = tensorUnitary (fun q : Fin N =>
        rz1 (∑ j ∈ Finset.univ.filter (fun j : Fin m => U.wires j = q), y j)) := by
    intro m
    induction m with
    | zero =>
      intro U h1 y
      rw [ParamCircuit.eval_zero, h1 0]
      apply Subtype.ext; ext a b
      simp only [Finset.filter_eq_empty_iff.mpr (fun j _ => Fin.elim0 j), Finset.sum_empty,
        hrz_zero, tensorUnitary_apply, OneMemClass.coe_one, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · rw [ite_eq_right_iff.mpr fun h => absurd h hab]
        have hex : ∃ j : Fin N, a j ≠ b j := by
          by_contra hall; push Not at hall; exact hab (funext hall)
        obtain ⟨j, hj⟩ := hex
        exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])).symm
    | succ m ih =>
      intro U h1 y
      rw [ParamCircuit.eval_succ, h1 0, mul_one,
        ih U.tail (fun j => by rw [ParamCircuit.tail_blocks]; exact h1 j.succ), hrz_single,
        tensorUnitary_mul]
      congr 1; funext q
      by_cases hq : q = U.wires 0
      · subst hq
        rw [ite_eq_left_iff.mpr fun h => absurd rfl h, hrz_mul]
        congr 1
        have hfilt :
            (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => U.wires j = U.wires 0), y j) =
            y 0 + ∑ j ∈ Finset.univ.filter (fun j : Fin m => U.tail.wires j = U.wires 0),
              y j.succ := by
          simp_rw [Finset.sum_filter, Fin.sum_univ_succ, ParamCircuit.tail_wires]
          simp
        linarith [hfilt]
      · rw [ite_eq_right_iff.mpr fun h => absurd h hq, mul_one]
        congr 1
        simp_rw [Finset.sum_filter, Fin.sum_univ_succ, ParamCircuit.tail_wires]
        simp [Ne.symm hq]
  rw [heval_blocks1 _ (fun _ => rfl) x]
  congr 1; funext q
  have hrot_wires : ∀ j : Fin d, (rotPrefixCircuit hkd hkN hk).wires j =
      if h : j.1 < k then ⟨j.1, by omega⟩ else ⟨k, by omega⟩ := fun _ => rfl
  by_cases hqk : q.1 < k
  · simp only [hqk, ↓reduceDIte]
    congr 1
    have hfilt : (Finset.univ.filter fun j : Fin d => (rotPrefixCircuit hkd hkN hk).wires j = q) =
        {⟨q.1, lt_of_lt_of_le hqk hkd⟩} := by
      ext j
      rw [Finset.mem_filter, Finset.mem_singleton]
      simp only [Finset.mem_univ, true_and, hrot_wires]
      constructor
      · intro hj
        by_cases hjk : j.1 < k
        · simp only [hjk, ↓reduceDIte] at hj
          exact Fin.ext (by simpa using congrArg Fin.val hj)
        · simp only [hjk, ↓reduceDIte] at hj
          have hv := congrArg Fin.val hj
          dsimp at hv; omega
      · rintro rfl; simp [hqk]
    rw [hfilt, Finset.sum_singleton]
  · simp only [hqk, ↓reduceDIte]
    by_cases hqeq : q.1 = k
    · simp only [hqeq, ↓reduceIte]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext j
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, hrot_wires]
      by_cases hjk : j.1 < k
      · simp only [hjk, ↓reduceDIte]
        constructor
        · intro hj; have hv := congrArg Fin.val hj; dsimp at hv; omega
        · intro hge; omega
      · simp only [hjk, ↓reduceDIte]
        have hnot : k ≤ j.1 := not_lt.mp hjk
        exact ⟨fun _ => hnot, fun _ => Fin.ext hqeq.symm⟩
    · simp only [hqeq, ↓reduceIte]
      have hemp : (Finset.univ.filter fun j : Fin d =>
          (rotPrefixCircuit hkd hkN hk).wires j = q) = ∅ := by
        ext j
        rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, hrot_wires]
        by_cases hjk : j.1 < k
        · simp only [hjk, ↓reduceDIte]; intro hj
          have hv := congrArg Fin.val hj; dsimp at hv; omega
        · simp only [hjk, ↓reduceDIte]; intro hj
          have hv := congrArg Fin.val hj; dsimp at hv; omega
      rw [hemp, Finset.sum_empty, hrz_zero]

/-- Explicit purified hard-circuit family with exact DSE $\mathcal{M}^{(1)} = k$ and exact
second moment $\nu_f = \beta^2$ for every $\sigma : (\mathrm{Fin}\, k \to \mathrm{Bool}) \to
\mathrm{Bool}$ and $\beta \in (0, 2^{-k}]$. -/
theorem exists_hard_circuit_family {N d k : ℕ} (hk : 0 < k) (hkd : k ≤ d) (hkN : 2 * k ≤ N)
    {β : ℝ} (hβ_pos : 0 < β) (hβ_le : β ≤ (2 : ℝ)⁻¹ ^ k) :
    ∀ σ : (Fin k → Bool) → Bool,
      ∃ U : ParamCircuit N d,
        dse 1 (unifBoxMeasure d) U (zeroStateDensity N) (prefixXObs N k) = (k : ℝ) ∧
        (∀ x : Fin d → ℝ,
          targetFn U (zeroStateDensity N) (prefixXObs N k) x =
            ∑ b : Fin k → Bool,
              (β * (if σ b then (1 : ℝ) else -1)) * trigBasis (modeOfBits (d := d) b) x) ∧
        (∀ x : Fin d → ℝ, |targetFn U (zeroStateDensity N) (prefixXObs N k) x| ≤ 1) ∧
        secondMoment (targetFn U (zeroStateDensity N) (prefixXObs N k)) = β ^ 2 := by
  intro σ
  -- Step 1: Compute `heisenbergObs` and `modeOp` of `rotPrefixCircuit`
  let Ubase := rotPrefixCircuit hkd hkN hk
  let pauliXY (b : Fin k → Bool) : PauliString N :=
    fun j => if h : j.1 < k then (if b ⟨j.1, h⟩ then .Y else .X) else .I
  let pauliXY_k (b : Fin k → Bool) : PauliString k :=
    fun j => if b j then .Y else .X
  let wtB (b : Fin k → Bool) : ℕ := (Finset.univ.filter fun i : Fin k => b i = true).card
  let Qop (b : Fin k → Bool) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
    ((-1 : ℂ) ^ wtB b) • pauliStringMatrix N (pauliXY b)
  let Qop_k (b : Fin k → Bool) : Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
    ((-1 : ℂ) ^ wtB b) • pauliStringMatrix k (pauliXY_k b)
  have hheis_base : ∀ x : Fin d → ℝ,
      heisenbergObs Ubase (prefixXObs N k) x =
        ∑ b : Fin k → Bool, (trigBasis (modeOfBits (d := d) b) x : ℂ) • Qop b := by
    intro x
    rw [heisenbergObs_eq, eval_rotPrefixCircuit, prefixXObs_eq, pauliStringMatrix_eq_of,
      tensorUnitary_conj_prod]
    have hfactor : ∀ (j : Fin N) (yj xj : Bool),
        ((if hj : j.1 < k then rz1 (x ⟨j.1, lt_of_lt_of_le hj hkd⟩)
          else if j.1 = k then rz1 (∑ m ∈ Finset.univ.filter (fun m : Fin d => k ≤ m.1), x m)
          else 1 : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ)ᴴ *
          pauli1Matrix (if j.1 < k then .X else .I) *
          ((if hj : j.1 < k then rz1 (x ⟨j.1, lt_of_lt_of_le hj hkd⟩)
            else if j.1 = k then rz1 (∑ m ∈ Finset.univ.filter (fun m : Fin d => k ≤ m.1), x m)
            else 1 : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ) =
        if hj : j.1 < k then
          (Real.cos (x ⟨j.1, lt_of_lt_of_le hj hkd⟩) : ℂ) • Cslib.Quantum.pauliX -
            (Real.sin (x ⟨j.1, lt_of_lt_of_le hj hkd⟩) : ℂ) • pauliY
        else 1 := by
      intro j _ _
      by_cases hj : j.1 < k
      · simp only [hj, ↓reduceDIte, ↓reduceIte, pauli1Matrix_X]
        exact rz1_conj_X _
      · simp only [hj, ↓reduceDIte, ↓reduceIte, pauli1Matrix_I, Matrix.mul_one]
        by_cases hjeq : j.1 = k
        · simp only [hjeq, ↓reduceIte]
          simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp (rz1 _).2
        · simp [hjeq]
    ext y z
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hprod_split :
        (∏ j : Fin N,
          (((if hj : j.1 < k then rz1 (x ⟨j.1, lt_of_lt_of_le hj hkd⟩)
            else if j.1 = k then rz1 (∑ m ∈ Finset.univ.filter (fun m : Fin d => k ≤ m.1), x m)
            else 1 : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ)ᴴ *
            pauli1Matrix (if j.1 < k then .X else .I) *
            ((if hj : j.1 < k then rz1 (x ⟨j.1, lt_of_lt_of_le hj hkd⟩)
              else if j.1 = k then rz1 (∑ m ∈ Finset.univ.filter (fun m : Fin d => k ≤ m.1), x m)
              else 1 : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ)) (y j) (z j)) =
        (∏ j : Fin N, (if j.1 < k then (1 : ℂ) else (1 : Matrix Bool Bool ℂ) (y j) (z j))) *
        (∏ i : Fin k,
          ((Real.cos (x ⟨i.1, lt_of_lt_of_le i.2 hkd⟩) : ℂ) *
              Cslib.Quantum.pauliX (y ⟨i.1, by omega⟩) (z ⟨i.1, by omega⟩) +
            (-((Real.sin (x ⟨i.1, lt_of_lt_of_le i.2 hkd⟩) : ℂ) *
              pauliY (y ⟨i.1, by omega⟩) (z ⟨i.1, by omega⟩))))) := by
      have hrep : ∀ j : Fin N,
          (((if hj : j.1 < k then rz1 (x ⟨j.1, lt_of_lt_of_le hj hkd⟩)
            else if j.1 = k then rz1 (∑ m ∈ Finset.univ.filter (fun m : Fin d => k ≤ m.1), x m)
            else 1 : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ)ᴴ *
            pauli1Matrix (if j.1 < k then .X else .I) *
            ((if hj : j.1 < k then rz1 (x ⟨j.1, lt_of_lt_of_le hj hkd⟩)
              else if j.1 = k then rz1 (∑ m ∈ Finset.univ.filter (fun m : Fin d => k ≤ m.1), x m)
              else 1 : Matrix.unitaryGroup Bool ℂ) : Matrix Bool Bool ℂ)) (y j) (z j) =
          (if j.1 < k then (1 : ℂ) else (1 : Matrix Bool Bool ℂ) (y j) (z j)) *
          (if hj : j.1 < k then
            (Real.cos (x ⟨j.1, lt_of_lt_of_le hj hkd⟩) : ℂ) *
              Cslib.Quantum.pauliX (y j) (z j) +
              (-((Real.sin (x ⟨j.1, lt_of_lt_of_le hj hkd⟩) : ℂ) * pauliY (y j) (z j)))
          else 1) := fun j => by
        rw [hfactor j (y j) (z j)]
        by_cases hj : j.1 < k
        · simp [hj, sub_eq_add_neg]
        · simp [hj]
      simp_rw [hrep, Finset.prod_mul_distrib]
      congr 1
      let emb : Fin k ↪ Fin N := ⟨fun i => ⟨i.1, by omega⟩,
        fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hsub :
          (∏ j : Fin N, if hj : j.1 < k then
            (Real.cos (x ⟨j.1, lt_of_lt_of_le hj hkd⟩) : ℂ) *
              Cslib.Quantum.pauliX (y j) (z j) +
              (-((Real.sin (x ⟨j.1, lt_of_lt_of_le hj hkd⟩) : ℂ) * pauliY (y j) (z j)))
          else 1) =
          ∏ j ∈ Finset.univ.map emb, if hj : j.1 < k then
            (Real.cos (x ⟨j.1, lt_of_lt_of_le hj hkd⟩) : ℂ) *
              Cslib.Quantum.pauliX (y j) (z j) +
              (-((Real.sin (x ⟨j.1, lt_of_lt_of_le hj hkd⟩) : ℂ) * pauliY (y j) (z j)))
          else 1 := by
        symm
        refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
        have hnot : ¬j.1 < k := fun hlt =>
          hj (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [hnot]
      have hemb_eq : ∀ i : Fin k, emb i = ⟨i.1, by omega⟩ := fun _ => rfl
      rw [hsub, Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hemb_eq i]
      simp only [i.2, ↓reduceDIte]
    rw [hprod_split]
    let term (i : Fin k) (bi : Bool) : ℂ :=
      if bi then
        -((Real.sin (x ⟨i.1, lt_of_lt_of_le i.2 hkd⟩) : ℂ) *
          pauliY (y ⟨i.1, by omega⟩) (z ⟨i.1, by omega⟩))
      else
        (Real.cos (x ⟨i.1, lt_of_lt_of_le i.2 hkd⟩) : ℂ) *
          Cslib.Quantum.pauliX (y ⟨i.1, by omega⟩) (z ⟨i.1, by omega⟩)
    have hsum_bool : ∀ i : Fin k,
        (Real.cos (x ⟨i.1, lt_of_lt_of_le i.2 hkd⟩) : ℂ) *
            Cslib.Quantum.pauliX (y ⟨i.1, by omega⟩) (z ⟨i.1, by omega⟩) +
          (-((Real.sin (x ⟨i.1, lt_of_lt_of_le i.2 hkd⟩) : ℂ) *
            pauliY (y ⟨i.1, by omega⟩) (z ⟨i.1, by omega⟩))) =
        ∑ bi : Bool, term i bi := fun i => by
      rw [Fintype.sum_bool]; simp only [term, ↓reduceIte, Bool.false_eq_true]; ring
    simp_rw [hsum_bool, Fintype.prod_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have htrig_b : (trigBasis (modeOfBits (d := d) b) x : ℂ) =
        ∏ i : Fin k, if b i then (Real.sin (x ⟨i.1, lt_of_lt_of_le i.2 hkd⟩) : ℂ)
          else (Real.cos (x ⟨i.1, lt_of_lt_of_le i.2 hkd⟩) : ℂ) := by
      rw [trigBasis_eq, Complex.ofReal_prod]
      let emb : Fin k ↪ Fin d := ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 hkd⟩,
        fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hsub :
          (∏ j : Fin d, (trigFactor (modeOfBits (d := d) b j) (x j) : ℂ)) =
          ∏ j ∈ Finset.univ.map emb, (trigFactor (modeOfBits (d := d) b j) (x j) : ℂ) := by
        symm
        refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
        have hnot : ¬j.1 < k := fun hlt =>
          hj (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [modeOfBits, hnot]
      rw [hsub, Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ => ?_
      change (trigFactor (modeOfBits (d := d) b ⟨i.1, lt_of_lt_of_le i.2 hkd⟩)
        (x ⟨i.1, lt_of_lt_of_le i.2 hkd⟩) : ℂ) = _
      simp only [modeOfBits, i.2, ↓reduceDIte]
      cases b i <;> simp
    have hQop_b : Qop b y z =
        (∏ j : Fin N, if j.1 < k then (1 : ℂ) else (1 : Matrix Bool Bool ℂ) (y j) (z j)) *
        (∏ i : Fin k, (if b i then (-1 : ℂ) else 1) *
          (if b i then pauliY (y ⟨i.1, by omega⟩) (z ⟨i.1, by omega⟩)
           else Cslib.Quantum.pauliX (y ⟨i.1, by omega⟩) (z ⟨i.1, by omega⟩))) := by
      simp only [Qop, Matrix.smul_apply, smul_eq_mul, pauliStringMatrix_apply]
      have hwt_prod : ((-1 : ℂ) ^ wtB b) = ∏ i : Fin k, if b i then (-1 : ℂ) else 1 := by
        rw [← Finset.prod_filter, Finset.prod_const]
      rw [hwt_prod, Finset.prod_mul_distrib]
      have hpauli_split :
          (∏ j : Fin N, pauli1Matrix (pauliXY b j) (y j) (z j)) =
          (∏ j : Fin N, if j.1 < k then (1 : ℂ) else (1 : Matrix Bool Bool ℂ) (y j) (z j)) *
          (∏ i : Fin k, if b i then pauliY (y ⟨i.1, by omega⟩) (z ⟨i.1, by omega⟩)
            else Cslib.Quantum.pauliX (y ⟨i.1, by omega⟩) (z ⟨i.1, by omega⟩)) := by
        have hrep : ∀ j : Fin N, pauli1Matrix (pauliXY b j) (y j) (z j) =
            (if j.1 < k then (1 : ℂ) else (1 : Matrix Bool Bool ℂ) (y j) (z j)) *
            (if hj : j.1 < k then
              if b ⟨j.1, hj⟩ then pauliY (y j) (z j) else Cslib.Quantum.pauliX (y j) (z j)
            else 1) := fun j => by
          by_cases hj : j.1 < k
          · simp only [pauliXY, hj, ↓reduceDIte, ↓reduceIte, one_mul]
            cases b ⟨j.1, hj⟩ <;> simp
          · simp [pauliXY, hj]
        simp_rw [hrep, Finset.prod_mul_distrib]
        congr 1
        let emb : Fin k ↪ Fin N := ⟨fun i => ⟨i.1, by omega⟩,
          fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
        have hsub :
            (∏ j : Fin N, if hj : j.1 < k then
              if b ⟨j.1, hj⟩ then pauliY (y j) (z j) else Cslib.Quantum.pauliX (y j) (z j)
            else 1) =
            ∏ j ∈ Finset.univ.map emb, if hj : j.1 < k then
              if b ⟨j.1, hj⟩ then pauliY (y j) (z j) else Cslib.Quantum.pauliX (y j) (z j)
            else 1 := by
          symm
          refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
          have hnot : ¬j.1 < k := fun hlt =>
            hj (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simp [hnot]
        have hemb_eq : ∀ i : Fin k, emb i = ⟨i.1, by omega⟩ := fun _ => rfl
        rw [hsub, Finset.prod_map]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hemb_eq i]
        simp only [i.2, ↓reduceDIte]
      rw [hpauli_split]; ring
    rw [htrig_b, hQop_b]
    rw [mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    cases b i <;> simp only [term, Bool.false_eq_true, ↓reduceIte] <;> ring
  -- Deduce exact `modeOp Ubase`
  have hmode_base : ∀ ω : FreqVec d,
      modeOp Ubase (prefixXObs N k) ω =
        if h : ∃ b : Fin k → Bool, ω = modeOfBits (d := d) b then Qop h.choose else 0 := by
    apply modeOp_eq_of_heisenbergObs_eq Ubase (prefixXObs N k)
    intro x
    rw [hheis_base x]
    let emb : (Fin k → Bool) ↪ FreqVec d := ⟨modeOfBits (d := d), modeOfBits_injective hkd⟩
    have hsum_map :
        (∑ b : Fin k → Bool, (trigBasis (modeOfBits (d := d) b) x : ℂ) • Qop b) =
        ∑ ω ∈ Finset.univ.map emb,
          (trigBasis ω x : ℂ) •
            (if h : ∃ b : Fin k → Bool, ω = modeOfBits (d := d) b then Qop h.choose else 0) := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hex : ∃ b' : Fin k → Bool, emb b = modeOfBits (d := d) b' := ⟨b, rfl⟩
      simp only [hex, ↓reduceDIte]
      have hch : hex.choose = b := modeOfBits_injective hkd hex.choose_spec.symm
      rw [hch]; rfl
    rw [hsum_map]
    refine Finset.sum_subset (Finset.subset_univ _) fun ω _ hω => ?_
    have hnot : ¬∃ b : Fin k → Bool, ω = modeOfBits (d := d) b := by
      rintro ⟨b, rfl⟩; exact hω (Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩)
    simp [hnot]
  -- Step 2: Construct `k`-qubit density matrix `τ` and prove Hermiticity, PSD, trace 1
  let sgn (b : Fin k → Bool) : ℝ := if σ b then 1 else -1
  let τ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
    (((2 : ℂ) ^ k)⁻¹) • (1 + ∑ b : Fin k → Bool, ((β * sgn b : ℝ) : ℂ) • Qop_k b)
  have hQop_k_herm : ∀ b : Fin k → Bool, (Qop_k b).IsHermitian := fun b => by
    dsimp only [Qop_k]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (pauliStringMatrix_isHermitian k _).eq]
    congr 1; simp
  have hQop_k_sq : ∀ b : Fin k → Bool, Qop_k b * Qop_k b = 1 := fun b => by
    dsimp only [Qop_k]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliStringMatrix_mul_self,
      ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  have hτ_herm : τ.IsHermitian := by
    dsimp only [τ]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one, Matrix.conjTranspose_sum]
    have h2star : star (((2 : ℂ) ^ k)⁻¹) = ((2 : ℂ) ^ k)⁻¹ := by simp
    rw [h2star]
    congr 2
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hQop_k_herm b).eq]
  have hτ_psd : τ.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hτ_herm, fun v => ?_⟩
    have hv_norm : star v ⬝ᵥ v = ((∑ x : Fin k → Bool, ‖v x‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hQ_bound : ∀ b : Fin k → Bool,
        (star v ⬝ᵥ (Qop_k b *ᵥ v)).im = 0 ∧
        |(star v ⬝ᵥ (Qop_k b *ᵥ v)).re| ≤ ∑ x : Fin k → Bool, ‖v x‖ ^ 2 := fun b => by
      have hreal : star (star v ⬝ᵥ (Qop_k b *ᵥ v)) = star v ⬝ᵥ (Qop_k b *ᵥ v) := by
        conv_lhs =>
          rw [star_dotProduct, star_star, Matrix.star_mulVec,
            ← dotProduct_mulVec, (hQop_k_herm b).eq]
      have him : (star v ⬝ᵥ (Qop_k b *ᵥ v)).im = 0 := by
        have h := congrArg Complex.im hreal
        simp only [Complex.star_def, Complex.conj_im] at h; linarith
      have hQv_norm : star (Qop_k b *ᵥ v) ⬝ᵥ (Qop_k b *ᵥ v) = star v ⬝ᵥ v := by
        rw [Matrix.star_mulVec, dotProduct_mulVec, Matrix.vecMul_vecMul, (hQop_k_herm b).eq,
          hQop_k_sq b, Matrix.vecMul_one]
      have hnn_sub : 0 ≤ (star (Qop_k b *ᵥ v - v) ⬝ᵥ (Qop_k b *ᵥ v - v)).re := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_nonneg fun x _ => ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        exact sq_nonneg _
      have hnn_add : 0 ≤ (star (Qop_k b *ᵥ v + v) ⬝ᵥ (Qop_k b *ᵥ v + v)).re := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_nonneg fun x _ => ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        exact sq_nonneg _
      have hcross : star (Qop_k b *ᵥ v) ⬝ᵥ v = star v ⬝ᵥ (Qop_k b *ᵥ v) := by
        rw [Matrix.star_mulVec, dotProduct_mulVec, (hQop_k_herm b).eq, dotProduct_comm]
      have hexp_sub : star (Qop_k b *ᵥ v - v) ⬝ᵥ (Qop_k b *ᵥ v - v) =
          2 * (star v ⬝ᵥ v) - 2 * (star v ⬝ᵥ (Qop_k b *ᵥ v)) := by
        simp only [star_sub, sub_dotProduct, dotProduct_sub, hQv_norm, hcross]; ring
      have hexp_add : star (Qop_k b *ᵥ v + v) ⬝ᵥ (Qop_k b *ᵥ v + v) =
          2 * (star v ⬝ᵥ v) + 2 * (star v ⬝ᵥ (Qop_k b *ᵥ v)) := by
        simp only [star_add, add_dotProduct, dotProduct_add, hQv_norm, hcross]; ring
      rw [hexp_sub, hv_norm] at hnn_sub
      rw [hexp_add, hv_norm] at hnn_add
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        zero_mul, sub_zero, Complex.ofReal_re] at hnn_sub hnn_add
      exact ⟨him, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hexp_τ : star v ⬝ᵥ (τ *ᵥ v) =
        (((2 : ℝ) ^ k)⁻¹ * ((∑ x : Fin k → Bool, ‖v x‖ ^ 2) +
          ∑ b : Fin k → Bool, (β * sgn b) * (star v ⬝ᵥ (Qop_k b *ᵥ v)).re) : ℝ) := by
      dsimp only [τ]
      rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.add_mulVec, Matrix.one_mulVec,
        dotProduct_add, hv_norm, Matrix.sum_mulVec, dotProduct_sum]
      simp_rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hterm : ∀ b : Fin k → Bool,
          ((β * sgn b : ℝ) : ℂ) * (star v ⬝ᵥ (Qop_k b *ᵥ v)) =
            (((β * sgn b) * (star v ⬝ᵥ (Qop_k b *ᵥ v)).re : ℝ) : ℂ) := fun b => by
        have hre : star v ⬝ᵥ (Qop_k b *ᵥ v) = ((star v ⬝ᵥ (Qop_k b *ᵥ v)).re : ℂ) :=
          Complex.ext rfl (by simp [(hQ_bound b).1])
        conv_lhs => rw [hre]
        rw [← Complex.ofReal_mul]
      simp_rw [hterm, ← Complex.ofReal_sum, ← Complex.ofReal_add]
      push_cast; rfl
    rw [hexp_τ, Complex.le_def]
    refine ⟨?_, by simp only [Complex.zero_im, Complex.ofReal_im]⟩
    simp only [Complex.zero_re, Complex.ofReal_re]
    refine mul_nonneg (by positivity) ?_
    have hsum_ge : -(∑ x : Fin k → Bool, ‖v x‖ ^ 2) ≤
        ∑ b : Fin k → Bool, (β * sgn b) * (star v ⬝ᵥ (Qop_k b *ᵥ v)).re := by
      have habs_le : ∀ b : Fin k → Bool,
          -((2 : ℝ)⁻¹ ^ k * ∑ x : Fin k → Bool, ‖v x‖ ^ 2) ≤
            (β * sgn b) * (star v ⬝ᵥ (Qop_k b *ᵥ v)).re := fun b => by
        have h1 : |(β * sgn b) * (star v ⬝ᵥ (Qop_k b *ᵥ v)).re| ≤
            (2 : ℝ)⁻¹ ^ k * ∑ x : Fin k → Bool, ‖v x‖ ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos hβ_pos]
          have hs1 : |sgn b| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
          rw [hs1, mul_one]
          exact mul_le_mul hβ_le (hQ_bound b).2 (abs_nonneg _) (by positivity)
        exact (abs_le.mp h1).1
      calc
        -(∑ x : Fin k → Bool, ‖v x‖ ^ 2)
          = ∑ _b : Fin k → Bool, -((2 : ℝ)⁻¹ ^ k * ∑ x : Fin k → Bool, ‖v x‖ ^ 2) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, inv_pow]
              have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
              field_simp [h2k]
        _ ≤ ∑ b : Fin k → Bool, (β * sgn b) * (star v ⬝ᵥ (Qop_k b *ᵥ v)).re :=
            Finset.sum_le_sum fun b _ => habs_le b
    linarith
  have hτ_trace : τ.trace = 1 := by
    dsimp only [τ]
    rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Matrix.trace_sum, smul_eq_mul]
    have htr0 : ∀ b : Fin k → Bool, (((β * sgn b : ℝ) : ℂ) • Qop_k b).trace = 0 := fun b => by
      rw [Matrix.trace_smul, smul_eq_mul]
      dsimp only [Qop_k]
      rw [Matrix.trace_smul, smul_eq_mul]
      have hne : pauliXY_k b ≠ pauliId k := by
        intro h
        have h0 := congrFun h ⟨0, hk⟩
        rw [pauliId_apply] at h0
        dsimp only [pauliXY_k] at h0
        cases hb0 : b ⟨0, hk⟩ <;> simp [hb0] at h0
      have htrP : (pauliStringMatrix k (pauliXY_k b)).trace = 0 := by
        have h := trace_pauliStringMatrix_mul k (pauliId k) (pauliXY_k b)
        rw [pauliStringMatrix_pauliId, Matrix.one_mul] at h
        rw [h, ite_eq_right_iff.mpr fun heq => absurd heq.symm hne]
      rw [htrP, mul_zero, mul_zero]
    simp_rw [htr0, Finset.sum_const_zero, add_zero, Nat.cast_pow, Nat.cast_ofNat]
    have h2k : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    exact inv_mul_cancel₀ h2k
  -- Step 3: Purify `τ` onto `Fin N → Bool` via spectral decomposition (`2 * k ≤ N`)
  let Wτ : Matrix.unitaryGroup (Fin k → Bool) ℂ := hτ_herm.eigenvectorUnitary
  let ev : (Fin k → Bool) → ℝ := hτ_herm.eigenvalues
  have hev_nn : ∀ a, 0 ≤ ev a := hτ_psd.eigenvalues_nonneg
  have hτ_spec : τ = (Wτ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) *
      Matrix.diagonal (fun a => (ev a : ℂ)) *
      (Wτ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)ᴴ := by
    have h := hτ_herm.spectral_theorem
    simpa [Wτ, ev, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using h
  have hsum_ev : ∑ a : Fin k → Bool, ev a = 1 := by
    have htr : τ.trace = ∑ a : Fin k → Bool, (ev a : ℂ) := by
      rw [hτ_spec, Matrix.trace_mul_cycle]
      have hWW : (Wτ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)ᴴ *
          (Wτ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) = 1 := by
        simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Wτ.2
      rw [hWW, Matrix.one_mul, Matrix.trace_diagonal]
    rw [hτ_trace] at htr
    have hre := congrArg Complex.re htr
    rw [Complex.one_re, Complex.re_sum] at hre
    simpa using hre.symm
  let sysPart (z : Fin N → Bool) : Fin k → Bool := fun i => z ⟨i.1, by omega⟩
  let ancPart (z : Fin N → Bool) : Fin k → Bool := fun i => z ⟨k + i.1, by omega⟩
  let tailZero (z : Fin N → Bool) : Prop := ∀ j : Fin N, 2 * k ≤ j.1 → z j = false
  let pack (x a : Fin k → Bool) : Fin N → Bool := fun j =>
    if h1 : j.1 < k then x ⟨j.1, h1⟩
    else if h2 : j.1 < 2 * k then a ⟨j.1 - k, by omega⟩
    else false
  let Ψ : (Fin N → Bool) → ℂ := fun z =>
    if tailZero z then
      (Real.sqrt (ev (ancPart z)) : ℂ) *
        (Wτ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) (sysPart z) (ancPart z)
    else 0
  have hΨ_norm : ∑ z : Fin N → Bool, ‖Ψ z‖ ^ 2 = 1 := by
    let emb : (Fin k → Bool) × (Fin k → Bool) ↪ (Fin N → Bool) :=
      ⟨fun p => pack p.1 p.2, fun ⟨x₁, a₁⟩ ⟨x₂, a₂⟩ h => by
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · have hi := congrFun h ⟨i.1, by omega⟩
          simpa [pack, i.2] using hi
        · have hi := congrFun h ⟨k + i.1, by omega⟩
          have h1 : ¬(k + i.1 < k) := by omega
          have h2 : k + i.1 < 2 * k := by omega
          simpa [pack, h1, h2] using hi⟩
    have hsub : ∑ z : Fin N → Bool, ‖Ψ z‖ ^ 2 =
        ∑ z ∈ Finset.univ.map emb, ‖Ψ z‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
      have hnt : ¬tailZero z := fun ht => by
        apply hz
        refine Finset.mem_map.mpr ⟨(sysPart z, ancPart z), Finset.mem_univ _, ?_⟩
        funext j
        change pack (sysPart z) (ancPart z) j = z j
        dsimp only [pack, sysPart, ancPart]
        by_cases h1 : j.1 < k
        · simp [h1]
        · by_cases h2 : j.1 < 2 * k
          · simp only [h1, h2, ↓reduceDIte]
            congr 1; apply Fin.ext; dsimp; omega
          · simp only [h1, h2, ↓reduceDIte]; exact (ht j (by omega)).symm
      simp [Ψ, hnt]
    rw [hsub, Finset.sum_map, Fintype.sum_prod_type, Finset.sum_comm]
    have hpack_props : ∀ (x a : Fin k → Bool),
        tailZero (pack x a) ∧ sysPart (pack x a) = x ∧ ancPart (pack x a) = a := fun x a => by
      refine ⟨fun j hj => ?_, funext fun i => ?_, funext fun i => ?_⟩
      · have h1 : ¬j.1 < k := by omega
        have h2 : ¬j.1 < 2 * k := by omega
        simp [pack, h1, h2]
      · simp [sysPart, pack, i.2]
      · have h1 : ¬(k + i.1 < k) := by omega
        have h2 : k + i.1 < 2 * k := by omega
        simp [ancPart, pack, h1, h2]
    have hinner : ∀ a : Fin k → Bool,
        ∑ x : Fin k → Bool, ‖Ψ (emb (x, a))‖ ^ 2 = ev a := fun a => by
      have hterm : ∀ x : Fin k → Bool,
          ‖Ψ (emb (x, a))‖ ^ 2 =
            ev a * ‖(Wτ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) x a‖ ^ 2 := fun x => by
        obtain ⟨ht, hs, ha⟩ := hpack_props x a
        change ‖Ψ (pack x a)‖ ^ 2 = _
        simp only [Ψ, ht, hs, ha, ↓reduceIte, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hev_nn a)]
      simp_rw [hterm, ← Finset.mul_sum]
      have hcol1 : ∑ x : Fin k → Bool,
          ‖(Wτ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) x a‖ ^ 2 = 1 := by
        have hWW : (Wτ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)ᴴ *
            (Wτ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) = 1 := by
          simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp Wτ.2
        have h := congrFun (congrFun hWW a) a
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
        have hre := congrArg Complex.re h
        rw [Complex.re_sum, Complex.one_re] at hre
        rw [← hre]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hcol1, mul_one]
    simp_rw [hinner]
    exact hsum_ev
  -- Step 4: Prepare `|Ψ⟩` from `|0^N⟩` via `householderUnitary` and precompose `Ubase`
  let Vσ := householderUnitary (fun _ : Fin N => false) Ψ hΨ_norm
  let Uσ := Ubase.precompose Vσ
  have htr_Qop : ∀ b : Fin k → Bool,
      (zeroStateDensity N * modeOp Uσ (prefixXObs N k) (modeOfBits (d := d) b)).trace =
        ((β * sgn b : ℝ) : ℂ) := by
    intro b
    rw [modeOp_precompose, hmode_base]
    have hex : ∃ b' : Fin k → Bool, modeOfBits (d := d) b = modeOfBits (d := d) b' := ⟨b, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hch : hex.choose = b := modeOfBits_injective hkd hex.choose_spec.symm
    rw [hch]
    have hexp_psi :
        (zeroStateDensity N *
          ((Vσ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ * Qop b *
            (Vσ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ))).trace =
        ∑ y : Fin N → Bool, ∑ z : Fin N → Bool, star (Ψ y) * Qop b y z * Ψ z := by
      rw [trace_zeroStateDensity_mul]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
      have hy : (Vσ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y (fun _ => false) = Ψ y :=
        householderUnitary_apply_col _ Ψ hΨ_norm y
      have hz : (Vσ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) z (fun _ => false) = Ψ z :=
        householderUnitary_apply_col _ Ψ hΨ_norm z
      rw [hy, hz]
    rw [hexp_psi]
    have hred :
        ∑ y : Fin N → Bool, ∑ z : Fin N → Bool, star (Ψ y) * Qop b y z * Ψ z =
        (τ * Qop_k b).trace := by
      let emb : (Fin k → Bool) × (Fin k → Bool) ↪ (Fin N → Bool) :=
        ⟨fun p => pack p.1 p.2, fun ⟨x₁, a₁⟩ ⟨x₂, a₂⟩ h => by
          refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
          · have hi := congrFun h ⟨i.1, by omega⟩; simpa [pack, i.2] using hi
          · have hi := congrFun h ⟨k + i.1, by omega⟩
            have h1 : ¬(k + i.1 < k) := by omega
            have h2 : k + i.1 < 2 * k := by omega
            simpa [pack, h1, h2] using hi⟩
      have hpack_props : ∀ (x a : Fin k → Bool),
          tailZero (pack x a) ∧ sysPart (pack x a) = x ∧ ancPart (pack x a) = a := fun x a => by
        refine ⟨fun j hj => ?_, funext fun i => ?_, funext fun i => ?_⟩
        · have h1 : ¬j.1 < k := by omega
          have h2 : ¬j.1 < 2 * k := by omega
          simp [pack, h1, h2]
        · simp [sysPart, pack, i.2]
        · have h1 : ¬(k + i.1 < k) := by omega
          have h2 : k + i.1 < 2 * k := by omega
          simp [ancPart, pack, h1, h2]
      have hsub_y :
          (∑ y : Fin N → Bool, ∑ z : Fin N → Bool, star (Ψ y) * Qop b y z * Ψ z) =
          ∑ y ∈ Finset.univ.map emb, ∑ z ∈ Finset.univ.map emb,
            star (Ψ y) * Qop b y z * Ψ z := by
        have hstep1 :
            (∑ y : Fin N → Bool, ∑ z : Fin N → Bool, star (Ψ y) * Qop b y z * Ψ z) =
            ∑ y ∈ Finset.univ.map emb, ∑ z : Fin N → Bool, star (Ψ y) * Qop b y z * Ψ z := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
          have hnt : ¬tailZero y := fun ht => by
            apply hy; refine Finset.mem_map.mpr ⟨(sysPart y, ancPart y), Finset.mem_univ _, ?_⟩
            funext j; change pack (sysPart y) (ancPart y) j = y j
            dsimp only [pack, sysPart, ancPart]
            by_cases h1 : j.1 < k
            · simp [h1]
            · by_cases h2 : j.1 < 2 * k
              · simp only [h1, h2, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
              · simp only [h1, h2, ↓reduceDIte]; exact (ht j (by omega)).symm
          refine Finset.sum_eq_zero fun z _ => by simp [Ψ, hnt]
        rw [hstep1]
        refine Finset.sum_congr rfl fun y _ => ?_
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
        have hnt : ¬tailZero z := fun ht => by
          apply hz; refine Finset.mem_map.mpr ⟨(sysPart z, ancPart z), Finset.mem_univ _, ?_⟩
          funext j; change pack (sysPart z) (ancPart z) j = z j
          dsimp only [pack, sysPart, ancPart]
          by_cases h1 : j.1 < k
          · simp [h1]
          · by_cases h2 : j.1 < 2 * k
            · simp only [h1, h2, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp; omega
            · simp only [h1, h2, ↓reduceDIte]; exact (ht j (by omega)).symm
        simp [Ψ, hnt]
      rw [hsub_y, Finset.sum_map]
      simp_rw [Finset.sum_map, Fintype.sum_prod_type]
      have hQ_pack : ∀ (x₁ a₁ x₂ a₂ : Fin k → Bool),
          Qop b (emb (x₁, a₁)) (emb (x₂, a₂)) =
            if a₁ = a₂ then Qop_k b x₁ x₂ else 0 := fun x₁ a₁ x₂ a₂ => by
        change Qop b (pack x₁ a₁) (pack x₂ a₂) = _
        simp only [Qop, Qop_k, Matrix.smul_apply, smul_eq_mul, pauliStringMatrix_apply]
        by_cases ha : a₁ = a₂
        · subst ha
          rw [ite_eq_left_iff.mpr fun h => absurd rfl h]
          congr 1
          let embk : Fin k ↪ Fin N := ⟨fun i => ⟨i.1, by omega⟩,
            fun u v h => Fin.ext (by simpa using congrArg Fin.val h)⟩
          have hsub : (∏ j : Fin N, pauli1Matrix (pauliXY b j) (pack x₁ a₁ j) (pack x₂ a₁ j)) =
              ∏ j ∈ Finset.univ.map embk,
                pauli1Matrix (pauliXY b j) (pack x₁ a₁ j) (pack x₂ a₁ j) := by
            symm
            refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
            have hnot : ¬j.1 < k := fun hlt =>
              hj (Finset.mem_map.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            simp only [pauliXY, hnot, ↓reduceDIte, pauli1Matrix_I, Matrix.one_apply]
            by_cases h2 : j.1 < 2 * k
            · simp [pack, hnot, h2]
            · simp [pack, hnot, h2]
          rw [hsub, Finset.prod_map]
          refine Finset.prod_congr rfl fun i _ => ?_
          change pauli1Matrix (pauliXY b ⟨i.1, by omega⟩)
            (pack x₁ a₁ ⟨i.1, by omega⟩) (pack x₂ a₁ ⟨i.1, by omega⟩) = _
          simp [pauliXY, pauliXY_k, pack, i.2]
        · rw [ite_eq_right_iff.mpr fun h => absurd h ha]
          have hex_i : ∃ i : Fin k, a₁ i ≠ a₂ i := by
            by_contra hall; push Not at hall; exact ha (funext hall)
          obtain ⟨i, hi⟩ := hex_i
          have hprod0 : ∏ j : Fin N, pauli1Matrix (pauliXY b j) (pack x₁ a₁ j) (pack x₂ a₂ j) =
            0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ ⟨k + i.1, by omega⟩) ?_
            have h1 : ¬(k + i.1 < k) := by omega
            have h2 : k + i.1 < 2 * k := by omega
            simp [pauliXY, pack, h1, h2, hi]
          rw [hprod0, mul_zero]
      simp_rw [hQ_pack]
      have hcollapse :
          (∑ x₁ : Fin k → Bool, ∑ a₁ : Fin k → Bool, ∑ x₂ : Fin k → Bool, ∑ a₂ : Fin k → Bool,
            star (Ψ (emb (x₁, a₁))) * (if a₁ = a₂ then Qop_k b x₁ x₂ else 0) *
              Ψ (emb (x₂, a₂))) =
          ∑ x₁ : Fin k → Bool, ∑ x₂ : Fin k → Bool,
            (∑ a : Fin k → Bool,
              (Wτ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) x₂ a * (ev a : ℂ) *
                star ((Wτ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) x₁ a)) *
            Qop_k b x₁ x₂ := by
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_eq_single a₁]
        · obtain ⟨ht1, hs1, ha1⟩ := hpack_props x₁ a₁
          obtain ⟨ht2, hs2, ha2⟩ := hpack_props x₂ a₁
          change star (Ψ (pack x₁ a₁)) * (if a₁ = a₁ then Qop_k b x₁ x₂ else 0) *
            Ψ (pack x₂ a₁) = _
          simp only [Ψ, ht1, hs1, ha1, ht2, hs2, ha2, ↓reduceIte, star_mul',
            Complex.star_def, Complex.conj_ofReal]
          have hsq : ((Real.sqrt (ev a₁) : ℂ) * (Real.sqrt (ev a₁) : ℂ)) = (ev a₁ : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hev_nn a₁)]
          linear_combination
            ((Wτ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) x₂ a₁ *
              (starRingEnd ℂ) ((Wτ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) x₁ a₁) *
              Qop_k b x₁ x₂) * hsq
        · intro a₂ _ ha2; simp [Ne.symm ha2]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcollapse, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
      congr 1
      rw [hτ_spec]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      rw [Finset.sum_eq_single a]
      · simp only [↓reduceIte]
      · intro a' _ ha'; simp [ha']
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hred]
    dsimp only [τ]
    rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.add_mul, Matrix.one_mul, Matrix.trace_add,
      Matrix.sum_mul, Matrix.trace_sum, smul_eq_mul]
    have htr_Qb : (Qop_k b).trace = 0 := by
      dsimp only [Qop_k]
      rw [Matrix.trace_smul, smul_eq_mul]
      have hne : pauliXY_k b ≠ pauliId k := by
        intro h; have h0 := congrFun h ⟨0, hk⟩
        rw [pauliId_apply] at h0; dsimp only [pauliXY_k] at h0
        cases hb0 : b ⟨0, hk⟩ <;> simp [hb0] at h0
      have h := trace_pauliStringMatrix_mul k (pauliId k) (pauliXY_k b)
      rw [pauliStringMatrix_pauliId, Matrix.one_mul] at h
      rw [h, ite_eq_right_iff.mpr fun heq => absurd heq.symm hne, mul_zero]
    rw [htr_Qb, zero_add, Finset.sum_eq_single b]
    · rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hQop_k_sq b, Matrix.trace_one,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      have h2k : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      field_simp [h2k]
    · intro b' _ hne
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      dsimp only [Qop_k]
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
        smul_eq_mul, trace_pauliStringMatrix_mul]
      have hpne : pauliXY_k b' ≠ pauliXY_k b := by
        intro h; apply hne; funext i
        have hi := congrFun h i
        dsimp only [pauliXY_k] at hi
        cases h1 : b' i <;> cases h2 : b i <;> simp [h1, h2] at hi ⊢
      simp [hpne]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Step 5: Compute exact `modeCoeff`, `targetFn`, `secondMoment`, and `dse = k`
  have hmc : ∀ ω : FreqVec d,
      modeCoeff Uσ (zeroStateDensity N) (prefixXObs N k) ω =
        if h : ∃ b : Fin k → Bool, ω = modeOfBits (d := d) b then β * sgn h.choose else 0 := by
    intro ω
    rw [modeCoeff_eq]
    by_cases hex : ∃ b : Fin k → Bool, ω = modeOfBits (d := d) b
    · simp only [hex, ↓reduceDIte]
      have htr := htr_Qop hex.choose
      rw [← hex.choose_spec] at htr
      rw [htr, Complex.ofReal_re]
    · simp only [hex, ↓reduceDIte]
      rw [modeOp_precompose, hmode_base]
      simp [hex]
  have hf_eq : ∀ x : Fin d → ℝ,
      targetFn Uσ (zeroStateDensity N) (prefixXObs N k) x =
        ∑ b : Fin k → Bool, (β * sgn b) * trigBasis (modeOfBits (d := d) b) x := by
    intro x
    rw [targetFn_eq_sum_modeCoeff]
    simp_rw [hmc]
    let emb : (Fin k → Bool) ↪ FreqVec d := ⟨modeOfBits (d := d), modeOfBits_injective hkd⟩
    have hsub :
        (∑ ω : FreqVec d,
          (if h : ∃ b : Fin k → Bool, ω = modeOfBits (d := d) b then β * sgn h.choose else 0) *
            trigBasis ω x) =
        ∑ ω ∈ Finset.univ.map emb,
          (if h : ∃ b : Fin k → Bool, ω = modeOfBits (d := d) b then β * sgn h.choose else 0) *
            trigBasis ω x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun ω _ hω => ?_
      have hnot : ¬∃ b : Fin k → Bool, ω = modeOfBits (d := d) b := by
        rintro ⟨b, rfl⟩; exact hω (Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩)
      simp [hnot]
    rw [hsub, Finset.sum_map]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hex : ∃ b' : Fin k → Bool, emb b = modeOfBits (d := d) b' := ⟨b, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hch : hex.choose = b := modeOfBits_injective hkd hex.choose_spec.symm
    rw [hch]; rfl
  have hf_bd : ∀ x : Fin d → ℝ, |targetFn Uσ (zeroStateDensity N) (prefixXObs N k) x| ≤ 1 := by
    intro x
    rw [hf_eq x]
    calc
      |∑ b : Fin k → Bool, (β * sgn b) * trigBasis (modeOfBits (d := d) b) x|
        ≤ ∑ b : Fin k → Bool, |(β * sgn b) * trigBasis (modeOfBits (d := d) b) x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b : Fin k → Bool, β := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [abs_mul, abs_mul, abs_of_pos hβ_pos]
          have hs1 : |sgn b| = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
          rw [hs1, mul_one]
          exact mul_le_of_le_one_right hβ_pos.le (abs_trigBasis_le_one _ _)
      _ = (2 : ℝ) ^ k * β := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ (2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k := mul_le_mul_of_nonneg_left hβ_le (by positivity)
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
  have hsm_eq : secondMoment (targetFn Uσ (zeroStateDensity N) (prefixXObs N k)) = β ^ 2 := by
    rw [secondMoment_targetFn]
    simp_rw [hmc]
    let emb : (Fin k → Bool) ↪ FreqVec d := ⟨modeOfBits (d := d), modeOfBits_injective hkd⟩
    have hsub :
        (∑ ω : FreqVec d, (2 : ℝ)⁻¹ ^ hammingWeight ω *
          (if h : ∃ b : Fin k → Bool, ω = modeOfBits (d := d) b then
            β * sgn h.choose else 0) ^ 2) =
        ∑ ω ∈ Finset.univ.map emb, (2 : ℝ)⁻¹ ^ hammingWeight ω *
          (if h : ∃ b : Fin k → Bool, ω = modeOfBits (d := d) b then
            β * sgn h.choose else 0) ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun ω _ hω => ?_
      have hnot : ¬∃ b : Fin k → Bool, ω = modeOfBits (d := d) b := by
        rintro ⟨b, rfl⟩; exact hω (Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩)
      simp [hnot]
    rw [hsub, Finset.sum_map]
    have hterm : ∀ b : Fin k → Bool,
        (2 : ℝ)⁻¹ ^ hammingWeight (emb b) *
          (if h : ∃ b' : Fin k → Bool, emb b = modeOfBits (d := d) b' then
            β * sgn h.choose else 0) ^ 2 =
        (2 : ℝ)⁻¹ ^ k * β ^ 2 := fun b => by
      have hex : ∃ b' : Fin k → Bool, emb b = modeOfBits (d := d) b' := ⟨b, rfl⟩
      simp only [hex, ↓reduceDIte]
      have hch : hex.choose = b := modeOfBits_injective hkd hex.choose_spec.symm
      have hhw : hammingWeight (emb b) = k := hammingWeight_modeOfBits hkd b
      have hs2 : sgn b ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
      rw [hch, hhw, mul_pow, hs2, mul_one]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
  have hdse_eq : dse 1 (unifBoxMeasure d) Uσ (zeroStateDensity N) (prefixXObs N k) = (k : ℝ) := by
    let emb : (Fin k → Bool) ↪ FreqVec d := ⟨modeOfBits (d := d), modeOfBits_injective hkd⟩
    let Ssupp : Finset (FreqVec d) := Finset.univ.map emb
    have hS_card : Ssupp.card = 2 ^ k := by
      rw [Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hS_ne : Ssupp.Nonempty := Finset.card_pos.mp (by rw [hS_card]; positivity)
    have hle : dse 1 (unifBoxMeasure d) Uσ (zeroStateDensity N) (prefixXObs N k) ≤ (k : ℝ) := by
      rw [dse_eq_sSup_unitary]
      refine csSup_le ⟨modeEntropy 1 (unifBoxMeasure d) (Uσ.precompose 1)
          (zeroStateDensity N) (prefixXObs N k), 1, rfl⟩ ?_
      rintro r ⟨V, rfl⟩
      rw [modeEntropy_eq]
      have hsupp : ∀ ω : FreqVec d, ω ∉ Ssupp →
          modeWeight (unifBoxMeasure d) (Uσ.precompose V) (zeroStateDensity N)
            (prefixXObs N k) ω = 0 := fun ω hω => by
        rw [modeWeight_unif, modeCoeff_eq, modeOp_precompose, modeOp_precompose, hmode_base]
        have hnot : ¬∃ b : Fin k → Bool, ω = modeOfBits (d := d) b := by
          rintro ⟨b, rfl⟩; exact hω (Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩)
        simp [hnot]
      have hbound := renyiEntropy_le_logb_support_card zero_lt_one
        (modeWeight_nonneg _ _ _ _) Ssupp hsupp hS_ne
      rwa [hS_card, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
        Real.logb_self_eq_one one_lt_two, mul_one] at hbound
    have hge : (k : ℝ) ≤ dse 1 (unifBoxMeasure d) Uσ (zeroStateDensity N) (prefixXObs N k) := by
      have h1 := modeEntropy_le_dse zero_lt_one (unifBoxMeasure d) Uσ (zeroStateDensity N)
        (prefixXObs N k)
      have hme : modeEntropy 1 (unifBoxMeasure d) Uσ (zeroStateDensity N) (prefixXObs N k) =
          (k : ℝ) := by
        rw [modeEntropy_eq]
        have hwt : modeWeight (unifBoxMeasure d) Uσ (zeroStateDensity N) (prefixXObs N k) =
            fun ω => if ω ∈ Ssupp then (2 : ℝ)⁻¹ ^ k * β ^ 2 else 0 := by
          funext ω
          rw [modeWeight_unif, hmc]
          by_cases hω : ω ∈ Ssupp
          · rw [ite_eq_left_iff.mpr fun h => absurd hω h]
            rcases Finset.mem_map.mp hω with ⟨b, _, rfl⟩
            have hex : ∃ b' : Fin k → Bool, emb b = modeOfBits (d := d) b' := ⟨b, rfl⟩
            simp only [hex, ↓reduceDIte]
            have hch : hex.choose = b := modeOfBits_injective hkd hex.choose_spec.symm
            have hhw : hammingWeight (emb b) = k := hammingWeight_modeOfBits hkd b
            have hs2 : sgn b ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
            rw [hch, hhw, mul_pow, hs2, mul_one]
          · rw [ite_eq_right_iff.mpr fun h => absurd h hω]
            have hnot : ¬∃ b : Fin k → Bool, ω = modeOfBits (d := d) b := by
              rintro ⟨b, rfl⟩; exact hω (Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩)
            simp [hnot]
        rw [hwt, renyiEntropy_uniform_on zero_lt_one Ssupp hS_ne (by positivity), hS_card,
          Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one]
      linarith
    exact le_antisymm hle hge
  exact ⟨Uσ, hdse_eq, hf_eq, hf_bd, hsm_eq⟩

end Papers.arxiv_2608_02325
